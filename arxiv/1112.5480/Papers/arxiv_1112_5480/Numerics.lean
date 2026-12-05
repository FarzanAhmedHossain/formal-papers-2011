module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5480.EnergyEstimates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Morse Potential, Benchmark External Force, and Adaptive Algorithms (Section 6)

Formalizes the Morse pair potential (`IsInteractionPotential` for any `α > 0`, bounded iterated
derivatives), the odd-chain (`N = 8193` and all odd `3 ≤ N`) benchmark external force
(`IsAtomisticDisp`), relative gradient/energy error definitions, the quasi-optimal mesh-size
formula, and the gradient- and energy-based Dörfler adaptive marking indicators (Algorithms 1–3)
from Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a
Periodic Chain* (`arXiv:1112.5480v1`, Section 6, lines 1798–1934), under standard Lean axioms.
Joint intended-domain non-vacuity on `morsePotential 5` is formalized in `MorseNonVacuity.lean`.

## Main declarations

* `morsePotential`, `isInteractionPotential_morse`, `bddAbove_iteratedDeriv_two_morse`,
  `bddAbove_iteratedDeriv_three_morse`.
* `benchForceTerm`, `benchForceCoeff`, `benchForce`, `isAtomisticDisp_benchForce`,
  `isAtomisticDisp_benchForce_8193`.
* `relErrorDeformation`, `relErrorEnergy`, `quasiOptimalMeshSize`,
  `quasiOptimalMeshSize_nonneg`, `quasiOptimalMeshSize_self`, `deformationElemIndicator`,
  `deformationElemIndicator_norm_bound`, `deformationElemIndicator_error_le`,
  `energyElemIndicator`, `energyElemIndicator_nonneg`, `energyElemIndicator_norm_bound`,
  `energyElemIndicator_error_le`, `dorflerMarkCondition`, `exists_dorflerMarkCondition`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 6 (lines
  1798–1934). In line 1845 (`\label{RelativeErrorDeformation}`), the displayed formula prints
  `y'_a - Fx` where the preceding prose (lines 1840–1841) specifies `y'_a - F`;
  `relErrorDeformation` uses the intended gradient difference `deriv y_a x - F`.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 1. Morse Pair Potential (`APosteriori.tex`, lines 1802–1806) -/

/-- Morse pair interaction potential `φ(r) = exp(-2α(r - 1)) - 2 exp(-α(r - 1))`
(`APosteriori.tex`, line 1804; benchmark choice `α = 5`). -/
def morsePotential (α r : ℝ) : ℝ :=
  Real.exp (-2 * α * (r - 1)) - 2 * Real.exp (-α * (r - 1))

/-- Definitional unfolding of `morsePotential`. -/
theorem morsePotential_def (α r : ℝ) :
    morsePotential α r = Real.exp (-2 * α * (r - 1)) - 2 * Real.exp (-α * (r - 1)) := by rfl

private lemma hasDerivAt_morsePotential (α x : ℝ) :
    HasDerivAt (morsePotential α)
      (2 * α * Real.exp (-α * (x - 1)) - 2 * α * Real.exp (-2 * α * (x - 1))) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -2 * α * (r - 1)) (-2 * α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-2 * α)
  have h2 : HasDerivAt (fun r : ℝ ↦ -α * (r - 1)) (-α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-α)
  exact ((h1.exp).sub ((h2.exp).const_mul 2)).congr_deriv (by ring)

/-- Explicit first derivative of `morsePotential α`. -/
theorem deriv_morsePotential (α x : ℝ) :
    deriv (morsePotential α) x =
      2 * α * Real.exp (-α * (x - 1)) - 2 * α * Real.exp (-2 * α * (x - 1)) :=
  (hasDerivAt_morsePotential α x).deriv

private lemma hasDerivAt_deriv_morsePotential (α x : ℝ) :
    HasDerivAt (deriv (morsePotential α))
      (4 * α ^ 2 * Real.exp (-2 * α * (x - 1)) - 2 * α ^ 2 * Real.exp (-α * (x - 1))) x := by
  rw [show deriv (morsePotential α) = fun t ↦
      2 * α * Real.exp (-α * (t - 1)) - 2 * α * Real.exp (-2 * α * (t - 1)) from
    funext (deriv_morsePotential α)]
  have h1 : HasDerivAt (fun r : ℝ ↦ -α * (r - 1)) (-α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-α)
  have h2 : HasDerivAt (fun r : ℝ ↦ -2 * α * (r - 1)) (-2 * α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-2 * α)
  exact (((h1.exp).const_mul (2 * α)).sub ((h2.exp).const_mul (2 * α))).congr_deriv (by ring)

/-- Explicit second derivative of `morsePotential α`. -/
theorem iteratedDeriv_two_morsePotential (α x : ℝ) :
    iteratedDeriv 2 (morsePotential α) x =
      4 * α ^ 2 * Real.exp (-2 * α * (x - 1)) - 2 * α ^ 2 * Real.exp (-α * (x - 1)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_morsePotential α x).deriv

private lemma hasDerivAt_iteratedDeriv_two_morsePotential (α x : ℝ) :
    HasDerivAt (iteratedDeriv 2 (morsePotential α))
      (2 * α ^ 3 * Real.exp (-α * (x - 1)) - 8 * α ^ 3 * Real.exp (-2 * α * (x - 1))) x := by
  rw [show iteratedDeriv 2 (morsePotential α) = fun t ↦
      4 * α ^ 2 * Real.exp (-2 * α * (t - 1)) - 2 * α ^ 2 * Real.exp (-α * (t - 1)) from
    funext (iteratedDeriv_two_morsePotential α)]
  have h1 : HasDerivAt (fun r : ℝ ↦ -2 * α * (r - 1)) (-2 * α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-2 * α)
  have h2 : HasDerivAt (fun r : ℝ ↦ -α * (r - 1)) (-α) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-α)
  exact (((h1.exp).const_mul (4 * α ^ 2)).sub ((h2.exp).const_mul (2 * α ^ 2))).congr_deriv
    (by ring)

/-- Explicit third derivative of `morsePotential α`. -/
theorem iteratedDeriv_three_morsePotential (α x : ℝ) :
    iteratedDeriv 3 (morsePotential α) x =
      2 * α ^ 3 * Real.exp (-α * (x - 1)) - 8 * α ^ 3 * Real.exp (-2 * α * (x - 1)) := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_morsePotential α x).deriv

/-- For every `0 < α`, `morsePotential α` satisfies `IsInteractionPotential` with inflection point
`r_* = 1 + log 2 / α`. -/
theorem isInteractionPotential_morse {α : ℝ} (hα : 0 < α) :
    IsInteractionPotential (morsePotential α) (1 + Real.log 2 / α) := by
  have hr_pos : 0 < 1 + Real.log 2 / α :=
    add_pos zero_lt_one (div_pos (Real.log_pos (by norm_num)) hα)
  have hcd : ContDiff ℝ 3 (morsePotential α) := by
    change ContDiff ℝ 3 (fun r ↦ Real.exp (-2 * α * (r - 1)) - 2 * Real.exp (-α * (r - 1)))
    exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  refine ⟨hr_pos, hcd.contDiffOn, ?_, ?_⟩
  · refine convexOn_of_deriv2_nonneg' (convex_Ioo 0 (1 + Real.log 2 / α))
      (fun x _ ↦ (hasDerivAt_morsePotential α x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_morsePotential α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_morsePotential α x).deriv]
    have hexp : Real.exp (α * (x - 1)) ≤ 2 := by
      have hlt : α * (x - 1) < Real.log 2 := by
        have hsub : x - 1 < Real.log 2 / α := by linarith [hx.2]
        have hmul := (lt_div_iff₀ hα).mp hsub
        linarith
      exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log (by norm_num))
    have hinv : 1 / 2 ≤ Real.exp (-α * (x - 1)) := by
      rw [show -α * (x - 1) = -(α * (x - 1)) by ring, Real.exp_neg, one_div]
      exact (inv_anti₀ (Real.exp_pos _) hexp)
    have hfac : 4 * α ^ 2 * Real.exp (-2 * α * (x - 1)) - 2 * α ^ 2 * Real.exp (-α * (x - 1)) =
        2 * α ^ 2 * Real.exp (-α * (x - 1)) * (2 * Real.exp (-α * (x - 1)) - 1) := by
      rw [show -2 * α * (x - 1) = (-α * (x - 1)) + (-α * (x - 1)) by ring, Real.exp_add]
      ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith)
  · refine concaveOn_of_deriv2_nonpos' (convex_Ioi (1 + Real.log 2 / α))
      (fun x _ ↦ (hasDerivAt_morsePotential α x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_morsePotential α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_morsePotential α x).deriv]
    simp only [mem_Ioi] at hx
    have hexp : 2 ≤ Real.exp (α * (x - 1)) := by
      have hlt : Real.log 2 < α * (x - 1) := by
        have hmul := (div_lt_iff₀ hα).mp (by linarith : Real.log 2 / α < x - 1)
        linarith
      exact (Real.exp_log (by norm_num)).symm.trans_le (Real.exp_lt_exp.mpr hlt).le
    have hinv : Real.exp (-α * (x - 1)) ≤ 1 / 2 := by
      rw [show -α * (x - 1) = -(α * (x - 1)) by ring, Real.exp_neg, one_div]
      exact (inv_anti₀ (by norm_num) hexp)
    have hfac : 4 * α ^ 2 * Real.exp (-2 * α * (x - 1)) - 2 * α ^ 2 * Real.exp (-α * (x - 1)) =
        2 * α ^ 2 * Real.exp (-α * (x - 1)) * (2 * Real.exp (-α * (x - 1)) - 1) := by
      rw [show -2 * α * (x - 1) = (-α * (x - 1)) + (-α * (x - 1)) by ring, Real.exp_add]
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (by linarith)

/-- Boundedness of `|φ''|` on `[μ, +∞)` for `morsePotential α` (`0 ≤ α`). -/
theorem bddAbove_iteratedDeriv_two_morse {α : ℝ} (hα : 0 ≤ α) (μ : ℝ) :
    BddAbove ((fun ξ ↦ |iteratedDeriv 2 (morsePotential α) ξ|) '' Ici μ) := by
  refine ⟨4 * α ^ 2 * Real.exp (-2 * α * (μ - 1)) + 2 * α ^ 2 * Real.exp (-α * (μ - 1)), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [iteratedDeriv_two_morsePotential]
  have h1 : Real.exp (-2 * α * (ξ - 1)) ≤ Real.exp (-2 * α * (μ - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hξ])
  have h2 : Real.exp (-α * (ξ - 1)) ≤ Real.exp (-α * (μ - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hξ])
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le),
    abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Boundedness of `|φ'''|` on `[μ, +∞)` for `morsePotential α` (`0 ≤ α`). -/
theorem bddAbove_iteratedDeriv_three_morse {α : ℝ} (hα : 0 ≤ α) (μ : ℝ) :
    BddAbove ((fun ξ ↦ |iteratedDeriv 3 (morsePotential α) ξ|) '' Ici μ) := by
  refine ⟨2 * α ^ 3 * Real.exp (-α * (μ - 1)) + 8 * α ^ 3 * Real.exp (-2 * α * (μ - 1)), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [iteratedDeriv_three_morsePotential]
  have h1 : Real.exp (-α * (ξ - 1)) ≤ Real.exp (-α * (μ - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hξ])
  have h2 : Real.exp (-2 * α * (ξ - 1)) ≤ Real.exp (-2 * α * (μ - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hξ])
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le),
    abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-! ### 2. Benchmark External Force (`APosteriori.tex`, lines 1808–1834) -/

/-- Exact piecewise discrete formula from `APosteriori.tex` lines 1810–1817 for the benchmark
external force at atom index `ℓ` of an odd chain of `N` atoms (`N = 2 K + 1`). -/
def benchForceTerm (N : ℕ) (ℓ : ℤ) : ℝ :=
  let half : ℝ := ((N - 1 : ℕ) : ℝ) / 2
  if ℓ ≤ (((N - 1) / 2 : ℕ) : ℤ) then
    -(1 / 10 : ℝ) * (1 - |(ℓ : ℝ) - half| / half) *
      ((N : ℝ) / |(ℓ : ℝ) - half - (1 / 2 : ℝ)|)
  else
    (1 / 10 : ℝ) * (1 - ((ℓ : ℝ) - half - 1) / half) *
      ((N : ℝ) / |(ℓ : ℝ) - half - (1 / 2 : ℝ)|)

/-- `N`-periodic extension of the benchmark external force nodal values (`ℓ ↦ benchForceTerm N
(ℓ % N)`). Matches `benchForceTerm N ℓ` on `0 ≤ ℓ ≤ N`. -/
def benchForceCoeff (N : ℕ) (ℓ : ℤ) : ℝ :=
  benchForceTerm N (ℓ % (N : ℤ))

/-- Continuous piecewise-affine benchmark external force `f ∈ U` interpolating `benchForceCoeff`
(`APosteriori.tex`, lines 1808–1834). -/
def benchForce (N : ℕ) : ℝ → ℝ :=
  atomInterp N (fun x ↦ benchForceCoeff N ⌊x / atomSpacing N⌋)

/-- Nodal evaluation of `benchForce N`. -/
theorem benchForce_atom {N : ℕ} (hN : 0 < N) (ℓ : ℤ) :
    benchForce N ((ℓ : ℝ) * atomSpacing N) = benchForceCoeff N ℓ := by
  dsimp only [benchForce]
  rw [atomInterp_atom hN, mul_div_cancel_right₀ _ (atomSpacing_pos hN).ne', Int.floor_intCast]

private lemma benchForceTerm_zero {N : ℕ} (hN : 3 ≤ N) : benchForceTerm N 0 = 0 := by
  have hhalf_ne : ((N - 1 : ℕ) : ℝ) / 2 ≠ 0 := by
    have : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1)
    linarith
  dsimp only [benchForceTerm]
  split_ifs with h
  · simp only [Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by
      have : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1)
      linarith : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) / 2), div_self hhalf_ne, sub_self, mul_zero,
      zero_mul]
  · exact absurd (Int.natCast_nonneg _) h

private lemma benchForceTerm_self {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    benchForceTerm N (N : ℤ) = 0 := by
  rcases hodd with ⟨K, rfl⟩
  have hK : 1 ≤ K := by omega
  have hle : ¬ ((2 * K + 1 : ℤ) ≤ (((2 * K + 1 - 1) / 2 : ℕ) : ℤ)) := by omega
  have hhalf : ((2 * K + 1 - 1 : ℕ) : ℝ) / 2 = (K : ℝ) := by
    rw [show 2 * K + 1 - 1 = 2 * K by omega, Nat.cast_mul, Nat.cast_ofNat]; ring
  dsimp only [benchForceTerm]
  split_ifs with h
  · exact absurd h hle
  · rw [hhalf]
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : (((2 * K + 1 : ℕ) : ℤ) : ℝ) - (K : ℝ) - 1 = (K : ℝ) := by push_cast; ring
    rw [hnum, div_self hKne, sub_self, mul_zero, zero_mul]

/-- Exact agreement `benchForce N (ℓ ε) = benchForceTerm N ℓ` for every atom `0 ≤ ℓ ≤ N` when
`N` is odd and `3 ≤ N`. -/
theorem benchForce_atom_eq_term {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) {ℓ : ℤ}
    (h0 : 0 ≤ ℓ) (hN_le : ℓ ≤ (N : ℤ)) :
    benchForce N ((ℓ : ℝ) * atomSpacing N) = benchForceTerm N ℓ := by
  rw [benchForce_atom (by omega) ℓ, benchForceCoeff]
  rcases lt_or_eq_of_le hN_le with hlt | rfl
  · rw [Int.emod_eq_of_lt h0 hlt]
  · rw [Int.emod_self, benchForceTerm_zero hN, benchForceTerm_self hN hodd]

/-- For every odd `N ≥ 3`, `benchForce N` belongs to the discrete-zero-mean displacement space
`IsAtomisticDisp N` (`U`). -/
theorem isAtomisticDisp_benchForce {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    IsAtomisticDisp N (benchForce N) := by
  have hNpos : 0 < N := by omega
  have hp1 : atomInterp N (benchForce N) = benchForce N := funext fun x ↦ by
    dsimp only [benchForce]
    rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hNpos.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h hNpos.ne', endpointAffineInterp_apply,
      endpointAffineInterp_apply, atomInterp_atom hNpos, atomInterp_atom hNpos]
  refine (isAtomisticDisp_iff_isDiscreteAtomDisp hp1).mpr ⟨hNpos, fun ℓ ↦ ?_, ?_⟩
  · simp only [atomVec_apply, benchForce_atom hNpos, benchForceCoeff]
    have hadd := Int.add_emod_right ℓ (N : ℤ)
    rw [show (ℓ + (N : ℤ) : ℤ) % (N : ℤ) = ℓ % (N : ℤ) from hadd]
  · simp only [atomVec_apply]
    have hsum_eq : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        benchForce N ((ℓ : ℝ) * atomSpacing N)) =
        ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), benchForceTerm N ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_Icc] at hℓ
      exact benchForce_atom_eq_term hN hodd (by omega) hℓ.2
    rw [hsum_eq]
    rcases hodd with ⟨K, rfl⟩
    have hK : 1 ≤ K := by omega
    have hhalf : ((2 * K + 1 - 1 : ℕ) : ℝ) / 2 = (K : ℝ) := by
      rw [show 2 * K + 1 - 1 = 2 * K by omega, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hhalf_int : (((2 * K + 1 - 1) / 2 : ℕ) : ℤ) = (K : ℤ) := by omega
    have hpart : Finset.Icc (1 : ℤ) ((2 * K + 1 : ℕ) : ℤ) =
        insert ((2 * K + 1 : ℕ) : ℤ)
          (Finset.Icc (1 : ℤ) (K : ℤ) ∪ Finset.Icc ((K : ℤ) + 1) (2 * (K : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have hmem_top : ((2 * K + 1 : ℕ) : ℤ) ∉
        Finset.Icc (1 : ℤ) (K : ℤ) ∪ Finset.Icc ((K : ℤ) + 1) (2 * (K : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (K : ℤ))
        (Finset.Icc ((K : ℤ) + 1) (2 * (K : ℤ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_Icc] at hz1 hz2; omega
    rw [hpart, Finset.sum_insert hmem_top, benchForceTerm_self hN ⟨K, rfl⟩, zero_add,
      Finset.sum_union hdisj]
    have hL : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (K : ℤ), benchForceTerm (2 * K + 1) ℓ) =
        ∑ m ∈ Finset.range K, benchForceTerm (2 * K + 1) ((K : ℤ) - (m : ℤ)) :=
      Finset.sum_bij (fun ℓ _ ↦ (K : ℤ).toNat - ℓ.toNat)
        (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega)
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
          simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega)
        (fun m hm ↦ by
          simp only [Finset.mem_range] at hm
          exact ⟨(K : ℤ) - (m : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun ℓ hℓ ↦ by
          simp only [Finset.mem_Icc] at hℓ
          congr 1; omega)
    have hR : (∑ ℓ ∈ Finset.Icc ((K : ℤ) + 1) (2 * (K : ℤ)), benchForceTerm (2 * K + 1) ℓ) =
        ∑ m ∈ Finset.range K, benchForceTerm (2 * K + 1) ((K : ℤ) + 1 + (m : ℤ)) :=
      Finset.sum_bij (fun ℓ _ ↦ (ℓ - ((K : ℤ) + 1)).toNat)
        (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; simp only [Finset.mem_range]; omega)
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
          simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega)
        (fun m hm ↦ by
          simp only [Finset.mem_range] at hm
          exact ⟨(K : ℤ) + 1 + (m : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun ℓ hℓ ↦ by
          simp only [Finset.mem_Icc] at hℓ
          congr 1; omega)
    rw [hL, hR, ← Finset.sum_add_distrib]
    have hpair : ∀ m ∈ Finset.range K,
        benchForceTerm (2 * K + 1) ((K : ℤ) - (m : ℤ)) +
          benchForceTerm (2 * K + 1) ((K : ℤ) + 1 + (m : ℤ)) = 0 := fun m hm ↦ by
      simp only [Finset.mem_range] at hm
      have h1 : (K : ℤ) - (m : ℤ) ≤ (((2 * K + 1 - 1) / 2 : ℕ) : ℤ) := by omega
      have h2 : ¬ ((K : ℤ) + 1 + (m : ℤ) ≤ (((2 * K + 1 - 1) / 2 : ℕ) : ℤ)) := by omega
      have hb1_eq : benchForceTerm (2 * K + 1) ((K : ℤ) - (m : ℤ)) =
          -(1 / 10 : ℝ) * (1 - |(((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ)| / (K : ℝ)) *
            (((2 * K + 1 : ℕ) : ℝ) /
              |(((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ)|) := by
        dsimp only [benchForceTerm]; split_ifs; rw [hhalf]
      have hb2_eq : benchForceTerm (2 * K + 1) ((K : ℤ) + 1 + (m : ℤ)) =
          (1 / 10 : ℝ) * (1 - ((((K : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - 1) / (K : ℝ)) *
            (((2 * K + 1 : ℕ) : ℝ) /
              |(((K : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ)|) := by
        dsimp only [benchForceTerm]; split_ifs; rw [hhalf]
      rw [hb1_eq, hb2_eq]
      have ha1 : |(((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ)| = (m : ℝ) := by
        rw [show (((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ) = -(m : ℝ) by push_cast; ring,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
      have hb1 : |(((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ)| = (m : ℝ) + 1 / 2 := by
        rw [show (((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ) =
            -((m : ℝ) + 1 / 2) by push_cast; ring,
          abs_neg, abs_of_pos (by positivity)]
      have hb2 : |(((K : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ)| =
          (m : ℝ) + 1 / 2 := by
        rw [show (((K : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - (1 / 2 : ℝ) =
            (m : ℝ) + 1 / 2 by push_cast; ring,
          abs_of_pos (by positivity)]
      have ha2 : (((K : ℤ) + 1 + (m : ℤ) : ℤ) : ℝ) - (K : ℝ) - 1 = (m : ℝ) := by
        push_cast; ring
      rw [ha1, hb1, ha2, hb2]; ring
    rw [Finset.sum_eq_zero hpair, mul_zero]

/-- In particular, the Section 6 benchmark choice `N = 8193` produces `benchForce 8193 ∈ U`. -/
theorem isAtomisticDisp_benchForce_8193 : IsAtomisticDisp 8193 (benchForce 8193) :=
  isAtomisticDisp_benchForce (by norm_num) ⟨4096, by norm_num⟩

/-! ### 3. Error Metrics, Quasi-Optimal Mesh Size, Adaptive Indicators & Dörfler Marking -/

/-- Relative deformation-gradient error `‖y'_qc - y'_a‖_{L²[0,1]} / ‖y'_a - F‖_{L²[0,1]}`
(`APosteriori.tex`, line 1845, using the prose gradient difference `y'_a - F` from lines
1840–1841). -/
def relErrorDeformation (y_a y_qc : ℝ → ℝ) (F : ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (deriv y_qc x - deriv y_a x) ^ 2) /
    Real.sqrt (∫ x in (0 : ℝ)..1, (deriv y_a x - F) ^ 2)

/-- Nonnegativity of `relErrorDeformation`. -/
theorem relErrorDeformation_nonneg (y_a y_qc : ℝ → ℝ) (F : ℝ) :
    0 ≤ relErrorDeformation y_a y_qc F :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Relative total-energy error `|E_a(y_a) - E_qc(y_qc)| / |E_a(y_a) - E_a(F·)|`
(`APosteriori.tex`, line 1852). -/
def relErrorEnergy {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y_a y_qc : ℝ → ℝ) : ℝ :=
  |atomTotalEnergy N φ F f y_a - qcTotalEnergy M φ F f y_qc| /
    |atomTotalEnergy N φ F f y_a - atomTotalEnergy N φ F f (fun x ↦ F * x)|

/-- Nonnegativity of `relErrorEnergy`. -/
theorem relErrorEnergy_nonneg {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y_a y_qc : ℝ → ℝ) :
    0 ≤ relErrorEnergy M φ F f y_a y_qc :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Quasi-optimal continuum mesh size formula `h(r) = ((f(Kε) / f(r)) * (r / Kε))^{2/3}`
(`APosteriori.tex`, line 1870, Algorithm 1). -/
def quasiOptimalMeshSize (f : ℝ → ℝ) (Kε r : ℝ) : ℝ :=
  ((f Kε / f r) * (r / Kε)) ^ ((2 : ℝ) / 3)

/-- Nonnegativity of `quasiOptimalMeshSize` when `0 ≤ (f Kε / f r) * (r / Kε)`. -/
theorem quasiOptimalMeshSize_nonneg {f : ℝ → ℝ} {Kε r : ℝ}
    (h : 0 ≤ (f Kε / f r) * (r / Kε)) : 0 ≤ quasiOptimalMeshSize f Kε r :=
  Real.rpow_nonneg h _

/-- Self-evaluation `quasiOptimalMeshSize f Kε Kε = 1` when `f Kε ≠ 0` and `Kε ≠ 0`. -/
theorem quasiOptimalMeshSize_self {f : ℝ → ℝ} {Kε : ℝ} (hf : f Kε ≠ 0) (hK : Kε ≠ 0) :
    quasiOptimalMeshSize f Kε Kε = 1 := by
  simp [quasiOptimalMeshSize, div_self hf, div_self hK]

/-- Element-wise deformation-gradient adaptive indicator
`η_i^{deformation} = [(η_i^e)^2 + (η_i^f)^2]^{1/2} / (A_*(J_{U_qc} y_qc) / 2)`
(`APosteriori.tex`, line 1913, Algorithm 2). -/
def deformationElemIndicator {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y_qc : ℝ → ℝ)
    (k : Fin M.K) : ℝ :=
  Real.sqrt (storedElemIndicatorSq M φ y_qc k + externalElemIndicatorSq M f k) /
    (stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) / 2)

private lemma storedElemIndicatorSq_nonneg_aux {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ)
    (k : Fin M.K) : 0 ≤ storedElemIndicatorSq M φ y_h k := by
  classical
  rw [storedElemIndicatorSq_def]
  have hw : ∀ p : Fin M.K, 0 ≤ storedEndpointWeight M p := fun p ↦ by
    rw [storedEndpointWeight_def]; split_ifs <;> norm_num
  exact add_nonneg
    (mul_nonneg (mul_nonneg (hw _) (atomSpacing_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (hw _) (atomSpacing_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma externalElemIndicatorSq_nonneg_aux {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ)
    (k : Fin M.K) : 0 ≤ externalElemIndicatorSq M f k := by
  classical
  have hε : 0 ≤ atomSpacing N := atomSpacing_nonneg N
  rw [externalElemIndicatorSq_def, extEndpointWeight_def]
  have hw1 : 0 ≤ (if k ∈ nonAlignedQCNodes M then
      (1 / 64) * (atomSpacing N) ^ 5 *
        (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2
      else 0) := by
    split_ifs
    · positivity
    · exact le_rfl
  have hw2 : 0 ≤ (if h0 : 0 < k.val then
      let pk : Fin M.K := ⟨k.val - 1, by omega⟩
      @ite _ (pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk) (Classical.propDecidable _)
        ((1 / 64) * (atomSpacing N) ^ 5 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M pk.succ + 1)) ^ 2) 0
      else 0) := by
    split_ifs <;> positivity
  have ht2 : 0 ≤ (tildeH M k) ^ 2 * ∑ j ∈ elemInteriorRefinedNodes M k,
      refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2 :=
    mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _))
  have ht3 : 0 ≤ (1 / 64) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 * (hatHSq M k) ^ 2 *
      ∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _))
  have ht4 : 0 ≤ (hatHSq M k) ^ 2 * ∑ e ∈ elemRefinedEdges M k,
      refinedStep M e * (refinedFirstDeriv M f e) ^ 2 :=
    mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg (refinedStep_pos M e).le (sq_nonneg _))
  linarith

/-- Bridge between the Theorem 8 estimator and the Algorithm 2 element indicators:
`(2 / A_*) * (E_store + E_ext) ≤ √6 * (∑_{k ∈ K_c} (η_k^{deformation})^2)^{1/2}`. -/
theorem deformationElemIndicator_norm_bound {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ)
    (f y_qc : ℝ → ℝ)
    (hA : 0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) :
    (2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
        (storedResidualEstimator M φ y_qc + externalResidualEstimator M f) ≤
      Real.sqrt 6 * Real.sqrt (∑ k ∈ continuumElements M,
        (deformationElemIndicator M φ F f y_qc k) ^ 2) := by
  let A_star := stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))
  let S := ∑ k ∈ continuumElements M, storedElemIndicatorSq M φ y_qc k
  let E := ∑ k ∈ continuumElements M, externalElemIndicatorSq M f k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ storedElemIndicatorSq_nonneg_aux M φ y_qc k
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ ↦ externalElemIndicatorSq_nonneg_aux M f k
  have hcs : Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E ≤ Real.sqrt 6 * Real.sqrt (S + E) := by
    have hsq : (Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E) ^ 2 ≤
        (Real.sqrt 6 * Real.sqrt (S + E)) ^ 2 := by
      have h_id : (Real.sqrt 6 * Real.sqrt (S + E)) ^ 2 -
          (Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E) ^ 2 =
          (2 * Real.sqrt S - Real.sqrt 2 * Real.sqrt E) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (add_nonneg hS hE)]
        have hs : (Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E) ^ 2 =
            2 * (Real.sqrt S) ^ 2 + 4 * Real.sqrt 2 * Real.sqrt S * Real.sqrt E +
              4 * (Real.sqrt E) ^ 2 := by
          ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
        rw [hs, Real.sq_sqrt hS, Real.sq_sqrt hE]
        ring_nf
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hS, Real.sq_sqrt hE]
        ring
      have h_nn : 0 ≤ (2 * Real.sqrt S - Real.sqrt 2 * Real.sqrt E) ^ 2 := sq_nonneg _
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hsum : (∑ k ∈ continuumElements M, (deformationElemIndicator M φ F f y_qc k) ^ 2) =
      (S + E) / (A_star / 2) ^ 2 := by
    have hterm : ∀ k : Fin M.K, (deformationElemIndicator M φ F f y_qc k) ^ 2 =
        (storedElemIndicatorSq M φ y_qc k + externalElemIndicatorSq M f k) / (A_star / 2) ^ 2 :=
      fun k ↦ by
        rw [deformationElemIndicator, div_pow,
          Real.sq_sqrt (add_nonneg (storedElemIndicatorSq_nonneg_aux M φ y_qc k)
            (externalElemIndicatorSq_nonneg_aux M f k))]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    rfl
  rw [hsum, Real.sqrt_div (add_nonneg hS hE), Real.sqrt_sq (by linarith : 0 ≤ A_star / 2),
    storedResidualEstimator_def, storedResidualEstimatorRaw_def, externalResidualEstimator_def]
  have hrw1 : (2 / A_star) * (Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E) =
      (Real.sqrt 2 * Real.sqrt S + 2 * Real.sqrt E) / (A_star / 2) := by
    field_simp [hA.ne']
  have hrw2 : Real.sqrt 6 * (Real.sqrt (S + E) / (A_star / 2)) =
      (Real.sqrt 6 * Real.sqrt (S + E)) / (A_star / 2) := by ring
  rw [hrw1, hrw2]
  exact div_le_div_of_nonneg_right hcs (by linarith)

/-- Direct Theorem 8 bound in terms of Algorithm 2's element-wise `deformationElemIndicator`s. -/
theorem deformationElemIndicator_error_le {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {φ : ℝ → ℝ} {rStar F : ℝ} (hφ : IsInteractionPotential φ rStar)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (rStar / 4)))
    {f y_a y_qc : ℝ → ℝ} (hf : IsAtomisticDisp N f)
    (hy_qc : IsQCSolution M φ F f y_qc) (hy_qc_pos : ∀ x : ℝ, 0 < qcInterpDeriv M y_qc x)
    (hy_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ)
    (hA_pos : 0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)))
    (hy_a : IsAtomisticSolution N φ F f y_a) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_close : atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_a) ℓ -
      atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ) ≤ τ)
    (hτ1 : τ ≤ rStar / 4)
    (hτ2 : hessianLipConst φ (rStar / 4) * τ ≤
      stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) / 2) :
    atomH1Norm N (fun x ↦ y_a x - projDeformQCToAtom N F y_qc x) ≤
      Real.sqrt 6 * Real.sqrt (∑ k ∈ continuumElements M,
        (deformationElemIndicator M φ F f y_qc k) ^ 2) :=
  (abs_atomH1Norm_error_le M halign hφ hM3 hf hy_qc hy_qc_pos hy_min hA_pos hy_a hτ_pos
    hτ_close hτ1 hτ2).trans (deformationElemIndicator_norm_bound M φ F f y_qc hA_pos)

/-- Element-wise total-energy adaptive indicator
`η_k^{energy} = C_{Lip}^E (η_k^{deformation})^2 + η_{E,k}^e + η_{E,k}^f`
(`APosteriori.tex`, line 1926, Algorithm 3, with `η_{E,k}^e = 0` on atomistic elements). -/
def energyElemIndicator {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (f y_qc : ℝ → ℝ)
    (k : Fin M.K) : ℝ :=
  by
    classical
    exact (if k ∈ continuumElements M then
        energyLipConst φ (rStar / 4) * (deformationElemIndicator M φ F f y_qc k) ^ 2 +
          energyStoredElemIndicator M φ y_qc k
      else 0) + energyExtElemIndicator M f y_qc F k

/-- Nonnegativity of `energyElemIndicator`. -/
theorem energyElemIndicator_nonneg {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ)
    (f y_qc : ℝ → ℝ) (k : Fin M.K) : 0 ≤ energyElemIndicator M φ rStar F f y_qc k := by
  classical
  dsimp only [energyElemIndicator]
  refine add_nonneg ?_ (energyExtElemIndicator_nonneg M f y_qc F k)
  split_ifs
  · exact add_nonneg (mul_nonneg (energyLipConst_nonneg φ _) (sq_nonneg _))
      (energyStoredElemIndicator_nonneg M φ y_qc k)
  · exact le_rfl

/-- Bridge between the Section 5.2 total-energy estimator and Algorithm 3's element indicators:
`C^E_{Lip} * ((2 / A_*) * (E_store + E_ext))^2 + ∑_{k ∈ K_c} η_{E,k}^e + ∑_{k=1}^K η_{E,k}^f`
`≤ 6 * ∑_{k=1}^K η_k^{energy}`. -/
theorem energyElemIndicator_norm_bound {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ)
    (f y_qc : ℝ → ℝ)
    (hA : 0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) :
    energyLipConst φ (rStar / 4) *
        ((2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
          (storedResidualEstimator M φ y_qc + externalResidualEstimator M f)) ^ 2 +
      (∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_qc k) +
      (∑ k : Fin M.K, energyExtElemIndicator M f y_qc F k) ≤
    6 * ∑ k : Fin M.K, energyElemIndicator M φ rStar F f y_qc k := by
  classical
  have hdef := deformationElemIndicator_norm_bound M φ F f y_qc hA
  have hdef_sq : ((2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
      (storedResidualEstimator M φ y_qc + externalResidualEstimator M f)) ^ 2 ≤
      6 * ∑ k ∈ continuumElements M, (deformationElemIndicator M φ F f y_qc k) ^ 2 := by
    have hnn : 0 ≤ (2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
        (storedResidualEstimator M φ y_qc + externalResidualEstimator M f) :=
      mul_nonneg (div_nonneg (by norm_num) hA.le)
        (add_nonneg (storedResidualEstimator_nonneg M φ y_qc)
          (by rw [externalResidualEstimator_def]; positivity))
    have hsq := pow_le_pow_left₀ hnn hdef 2
    rw [mul_pow (Real.sqrt 6), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    exact hsq
  have hsplit : (∑ k : Fin M.K, energyElemIndicator M φ rStar F f y_qc k) =
      energyLipConst φ (rStar / 4) *
        (∑ k ∈ continuumElements M, (deformationElemIndicator M φ F f y_qc k) ^ 2) +
      (∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_qc k) +
      (∑ k : Fin M.K, energyExtElemIndicator M f y_qc F k) := by
    simp only [energyElemIndicator, Finset.sum_add_distrib]
    have hfilt : (∑ x : Fin M.K, if x ∈ continuumElements M then
        energyLipConst φ (rStar / 4) * (deformationElemIndicator M φ F f y_qc x) ^ 2 +
          energyStoredElemIndicator M φ y_qc x else 0) =
        ∑ x ∈ continuumElements M,
          (energyLipConst φ (rStar / 4) * (deformationElemIndicator M φ F f y_qc x) ^ 2 +
            energyStoredElemIndicator M φ y_qc x) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp
    rw [hfilt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS_nn : 0 ≤ ∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_qc k :=
    Finset.sum_nonneg fun k _ ↦ energyStoredElemIndicator_nonneg M φ y_qc k
  have hE_nn : 0 ≤ ∑ k : Fin M.K, energyExtElemIndicator M f y_qc F k :=
    Finset.sum_nonneg fun k _ ↦ energyExtElemIndicator_nonneg M f y_qc F k
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left hdef_sq (energyLipConst_nonneg φ (rStar / 4))
  linarith [hS_nn, hE_nn]

/-- Direct total-energy error bound in terms of Algorithm 3's element-wise
`energyElemIndicator`s (`APosteriori.tex`, line 1926):
`|E_a(y_a) - E_{qc}(y_{qc})| ≤ 6 * ∑_{k=1}^K η_k^{energy}`. -/
theorem energyElemIndicator_error_le {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {φ : ℝ → ℝ} {rStar F : ℝ} (hφ : IsInteractionPotential φ rStar)
    (hM2 : BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici (rStar / 4)))
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (rStar / 4)))
    {f y_a y_qc : ℝ → ℝ} (hf : IsAtomisticDisp N f)
    (hy_qc : IsQCSolution M φ F f y_qc) (hy_qc_pos : ∀ x : ℝ, 0 < qcInterpDeriv M y_qc x)
    (hy_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ)
    (hA_pos : 0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)))
    (hy_a : IsAtomisticSolution N φ F f y_a) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_close : atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_a) ℓ -
      atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ) ≤ τ)
    (hτ1 : τ ≤ rStar / 4)
    (hτ2 : hessianLipConst φ (rStar / 4) * τ ≤
      stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) / 2) :
    |atomTotalEnergy N φ F f y_a - qcTotalEnergy M φ F f y_qc| ≤
      6 * ∑ k : Fin M.K, energyElemIndicator M φ rStar F f y_qc k :=
  (abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le M halign hφ hM2 hM3 hf hy_qc hy_qc_pos hy_min
    hA_pos hy_a hτ_pos hτ_close hτ1 hτ2).trans
    (energyElemIndicator_norm_bound M φ rStar F f y_qc hA_pos)

/-- Dörfler bulk-marking threshold condition (`APosteriori.tex`, line 1908, `θ = 0.5`). -/
def dorflerMarkCondition {n : ℕ} (η : Fin n → ℝ) (θ : ℝ) (m : ℕ) : Prop :=
  m < n ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), (η i) ^ 2) ≤
      θ * (∑ i : Fin n, (η i) ^ 2) ∧
    θ * (∑ i : Fin n, (η i) ^ 2) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ m), (η i) ^ 2)

/-- Existence of a Dörfler marking prefix `m < n` for any nonempty indicator vector `η : Fin n → ℝ`
and any marking parameter `θ ∈ [0, 1]` (`APosteriori.tex`, line 1908). -/
theorem exists_dorflerMarkCondition {n : ℕ} (hn : 0 < n) (η : Fin n → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : ∃ m : ℕ, dorflerMarkCondition η θ m := by
  let S := ∑ i : Fin n, (η i) ^ 2
  let P : ℕ → Prop := fun m ↦
    θ * S ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ m), (η i) ^ 2
  classical
  have hex : ∃ m : ℕ, P m := by
    refine ⟨n - 1, ?_⟩
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.le_pred_of_lt i.isLt
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 1), (η i) ^ 2) = S := by
      dsimp only [S]; rw [hfilt]
    dsimp only [P]; rw [hsum]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hθ1
  let m₀ := Nat.find hex
  have hm₀_spec : P m₀ := Nat.find_spec hex
  have hm₀_lt : m₀ < n := by
    have hle : m₀ ≤ n - 1 := Nat.find_min' hex (by
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ n - 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_pred_of_lt i.isLt
      dsimp only [P, S]; rw [hfilt]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hθ1)
    omega
  refine ⟨m₀, hm₀_lt, ?_, hm₀_spec⟩
  rcases Nat.eq_zero_or_pos m₀ with hz | hpos
  · have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < m₀) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hfilt, Finset.sum_empty]
    exact mul_nonneg hθ0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hlt := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
    dsimp only [P] at hlt
    rw [not_le] at hlt
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < m₀) =
        Finset.univ.filter (fun i : Fin n ↦ i.val ≤ m₀ - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]; exact hlt.le

end Papers.arxiv_1112_5480

end
