module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, Hosho Katsura, "Notes on
   Inhomogeneous Quantum Walks", arXiv:1104.2010 (v1), https://arxiv.org/abs/1104.2010, DOI:
   https://doi.org/10.1063/1.3630169. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1104_2010.PeriodicBlochTransport
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Irrational Delocalization Counterexample to Theorem 1

Refutes the irrational-parameter localization claim (`proceeding_qw8.tex:85-98`,
equation `\label{limit}`) for the discrete-time inhomogeneous quantum walk `inhomWalkWC α 0` via
a Liouville-style 3-adic construction under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_1104_2010.norm_iter_inhomWalkWC_sub_le`: quadratic-in-time stability bound for
  `‖(inhomWalkWC α 0 ^ t) (originKet φ) - (inhomWalkWC β 0 ^ t) (originKet φ)‖`.
- `Papers.arxiv_1104_2010.tail_posProb_sub_le`: Lipschitz bound for position-tail
  probabilities in terms of the `WalkHilbert` state difference.
- `Papers.arxiv_1104_2010.exists_irrational_delocalized_inhomWalkWC`: existence of an
  irrational slope `α` failing weak localization `X_t / t^η ⇒ δ_0` for every unit coin state `φ`
  and every exponent `η ∈ (0, 1)`.
- `Papers.arxiv_1104_2010.theorem1_irrational_disproof`: formal refutation of the universal
  irrational localization claim of Theorem 1 (`\label{inhom}`, equation `\label{limit}`).
- `Papers.arxiv_1104_2010.theorem1_irrational_disproof_for_coin`: refutation of universal
  irrational localization for every fixed normalized coin `φ` and exponent `η ∈ (0, 1)`.
- `Papers.arxiv_1104_2010.theorem1_irrational_standing_nonvacuous`: joint non-vacuity witness
  for the standing unitarity, irrationality, coin-normalization, and exponent hypotheses.

## Source correspondence

- `proceeding_qw8.tex:85-98` (`\label{inhom}`, equation `\label{limit}`): refutation of the
  universal irrational localization claim `X_t / t^η ⇒ δ_0` (`η > 0`) for `θ = 0`.

## Formalization Notes

See `README.md#formalization-notes` for details of the Theorem 1 irrational-parameter
counterexample formalized in this module.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped ENNReal
open MeasureTheory Filter Topology

/-! ### 1. Finite-time stability and tail continuity -/

private lemma sum_chirality {M : Type*} [AddCommMonoid M] (f : Chirality → M) :
    ∑ ξ : Chirality, f ξ = f Chirality.L + f Chirality.R := by
  rw [show (Finset.univ : Finset Chirality) = {Chirality.L, Chirality.R} by
    ext x; cases x <;> simp, Finset.sum_pair (by decide)]

private lemma lp_norm_sq_eq (ψ : WalkHilbert) :
    ‖ψ‖ ^ 2 = ∑' p : ℤ × Chirality, ‖ψ p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp_summable_sq (ψ : WalkHilbert) :
    Summable (fun p : ℤ × Chirality ↦ ‖ψ p‖ ^ 2) := by
  have h := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma hasSum_walkHilbert_fiber (ψ : WalkHilbert) :
    HasSum (fun n : ℤ ↦ ∑ ξ : Chirality, ‖ψ (n, ξ)‖ ^ 2) (‖ψ‖ ^ 2) := by
  have htot : HasSum (fun p : ℤ × Chirality ↦ ‖ψ p‖ ^ 2) (‖ψ‖ ^ 2) := by
    rw [lp_norm_sq_eq ψ]
    exact (lp_summable_sq ψ).hasSum
  exact htot.prod_fiberwise fun _ ↦ hasSum_fintype _

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma norm_inhomWalkWC_sub_le_of_supp (α β : ℝ) (B : ℕ) (ψ : WalkHilbert)
    (hsupp : ∀ (n : ℤ) (ξ : Chirality), B < n.natAbs → ψ (n, ξ) = 0) :
    ‖inhomWalkWC α 0 ψ - inhomWalkWC β 0 ψ‖ ≤ 12 * (B : ℝ) * |α - β| * ‖ψ‖ := by
  rw [inhomWalkWC_apply, inhomWalkWC_apply, ← map_sub, shiftOperator.norm_map]
  set δ := inhomCoin α 0 ψ - inhomCoin β 0 ψ
  have hsq : ‖δ‖ ^ 2 ≤ (12 * (B : ℝ) * |α - β| * ‖ψ‖) ^ 2 := by
    have hδ := hasSum_walkHilbert_fiber δ
    have hψ := (hasSum_walkHilbert_fiber ψ).mul_left ((12 * (B : ℝ) * |α - β|) ^ 2)
    have hpt : ∀ n : ℤ, ∑ ξ : Chirality, ‖δ (n, ξ)‖ ^ 2 ≤
        (12 * (B : ℝ) * |α - β|) ^ 2 * ∑ ξ : Chirality, ‖ψ (n, ξ)‖ ^ 2 := by
      intro n
      rw [sum_chirality, sum_chirality]
      set a : ℝ := Real.cos (inhomAngle α 0 n) - Real.cos (inhomAngle β 0 n)
      set b : ℝ := Real.sin (inhomAngle α 0 n) - Real.sin (inhomAngle β 0 n)
      have hL : δ (n, Chirality.L) = (a : ℂ) * ψ (n, Chirality.L) -
          (b : ℂ) * ψ (n, Chirality.R) := by
        simp only [δ, lp.coeFn_sub, Pi.sub_apply, inhomCoin_def, coinOperator_apply,
          inhomLocalUnitary_LL, inhomLocalUnitary_LR, a, b]
        push_cast
        ring
      have hR : δ (n, Chirality.R) = (b : ℂ) * ψ (n, Chirality.L) +
          (a : ℂ) * ψ (n, Chirality.R) := by
        simp only [δ, lp.coeFn_sub, Pi.sub_apply, inhomCoin_def, coinOperator_apply,
          inhomLocalUnitary_RL, inhomLocalUnitary_RR, a, b]
        push_cast
        ring
      have hsite : ‖δ (n, Chirality.L)‖ ^ 2 + ‖δ (n, Chirality.R)‖ ^ 2 =
          (a ^ 2 + b ^ 2) * (‖ψ (n, Chirality.L)‖ ^ 2 + ‖ψ (n, Chirality.R)‖ ^ 2) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_add,
          ← star_mul_self_eq, ← star_mul_self_eq, ← star_mul_self_eq, ← star_mul_self_eq,
          hL, hR]
        simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_pow]
        ring
      rw [hsite]
      by_cases hn : B < n.natAbs
      · rw [hsupp n Chirality.L hn, hsupp n Chirality.R hn]
        simp
      · push Not at hn
        have hnR : |(n : ℝ)| ≤ (B : ℝ) := by
          have hnat : |(n : ℝ)| = (n.natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]
            rfl
          rw [hnat]
          exact_mod_cast hn
        have hang : |inhomAngle α 0 n - inhomAngle β 0 n| ≤ 8 * (B : ℝ) * |α - β| := by
          have hdiff : inhomAngle α 0 n - inhomAngle β 0 n =
              2 * Real.pi * (α - β) * (n : ℝ) := by
            simp only [inhomAngle_def]
            ring
          rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
          have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
          calc 2 * Real.pi * |α - β| * |(n : ℝ)|
              ≤ 8 * |α - β| * (B : ℝ) := by gcongr
            _ = 8 * (B : ℝ) * |α - β| := by ring
        have ha : |a| ≤ 8 * (B : ℝ) * |α - β| :=
          (Real.abs_cos_sub_cos_le _ _).trans hang
        have hb : |b| ≤ 8 * (B : ℝ) * |α - β| :=
          (Real.abs_sin_sub_sin_le _ _).trans hang
        have ha2 : a ^ 2 ≤ (8 * (B : ℝ) * |α - β|) ^ 2 := by
          rw [← sq_abs a]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have hb2 : b ^ 2 ≤ (8 * (B : ℝ) * |α - β|) ^ 2 := by
          rw [← sq_abs b]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have hab : a ^ 2 + b ^ 2 ≤ (12 * (B : ℝ) * |α - β|) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hab (by positivity)
    calc ‖δ‖ ^ 2 ≤ (12 * (B : ℝ) * |α - β|) ^ 2 * ‖ψ‖ ^ 2 := hasSum_le hpt hδ hψ
      _ = (12 * (B : ℝ) * |α - β| * ‖ψ‖) ^ 2 := by ring
  have hnn : 0 ≤ 12 * (B : ℝ) * |α - β| * ‖ψ‖ := by positivity
  nlinarith [norm_nonneg δ, hnn]

/-- Quadratic-in-time stability of the inhomogeneous quantum walk `inhomWalkWC α 0` with respect
to the slope parameter `α`. -/
theorem norm_iter_inhomWalkWC_sub_le (α β : ℝ) (φ : CoinHilbert) (t : ℕ) :
    ‖(inhomWalkWC α 0 ^ t) (originKet φ) - (inhomWalkWC β 0 ^ t) (originKet φ)‖ ≤
      12 * (t : ℝ) ^ 2 * |α - β| * ‖φ‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    let u := (inhomWalkWC α 0 ^ t) (originKet φ)
    let v := (inhomWalkWC β 0 ^ t) (originKet φ)
    have hstep : (inhomWalkWC α 0 ^ (t + 1)) (originKet φ) -
        (inhomWalkWC β 0 ^ (t + 1)) (originKet φ) =
        inhomWalkWC α 0 (u - v) + (inhomWalkWC α 0 v - inhomWalkWC β 0 v) := by
      rw [pow_succ', pow_succ']
      change inhomWalkWC α 0 u - inhomWalkWC β 0 v = _
      rw [map_sub]
      abel
    have hsupp : ∀ (n : ℤ) (ξ : Chirality), t < n.natAbs → v (n, ξ) = 0 := by
      intro n ξ hn
      dsimp only [v]
      rw [inhomWalkWC_def]
      exact iter_evolutionWC_originKet_eq_zero_of_lt_natAbs _ φ t n ξ hn
    have hnormv : ‖v‖ = ‖φ‖ := by simp [v]
    have hdiff := norm_inhomWalkWC_sub_le_of_supp α β t v hsupp
    rw [hnormv] at hdiff
    have hle : ‖(inhomWalkWC α 0 ^ (t + 1)) (originKet φ) -
        (inhomWalkWC β 0 ^ (t + 1)) (originKet φ)‖ ≤
        ‖u - v‖ + ‖inhomWalkWC α 0 v - inhomWalkWC β 0 v‖ := by
      rw [hstep]
      exact (norm_add_le _ _).trans_eq (by rw [(inhomWalkWC α 0).norm_map])
    have hquad : (t : ℝ) ^ 2 + (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hnonneg : 0 ≤ 12 * |α - β| * ‖φ‖ := by positivity
    calc ‖(inhomWalkWC α 0 ^ (t + 1)) (originKet φ) -
          (inhomWalkWC β 0 ^ (t + 1)) (originKet φ)‖
        ≤ 12 * (t : ℝ) ^ 2 * |α - β| * ‖φ‖ + 12 * (t : ℝ) * |α - β| * ‖φ‖ :=
          hle.trans (add_le_add ih hdiff)
      _ = ((t : ℝ) ^ 2 + (t : ℝ)) * (12 * |α - β| * ‖φ‖) := by ring
      _ ≤ ((t + 1 : ℕ) : ℝ) ^ 2 * (12 * |α - β| * ‖φ‖) :=
          mul_le_mul_of_nonneg_right hquad hnonneg
      _ = 12 * ((t + 1 : ℕ) : ℝ) ^ 2 * |α - β| * ‖φ‖ := by ring

/-- Lipschitz bound on position tail probabilities for two local-coin quantum walks in terms of
the Hilbert-space distance between their evolved states at step `t`. -/
theorem tail_posProb_sub_le
    (C₁ C₂ : ℤ → Matrix.unitaryGroup Chirality ℂ) {φ ψ : CoinHilbert}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) (R : ℝ) (t : ℕ) :
    |(∑' n : ℤ, if R ≤ |(n : ℝ)| then posProb (evolutionWC C₁) φ n t else 0) -
      (∑' n : ℤ, if R ≤ |(n : ℝ)| then posProb (evolutionWC C₂) ψ n t else 0)| ≤
      2 * ‖(evolutionWC C₁ ^ t) (originKet φ) - (evolutionWC C₂ ^ t) (originKet ψ)‖ := by
  let S : Finset ℤ := (Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun n : ℤ ↦ R ≤ |(n : ℝ)|)
  let P : Finset (ℤ × Chirality) := S ×ˢ (Finset.univ : Finset Chirality)
  let u : WalkHilbert := (evolutionWC C₁ ^ t) (originKet φ)
  let v : WalkHilbert := (evolutionWC C₂ ^ t) (originKet ψ)
  have hsum_eq (C : ℤ → Matrix.unitaryGroup Chirality ℂ) (χ : CoinHilbert) :
      (∑' n : ℤ, if R ≤ |(n : ℝ)| then posProb (evolutionWC C) χ n t else 0) =
        ∑ p ∈ P, ‖((evolutionWC C ^ t) (originKet χ)) p‖ ^ 2 := by
    have hzero : ∀ n ∉ S,
        (if R ≤ |(n : ℝ)| then posProb (evolutionWC C) χ n t else 0) = 0 := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and] at hn
      by_cases hIcc : -(t : ℤ) ≤ n ∧ n ≤ t
      · simp [hn hIcc]
      · have hlt : t < n.natAbs := by omega
        simp [posProb_evolutionWC_eq_zero_of_lt_natAbs C χ t n hlt]
    rw [tsum_eq_sum hzero]
    have hin : ∑ n ∈ S, (if R ≤ |(n : ℝ)| then posProb (evolutionWC C) χ n t else 0) =
        ∑ n ∈ S, ∑ ξ : Chirality, ‖((evolutionWC C ^ t) (originKet χ)) (n, ξ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hR : R ≤ |(n : ℝ)| := (Finset.mem_filter.mp hn).2
      rw [ite_eq_left_iff.mpr (absurd hR), posProb_def, sum_chirality]
    rw [hin, Finset.sum_product]
  rw [hsum_eq C₁ φ, hsum_eq C₂ ψ, ← Finset.sum_sub_distrib]
  have hpt : ∀ p ∈ P, |‖u p‖ ^ 2 - ‖v p‖ ^ 2| ≤ ‖(u - v) p‖ * (‖u p‖ + ‖v p‖) := by
    intro p _
    rw [show ‖u p‖ ^ 2 - ‖v p‖ ^ 2 = (‖u p‖ - ‖v p‖) * (‖u p‖ + ‖v p‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hdiff : |‖u p‖ - ‖v p‖| ≤ ‖(u - v) p‖ := by
      simpa [lp.coeFn_sub, Pi.sub_apply] using abs_norm_sub_norm_le (u p) (v p)
    exact mul_le_mul_of_nonneg_right hdiff (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
    (fun p ↦ ‖(u - v) p‖) (fun p ↦ ‖u p‖ + ‖v p‖)
  have hsub_sum : ∑ p ∈ P, ‖(u - v) p‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [lp_norm_sq_eq (u - v)]
    exact (lp_summable_sq (u - v)).sum_le_tsum P fun _ _ ↦ sq_nonneg _
  have hu_sum : ∑ p ∈ P, ‖u p‖ ^ 2 ≤ 1 := by
    have hu1 : ‖u‖ ^ 2 = 1 := by simp [u, hφ]
    rw [← hu1, lp_norm_sq_eq u]
    exact (lp_summable_sq u).sum_le_tsum P fun _ _ ↦ sq_nonneg _
  have hv_sum : ∑ p ∈ P, ‖v p‖ ^ 2 ≤ 1 := by
    have hv1 : ‖v‖ ^ 2 = 1 := by simp [v, hψ]
    rw [← hv1, lp_norm_sq_eq v]
    exact (lp_summable_sq v).sum_le_tsum P fun _ _ ↦ sq_nonneg _
  have huv_sum : ∑ p ∈ P, (‖u p‖ + ‖v p‖) ^ 2 ≤ 4 := by
    have hpt2 : ∀ p ∈ P, (‖u p‖ + ‖v p‖) ^ 2 ≤ 2 * ‖u p‖ ^ 2 + 2 * ‖v p‖ ^ 2 := fun p _ ↦ by
      nlinarith [sq_nonneg (‖u p‖ - ‖v p‖)]
    calc ∑ p ∈ P, (‖u p‖ + ‖v p‖) ^ 2
        ≤ ∑ p ∈ P, (2 * ‖u p‖ ^ 2 + 2 * ‖v p‖ ^ 2) := Finset.sum_le_sum hpt2
      _ = 2 * (∑ p ∈ P, ‖u p‖ ^ 2) + 2 * (∑ p ∈ P, ‖v p‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * 1 + 2 * 1 := by linarith
      _ = 4 := by norm_num
  have habs : |∑ p ∈ P, (‖u p‖ ^ 2 - ‖v p‖ ^ 2)| ≤
      ∑ p ∈ P, ‖(u - v) p‖ * (‖u p‖ + ‖v p‖) :=
    (Finset.abs_sum_le_sum_abs _ P).trans (Finset.sum_le_sum hpt)
  have hsq : |∑ p ∈ P, (‖u p‖ ^ 2 - ‖v p‖ ^ 2)| ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
    calc |∑ p ∈ P, (‖u p‖ ^ 2 - ‖v p‖ ^ 2)| ^ 2
        ≤ (∑ p ∈ P, ‖(u - v) p‖ * (‖u p‖ + ‖v p‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ p ∈ P, ‖(u - v) p‖ ^ 2) * ∑ p ∈ P, (‖u p‖ + ‖v p‖) ^ 2 := hcs
      _ ≤ ‖u - v‖ ^ 2 * 4 :=
          mul_le_mul hsub_sum huv_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (2 * ‖u - v‖) ^ 2 := by ring
  nlinarith [abs_nonneg (∑ p ∈ P, (‖u p‖ ^ 2 - ‖v p‖ ^ 2)), norm_nonneg (u - v)]

/-! ### 2. Finite unit-sphere net and recursive Liouville 3-adic counterexample -/

private noncomputable def unitCoinL : CoinHilbert :=
  EuclideanSpace.single Chirality.L 1

private lemma norm_unitCoinL : ‖unitCoinL‖ = 1 := by
  rw [unitCoinL, PiLp.norm_single, norm_one]

private lemma exists_unit_sphere_net :
    ∃ F : Finset CoinHilbert, unitCoinL ∈ F ∧ (∀ ψ ∈ F, ‖ψ‖ = 1) ∧
      ∀ φ : CoinHilbert, ‖φ‖ = 1 → ∃ ψ ∈ F, ‖φ - ψ‖ < 1 / 16 := by
  have : ProperSpace CoinHilbert := FiniteDimensional.proper_rclike ℂ CoinHilbert
  have hcomp : IsCompact (Metric.sphere (0 : CoinHilbert) 1) := isCompact_sphere 0 1
  obtain ⟨t, hts, htfin, htcov⟩ :=
    finite_cover_balls_of_compact hcomp (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨insert unitCoinL htfin.toFinset, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hmem
    · exact norm_unitCoinL
    · exact mem_sphere_zero_iff_norm.mp (hts (htfin.mem_toFinset.mp hmem))
  · intro φ hφ
    have hmem : φ ∈ Metric.sphere (0 : CoinHilbert) 1 := mem_sphere_zero_iff_norm.mpr hφ
    obtain ⟨ψ, hψt, hball⟩ := Set.mem_iUnion₂.mp (htcov hmem)
    refine ⟨ψ, Finset.mem_insert_of_mem (htfin.mem_toFinset.mpr hψt), ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hball

private noncomputable def coinNet : Finset CoinHilbert :=
  Classical.choose exists_unit_sphere_net

private lemma unitCoinL_mem_coinNet : unitCoinL ∈ coinNet :=
  (Classical.choose_spec exists_unit_sphere_net).1

private lemma norm_eq_one_of_mem_coinNet {ψ : CoinHilbert} (hψ : ψ ∈ coinNet) : ‖ψ‖ = 1 :=
  (Classical.choose_spec exists_unit_sphere_net).2.1 ψ hψ

private lemma exists_mem_coinNet_dist {φ : CoinHilbert} (hφ : ‖φ‖ = 1) :
    ∃ ψ ∈ coinNet, ‖φ - ψ‖ < 1 / 16 :=
  (Classical.choose_spec exists_unit_sphere_net).2.2 φ hφ

private lemma uniform_ballistic_tail_on_net (p e : ℕ) (he : 1 ≤ e) :
    ∃ v : ℝ, 0 < v ∧ ∃ N : ℕ, ∀ ψ ∈ coinNet, ∀ t : ℕ, N ≤ t →
      (1 / 2 : ℝ) ≤ ∑' n : ℤ,
        if v * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ n t else 0 := by
  classical
  have hq3 : 3 ≤ 3 ^ e := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hqodd : Odd (3 ^ e) := (by decide : Odd 3).pow
  have hEx : ∀ ψ : coinNet,
      ∃ v : ℝ, 0 < v ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → (1 / 2 : ℝ) ≤ ∑' n : ℤ,
        if v * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ.1 n t else 0 :=
    fun ψ ↦ periodic_inhomWalkWC_ballistic_tail p (3 ^ e) hq3 hqodd ψ.1
      (norm_eq_one_of_mem_coinNet ψ.2)
  let vOf (ψ : coinNet) : ℝ := Classical.choose (hEx ψ)
  let NOf (ψ : coinNet) : ℕ := Classical.choose (Classical.choose_spec (hEx ψ)).2
  let vs : Finset ℝ := coinNet.attach.image vOf
  let Ns : Finset ℕ := coinNet.attach.image NOf
  have hnet : (coinNet.attach : Finset coinNet).Nonempty :=
    ⟨⟨unitCoinL, unitCoinL_mem_coinNet⟩, Finset.mem_attach _ _⟩
  have hvs : vs.Nonempty := hnet.image vOf
  have hNs : Ns.Nonempty := hnet.image NOf
  refine ⟨vs.min' hvs, ?_, Ns.max' hNs, ?_⟩
  · obtain ⟨ψ, _, hψ⟩ := Finset.mem_image.mp (Finset.min'_mem vs hvs)
    rw [← hψ]
    exact (Classical.choose_spec (hEx ψ)).1
  · intro ψ hψ t ht
    have hv_le : vs.min' hvs ≤ vOf ⟨ψ, hψ⟩ :=
      Finset.min'_le vs _ (Finset.mem_image_of_mem vOf (Finset.mem_attach _ ⟨ψ, hψ⟩))
    have hN_le : NOf ⟨ψ, hψ⟩ ≤ Ns.max' hNs :=
      Finset.le_max' Ns _ (Finset.mem_image_of_mem NOf (Finset.mem_attach _ ⟨ψ, hψ⟩))
    have hspec :=
      (Classical.choose_spec (Classical.choose_spec (hEx ⟨ψ, hψ⟩)).2) t (hN_le.trans ht)
    have hle : ∀ n : ℤ,
        (if vOf ⟨ψ, hψ⟩ * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ n t else 0) ≤
        (if vs.min' hvs * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ n t else 0) := by
      intro n
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ((mul_le_mul_of_nonneg_right hv_le (Nat.cast_nonneg t)).trans h1) h2
      · exact posProb_nonneg _ _ _ _
      · exact le_rfl
    have hsum1 : Summable (fun n : ℤ ↦
        if vOf ⟨ψ, hψ⟩ * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ n t else 0) :=
      (summable_posProb _ ψ t).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg _ _ _ _])
    have hsum2 : Summable (fun n : ℤ ↦
        if vs.min' hvs * (t : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC ((p : ℝ) / ((3 ^ e : ℕ) : ℝ)) 0) ψ n t else 0) :=
      (summable_posProb _ ψ t).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg _ _ _ _])
    exact hspec.trans (hsum1.tsum_le_tsum hle hsum2)

private noncomputable def stepVel (p e : ℕ) : ℝ :=
  if he : 1 ≤ e then Classical.choose (uniform_ballistic_tail_on_net p e he) else 1

private noncomputable def stepN (p e : ℕ) : ℕ :=
  if he : 1 ≤ e then
    Classical.choose (Classical.choose_spec (uniform_ballistic_tail_on_net p e he)).2
  else 0

private lemma stepVel_eq {p e : ℕ} (he : 1 ≤ e) :
    stepVel p e = Classical.choose (uniform_ballistic_tail_on_net p e he) := by
  dsimp only [stepVel]
  split_ifs
  rfl

private lemma stepN_eq {p e : ℕ} (he : 1 ≤ e) :
    stepN p e =
      Classical.choose (Classical.choose_spec (uniform_ballistic_tail_on_net p e he)).2 := by
  dsimp only [stepN]
  split_ifs
  rfl

private noncomputable def stepTime (p e k : ℕ) : ℕ :=
  max (stepN p e) (max (k + 2) (Nat.ceil ((1 / stepVel p e) ^ (k + 2))))

private noncomputable def stepNext (k : ℕ) (ep : ℕ × ℕ) : ℕ × ℕ :=
  let t := stepTime ep.2 ep.1 k
  let e' := max (ep.1 + k + 2) (512 * (t + 1) ^ 2)
  (e', ep.2 * 3 ^ (e' - ep.1) + 1)

private noncomputable def liouvilleSeq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => stepNext k (liouvilleSeq k)

private noncomputable def liouvilleExp (k : ℕ) : ℕ := (liouvilleSeq k).1
private noncomputable def liouvilleNum (k : ℕ) : ℕ := (liouvilleSeq k).2
private noncomputable def liouvilleTime (k : ℕ) : ℕ :=
  stepTime (liouvilleNum k) (liouvilleExp k) k
private noncomputable def liouvilleVel (k : ℕ) : ℝ :=
  stepVel (liouvilleNum k) (liouvilleExp k)
private noncomputable def liouvilleAlpha : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp j)

private lemma lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc n + 1 ≤ 3 ^ n := ih
      _ < 3 * 3 ^ n := by omega
      _ = 3 ^ (n + 1) := by ring

private lemma liouvilleExp_succ_ge_add (k : ℕ) :
    liouvilleExp k + k + 2 ≤ liouvilleExp (k + 1) := by
  change liouvilleExp k + k + 2 ≤
    max (liouvilleExp k + k + 2) (512 * (liouvilleTime k + 1) ^ 2)
  exact le_max_left _ _

private lemma liouvilleExp_succ_ge_sq (k : ℕ) :
    512 * (liouvilleTime k + 1) ^ 2 ≤ liouvilleExp (k + 1) := by
  change 512 * (liouvilleTime k + 1) ^ 2 ≤
    max (liouvilleExp k + k + 2) (512 * (liouvilleTime k + 1) ^ 2)
  exact le_max_right _ _

private lemma liouvilleExp_ge_add_one (k : ℕ) : k + 1 ≤ liouvilleExp k := by
  induction k with
  | zero => simp [liouvilleExp, liouvilleSeq]
  | succ k ih =>
    have hstep := liouvilleExp_succ_ge_add k
    omega

private lemma one_le_liouvilleExp (k : ℕ) : 1 ≤ liouvilleExp k := by
  have := liouvilleExp_ge_add_one k
  omega

private lemma liouvilleNum_succ (k : ℕ) :
    liouvilleNum (k + 1) =
      liouvilleNum k * 3 ^ (liouvilleExp (k + 1) - liouvilleExp k) + 1 := by
  rfl

private lemma liouvilleVel_pos (k : ℕ) : 0 < liouvilleVel k := by
  have he : 1 ≤ liouvilleExp k := one_le_liouvilleExp k
  dsimp only [liouvilleVel]
  rw [stepVel_eq he]
  exact (Classical.choose_spec (uniform_ballistic_tail_on_net (liouvilleNum k)
    (liouvilleExp k) he)).1

private lemma liouvilleTime_ge_add_two (k : ℕ) : k + 2 ≤ liouvilleTime k :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private lemma liouvilleTime_ge_pow_inv_vel (k : ℕ) :
    (1 / liouvilleVel k) ^ (k + 2) ≤ (liouvilleTime k : ℝ) := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)

private lemma liouville_tail_ge_half (k : ℕ) {ψ : CoinHilbert} (hψ : ψ ∈ coinNet) :
    (1 / 2 : ℝ) ≤ ∑' n : ℤ,
      if liouvilleVel k * (liouvilleTime k : ℝ) ≤ |(n : ℝ)| then
        posProb (inhomWalkWC ((liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k)) 0) ψ n
          (liouvilleTime k)
      else 0 := by
  have he : 1 ≤ liouvilleExp k := one_le_liouvilleExp k
  have hN : stepN (liouvilleNum k) (liouvilleExp k) ≤ liouvilleTime k := le_max_left _ _
  rw [stepN_eq he] at hN
  have hspec := (Classical.choose_spec (Classical.choose_spec
    (uniform_ballistic_tail_on_net (liouvilleNum k) (liouvilleExp k) he)).2) ψ hψ
    (liouvilleTime k) hN
  simpa [liouvilleVel, stepVel_eq he, Nat.cast_pow] using hspec

private lemma liouvilleNum_div_eq_sum (k : ℕ) :
    (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k) =
      ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp j) := by
  induction k with
  | zero => simp [liouvilleNum, liouvilleExp, liouvilleSeq]
  | succ k ih =>
    have hle : liouvilleExp k ≤ liouvilleExp (k + 1) := by
      have := liouvilleExp_succ_ge_add k
      omega
    have hsplit : (3 : ℝ) ^ (liouvilleExp (k + 1)) =
        (3 : ℝ) ^ (liouvilleExp k) * (3 : ℝ) ^ (liouvilleExp (k + 1) - liouvilleExp k) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [Finset.sum_range_succ, ← ih, liouvilleNum_succ]
    push_cast
    rw [add_div, hsplit]
    have h3 : (3 : ℝ) ^ (liouvilleExp (k + 1) - liouvilleExp k) ≠ 0 := by positivity
    field_simp [h3]

private lemma summable_liouville_series :
    Summable (fun j : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp j)) := by
  have hgeom : Summable (fun j : ℕ ↦ (1 / 3 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hj : j ≤ liouvilleExp j := by
    have := liouvilleExp_ge_add_one j
    omega
  rw [one_div, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj)

private lemma liouvilleExp_shift_ge (k j : ℕ) :
    liouvilleExp (k + 1) + j ≤ liouvilleExp (j + (k + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := liouvilleExp_succ_ge_add (j + (k + 1))
    rw [show j + 1 + (k + 1) = (j + (k + 1)) + 1 by omega]
    omega

private lemma liouvilleAlpha_sub_pos_and_le (k : ℕ) :
    0 < liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k) ∧
      liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k) ≤
        2 / (3 : ℝ) ^ (liouvilleExp (k + 1)) := by
  have hsplit := summable_liouville_series.sum_add_tsum_nat_add (k + 1)
  have hdiff : liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k) =
      ∑' j : ℕ, (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (j + (k + 1))) := by
    rw [liouvilleNum_div_eq_sum]
    change (∑' j : ℕ, (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp j)) - _ = _
    rw [← hsplit, add_sub_cancel_left]
  have hshift_sum :
      Summable (fun j : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (j + (k + 1)))) :=
    summable_liouville_series.comp_injective fun _ _ h ↦ by omega
  rw [hdiff]
  constructor
  · have h0 : (0 : ℝ) < (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (0 + (k + 1))) := by positivity
    have hle : (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (0 + (k + 1))) ≤
        ∑' j : ℕ, (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (j + (k + 1))) :=
      hshift_sum.le_tsum 0 fun _ _ ↦ by positivity
    linarith
  · have hmaj :
        Summable (fun j : ℕ ↦ (1 / (3 : ℝ) ^ (liouvilleExp (k + 1))) * (1 / 3 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm : ∀ j : ℕ, (1 : ℝ) / (3 : ℝ) ^ (liouvilleExp (j + (k + 1))) ≤
        (1 / (3 : ℝ) ^ (liouvilleExp (k + 1))) * (1 / 3 : ℝ) ^ j := by
      intro j
      rw [one_div, one_div, one_div, inv_pow, ← mul_inv, ← pow_add]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (liouvilleExp_shift_ge k j))
    have hts := hshift_sum.tsum_le_tsum hterm hmaj
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hts
    have hval : (1 / (3 : ℝ) ^ (liouvilleExp (k + 1))) * (1 - 1 / 3 : ℝ)⁻¹ =
        (3 / 2 : ℝ) / (3 : ℝ) ^ (liouvilleExp (k + 1)) := by ring
    rw [hval] at hts
    have h32 : (3 / 2 : ℝ) / (3 : ℝ) ^ (liouvilleExp (k + 1)) ≤
        2 / (3 : ℝ) ^ (liouvilleExp (k + 1)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hts.trans h32

private lemma irrational_liouvilleAlpha : Irrational liouvilleAlpha := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  let k : ℕ := 2 * b.natAbs
  obtain ⟨hpos, hle⟩ := liouvilleAlpha_sub_pos_and_le k
  let m : ℤ := a * (3 : ℤ) ^ (liouvilleExp k) - (liouvilleNum k : ℤ) * b
  have hm_eq : (m : ℝ) =
      (b : ℝ) * (3 : ℝ) ^ (liouvilleExp k) *
        (liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k)) := by
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    push_cast [m]
    rw [hab]
    field_simp [hbR]
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hzero : (b : ℝ) * (3 : ℝ) ^ (liouvilleExp k) *
        (liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k)) = 0 := by
      simpa [hm0] using hm_eq.symm
    rcases mul_eq_zero.mp hzero with hmul | hdiff0
    · rcases mul_eq_zero.mp hmul with hb0 | hpow0
      · exact hb (Int.cast_eq_zero.mp hb0)
      · exact (by positivity : (0 : ℝ) < (3 : ℝ) ^ (liouvilleExp k)).ne' hpow0
    · exact hpos.ne' hdiff0
  have hm_abs_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    have hm1 : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm_ne)
    have hcast : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      rfl
    rw [hcast]
    exact_mod_cast hm1
  have hm_abs_le : |(m : ℝ)| ≤ 2 * (b.natAbs : ℝ) / (3 : ℝ) ^ (k + 2) := by
    have hpow_ge : (3 : ℝ) ^ (liouvilleExp k) * (3 : ℝ) ^ (k + 2) ≤
        (3 : ℝ) ^ (liouvilleExp (k + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (liouvilleExp_succ_ge_add k)
    have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      rfl
    rw [hm_eq, abs_mul, abs_mul, hb_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (liouvilleExp k)),
      abs_of_pos hpos]
    calc (b.natAbs : ℝ) * (3 : ℝ) ^ (liouvilleExp k) *
          (liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k))
        ≤ (b.natAbs : ℝ) * (3 : ℝ) ^ (liouvilleExp k) *
            (2 / (3 : ℝ) ^ (liouvilleExp (k + 1))) := by gcongr
      _ ≤ (b.natAbs : ℝ) * (3 : ℝ) ^ (liouvilleExp k) *
            (2 / ((3 : ℝ) ^ (liouvilleExp k) * (3 : ℝ) ^ (k + 2))) := by gcongr
      _ = 2 * (b.natAbs : ℝ) / (3 : ℝ) ^ (k + 2) := by
          have h3k : (3 : ℝ) ^ (liouvilleExp k) ≠ 0 := by positivity
          field_simp [h3k]
  have hlt1 : 2 * (b.natAbs : ℝ) / (3 : ℝ) ^ (k + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have hnat : 2 * b.natAbs < 3 ^ (k + 2) :=
      lt_of_le_of_lt (by simp [k]) (lt_three_pow (k + 2))
    exact_mod_cast hnat
  linarith

private lemma liouville_approx_bound (k : ℕ) :
    12 * (liouvilleTime k : ℝ) ^ 2 *
      |liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k)| < 1 / 16 := by
  obtain ⟨hpos, hle⟩ := liouvilleAlpha_sub_pos_and_le k
  have hexp_ge : 512 * (liouvilleTime k + 1) ^ 2 ≤ 3 ^ (liouvilleExp (k + 1)) :=
    (liouvilleExp_succ_ge_sq k).trans (lt_three_pow _).le
  have ht_sq : (liouvilleTime k : ℝ) ^ 2 ≤ ((liouvilleTime k + 1 : ℕ) : ℝ) ^ 2 := by
    gcongr
    exact_mod_cast Nat.le_succ (liouvilleTime k)
  have ht_le : (liouvilleTime k : ℝ) ^ 2 ≤ (3 : ℝ) ^ (liouvilleExp (k + 1)) / 512 := by
    have hcast : 512 * ((liouvilleTime k + 1 : ℕ) : ℝ) ^ 2 ≤
        (3 : ℝ) ^ (liouvilleExp (k + 1)) := by
      exact_mod_cast hexp_ge
    linarith
  rw [abs_of_pos hpos]
  calc 12 * (liouvilleTime k : ℝ) ^ 2 *
        (liouvilleAlpha - (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k))
      ≤ 12 * ((3 : ℝ) ^ (liouvilleExp (k + 1)) / 512) *
          (2 / (3 : ℝ) ^ (liouvilleExp (k + 1))) := by gcongr
    _ = 3 / 64 := by
        have h3 : (3 : ℝ) ^ (liouvilleExp (k + 1)) ≠ 0 := by positivity
        field_simp [h3]
        norm_num
    _ < 1 / 16 := by norm_num

private lemma rpow_eta_le_vel_mul_time {k : ℕ} {η : ℝ} (hη1 : η < 1)
    (hk : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 - η) :
    1 * (liouvilleTime k : ℝ) ^ η ≤ liouvilleVel k * (liouvilleTime k : ℝ) := by
  set t : ℝ := (liouvilleTime k : ℝ)
  set v : ℝ := liouvilleVel k
  have hv : 0 < v := liouvilleVel_pos k
  have ht1 : 1 ≤ t := by
    have : 2 ≤ liouvilleTime k := le_trans (by omega) (liouvilleTime_ge_add_two k)
    dsimp only [t]
    exact_mod_cast (by omega : 1 ≤ liouvilleTime k)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h1eta : 0 ≤ 1 - η := by linarith
  have hinv_le : 1 / v ≤ t ^ (1 - η) := by
    by_cases hv1 : 1 ≤ v
    · have h1v : 1 / v ≤ 1 := (div_le_one hv).mpr hv1
      exact h1v.trans (Real.one_le_rpow ht1 h1eta)
    · push Not at hv1
      have h1v_pos : 0 < 1 / v := by positivity
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have heq_root : ((1 / v) ^ (k + 2)) ^ (1 / ((k + 2 : ℕ) : ℝ)) = 1 / v := by
        rw [← Real.rpow_natCast (1 / v) (k + 2), ← Real.rpow_mul h1v_pos.le,
          mul_one_div_cancel hkpos.ne', Real.rpow_one]
      have hstep1 : 1 / v ≤ t ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
        rw [← heq_root]
        exact Real.rpow_le_rpow (by positivity) (liouvilleTime_ge_pow_inv_vel k) (by positivity)
      exact hstep1.trans (Real.rpow_le_rpow_of_exponent_le ht1 hk)
  have hmul : t ^ η * (1 / v) ≤ t ^ η * t ^ (1 - η) :=
    mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg htpos.le _)
  rw [← Real.rpow_add htpos, show η + (1 - η) = 1 by ring, Real.rpow_one] at hmul
  calc 1 * t ^ η = v * (t ^ η * (1 / v)) := by field_simp [hv.ne']
    _ ≤ v * t := mul_le_mul_of_nonneg_left hmul hv.le

/-! ### 3. Refutation of irrational localization and non-vacuity -/

/-- There exists an irrational parameter `α` for which `inhomWalkWC α 0` fails to localize at
every `t^η` scale (`0 < η < 1`) and for every normalized initial coin state `φ`. -/
theorem exists_irrational_delocalized_inhomWalkWC :
    ∃ α : ℝ, Irrational α ∧
      ∀ (φ : CoinHilbert) (hφ : ‖φ‖ = 1) (η : ℝ), 0 < η → η < 1 →
        ¬ Tendsto (scaledPosLaw (inhomWalkWC α 0) hφ η) atTop (𝓝 (diracProba (0 : ℝ))) := by
  refine ⟨liouvilleAlpha, irrational_liouvilleAlpha, fun φ hφ η _hη0 hη1 htend ↦ ?_⟩
  rw [tendsto_scaledPosLaw_diracProba_zero_iff] at htend
  obtain ⟨ψ, hψ_mem, hφψ⟩ := exists_mem_coinNet_dist hφ
  have hψ : ‖ψ‖ = 1 := norm_eq_one_of_mem_coinNet hψ_mem
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hη1)
  have hlim := htend 1 zero_lt_one
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 4) (by norm_num)
  let k : ℕ := max K T
  have hk_eta : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 - η := by
    have hKle : ((K + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K + 1 ≤ k + 2)
    have h1 : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by simpa using hKle)
    exact h1.trans hK.le
  have ht_ge : T ≤ liouvilleTime k :=
    le_trans (le_trans (le_max_right K T) (by omega : k ≤ k + 2)) (liouvilleTime_ge_add_two k)
  have hsmall := hT (liouvilleTime k) ht_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ by
    split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl])] at hsmall
  let α_k : ℝ := (liouvilleNum k : ℝ) / (3 : ℝ) ^ (liouvilleExp k)
  let t_k : ℕ := liouvilleTime k
  let T_α : ℝ := ∑' n : ℤ, if 1 * (t_k : ℝ) ^ η ≤ |(n : ℝ)| then
    posProb (inhomWalkWC liouvilleAlpha 0) φ n t_k else 0
  let T_k : ℝ := ∑' n : ℤ, if 1 * (t_k : ℝ) ^ η ≤ |(n : ℝ)| then
    posProb (inhomWalkWC α_k 0) ψ n t_k else 0
  have hTk_ge : (1 / 2 : ℝ) ≤ T_k := by
    have hvel := rpow_eta_le_vel_mul_time hη1 hk_eta
    have hle : ∀ n : ℤ,
        (if liouvilleVel k * (t_k : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC α_k 0) ψ n t_k else 0) ≤
        (if 1 * (t_k : ℝ) ^ η ≤ |(n : ℝ)| then
          posProb (inhomWalkWC α_k 0) ψ n t_k else 0) := by
      intro n
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hvel.trans h1) h2
      · exact posProb_nonneg _ _ _ _
      · exact le_rfl
    have hsum1 : Summable (fun n : ℤ ↦
        if liouvilleVel k * (t_k : ℝ) ≤ |(n : ℝ)| then
          posProb (inhomWalkWC α_k 0) ψ n t_k else 0) :=
      (summable_posProb _ ψ t_k).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg _ _ _ _])
    have hsum2 : Summable (fun n : ℤ ↦
        if 1 * (t_k : ℝ) ^ η ≤ |(n : ℝ)| then
          posProb (inhomWalkWC α_k 0) ψ n t_k else 0) :=
      (summable_posProb _ ψ t_k).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact posProb_nonneg _ _ _ _])
    exact (liouville_tail_ge_half k hψ_mem).trans (hsum1.tsum_le_tsum hle hsum2)
  have hdiff_walk :
      ‖(inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet φ) -
        (inhomWalkWC α_k 0 ^ t_k) (originKet ψ)‖ < 1 / 8 := by
    have h1 :
        ‖(inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet φ) -
          (inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet ψ)‖ < 1 / 16 := by
      have hsub : originKet φ - originKet ψ = originKet (φ - ψ) := by
        ext ⟨n, ξ⟩
        simp only [lp.coeFn_sub, Pi.sub_apply, originKet_apply]
        by_cases hn : n = 0 <;> simp [hn]
      rw [← map_sub, hsub, LinearIsometryEquiv.norm_map, norm_originKet]
      exact hφψ
    have h2 :
        ‖(inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet ψ) -
          (inhomWalkWC α_k 0 ^ t_k) (originKet ψ)‖ < 1 / 16 := by
      have hb := norm_iter_inhomWalkWC_sub_le liouvilleAlpha α_k ψ t_k
      rw [hψ, mul_one] at hb
      exact hb.trans_lt (liouville_approx_bound k)
    have htri := norm_add_le
      ((inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet φ) -
        (inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet ψ))
      ((inhomWalkWC liouvilleAlpha 0 ^ t_k) (originKet ψ) -
        (inhomWalkWC α_k 0 ^ t_k) (originKet ψ))
    rw [sub_add_sub_cancel] at htri
    linarith
  have htail_diff : |T_α - T_k| < 1 / 4 := by
    have hb := tail_posProb_sub_le (inhomLocalUnitary liouvilleAlpha 0) (inhomLocalUnitary α_k 0)
      hφ hψ (1 * (t_k : ℝ) ^ η) t_k
    simp only [← inhomWalkWC_def] at hb
    linarith
  have hTα_ge : (1 / 4 : ℝ) < T_α := by
    have := abs_sub_lt_iff.mp htail_diff
    linarith
  exact absurd hsmall (not_lt.mpr hTα_ge.le)

/-- Formal refutation of the universal irrational localization claim in Theorem 1
(`proceeding_qw8.tex:85-98`, equation `\label{limit}`) on `0 < η < 1`. -/
theorem theorem1_irrational_disproof :
    ¬ (∀ (α : ℝ), Irrational α → ∀ (φ : CoinHilbert) (hφ : ‖φ‖ = 1) (η : ℝ),
      0 < η → Tendsto (scaledPosLaw (inhomWalkWC α 0) hφ η) atTop
        (𝓝 (diracProba (0 : ℝ)))) := by
  intro hall
  obtain ⟨α, hα, hno⟩ := exists_irrational_delocalized_inhomWalkWC
  exact hno unitCoinL norm_unitCoinL (1 / 2) (by norm_num) (by norm_num)
    (hall α hα unitCoinL norm_unitCoinL (1 / 2) (by norm_num))

/-- Formal refutation of the literal combined statement of Theorem 1 (`proceeding_qw8.tex:85-98`,
equation `\label{limit}`): the universal weak-limit claim over all irrational `α` and special
rational `α = P / (4Q)` (`P` odd, `Q > 0`, `Nat.Coprime P.natAbs Q`) fails on `0 < η < 1`. -/
theorem theorem1_disproof :
    ¬ (∀ (α : ℝ),
        (Irrational α ∨ ∃ (P : ℤ) (Q : ℕ), Odd P ∧ 0 < Q ∧ Nat.Coprime P.natAbs Q ∧
          α = (P : ℝ) / (4 * (Q : ℝ))) →
        ∀ (φ : CoinHilbert) (hφ : ‖φ‖ = 1) (η : ℝ), 0 < η →
          Tendsto (scaledPosLaw (inhomWalkWC α 0) hφ η) atTop (𝓝 (diracProba (0 : ℝ)))) := by
  intro hall
  exact theorem1_irrational_disproof fun α hα φ hφ η hη ↦
    hall α (Or.inl hα) φ hφ η hη

/-- For every fixed normalized initial coin state `φ` and scaling exponent `η ∈ (0, 1)`,
localization (`\label{limit}`, `proceeding_qw8.tex:85-98`) fails for some irrational slope `α`. -/
theorem theorem1_irrational_disproof_for_coin (φ : CoinHilbert) (hφ : ‖φ‖ = 1)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ¬ (∀ α : ℝ, Irrational α →
      Tendsto (scaledPosLaw (inhomWalkWC α 0) hφ η) atTop (𝓝 (diracProba (0 : ℝ)))) := by
  intro hall
  obtain ⟨α, hα, hno⟩ := exists_irrational_delocalized_inhomWalkWC
  exact hno φ hφ η hη0 hη1 (hall α hα)

/-- Non-vacuity witness for the standing assumptions of Theorem 1 (`\label{inhom}`,
`proceeding_qw8.tex:85-98`): there exist an irrational `α`, unit coin state `φ`, and `η ∈ (0, 1)`
satisfying the sitewise coin unitarity relations. -/
theorem theorem1_irrational_standing_nonvacuous :
    ∃ (α : ℝ) (φ : CoinHilbert) (η : ℝ),
      Irrational α ∧
      IsSiteUnitaryCoin
        (fun m ↦ (Real.cos (inhomAngle α 0 m) : ℂ))
        (fun m ↦ -(Real.sin (inhomAngle α 0 m) : ℂ))
        (fun m ↦ (Real.sin (inhomAngle α 0 m) : ℂ))
        (fun m ↦ (Real.cos (inhomAngle α 0 m) : ℂ)) ∧
      ‖φ‖ = 1 ∧ 0 < η ∧ η < 1 := by
  obtain ⟨α, hα, _⟩ := exists_irrational_delocalized_inhomWalkWC
  exact ⟨α, unitCoinL, 1 / 2, hα, isSiteUnitaryCoin_inhom α 0,
    norm_unitCoinL, by norm_num, by norm_num⟩

end Papers.arxiv_1104_2010
