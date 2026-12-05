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

public import Papers.arxiv_1104_2010.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Int.Basic

/-!
# Reflection Barriers, Confined Finite Subspaces, and Proved Cases of Theorem 1

Formalizes reflection walls `cos(2π α n + 2π θ) = 0`, interval confinement for `WC`, the
`4Q`-dimensional reduced subspaces and unitary matrices `cwMatrixPQ` / `confinedWCMatrixPQ` for
special rationals `α = P / (4Q)` (`P` odd, `Q > 0`), the proved branches of Theorem 1, and
finite confinement at `α = 1/3`, `θ = (2m - 1)/12` from Figure 1.

## Main declarations

- `Papers.arxiv_1104_2010.IsReflectionWall`, `cos_inhomAngle_rational_posQ`,
  `cos_inhomAngle_rational_negQ`, `sin_inhomAngle_rational_posQ`, `sin_inhomAngle_rational_negQ`,
  `not_isReflectionWall_rational_interior`, `exists_reflectionWalls_one_third`.
- `Papers.arxiv_1104_2010.inConfinedWC`, `iter_inhomWalkWC_confined`,
  `posProb_inhomWalkWC_eq_zero_outside`, `posProb_one_third_confined`,
  `posProb_rational_confined`, `tendsto_scaledPosLaw_diracProba_zero_of_confined`.
- `Papers.arxiv_1104_2010.theorem1_special_rational`, `figure1_localization`,
  `theorem1_superlinear`.
- `Papers.arxiv_1104_2010.CWIndex`, `WCIndex`, `cwEmbed`, `wcEmbed`, `cwToWCIndexEquiv`,
  `shiftOperator_cwEmbed`, `cwMatrix`, `cwMatrixPQ`, `cwMatrix_mulVec_apply`,
  `cwMatrixPQ_mulVec_apply`, `cwMatrixPQ_mem_unitaryGroup`, `inhomWalkCW_cwEmbed`,
  `confinedWCMatrixPQ`, `inhomWalkWC_wcEmbed`, `hasEigenvalue_cwMatrixPQ_iff_confinedWCMatrixPQ`,
  `hasEigenvalue_cwMatrixPQ_imp_inhomWalkWC`, `hasEigenvalue_cwMatrixPQ_imp_inhomWalkCW`.

## Source correspondence

- Lines 85–98: Theorem 1 for special rationals `α = P/(4Q)` (`η > 0`) and for
  all `α, θ ∈ ℝ` in the superlinear regime `η > 1`.
- Lines 100–111: reflection barriers and finite confinement at `α = 1/3`,
  `θ = (2m - 1)/12` (`m ∈ ℤ`).
- Lines 128–161: `4Q`-dimensional `CW` and `WC` subspaces,
  intertwining of `inhomWalkCW` and `inhomWalkWC` with `cwMatrixPQ` and `confinedWCMatrixPQ`,
  and lifting of matrix eigenvalues to `WalkHilbert`.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ENNReal ComplexConjugate Matrix
open MeasureTheory Filter Topology Matrix

/-! ### Reflection Walls -/

/-- Site `n ∈ ℤ` is a reflection wall for `(α, θ)` when `cos(2π α n + 2π θ) = 0`. -/
def IsReflectionWall (α θ : ℝ) (n : ℤ) : Prop :=
  Real.cos (inhomAngle α θ n) = 0

@[simp]
lemma isReflectionWall_iff (α θ : ℝ) (n : ℤ) :
    IsReflectionWall α θ n ↔ Real.cos (inhomAngle α θ n) = 0 :=
  Iff.rfl

lemma cos_inhomAngle_eq_zero_of_isReflectionWall {α θ : ℝ} {n : ℤ}
    (h : IsReflectionWall α θ n) : Real.cos (inhomAngle α θ n) = 0 :=
  h

lemma inhomAngle_rational_posQ (P : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (Q : ℤ) = (P : ℝ) * Real.pi / 2 := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [inhomAngle_def]
  push_cast
  field_simp [hQ0]
  ring

lemma inhomAngle_rational_negQ (P : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (-(Q : ℤ)) = -((P : ℝ) * Real.pi / 2) := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [inhomAngle_def]
  push_cast
  field_simp [hQ0]
  ring

private lemma odd_pi_div_two_eq {P : ℤ} (hP : Odd P) :
    ∃ k : ℤ, P = 2 * k + 1 ∧ (P : ℝ) * Real.pi / 2 = (k : ℝ) * Real.pi + Real.pi / 2 := by
  obtain ⟨k, rfl⟩ := hP
  refine ⟨k, rfl, ?_⟩
  push_cast
  ring

theorem cos_inhomAngle_rational_posQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (Q : ℤ)) = 0 := by
  obtain ⟨k, _, hk⟩ := odd_pi_div_two_eq hP
  rw [inhomAngle_rational_posQ P hQ, hk, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

theorem cos_inhomAngle_rational_negQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (-(Q : ℤ))) = 0 := by
  rw [inhomAngle_rational_negQ P hQ, Real.cos_neg, ← inhomAngle_rational_posQ P hQ]
  exact cos_inhomAngle_rational_posQ hP hQ

lemma isReflectionWall_rational_posQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    IsReflectionWall ((P : ℝ) / (4 * (Q : ℝ))) 0 (Q : ℤ) :=
  cos_inhomAngle_rational_posQ hP hQ

lemma isReflectionWall_rational_negQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    IsReflectionWall ((P : ℝ) / (4 * (Q : ℝ))) 0 (-(Q : ℤ)) :=
  cos_inhomAngle_rational_negQ hP hQ

private lemma neg_neg_one_zpow_succ (k : ℤ) :
    -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

theorem sin_inhomAngle_rational_posQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (Q : ℤ)) =
      -((-1 : ℝ) ^ ((P + 1) / 2)) := by
  obtain ⟨k, rfl, hk⟩ := odd_pi_div_two_eq hP
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [inhomAngle_rational_posQ (2 * k + 1) hQ, hk, Real.sin_add_pi_div_two,
    Real.cos_int_mul_pi, hdiv, neg_neg_one_zpow_succ]

theorem sin_inhomAngle_rational_negQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 (-(Q : ℤ))) =
      (-1 : ℝ) ^ ((P + 1) / 2) := by
  rw [inhomAngle_rational_negQ P hQ, Real.sin_neg, ← inhomAngle_rational_posQ P hQ,
    sin_inhomAngle_rational_posQ hP hQ, neg_neg]

theorem not_isReflectionWall_rational_interior {P : ℤ} {Q : ℕ} (hQ : 0 < Q)
    (hcop : Nat.Coprime P.natAbs Q) {n : ℤ} (hlo : -(Q : ℤ) < n) (hhi : n < (Q : ℤ)) :
    ¬ IsReflectionWall ((P : ℝ) / (4 * (Q : ℝ))) 0 n := by
  intro hwall
  rw [isReflectionWall_iff, Real.cos_eq_zero_iff] at hwall
  obtain ⟨k, hk⟩ := hwall
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [inhomAngle_def] at hk
  have hreal : ((P * n : ℤ) : ℝ) = (((2 * k + 1) * (Q : ℤ) : ℤ) : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 :
        (2 * Real.pi * ((P : ℝ) / (4 * (Q : ℝ))) * (n : ℝ) + 2 * Real.pi * 0) *
          (2 * (Q : ℝ)) / Real.pi =
          ((2 * (k : ℝ) + 1) * Real.pi / 2) * (2 * (Q : ℝ)) / Real.pi := by
      rw [hk]
    have hclear : (P : ℝ) * (n : ℝ) = (2 * (k : ℝ) + 1) * (Q : ℝ) := by
      field_simp [hQ0, hpi] at h1
      linarith
    push_cast
    exact hclear
  have hint : P * n = (2 * k + 1) * (Q : ℤ) := Int.cast_injective hreal
  have hdvd : (Q : ℤ) ∣ P * n := ⟨2 * k + 1, by linarith⟩
  have hcopZ : IsCoprime (Q : ℤ) P :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop.symm)
  have hdvd_n : (Q : ℤ) ∣ n := hcopZ.dvd_of_dvd_mul_left hdvd
  obtain ⟨m, rfl⟩ := hdvd_n
  have hm0 : m = 0 := by nlinarith
  subst hm0
  simp only [mul_zero] at hint
  have hQne : (Q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hQ.ne'
  have hk0 : 2 * k + 1 = 0 := (mul_eq_zero.mp hint.symm).resolve_right hQne
  omega

private lemma isReflectionWall_one_third_of_mod {m n : ℤ}
    (hdiv : (6 : ℤ) ∣ 4 * n + 2 * m - 4) :
    IsReflectionWall (1 / 3) ((2 * m - 1 : ℝ) / 12) n := by
  obtain ⟨q, hq⟩ := hdiv
  have hsum : 4 * n + 2 * m - 1 = 6 * q + 3 := by omega
  have hang :
      inhomAngle (1 / 3) ((2 * m - 1 : ℝ) / 12) n = (q : ℝ) * Real.pi + Real.pi / 2 := by
    have hreal : (4 * (n : ℝ) + 2 * (m : ℝ) - 1) = 6 * (q : ℝ) + 3 := by
      exact_mod_cast hsum
    rw [inhomAngle_def]
    calc
      2 * Real.pi * (1 / 3) * (n : ℝ) + 2 * Real.pi * ((2 * (m : ℝ) - 1) / 12)
          = (4 * (n : ℝ) + 2 * (m : ℝ) - 1) * Real.pi / 6 := by ring
      _ = (6 * (q : ℝ) + 3) * Real.pi / 6 := by rw [hreal]
      _ = (q : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [isReflectionWall_iff, hang, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

theorem exists_reflectionWalls_one_third (m : ℤ) :
    ∃ a b : ℤ,
      -3 ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ 3 ∧
        IsReflectionWall (1 / 3) ((2 * m - 1 : ℝ) / 12) a ∧
        IsReflectionWall (1 / 3) ((2 * m - 1 : ℝ) / 12) b := by
  have hm : ∃ k : ℤ, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩
  rcases hm with ⟨k, rfl | rfl | rfl⟩
  · refine ⟨-2, 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact isReflectionWall_one_third_of_mod ⟨k - 2, by ring⟩
    · exact isReflectionWall_one_third_of_mod ⟨k, by ring⟩
  · refine ⟨-1, 2, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact isReflectionWall_one_third_of_mod ⟨k - 1, by ring⟩
    · exact isReflectionWall_one_third_of_mod ⟨k + 1, by ring⟩
  · refine ⟨-3, 3, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact isReflectionWall_one_third_of_mod ⟨k - 2, by ring⟩
    · exact isReflectionWall_one_third_of_mod ⟨k + 2, by ring⟩

/-! ### Interval Confinement and Proved Branches of Theorem 1 -/

/-- Confined `(site, chirality)` index set for `WC` between reflection walls `a < 0 < b`. -/
def inConfinedWC (a b : ℤ) (p : ℤ × Chirality) : Prop :=
  (p.1 = a ∧ p.2 = Chirality.L) ∨ (a < p.1 ∧ p.1 < b) ∨ (p.1 = b ∧ p.2 = Chirality.R)

@[simp]
lemma inConfinedWC_iff (a b : ℤ) (p : ℤ × Chirality) :
    inConfinedWC a b p ↔
      (p.1 = a ∧ p.2 = Chirality.L) ∨ (a < p.1 ∧ p.1 < b) ∨ (p.1 = b ∧ p.2 = Chirality.R) :=
  Iff.rfl

private lemma inhomWalkWC_step_confined {α θ : ℝ} {a b : ℤ} (hab : a < b)
    (ha : IsReflectionWall α θ a) (hb : IsReflectionWall α θ b) {ψ : WalkHilbert}
    (hψ : ∀ p : ℤ × Chirality, ¬ inConfinedWC a b p → ψ p = 0)
    (p : ℤ × Chirality) (hp : ¬ inConfinedWC a b p) :
    inhomWalkWC α θ ψ p = 0 := by
  rcases p with ⟨m, ξ⟩
  rw [inhomWalkWC_apply, inhomCoin_def]
  cases ξ with
  | L =>
    simp at hp
    rw [shiftOperator_apply_L, coinOperator_apply, inhomLocalUnitary_LL, inhomLocalUnitary_LR]
    have hm : m < a ∨ b ≤ m := by omega
    have hR0 : ψ (m + 1, Chirality.R) = 0 := by
      apply hψ
      simp [inConfinedWC_iff]
      omega
    rcases hm with hlt | hge
    · by_cases heq : m + 1 = a
      · rw [heq, cos_inhomAngle_eq_zero_of_isReflectionWall ha, Complex.ofReal_zero, zero_mul,
          zero_add, ← heq, hR0, mul_zero]
      · have hL0 : ψ (m + 1, Chirality.L) = 0 := by
          apply hψ
          simp [inConfinedWC_iff]
          omega
        rw [hL0, hR0, mul_zero, mul_zero, add_zero]
    · have hL0 : ψ (m + 1, Chirality.L) = 0 := by
        apply hψ
        simp [inConfinedWC_iff]
        omega
      rw [hL0, hR0, mul_zero, mul_zero, add_zero]
  | R =>
    simp at hp
    rw [shiftOperator_apply_R, coinOperator_apply, inhomLocalUnitary_RL, inhomLocalUnitary_RR]
    have hm : m ≤ a ∨ b < m := by omega
    have hL0 : ψ (m - 1, Chirality.L) = 0 := by
      apply hψ
      simp [inConfinedWC_iff]
      omega
    rcases hm with hle | hgt
    · have hR0 : ψ (m - 1, Chirality.R) = 0 := by
        apply hψ
        simp [inConfinedWC_iff]
        omega
      rw [hL0, hR0, mul_zero, mul_zero, add_zero]
    · by_cases heq : m - 1 = b
      · rw [heq, cos_inhomAngle_eq_zero_of_isReflectionWall hb, Complex.ofReal_zero, zero_mul,
          add_zero, ← heq, hL0, mul_zero]
      · have hR0 : ψ (m - 1, Chirality.R) = 0 := by
          apply hψ
          simp [inConfinedWC_iff]
          omega
        rw [hL0, hR0, mul_zero, mul_zero, add_zero]

theorem iter_inhomWalkWC_confined {α θ : ℝ} {a b : ℤ} (ha0 : a < 0) (h0b : 0 < b)
    (ha : IsReflectionWall α θ a) (hb : IsReflectionWall α θ b) (φ : CoinHilbert) :
    ∀ (t : ℕ) (p : ℤ × Chirality),
      ¬ inConfinedWC a b p → ((inhomWalkWC α θ ^ t) (originKet φ)) p = 0
  | 0, p, hp => by
    rcases p with ⟨m, ξ⟩
    have hm0 : m ≠ 0 := by
      simp [inConfinedWC_iff] at hp
      omega
    simp [originKet_apply, hm0]
  | t + 1, p, hp => by
    rw [pow_succ']
    change inhomWalkWC α θ ((inhomWalkWC α θ ^ t) (originKet φ)) p = 0
    exact inhomWalkWC_step_confined (lt_trans ha0 h0b) ha hb
      (fun q hq ↦ iter_inhomWalkWC_confined ha0 h0b ha hb φ t q hq) p hp

theorem posProb_inhomWalkWC_eq_zero_outside {α θ : ℝ} {a b : ℤ} (ha0 : a < 0) (h0b : 0 < b)
    (ha : IsReflectionWall α θ a) (hb : IsReflectionWall α θ b) (φ : CoinHilbert)
    {n : ℤ} (hn : n < a ∨ b < n) (t : ℕ) :
    posProb (inhomWalkWC α θ) φ n t = 0 := by
  have hL : ¬ inConfinedWC a b (n, Chirality.L) := by
    simp [inConfinedWC_iff]
    omega
  have hR : ¬ inConfinedWC a b (n, Chirality.R) := by
    simp [inConfinedWC_iff]
    omega
  rw [posProb_def,
    iter_inhomWalkWC_confined ha0 h0b ha hb φ t (n, Chirality.L) hL,
    iter_inhomWalkWC_confined ha0 h0b ha hb φ t (n, Chirality.R) hR]
  simp

theorem posProb_one_third_confined (m : ℤ) (φ : CoinHilbert) {n : ℤ} (hn : 3 < n.natAbs)
    (t : ℕ) :
    posProb (inhomWalkWC (1 / 3) ((2 * m - 1 : ℝ) / 12)) φ n t = 0 := by
  obtain ⟨a, b, ha3, ha0, h0b, hb3, ha, hb⟩ := exists_reflectionWalls_one_third m
  have houtside : n < a ∨ b < n := by omega
  exact posProb_inhomWalkWC_eq_zero_outside ha0 h0b ha hb φ houtside t

theorem posProb_rational_confined (P Q : ℤ) (hP : Odd P) (hQ : Q ≠ 0) (φ : CoinHilbert)
    {n : ℤ} (hn : Q.natAbs < n.natAbs) (t : ℕ) :
    posProb (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0) φ n t = 0 := by
  have hQ0 : 0 < Q.natAbs := Int.natAbs_pos.mpr hQ
  rcases lt_or_gt_of_ne hQ with hneg | hpos
  · have hQcast : (Q.natAbs : ℤ) = -Q := Int.ofNat_natAbs_of_nonpos hneg.le
    have hrat :
        ((P : ℝ) / (4 * (Q : ℝ))) = ((-P : ℤ) : ℝ) / (4 * (Q.natAbs : ℝ)) := by
      have hQr : (Q.natAbs : ℝ) = -(Q : ℝ) := by
        rw [← Int.cast_natCast, hQcast, Int.cast_neg]
      rw [hQr]
      push_cast
      ring
    rw [hrat]
    have houtside : n < -(Q.natAbs : ℤ) ∨ (Q.natAbs : ℤ) < n := by omega
    exact posProb_inhomWalkWC_eq_zero_outside
      (by omega) (by omega)
      (isReflectionWall_rational_negQ hP.neg hQ0)
      (isReflectionWall_rational_posQ hP.neg hQ0)
      φ houtside t
  · have hQcast : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg hpos.le
    have hrat :
        ((P : ℝ) / (4 * (Q : ℝ))) = (P : ℝ) / (4 * (Q.natAbs : ℝ)) := by
      have hQr : (Q.natAbs : ℝ) = (Q : ℝ) := by
        rw [← Int.cast_natCast, hQcast]
      rw [hQr]
    rw [hrat]
    have houtside : n < -(Q.natAbs : ℤ) ∨ (Q.natAbs : ℤ) < n := by omega
    exact posProb_inhomWalkWC_eq_zero_outside
      (by omega) (by omega)
      (isReflectionWall_rational_negQ hP hQ0)
      (isReflectionWall_rational_posQ hP hQ0)
      φ houtside t

theorem tendsto_scaledPosLaw_diracProba_zero_of_confined
    (U : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert) {φ : CoinHilbert} (hφ : ‖φ‖ = 1)
    {η : ℝ} (hη : 0 < η) {R : ℕ}
    (hconf : ∀ (n : ℤ) (t : ℕ), R < n.natAbs → posProb U φ n t = 0) :
    Tendsto (scaledPosLaw U hφ η) atTop (𝓝 (diracProba (0 : ℝ))) := by
  rw [tendsto_scaledPosLaw_diracProba_zero_iff]
  intro ε hε
  have hpow : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun t : ℕ ↦ ε * (t : ℝ) ^ η) atTop atTop :=
    hpow.const_mul_atTop hε
  have hev : ∀ᶠ t : ℕ in atTop, (R : ℝ) + 1 ≤ ε * (t : ℝ) ^ η :=
    (Filter.tendsto_atTop.mp hscaled) ((R : ℝ) + 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with t ht
  have hzero :
      ∀ n : ℤ, (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb U φ n t else 0) = 0 := by
    intro n
    split_ifs with hge
    · have hnat : R < n.natAbs := by
        have hle : (R : ℝ) + 1 ≤ (n.natAbs : ℝ) := by
          calc
            (R : ℝ) + 1 ≤ ε * (t : ℝ) ^ η := ht
            _ ≤ |(n : ℝ)| := hge
            _ = (n.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hnat_le : R + 1 ≤ n.natAbs := by exact_mod_cast hle
        omega
      exact hconf n t hnat
    · rfl
  simp [hzero]

theorem theorem1_special_rational (P Q : ℤ) (hP : Odd P) (hQ : Q ≠ 0)
    {φ : CoinHilbert} (hφ : ‖φ‖ = 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (scaledPosLaw (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0) hφ η)
      atTop (𝓝 (diracProba (0 : ℝ))) :=
  tendsto_scaledPosLaw_diracProba_zero_of_confined
    (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0) hφ hη
    (fun _ t hn ↦ posProb_rational_confined P Q hP hQ φ hn t)

theorem figure1_localization (m : ℤ) {φ : CoinHilbert} (hφ : ‖φ‖ = 1)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (scaledPosLaw (inhomWalkWC (1 / 3) ((2 * m - 1 : ℝ) / 12)) hφ η)
      atTop (𝓝 (diracProba (0 : ℝ))) :=
  tendsto_scaledPosLaw_diracProba_zero_of_confined
    (inhomWalkWC (1 / 3) ((2 * m - 1 : ℝ) / 12)) hφ hη
    (fun _ t hn ↦ posProb_one_third_confined m φ hn t)

theorem theorem1_superlinear (α θ : ℝ) {φ : CoinHilbert} (hφ : ‖φ‖ = 1)
    {η : ℝ} (hη : 1 < η) :
    Tendsto (scaledPosLaw (inhomWalkWC α θ) hφ η) atTop (𝓝 (diracProba (0 : ℝ))) := by
  rw [tendsto_scaledPosLaw_diracProba_zero_iff]
  intro ε hε
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  have hpow : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (η - 1)) atTop atTop :=
    (tendsto_rpow_atTop hη1).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ t : ℕ in atTop, 1 ≤ t := Filter.eventually_ge_atTop 1
  have hev2 : ∀ᶠ t : ℕ in atTop, 1 / ε < (t : ℝ) ^ (η - 1) :=
    (Filter.tendsto_atTop.mp hpow) (1 / ε + 1) |>.mono fun t ht ↦ by linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev1, hev2] with t ht1 ht2
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hsplit : (t : ℝ) ^ η = (t : ℝ) * (t : ℝ) ^ (η - 1) := by
    calc
      (t : ℝ) ^ η = (t : ℝ) ^ (1 + (η - 1)) := by ring_nf
      _ = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (η - 1) := Real.rpow_add htpos 1 (η - 1)
      _ = (t : ℝ) * (t : ℝ) ^ (η - 1) := by rw [Real.rpow_one]
  have ht_lt : (t : ℝ) < ε * (t : ℝ) ^ η := by
    have hmul : 1 < ε * (t : ℝ) ^ (η - 1) := (div_lt_iff₀' hε).mp ht2
    calc
      (t : ℝ) = (t : ℝ) * 1 := (mul_one _).symm
      _ < (t : ℝ) * (ε * (t : ℝ) ^ (η - 1)) := mul_lt_mul_of_pos_left hmul htpos
      _ = ε * ((t : ℝ) * (t : ℝ) ^ (η - 1)) := by ring
      _ = ε * (t : ℝ) ^ η := by rw [← hsplit]
  have hzero :
      ∀ n : ℤ, (if ε * (t : ℝ) ^ η ≤ |(n : ℝ)| then posProb (inhomWalkWC α θ) φ n t else 0) =
        0 := by
    intro n
    split_ifs with hge
    · have hlt : t < n.natAbs := by
        have hreal : (t : ℝ) < (n.natAbs : ℝ) := by
          calc
            (t : ℝ) < ε * (t : ℝ) ^ η := ht_lt
            _ ≤ |(n : ℝ)| := hge
            _ = (n.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hreal
      rw [inhomWalkWC_def]
      exact posProb_evolutionWC_eq_zero_of_lt_natAbs (inhomLocalUnitary α θ) φ t n hlt
    · rfl
  simp [hzero]

/-! ### 4Q-Dimensional Subspaces and Reduced Matrix `cwMatrix` -/

/-- Index set of size `4Q` for the confined `CW` subspace. -/
@[expose]
def CWIndex (Q : ℕ) : Type :=
  { p : ℤ × Chirality //
    (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L) }

/-- Index set of size `4Q` for the confined `WC` subspace. -/
@[expose]
def WCIndex (Q : ℕ) : Type :=
  { p : ℤ × Chirality //
    (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R) }

instance instDecidableEqCWIndex (Q : ℕ) : DecidableEq (CWIndex Q) :=
  inferInstanceAs
    (DecidableEq
      { p : ℤ × Chirality //
        (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
          (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L) })

instance instDecidableEqWCIndex (Q : ℕ) : DecidableEq (WCIndex Q) :=
  inferInstanceAs
    (DecidableEq
      { p : ℤ × Chirality //
        (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
          (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R) })

private def cwFinset (Q : ℕ) : Finset (ℤ × Chirality) :=
  ((Finset.Icc (-(Q : ℤ)) Q) ×ˢ (Finset.univ : Finset Chirality)).filter fun p ↦
    (p.1 = -(Q : ℤ) → p.2 = Chirality.R) ∧ (p.1 = (Q : ℤ) → p.2 = Chirality.L)

private lemma mem_cwFinset {Q : ℕ} (p : ℤ × Chirality) :
    p ∈ cwFinset Q ↔
      (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
        (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L) := by
  simp [cwFinset, Finset.mem_Icc]

instance instFintypeCWIndex (Q : ℕ) : Fintype (CWIndex Q) :=
  Fintype.subtype
    (((Finset.Icc (-(Q : ℤ)) Q) ×ˢ (Finset.univ : Finset Chirality)).filter fun p ↦
      (p.1 = -(Q : ℤ) → p.2 = Chirality.R) ∧ (p.1 = (Q : ℤ) → p.2 = Chirality.L))
    fun p ↦ by simp [Finset.mem_Icc]

/-- Bijection between `CWIndex Q` and `WCIndex Q` mapping `(n, L) ↦ (n - 1, L)` and
`(n, R) ↦ (n + 1, R)`. -/
def cwToWCIndexEquiv (Q : ℕ) : CWIndex Q ≃ WCIndex Q where
  toFun
    | ⟨(n, Chirality.L), ⟨⟨hlo, hhi⟩, hL, _⟩⟩ =>
      ⟨(n - 1, Chirality.L),
        ⟨⟨by
            dsimp only at hlo hL
            have hne : n ≠ -(Q : ℤ) := fun h ↦ by simp [h] at hL
            omega,
          by dsimp only at hhi; omega⟩,
          fun _ ↦ rfl, fun h ↦ by dsimp only at hhi; omega⟩⟩
    | ⟨(n, Chirality.R), ⟨⟨hlo, hhi⟩, _, hR⟩⟩ =>
      ⟨(n + 1, Chirality.R),
        ⟨⟨by dsimp only at hlo; omega,
          by
            dsimp only at hhi hR
            have hne : n ≠ (Q : ℤ) := fun h ↦ by simp [h] at hR
            omega⟩,
          fun h ↦ by dsimp only at hlo; omega, fun _ ↦ rfl⟩⟩
  invFun
    | ⟨(n, Chirality.L), ⟨⟨hlo, hhi⟩, _, hR⟩⟩ =>
      ⟨(n + 1, Chirality.L),
        ⟨⟨by dsimp only at hlo; omega,
          by
            dsimp only at hhi hR
            have hne : n ≠ (Q : ℤ) := fun h ↦ by simp [h] at hR
            omega⟩,
          fun h ↦ by dsimp only at hlo; omega, fun _ ↦ rfl⟩⟩
    | ⟨(n, Chirality.R), ⟨⟨hlo, hhi⟩, hL, _⟩⟩ =>
      ⟨(n - 1, Chirality.R),
        ⟨⟨by
            dsimp only at hlo hL
            have hne : n ≠ -(Q : ℤ) := fun h ↦ by simp [h] at hL
            omega,
          by dsimp only at hhi; omega⟩,
          fun _ ↦ rfl, fun h ↦ by dsimp only at hhi; omega⟩⟩
  left_inv
    | ⟨(_, Chirality.L), _⟩ => Subtype.ext (by simp)
    | ⟨(_, Chirality.R), _⟩ => Subtype.ext (by simp)
  right_inv
    | ⟨(_, Chirality.L), _⟩ => Subtype.ext (by simp)
    | ⟨(_, Chirality.R), _⟩ => Subtype.ext (by simp)

@[simp]
lemma cwToWCIndexEquiv_apply_L (Q : ℕ) (i : CWIndex Q) (hi : i.1.2 = Chirality.L) :
    (cwToWCIndexEquiv Q i).1 = (i.1.1 - 1, Chirality.L) := by
  rcases i with ⟨⟨n, ξ⟩, h⟩
  cases ξ <;> simp_all [cwToWCIndexEquiv]

@[simp]
lemma cwToWCIndexEquiv_apply_R (Q : ℕ) (i : CWIndex Q) (hi : i.1.2 = Chirality.R) :
    (cwToWCIndexEquiv Q i).1 = (i.1.1 + 1, Chirality.R) := by
  rcases i with ⟨⟨n, ξ⟩, h⟩
  cases ξ <;> simp_all [cwToWCIndexEquiv]

@[simp]
lemma cwToWCIndexEquiv_symm_apply_L (Q : ℕ) (j : WCIndex Q) (hj : j.1.2 = Chirality.L) :
    ((cwToWCIndexEquiv Q).symm j).1 = (j.1.1 + 1, Chirality.L) := by
  rcases j with ⟨⟨n, ξ⟩, h⟩
  cases ξ <;> simp_all [cwToWCIndexEquiv]

@[simp]
lemma cwToWCIndexEquiv_symm_apply_R (Q : ℕ) (j : WCIndex Q) (hj : j.1.2 = Chirality.R) :
    ((cwToWCIndexEquiv Q).symm j).1 = (j.1.1 - 1, Chirality.R) := by
  rcases j with ⟨⟨n, ξ⟩, h⟩
  cases ξ <;> simp_all [cwToWCIndexEquiv]

instance instFintypeWCIndex (Q : ℕ) : Fintype (WCIndex Q) :=
  Fintype.ofEquiv (CWIndex Q) (cwToWCIndexEquiv Q)

theorem card_cwIndex (Q : ℕ) : Fintype.card (CWIndex Q) = 4 * Q := by
  have heq : Fintype.card (CWIndex Q) = (cwFinset Q).card := by
    rw [← Fintype.card_coe (cwFinset Q)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ (mem_cwFinset p).symm)
  rw [heq]
  cases Q with
  | zero =>
    have hempty : cwFinset 0 = ∅ := by
      ext ⟨n, ξ⟩
      simp only [mem_cwFinset, Nat.cast_zero, neg_zero, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hL, hR⟩
      have hn : n = 0 := by omega
      have := hL hn
      have := hR hn
      cases ξ <;> simp_all
    rw [hempty, Finset.card_empty]
  | succ q =>
    let inner : Finset (ℤ × Chirality) :=
      (Finset.Ioo (-(q + 1 : ℤ)) (q + 1)) ×ˢ (Finset.univ : Finset Chirality)
    have hsplit :
        cwFinset (q + 1) =
          insert (-(q + 1 : ℤ), Chirality.R) (insert ((q + 1 : ℤ), Chirality.L) inner) := by
      ext ⟨n, ξ⟩
      simp only [mem_cwFinset, Nat.cast_add, Nat.cast_one, Finset.mem_insert,
        Finset.mem_product, Finset.mem_Ioo, Finset.mem_univ, and_true, Prod.mk.injEq, inner]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hL, hR⟩
        by_cases hnL : n = -(q + 1 : ℤ)
        · exact Or.inl ⟨hnL, hL hnL⟩
        · by_cases hnR : n = (q + 1 : ℤ)
          · exact Or.inr (Or.inl ⟨hnR, hR hnR⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi⟩)
        · refine ⟨⟨by omega, by omega⟩, fun _ ↦ rfl, fun h ↦ by omega⟩
        · refine ⟨⟨by omega, by omega⟩, fun h ↦ by omega, fun _ ↦ rfl⟩
        · refine ⟨⟨by omega, by omega⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    have hnotin1 : (-(q + 1 : ℤ), Chirality.R) ∉
        insert ((q + 1 : ℤ), Chirality.L) inner := by
      simp [inner]
    have hnotin2 : ((q + 1 : ℤ), Chirality.L) ∉ inner := by
      simp [inner]
    rw [hsplit, Finset.card_insert_of_notMem hnotin1, Finset.card_insert_of_notMem hnotin2]
    have hinner : inner.card = 2 * (2 * q + 1) := by
      dsimp [inner]
      rw [Finset.card_product, Finset.card_univ]
      have hcard_c : Fintype.card Chirality = 2 := by decide
      have hioo : (Finset.Ioo (-(q + 1 : ℤ)) (q + 1)).card = 2 * q + 1 := by
        rw [Int.card_Ioo]
        omega
      rw [hioo, hcard_c]
      ring
    omega

theorem card_wcIndex (Q : ℕ) : Fintype.card (WCIndex Q) = 4 * Q := by
  rw [Fintype.card_congr (cwToWCIndexEquiv Q).symm, card_cwIndex]

/-- Construct an `L`-chirality element of `CWIndex Q` at site `n ∈ (-Q, Q]`. -/
@[expose]
def cwL {Q : ℕ} (n : ℤ) (hlo : -(Q : ℤ) < n) (hhi : n ≤ Q) : CWIndex Q :=
  ⟨(n, Chirality.L), ⟨hlo.le, hhi⟩, fun h ↦ absurd h hlo.ne', fun _ ↦ rfl⟩

/-- Construct an `R`-chirality element of `CWIndex Q` at site `n ∈ [-Q, Q)`. -/
@[expose]
def cwR {Q : ℕ} (n : ℤ) (hlo : -(Q : ℤ) ≤ n) (hhi : n < Q) : CWIndex Q :=
  ⟨(n, Chirality.R), ⟨hlo, hhi.le⟩, fun _ ↦ rfl, fun h ↦ absurd h hhi.ne⟩

@[simp]
lemma val_cwL {Q : ℕ} (n : ℤ) (hlo : -(Q : ℤ) < n) (hhi : n ≤ Q) :
    (cwL n hlo hhi).1 = (n, Chirality.L) := by
  rfl

@[simp]
lemma val_cwR {Q : ℕ} (n : ℤ) (hlo : -(Q : ℤ) ≤ n) (hhi : n < Q) :
    (cwR n hlo hhi).1 = (n, Chirality.R) := by
  rfl

private noncomputable def subtypeEmbedFun {ι : Type} [Fintype ι]
    (P : ℤ × Chirality → Prop) [DecidablePred P] (e : ι ≃ { p : ℤ × Chirality // P p })
    (x : EuclideanSpace ℂ ι) : WalkHilbert :=
  ⟨fun p ↦ if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0, by
    change Memℓp (fun p ↦ if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hfin : HasSum (fun i : ι ↦ ‖x.ofLp i‖ ^ 2) (‖x‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hasSum_fintype _
    have hinjMap : Function.Injective (fun i : ι ↦ (e i).1) :=
      Subtype.val_injective.comp e.injective
    have hinj :
        HasSum (fun p : ℤ × Chirality ↦
          ‖if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0‖ ^ 2) (‖x‖ ^ 2) := by
      rw [← (Function.Injective.hasSum_iff hinjMap (fun p hp ↦ ?_))]
      · refine hfin.congr_fun fun i ↦ ?_
        have hPi : P (e i).1 := (e i).2
        simp [hPi]
      · have hnp : ¬ P p := fun hP ↦ hp ⟨e.symm ⟨p, hP⟩, by simp⟩
        simp [hnp]
    exact hinj.summable⟩

private noncomputable def subtypeEmbed {ι : Type} [Fintype ι]
    (P : ℤ × Chirality → Prop) [DecidablePred P] (e : ι ≃ { p : ℤ × Chirality // P p }) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] WalkHilbert where
  toFun := subtypeEmbedFun P e
  map_add' x y := by
    ext p
    rw [lp.coeFn_add, Pi.add_apply]
    change (if hp : P p then (x + y).ofLp (e.symm ⟨p, hp⟩) else 0) =
      (if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0) +
        (if hp : P p then y.ofLp (e.symm ⟨p, hp⟩) else 0)
    by_cases hp : P p
    · simp [hp]
    · simp [hp]
  map_smul' c x := by
    ext p
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change (if hp : P p then (c • x).ofLp (e.symm ⟨p, hp⟩) else 0) =
      c * (if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0)
    by_cases hp : P p
    · simp [hp]
    · simp [hp]
  norm_map' x := by
    change ‖subtypeEmbedFun P e x‖ = ‖x‖
    have hsq : ‖subtypeEmbedFun P e x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (subtypeEmbedFun P e x)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      rw [hlp]
      have hfin : HasSum (fun i : ι ↦ ‖x.ofLp i‖ ^ 2) (‖x‖ ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq]
        exact hasSum_fintype _
      have hinjMap : Function.Injective (fun i : ι ↦ (e i).1) :=
        Subtype.val_injective.comp e.injective
      have hinj :
          HasSum (fun p : ℤ × Chirality ↦ ‖subtypeEmbedFun P e x p‖ ^ 2) (‖x‖ ^ 2) := by
        rw [← (Function.Injective.hasSum_iff hinjMap (fun p hp ↦ ?_))]
        · refine hfin.congr_fun fun i ↦ ?_
          have hPi : P (e i).1 := (e i).2
          change ‖if hp : P (e i).1 then x.ofLp (e.symm ⟨(e i).1, hp⟩) else 0‖ ^ 2 =
            ‖x.ofLp i‖ ^ 2
          simp [hPi]
        · have hnp : ¬ P p := fun hP ↦ hp ⟨e.symm ⟨p, hP⟩, by simp⟩
          change ‖if hp : P p then x.ofLp (e.symm ⟨p, hp⟩) else 0‖ ^ 2 = 0
          simp [hnp]
      exact hinj.tsum_eq
    nlinarith [norm_nonneg (subtypeEmbedFun P e x), norm_nonneg x]

/-- Isometric embedding of the `4Q`-dimensional `CW` space into `WalkHilbert`. -/
noncomputable def cwEmbed (Q : ℕ) : EuclideanSpace ℂ (CWIndex Q) →ₗᵢ[ℂ] WalkHilbert :=
  subtypeEmbed
    (fun p ↦ (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L))
    (Equiv.refl _)

/-- Isometric embedding of the `4Q`-dimensional `WC` space into `WalkHilbert`. -/
noncomputable def wcEmbed (Q : ℕ) : EuclideanSpace ℂ (WCIndex Q) →ₗᵢ[ℂ] WalkHilbert :=
  subtypeEmbed
    (fun p ↦ (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R))
    (Equiv.refl _)

@[simp]
lemma cwEmbed_apply (Q : ℕ) (x : EuclideanSpace ℂ (CWIndex Q)) (p : ℤ × Chirality) :
    cwEmbed Q x p =
      if hp : (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
          (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L) then
        x.ofLp ⟨p, hp⟩
      else 0 := by
  rfl

@[simp]
lemma wcEmbed_apply (Q : ℕ) (y : EuclideanSpace ℂ (WCIndex Q)) (p : ℤ × Chirality) :
    wcEmbed Q y p =
      if hp : (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
          (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R) then
        y.ofLp ⟨p, hp⟩
      else 0 := by
  rfl

lemma cwEmbed_apply_coe (Q : ℕ) (x : EuclideanSpace ℂ (CWIndex Q)) (i : CWIndex Q) :
    cwEmbed Q x i.1 = x.ofLp i := by
  rw [cwEmbed_apply]
  split_ifs with hp
  · rfl
  · exact absurd i.2 hp

lemma wcEmbed_apply_coe (Q : ℕ) (y : EuclideanSpace ℂ (WCIndex Q)) (j : WCIndex Q) :
    wcEmbed Q y j.1 = y.ofLp j := by
  rw [wcEmbed_apply]
  split_ifs with hp
  · rfl
  · exact absurd j.2 hp

private lemma cwEmbed_eq_ofLp {Q : ℕ} (x : EuclideanSpace ℂ (CWIndex Q)) {p : ℤ × Chirality}
    (hp : (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L)) :
    cwEmbed Q x p = x.ofLp ⟨p, hp⟩ :=
  cwEmbed_apply_coe Q x ⟨p, hp⟩

private lemma cwEmbed_eq_zero {Q : ℕ} (x : EuclideanSpace ℂ (CWIndex Q)) {p : ℤ × Chirality}
    (hp : ¬((-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.R) ∧ (p.1 = Q → p.2 = Chirality.L))) :
    cwEmbed Q x p = 0 := by
  rw [cwEmbed_apply]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma wcEmbed_eq_ofLp {Q : ℕ} (y : EuclideanSpace ℂ (WCIndex Q)) {p : ℤ × Chirality}
    (hp : (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R)) :
    wcEmbed Q y p = y.ofLp ⟨p, hp⟩ :=
  wcEmbed_apply_coe Q y ⟨p, hp⟩

private lemma wcEmbed_eq_zero {Q : ℕ} (y : EuclideanSpace ℂ (WCIndex Q)) {p : ℤ × Chirality}
    (hp : ¬((-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
      (p.1 = -Q → p.2 = Chirality.L) ∧ (p.1 = Q → p.2 = Chirality.R))) :
    wcEmbed Q y p = 0 := by
  rw [wcEmbed_apply]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Unitary isomorphism between `EuclideanSpace ℂ (CWIndex Q)` and `EuclideanSpace ℂ (WCIndex Q)`
induced by `cwToWCIndexEquiv Q`. -/
noncomputable def cwToWCEquiv (Q : ℕ) :
    EuclideanSpace ℂ (CWIndex Q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WCIndex Q) where
  toFun x := WithLp.toLp 2 fun j ↦ x.ofLp ((cwToWCIndexEquiv Q).symm j)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun y := WithLp.toLp 2 fun i ↦ y.ofLp (cwToWCIndexEquiv Q i)
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun j : WCIndex Q ↦ x.ofLp ((cwToWCIndexEquiv Q).symm j) :
        EuclideanSpace ℂ (WCIndex Q))‖ = ‖x‖
    have hsq :
        ‖(WithLp.toLp 2 fun j : WCIndex Q ↦ x.ofLp ((cwToWCIndexEquiv Q).symm j) :
            EuclideanSpace ℂ (WCIndex Q))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (cwToWCIndexEquiv Q).symm.sum_comp (fun i ↦ ‖x.ofLp i‖ ^ 2)
    nlinarith [norm_nonneg
      (WithLp.toLp 2 fun j : WCIndex Q ↦ x.ofLp ((cwToWCIndexEquiv Q).symm j) :
        EuclideanSpace ℂ (WCIndex Q)), norm_nonneg x]

@[simp]
lemma cwToWCEquiv_apply (Q : ℕ) (x : EuclideanSpace ℂ (CWIndex Q)) (j : WCIndex Q) :
    (cwToWCEquiv Q x).ofLp j = x.ofLp ((cwToWCIndexEquiv Q).symm j) := by
  rfl

@[simp]
lemma cwToWCEquiv_symm_apply (Q : ℕ) (y : EuclideanSpace ℂ (WCIndex Q)) (i : CWIndex Q) :
    ((cwToWCEquiv Q).symm y).ofLp i = y.ofLp (cwToWCIndexEquiv Q i) := by
  rfl

theorem shiftOperator_cwEmbed (Q : ℕ) (x : EuclideanSpace ℂ (CWIndex Q)) :
    shiftOperator (cwEmbed Q x) =
      wcEmbed Q (WithLp.toLp 2 fun j ↦ x.ofLp ((cwToWCIndexEquiv Q).symm j)) := by
  ext ⟨n, ξ⟩
  cases ξ with
  | L =>
    rw [shiftOperator_apply_L]
    by_cases h1 :
        (-(Q : ℤ) ≤ n + 1 ∧ n + 1 ≤ Q) ∧
          (n + 1 = -(Q : ℤ) → Chirality.L = Chirality.R) ∧
          (n + 1 = (Q : ℤ) → Chirality.L = Chirality.L)
    · have h2 :
          (-(Q : ℤ) ≤ n ∧ n ≤ Q) ∧
            (n = -(Q : ℤ) → Chirality.L = Chirality.L) ∧
            (n = (Q : ℤ) → Chirality.L = Chirality.R) := by
        rcases h1 with ⟨⟨hlo1, hhi1⟩, hL1, _⟩
        have hne : n + 1 ≠ -(Q : ℤ) := fun h ↦ by cases hL1 h
        refine ⟨⟨by omega, by omega⟩, fun _ ↦ rfl, fun h ↦ by omega⟩
      rw [cwEmbed_eq_ofLp x h1, wcEmbed_eq_ofLp _ h2, WithLp.ofLp_toLp]
      exact congrArg x.ofLp
        (Subtype.ext (cwToWCIndexEquiv_symm_apply_L Q ⟨(n, Chirality.L), h2⟩ rfl).symm)
    · have h2 :
          ¬((-(Q : ℤ) ≤ n ∧ n ≤ Q) ∧
            (n = -(Q : ℤ) → Chirality.L = Chirality.L) ∧
            (n = (Q : ℤ) → Chirality.L = Chirality.R)) := by
        rintro ⟨⟨_, _⟩, _, hR2⟩
        have hne : n ≠ (Q : ℤ) := fun h ↦ by cases hR2 h
        exact h1 ⟨⟨by omega, by omega⟩, fun h ↦ by omega, fun _ ↦ rfl⟩
      rw [cwEmbed_eq_zero x h1, wcEmbed_eq_zero _ h2]
  | R =>
    rw [shiftOperator_apply_R]
    by_cases h1 :
        (-(Q : ℤ) ≤ n - 1 ∧ n - 1 ≤ Q) ∧
          (n - 1 = -(Q : ℤ) → Chirality.R = Chirality.R) ∧
          (n - 1 = (Q : ℤ) → Chirality.R = Chirality.L)
    · have h2 :
          (-(Q : ℤ) ≤ n ∧ n ≤ Q) ∧
            (n = -(Q : ℤ) → Chirality.R = Chirality.L) ∧
            (n = (Q : ℤ) → Chirality.R = Chirality.R) := by
        rcases h1 with ⟨⟨hlo1, hhi1⟩, _, hR1⟩
        have hne : n - 1 ≠ (Q : ℤ) := fun h ↦ by cases hR1 h
        refine ⟨⟨by omega, by omega⟩, fun h ↦ by omega, fun _ ↦ rfl⟩
      rw [cwEmbed_eq_ofLp x h1, wcEmbed_eq_ofLp _ h2, WithLp.ofLp_toLp]
      exact congrArg x.ofLp
        (Subtype.ext (cwToWCIndexEquiv_symm_apply_R Q ⟨(n, Chirality.R), h2⟩ rfl).symm)
    · have h2 :
          ¬((-(Q : ℤ) ≤ n ∧ n ≤ Q) ∧
            (n = -(Q : ℤ) → Chirality.R = Chirality.L) ∧
            (n = (Q : ℤ) → Chirality.R = Chirality.R)) := by
        rintro ⟨⟨_, _⟩, hL2, _⟩
        have hne : n ≠ -(Q : ℤ) := fun h ↦ by cases hL2 h
        exact h1 ⟨⟨by omega, by omega⟩, fun _ ↦ rfl, fun h ↦ by omega⟩
      rw [cwEmbed_eq_zero x h1, wcEmbed_eq_zero _ h2]

lemma shiftOperator_cwEmbed_equiv (Q : ℕ) (x : EuclideanSpace ℂ (CWIndex Q)) :
    shiftOperator (cwEmbed Q x) = wcEmbed Q (cwToWCEquiv Q x) :=
  shiftOperator_cwEmbed Q x

lemma shiftOperator_symm_wcEmbed (Q : ℕ) (y : EuclideanSpace ℂ (WCIndex Q)) :
    shiftOperator.symm (wcEmbed Q y) =
      cwEmbed Q (WithLp.toLp 2 fun i ↦ y.ofLp (cwToWCIndexEquiv Q i)) := by
  apply shiftOperator.injective
  rw [LinearIsometryEquiv.apply_symm_apply, shiftOperator_cwEmbed]
  congr 1
  ext j
  simp

/-- Finite `4Q × 4Q` matrix of `inhomWalkCW α 0` compressed onto `CWIndex Q`. -/
noncomputable def cwMatrix (α : ℝ) (Q : ℕ) : Matrix (CWIndex Q) (CWIndex Q) ℂ :=
  fun i j ↦
    match j.1.2 with
    | Chirality.L =>
      if j.1.1 = i.1.1 + 1 then (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.L else 0
    | Chirality.R =>
      if j.1.1 = i.1.1 - 1 then (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.R else 0

/-- Confined `4Q × 4Q` matrix `cwMatrix (P / (4Q)) Q`. -/
noncomputable def cwMatrixPQ (P : ℤ) (Q : ℕ) : Matrix (CWIndex Q) (CWIndex Q) ℂ :=
  cwMatrix ((P : ℝ) / (4 * (Q : ℝ))) Q

lemma cwMatrixPQ_def (P : ℤ) (Q : ℕ) :
    cwMatrixPQ P Q = cwMatrix ((P : ℝ) / (4 * (Q : ℝ))) Q := by
  rfl

@[simp]
lemma cwMatrix_apply (α : ℝ) (Q : ℕ) (i j : CWIndex Q) :
    cwMatrix α Q i j =
      match j.1.2 with
      | Chirality.L =>
        if j.1.1 = i.1.1 + 1 then (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.L else 0
      | Chirality.R =>
        if j.1.1 = i.1.1 - 1 then (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.R else 0 := by
  rfl

@[simp]
lemma cwMatrixPQ_apply (P : ℤ) (Q : ℕ) (i j : CWIndex Q) :
    cwMatrixPQ P Q i j = cwMatrix ((P : ℝ) / (4 * (Q : ℝ))) Q i j := by
  rfl

theorem cwMatrix_mulVec_apply (α : ℝ) (Q : ℕ) (x : CWIndex Q → ℂ) (i : CWIndex Q) :
    (cwMatrix α Q *ᵥ x) i =
      (if hlt : i.1.1 < (Q : ℤ) then
        (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.L *
          x (cwL (i.1.1 + 1) (by have := i.2.1.1; omega) (by omega))
      else 0) +
      (if hgt : -(Q : ℤ) < i.1.1 then
        (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.R *
          x (cwR (i.1.1 - 1) (by omega) (by have := i.2.1.2; omega))
      else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit :
      ∀ j : CWIndex Q,
        cwMatrix α Q i j * x j =
          (if j.1 = (i.1.1 + 1, Chirality.L) then
            (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.L * x j else 0) +
          (if j.1 = (i.1.1 - 1, Chirality.R) then
            (inhomLocalUnitary α 0 i.1.1).1 i.1.2 Chirality.R * x j else 0) := by
    intro j
    have hj_app := cwMatrix_apply α Q i j
    rcases j with ⟨⟨m, ζ⟩, hj⟩
    rw [hj_app]
    cases ζ
    · by_cases hm : m = i.1.1 + 1 <;> simp [hm]
    · by_cases hm : m = i.1.1 - 1 <;> simp [hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hlt
    · have hlo : -(Q : ℤ) < i.1.1 + 1 := by have := i.2.1.1; omega
      have hhi : i.1.1 + 1 ≤ (Q : ℤ) := by omega
      rw [Finset.sum_eq_single (cwL (i.1.1 + 1) hlo hhi)]
      · simp
      · intro j _ hne
        have hval : j.1 ≠ (i.1.1 + 1, Chirality.L) := fun heq ↦
          hne (Subtype.ext heq)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · apply Finset.sum_eq_zero
      intro j _
      have hne : j.1 ≠ (i.1.1 + 1, Chirality.L) := by
        intro heq
        have hj := j.2.1.2
        rw [heq] at hj
        omega
      simp [hne]
  · split_ifs with hgt
    · have hlo : -(Q : ℤ) ≤ i.1.1 - 1 := by omega
      have hhi : i.1.1 - 1 < (Q : ℤ) := by have := i.2.1.2; omega
      rw [Finset.sum_eq_single (cwR (i.1.1 - 1) hlo hhi)]
      · simp
      · intro j _ hne
        have hval : j.1 ≠ (i.1.1 - 1, Chirality.R) := fun heq ↦
          hne (Subtype.ext heq)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · apply Finset.sum_eq_zero
      intro j _
      have hne : j.1 ≠ (i.1.1 - 1, Chirality.R) := by
        intro heq
        have hj := j.2.1.1
        rw [heq] at hj
        omega
      simp [hne]

lemma cwMatrix_mulVec_negQ (α : ℝ) {Q : ℕ} (hQ : 0 < Q) (x : CWIndex Q → ℂ) :
    (cwMatrix α Q *ᵥ x) (cwR (-(Q : ℤ)) le_rfl (by omega)) =
      (Real.sin (inhomAngle α 0 (-(Q : ℤ))) : ℂ) *
        x (cwL (-(Q : ℤ) + 1) (by omega) (by omega)) := by
  rw [cwMatrix_mulVec_apply]
  have h1 : (-(Q : ℤ)) < (Q : ℤ) := by omega
  simp [h1]

lemma cwMatrix_mulVec_posQ (α : ℝ) {Q : ℕ} (hQ : 0 < Q) (x : CWIndex Q → ℂ) :
    (cwMatrix α Q *ᵥ x) (cwL (Q : ℤ) (by omega) le_rfl) =
      -(Real.sin (inhomAngle α 0 (Q : ℤ)) : ℂ) *
        x (cwR ((Q : ℤ) - 1) (by omega) (by omega)) := by
  rw [cwMatrix_mulVec_apply]
  have h2 : -(Q : ℤ) < (Q : ℤ) := by omega
  simp [h2]

lemma cwMatrix_mulVec_interior_L (α : ℝ) {Q : ℕ} {n : ℤ} (hlo : -(Q : ℤ) < n) (hhi : n < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrix α Q *ᵥ x) (cwL n hlo hhi.le) =
      (Real.cos (inhomAngle α 0 n) : ℂ) * x (cwL (n + 1) (by omega) (by omega)) -
        (Real.sin (inhomAngle α 0 n) : ℂ) * x (cwR (n - 1) (by omega) (by omega)) := by
  rw [cwMatrix_mulVec_apply]
  simp [hlo, hhi, sub_eq_add_neg, neg_mul]

lemma cwMatrix_mulVec_interior_R (α : ℝ) {Q : ℕ} {n : ℤ} (hlo : -(Q : ℤ) < n) (hhi : n < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrix α Q *ᵥ x) (cwR n hlo.le hhi) =
      (Real.sin (inhomAngle α 0 n) : ℂ) * x (cwL (n + 1) (by omega) (by omega)) +
        (Real.cos (inhomAngle α 0 n) : ℂ) * x (cwR (n - 1) (by omega) (by omega)) := by
  rw [cwMatrix_mulVec_apply]
  simp [hlo, hhi]

theorem cwMatrixPQ_mulVec_negQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrixPQ P Q *ᵥ x) (cwR (-(Q : ℤ)) le_rfl (by omega)) =
      (-1 : ℂ) ^ ((P + 1) / 2) * x (cwL (-(Q : ℤ) + 1) (by omega) (by omega)) := by
  rw [cwMatrixPQ_def, cwMatrix_mulVec_negQ _ hQ, sin_inhomAngle_rational_negQ hP hQ]
  push_cast
  rfl

theorem cwMatrixPQ_mulVec_posQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrixPQ P Q *ᵥ x) (cwL (Q : ℤ) (by omega) le_rfl) =
      (-1 : ℂ) ^ ((P + 1) / 2) * x (cwR ((Q : ℤ) - 1) (by omega) (by omega)) := by
  rw [cwMatrixPQ_def, cwMatrix_mulVec_posQ _ hQ, sin_inhomAngle_rational_posQ hP hQ]
  push_cast
  ring

theorem cwMatrixPQ_mulVec_interior_L (P : ℤ) {Q : ℕ} {n : ℤ} (hlo : -(Q : ℤ) < n) (hhi : n < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrixPQ P Q *ᵥ x) (cwL n hlo hhi.le) =
      (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) *
          x (cwL (n + 1) (by omega) (by omega)) -
        (Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) *
          x (cwR (n - 1) (by omega) (by omega)) :=
  cwMatrix_mulVec_interior_L ((P : ℝ) / (4 * (Q : ℝ))) hlo hhi x

theorem cwMatrixPQ_mulVec_interior_R (P : ℤ) {Q : ℕ} {n : ℤ} (hlo : -(Q : ℤ) < n) (hhi : n < Q)
    (x : CWIndex Q → ℂ) :
    (cwMatrixPQ P Q *ᵥ x) (cwR n hlo.le hhi) =
      (Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) *
          x (cwL (n + 1) (by omega) (by omega)) +
        (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) *
          x (cwR (n - 1) (by omega) (by omega)) :=
  cwMatrix_mulVec_interior_R ((P : ℝ) / (4 * (Q : ℝ))) hlo hhi x

theorem cwMatrixPQ_mulVec_apply {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (x : CWIndex Q → ℂ) (i : CWIndex Q) :
    (cwMatrixPQ P Q *ᵥ x) i =
      if hneg : i.1.1 = -(Q : ℤ) then
        (-1 : ℂ) ^ ((P + 1) / 2) * x (cwL (-(Q : ℤ) + 1) (by omega) (by omega))
      else if hpos : i.1.1 = (Q : ℤ) then
        (-1 : ℂ) ^ ((P + 1) / 2) * x (cwR ((Q : ℤ) - 1) (by omega) (by omega))
      else
        (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.L *
            x (cwL (i.1.1 + 1) (by have := i.2.1.1; omega) (by have := i.2.1.2; omega)) +
          (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.R *
            x (cwR (i.1.1 - 1) (by have := i.2.1.1; omega) (by have := i.2.1.2; omega)) := by
  by_cases hneg : i.1.1 = -(Q : ℤ)
  · have hi : i = cwR (-(Q : ℤ)) le_rfl (by omega) :=
      Subtype.ext (Prod.ext hneg (i.2.2.1 hneg))
    rw [hi]
    simp [cwMatrixPQ_mulVec_negQ hP hQ x]
  · by_cases hpos : i.1.1 = (Q : ℤ)
    · have hi : i = cwL (Q : ℤ) (by omega) le_rfl :=
        Subtype.ext (Prod.ext hpos (i.2.2.2 hpos))
      rw [hi]
      have hne : (Q : ℤ) ≠ -(Q : ℤ) := by omega
      simp [hne, cwMatrixPQ_mulVec_posQ hP hQ x]
    · have hlt : i.1.1 < (Q : ℤ) := by have := i.2.1.2; omega
      have hgt : -(Q : ℤ) < i.1.1 := by have := i.2.1.1; omega
      simp [hneg, hpos, cwMatrixPQ_def, cwMatrix_mulVec_apply, hlt, hgt]

theorem inhomWalkCW_cwEmbed {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (x : EuclideanSpace ℂ (CWIndex Q)) :
    inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0 (cwEmbed Q x) =
      cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) x) := by
  ext ⟨n, ξ⟩
  rw [inhomWalkCW_def, evolutionCW_apply_coords]
  by_cases hp :
      (-(Q : ℤ) ≤ n ∧ n ≤ Q) ∧ (n = -(Q : ℤ) → ξ = Chirality.R) ∧
        (n = (Q : ℤ) → ξ = Chirality.L)
  · let i : CWIndex Q := ⟨(n, ξ), hp⟩
    have hrhs :
        cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) x) (n, ξ) =
          (cwMatrixPQ P Q *ᵥ x.ofLp) i := by
      change cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) x) i.1 =
        (Matrix.toEuclideanLin (cwMatrixPQ P Q) x).ofLp i
      exact cwEmbed_apply_coe Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) x) i
    rw [hrhs, cwMatrixPQ_def, cwMatrix_mulVec_apply]
    have hL :
        (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 n).1 ξ Chirality.L *
            cwEmbed Q x (n + 1, Chirality.L) =
          if hlt : i.1.1 < (Q : ℤ) then
            (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.L *
              x.ofLp (cwL (i.1.1 + 1) (by have := i.2.1.1; omega) (by omega))
          else 0 := by
      by_cases hlt : n < (Q : ℤ)
      · have h1 :
            (-(Q : ℤ) ≤ n + 1 ∧ n + 1 ≤ Q) ∧
              (n + 1 = -(Q : ℤ) → Chirality.L = Chirality.R) ∧
              (n + 1 = (Q : ℤ) → Chirality.L = Chirality.L) :=
          ⟨⟨by omega, by omega⟩, fun h ↦ by omega, fun _ ↦ rfl⟩
        rw [cwEmbed_eq_ofLp x h1]
        exact (dite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
      · have h1 :
            ¬((-(Q : ℤ) ≤ n + 1 ∧ n + 1 ≤ Q) ∧
              (n + 1 = -(Q : ℤ) → Chirality.L = Chirality.R) ∧
              (n + 1 = (Q : ℤ) → Chirality.L = Chirality.L)) := by
          intro h
          omega
        rw [cwEmbed_eq_zero x h1, mul_zero]
        exact (dite_eq_right_iff.mpr fun h ↦ absurd h hlt).symm
    have hR :
        (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 n).1 ξ Chirality.R *
            cwEmbed Q x (n - 1, Chirality.R) =
          if hgt : -(Q : ℤ) < i.1.1 then
            (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.R *
              x.ofLp (cwR (i.1.1 - 1) (by omega) (by have := i.2.1.2; omega))
          else 0 := by
      by_cases hgt : -(Q : ℤ) < n
      · have h2 :
            (-(Q : ℤ) ≤ n - 1 ∧ n - 1 ≤ Q) ∧
              (n - 1 = -(Q : ℤ) → Chirality.R = Chirality.R) ∧
              (n - 1 = (Q : ℤ) → Chirality.R = Chirality.L) :=
          ⟨⟨by omega, by omega⟩, fun _ ↦ rfl, fun h ↦ by omega⟩
        rw [cwEmbed_eq_ofLp x h2]
        exact (dite_eq_left_iff.mpr fun h ↦ absurd hgt h).symm
      · have h2 :
            ¬((-(Q : ℤ) ≤ n - 1 ∧ n - 1 ≤ Q) ∧
              (n - 1 = -(Q : ℤ) → Chirality.R = Chirality.R) ∧
              (n - 1 = (Q : ℤ) → Chirality.R = Chirality.L)) := by
          intro h
          omega
        rw [cwEmbed_eq_zero x h2, mul_zero]
        exact (dite_eq_right_iff.mpr fun h ↦ absurd h hgt).symm
    exact congrArg₂ (· + ·) hL hR
  · rw [cwEmbed_eq_zero (Matrix.toEuclideanLin (cwMatrixPQ P Q) x) hp]
    have hL0 :
        (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 n).1 ξ Chirality.L *
            cwEmbed Q x (n + 1, Chirality.L) = 0 := by
      by_cases hnL : n = -(Q : ℤ) ∧ ξ = Chirality.L
      · obtain ⟨rfl, rfl⟩ := hnL
        rw [inhomLocalUnitary_LL, cos_inhomAngle_rational_negQ hP hQ, Complex.ofReal_zero,
          zero_mul]
      · have h1 :
            ¬((-(Q : ℤ) ≤ n + 1 ∧ n + 1 ≤ Q) ∧
              (n + 1 = -(Q : ℤ) → Chirality.L = Chirality.R) ∧
              (n + 1 = (Q : ℤ) → Chirality.L = Chirality.L)) := by
          rintro ⟨⟨_, _⟩, hL1, _⟩
          have hne : n + 1 ≠ -(Q : ℤ) := fun heq ↦ by cases hL1 heq
          apply hp
          refine ⟨⟨by omega, by omega⟩, fun hn ↦ ?_, fun hn ↦ by omega⟩
          cases ξ with
          | L => exact absurd ⟨hn, rfl⟩ hnL
          | R => rfl
        rw [cwEmbed_eq_zero x h1, mul_zero]
    have hR0 :
        (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 n).1 ξ Chirality.R *
            cwEmbed Q x (n - 1, Chirality.R) = 0 := by
      by_cases hnR : n = (Q : ℤ) ∧ ξ = Chirality.R
      · obtain ⟨rfl, rfl⟩ := hnR
        rw [inhomLocalUnitary_RR, cos_inhomAngle_rational_posQ hP hQ, Complex.ofReal_zero,
          zero_mul]
      · have h2 :
            ¬((-(Q : ℤ) ≤ n - 1 ∧ n - 1 ≤ Q) ∧
              (n - 1 = -(Q : ℤ) → Chirality.R = Chirality.R) ∧
              (n - 1 = (Q : ℤ) → Chirality.R = Chirality.L)) := by
          rintro ⟨⟨_, _⟩, _, hR2⟩
          have hne : n - 1 ≠ (Q : ℤ) := fun heq ↦ by cases hR2 heq
          apply hp
          refine ⟨⟨by omega, by omega⟩, fun hn ↦ by omega, fun hn ↦ ?_⟩
          cases ξ with
          | L => rfl
          | R => exact absurd ⟨hn, rfl⟩ hnR
        rw [cwEmbed_eq_zero x h2, mul_zero]
    rw [hL0, hR0, add_zero]

theorem cwMatrixPQ_mem_unitaryGroup {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    cwMatrixPQ P Q ∈ Matrix.unitaryGroup (CWIndex Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hinner :
      inner ℂ (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i 1))
          (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j 1)) =
        inner ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) := by
    calc
      inner ℂ (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i 1))
          (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j 1))
          = inner ℂ
              (cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i 1)))
              (cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j 1))) :=
            ((cwEmbed Q).inner_map_map _ _).symm
      _ = inner ℂ
            (inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0 (cwEmbed Q (EuclideanSpace.single i 1)))
            (inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0
              (cwEmbed Q (EuclideanSpace.single j 1))) := by
            rw [inhomWalkCW_cwEmbed hP hQ, inhomWalkCW_cwEmbed hP hQ]
      _ = inner ℂ (cwEmbed Q (EuclideanSpace.single i 1))
            (cwEmbed Q (EuclideanSpace.single j 1)) :=
          (inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0).inner_map_map _ _
      _ = inner ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) :=
          (cwEmbed Q).inner_map_map _ _
  have hlhs :
      inner ℂ (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i 1))
          (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j 1)) =
        (star (cwMatrixPQ P Q) * cwMatrixPQ P Q) i j := by
    rw [PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi :
        (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i (1 : ℂ))).ofLp k =
          cwMatrixPQ P Q k i := by
      change (cwMatrixPQ P Q *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) k = cwMatrixPQ P Q k i
      have hsing : (EuclideanSpace.single i (1 : ℂ)).ofLp = Pi.single i 1 := by
        ext r
        simp [PiLp.single_apply, Pi.single_apply, eq_comm]
      rw [hsing, Matrix.mulVec_single_one]
      rfl
    have hj :
        (Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j (1 : ℂ))).ofLp k =
          cwMatrixPQ P Q k j := by
      change (cwMatrixPQ P Q *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) k = cwMatrixPQ P Q k j
      have hsing : (EuclideanSpace.single j (1 : ℂ)).ofLp = Pi.single j 1 := by
        ext r
        simp [PiLp.single_apply, Pi.single_apply, eq_comm]
      rw [hsing, Matrix.mulVec_single_one]
      rfl
    change inner ℂ ((Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single i 1)).ofLp k)
        ((Matrix.toEuclideanLin (cwMatrixPQ P Q) (EuclideanSpace.single j 1)).ofLp k) =
      (star (cwMatrixPQ P Q)) i k * cwMatrixPQ P Q k j
    rw [RCLike.inner_apply, hi, hj, Matrix.star_apply, starRingEnd_apply]
    ring
  have hrhs :
      inner ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) =
        (1 : Matrix (CWIndex Q) (CWIndex Q) ℂ) i j := by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
      PiLp.single_apply, Matrix.one_apply]
  rw [← hlhs, ← hrhs]
  exact hinner

/-- Confined `4Q × 4Q` matrix for `inhomWalkWC` obtained by conjugating `cwMatrixPQ P Q` via
`cwToWCIndexEquiv Q`. -/
noncomputable def confinedWCMatrixPQ (P : ℤ) (Q : ℕ) : Matrix (WCIndex Q) (WCIndex Q) ℂ :=
  Matrix.reindex (cwToWCIndexEquiv Q) (cwToWCIndexEquiv Q) (cwMatrixPQ P Q)

lemma confinedWCMatrixPQ_def (P : ℤ) (Q : ℕ) :
    confinedWCMatrixPQ P Q =
      Matrix.reindex (cwToWCIndexEquiv Q) (cwToWCIndexEquiv Q) (cwMatrixPQ P Q) := by
  rfl

@[simp]
lemma confinedWCMatrixPQ_apply (P : ℤ) (Q : ℕ) (j k : WCIndex Q) :
    confinedWCMatrixPQ P Q j k =
      cwMatrixPQ P Q ((cwToWCIndexEquiv Q).symm j) ((cwToWCIndexEquiv Q).symm k) := by
  rfl

private lemma toEuclideanLin_confinedWCMatrixPQ (P : ℤ) (Q : ℕ)
    (y : EuclideanSpace ℂ (WCIndex Q)) :
    Matrix.toEuclideanLin (confinedWCMatrixPQ P Q) y =
      cwToWCEquiv Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) ((cwToWCEquiv Q).symm y)) := by
  ext j
  change (confinedWCMatrixPQ P Q *ᵥ y.ofLp) j =
    (cwMatrixPQ P Q *ᵥ ((cwToWCEquiv Q).symm y).ofLp) ((cwToWCIndexEquiv Q).symm j)
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp only [confinedWCMatrixPQ_apply, cwToWCEquiv_symm_apply]
  rw [← (cwToWCIndexEquiv Q).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

theorem confinedWCMatrixPQ_mem_unitaryGroup {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    confinedWCMatrixPQ P Q ∈ Matrix.unitaryGroup (WCIndex Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hunit := Matrix.mem_unitaryGroup_iff'.mp (cwMatrixPQ_mem_unitaryGroup hP hQ)
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ l : WCIndex Q, (star (confinedWCMatrixPQ P Q)) j l * confinedWCMatrixPQ P Q l k) =
        ∑ i : CWIndex Q,
          (star (cwMatrixPQ P Q)) ((cwToWCIndexEquiv Q).symm j) i *
            cwMatrixPQ P Q i ((cwToWCIndexEquiv Q).symm k) := by
    simp only [Matrix.star_apply, confinedWCMatrixPQ_apply]
    exact (cwToWCIndexEquiv Q).symm.sum_comp fun i ↦
      star (cwMatrixPQ P Q i ((cwToWCIndexEquiv Q).symm j)) *
        cwMatrixPQ P Q i ((cwToWCIndexEquiv Q).symm k)
  rw [hsum, ← Matrix.mul_apply, hunit, Matrix.one_apply]
  simp [(cwToWCIndexEquiv Q).symm.injective.eq_iff]

theorem inhomWalkWC_wcEmbed {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (y : EuclideanSpace ℂ (WCIndex Q)) :
    inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0 (wcEmbed Q y) =
      wcEmbed Q (Matrix.toEuclideanLin (confinedWCMatrixPQ P Q) y) := by
  rw [inhomWalkWC_def, evolutionWC_eq_conj_evolutionCW, ← inhomWalkCW_def,
    shiftOperator_symm_wcEmbed]
  have hsymm :
      cwEmbed Q (WithLp.toLp 2 fun i ↦ y.ofLp (cwToWCIndexEquiv Q i)) =
        cwEmbed Q ((cwToWCEquiv Q).symm y) := rfl
  rw [hsymm, inhomWalkCW_cwEmbed hP hQ, shiftOperator_cwEmbed_equiv,
    toEuclideanLin_confinedWCMatrixPQ]

theorem hasEigenvalue_cwMatrixPQ_iff_confinedWCMatrixPQ (P : ℤ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (cwMatrixPQ P Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (confinedWCMatrixPQ P Q)) μ := by
  have hconj :
      (cwToWCEquiv Q).toLinearEquiv.conj (Matrix.toEuclideanLin (cwMatrixPQ P Q)) =
        Matrix.toEuclideanLin (confinedWCMatrixPQ P Q) := by
    ext y j
    simp [LinearEquiv.conj_apply, toEuclideanLin_confinedWCMatrixPQ]
  rw [← hconj, Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, LinearEquiv.conj_apply]
  constructor
  · rintro ⟨x, hx, hne⟩
    refine ⟨cwToWCEquiv Q x, ?_, fun h0 ↦ hne (by simpa using congrArg (cwToWCEquiv Q).symm h0)⟩
    change (cwToWCEquiv Q) (Matrix.toEuclideanLin (cwMatrixPQ P Q)
      ((cwToWCEquiv Q).symm ((cwToWCEquiv Q) x))) = μ • cwToWCEquiv Q x
    rw [(cwToWCEquiv Q).symm_apply_apply, hx, map_smul]
  · rintro ⟨y, hy, hne⟩
    refine ⟨(cwToWCEquiv Q).symm y, ?_,
      fun h0 ↦ hne (by simpa using congrArg (cwToWCEquiv Q) h0)⟩
    apply (cwToWCEquiv Q).injective
    simpa using hy

lemma hasEigenvalue_toLin'_iff_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    refine ⟨WithLp.toLp 2 v, ?_, fun h0 ↦ hne ?_⟩
    · ext i
      exact congrFun hv i
    · ext i
      exact congrArg (fun z : EuclideanSpace ℂ ι ↦ z.ofLp i) h0
  · rintro ⟨x, hx, hne⟩
    refine ⟨x.ofLp, ?_, fun h0 ↦ hne ?_⟩
    · ext i
      exact congrArg (fun z : EuclideanSpace ℂ ι ↦ z.ofLp i) hx
    · ext i
      exact congrFun h0 i

theorem hasEigenvalue_cwMatrixPQ_imp_inhomWalkCW {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (cwMatrixPQ P Q)) μ) :
    (toEnd (inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0)).HasEigenvalue μ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hv :
      Module.End.HasEigenvector
        (toEnd (inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0)) μ (cwEmbed Q x) := by
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      change inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0 (cwEmbed Q x) = μ • cwEmbed Q x
      rw [inhomWalkCW_cwEmbed hP hQ, Module.End.mem_eigenspace_iff.mp hx.1, map_smul]
    · intro h0
      apply hx.2
      exact (cwEmbed Q).injective (by simpa using h0)
  exact Module.End.hasEigenvalue_of_hasEigenvector hv

theorem hasEigenvalue_cwMatrixPQ_imp_inhomWalkWC {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (cwMatrixPQ P Q)) μ) :
    (toEnd (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0)).HasEigenvalue μ := by
  rw [inhomWalkWC_def, hasEigenvalue_evolutionWC_iff_evolutionCW, ← inhomWalkCW_def]
  exact hasEigenvalue_cwMatrixPQ_imp_inhomWalkCW hP hQ hμ

theorem hasEigenvalue_confinedWCMatrixPQ_imp_inhomWalkWC {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toEuclideanLin (confinedWCMatrixPQ P Q)) μ) :
    (toEnd (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0)).HasEigenvalue μ :=
  hasEigenvalue_cwMatrixPQ_imp_inhomWalkWC hP hQ
    ((hasEigenvalue_cwMatrixPQ_iff_confinedWCMatrixPQ P Q μ).mpr hμ)

end Papers.arxiv_1104_2010
