module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenping Ma, "New Quadriphase Sequences
   families with Larger Linear Span and Size", arXiv:1101.3398 (v1),
   https://arxiv.org/abs/1101.3398v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_1101_3398.GaloisRing

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Fintype.Prod

/-!
# Quadriphase Correlation Functions, Exponential Sums, and Linearized Polynomials

This module provides the analytic and finite-field exponential-sum machinery for quadriphase
sequence families over `ZMod 4` (Section 2.1 and Section 3.1 of the paper):

- `QuadriphaseSeq L`: periodic quadriphase sequences `ZMod L → ZMod 4`.
- `omega` and `omegaPow`: primitive fourth root of unity `ω = Complex.I` (`ω ^ 2 = -1`) and the
  additive-to-multiplicative character `x ↦ ω ^ x.val : ZMod 4 → ℂ`.
- `quadriphaseCorr a b τ`: periodic cross-correlation `R_{a, b}(τ) = ∑ t, ω ^ (a(t) - b(t + τ))`
  together with conjugation/norm symmetries (`star_quadriphaseCorr`, `quadriphaseCorr_symm`,
  `norm_quadriphaseCorr_add_one_symm`).
- `maxCorrMagnitude F`: maximum nontrivial correlation magnitude `R_max`.
- `sum_omegaPow_twoMulOfGF2_gfAbsTrace`: character orthogonality on `GF(2^n)`.
- `normSq_teichmullerSum_eq`: Weil squaring identity for quadratic/bilinear character sums over
  the Teichmüller set `T ⊆ GR(4, n)`.
- `exists_gaussianInt_sum_omegaPow`, `gaussianInt_mem_of_normSq_eq_four_pow`, and
  `gaussianInt_mem_of_normSq_eq_two_pow_odd`: Gaussian integer representation of character sums
  and norm characterizations for `|u + i v|² = 2 ^ (2 * k)` and `2 ^ (2 * k + 1)`.
- `card_roots_linFrob`: root-count bound `≤ 2 ^ (2 * (ρ - 1))` for linearized Frobenius
  equations over `GF(2^n)`.

## Main declarations

- `Papers.arxiv_1101_3398.QuadriphaseSeq`, `Papers.arxiv_1101_3398.omega`,
  `Papers.arxiv_1101_3398.omegaPow`, `Papers.arxiv_1101_3398.quadriphaseCorr`,
  `Papers.arxiv_1101_3398.quadriphaseCorr_symm`, `Papers.arxiv_1101_3398.maxCorrMagnitude`.
- `Papers.arxiv_1101_3398.sum_omegaPow_twoMulOfGF2_gfAbsTrace`.
- `Papers.arxiv_1101_3398.normSq_teichmullerSum_eq`.
- `Papers.arxiv_1101_3398.exists_gaussianInt_sum_omegaPow`,
  `Papers.arxiv_1101_3398.gaussianInt_mem_of_normSq_eq_four_pow`,
  `Papers.arxiv_1101_3398.gaussianInt_mem_of_normSq_eq_two_pow_odd`.
- `Papers.arxiv_1101_3398.card_roots_linFrob`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.1 (`Basic Concepts`): `quadriphaseCorr` (`R_{a,b}(\tau)`) and
    `maxCorrMagnitude` (`R_{max}`).
  - Section 3.1 (`The Correlation Function of the Sequence Family`): squaring calculation for
    `|R_{s_i,s_j}(\tau) + 1|^2` and root bound `2 ^ (2(ρ - 1) + 2e)`.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

/-- Primitive fourth root of unity `ω = i ∈ ℂ` satisfying `ω ^ 2 = -1`. -/
noncomputable def omega : ℂ := Complex.I

@[simp]
lemma omega_re : omega.re = 0 := by simp [omega]

@[simp]
lemma omega_im : omega.im = 1 := by simp [omega]

@[simp]
lemma omega_sq : omega ^ 2 = -1 := Complex.I_sq

@[simp]
lemma omega_pow_four : omega ^ 4 = 1 := Complex.I_pow_four

lemma star_omega : starRingEnd ℂ omega = -omega := Complex.conj_I

/-- The character `ZMod 4 → ℂ` sending `x ↦ ω ^ x.val`. -/
noncomputable def omegaPow (x : ZMod 4) : ℂ := omega ^ x.val

@[simp]
lemma omegaPow_zero : omegaPow 0 = 1 := by simp [omegaPow]

@[simp]
lemma omegaPow_one : omegaPow 1 = omega := by
  have hv : ZMod.val (1 : ZMod 4) = 1 := by decide
  simp [omegaPow, hv]

@[simp]
lemma omegaPow_two : omegaPow 2 = -1 := by
  have hv : ZMod.val (2 : ZMod 4) = 2 := by decide
  simp [omegaPow, hv]

@[simp]
lemma omegaPow_three : omegaPow 3 = -omega := by
  have hv : ZMod.val (3 : ZMod 4) = 3 := by decide
  rw [omegaPow, hv, pow_succ, omega_sq, neg_one_mul]

lemma omegaPow_add (x y : ZMod 4) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases y with rfl | rfl | rfl | rfl
  all_goals first
    | (rw [show ((0 : ZMod 4) + 0) = 0 by decide]; simp)
    | (rw [show ((0 : ZMod 4) + 1) = 1 by decide]; simp)
    | (rw [show ((0 : ZMod 4) + 2) = 2 by decide]; simp)
    | (rw [show ((0 : ZMod 4) + 3) = 3 by decide]; simp)
    | (rw [show ((1 : ZMod 4) + 0) = 1 by decide]; simp)
    | (rw [show ((1 : ZMod 4) + 1) = 2 by decide]; simp [← sq])
    | (rw [show ((1 : ZMod 4) + 2) = 3 by decide]; simp)
    | (rw [show ((1 : ZMod 4) + 3) = 0 by decide]
       simp [mul_neg, ← sq])
    | (rw [show ((2 : ZMod 4) + 0) = 2 by decide]; simp)
    | (rw [show ((2 : ZMod 4) + 1) = 3 by decide]; simp)
    | (rw [show ((2 : ZMod 4) + 2) = 0 by decide]; simp)
    | (rw [show ((2 : ZMod 4) + 3) = 1 by decide]; simp)
    | (rw [show ((3 : ZMod 4) + 0) = 3 by decide]; simp)
    | (rw [show ((3 : ZMod 4) + 1) = 0 by decide]
       simp [neg_mul, ← sq])
    | (rw [show ((3 : ZMod 4) + 2) = 1 by decide]; simp)
    | (rw [show ((3 : ZMod 4) + 3) = 2 by decide]
       simp [← sq])

lemma omegaPow_neg (x : ZMod 4) : omegaPow (-x) = starRingEnd ℂ (omegaPow x) := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · rw [neg_zero, omegaPow_zero, map_one]
  · rw [show -(1 : ZMod 4) = 3 by decide, omegaPow_three, omegaPow_one, star_omega]
  · rw [show -(2 : ZMod 4) = 2 by decide, omegaPow_two, map_neg, map_one]
  · rw [show -(3 : ZMod 4) = 1 by decide, omegaPow_one, omegaPow_three, map_neg, star_omega,
      neg_neg]

lemma omegaPow_sub (x y : ZMod 4) :
    omegaPow (x - y) = omegaPow x * starRingEnd ℂ (omegaPow y) := by
  rw [sub_eq_add_neg, omegaPow_add, omegaPow_neg]

lemma omegaPow_twoMulOfGF2_eq_zero {n : ℕ} {u : GF2 n} (hu : u = 0) :
    omegaPow (twoMulOfGF2 u) = 1 := by
  rw [hu, twoMulOfGF2_zero, omegaPow_zero]

lemma omegaPow_twoMulOfGF2_ne_zero {n : ℕ} {u : GF2 n} (hu : u ≠ 0) :
    omegaPow (twoMulOfGF2 u) = -1 := by
  simp [twoMulOfGF2_def, hu]

lemma norm_omegaPow (x : ZMod 4) : ‖omegaPow x‖ = 1 := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl <;>
    simp [omegaPow_zero, omegaPow_one, omegaPow_two, omegaPow_three, omega]

/-- A quadriphase sequence of period `L` over `ZMod 4`. -/
abbrev QuadriphaseSeq (L : ℕ) : Type := ZMod L → ZMod 4

/-- Periodic cross-correlation function `R_{a,b}(τ) = ∑ t ∈ ZMod L, ω ^ (a(t) - b(t + τ))`. -/
@[expose] noncomputable def quadriphaseCorr {L : ℕ} [NeZero L]
    (a b : QuadriphaseSeq L) (τ : ZMod L) : ℂ :=
  ∑ t : ZMod L, omegaPow (a t - b (t + τ))

lemma quadriphaseCorr_def {L : ℕ} [NeZero L] (a b : QuadriphaseSeq L) (τ : ZMod L) :
    quadriphaseCorr a b τ = ∑ t : ZMod L, omegaPow (a t - b (t + τ)) := rfl

lemma star_quadriphaseCorr {L : ℕ} [NeZero L] (a b : QuadriphaseSeq L) (τ : ZMod L) :
    starRingEnd ℂ (quadriphaseCorr a b τ) = quadriphaseCorr b a (-τ) := by
  rw [quadriphaseCorr_def, quadriphaseCorr_def, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight τ) _ _ fun t ↦ ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right, ← omegaPow_neg, neg_sub]

lemma quadriphaseCorr_symm {L : ℕ} [NeZero L] (a b : QuadriphaseSeq L) (τ : ZMod L) :
    quadriphaseCorr a b τ = starRingEnd ℂ (quadriphaseCorr b a (-τ)) := by
  simpa only [neg_neg] using (star_quadriphaseCorr b a (-τ)).symm

lemma norm_quadriphaseCorr_add_one_symm {L : ℕ} [NeZero L]
    (a b : QuadriphaseSeq L) (τ : ZMod L) :
    ‖quadriphaseCorr b a τ + 1‖ = ‖quadriphaseCorr a b (-τ) + 1‖ := by
  have h : quadriphaseCorr b a τ + 1 = starRingEnd ℂ (quadriphaseCorr a b (-τ) + 1) := by
    rw [map_add, map_one, star_quadriphaseCorr, neg_neg]
  rw [h, Complex.norm_conj]

/-- Maximum nontrivial correlation magnitude `R_max` of a sequence family `F`. -/
@[expose] noncomputable def maxCorrMagnitude {L : ℕ} [NeZero L] {ι : Type*}
    (F : ι → QuadriphaseSeq L) : ℝ :=
  sSup (insert 0
    {r : ℝ | ∃ (i j : ι) (τ : ZMod L), (i ≠ j ∨ τ ≠ 0) ∧ r = ‖quadriphaseCorr (F i) (F j) τ‖})

lemma maxCorrMagnitude_le {L : ℕ} [NeZero L] {ι : Type*}
    (F : ι → QuadriphaseSeq L) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (i j : ι) (τ : ZMod L), i ≠ j ∨ τ ≠ 0 → ‖quadriphaseCorr (F i) (F j) τ‖ ≤ B) :
    maxCorrMagnitude F ≤ B := by
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨i, j, τ, hne, rfl⟩)
  · exact hB
  · exact hbound i j τ hne

section CharacterSums

/-- For `n ≥ 1`, there exists `x₀ : GF2 n` with `gfAbsTrace n x₀ = 1`. -/
lemma exists_gfAbsTrace_eq_one {n : ℕ} (hn : 1 ≤ n) : ∃ x₀ : GF2 n, gfAbsTrace n x₀ = 1 := by
  classical
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ x : GF2 n, gfAbsTrace n x = 0 := fun x ↦ by
    rcases gfAbsTrace_eq_zero_or_one n x with h0 | h1
    · exact h0
    · exact (hnone x h1).elim
  let P : Polynomial (GF2 n) := ∑ r ∈ Finset.range n, Polynomial.X ^ (2 ^ r)
  have hP_eval : ∀ x : GF2 n, P.eval x = 0 := fun x ↦ by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    exact hall0 x
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hc := congrArg (fun q : Polynomial (GF2 n) ↦ q.coeff 1) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro r _ hr0
      have hne : (1 : ℕ) ≠ 2 ^ r := Nat.ne_of_lt (Nat.one_lt_two_pow hr0)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hn)).elim
  have hdeg_lt : P.natDegree < Fintype.card (GF2 n) := by
    rw [card_gf2 (by omega)]
    have hle : P.natDegree ≤ 2 ^ (n - 1) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun r hr ↦ ?_⟩
      rw [Finset.mem_range] at hr
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hcard_roots := Polynomial.card_roots' P
  have hsub : (Finset.univ : Finset (GF2 n)).val ≤ P.roots := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun x _ ↦ ?_
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact hP_eval x
  have hle_roots := Multiset.card_le_card hsub
  rw [Finset.card_val, Finset.card_univ] at hle_roots
  omega

/-- Additive character orthogonality over `GF(2^n)` for `n ≥ 1`. -/
theorem sum_omegaPow_twoMulOfGF2_gfAbsTrace {n : ℕ} (hn : 1 ≤ n) [DecidableEq (GF2 n)]
    (c : GF2 n) :
    ∑ x : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (c * x))) =
      if c = 0 then (2 ^ n : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    have hcard : (Fintype.card (GF2 n) : ℂ) = (2 : ℂ) ^ n := by
      have hc' : Fintype.card (GF2 n) = 2 ^ n := card_gf2 (by omega : n ≠ 0)
      exact_mod_cast hc'
    simp only [zero_mul, gfAbsTrace_zero, twoMulOfGF2_zero, omegaPow_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  · obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
    let y₀ := c⁻¹ * x₀
    have hy₀ : gfAbsTrace n (c * y₀) = 1 := by
      dsimp only [y₀]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, hx₀]
    set S : ℂ := ∑ x : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (c * x)))
    have hshift : S = -S := by
      calc
        S = ∑ x : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (c * (x + y₀)))) := by
          exact (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : GF2 n, (-omegaPow (twoMulOfGF2 (gfAbsTrace n (c * x)))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_add, gfAbsTrace_add, hy₀, twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n _)
            (Or.inr rfl), twoMulOfGF2_one, omegaPow_add, omegaPow_two, mul_neg_one]
        _ = -S := Finset.sum_neg_distrib
            (f := fun x : GF2 n ↦ omegaPow (twoMulOfGF2 (gfAbsTrace n (c * x))))
    have h2S : (2 : ℂ) * S = 0 := by linear_combination hshift
    exact mul_eq_zero.mp h2S |>.resolve_left (by norm_num)

/-- Bijection `(y, z) ↦ (y + z, y)` on `GF2 n × GF2 n` lifted to Teichmüller elements:
`teichmullerTwo (y + z) - teichmullerTwo y = teichmullerTwo z + galoisRingTwoMul (y * z)`. -/
lemma teichmullerTwo_add_sub_teichmullerTwo {n : ℕ} (y z : GF2 n) :
    teichmullerTwo (y + z) - teichmullerTwo y =
      teichmullerTwo z + galoisRingTwoMul (y * z) := by
  ext i; fin_cases i
  · change (teichmullerTwo (y + z) - teichmullerTwo y).coeff 0 =
      (teichmullerTwo z + galoisRingTwoMul (y * z)).coeff 0
    rw [coeff_zero_sub_two, coeff_zero_add_two, coeff_zero_teichmullerTwo,
      coeff_zero_teichmullerTwo, coeff_zero_teichmullerTwo, coeff_zero_galoisRingTwoMul, add_zero]
    calc
      y + z + y = (y + y) + z := by ring
      _ = z := by rw [CharTwo.add_self_eq_zero, zero_add]
  · change (teichmullerTwo (y + z) - teichmullerTwo y).coeff 1 =
      (teichmullerTwo z + galoisRingTwoMul (y * z)).coeff 1
    rw [coeff_one_sub_two, coeff_one_add_two, coeff_one_teichmullerTwo, coeff_one_teichmullerTwo,
      coeff_one_teichmullerTwo, coeff_one_galoisRingTwoMul, coeff_zero_teichmullerTwo,
      coeff_zero_teichmullerTwo, coeff_zero_teichmullerTwo, coeff_zero_galoisRingTwoMul]
    have h2 : ∀ a : GF2 n, a + a = 0 := CharTwo.add_self_eq_zero
    calc
      0 + 0 + y ^ 2 + (y + z) * y
        = (y ^ 2 + y ^ 2) + z * y := by ring
      _ = 0 + y * z + z * 0 := by rw [h2]; ring

private lemma frobeniusEnd_one_pow_galoisRingTwoMul {n : ℕ} (r : ℕ) (u : GF2 n) :
    (frobeniusEnd 1 n ^ r) (galoisRingTwoMul u) = galoisRingTwoMul (u ^ (2 ^ r)) := by
  have hc := frobeniusEnd_one_pow_coeff n r (galoisRingTwoMul u)
  ext i; fin_cases i
  · change ((frobeniusEnd 1 n ^ r) (galoisRingTwoMul u)).coeff 0 =
      (galoisRingTwoMul (u ^ (2 ^ r))).coeff 0
    rw [hc.1, coeff_zero_galoisRingTwoMul, coeff_zero_galoisRingTwoMul, zero_pow (by positivity)]
  · change ((frobeniusEnd 1 n ^ r) (galoisRingTwoMul u)).coeff 1 =
      (galoisRingTwoMul (u ^ (2 ^ r))).coeff 1
    rw [hc.2, coeff_one_galoisRingTwoMul, coeff_one_galoisRingTwoMul]

private lemma grAbsTrace_galoisRingTwoMul {n : ℕ} (u : GF2 n) :
    grAbsTrace n (galoisRingTwoMul u) = twoMulOfGF2 (gfAbsTrace n u) := by
  classical
  rw [grAbsTrace_def, twoMulOfGF2_def]
  simp_rw [frobeniusEnd_one_pow_galoisRingTwoMul]
  have hsum : ∑ r ∈ Finset.range n, galoisRingTwoMul (u ^ (2 ^ r)) =
      galoisRingTwoMul (gfAbsTrace n u) := by
    rw [gfAbsTrace_eq_sum]
    induction (Finset.range n) using Finset.induction_on with
    | empty =>
      ext i; fin_cases i <;> simp [coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, galoisRingTwoMul_add]
  rw [hsum, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul]
  simp

/-- Pairing `Δ : GR4 n` with `galoisRingTwoMul a` inside `Tr_1^n`. -/
lemma grAbsTrace_mul_galoisRingTwoMul {n : ℕ} (Δ : GR4 n) (a : GF2 n) :
    grAbsTrace n (Δ * galoisRingTwoMul a) =
      twoMulOfGF2 (gfAbsTrace n ((modTwo n Δ) ^ 2 * a)) := by
  have heq : Δ * galoisRingTwoMul a = galoisRingTwoMul ((modTwo n Δ) ^ 2 * a) := by
    ext i; fin_cases i
    · change (Δ * galoisRingTwoMul a).coeff 0 =
        (galoisRingTwoMul ((modTwo n Δ) ^ 2 * a)).coeff 0
      rw [coeff_zero_mul_two, coeff_zero_galoisRingTwoMul, coeff_zero_galoisRingTwoMul, mul_zero]
    · change (Δ * galoisRingTwoMul a).coeff 1 =
        (galoisRingTwoMul ((modTwo n Δ) ^ 2 * a)).coeff 1
      rw [coeff_one_mul_two, coeff_zero_galoisRingTwoMul, coeff_one_galoisRingTwoMul,
        coeff_one_galoisRingTwoMul, modTwo_apply]
      ring
  rw [heq, grAbsTrace_galoisRingTwoMul]

/-- **Weil-type squaring lemma**: for any phase function `F : GR4 n → ZMod 4` satisfying
`F (teichmullerTwo (y + z)) - F (teichmullerTwo y) = F (teichmullerTwo z) + twoMulOfGF2`
`(gfAbsTrace n (y * Ψ z))` for all `y, z : GF2 n`, the squared modulus of
`S = ∑ x : GF2 n, omegaPow (F (teichmullerTwo x))` equals
`(2 ^ n : ℂ) * ∑ z ∈ Finset.univ.filter (fun z ↦ Ψ z = 0), omegaPow (F (teichmullerTwo z))`. -/
theorem normSq_teichmullerSum_eq {n : ℕ} (hn : 1 ≤ n) [DecidableEq (GF2 n)]
    (F : GR4 n → ZMod 4) (Ψ : GF2 n → GF2 n)
    (hdiff : ∀ y z : GF2 n,
      F (teichmullerTwo (y + z)) - F (teichmullerTwo y) =
        F (teichmullerTwo z) + twoMulOfGF2 (gfAbsTrace n (y * Ψ z))) :
    (Complex.normSq (∑ x : GF2 n, omegaPow (F (teichmullerTwo x))) : ℂ) =
      (2 ^ n : ℂ) * ∑ z ∈ Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0),
        omegaPow (F (teichmullerTwo z)) := by
  set S : ℂ := ∑ x : GF2 n, omegaPow (F (teichmullerTwo x))
  have hnorm : (Complex.normSq S : ℂ) = S * starRingEnd ℂ S :=
    (Complex.mul_conj S).symm
  rw [hnorm]
  have hprod : S * starRingEnd ℂ S =
      ∑ p : GF2 n × GF2 n,
        omegaPow (F (teichmullerTwo p.1) - F (teichmullerTwo p.2)) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← omegaPow_sub]
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let e : GF2 n × GF2 n ≃ GF2 n × GF2 n :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun ⟨y, z⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  have hreindex :
      (∑ p : GF2 n × GF2 n, omegaPow (F (teichmullerTwo p.1) - F (teichmullerTwo p.2))) =
      ∑ p : GF2 n × GF2 n, omegaPow (F (teichmullerTwo (p.1 + p.2)) - F (teichmullerTwo p.1)) :=
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rw [hreindex, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hdiff, omegaPow_add, ← Finset.mul_sum]
  have hinner : ∀ z : GF2 n,
      (∑ y : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (y * Ψ z)))) =
        if Ψ z = 0 then (2 ^ n : ℂ) else 0 := by
    intro z
    have hcomm : (∑ y : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (y * Ψ z)))) =
        ∑ y : GF2 n, omegaPow (twoMulOfGF2 (gfAbsTrace n (Ψ z * y))) := by
      refine Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm]
    rw [hcomm]
    exact sum_omegaPow_twoMulOfGF2_gfAbsTrace hn (Ψ z)
  simp_rw [hinner, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _

/-- Any finite sum of fourth roots of unity `ω ^ f(i)` is a Gaussian integer `u + v * ω`
(`u, v : ℤ`). -/
lemma exists_gaussianInt_sum_omegaPow {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∃ u v : ℤ, (∑ i ∈ s, omegaPow (f i)) = (u : ℂ) + (v : ℂ) * omega := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, v, huv⟩ := ih
    rw [Finset.sum_insert ha, huv]
    rcases zmod4_cases (f a) with h | h | h | h
    · refine ⟨u + 1, v, ?_⟩
      rw [h, omegaPow_zero]; push_cast; ring
    · refine ⟨u, v + 1, ?_⟩
      rw [h, omegaPow_one]; push_cast; ring
    · refine ⟨u - 1, v, ?_⟩
      rw [h, omegaPow_two]; push_cast; ring
    · refine ⟨u, v - 1, ?_⟩
      rw [h, omegaPow_three]; push_cast; ring

private lemma even_of_sq_add_sq_eq_four_mul {u v m : ℤ} (h : u ^ 2 + v ^ 2 = 4 * m) :
    Even u ∧ Even v := by
  have hu : Even u := by
    rcases Int.even_or_odd u with he | ⟨a, rfl⟩
    · exact he
    · rcases Int.even_or_odd v with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have hlin : (2 * a + 1) ^ 2 + (b + b) ^ 2 = 4 * (a ^ 2 + a + b ^ 2) + 1 := by ring
        omega
      · have hlin : (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 =
            4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by ring
        omega
  have hv : Even v := by
    rcases Int.even_or_odd v with he | ⟨b, rfl⟩
    · exact he
    · rcases hu with ⟨a, rfl⟩
      have hlin : (a + a) ^ 2 + (2 * b + 1) ^ 2 = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by ring
      omega
  exact ⟨hu, hv⟩

/-- **Gaussian integer `2 ^ (2 * k)` norm lemma**: if `Z = u + v * ω` with `u, v : ℤ` and
`Complex.normSq Z = (2 : ℝ) ^ (2 * k)`, then `Z ∈ {2 ^ k, -2 ^ k, 2 ^ k * ω, -2 ^ k * ω}`. -/
theorem gaussianInt_mem_of_normSq_eq_four_pow {k : ℕ} {u v : ℤ}
    (hnorm : Complex.normSq ((u : ℂ) + (v : ℂ) * omega) = (2 : ℝ) ^ (2 * k)) :
    ((u : ℂ) + (v : ℂ) * omega) ∈
      ({(2 : ℂ) ^ k, -(2 : ℂ) ^ k, (2 : ℂ) ^ k * omega, -(2 : ℂ) ^ k * omega} : Set ℂ) := by
  have hint : u ^ 2 + v ^ 2 = 4 ^ k := by
    have hre : ((u : ℂ) + (v : ℂ) * omega).re = (u : ℝ) := by simp
    have him : ((u : ℂ) + (v : ℂ) * omega).im = (v : ℝ) := by simp
    rw [Complex.normSq_apply, hre, him, pow_mul] at hnorm
    norm_num at hnorm
    exact_mod_cast (by linarith : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = (4 : ℝ) ^ k)
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero] at hint ⊢
    have hu_le : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    have hv_le : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hu_cases : u = -1 ∨ u = 0 ∨ u = 1 := by
      have : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hv_cases : v = -1 ∨ v = 0 ∨ v = 1 := by
      have : -1 ≤ v ∧ v ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
    · norm_num at hint
    · right; left; simp
    · norm_num at hint
    · right; right; right; simp
    · norm_num at hint
    · right; right; left; simp
    · norm_num at hint
    · left; simp
    · norm_num at hint
  | succ k ih =>
    have hpow4 : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
    obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := even_of_sq_add_sq_eq_four_mul (hint.trans hpow4)
    have hint' : u' ^ 2 + v' ^ 2 = 4 ^ k := by
      have hsq : (u' + u') ^ 2 + (v' + v') ^ 2 = 4 * (u' ^ 2 + v' ^ 2) := by ring
      rw [hsq, hpow4] at hint
      linarith
    have hnorm' : Complex.normSq ((u' : ℂ) + (v' : ℂ) * omega) = (2 : ℝ) ^ (2 * k) := by
      have hre : ((u' : ℂ) + (v' : ℂ) * omega).re = (u' : ℝ) := by simp
      have him : ((u' : ℂ) + (v' : ℂ) * omega).im = (v' : ℝ) := by simp
      rw [Complex.normSq_apply, hre, him, pow_mul]
      norm_num
      simp only [← sq]
      exact_mod_cast hint'
    have hsub := ih hnorm' hint'
    have hmul2 : ((u' + u' : ℤ) : ℂ) + ((v' + v' : ℤ) : ℂ) * omega =
        2 * ((u' : ℂ) + (v' : ℂ) * omega) := by
      push_cast; ring
    rw [hmul2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub ⊢
    rcases hsub with h | h | h | h <;> rw [h]
    · left; rw [pow_succ']
    · right; left; rw [pow_succ']; ring
    · right; right; left; rw [pow_succ']; ring
    · right; right; right; rw [pow_succ']; ring

/-- **Gaussian integer `2 ^ (2 * k + 1)` norm lemma**: if `Z = u + v * ω` with `u, v : ℤ` and
`Complex.normSq Z = (2 : ℝ) ^ (2 * k + 1)`, then
`Z ∈ {2 ^ k * (1 + ω), 2 ^ k * (1 - ω), 2 ^ k * (-1 + ω), 2 ^ k * (-1 - ω)}`. -/
theorem gaussianInt_mem_of_normSq_eq_two_pow_odd {k : ℕ} {u v : ℤ}
    (hnorm : Complex.normSq ((u : ℂ) + (v : ℂ) * omega) = (2 : ℝ) ^ (2 * k + 1)) :
    ((u : ℂ) + (v : ℂ) * omega) ∈
      ({(2 : ℂ) ^ k * (1 + omega), (2 : ℂ) ^ k * (1 - omega),
        (2 : ℂ) ^ k * (-1 + omega), (2 : ℂ) ^ k * (-1 - omega)} : Set ℂ) := by
  have hint : u ^ 2 + v ^ 2 = 2 ^ (2 * k + 1) := by
    have hre : ((u : ℂ) + (v : ℂ) * omega).re = (u : ℝ) := by simp
    have him : ((u : ℂ) + (v : ℂ) * omega).im = (v : ℝ) := by simp
    rw [Complex.normSq_apply, hre, him] at hnorm
    exact_mod_cast (by linarith : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = (2 : ℝ) ^ (2 * k + 1))
  induction k generalizing u v with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, pow_zero, one_mul] at hint ⊢
    have hu_le : u ^ 2 ≤ 2 := by nlinarith [sq_nonneg v]
    have hv_le : v ^ 2 ≤ 2 := by nlinarith [sq_nonneg u]
    have hu_cases : u = -1 ∨ u = 0 ∨ u = 1 := by
      have : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hv_cases : v = -1 ∨ v = 0 ∨ v = 1 := by
      have : -1 ≤ v ∧ v ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
    · right; right; right; rw [Set.mem_singleton_iff]; push_cast; ring
    · norm_num at hint
    · right; right; left; push_cast; ring
    · norm_num at hint
    · norm_num at hint
    · norm_num at hint
    · right; left; push_cast; ring
    · norm_num at hint
    · left; push_cast; ring
  | succ k ih =>
    have hpow4 : (2 : ℤ) ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add]; ring
    obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := even_of_sq_add_sq_eq_four_mul (hint.trans hpow4)
    have hint' : u' ^ 2 + v' ^ 2 = 2 ^ (2 * k + 1) := by
      rw [hpow4] at hint
      linarith
    have hnorm' : Complex.normSq ((u' : ℂ) + (v' : ℂ) * omega) = (2 : ℝ) ^ (2 * k + 1) := by
      have hre : ((u' : ℂ) + (v' : ℂ) * omega).re = (u' : ℝ) := by simp
      have him : ((u' : ℂ) + (v' : ℂ) * omega).im = (v' : ℝ) := by simp
      rw [Complex.normSq_apply, hre, him, ← sq, ← sq]
      exact_mod_cast hint'
    have hsub := ih hnorm' hint'
    have hmul2 : ((u' + u' : ℤ) : ℂ) + ((v' + v' : ℤ) : ℂ) * omega =
        2 * ((u' : ℂ) + (v' : ℂ) * omega) := by
      push_cast; ring
    rw [hmul2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsub ⊢
    rcases hsub with h | h | h | h <;> rw [h]
    · left; rw [pow_succ']; ring
    · right; left; rw [pow_succ']; ring
    · right; right; left; rw [pow_succ']; ring
    · right; right; right; rw [pow_succ']; ring

/-- **Linearized Frobenius root-count bound**: for `2 * (ρ - 1) < n` and `c₀ ≠ 0`, the map
`L(z) = c₀ * z + ∑ k : Fin (ρ - 1), (a k * z ^ (2 ^ (n - (k + 1))) + b k * z ^ (2 ^ (k + 1)))`
takes any value `y : GF2 n` at most `2 ^ (2 * (ρ - 1))` times. -/
theorem card_roots_linFrob {n ρ : ℕ} (hρn : 2 * (ρ - 1) < n) [DecidableEq (GF2 n)]
    {c₀ : GF2 n} (hc₀ : c₀ ≠ 0) (a b : Fin (ρ - 1) → GF2 n) (y : GF2 n) :
    (Finset.univ.filter fun z : GF2 n ↦
      c₀ * z + ∑ k : Fin (ρ - 1),
        (a k * z ^ (2 ^ (n - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) = y).card ≤
      2 ^ (2 * (ρ - 1)) := by
  let r := ρ - 1
  let Q : Polynomial (GF2 n) :=
    Polynomial.C (c₀ ^ (2 ^ r)) * Polynomial.X ^ (2 ^ r) +
      ∑ k : Fin r,
        (Polynomial.C (a k ^ (2 ^ r)) * Polynomial.X ^ (2 ^ (r - (k.1 + 1))) +
          Polynomial.C (b k ^ (2 ^ r)) * Polynomial.X ^ (2 ^ (r + (k.1 + 1)))) -
      Polynomial.C (y ^ (2 ^ r))
  have hQ_coeff : Q.coeff (2 ^ r) = c₀ ^ (2 ^ r) := by
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C]
    have hsum0 : ∑ k : Fin r,
        (a k ^ (2 ^ r) * (if 2 ^ r = 2 ^ (r - (k.1 + 1)) then (1 : GF2 n) else 0) +
          b k ^ (2 ^ r) * (if 2 ^ r = 2 ^ (r + (k.1 + 1)) then (1 : GF2 n) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne1 : 2 ^ r ≠ 2 ^ (r - (k.1 + 1)) :=
        Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hne2 : 2 ^ r ≠ 2 ^ (r + (k.1 + 1)) :=
        Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      simp [hne1, hne2]
    have hy0 : (if 2 ^ r = 0 then y ^ (2 ^ r) else 0) = 0 := by simp
    rw [hsum0, hy0, add_zero, sub_zero]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hc := congrArg (fun p : Polynomial (GF2 n) ↦ p.coeff (2 ^ r)) hQ0
    rw [hQ_coeff, Polynomial.coeff_zero] at hc
    exact pow_ne_zero _ hc₀ hc
  have hQ_deg : Q.natDegree ≤ 2 ^ (2 * r) := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hroot : (Finset.univ.filter (fun z : GF2 n ↦
      c₀ * z + ∑ k : Fin r,
        (a k * z ^ (2 ^ (n - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) = y)).val ≤ Q.roots := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun z hz ↦ ?_
    rw [Finset.mem_val, Finset.mem_filter] at hz
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    have hpow := congrArg (fun w : GF2 n ↦ w ^ (2 ^ r)) hz.2
    rw [add_pow_char_pow _ _ 2 r, mul_pow, sum_pow_char_pow (R := GF2 n) 2 r] at hpow
    have hterms : ∑ k : Fin r,
        (a k * z ^ (2 ^ (n - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) ^ (2 ^ r) =
        ∑ k : Fin r,
          (a k ^ (2 ^ r) * z ^ (2 ^ (r - (k.1 + 1))) +
            b k ^ (2 ^ r) * z ^ (2 ^ (r + (k.1 + 1)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_pow_char_pow _ _ 2 r, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add]
      congr 2
      · have hexp : n - (k.1 + 1) + r = n + (r - (k.1 + 1)) := by omega
        rw [hexp, pow_add, pow_mul, gf2_pow_two_pow (by omega : n ≠ 0) z]
      · rw [add_comm r (k.1 + 1)]
    rw [hterms] at hpow
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C_mul,
      Polynomial.eval_X_pow, Polynomial.eval_finsetSum, Polynomial.eval_C]
    exact sub_eq_zero.mpr hpow
  calc
    (Finset.univ.filter _).card ≤ Q.roots.card := Multiset.card_le_card hroot
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 ^ (2 * r) := hQ_deg

end CharacterSums

end

end Papers.arxiv_1101_3398
