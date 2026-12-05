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

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_1101_3398.Correlation

/-!
# Core Exponential Sum `ς(γ₁, γ₂, δ)` (Equation `(11)`) and Spectrum

This module formalizes Equation `(11)` and the `2 × 2` trace system `(9)`–`(10)` of Wenping Ma
(`arXiv:1101.3398v1`, Sections 3.3 and 4):

- `varsigma e l lam γ₁ γ₂ δ`: the core exponential sum `ς(γ₁, γ₂, δ)` of Equation `(11)`
  (specializing Equation `(3)` at `ρ = 1` and `m = 2 * l`).
- `varsigma_case2_normSq`: in the `2^e`-solution case, `|ς(γ₁, γ₂, δ)|² ∈ {0, 2^(n + e)}`.
- `varsigma_mem_spectrum` and `varsigma_mem_spectrum_of_even`: exact spectrum of `ς(γ₁, γ₂, δ)`
  for `δ ≠ 0`, `δ ≠ 1` via the `2 × 2` trace system `(9)`–`(10)` and the quadratic evaluation
  `2 P(λ z) + 2 P(λ δ z)` for odd and even `l`.

## Main declarations

- `Papers.arxiv_1101_3398.varsigma`, `Papers.arxiv_1101_3398.varsigma_def`.
- `Papers.arxiv_1101_3398.varsigma_case2_normSq`,
  `Papers.arxiv_1101_3398.varsigma_mem_spectrum`,
  `Papers.arxiv_1101_3398.varsigma_mem_spectrum_of_even`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 3.3 (`Correlation Function of the Sequence family for even m and \rho = 1`),
    Equations `(9)`–`(10)`.
  - Section 4, Equation `(11)`: `varsigma`.

## Formalization notes

- In Theorem 3, the paper writes the Case `(2)` values as `-1 ± 2^{(n+e)/2}` and
  `-1 ± 2^{(n+e)/2} ω` (corresponding to `ς ∈ {± 2^{(n+e)/2}, ± 2^{(n+e)/2} ω}`). When `e` is
  even (`n + e = 2k`), `2^{(n+e)/2} = 2^k` is an integer and those 4 Gaussian integers are exact;
  when `e` is odd (`n + e = 2k + 1`), `√(2^{n+e}) = 2^k √2` is not an integer and the Gaussian
  integers of norm `2^{2k+1}` are `2^k (± 1 ± ω)` (`k = (n + e) / 2`). Both parities are proved
  unconditionally in `varsigma_mem_spectrum`, with the exact 9-element set specialized under
  `Even e` in `varsigma_mem_spectrum_of_even`.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

/-- Core exponential sum `ς(γ₁, γ₂, δ)` of Equation `(11)` (specializing Equation `(3)` at
`ρ = 1` and `m = 2 * l`). -/
@[expose] noncomputable def varsigma (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) : ℂ :=
  ∑ x : GF2 (e * (2 * l)),
    omegaPow
      (grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
            teichmullerTwo x) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)))

lemma varsigma_def (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) :
    varsigma e l lam γ₁ γ₂ δ =
      ∑ x : GF2 (e * (2 * l)),
        omegaPow
          (grAbsTrace (e * (2 * l))
              ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
                teichmullerTwo x) +
            2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
              quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x))) :=
  rfl

section Helpers

private lemma modTwo_two (n : ℕ) : modTwo n (2 : GR4 n) = 0 := by
  change ((2 : GR4 n).coeff 0) = 0
  conv_lhs => arg 2; rw [← one_add_one_eq_two]
  rw [coeff_zero_add_two, coeff_zero_one_two, CharTwo.add_self_eq_zero]


private noncomputable def varsigmaPhase (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l)))
    (X : GR4 (e * (2 * l))) : ZMod 4 :=
  grAbsTrace (e * (2 * l))
      ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * X) +
    2 * (quadFormP e (2 * l) (teichmullerTwo lam * X) +
      quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * X))

private lemma varsigmaPhase_zero (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) :
    varsigmaPhase e l lam γ₁ γ₂ δ 0 = 0 := by
  simp [varsigmaPhase, grAbsTrace_zero, quadFormP_def]

private noncomputable def varsigmaLinOp (e l : ℕ) (lam δ : GF2 (e * (2 * l)))
    (z : GF2 (e * (2 * l))) : GF2 (e * (2 * l)) :=
  (lam ^ 2 + 1) * (δ ^ 2 + 1) * z +
    lam ^ 2 * gfTrace e (2 * l) z +
    lam ^ 2 * δ * gfTrace e (2 * l) (δ * z)

private lemma varsigmaPhase_diff {e l : ℕ} {lam : GF2 (e * (2 * l))}
    (hlam : lam ^ (2 ^ e) = lam) (γ₁ γ₂ δ y z : GF2 (e * (2 * l))) :
    varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo (y + z)) -
        varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo y) =
      varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * varsigmaLinOp e l lam δ z)) := by
  let Δ : GR4 (e * (2 * l)) :=
    1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ
  have hlin :
      grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) -
          grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y) =
        grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo z) +
          twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * ((1 + δ ^ 2) * z))) := by
    rw [← grAbsTrace_sub, ← mul_sub, teichmullerTwo_add_sub_teichmullerTwo, mul_add,
      grAbsTrace_add, grAbsTrace_mul_galoisRingTwoMul]
    congr 2
    have hmodΔ : modTwo (e * (2 * l)) Δ = 1 + δ := by
      dsimp only [Δ]
      simp only [map_sub, map_add, map_mul, map_one, modTwo_two, modTwo_teichmullerTwo,
        zero_mul, add_zero, one_mul, CharTwo.sub_eq_add]
    rw [hmodΔ, add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]
    congr 1
    ring
  have hq1 := two_mul_quadFormP_teichmullerTwo_add (e := e) (m := 2 * l) lam y z
  have hq2 := two_mul_quadFormP_teichmullerTwo_add (e := e) (m := 2 * l) (lam * δ) y z
  simp only [teichmullerTwo_mul, ← mul_assoc] at hq2
  have hsum_bits :
      twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * ((1 + δ ^ 2) * z))) +
        twoMulOfGF2
          (gfAbsTrace (e * (2 * l)) (y * (lam * (lam * z + gfTrace e (2 * l) (lam * z))))) +
        twoMulOfGF2
          (gfAbsTrace (e * (2 * l))
            (y * lam * δ * (lam * δ * z + gfTrace e (2 * l) (lam * δ * z)))) =
        twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * varsigmaLinOp e l lam δ z)) := by
    rw [← twoMulOfGF2_add, ← twoMulOfGF2_add, ← gfAbsTrace_add, ← gfAbsTrace_add]
    · congr 2
      have htr1 : gfTrace e (2 * l) (lam * z) = lam * gfTrace e (2 * l) z :=
        gfTrace_mul_left hlam z
      have htr2 : gfTrace e (2 * l) (lam * δ * z) = lam * gfTrace e (2 * l) (δ * z) := by
        rw [mul_assoc, gfTrace_mul_left hlam]
      rw [htr1, htr2]
      dsimp only [varsigmaLinOp]
      ring
    · rw [← gfAbsTrace_add]; exact gfAbsTrace_eq_zero_or_one _ _
    · exact gfAbsTrace_eq_zero_or_one _ _
    · exact gfAbsTrace_eq_zero_or_one _ _
    · exact gfAbsTrace_eq_zero_or_one _ _
  dsimp only [varsigmaPhase]
  calc
    (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo (y + z)) +
          quadFormP e (2 * l)
            (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo (y + z)))) -
      (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo y) +
          quadFormP e (2 * l)
            (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo y)))
      = (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) -
          grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y)) +
        ((2 : ZMod 4) * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo (y + z)) -
          (2 : ZMod 4) * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo y)) +
        ((2 : ZMod 4) *
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo (y + z)) -
          (2 : ZMod 4) *
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo y)) := by
      ring
    _ = (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo z) +
          twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * ((1 + δ ^ 2) * z)))) +
        ((2 : ZMod 4) * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo z) +
          twoMulOfGF2
            (gfAbsTrace (e * (2 * l)) (y * (lam * (lam * z + gfTrace e (2 * l) (lam * z)))))) +
        ((2 : ZMod 4) *
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo z) +
          twoMulOfGF2
            (gfAbsTrace (e * (2 * l))
              (y * lam * δ * (lam * δ * z + gfTrace e (2 * l) (lam * δ * z))))) := by
      rw [hlin, hq1, hq2]
    _ = (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo z) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo z) +
            quadFormP e (2 * l)
              (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo z))) +
        (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * ((1 + δ ^ 2) * z))) +
          twoMulOfGF2
            (gfAbsTrace (e * (2 * l)) (y * (lam * (lam * z + gfTrace e (2 * l) (lam * z))))) +
          twoMulOfGF2
            (gfAbsTrace (e * (2 * l))
              (y * lam * δ * (lam * δ * z + gfTrace e (2 * l) (lam * δ * z))))) := by
      ring
    _ = _ := by rw [hsum_bits]

private lemma gfTrace_one_of_even (e l : ℕ) :
    gfTrace e (2 * l) 1 = 0 := by
  simp only [gfTrace_def, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [two_mul (l : GF2 (e * (2 * l))), CharTwo.add_self_eq_zero]

private lemma gfTrace_eq_zero_of_fixed_of_even {e l : ℕ} {a : GF2 (e * (2 * l))}
    (ha : a ^ (2 ^ e) = a) : gfTrace e (2 * l) a = 0 := by
  have h1 := gfTrace_mul_left (m := 2 * l) ha 1
  rw [mul_one, gfTrace_one_of_even, mul_zero] at h1
  exact h1

private lemma gfTrace_pow_two_of_even (e l : ℕ) (u : GF2 (e * (2 * l))) :
    gfTrace e (2 * l) (u ^ 2) = (gfTrace e (2 * l) u) ^ 2 := by
  have hsq : (gfTrace e (2 * l) u) ^ 2 = (gfTrace e (2 * l) u) ^ (2 ^ 1) := by rw [pow_one]
  simp only [gfTrace_def] at hsq ⊢
  rw [hsq, sum_pow_char_pow (R := GF2 (e * (2 * l))) 2 1, pow_one]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ (e * r))]

private lemma gfTrace_pow_two_pow_mul (e l j : ℕ) (u : GF2 (e * (2 * l))) :
    gfTrace e (2 * l) (u ^ (2 ^ (e * j))) = gfTrace e (2 * l) u := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [gfTrace_def]
  · induction j with
    | zero => simp
    | succ j ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ← ih]
      have hstep : ∀ v : GF2 (e * (2 * l)),
          gfTrace e (2 * l) (v ^ (2 ^ e)) = gfTrace e (2 * l) v := by
        intro v
        have hcomm : gfTrace e (2 * l) (v ^ (2 ^ e)) = (gfTrace e (2 * l) v) ^ (2 ^ e) := by
          simp only [gfTrace_def, sum_pow_char_pow (R := GF2 (e * (2 * l))) 2 e]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm (2 ^ e)]
        rw [hcomm, gfTrace_pow_two_pow he.ne' (2 * l) v]
      exact hstep _

private lemma gfPartialTrace_sq_of_fixed {k n : ℕ} {z : GF2 n} (hz : z ^ (2 ^ k) = z) :
    gfPartialTrace k n (z ^ 2) = gfPartialTrace k n z := by
  have hsq : (gfPartialTrace k n z) ^ 2 = gfPartialTrace k n (z ^ 2) := by
    have h1 : (gfPartialTrace k n z) ^ 2 = (gfPartialTrace k n z) ^ (2 ^ 1) := by rw [pow_one]
    simp only [gfPartialTrace_def] at h1 ⊢
    rw [h1, sum_pow_char_pow (R := GF2 n) 2 1, pow_one]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, mul_comm (2 ^ r) 2, pow_mul]
  rw [← hsq]
  rcases gfPartialTrace_eq_zero_or_one_of_fixed hz with h | h <;> simp [h]

private lemma card_fixedSubfield (e l : ℕ) (he : 1 ≤ e) (hl : 1 ≤ l) :
    (Finset.univ.filter fun a : GF2 (e * (2 * l)) ↦ a ^ (2 ^ e) = a).card = 2 ^ e := by
  let n := e * (2 * l)
  let P : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ e) - Polynomial.X
  let Q : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ n) - Polynomial.X
  have hn_pos : 1 ≤ n := Nat.mul_pos he (by omega)
  have he_lt : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
  have hn_lt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hP_deg : P.natDegree = 2 ^ e := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 ^ e)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact he_lt
  have hQ_deg : Q.natDegree = 2 ^ n := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 ^ n)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hn_lt
  have hP_ne : P ≠ 0 := by
    intro h0
    have hd := congrArg Polynomial.natDegree h0
    rw [hP_deg, Polynomial.natDegree_zero] at hd
    omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hd := congrArg Polynomial.natDegree h0
    rw [hQ_deg, Polynomial.natDegree_zero] at hd
    omega
  have hQ_roots : Q.roots.card = 2 ^ n := by
    have hsub : (Finset.univ : Finset (GF2 n)) ⊆ Q.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr (gf2_pow_two_pow (by omega) x)
    have hle1 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots)
    rw [Finset.card_univ, card_gf2 (by omega)] at hle1
    have hle2 : Q.roots.card ≤ 2 ^ n := by
      rw [← hQ_deg]; exact Polynomial.card_roots' Q
    omega
  have hdvd_exp : 2 ^ e - 1 ∣ 2 ^ n - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right e (2 * l))
  have hP_dvd_Q : P ∣ Q := by
    obtain ⟨d, hd⟩ := hdvd_exp
    have hP_fac : P = Polynomial.X * (Polynomial.X ^ (2 ^ e - 1) - 1) := by
      dsimp only [P]
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hQ_fac : Q = Polynomial.X * ((Polynomial.X ^ (2 ^ e - 1)) ^ d - 1) := by
      dsimp only [Q]
      rw [mul_sub, mul_one, ← pow_mul, ← hd, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hP_fac, hQ_fac]
    have hdvd1 := sub_dvd_pow_sub_pow (Polynomial.X ^ (2 ^ e - 1)) (1 : Polynomial (GF2 n)) d
    rw [one_pow] at hdvd1
    exact mul_dvd_mul_left Polynomial.X hdvd1
  obtain ⟨R, hQR⟩ := hP_dvd_Q
  have hR_ne : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQR
    exact hQ_ne hQR
  have hdeg_sum : 2 ^ n = 2 ^ e + R.natDegree := by
    rw [← hQ_deg, hQR, Polynomial.natDegree_mul hP_ne hR_ne, hP_deg]
  have hroots_sum : 2 ^ n = P.roots.card + R.roots.card := by
    rw [← hQ_roots, hQR, Polynomial.roots_mul (mul_ne_zero hP_ne hR_ne), Multiset.card_add]
  have hP_card : P.roots.card = 2 ^ e := by
    have h1 := Polynomial.card_roots' P
    have h2 := Polynomial.card_roots' R
    rw [hP_deg] at h1
    omega
  have hP_deriv : Polynomial.derivative P = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpow2 : 2 ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel he]
    have htwo : ((2 ^ e : ℕ) : GF2 n) = 0 := by
      rw [hpow2, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_eq_zero_of_left CharTwo.two_eq_zero _
    rw [htwo, map_zero, zero_mul, zero_sub]
  have hP_nodup : P.roots.Nodup := by
    refine Polynomial.nodup_roots ?_
    refine ⟨0, -1, ?_⟩
    rw [hP_deriv]
    ring
  have hfilter_eq : (Finset.univ.filter fun a : GF2 n ↦ a ^ (2 ^ e) = a) = P.roots.toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  rw [hfilter_eq, Multiset.toFinset_card_of_nodup hP_nodup, hP_card]

private lemma fixed_pow_two_pow_mul {n e : ℕ} {a : GF2 n} (ha : a ^ (2 ^ e) = a) (r : ℕ) :
    a ^ (2 ^ (e * r)) = a := by
  induction r with
  | zero => simp
  | succ r ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, ha]

private lemma fixed_sq {n e : ℕ} {a : GF2 n} (ha : a ^ (2 ^ e) = a) :
    (a ^ 2) ^ (2 ^ e) = a ^ 2 := by
  rw [← pow_mul, mul_comm 2 (2 ^ e), pow_mul, ha]

private lemma fixed_div {n e : ℕ} {a b : GF2 n} (ha : a ^ (2 ^ e) = a) (hb : b ^ (2 ^ e) = b) :
    (a / b) ^ (2 ^ e) = a / b := by
  rw [div_pow, ha, hb]

private lemma fixed_add {n e : ℕ} {a b : GF2 n} (ha : a ^ (2 ^ e) = a) (hb : b ^ (2 ^ e) = b) :
    (a + b) ^ (2 ^ e) = a + b := by
  rw [add_pow_char_pow a b 2 e, ha, hb]

private lemma fixed_mul {n e : ℕ} {a b : GF2 n} (ha : a ^ (2 ^ e) = a) (hb : b ^ (2 ^ e) = b) :
    (a * b) ^ (2 ^ e) = a * b := by
  rw [mul_pow, ha, hb]

private lemma ker_varsigmaLinOp_case1 {e l : ℕ} (he : 1 ≤ e) {lam δ : GF2 (e * (2 * l))}
    (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hδ1 : δ ≠ 1)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) ≠ (lam ^ 2 + 1) / lam ^ 2)
    (z : GF2 (e * (2 * l))) :
    varsigmaLinOp e l lam δ z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [varsigmaLinOp, hz]⟩
  have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hlam1
  have hδ2_add1 : δ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hδ1
  let cLam := (lam ^ 2 + 1) / lam ^ 2
  have hcLam0 : cLam ≠ 0 := div_ne_zero hlam2_add1 (pow_ne_zero 2 hlam0)
  have hcLam_fix : cLam ^ (2 ^ e) = cLam :=
    fixed_div (fixed_add (fixed_sq hlam) (one_pow _)) (fixed_sq hlam)
  let a := gfTrace e (2 * l) (δ * z)
  let b := gfTrace e (2 * l) z
  have ha_fix : a ^ (2 ^ e) = a := gfTrace_pow_two_pow (by omega) (2 * l) (δ * z)
  have hb_fix : b ^ (2 ^ e) = b := gfTrace_pow_two_pow (by omega) (2 * l) z
  have hz_eq : z = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (δ * a + b) := by
    have h1 : lam ^ 2 * (cLam * (δ ^ 2 + 1) * z + (δ * a + b)) = 0 := by
      have hmul : lam ^ 2 * cLam = lam ^ 2 + 1 := mul_div_cancel₀ _ (pow_ne_zero 2 hlam0)
      calc
        lam ^ 2 * (cLam * (δ ^ 2 + 1) * z + (δ * a + b))
          = (lam ^ 2 * cLam) * (δ ^ 2 + 1) * z + lam ^ 2 * b + lam ^ 2 * δ * a := by ring
        _ = varsigmaLinOp e l lam δ z := by rw [hmul]; rfl
        _ = 0 := hz
    have h2 : cLam * (δ ^ 2 + 1) * z + (δ * a + b) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hlam0)
    have h3 : cLam * (δ ^ 2 + 1) * z = δ * a + b := by
      calc
        cLam * (δ ^ 2 + 1) * z
          = (cLam * (δ ^ 2 + 1) * z + (δ * a + b)) + (δ * a + b) := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = δ * a + b := by rw [h2, zero_add]
    calc
      z = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (cLam * (δ ^ 2 + 1) * z) := by
            field_simp [hcLam0, hδ2_add1]
      _ = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (δ * a + b) := by rw [h3]
  let A := gfTrace e (2 * l) (δ / (δ ^ 2 + 1))
  let B := gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) + cLam
  have htr_b : A * a + B * b = 0 := by
    have htb : b = cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) := by
      have hlin : z = cLam⁻¹ * a * (δ / (δ ^ 2 + 1)) + cLam⁻¹ * b * (1 / (δ ^ 2 + 1)) := by
        rw [hz_eq]; ring
      calc
        b = gfTrace e (2 * l) z := rfl
        _ = gfTrace e (2 * l) (cLam⁻¹ * a * (δ / (δ ^ 2 + 1))) +
              gfTrace e (2 * l) (cLam⁻¹ * b * (1 / (δ ^ 2 + 1))) := by
              rw [hlin, gfTrace_add]
        _ = cLam⁻¹ * a * A + cLam⁻¹ * b * gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) := by
              rw [gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) ha_fix),
                gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) hb_fix)]
        _ = cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) := by ring
    have hmul : cLam * b = A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b := by
      calc
        cLam * b = cLam * (cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b)) := by
              rw [← htb]
        _ = A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b := by
              field_simp [hcLam0]
    calc
      A * a + B * b
        = (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) + cLam * b := by
            dsimp only [B]; ring
      _ = cLam * b + cLam * b := by rw [hmul]
      _ = 0 := CharTwo.add_self_eq_zero _
  have htr_a : B * a + A * b = 0 := by
    have hsq_id : gfTrace e (2 * l) (δ ^ 2 / (δ ^ 2 + 1)) =
        gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) := by
      have hsplit : δ ^ 2 / (δ ^ 2 + 1) = 1 + 1 / (δ ^ 2 + 1) := by
        field_simp [hδ2_add1]
        calc
          δ ^ 2 = (δ ^ 2 + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
          _ = δ ^ 2 + 1 + 1 := by ring
      rw [hsplit, gfTrace_add, gfTrace_one_of_even, zero_add]
    have hta : a = cLam⁻¹ * (gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b) := by
      have hlin : δ * z =
          cLam⁻¹ * a * (δ ^ 2 / (δ ^ 2 + 1)) + cLam⁻¹ * b * (δ / (δ ^ 2 + 1)) := by
        rw [hz_eq]; ring
      calc
        a = gfTrace e (2 * l) (δ * z) := rfl
        _ = gfTrace e (2 * l) (cLam⁻¹ * a * (δ ^ 2 / (δ ^ 2 + 1))) +
              gfTrace e (2 * l) (cLam⁻¹ * b * (δ / (δ ^ 2 + 1))) := by
              rw [hlin, gfTrace_add]
        _ = cLam⁻¹ * a * gfTrace e (2 * l) (δ ^ 2 / (δ ^ 2 + 1)) + cLam⁻¹ * b * A := by
              rw [gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) ha_fix),
                gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) hb_fix)]
        _ = cLam⁻¹ * (gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b) := by
              rw [hsq_id]; ring
    have hmul : cLam * a = gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b := by
      calc
        cLam * a = cLam * (cLam⁻¹ * (gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b)) := by
              rw [← hta]
        _ = gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b := by
              field_simp [hcLam0]
    calc
      B * a + A * b
        = (gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * a + A * b) + cLam * a := by
            dsimp only [B]; ring
      _ = cLam * a + cLam * a := by rw [hmul]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hAB_sum : A + B = gfTrace e (2 * l) ((1 + δ)⁻¹) + cLam := by
    have hfrac : δ / (δ ^ 2 + 1) + 1 / (δ ^ 2 + 1) = (1 + δ)⁻¹ := by
      have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
        rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
      rw [hsq]
      have h1δ : 1 + δ ≠ 0 := by
        intro h0; exact hδ2_add1 (by rw [hsq, h0, zero_pow two_ne_zero])
      field_simp [h1δ]
      ring
    calc
      A + B =
          (gfTrace e (2 * l) (δ / (δ ^ 2 + 1)) + gfTrace e (2 * l) (1 / (δ ^ 2 + 1))) + cLam := by
            dsimp only [A, B]; ring
      _ = gfTrace e (2 * l) (δ / (δ ^ 2 + 1) + 1 / (δ ^ 2 + 1)) + cLam := by rw [← gfTrace_add]
      _ = gfTrace e (2 * l) ((1 + δ)⁻¹) + cLam := by rw [hfrac]
  have hAB_ne : A + B ≠ 0 := by
    rw [hAB_sum]
    intro h0
    apply htrace
    calc
      gfTrace e (2 * l) ((1 + δ)⁻¹)
        = (gfTrace e (2 * l) ((1 + δ)⁻¹) + cLam) + cLam := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = cLam := by rw [h0, zero_add]
  have hab_eq : a = b := by
    have hsum : (A + B) * (a + b) = 0 := by
      calc
        (A + B) * (a + b) = (A * a + B * b) + (B * a + A * b) := by ring
        _ = 0 := by rw [htr_b, htr_a, add_zero]
    have hab0 : a + b = 0 := (mul_eq_zero.mp hsum).resolve_left hAB_ne
    calc
      a = (a + b) + b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = b := by rw [hab0, zero_add]
  have ha0 : a = 0 := by
    have hsum : (A + B) * a = 0 := by
      calc
        (A + B) * a = A * a + B * b := by rw [hab_eq]; ring
        _ = 0 := htr_b
    exact (mul_eq_zero.mp hsum).resolve_left hAB_ne
  have hb0 : b = 0 := hab_eq ▸ ha0
  rw [hz_eq, ha0, hb0, mul_zero, zero_add, mul_zero]

private lemma ker_varsigmaLinOp_case2 {e l : ℕ} (he : 1 ≤ e) {lam δ : GF2 (e * (2 * l))}
    (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hδ1 : δ ≠ 1)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2)
    (z : GF2 (e * (2 * l))) :
    varsigmaLinOp e l lam δ z = 0 ↔
      ∃ a : GF2 (e * (2 * l)), a ^ (2 ^ e) = a ∧
        z = (lam ^ 2 / (lam ^ 2 + 1)) * (1 + δ)⁻¹ * a := by
  have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hlam1
  have hδ2_add1 : δ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hδ1
  have h1_add_δ : 1 + δ ≠ 0 := by
    intro h0
    apply hδ2_add1
    have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
      rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
    rw [hsq, h0, zero_pow two_ne_zero]
  let cLam := (lam ^ 2 + 1) / lam ^ 2
  have hcLam0 : cLam ≠ 0 := div_ne_zero hlam2_add1 (pow_ne_zero 2 hlam0)
  have hcLam_fix : cLam ^ (2 ^ e) = cLam :=
    fixed_div (fixed_add (fixed_sq hlam) (one_pow _)) (fixed_sq hlam)
  constructor
  · intro hz
    let a := gfTrace e (2 * l) (δ * z)
    let b := gfTrace e (2 * l) z
    have ha_fix : a ^ (2 ^ e) = a := gfTrace_pow_two_pow (by omega) (2 * l) (δ * z)
    have hb_fix : b ^ (2 ^ e) = b := gfTrace_pow_two_pow (by omega) (2 * l) z
    have hz_eq : z = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (δ * a + b) := by
      have h1 : lam ^ 2 * (cLam * (δ ^ 2 + 1) * z + (δ * a + b)) = 0 := by
        have hmul : lam ^ 2 * cLam = lam ^ 2 + 1 := mul_div_cancel₀ _ (pow_ne_zero 2 hlam0)
        calc
          lam ^ 2 * (cLam * (δ ^ 2 + 1) * z + (δ * a + b))
            = (lam ^ 2 * cLam) * (δ ^ 2 + 1) * z + lam ^ 2 * b + lam ^ 2 * δ * a := by ring
          _ = varsigmaLinOp e l lam δ z := by rw [hmul]; rfl
          _ = 0 := hz
      have h2 : cLam * (δ ^ 2 + 1) * z + (δ * a + b) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hlam0)
      have h3 : cLam * (δ ^ 2 + 1) * z = δ * a + b := by
        calc
          cLam * (δ ^ 2 + 1) * z
            = (cLam * (δ ^ 2 + 1) * z + (δ * a + b)) + (δ * a + b) := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = δ * a + b := by rw [h2, zero_add]
      calc
        z = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (cLam * (δ ^ 2 + 1) * z) := by
              field_simp [hcLam0, hδ2_add1]
        _ = cLam⁻¹ * (δ ^ 2 + 1)⁻¹ * (δ * a + b) := by rw [h3]
    let A := gfTrace e (2 * l) (δ / (δ ^ 2 + 1))
    let B := gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) + cLam
    have htr_b : A * a + B * b = 0 := by
      have htb : b = cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) := by
        have hlin : z = cLam⁻¹ * a * (δ / (δ ^ 2 + 1)) + cLam⁻¹ * b * (1 / (δ ^ 2 + 1)) := by
          rw [hz_eq]; ring
        calc
          b = gfTrace e (2 * l) z := rfl
          _ = gfTrace e (2 * l) (cLam⁻¹ * a * (δ / (δ ^ 2 + 1))) +
                gfTrace e (2 * l) (cLam⁻¹ * b * (1 / (δ ^ 2 + 1))) := by
                rw [hlin, gfTrace_add]
          _ = cLam⁻¹ * a * A + cLam⁻¹ * b * gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) := by
                rw [gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) ha_fix),
                  gfTrace_mul_left (fixed_mul (by rw [inv_pow, hcLam_fix]) hb_fix)]
          _ = cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) := by ring
      have hmul : cLam * b = A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b := by
        calc
          cLam * b = cLam * (cLam⁻¹ * (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b)) := by
                rw [← htb]
          _ = A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b := by
                field_simp [hcLam0]
      calc
        A * a + B * b
          = (A * a + gfTrace e (2 * l) (1 / (δ ^ 2 + 1)) * b) + cLam * b := by
              dsimp only [B]; ring
        _ = cLam * b + cLam * b := by rw [hmul]
        _ = 0 := CharTwo.add_self_eq_zero _
    have hAB_eq : A = B := by
      have hfrac : δ / (δ ^ 2 + 1) + 1 / (δ ^ 2 + 1) = (1 + δ)⁻¹ := by
        have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
          rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
        rw [hsq]
        field_simp [h1_add_δ]
        ring
      have hsum : A + B = 0 := by
        calc
          A + B = gfTrace e (2 * l) (δ / (δ ^ 2 + 1) + 1 / (δ ^ 2 + 1)) + cLam := by
                dsimp only [A, B]; rw [← add_assoc, ← gfTrace_add]
          _ = cLam + cLam := by rw [hfrac, htrace]
          _ = 0 := CharTwo.add_self_eq_zero _
      calc
        A = (A + B) + B := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = B := by rw [hsum, zero_add]
    have hB_ne : B ≠ 0 := by
      have hsq1 : 1 / (δ ^ 2 + 1) = ((1 + δ)⁻¹) ^ 2 := by
        have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
          rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
        rw [hsq, inv_pow, one_div]
      have hB_val : B = (lam ^ 2 + 1) / lam ^ 4 := by
        dsimp only [B]
        rw [hsq1, gfTrace_pow_two_of_even, htrace]
        dsimp only [cLam]
        field_simp [hlam0]
        calc
          lam ^ 2 + 1 + lam ^ 2
            = (lam ^ 2 + lam ^ 2) + 1 := by ring
          _ = 0 + 1 := by rw [CharTwo.add_self_eq_zero]
          _ = 1 := zero_add 1
      rw [hB_val]
      exact div_ne_zero hlam2_add1 (pow_ne_zero 4 hlam0)
    have hab_eq : a = b := by
      have hmul : B * (a + b) = 0 := by
        calc
          B * (a + b) = A * a + B * b := by rw [hAB_eq]; ring
          _ = 0 := htr_b
      have hab0 : a + b = 0 := (mul_eq_zero.mp hmul).resolve_left hB_ne
      calc
        a = (a + b) + b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = b := by rw [hab0, zero_add]
    refine ⟨a, ha_fix, ?_⟩
    have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
      rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
    rw [hz_eq, ← hab_eq, hsq]
    have hfac : δ * a + a = (1 + δ) * a := by ring
    rw [hfac]
    dsimp only [cLam]
    rw [inv_div]
    field_simp [hlam0, hlam2_add1, h1_add_δ]
  · rintro ⟨a, ha_fix, rfl⟩
    let cInv := lam ^ 2 / (lam ^ 2 + 1)
    have hcInv_fix : cInv ^ (2 ^ e) = cInv :=
      fixed_div (fixed_sq hlam) (fixed_add (fixed_sq hlam) (one_pow _))
    have htrz : gfTrace e (2 * l) (cInv * (1 + δ)⁻¹ * a) = a := by
      have hrew : cInv * (1 + δ)⁻¹ * a = (cInv * a) * (1 + δ)⁻¹ := by ring
      rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha_fix), htrace]
      dsimp only [cInv]
      field_simp [hlam0, hlam2_add1]
    have htrδz : gfTrace e (2 * l) (δ * (cInv * (1 + δ)⁻¹ * a)) = a := by
      have hfrac : δ * (1 + δ)⁻¹ = 1 + (1 + δ)⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul₀ h1_add_δ, add_mul, one_mul, inv_mul_cancel₀ h1_add_δ]
        calc
          δ = δ + (1 + 1) := by rw [CharTwo.add_self_eq_zero 1, add_zero]
          _ = 1 + δ + 1 := by ring
      have hrew : δ * (cInv * (1 + δ)⁻¹ * a) = (cInv * a) * (1 + (1 + δ)⁻¹) := by
        calc
          δ * (cInv * (1 + δ)⁻¹ * a) = (cInv * a) * (δ * (1 + δ)⁻¹) := by ring
          _ = (cInv * a) * (1 + (1 + δ)⁻¹) := by rw [hfrac]
      rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha_fix), gfTrace_add,
        gfTrace_one_of_even, zero_add, htrace]
      dsimp only [cInv]
      field_simp [hlam0, hlam2_add1]
    dsimp only [varsigmaLinOp]
    rw [htrz, htrδz]
    have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
      rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
    rw [hsq]
    field_simp [hlam0, hlam2_add1, h1_add_δ]
    have h0 : 1 + δ + 1 + δ = 0 := by
      calc
        1 + δ + 1 + δ = (1 + 1) + (δ + δ) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    rw [h0, mul_zero]

private lemma quadFormP_pair_eval_case2 {e l : ℕ}
    {lam δ a : GF2 (e * (2 * l))}
    (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hδ1 : δ ≠ 1) (ha : a ^ (2 ^ e) = a)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2) :
    let z := (lam ^ 2 / (lam ^ 2 + 1)) * (1 + δ)⁻¹ * a
    let cP := if Odd l then lam ^ 2 / (1 + lam ^ 2) else lam ^ 2 / (1 + lam)
    (2 : ZMod 4) *
        (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo z) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo z)) =
      twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (cP * z)) := by
  intro z cP
  have htwo : ∀ u : GF2 (e * (2 * l)), (2 : GF2 (e * (2 * l))) * u = 0 := fun u ↦ by
    rw [two_mul u, CharTwo.add_self_eq_zero]
  have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hlam1
  have h1_add_lam2 : 1 + lam ^ 2 ≠ 0 := by rw [add_comm]; exact hlam2_add1
  have h1_add_lam : 1 + lam ≠ 0 := by
    intro h0; exact hlam2_add1 (by
      have hsq : lam ^ 2 + 1 = (1 + lam) ^ 2 := by
        rw [add_pow_char (1 : GF2 (e * (2 * l))) lam 2, one_pow]; ring
      rw [hsq, h0, zero_pow two_ne_zero])
  have hδ2_add1 : δ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hδ1
  have h1_add_δ : 1 + δ ≠ 0 := by
    intro h0; exact hδ2_add1 (by
      have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
        rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
      rw [hsq, h0, zero_pow two_ne_zero])
  have heven_m : Even (2 * l) := ⟨l, two_mul l⟩
  have hdiv2 : 2 * l / 2 = l := Nat.mul_div_right l (by decide)
  rw [mul_add, two_mul_quadFormP_eq, two_mul_quadFormP_eq]
  simp only [heven_m, ↓reduceIte, hdiv2, map_mul, modTwo_teichmullerTwo]
  rw [← twoMulOfGF2_add]
  · congr 1
    let α := (lam ^ 3 * a) / (lam ^ 2 + 1)
    let u := (1 + δ)⁻¹
    have hlam3_fix : (lam ^ 3) ^ (2 ^ e) = lam ^ 3 := by
      have h3 : lam ^ 3 = lam * lam ^ 2 := by ring
      rw [h3]; exact fixed_mul hlam (fixed_sq hlam)
    have hα_fix : α ^ (2 ^ e) = α :=
      fixed_div (fixed_mul hlam3_fix ha) (fixed_add (fixed_sq hlam) (one_pow _))
    have h1 : lam * z = α * u := by
      dsimp only [z, α, u]; ring
    have h2 : lam * δ * z = α * (1 + u) := by
      have hfrac : δ * (1 + δ)⁻¹ = 1 + (1 + δ)⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul₀ h1_add_δ, add_mul, one_mul, inv_mul_cancel₀ h1_add_δ]
        calc
          δ = δ + (1 + 1) := by rw [CharTwo.add_self_eq_zero 1, add_zero]
          _ = 1 + δ + 1 := by ring
      calc
        lam * δ * z = (lam ^ 3 * a / (lam ^ 2 + 1)) * (δ * (1 + δ)⁻¹) := by
              dsimp only [z]; ring
        _ = α * (1 + u) := by rw [hfrac]
    have hpair_term : ∀ k : ℕ,
        (lam * z) ^ (2 ^ (e * k) + 1) + (lam * δ * z) ^ (2 ^ (e * k) + 1) =
          α ^ 2 * (1 + u + u ^ (2 ^ (e * k))) := by
      intro k
      rw [h1, h2, mul_pow, mul_pow, pow_add α, pow_one, pow_add u, pow_one,
        pow_add (1 + u), pow_one, fixed_pow_two_pow_mul hα_fix k,
        add_pow_char_pow 1 u 2 (e * k), one_pow]
      have hα2 : α * α = α ^ 2 := (sq α).symm
      calc
        α * α * (u ^ 2 ^ (e * k) * u) + α * α * ((1 + u ^ 2 ^ (e * k)) * (1 + u))
          = (α * α) *
              ((u ^ 2 ^ (e * k) * u + u ^ 2 ^ (e * k) * u) + (1 + u + u ^ 2 ^ (e * k))) := by
              ring
        _ = α ^ 2 * (1 + u + u ^ 2 ^ (e * k)) := by
              rw [hα2, CharTwo.add_self_eq_zero, zero_add]
    have hico_zero :
        (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * (2 * l)) ((lam * z) ^ (2 ^ (e * j) + 1))) +
          (∑ j ∈ Finset.Ico 1 l,
            gfAbsTrace (e * (2 * l)) ((lam * δ * z) ^ (2 ^ (e * j) + 1))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← gfAbsTrace_add, hpair_term j, ← gfPartialTrace_gfTrace,
        gfTrace_mul_left (fixed_sq hα_fix), gfTrace_add, gfTrace_add,
        gfTrace_one_of_even, gfTrace_pow_two_pow_mul, zero_add,
        CharTwo.add_self_eq_zero, mul_zero, gfPartialTrace_zero]
    have hmid_val :
        gfPartialTrace (e * l) (e * (2 * l)) ((lam * z) ^ (2 ^ (e * l) + 1)) +
          gfPartialTrace (e * l) (e * (2 * l)) ((lam * δ * z) ^ (2 ^ (e * l) + 1)) =
        gfAbsTrace (e * (2 * l)) (cP * z) := by
      rw [← gfPartialTrace_add, hpair_term l]
      have hsplit_tr :
          gfPartialTrace (e * l) (e * (2 * l)) (α ^ 2 * (1 + u + u ^ (2 ^ (e * l)))) =
            gfPartialTrace e (e * (2 * l))
              (α ^ 2 * ((l : GF2 (e * (2 * l))) + gfTrace e (2 * l) u)) := by
        simp only [gfPartialTrace_def, gfTrace_def]
        have hrange_split : ∀ (m : ℕ) (f : ℕ → GF2 (e * (2 * l))),
            (∑ i ∈ Finset.range (e * m), f i) =
              ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range e, f (e * k + r) := by
          intro m f
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ihm]
        rw [hrange_split]
        have hinner : ∀ k ∈ Finset.range l,
            (∑ r ∈ Finset.range e, (α ^ 2 * (1 + u + u ^ (2 ^ (e * l)))) ^ (2 ^ (e * k + r))) =
            (∑ r ∈ Finset.range e, (α ^ 2) ^ (2 ^ (e * k + r))) +
              (∑ r ∈ Finset.range e, (α ^ 2 * u ^ (2 ^ (e * k))) ^ (2 ^ r)) +
              (∑ r ∈ Finset.range e, (α ^ 2 * u ^ (2 ^ (e * (l + k)))) ^ (2 ^ r)) := by
          intro k _
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_add, mul_add, add_pow_char_pow _ _ 2 (e * k + r),
            add_pow_char_pow _ _ 2 (e * k + r)]
          congr 1
          · congr 1
            · rw [mul_one]
            · rw [mul_pow, mul_pow]
              congr 1
              · rw [add_comm (e * k) r, pow_add, pow_mul, ← pow_mul, mul_comm (2 ^ r), pow_mul,
                  fixed_pow_two_pow_mul (fixed_sq hα_fix) k]
              · rw [← pow_mul, ← pow_add]
          · rw [mul_pow, mul_pow]
            congr 1
            · rw [add_comm (e * k) r, pow_add, pow_mul, ← pow_mul, mul_comm (2 ^ r), pow_mul,
                fixed_pow_two_pow_mul (fixed_sq hα_fix) k]
            · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
              congr 1
              have : e * l + (e * k + r) = e * (l + k) + r := by ring
              rw [this]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hterm1 :
            (∑ k ∈ Finset.range l, ∑ r ∈ Finset.range e, (α ^ 2) ^ (2 ^ (e * k + r))) =
              ∑ r ∈ Finset.range e, (α ^ 2 * (l : GF2 (e * (2 * l)))) ^ (2 ^ r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hconst : ∀ k ∈ Finset.range l, (α ^ 2) ^ (2 ^ (e * k + r)) = (α ^ 2) ^ (2 ^ r) := by
            intro k _
            rw [add_comm (e * k) r, pow_add, pow_mul, ← pow_mul, mul_comm (2 ^ r), pow_mul,
              fixed_pow_two_pow_mul (fixed_sq hα_fix) k]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_pow]
          have hlpow : ∀ m : ℕ, (l : GF2 (e * (2 * l))) ^ (2 ^ m) = (l : GF2 (e * (2 * l))) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, pow_mul, ihm]
              rcases Nat.even_or_odd l with ⟨q, rfl⟩ | ⟨q, rfl⟩
              · have h0 : ((q + q : ℕ) : GF2 (e * (2 * (q + q)))) = 0 := by
                  push_cast; exact CharTwo.add_self_eq_zero _
                rw [h0, zero_pow two_ne_zero]
              · have h1 : ((2 * q + 1 : ℕ) : GF2 (e * (2 * (2 * q + 1)))) = 1 := by
                  push_cast; rw [htwo, zero_add]
                rw [h1, one_pow]
          rw [hlpow r, mul_comm (l : GF2 (e * (2 * l)))]
        have hterm23 :
            (∑ k ∈ Finset.range l, ∑ r ∈ Finset.range e, (α ^ 2 * u ^ (2 ^ (e * k))) ^ (2 ^ r)) +
              (∑ k ∈ Finset.range l,
                ∑ r ∈ Finset.range e, (α ^ 2 * u ^ (2 ^ (e * (l + k)))) ^ (2 ^ r)) =
              ∑ r ∈ Finset.range e,
                (α ^ 2 * ∑ j ∈ Finset.range (2 * l), u ^ (2 ^ (e * j))) ^ (2 ^ r) := by
          have hrange2 :
              (∑ j ∈ Finset.range (2 * l), u ^ (2 ^ (e * j))) =
                (∑ k ∈ Finset.range l, u ^ (2 ^ (e * k))) +
                  ∑ k ∈ Finset.range l, u ^ (2 ^ (e * (l + k))) := by
            have h2l : 2 * l = l + l := two_mul l
            have hsplit := Finset.sum_range_add (fun j ↦ u ^ (2 ^ (e * j))) l l
            rw [← h2l] at hsplit
            exact hsplit
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range l), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hrange2, mul_add, add_pow_char_pow _ _ 2 r, Finset.mul_sum, Finset.mul_sum,
            sum_pow_char_pow (R := GF2 (e * (2 * l))) 2 r,
            sum_pow_char_pow (R := GF2 (e * (2 * l))) 2 r]
        rw [hterm1, add_assoc, hterm23, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_add, add_pow_char_pow _ _ 2 r]
      rw [hsplit_tr, htrace]
      have htrz : gfTrace e (2 * l) z = a := by
        have hrew : z = ((lam ^ 2 / (lam ^ 2 + 1)) * a) * u := by dsimp only [z, u]; ring
        rw [hrew, gfTrace_mul_left (fixed_mul
          (fixed_div (fixed_sq hlam) (fixed_add (fixed_sq hlam) (one_pow _))) ha),
          htrace]
        field_simp [hlam0, hlam2_add1]
      rcases Nat.even_or_odd l with heven_l | hodd_l
      · have hnot_odd : ¬ Odd l := Nat.not_odd_iff_even.mpr heven_l
        simp only [cP, hnot_odd, ↓reduceIte]
        obtain ⟨m, rfl⟩ := heven_l
        have hl0 : ((m + m : ℕ) : GF2 (e * (2 * (m + m)))) = 0 := by
          push_cast; exact CharTwo.add_self_eq_zero _
        rw [hl0, zero_add]
        have hsq_id : α ^ 2 * ((lam ^ 2 + 1) / lam ^ 2) = (lam ^ 2 / (1 + lam) * a) ^ 2 := by
          dsimp only [α]
          have hsq : lam ^ 2 + 1 = (1 + lam) ^ 2 := by
            rw [add_pow_char (1 : GF2 (e * (2 * (m + m)))) lam 2, one_pow]; ring
          rw [hsq]
          field_simp [hlam0, h1_add_lam]
        rw [hsq_id, gfPartialTrace_sq_of_fixed
          (fixed_mul (fixed_div (fixed_sq hlam) (fixed_add (one_pow _) hlam)) ha),
          ← htrz, ← gfTrace_mul_left
            (fixed_div (fixed_sq hlam) (fixed_add (one_pow _) hlam)),
          gfPartialTrace_gfTrace]
      · simp only [cP, hodd_l, ↓reduceIte]
        obtain ⟨m, rfl⟩ := hodd_l
        have hl1 : ((2 * m + 1 : ℕ) : GF2 (e * (2 * (2 * m + 1)))) = 1 := by
          push_cast; rw [htwo, zero_add]
        rw [hl1]
        have hsq_id : α ^ 2 * (1 + (lam ^ 2 + 1) / lam ^ 2) =
            (lam ^ 2 / (1 + lam ^ 2) * a) ^ 2 := by
          dsimp only [α]
          field_simp [hlam0, hlam2_add1, h1_add_lam2]
          have hsq_comm : (1 + lam ^ 2) ^ 2 = (lam ^ 2 + 1) ^ 2 := by ring
          rw [hsq_comm]
          calc
            a ^ 2 * (lam ^ 2 + (lam ^ 2 + 1)) * (lam ^ 2 + 1) ^ 2
              = a ^ 2 * ((lam ^ 2 + lam ^ 2) + 1) * (lam ^ 2 + 1) ^ 2 := by ring
            _ = a ^ 2 * (0 + 1) * (lam ^ 2 + 1) ^ 2 := by rw [CharTwo.add_self_eq_zero]
            _ = a ^ 2 * (lam ^ 2 + 1) ^ 2 := by ring
        rw [hsq_id, gfPartialTrace_sq_of_fixed
          (fixed_mul (fixed_div (fixed_sq hlam)
            (fixed_add (one_pow _) (fixed_sq hlam))) ha),
          ← htrz, ← gfTrace_mul_left
            (fixed_div (fixed_sq hlam) (fixed_add (one_pow _) (fixed_sq hlam))),
          gfPartialTrace_gfTrace]
    rw [add_add_add_comm, hico_zero, hmid_val, zero_add]
  all_goals
    rcases sum_eq_zero_or_one_of_mem _ _ fun j _ ↦ gfAbsTrace_eq_zero_or_one _ _ with h1 | h1 <;>
      rcases gfPartialTrace_eq_zero_or_one_of_fixed
        (pow_half_fixed_of_even (e := e) (m := 2 * l) heven_m _) with h2 | h2 <;>
      rw [hdiv2] at h2
    · left; rw [h1, h2, zero_add]
    · right; rw [h1, h2, zero_add]
    · right; rw [h1, h2, add_zero]
    · left; rw [h1, h2]; exact CharTwo.add_self_eq_zero 1

private lemma varsigmaPhase_ker_props {e l : ℕ} (he : 1 ≤ e)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (γ₁ γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2) :
    (∀ z : GF2 (e * (2 * l)), varsigmaLinOp e l lam δ z = 0 →
      varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z) = 0 ∨
        varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z) = 2) ∧
    (∀ z₁ z₂ : GF2 (e * (2 * l)),
      varsigmaLinOp e l lam δ z₁ = 0 → varsigmaLinOp e l lam δ z₂ = 0 →
      varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo (z₁ + z₂)) =
        varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₁) +
          varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₂)) := by
  classical
  have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hlam1
  have hδ2_add1 : δ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hδ1
  have h1_add_δ : 1 + δ ≠ 0 := by
    intro h0; exact hδ2_add1 (by
      have hsq : δ ^ 2 + 1 = (1 + δ) ^ 2 := by
        rw [add_pow_char (1 : GF2 (e * (2 * l))) δ 2, one_pow]; ring
      rw [hsq, h0, zero_pow two_ne_zero])
  have htr_eq : ∀ z : GF2 (e * (2 * l)), varsigmaLinOp e l lam δ z = 0 →
      gfTrace e (2 * l) z = gfTrace e (2 * l) (δ * z) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (ker_varsigmaLinOp_case2 he hlam hlam0 hlam1 hδ1 htrace z).mp hz
    let cInv := lam ^ 2 / (lam ^ 2 + 1)
    have hcInv_fix : cInv ^ (2 ^ e) = cInv :=
      fixed_div (fixed_sq hlam) (fixed_add (fixed_sq hlam) (one_pow _))
    have h1 : gfTrace e (2 * l) (cInv * (1 + δ)⁻¹ * a) = a := by
      have hrew : cInv * (1 + δ)⁻¹ * a = (cInv * a) * (1 + δ)⁻¹ := by ring
      rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha), htrace]
      dsimp only [cInv]
      field_simp [hlam0, hlam2_add1]
    have h2 : gfTrace e (2 * l) (δ * (cInv * (1 + δ)⁻¹ * a)) = a := by
      have hfrac : δ * (1 + δ)⁻¹ = 1 + (1 + δ)⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul₀ h1_add_δ, add_mul, one_mul, inv_mul_cancel₀ h1_add_δ]
        calc
          δ = δ + (1 + 1) := by rw [CharTwo.add_self_eq_zero 1, add_zero]
          _ = 1 + δ + 1 := by ring
      have hrew : δ * (cInv * (1 + δ)⁻¹ * a) = (cInv * a) * (1 + (1 + δ)⁻¹) := by
        calc
          δ * (cInv * (1 + δ)⁻¹ * a) = (cInv * a) * (δ * (1 + δ)⁻¹) := by ring
          _ = (cInv * a) * (1 + (1 + δ)⁻¹) := by rw [hfrac]
      rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha), gfTrace_add,
        gfTrace_one_of_even, zero_add, htrace]
      dsimp only [cInv]
      field_simp [hlam0, hlam2_add1]
    exact h1.trans h2.symm
  refine ⟨fun z hz ↦ ?_, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (ker_varsigmaLinOp_case2 he hlam hlam0 hlam1 hδ1 htrace z).mp hz
    let z₀ := (lam ^ 2 / (lam ^ 2 + 1)) * (1 + δ)⁻¹ * a
    have hqp := quadFormP_pair_eval_case2 hlam hlam0 hlam1 hδ1 ha htrace
    dsimp only at hqp
    have htr_abs : gfAbsTrace (e * (2 * l)) z₀ = gfAbsTrace (e * (2 * l)) (δ * z₀) := by
      rw [← gfPartialTrace_gfTrace e (2 * l) z₀, ← gfPartialTrace_gfTrace e (2 * l) (δ * z₀),
        htr_eq z₀ hz]
    have hdiff_two :
        grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
            grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀)) =
          0 ∨
          grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
              grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀)) =
            2 := by
      have hmul2 :
          (2 : ZMod 4) *
            (grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
              grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀))) = 0 := by
        rw [mul_sub, two_mul_grAbsTrace, two_mul_grAbsTrace, modTwo_teichmullerTwo,
          modTwo_teichmullerTwo, htr_abs, sub_self]
      rcases zmod4_cases (grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
          grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀))) with h | h | h | h
      · exact Or.inl h
      · exfalso; rw [h] at hmul2; exact absurd hmul2 (by decide)
      · exact Or.inr h
      · exfalso; rw [h] at hmul2; exact absurd hmul2 (by decide)
    have hsplit_lin :
        grAbsTrace (e * (2 * l))
            ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
              teichmullerTwo z₀) =
          (grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
              grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀))) +
            twoMulOfGF2 (gfAbsTrace (e * (2 * l)) ((γ₁ + γ₂ * δ) * z₀)) := by
      have hexp :
          (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
              teichmullerTwo z₀ =
            (teichmullerTwo z₀ - teichmullerTwo (δ * z₀)) +
              2 * (teichmullerTwo (γ₁ * z₀) - teichmullerTwo (γ₂ * δ * z₀)) := by
        simp only [teichmullerTwo_mul]; ring
      let D := teichmullerTwo (γ₁ * z₀) - teichmullerTwo (γ₂ * δ * z₀)
      rw [hexp, grAbsTrace_add, grAbsTrace_sub]
      change (grAbsTrace (e * (2 * l)) (teichmullerTwo z₀) -
          grAbsTrace (e * (2 * l)) (teichmullerTwo (δ * z₀))) +
        grAbsTrace (e * (2 * l)) (2 * D) = _
      rw [two_mul D, grAbsTrace_add, ← two_mul (grAbsTrace (e * (2 * l)) D), two_mul_grAbsTrace]
      congr 2
      dsimp only [D]
      simp only [map_sub, modTwo_teichmullerTwo, CharTwo.sub_eq_add]
      ring_nf
    dsimp only [varsigmaPhase]
    rw [hsplit_lin, hqp, add_assoc, ← twoMulOfGF2_add, ← gfAbsTrace_add]
    · set bit := gfAbsTrace (e * (2 * l))
        ((γ₁ + γ₂ * δ) * z₀ +
          (if Odd l then lam ^ 2 / (1 + lam ^ 2) else lam ^ 2 / (1 + lam)) * z₀)
      have hbit_cases : bit = 0 ∨ bit = 1 := gfAbsTrace_eq_zero_or_one _ _
      rcases hdiff_two with hd0 | hd2 <;> rcases hbit_cases with ht0 | ht1
      · left; rw [hd0, ht0, twoMulOfGF2_zero, add_zero]
      · right; rw [hd0, ht1, twoMulOfGF2_one, zero_add]
      · right; rw [hd2, ht0, twoMulOfGF2_zero, add_zero]
      · left; rw [hd2, ht1, twoMulOfGF2_one]; decide
    · exact gfAbsTrace_eq_zero_or_one _ _
    · exact gfAbsTrace_eq_zero_or_one _ _
  · have hdiff := varsigmaPhase_diff hlam γ₁ γ₂ δ z₁ z₂
    rw [hz₂, mul_zero, gfAbsTrace_zero, twoMulOfGF2_zero, add_zero] at hdiff
    calc
      varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo (z₁ + z₂))
        = (varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo (z₁ + z₂)) -
            varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₁)) +
          varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₁) := by ring
      _ = varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₁) +
            varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z₂) := by rw [hdiff]; ring

private lemma sum_omegaPow_addSubgroup_filter {n : ℕ} (K : Finset (GF2 n))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (φ : GF2 n → ZMod 4) (hbit : ∀ z ∈ K, φ z = 0 ∨ φ z = 2)
    (hlin : ∀ x ∈ K, ∀ y ∈ K, φ (x + y) = φ x + φ y) :
    (∑ z ∈ K, omegaPow (φ z)) = (K.card : ℂ) ∨ (∑ z ∈ K, omegaPow (φ z)) = 0 := by
  by_cases hall : ∀ z ∈ K, φ z = 0
  · left
    have h1 : ∀ z ∈ K, omegaPow (φ z) = 1 := fun z hz ↦ by rw [hall z hz, omegaPow_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · right
    push Not at hall
    obtain ⟨z₀, hz₀K, hz₀ne⟩ := hall
    have hz₀2 : φ z₀ = 2 := (hbit z₀ hz₀K).resolve_left hz₀ne
    set S : ℂ := ∑ z ∈ K, omegaPow (φ z)
    have hshift : S = -S := by
      calc
        S = ∑ z ∈ K, omegaPow (φ (z + z₀)) := by
              refine Finset.sum_nbij' (fun z ↦ z + z₀) (fun z ↦ z + z₀)
                (fun z hz ↦ hadd z hz z₀ hz₀K) (fun z hz ↦ hadd z hz z₀ hz₀K) ?_ ?_ ?_
              · intro z _; simp [add_assoc, CharTwo.add_self_eq_zero]
              · intro z _; simp [add_assoc, CharTwo.add_self_eq_zero]
              · intro z _; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = ∑ z ∈ K, (-omegaPow (φ z)) := by
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              rw [hlin z hz z₀ hz₀K, hz₀2, omegaPow_add, omegaPow_two, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2S : (2 : ℂ) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)

end Helpers

/-- In Case `(2)` (`tr_e^n((1 + δ)⁻¹) = (λ^2 + 1) / λ^2`), `|ς(γ₁, γ₂, δ)|² ∈ {0, 2^(n + e)}`. -/
theorem varsigma_case2_normSq {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (γ₁ γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2) :
    Complex.normSq (varsigma e l lam γ₁ γ₂ δ) = (2 : ℝ) ^ (e * (2 * l) + e) ∨
      varsigma e l lam γ₁ γ₂ δ = 0 := by
  classical
  have hn1 : 1 ≤ e * (2 * l) := by nlinarith
  have hsq := normSq_teichmullerSum_eq hn1
    (varsigmaPhase e l lam γ₁ γ₂ δ) (varsigmaLinOp e l lam δ)
    (varsigmaPhase_diff hlam γ₁ γ₂ δ)
  have hsum_eq : (∑ x : GF2 (e * (2 * l)),
      omegaPow (varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo x))) =
      varsigma e l lam γ₁ γ₂ δ := rfl
  rw [hsum_eq] at hsq
  let K := Finset.univ.filter fun z : GF2 (e * (2 * l)) ↦ varsigmaLinOp e l lam δ z = 0
  have hK_card : K.card = 2 ^ e := by
    have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_ne_one hlam1
    let cInv := lam ^ 2 / (lam ^ 2 + 1)
    have hcInv_fix : cInv ^ (2 ^ e) = cInv :=
      fixed_div (fixed_sq hlam) (fixed_add (fixed_sq hlam) (one_pow _))
    have hbij :
        (Finset.univ.filter fun a : GF2 (e * (2 * l)) ↦ a ^ (2 ^ e) = a).card = K.card := by
      refine Finset.card_nbij'
        (fun a ↦ cInv * (1 + δ)⁻¹ * a)
        (fun z ↦ gfTrace e (2 * l) z) ?_ ?_ ?_ ?_
      · intro a ha
        have ha' : a ^ (2 ^ e) = a := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ker_varsigmaLinOp_case2 he hlam hlam0 hlam1 hδ1 htrace _).mpr ⟨a, ha', rfl⟩⟩
      · intro z _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gfTrace_pow_two_pow (by omega) (2 * l) z⟩
      · intro a ha
        dsimp only
        have ha' : a ^ (2 ^ e) = a := (Finset.mem_filter.mp ha).2
        have hrew : cInv * (1 + δ)⁻¹ * a = (cInv * a) * (1 + δ)⁻¹ := by ring
        rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha'), htrace]
        dsimp only [cInv]; field_simp [hlam0, hlam2_add1]
      · intro z hz
        dsimp only
        have hz' : varsigmaLinOp e l lam δ z = 0 := (Finset.mem_filter.mp hz).2
        obtain ⟨a, ha', rfl⟩ :=
          (ker_varsigmaLinOp_case2 he hlam hlam0 hlam1 hδ1 htrace z).mp hz'
        have hrew : cInv * (1 + δ)⁻¹ * a = (cInv * a) * (1 + δ)⁻¹ := by ring
        have htr : gfTrace e (2 * l) (cInv * (1 + δ)⁻¹ * a) = a := by
          rw [hrew, gfTrace_mul_left (fixed_mul hcInv_fix ha'), htrace]
          dsimp only [cInv]; field_simp [hlam0, hlam2_add1]
        rw [htr]
    rw [← hbij]
    exact card_fixedSubfield e l he hl
  have hprops := varsigmaPhase_ker_props he hlam hlam0 hlam1 γ₁ γ₂ hδ1 htrace
  have hker_sum := sum_omegaPow_addSubgroup_filter K
    (fun x hx y hy ↦ by
      have hx' : varsigmaLinOp e l lam δ x = 0 := (Finset.mem_filter.mp hx).2
      have hy' : varsigmaLinOp e l lam δ y = 0 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [varsigmaLinOp] at hx' hy' ⊢
      rw [mul_add δ x y, gfTrace_add, mul_add, gfTrace_add]
      calc
        (lam ^ 2 + 1) * (δ ^ 2 + 1) * x + (lam ^ 2 + 1) * (δ ^ 2 + 1) * y +
            lam ^ 2 * (gfTrace e (2 * l) x + gfTrace e (2 * l) y) +
            lam ^ 2 * δ * (gfTrace e (2 * l) (δ * x) + gfTrace e (2 * l) (δ * y))
          = ((lam ^ 2 + 1) * (δ ^ 2 + 1) * x + lam ^ 2 * gfTrace e (2 * l) x +
              lam ^ 2 * δ * gfTrace e (2 * l) (δ * x)) +
            ((lam ^ 2 + 1) * (δ ^ 2 + 1) * y + lam ^ 2 * gfTrace e (2 * l) y +
              lam ^ 2 * δ * gfTrace e (2 * l) (δ * y)) := by ring
        _ = 0 := by rw [hx', hy', add_zero])
    (fun z ↦ varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo z))
    (fun z hz ↦ hprops.1 z (Finset.mem_filter.mp hz).2)
    (fun x hx y hy ↦ hprops.2 x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  rcases hker_sum with hpos | hzero
  · left
    rw [hpos, hK_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hsq
    exact_mod_cast hsq
  · right
    rw [hzero, mul_zero] at hsq
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast hsq)

/-- **Spectrum of `ς(γ₁, γ₂, δ)` (Section 3.3, Equations `(9)`–`(10)`)**:
for `2 ≤ e`, `1 ≤ l`, `lam ^ (2 ^ e) = lam` with `lam ≠ 0, 1`, and `δ ≠ 1`, the exponential
sum `varsigma e l lam γ₁ γ₂ δ` lies in the 9-element spectrum set (`{0, ± 2^(e*l), ± 2^(e*l) ω,
± 2^((n+e)/2), ± 2^((n+e)/2) ω}` when `e` is even, and `{0, ± 2^(e*l), ± 2^(e*l) ω,
2^((n+e)/2) (± 1 ± ω)}` when `e` is odd). -/
theorem varsigma_mem_spectrum {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (γ₁ γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1) :
    varsigma e l lam γ₁ γ₂ δ ∈
      (if Even e then
        ({0, (2 : ℂ) ^ (e * l), -(2 : ℂ) ^ (e * l),
          (2 : ℂ) ^ (e * l) * omega, -(2 : ℂ) ^ (e * l) * omega,
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2), -(2 : ℂ) ^ ((e * (2 * l) + e) / 2),
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega,
          -(2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega} : Set ℂ)
      else
        ({0, (2 : ℂ) ^ (e * l), -(2 : ℂ) ^ (e * l),
          (2 : ℂ) ^ (e * l) * omega, -(2 : ℂ) ^ (e * l) * omega,
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (1 + omega),
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (1 - omega),
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (-1 + omega),
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (-1 - omega)} : Set ℂ)) := by
  classical
  obtain ⟨u, v, huv⟩ := exists_gaussianInt_sum_omegaPow Finset.univ
    (fun x : GF2 (e * (2 * l)) ↦ varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo x))
  have hvarsig_uv : varsigma e l lam γ₁ γ₂ δ = (u : ℂ) + (v : ℂ) * omega := huv
  by_cases htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2
  · rcases varsigma_case2_normSq (by omega) hl hlam hlam0 hlam1 γ₁ γ₂ hδ1 htrace with
      hnorm_real | h0
    · split_ifs with heven_e
      · obtain ⟨k, hk⟩ := heven_e
        have hsum_even : e * (2 * l) + e = 2 * (k * (2 * l) + k) := by rw [hk]; ring
        have hexp2 : e * (2 * l) + e = 2 * ((e * (2 * l) + e) / 2) := by
          rw [hsum_even, Nat.mul_div_right _ (by decide)]
        rw [hexp2, hvarsig_uv] at hnorm_real
        rw [hvarsig_uv]
        have hmem := gaussianInt_mem_of_normSq_eq_four_pow hnorm_real
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h, true_or, or_true]
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven_e
        have hsum_odd : e * (2 * l) + e = 2 * (k * (2 * l) + k + l) + 1 := by rw [hk]; ring
        have hexp2 : e * (2 * l) + e = 2 * ((e * (2 * l) + e) / 2) + 1 := by
          rw [hsum_odd]
          have hdiv : (2 * (k * (2 * l) + k + l) + 1) / 2 = k * (2 * l) + k + l := by omega
          rw [hdiv]
        rw [hexp2, hvarsig_uv] at hnorm_real
        rw [hvarsig_uv]
        have hmem := gaussianInt_mem_of_normSq_eq_two_pow_odd hnorm_real
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h, true_or, or_true]
    · split_ifs <;> simp [h0]
  · have hn1 : 1 ≤ e * (2 * l) := by nlinarith
    have hsq := normSq_teichmullerSum_eq hn1
      (varsigmaPhase e l lam γ₁ γ₂ δ) (varsigmaLinOp e l lam δ)
      (varsigmaPhase_diff hlam γ₁ γ₂ δ)
    have hsum_eq : (∑ x : GF2 (e * (2 * l)),
        omegaPow (varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo x))) =
        varsigma e l lam γ₁ γ₂ δ := rfl
    rw [hsum_eq] at hsq
    have hfilter_zero :
        (Finset.univ.filter fun z : GF2 (e * (2 * l)) ↦ varsigmaLinOp e l lam δ z = 0) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ker_varsigmaLinOp_case1 (by omega) hlam hlam0 hlam1 hδ1 htrace z
    rw [hfilter_zero, Finset.sum_singleton, teichmullerTwo_zero, varsigmaPhase_zero,
      omegaPow_zero, mul_one] at hsq
    have hnorm_real : Complex.normSq (varsigma e l lam γ₁ γ₂ δ) = (2 : ℝ) ^ (2 * (e * l)) := by
      have hexp : e * (2 * l) = 2 * (e * l) := by ring
      rw [hexp] at hsq
      exact_mod_cast hsq
    rw [hvarsig_uv] at hnorm_real ⊢
    have hmem := gaussianInt_mem_of_normSq_eq_four_pow hnorm_real
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    split_ifs <;>
      · rcases hmem with h | h | h | h <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h, true_or, or_true]

/-- Exact 9-element spectrum of `ς(γ₁, γ₂, δ)` when `e` is even (matching the formula in
Theorem 3 of the paper). -/
theorem varsigma_mem_spectrum_of_even {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l) (heven : Even e)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (γ₁ γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1) :
    varsigma e l lam γ₁ γ₂ δ ∈
      ({0, (2 : ℂ) ^ (e * l), -(2 : ℂ) ^ (e * l),
        (2 : ℂ) ^ (e * l) * omega, -(2 : ℂ) ^ (e * l) * omega,
        (2 : ℂ) ^ ((e * (2 * l) + e) / 2), -(2 : ℂ) ^ ((e * (2 * l) + e) / 2),
        (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega,
        -(2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega} : Set ℂ) := by
  have h := varsigma_mem_spectrum he hl hlam hlam0 hlam1 γ₁ γ₂ hδ1
  simpa [heven] using h

end

end Papers.arxiv_1101_3398
