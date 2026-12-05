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

public import Papers.arxiv_1101_3398.FamilyW
public import Papers.arxiv_1101_3398.Theorem2OddEven

/-!
# Hensel-Quotient and Even-Index Squaring Reductions for Period `2 * (2 ^ n - 1)`

This module provides the polynomial-annihilator and Galois-ring Frobenius machinery for sequences
of period `2 * (2 ^ n - 1)` used in the proof of Theorem 5 of Wenping Ma (`arXiv:1101.3398v1`,
Section 4):

- `minpoly_pow_two_pow_sub_one_eq`: Frobenius invariance of minimal polynomials over `ZMod 2`
  under `x ↦ x ^ (2 ^ (n - 1))`.
- `exists_lift_neg_teichmullerHalf`: lifts `minpoly (ZMod 2) α` to a monic degree-`n`
  characteristic polynomial `P_neg : Polynomial (ZMod 4)` of `t ↦ grAbsTrace n (c * ζ ^ t.val)`
  for `ζ = -(teichmullerGen n ^ (2 ^ (n - 1)))` (`Even n`).
- `familyWUSeq_eq_grAbsTrace_zeta`: normalizes `familyWUSeq e l lam η` at period `2 * (2 ^ n - 1)`
  into `grAbsTrace n ((1 + 2 * teichmullerTwo η) * ζ ^ t.val) + twoMulOfZ2 (u_quad t)`.
- `exists_quot_charPolyGF2_halfGen`: Hensel-quotient characteristic polynomial reduction at period
  `2 * (2 ^ n - 1)`.
- `isCharacteristicPolyGF2_even_indices`: restricting a periodic sequence over `ZMod (2 * L₀)`
  with characteristic polynomial `g : Polynomial (ZMod 2)` to even indices `2 * t₀` yields
  characteristic polynomial `g ^ 2` over `ZMod L₀`.

## Main declarations

- `Papers.arxiv_1101_3398.exists_lift_neg_teichmullerHalf`.
- `Papers.arxiv_1101_3398.familyWUSeq_eq_grAbsTrace_zeta`.
- `Papers.arxiv_1101_3398.exists_quot_charPolyGF2_halfGen`.
- `Papers.arxiv_1101_3398.isCharacteristicPolyGF2_even_indices`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 4 (`Quadriphase Sequences with period 2(2^n-1)`, Theorem 5 proof).

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section TheoremFiveSetup

private lemma zmod4_nontrivial_t5 : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)

lemma modTwo_teichmullerGen_ne_zero_t5 (n : ℕ) :
    modTwo n (teichmullerGen n) ≠ 0 := by
  rw [modTwo_teichmullerGen]; exact Units.ne_zero _

lemma modTwo_teichmullerGen_pow_period_t5 {n : ℕ} (hn : 1 ≤ n) :
    (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
  have h1 : (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1 + 1) =
      (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) * modTwo n (teichmullerGen n) := pow_succ _ _
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, gf2_pow_two_pow (by omega : n ≠ 0)] at h1
  exact mul_right_cancel₀ (modTwo_teichmullerGen_ne_zero_t5 n) (h1.symm.trans (one_mul _).symm)

lemma teichmullerGen_pow_period_t5 {n : ℕ} (hn : 1 ≤ n) :
    teichmullerGen n ^ (2 ^ n - 1) = 1 := by
  have hβ_pow : ∀ k : ℕ,
      teichmullerGen n ^ k = teichmullerTwo ((modTwo n (teichmullerGen n)) ^ k) := by
    intro k
    induction k with
    | zero => simp [teichmullerTwo_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]; rfl
  rw [hβ_pow, modTwo_teichmullerGen_pow_period_t5 hn, teichmullerTwo_one]

lemma minpoly_pow_two_pow_sub_one_eq {n : ℕ} (hn : 1 ≤ n) (x : GF2 n) :
    minpoly (ZMod 2) (x ^ (2 ^ (n - 1))) = minpoly (ZMod 2) x := by
  let y : GF2 n := x ^ (2 ^ (n - 1))
  have hy2 : y ^ 2 = x := by
    dsimp only [y]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, gf2_pow_two_pow (by omega : n ≠ 0)]
  have hfrob_eval : ∀ (p : Polynomial (ZMod 2)) (z : GF2 n),
      (p.eval₂ (algebraMap (ZMod 2) (GF2 n)) z) ^ 2 =
        p.eval₂ (algebraMap (ZMod 2) (GF2 n)) (z ^ 2) := by
    intro p z
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.eval₂_add]
      rw [CharTwo.add_sq, ihp, ihq]
    | monomial k a =>
      simp only [Polynomial.eval₂_monomial]
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      congr 1
      rcases eq_or_ne a 0 with rfl | ha1
      · simp
      · have ha_eq : a = 1 := by generalize a = b at ha1 ⊢; revert b; decide
        rw [ha_eq, map_one, one_pow]
  have hdvd1 : minpoly (ZMod 2) y ∣ minpoly (ZMod 2) x := by
    refine minpoly.dvd (ZMod 2) y ?_
    have h1 : (minpoly (ZMod 2) x).eval₂ (algebraMap (ZMod 2) (GF2 n)) (y ^ 2) = 0 := by
      rw [hy2]; exact minpoly.aeval (ZMod 2) x
    rw [← hfrob_eval, ← Polynomial.aeval_def] at h1
    by_contra hne
    exact mul_ne_zero hne hne (by simpa only [sq] using h1)
  have hdvd2 : minpoly (ZMod 2) x ∣ minpoly (ZMod 2) y := by
    refine minpoly.dvd (ZMod 2) x ?_
    rw [Polynomial.aeval_def, ← hy2, ← hfrob_eval, ← Polynomial.aeval_def,
      minpoly.aeval (ZMod 2) y, zero_pow (by decide)]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) x))
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) y))
    hdvd2 (Polynomial.natDegree_le_of_dvd hdvd1
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ZMod 2) x)).ne_zero)

private lemma frobeniusEnd_pow_self {n : ℕ} (hn : 1 ≤ n) (x : GR4 n) :
    (frobeniusEnd 1 n ^ n) x = x := by
  have hcoeff0 : ∀ r : ℕ, ((frobeniusEnd 1 n ^ r) x).coeff 0 = (x.coeff 0) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, frobeniusEnd_apply,
        coeff_zero_mapGR4, gfFrobPow_apply, pow_one, ih, ← pow_mul, ← pow_succ]
  have hcoeff1 : ∀ r : ℕ, ((frobeniusEnd 1 n ^ r) x).coeff 1 = (x.coeff 1) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, frobeniusEnd_apply,
        coeff_one_mapGR4, gfFrobPow_apply, pow_one, ih, ← pow_mul, ← pow_succ]
  ext i; fin_cases i
  · change ((frobeniusEnd 1 n ^ n) x).coeff 0 = x.coeff 0
    rw [hcoeff0 n, gf2_pow_two_pow (by omega : n ≠ 0)]
  · change ((frobeniusEnd 1 n ^ n) x).coeff 1 = x.coeff 1
    rw [hcoeff1 n, gf2_pow_two_pow (by omega : n ≠ 0)]

private lemma frobeniusEnd_pow_teichmullerGen_pow {n : ℕ} (r k : ℕ) :
    (frobeniusEnd 1 n ^ r) (teichmullerGen n ^ k) = (teichmullerGen n ^ k) ^ (2 ^ r) := by
  have hβ_pow : ∀ m : ℕ,
      teichmullerGen n ^ m = teichmullerTwo ((modTwo n (teichmullerGen n)) ^ m) := by
    intro m
    induction m with
    | zero => simp [teichmullerTwo_one]
    | succ m ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]; rfl
  rw [hβ_pow k]
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : frobeniusEnd 1 n (teichmullerTwo ((modTwo n (teichmullerGen n)) ^ k)) =
        (teichmullerTwo ((modTwo n (teichmullerGen n)) ^ k)) ^ 2 := by
      have h := frobeniusEnd_teichmullerTwo_add_two_mul 1 n ((modTwo n (teichmullerGen n)) ^ k) 0
      simp only [pow_one, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        teichmullerTwo_zero] at h
      rw [h, sq (modTwo n (teichmullerGen n) ^ k), teichmullerTwo_mul, ← sq]
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, map_pow, h1, ← pow_mul, mul_comm 2 _,
      ← pow_succ]

lemma exists_lift_neg_teichmullerHalf {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    let ζ : GR4 n := -(teichmullerGen n ^ (2 ^ (n - 1)))
    ∃ P_neg : Polynomial (ZMod 4),
      P_neg.Monic ∧ P_neg.natDegree = n ∧
      polyMod2 P_neg = minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ∧
      ∀ c : GR4 n,
        IsCharacteristicPoly
          (fun t : ZMod (2 * (2 ^ n - 1)) ↦ grAbsTrace n (c * ζ ^ t.val)) P_neg := by
  intro ζ
  have hn : 1 ≤ n := by omega
  have : NeZero (2 ^ n - 1) := ⟨by
    have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
    omega⟩
  have : NeZero (2 * (2 ^ n - 1)) := ⟨by
    have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
    omega⟩
  obtain ⟨P, hP_monic, hP_deg, hP_mod, hP_char⟩ := isCharacteristicPoly_grAbsTrace_hensel hn
  let P_neg : Polynomial (ZMod 4) := P.comp (-Polynomial.X)
  have hP_neg_coeff : ∀ k : ℕ, P_neg.coeff k = (-1 : ZMod 4) ^ k * P.coeff k := by
    have hcomp : ∀ (p : Polynomial (ZMod 4)) (k : ℕ),
        (p.comp (-Polynomial.X)).coeff k = (-1 : ZMod 4) ^ k * p.coeff k := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro k
        rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
      | monomial m a =>
        intro k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_pow_comp, show (-Polynomial.X : Polynomial (ZMod 4)) =
            Polynomial.C (-1) * Polynomial.X by simp [Polynomial.C_neg],
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with hmk
        · subst hmk; ring
        · simp
    exact hcomp P
  have hlcP : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
  have hneg_one_pow : (-1 : ZMod 4) ^ n = 1 := by
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
    rw [hm, pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow]
  have hP_neg_deg : P_neg.natDegree = n := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hP_neg_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hP_neg_coeff, ← hP_deg, hlcP, mul_one, hP_deg, hneg_one_pow]
      decide
  have hP_neg_monic : P_neg.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_neg_deg, hP_neg_coeff, ← hP_deg,
      hlcP, mul_one, hP_deg, hneg_one_pow]
  have hP_neg_mod : polyMod2 P_neg = minpoly (ZMod 2) (modTwo n (teichmullerGen n)) := by
    rw [← hP_mod]
    ext k
    rw [coeff_polyMod2, coeff_polyMod2, hP_neg_coeff k, map_mul, map_pow]
    have hm1 : modTwoZ4 (-1) = 1 := by rw [map_neg, map_one]; decide
    rw [hm1, one_pow, one_mul]
  have hζ_sq : ζ ^ 2 = teichmullerGen n := by
    dsimp only [ζ]
    rw [neg_sq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn,
      ← Nat.sub_add_cancel (Nat.one_le_two_pow (n := n)), pow_succ,
      teichmullerGen_pow_period_t5 hn, one_mul]
  have hζ_per : ζ ^ (2 * (2 ^ n - 1)) = 1 := by
    rw [pow_mul, hζ_sq, teichmullerGen_pow_period_t5 hn]
  refine ⟨P_neg, hP_neg_monic, hP_neg_deg, hP_neg_mod, fun c ↦ ?_⟩
  rw [isCharacteristicPoly_def]
  intro t
  let emb := zmodFourRingHom (GF2 n)
  let L := 2 * (2 ^ n - 1)
  have hpow_step : ∀ k : ℕ, ζ ^ (t + (k : ZMod L)).val = ζ ^ t.val * ζ ^ k := by
    intro k
    have hval : (t + (k : ZMod L)).val + L * ((t.val + k) / L) = t.val + k := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm, Nat.div_add_mod]
    calc
      ζ ^ (t + (k : ZMod L)).val
        = ζ ^ (t + (k : ZMod L)).val * (ζ ^ L) ^ ((t.val + k) / L) := by
          rw [hζ_per, one_pow, mul_one]
      _ = ζ ^ ((t + (k : ZMod L)).val + L * ((t.val + k) / L)) := by rw [← pow_mul, ← pow_add]
      _ = ζ ^ (t.val + k) := by rw [hval]
      _ = ζ ^ t.val * ζ ^ k := pow_add _ _ _
  have hterm : ∀ k : ℕ,
      P_neg.coeff k * grAbsTrace n (c * ζ ^ (t + (k : ZMod L)).val) =
        P.coeff k *
          grAbsTrace n ((frobeniusEnd 1 n) (c * ζ ^ t.val) * teichmullerGen n ^ k) := by
    intro k
    rw [hP_neg_coeff k, hpow_step k, mul_assoc, mul_left_comm ((-1 : ZMod 4) ^ k) (P.coeff k)]
    have hsign : emb ((-1 : ZMod 4) ^ k) * ζ ^ k = (teichmullerGen n ^ k) ^ (2 ^ (n - 1)) := by
      have hem1 : emb (-1) = (-1 : GR4 n) :=
        (map_neg emb 1).trans (congrArg Neg.neg (map_one emb))
      rw [map_pow, hem1]
      dsimp only [ζ]
      rw [← mul_pow, neg_mul_neg, one_mul, ← pow_mul, mul_comm (2 ^ (n - 1)) k, pow_mul]
    have hgr :
        (-1 : ZMod 4) ^ k * grAbsTrace n (c * (ζ ^ t.val * ζ ^ k)) =
          grAbsTrace n (c * ζ ^ t.val * (teichmullerGen n ^ k) ^ (2 ^ (n - 1))) := by
      rw [← grAbsTrace_zmodFourRingHom_mul, ← hsign]
      congr 1; ring
    rw [hgr, ← frobeniusEnd_pow_teichmullerGen_pow (n - 1) k]
    have h_frob_shift :
        grAbsTrace n (c * ζ ^ t.val * (frobeniusEnd 1 n ^ (n - 1)) (teichmullerGen n ^ k)) =
          grAbsTrace n ((frobeniusEnd 1 n) (c * ζ ^ t.val) * teichmullerGen n ^ k) := by
      have h1 := grAbsTrace_frobeniusEnd hn
        (c * ζ ^ t.val * (frobeniusEnd 1 n ^ (n - 1)) (teichmullerGen n ^ k))
      have hpow_n : (frobeniusEnd 1 n) ((frobeniusEnd 1 n ^ (n - 1)) (teichmullerGen n ^ k)) =
          teichmullerGen n ^ k := by
        rw [← Function.comp_apply (f := frobeniusEnd 1 n) (g := frobeniusEnd 1 n ^ (n - 1)),
          ← RingHom.coe_mul, ← pow_succ', Nat.sub_add_cancel hn, frobeniusEnd_pow_self hn]
      rw [map_mul, hpow_n] at h1
      exact h1.symm
    rw [h_frob_shift]
  rw [hP_neg_deg]
  simp_rw [hterm]
  simp_rw [isCharacteristicPoly_def] at hP_char
  have hchar0 := hP_char ((frobeniusEnd 1 n) (c * ζ ^ t.val)) 0
  rw [hP_deg] at hchar0
  rw [← hchar0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_lt : k < 2 ^ n - 1 := by
    have h2n : ∀ m : ℕ, 2 ≤ m → m + 1 < 2 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    have hlt := h2n n hn2
    omega
  rw [zero_add, ZMod.val_natCast_of_lt hk_lt]

private lemma one_add_two_mul_teichmullerTwo_add_one {n : ℕ} (η : GF2 n) :
    (1 + 2 * teichmullerTwo (η + 1) : GR4 n) = -(1 + 2 * teichmullerTwo η) := by
  have h4 : (4 : GR4 n) = 0 := by
    have h4z : (4 : ZMod 4) = 0 := by decide
    simpa [map_ofNat] using congrArg (zmodFourRingHom (GF2 n)) h4z
  have hsum0 : (1 + 2 * teichmullerTwo (η + 1) : GR4 n) + (1 + 2 * teichmullerTwo η) = 0 := by
    rw [two_mul_teichmullerTwo_add η 1, teichmullerTwo_one]
    calc
      1 + (2 * teichmullerTwo η + 2 * 1) + (1 + 2 * teichmullerTwo η)
        = 4 * (1 + teichmullerTwo η) := by ring
      _ = 0 := by rw [h4, zero_mul]
  exact eq_neg_of_add_eq_zero_left hsum0

lemma familyWUSeq_eq_grAbsTrace_zeta {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam_sub : lam ^ (2 ^ e) = lam) (η : GF2 (e * (2 * l))) :
    let n := e * (2 * l)
    let L := 2 * (2 ^ n - 1)
    let ζ : GR4 n := -(teichmullerGen n ^ (2 ^ (n - 1)))
    let ξbar : GF2 n := modTwo n ζ
    let u_quad : ZMod L → ZMod 2 := fun t ↦
      (∑ j ∈ Finset.Ico 1 l,
        gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * j)) * (ξbar ^ (2 ^ (e * j) + 1)) ^ t.val)) +
      gfPartialTraceZ2 (e * l) n (lam ^ 2 * (ξbar ^ (2 ^ (e * l) + 1)) ^ t.val)
    ∀ t : ZMod L,
      familyWUSeq e l lam η t =
        grAbsTrace n ((1 + 2 * teichmullerTwo η) * ζ ^ t.val) + twoMulOfZ2 (u_quad t) := by
  intro n L ζ ξbar u_quad t
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  have hn : 1 ≤ n := by omega
  have hlam_pow_ej : ∀ s : ℕ, lam ^ (2 ^ (e * s)) = lam := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hlam_sub]
  have hζ_sq : ζ ^ 2 = teichmullerGen n := by
    dsimp only [ζ]
    rw [neg_sq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn,
      ← Nat.sub_add_cancel (Nat.one_le_two_pow (n := n)), pow_succ,
      teichmullerGen_pow_period_t5 hn, one_mul]
  have hbase :
      familyWUSeq e l lam η t =
        grAbsTrace n ((1 + 2 * teichmullerTwo η) * ζ ^ t.val) +
          2 * quadFormP e (2 * l) (teichmullerTwo lam * ζ ^ t.val) := by
    rw [familyWUSeq_def]
    split_ifs with hev
    · rw [halfStepSeq_def]
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hev
      have hk_div : t.val / 2 = k := by omega
      have hζ_ev : ζ ^ t.val = teichmullerGen n ^ k := by
        rw [hk, pow_mul, hζ_sq]
      rw [hk_div, hζ_ev]
    · rw [halfStepSeq_def]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
      have hk_div : t.val / 2 = k := by omega
      have hζ_odd : ζ ^ t.val = -(teichmullerGen n ^ (t.val / 2 + 2 ^ (n - 1))) := by
        rw [hk_div, hk, pow_add, pow_mul, pow_one, hζ_sq]
        dsimp only [ζ]
        rw [pow_add, mul_neg]
      have hquad_neg :
          (2 : ZMod 4) * quadFormP e (2 * l)
              (teichmullerTwo lam * teichmullerGen n ^ (t.val / 2 + 2 ^ (n - 1))) =
            2 * quadFormP e (2 * l) (teichmullerTwo lam * ζ ^ t.val) := by
        have hmod_eq :
            modTwo n (teichmullerTwo lam * teichmullerGen n ^ (t.val / 2 + 2 ^ (n - 1))) =
              modTwo n (teichmullerTwo lam * ζ ^ t.val) := by
          rw [hζ_odd, mul_neg, map_neg, CharTwo.neg_eq]
        rw [two_mul_quadFormP_eq, two_mul_quadFormP_eq, hmod_eq]
      change grAbsTrace n ((1 + 2 * teichmullerTwo (η + 1)) *
          teichmullerGen n ^ (t.val / 2 + 2 ^ (n - 1))) +
        2 * quadFormP e (2 * l)
          (teichmullerTwo lam * teichmullerGen n ^ (t.val / 2 + 2 ^ (n - 1))) = _
      rw [one_add_two_mul_teichmullerTwo_add_one, neg_mul, hquad_neg, hζ_odd]
      simp only [mul_neg]
  rw [hbase]
  congr 1
  rw [two_mul_quadFormP_eq, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul l) h]
  have hdiv2 : (2 * l) / 2 = l := Nat.mul_div_cancel_left l (by decide)
  rw [hdiv2]
  have hsum_01 : ∀ S : Finset ℕ,
      (∑ j ∈ S,
        gfAbsTrace n ((modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * j) + 1))) = 0 ∨
      (∑ j ∈ S,
        gfAbsTrace n ((modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * j) + 1))) = 1 :=
    fun S ↦ sum_eq_zero_or_one_of_mem S _ fun j _ ↦ gfAbsTrace_eq_zero_or_one _ _
  have hsum_twoMul : ∀ S : Finset ℕ,
      twoMulOfGF2 (∑ j ∈ S,
        gfAbsTrace n ((modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * j) + 1))) =
      ∑ j ∈ S, twoMulOfGF2
        (gfAbsTrace n ((modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * j) + 1))) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, twoMulOfGF2_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n _) (hsum_01 s),
        Finset.sum_insert ha, ih]
  have hfix_b :
      ((modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * l) + 1)) ^ (2 ^ (e * l)) =
        (modTwo n (teichmullerTwo lam * ζ ^ t.val)) ^ (2 ^ (e * l) + 1) := by
    have h := pow_half_fixed_of_even (e := e) (even_two_mul l)
      (modTwo n (teichmullerTwo lam * ζ ^ t.val))
    rwa [hdiv2] at h
  have h01_b := gfPartialTrace_eq_zero_or_one_of_fixed hfix_b
  rw [twoMulOfGF2_add (hsum_01 (Finset.Ico 1 l)) h01_b, hsum_twoMul (Finset.Ico 1 l)]
  dsimp only [u_quad]
  rw [twoMulOfZ2_add, twoMulOfZ2_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← twoMulOfZ2_gfAbsTraceZ2]
    congr 2
    rw [map_mul, map_pow, modTwo_teichmullerTwo]
    dsimp only [ξbar]
    rw [mul_pow, ← pow_mul (modTwo n ζ), mul_comm t.val _, pow_mul (modTwo n ζ),
      add_comm (2 ^ (e * j)) 1, pow_add, pow_one, hlam_pow_ej j]
  · rw [← twoMulOfZ2_gfPartialTraceZ2 h01_b]
    congr 2
    rw [map_mul, map_pow, modTwo_teichmullerTwo]
    dsimp only [ξbar]
    rw [mul_pow, ← pow_mul (modTwo n ζ), mul_comm t.val _, pow_mul (modTwo n ζ),
      add_comm (2 ^ (e * l)) 1, pow_add, pow_one, hlam_pow_ej l, sq]

lemma exists_quot_charPolyGF2_halfGen {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n)
    {c : GR4 n} (hc : modTwo n c ≠ 0)
    (w : ZMod (2 * (2 ^ n - 1)) → ZMod 2)
    {f : Polynomial (ZMod 4)} (hf_monic : f.Monic)
    (hf_char : IsCharacteristicPoly
      (fun t : ZMod (2 * (2 ^ n - 1)) ↦
        grAbsTrace n (c * (-(teichmullerGen n ^ (2 ^ (n - 1)))) ^ t.val) + twoMulOfZ2 (w t)) f) :
    n ≤ f.natDegree ∧
      ∃ q : Polynomial (ZMod 4),
        q.Monic ∧ q.natDegree + n = f.natDegree ∧
        IsCharacteristicPolyGF2 w
          (minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ^ 2 * polyMod2 q) := by
  have : Nontrivial (ZMod 4) := zmod4_nontrivial_t5
  have hn : 1 ≤ n := by omega
  let L₀ := 2 ^ n - 1
  let L := 2 * L₀
  have hL₀_pos : 1 ≤ L₀ := by
    have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
    dsimp only [L₀]; omega
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero L := ⟨by dsimp only [L]; omega⟩
  let ζ : GR4 n := -(teichmullerGen n ^ (2 ^ (n - 1)))
  let α := modTwo n (teichmullerGen n)
  let ξbar := modTwo n ζ
  have hξbar_eq : ξbar = α ^ (2 ^ (n - 1)) := by
    dsimp only [ξbar, ζ, α]
    rw [map_neg, map_pow, CharTwo.neg_eq]
  have hξbar_sq : ξbar ^ 2 = α := by
    rw [hξbar_eq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn,
      gf2_pow_two_pow (by omega : n ≠ 0)]
  have hξbar_L : ξbar ^ L = 1 := by
    dsimp only [L, L₀]
    rw [pow_mul, hξbar_sq, modTwo_teichmullerGen_pow_period_t5 hn]
  have hmp_ξbar : minpoly (ZMod 2) ξbar = minpoly (ZMod 2) α := by
    rw [hξbar_eq]; exact minpoly_pow_two_pow_sub_one_eq hn α
  obtain ⟨P_neg, hP_monic, hP_deg, hP_mod, hP_char⟩ := exists_lift_neg_teichmullerHalf hn2 heven
  let s : QuadriphaseSeq L := fun t ↦ grAbsTrace n (c * ζ ^ t.val) + twoMulOfZ2 (w t)
  have h2s : ∀ t : ZMod L,
      (2 : ZMod 4) * s t = twoMulOfZ2 (gfAbsTraceZ2 n (modTwo n c * ξbar ^ t.val)) := by
    intro t
    dsimp only [s, ξbar]
    rw [mul_add, two_mul_grAbsTrace, map_mul, map_pow, twoMulOfZ2_gfAbsTraceZ2]
    have hmod2 : modTwoZ4 2 = 0 := (map_ofNat modTwoZ4 2).trans (by decide)
    have h2w : (2 : ZMod 4) * twoMulOfZ2 (w t) = 0 := by
      rw [mul_twoMulOfZ2, hmod2, zero_mul, twoMulOfZ2_zero]
    rw [h2w, add_zero]
  have hf_mod_char : IsCharacteristicPolyGF2
      (fun t : ZMod L ↦ gfAbsTraceZ2 n (modTwo n c * ξbar ^ t.val)) (polyMod2 f) := by
    rw [← isCharacteristicPoly_twoMulOfZ2_iff, isCharacteristicPoly_def]
    intro t
    have h2 := isCharacteristicPoly_two_mul hf_char
    rw [isCharacteristicPoly_def] at h2
    rw [← h2 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2s]
  have hp_dvd_f : minpoly (ZMod 2) α ∣ polyMod2 f := by
    rw [← hmp_ξbar]
    have h1 := prod_minpoly_dvd_of_isCharacteristicPolyGF2 (S := ({()} : Finset Unit))
      (fun _ ↦ n) (fun _ ↦ ξbar) (fun _ ↦ modTwo n c)
      (fun _ _ ↦ hn)
      (fun _ _ ↦ hξbar_L)
      (fun _ _ ↦ gf2_pow_two_pow (by omega : n ≠ 0) _)
      (fun _ _ ↦ by
        rw [hmp_ξbar, ← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg])
      (fun _ _ ↦ by
        classical
        let K := Algebra.adjoin (ZMod 2) ({ξbar} : Set (GF2 n))
        change modTwo n c ∈ K
        obtain ⟨r, hr⟩ := exists_pow_modTwo_teichmullerGen hn hc
        rw [← hr]
        change α ^ (r : ℕ) ∈ K
        rw [← hξbar_sq, ← pow_mul]
        exact Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)
      (fun _ _ _ _ hne ↦ absurd (Subsingleton.elim _ _) hne)
      (by
        rw [isCharacteristicPolyGF2_def] at hf_mod_char ⊢
        intro t
        have ht := hf_mod_char t
        simp only [gfAbsTraceZ2_def] at ht ⊢
        simpa only [Finset.sum_singleton] using ht)
    simpa only [Finset.filter_true_of_mem (fun _ _ ↦ hc), Finset.prod_singleton] using h1
  have hn_le_f : n ≤ f.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hp_dvd_f (polyMod2_monic hf_monic).ne_zero
    rw [natDegree_polyMod2_of_monic hf_monic, ← hP_mod, natDegree_polyMod2_of_monic hP_monic,
      hP_deg] at hle
    exact hle
  let q := f /ₘ P_neg
  let r := f %ₘ P_neg
  have hdiv : r + P_neg * q = f := Polynomial.modByMonic_add_div f P_neg
  have hP_ne1 : P_neg ≠ 1 := fun h1 ↦ by
    rw [h1, Polynomial.natDegree_one] at hP_deg; omega
  have hr_deg : r.natDegree < n := by
    rw [← hP_deg]; exact Polynomial.natDegree_modByMonic_lt f hP_monic hP_ne1
  have hr_mod_zero : polyMod2 r = 0 := by
    have hm := congrArg polyMod2 hdiv
    rw [map_add, map_mul, hP_mod] at hm
    have hdvd_r : minpoly (ZMod 2) α ∣ polyMod2 r := by
      have hdvd_sum : minpoly (ZMod 2) α ∣
          polyMod2 r + minpoly (ZMod 2) α * polyMod2 q := hm ▸ hp_dvd_f
      exact (dvd_add_left (dvd_mul_right _ _)).mp hdvd_sum
    by_contra hr_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne
    rw [← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg] at hle
    have hr_le : (polyMod2 r).natDegree ≤ r.natDegree := natDegree_polyMod2_le r
    omega
  have hr_two : ∃ R : Polynomial (ZMod 2), r = 2 * polyLift2 R := by
    let R : Polynomial (ZMod 2) :=
      ∑ k ∈ Finset.range (r.natDegree + 1),
        Polynomial.C (if (r.coeff k).val = 2 then (1 : ZMod 2) else 0) * Polynomial.X ^ k
    refine ⟨R, ?_⟩
    ext k
    have hk_mod : modTwoZ4 (r.coeff k) = 0 := by
      have hc0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff k) hr_mod_zero
      rwa [coeff_polyMod2, Polynomial.coeff_zero] at hc0
    have hR_coeff : R.coeff k =
        if k < r.natDegree + 1 then (if (r.coeff k).val = 2 then (1 : ZMod 2) else 0) else 0 := by
      dsimp only [R]
      have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial (ZMod 2)),
          (∑ i ∈ S, g i).coeff k = ∑ i ∈ S, (g i).coeff k := by
        intro S g
        refine Finset.induction_on S ?_ ?_
        · simp
        · intro a S ha ih
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
      rw [hcoeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < r.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro j _ hj; simp [hj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hk]
        · intro j hj; rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]
    rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2, hR_coeff]
    by_cases hk : k < r.natDegree + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      exact eq_two_mul_liftZ2_of_modTwoZ4_eq_zero hk_mod
    · rw [ite_eq_right_iff.mpr (by omega)]
      have ha0 : r.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ha0, liftZ2_zero, mul_zero]
  obtain ⟨R, hr_eq⟩ := hr_two
  have hPq_monic : (P_neg * q).Monic := by
    have hq_ne0 : q ≠ 0 := by
      intro hq0
      have hfr : r = f := by simpa [hq0] using hdiv
      have hdeg_fr : r.natDegree = f.natDegree := congrArg Polynomial.natDegree hfr
      omega
    have hPq_deg : (P_neg * q).natDegree = P_neg.natDegree + q.natDegree :=
      hP_monic.natDegree_mul' hq_ne0
    have hr_deg_lt : r.degree < (P_neg * q).degree :=
      Polynomial.degree_lt_degree (by omega)
    have hlc : (P_neg * q).leadingCoeff = 1 := by
      have h1 : (r + P_neg * q).leadingCoeff = (P_neg * q).leadingCoeff :=
        Polynomial.leadingCoeff_add_of_degree_lt hr_deg_lt
      rw [hdiv, hf_monic.leadingCoeff] at h1
      exact h1.symm
    exact hlc
  have hq_monic : q.Monic := hP_monic.of_mul_monic_left hPq_monic
  have hq_deg : q.natDegree + n = f.natDegree := by
    have hf_deg_eq : f.natDegree = (P_neg * q).natDegree := by
      rw [← hdiv, add_comm]
      exact Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [hP_monic.natDegree_mul hq_monic, hP_deg]; omega)
    rw [hf_deg_eq, hP_monic.natDegree_mul hq_monic, hP_deg, add_comm]
  have hP_ann_2s : IsCharacteristicPoly (fun t ↦ (2 : ZMod 4) * s t) P_neg := by
    rw [isCharacteristicPoly_def]
    intro t
    have h2 := isCharacteristicPoly_two_mul (hP_char c)
    rw [isCharacteristicPoly_def] at h2
    rw [← h2 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2s, two_mul_grAbsTrace, map_mul, map_pow, twoMulOfZ2_gfAbsTraceZ2]
  have hPf_char : IsCharacteristicPoly s (P_neg * f) := isCharacteristicPoly_mul_left P_neg hf_char
  have hPf_eq : P_neg * f = (P_neg * q) * P_neg + (polyLift2 R * P_neg) * 2 := by
    rw [← hdiv, hr_eq]
    ring
  have hPqP_s : IsCharacteristicPoly s ((P_neg * q) * P_neg) := by
    rw [isCharacteristicPoly_def]
    intro t
    have h1 := hPf_char
    rw [isCharacteristicPoly_def] at h1
    specialize h1 t
    rw [hPf_eq] at h1
    have hpad_at : ∀ (t₀ : ZMod L) (g₀ : Polynomial (ZMod 4)) (M : ℕ), g₀.natDegree ≤ M →
        (∑ k ∈ Finset.range (g₀.natDegree + 1), g₀.coeff k * s (t₀ + (k : ZMod L))) =
        ∑ k ∈ Finset.range (M + 1), g₀.coeff k * s (t₀ + (k : ZMod L)) := by
      intro t₀ g₀ M hM
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun k _ hk_not ↦ ?_
      rw [Finset.mem_range] at hk_not
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    have hdeg_sum :
        ((P_neg * q) * P_neg + (polyLift2 R * P_neg) * 2).natDegree ≤
          max ((P_neg * q) * P_neg).natDegree ((polyLift2 R * P_neg) * 2).natDegree :=
      Polynomial.natDegree_add_le _ _
    set M₀ := max ((P_neg * q) * P_neg).natDegree ((polyLift2 R * P_neg) * 2).natDegree
    rw [hpad_at t _ M₀ hdeg_sum] at h1
    simp_rw [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib] at h1
    rw [← hpad_at t ((P_neg * q) * P_neg) M₀ (le_max_left _ _),
      ← hpad_at t ((polyLift2 R * P_neg) * 2) M₀ (le_max_right _ _)] at h1
    have h2_zero : IsCharacteristicPoly s ((polyLift2 R * P_neg) * 2) := by
      rw [isCharacteristicPoly_def]
      intro t₀
      have h2 := isCharacteristicPoly_mul_left (polyLift2 R) hP_ann_2s
      rw [isCharacteristicPoly_def] at h2
      have hdeg_le : ((polyLift2 R * P_neg) * 2).natDegree ≤ (polyLift2 R * P_neg).natDegree := by
        simpa using (Polynomial.natDegree_mul_le (p := polyLift2 R * P_neg) (q := 2))
      rw [hpad_at t₀ ((polyLift2 R * P_neg) * 2) (polyLift2 R * P_neg).natDegree hdeg_le]
      rw [← h2 t₀]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_mul_ofNat]
      ring
    rw [isCharacteristicPoly_def] at h2_zero
    rw [h2_zero t, add_zero] at h1
    exact h1
  have hPqP_u : IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (w t)) ((P_neg * q) * P_neg) := by
    rw [isCharacteristicPoly_def]
    intro t
    have h1 := hPqP_s
    rw [isCharacteristicPoly_def] at h1
    specialize h1 t
    have hlead :
        IsCharacteristicPoly (fun t ↦ grAbsTrace n (c * ζ ^ t.val)) ((P_neg * q) * P_neg) :=
      isCharacteristicPoly_mul_left (P_neg * q) (hP_char c)
    rw [isCharacteristicPoly_def] at hlead
    have hsum :
        (∑ k ∈ Finset.range (((P_neg * q) * P_neg).natDegree + 1),
          ((P_neg * q) * P_neg).coeff k * s (t + (k : ZMod L))) =
        (∑ k ∈ Finset.range (((P_neg * q) * P_neg).natDegree + 1),
          ((P_neg * q) * P_neg).coeff k * grAbsTrace n (c * ζ ^ (t + (k : ZMod L)).val)) +
        ∑ k ∈ Finset.range (((P_neg * q) * P_neg).natDegree + 1),
          ((P_neg * q) * P_neg).coeff k * twoMulOfZ2 (w (t + (k : ZMod L))) := by
      simp_rw [s, mul_add, Finset.sum_add_distrib]
    rw [hsum, hlead t, zero_add] at h1
    exact h1
  have hPqP_gf2 :
      IsCharacteristicPolyGF2 w (minpoly (ZMod 2) α ^ 2 * polyMod2 q) := by
    rw [isCharacteristicPoly_twoMulOfZ2_iff, map_mul, map_mul, hP_mod] at hPqP_u
    have heq_poly : minpoly (ZMod 2) α * polyMod2 q * minpoly (ZMod 2) α =
        minpoly (ZMod 2) α ^ 2 * polyMod2 q := by ring
    rwa [heq_poly] at hPqP_u
  exact ⟨hn_le_f, q, hq_monic, hq_deg, hPqP_gf2⟩

lemma isCharacteristicPolyGF2_even_indices {L₀ : ℕ} [NeZero L₀]
    {w : ZMod (2 * L₀) → ZMod 2} {g : Polynomial (ZMod 2)}
    (hg : IsCharacteristicPolyGF2 w g) :
    IsCharacteristicPolyGF2
      (fun t₀ : ZMod L₀ ↦ w (((2 * t₀.val : ℕ) : ZMod (2 * L₀)))) (g ^ 2) := by
  have hg2 : IsCharacteristicPolyGF2 w (g ^ 2) := by
    rw [sq]; exact isCharacteristicPolyGF2_mul_left g hg
  have hcoeff_ev : ∀ m : ℕ, (g ^ 2).coeff (2 * m) = g.coeff m := by
    intro m
    rw [sq, Polynomial.coeff_mul]
    rw [← Finset.add_sum_erase (Finset.antidiagonal (2 * m))
      (fun ij : ℕ × ℕ ↦ g.coeff ij.1 * g.coeff ij.2)
      ((Finset.mem_antidiagonal (a := (m, m)) (n := 2 * m)).mpr (by ring))]
    have hrest : (∑ ij ∈ (Finset.antidiagonal (2 * m)).erase (m, m),
        g.coeff ij.1 * g.coeff ij.2) = 0 := by
      have hpair : ∀ ij ∈ (Finset.antidiagonal (2 * m)).erase (m, m),
          ij.1 ≠ ij.2 ∧ (ij.2, ij.1) ∈ (Finset.antidiagonal (2 * m)).erase (m, m) := by
        intro ij hij
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hij
        refine ⟨fun heq ↦ hij.1 (Prod.ext (by omega) (by omega)), ?_⟩
        rw [Finset.mem_erase, Finset.mem_antidiagonal]
        refine ⟨fun heq ↦
          hij.1 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)), by omega⟩
      let S_lt := ((Finset.antidiagonal (2 * m)).erase (m, m)).filter (fun ij ↦ ij.1 < ij.2)
      let S_gt := ((Finset.antidiagonal (2 * m)).erase (m, m)).filter (fun ij ↦ ¬ ij.1 < ij.2)
      have hpart := Finset.sum_filter_add_sum_filter_not
        ((Finset.antidiagonal (2 * m)).erase (m, m)) (fun ij ↦ ij.1 < ij.2)
        (fun ij ↦ g.coeff ij.1 * g.coeff ij.2)
      have hbij : (∑ ij ∈ S_gt, g.coeff ij.1 * g.coeff ij.2) =
          ∑ ij ∈ S_lt, g.coeff ij.1 * g.coeff ij.2 := by
        refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
        · intro ij hij
          have h1 := (Finset.mem_filter.mp hij).1
          have h2 := (Finset.mem_filter.mp hij).2
          have hne := (hpair ij h1).1
          rw [Finset.mem_filter]
          refine ⟨(hpair ij h1).2, by dsimp; omega⟩
        · intro ij hij
          have h1 := (Finset.mem_filter.mp hij).1
          have h2 := (Finset.mem_filter.mp hij).2
          rw [Finset.mem_filter]
          refine ⟨(hpair ij h1).2, by dsimp; omega⟩
        · intro ij _; exact Prod.swap_swap ij
        · intro ij _; exact Prod.swap_swap ij
        · intro ij _; dsimp; ring
      rw [← hpart]
      change (∑ ij ∈ S_lt, g.coeff ij.1 * g.coeff ij.2) +
        (∑ ij ∈ S_gt, g.coeff ij.1 * g.coeff ij.2) = 0
      rw [hbij, CharTwo.add_self_eq_zero]
    rw [hrest, add_zero]
    generalize g.coeff m = a; revert a; decide
  have hcoeff_odd : ∀ m : ℕ, (g ^ 2).coeff (2 * m + 1) = 0 := by
    intro m
    rw [sq, Polynomial.coeff_mul]
    let S_lt := (Finset.antidiagonal (2 * m + 1)).filter (fun ij ↦ ij.1 < ij.2)
    let S_gt := (Finset.antidiagonal (2 * m + 1)).filter (fun ij ↦ ¬ ij.1 < ij.2)
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.antidiagonal (2 * m + 1)) (fun ij ↦ ij.1 < ij.2)
      (fun ij ↦ g.coeff ij.1 * g.coeff ij.2)
    have hbij : (∑ ij ∈ S_gt, g.coeff ij.1 * g.coeff ij.2) =
        ∑ ij ∈ S_lt, g.coeff ij.1 * g.coeff ij.2 := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢
        exact ⟨by dsimp; omega, by dsimp; omega⟩
      · intro ij hij
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢
        exact ⟨by dsimp; omega, by dsimp; omega⟩
      · intro ij _; exact Prod.swap_swap ij
      · intro ij _; exact Prod.swap_swap ij
      · intro ij _; dsimp; ring
    rw [← hpart]
    change (∑ ij ∈ S_lt, g.coeff ij.1 * g.coeff ij.2) +
      (∑ ij ∈ S_gt, g.coeff ij.1 * g.coeff ij.2) = 0
    rw [hbij, CharTwo.add_self_eq_zero]
  have hg_even : IsCharacteristicPolyGF2
      (fun t₀ : ZMod L₀ ↦ w (((2 * t₀.val : ℕ) : ZMod (2 * L₀)))) g := by
    rw [isCharacteristicPolyGF2_def] at hg2 ⊢
    intro t₀
    let t : ZMod (2 * L₀) := ((2 * t₀.val : ℕ) : ZMod (2 * L₀))
    have hdeg_le : (g ^ 2).natDegree ≤ g.natDegree + g.natDegree := by
      rw [sq]; exact Polynomial.natDegree_mul_le
    have hpad2 :
        (∑ k ∈ Finset.range ((g ^ 2).natDegree + 1),
          (g ^ 2).coeff k * w (t + (k : ZMod (2 * L₀)))) =
        ∑ k ∈ Finset.range (2 * (g.natDegree + 1)),
          (g ^ 2).coeff k * w (t + (k : ZMod (2 * L₀))) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
      rw [Finset.mem_range] at hk_not
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    have hpair_sum :
        (∑ k ∈ Finset.range (2 * (g.natDegree + 1)),
          (g ^ 2).coeff k * w (t + (k : ZMod (2 * L₀)))) =
        ∑ m ∈ Finset.range (g.natDegree + 1),
          ((g ^ 2).coeff (2 * m) * w (t + ((2 * m : ℕ) : ZMod (2 * L₀))) +
            (g ^ 2).coeff (2 * m + 1) * w (t + ((2 * m + 1 : ℕ) : ZMod (2 * L₀)))) := by
      induction (g.natDegree + 1) with
      | zero => simp
      | succ d ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, add_assoc]
    have hidx_eq : ∀ m : ℕ,
        ((2 * (t₀ + (m : ZMod L₀)).val : ℕ) : ZMod (2 * L₀)) =
          t + ((2 * m : ℕ) : ZMod (2 * L₀)) := by
      intro m
      dsimp only [t]
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.val_add, ZMod.val_natCast,
        Nat.add_mod_mod, ← Nat.mul_add 2 t₀.val m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_mod]
    have h2 := hg2 t
    rw [hpad2, hpair_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcoeff_odd m, zero_mul, add_zero, hcoeff_ev m, hidx_eq m]
  rw [sq]
  exact isCharacteristicPolyGF2_mul_left g hg_even

lemma dvd_of_dvd_sq_prod_distinct_irreducible {R : Type*} [Field R]
    {ι : Type*} (S : Finset ι) (p : ι → Polynomial R)
    (hirr : ∀ i ∈ S, Irreducible (p i))
    (hdistinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Associated (p i) (p j))
    {q : Polynomial R}
    (hdvd : (∏ i ∈ S, p i) ∣ q ^ 2) :
    (∏ i ∈ S, p i) ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd ⊢
    have ha_dvd_sq : p a ∣ q ^ 2 := dvd_trans (dvd_mul_right _ _) hdvd
    have ha_prime : Prime (p a) := (hirr a (Finset.mem_insert_self a S)).prime
    have ha_dvd : p a ∣ q := ha_prime.dvd_of_dvd_pow ha_dvd_sq
    have hS_dvd : (∏ i ∈ S, p i) ∣ q :=
      ih (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hdistinct i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (dvd_trans (dvd_mul_left _ _) hdvd)
    have hcop : IsCoprime (p a) (∏ i ∈ S, p i) := by
      refine IsCoprime.prod_right fun i hi ↦ ?_
      refine (hirr a (Finset.mem_insert_self a S)).coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hassoc : Associated (p i) (p a) :=
        ((hirr i (Finset.mem_insert_of_mem hi)).dvd_iff.mp hd).resolve_left
          (hirr a (Finset.mem_insert_self a S)).not_isUnit
      exact hdistinct i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a S)
        (fun h_eq ↦ ha (h_eq ▸ hi)) hassoc
    exact hcop.mul_dvd ha_dvd hS_dvd

lemma mem_adjoin_of_natDegree_minpoly_eq_t5 {n : ℕ} (hn : 1 ≤ n) {γ : GF2 n}
    (hdeg : (minpoly (ZMod 2) γ).natDegree = n) (z : GF2 n) :
    z ∈ Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n)) := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  let basisMap : (Fin n → ZMod 2) → K := fun v ↦
    ⟨∑ i : Fin n, algebraMap (ZMod 2) (GF2 n) (v i) * γ ^ i.1,
      Subalgebra.sum_mem K fun i _ ↦ Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K _)
        (Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)⟩
  have hinj : Function.Injective basisMap := by
    intro v₁ v₂ hv
    have hval : (∑ i : Fin n, algebraMap (ZMod 2) (GF2 n) (v₁ i - v₂ i) * γ ^ i.1) = 0 := by
      have hsub := sub_eq_zero.mpr (congrArg Subtype.val hv)
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with i
      rw [map_sub, sub_mul]
    let p : Polynomial (ZMod 2) :=
      ∑ i : Fin n, Polynomial.C (v₁ i - v₂ i) * Polynomial.X ^ i.1
    have hp_eval : p.eval₂ (algebraMap (ZMod 2) (GF2 n)) γ = 0 := by
      dsimp only [p]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      convert hval using 2 with i
      simp
    have hp_deg : p.natDegree < n := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hn, fun i _ ↦ ?_⟩
      dsimp only [Function.comp_apply]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) i.2)
    have hp0 : p = 0 := by
      by_contra hp_ne
      have hdvd := minpoly.dvd (ZMod 2) γ (by rwa [Polynomial.aeval_def])
      have hle := Polynomial.natDegree_le_of_dvd hdvd hp_ne
      omega
    ext i
    have hcoeff : p.coeff i.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
    dsimp only [p] at hcoeff
    have hcoeff_sum : ∀ (S : Finset (Fin n)) (g : Fin n → Polynomial (ZMod 2)),
        (∑ j ∈ S, g j).coeff i.1 = ∑ j ∈ S, (g j).coeff i.1 := by
      intro S g
      refine Finset.induction_on S ?_ ?_
      · simp
      · intro a S ha ih
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    rw [hcoeff_sum] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact sub_eq_zero.mp hcoeff
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun heq ↦ hji (Fin.ext heq.symm)
      simp [hne]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not
  have hcardK : Fintype.card K = Fintype.card (GF2 n) := by
    have hge : 2 ^ n ≤ Fintype.card K := by
      have h := Fintype.card_le_of_injective basisMap hinj
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using h
    have hle : Fintype.card K ≤ 2 ^ n := by
      have h := Fintype.card_le_of_injective (Subtype.val : K → GF2 n) Subtype.val_injective
      rwa [card_gf2 (by omega : n ≠ 0)] at h
    rw [card_gf2 (by omega : n ≠ 0)]
    exact le_antisymm hle hge
  have hsurj : Function.Surjective (Subtype.val : K → GF2 n) :=
    ((Fintype.bijective_iff_injective_and_card Subtype.val).mpr
      ⟨Subtype.val_injective, hcardK⟩).2
  obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj z
  exact hy

end TheoremFiveSetup

end

end Papers.arxiv_1101_3398
