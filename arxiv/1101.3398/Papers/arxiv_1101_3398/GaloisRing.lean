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

public import Papers.arxiv_1101_3398.GaloisRingBase

import Mathlib.FieldTheory.Finite.Basic

/-!
# Galois Ring `GR(4, n)` Frobenius, Traces, and Quadratic Form `P(x)`

This module builds the Frobenius, trace, and quadratic form theory over `GR(4, n)` on top of
`Papers.arxiv_1101_3398.GaloisRingBase`:

- The relative Frobenius endomorphism `frobeniusEnd e n`
  (`x₀ + 2 x₁ ↦ x₀ ^ (2 ^ e) + 2 x₁ ^ (2 ^ e)`), relative/absolute Galois-ring traces
  `grTrace e m` (`Tr_e^n`, fixed under `frobeniusEnd e` via `frobeniusEnd_grTrace`),
  `grPartialTrace k n`, and `grAbsTrace n` (`Tr_1^n`), together with the finite-field traces
  `gfTrace e m` (`tr_e^n`), `gfPartialTrace k n`, and `gfAbsTrace n` (`tr_1^k` and `tr_1^n` on
  `GF(2^n)`), and the `{0, 2} ⊆ ZMod 4` embedding `twoMulOfGF2`.
- The quadratic form `quadFormP e m x` (`P(x)`) for `n = e * m` (both even `m = 2l` and odd
  `m = 2l + 1`) and the polarization identity `two_mul_quadFormP_add`:
  `2 * P(x) + 2 * P(y) + 2 * P(x + y) = 2 * Tr_1^n (y * (x + Tr_e^n x))`.

## Main declarations

- `Papers.arxiv_1101_3398.mapGR4`, `Papers.arxiv_1101_3398.gfFrobPow`,
  `Papers.arxiv_1101_3398.frobeniusEnd`: `e`-step Frobenius endomorphisms on `GF(2^n)` and
  `GR(4, n)`.
- `Papers.arxiv_1101_3398.gfTrace`, `Papers.arxiv_1101_3398.gfPartialTrace`,
  `Papers.arxiv_1101_3398.gfAbsTrace`: finite-field relative, partial, and absolute traces.
- `Papers.arxiv_1101_3398.grTrace`, `Papers.arxiv_1101_3398.frobeniusEnd_grTrace`,
  `Papers.arxiv_1101_3398.grPartialTrace`, `Papers.arxiv_1101_3398.grAbsTrace`,
  `Papers.arxiv_1101_3398.twoMulOfGF2`: Galois-ring relative, partial, and absolute traces.
- `Papers.arxiv_1101_3398.quadFormP`, `Papers.arxiv_1101_3398.two_mul_quadFormP_add`,
  `Papers.arxiv_1101_3398.two_mul_quadFormP_teichmullerTwo_add`:
  the function `P(x)` and polarization identity `(2)`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.2 (`Galois Ring`): Frobenius `\sigma`, traces `Tr_e^n`, `tr_e^n`, and reduction
    compatibility.
  - Section 3 (`P(x)` and `\label{eq2}`): `quadFormP` and `two_mul_quadFormP_add`.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

@[expose] public section

section FrobeniusAndTrace

/-- Lift a ring endomorphism `φ : F →+* F` of a commutative ring to `TruncatedWittVector 2 2 F`. -/
def mapGR4 {F : Type*} [CommRing F] (φ : F →+* F) :
    TruncatedWittVector 2 2 F →+* TruncatedWittVector 2 2 F :=
  TruncatedWittVector.map φ

@[simp]
lemma coeff_zero_mapGR4 {F : Type*} [CommRing F] (φ : F →+* F)
    (x : TruncatedWittVector 2 2 F) : (mapGR4 φ x).coeff 0 = φ (x.coeff 0) := rfl

@[simp]
lemma coeff_one_mapGR4 {F : Type*} [CommRing F] (φ : F →+* F)
    (x : TruncatedWittVector 2 2 F) : (mapGR4 φ x).coeff 1 = φ (x.coeff 1) := rfl

/-- The `e`-step Frobenius endomorphism `x ↦ x ^ (2 ^ e)` on `GF(2^n)`. -/
noncomputable def gfFrobPow (e n : ℕ) : GF2 n →+* GF2 n :=
  (frobenius (GF2 n) 2) ^ e

lemma gfFrobPow_def (e n : ℕ) : gfFrobPow e n = (frobenius (GF2 n) 2) ^ e := rfl

@[simp]
lemma gfFrobPow_apply (e n : ℕ) (a : GF2 n) : gfFrobPow e n a = a ^ (2 ^ e) := by
  induction e with
  | zero => simp [gfFrobPow]
  | succ e ih =>
    rw [gfFrobPow, pow_succ', RingHom.coe_mul, Function.comp_apply, ← gfFrobPow, ih,
      _root_.frobenius_def, ← pow_mul, ← pow_succ]

/-- The `e`-step Frobenius ring endomorphism `σ_e` of `GR(4, n)`. -/
noncomputable def frobeniusEnd (e n : ℕ) : GR4 n →+* GR4 n :=
  mapGR4 (gfFrobPow e n)

lemma frobeniusEnd_apply (e n : ℕ) (x : GR4 n) :
    frobeniusEnd e n x = mapGR4 (gfFrobPow e n) x := rfl

@[simp]
lemma modTwo_frobeniusEnd (e n : ℕ) (x : GR4 n) :
    modTwo n (frobeniusEnd e n x) = (modTwo n x) ^ (2 ^ e) := by
  simp only [frobeniusEnd, modTwo_apply, coeff_zero_mapGR4, gfFrobPow_apply]

lemma modTwo_frobeniusEnd_pow (e n r : ℕ) (x : GR4 n) :
    modTwo n ((frobeniusEnd e n ^ r) x) = (modTwo n x) ^ (2 ^ (e * r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, modTwo_frobeniusEnd, ih,
      ← pow_mul, ← pow_add, mul_add, mul_one]

/-- On `2`-adic coordinates `x = teichmullerTwo x₀ + 2 * teichmullerTwo x₁`, `frobeniusEnd e n`
acts by `x₀ ^ (2 ^ e) + 2 * x₁ ^ (2 ^ e)`. -/
lemma frobeniusEnd_teichmullerTwo_add_two_mul (e n : ℕ) (x₀ x₁ : GF2 n) :
    frobeniusEnd e n (teichmullerTwo x₀ + 2 * teichmullerTwo x₁) =
      teichmullerTwo (x₀ ^ (2 ^ e)) + 2 * teichmullerTwo (x₁ ^ (2 ^ e)) := by
  ext i; fin_cases i
  · change (frobeniusEnd e n (teichmullerTwo x₀ + 2 * teichmullerTwo x₁)).coeff 0 =
      (teichmullerTwo (x₀ ^ (2 ^ e)) + 2 * teichmullerTwo (x₁ ^ (2 ^ e))).coeff 0
    simp only [frobeniusEnd, coeff_zero_mapGR4, gfFrobPow_apply, coeff_zero_add_two,
      coeff_zero_teichmullerTwo, coeff_zero_two_mul, add_zero]
  · change (frobeniusEnd e n (teichmullerTwo x₀ + 2 * teichmullerTwo x₁)).coeff 1 =
      (teichmullerTwo (x₀ ^ (2 ^ e)) + 2 * teichmullerTwo (x₁ ^ (2 ^ e))).coeff 1
    simp only [frobeniusEnd, coeff_one_mapGR4, gfFrobPow_apply, coeff_one_add_two,
      coeff_one_teichmullerTwo, coeff_one_two_mul, coeff_zero_teichmullerTwo, coeff_zero_two_mul,
      mul_zero, zero_add, add_zero, ← pow_mul, mul_comm 2 (2 ^ e)]

lemma frobeniusEnd_one_pow_coeff (n k : ℕ) (x : GR4 n) :
    ((frobeniusEnd 1 n ^ k) x).coeff 0 = (x.coeff 0) ^ (2 ^ k) ∧
      ((frobeniusEnd 1 n ^ k) x).coeff 1 = (x.coeff 1) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
    simp only [frobeniusEnd_apply, coeff_zero_mapGR4, coeff_one_mapGR4, gfFrobPow_apply, pow_one]
    exact ⟨by rw [ih.1, ← pow_mul, ← pow_succ], by rw [ih.2, ← pow_mul, ← pow_succ]⟩

lemma frobeniusEnd_one_pow_card (n : ℕ) (x : GR4 n) :
    (frobeniusEnd 1 n ^ n) x = x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hc := frobeniusEnd_one_pow_coeff n n x
    ext i; fin_cases i
    · exact hc.1.trans (gf2_pow_two_pow hn.ne' _)
    · exact hc.2.trans (gf2_pow_two_pow hn.ne' _)

/-- The relative trace `tr_e^{e*m} : GF(2^{e*m}) → GF(2^{e*m})` landing in the fixed subfield
of `a ↦ a ^ (2 ^ e)`. -/
noncomputable def gfTrace (e m : ℕ) (a : GF2 (e * m)) : GF2 (e * m) :=
  ∑ r ∈ Finset.range m, a ^ (2 ^ (e * r))

lemma gfTrace_def (e m : ℕ) (a : GF2 (e * m)) :
    gfTrace e m a = ∑ r ∈ Finset.range m, a ^ (2 ^ (e * r)) := rfl

@[simp]
lemma gfTrace_zero (e m : ℕ) : gfTrace e m 0 = 0 := by
  simp only [gfTrace_def]
  exact Finset.sum_eq_zero fun r _ ↦ zero_pow (pow_ne_zero _ (by decide))

lemma gfTrace_add (e m : ℕ) (a b : GF2 (e * m)) :
    gfTrace e m (a + b) = gfTrace e m a + gfTrace e m b := by
  simp only [gfTrace_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact add_pow_char_pow a b 2 (e * r)

/-- `gfTrace e m a` is invariant under the `e`-step Frobenius `y ↦ y ^ (2 ^ e)` (`e ≠ 0`). -/
lemma gfTrace_pow_two_pow {e : ℕ} (he : e ≠ 0) (m : ℕ) (a : GF2 (e * m)) :
    (gfTrace e m a) ^ (2 ^ e) = gfTrace e m a := by
  classical
  rcases m with _ | m
  · simp [gfTrace_def]
  · simp only [gfTrace_def]
    rw [sum_pow_char_pow (R := GF2 (e * (m + 1))) 2 e]
    simp_rw [← pow_mul, ← pow_add]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k ↦ a ^ (2 ^ (e * k))) m,
      mul_zero, pow_zero, pow_one]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by congr 2) ?_
    rw [show e * m + e = e * (m + 1) by ring]
    exact gf2_pow_two_pow (mul_ne_zero he (Nat.succ_ne_zero m)) a

/-- Elements fixed by `c ↦ c ^ (2 ^ e)` pull out of `gfTrace e m`. -/
lemma gfTrace_mul_left {e m : ℕ} {c : GF2 (e * m)} (hc : c ^ (2 ^ e) = c) (a : GF2 (e * m)) :
    gfTrace e m (c * a) = c * gfTrace e m a := by
  have hcpow : ∀ r : ℕ, c ^ (2 ^ (e * r)) = c := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hc]
  simp only [gfTrace_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, hcpow r]

/-- Partial Frobenius trace `tr_1^k(a) = ∑_{r < k} a ^ (2 ^ r)` inside `GF(2^n)`. -/
noncomputable def gfPartialTrace (k n : ℕ) (a : GF2 n) : GF2 n :=
  ∑ r ∈ Finset.range k, a ^ (2 ^ r)

lemma gfPartialTrace_def (k n : ℕ) (a : GF2 n) :
    gfPartialTrace k n a = ∑ r ∈ Finset.range k, a ^ (2 ^ r) := rfl

@[simp]
lemma gfPartialTrace_zero (k n : ℕ) : gfPartialTrace k n 0 = 0 := by
  simp only [gfPartialTrace_def]
  exact Finset.sum_eq_zero fun r _ ↦ zero_pow (pow_ne_zero _ (by decide))

lemma gfPartialTrace_add (k n : ℕ) (a b : GF2 n) :
    gfPartialTrace k n (a + b) = gfPartialTrace k n a + gfPartialTrace k n b := by
  simp only [gfPartialTrace_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ add_pow_char_pow a b 2 r

/-- Every element `u : GF(2^n)` with `u ^ 2 = u` is either `0` or `1`. -/
lemma eq_zero_or_one_of_sq_eq_self {n : ℕ} {u : GF2 n} (hu : u ^ 2 = u) :
    u = 0 ∨ u = 1 := by
  have hmul : u * (u - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hu, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- For `z : GF2 n` satisfying `z ^ (2 ^ k) = z`, `gfPartialTrace k n z` is `0` or `1`. -/
lemma gfPartialTrace_eq_zero_or_one_of_fixed {k n : ℕ} {z : GF2 n} (hz : z ^ (2 ^ k) = z) :
    gfPartialTrace k n z = 0 ∨ gfPartialTrace k n z = 1 := by
  apply eq_zero_or_one_of_sq_eq_self
  rw [gfPartialTrace_def]
  conv_lhs => arg 2; rw [← pow_one 2]
  rw [sum_pow_char_pow (R := GF2 n) 2 1]
  simp only [pow_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r ↦ z ^ (2 ^ r)) m, pow_zero, pow_one]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, ← pow_succ])
      (by rw [← pow_mul, ← pow_succ]; exact hz)

/-- Absolute trace `tr_1^n : GF(2^n) → GF(2^n)` (`= gfPartialTrace n n`). -/
noncomputable def gfAbsTrace (n : ℕ) (a : GF2 n) : GF2 n :=
  gfPartialTrace n n a

lemma gfAbsTrace_eq_sum (n : ℕ) (a : GF2 n) :
    gfAbsTrace n a = ∑ r ∈ Finset.range n, a ^ (2 ^ r) := rfl

@[simp]
lemma gfAbsTrace_zero (n : ℕ) : gfAbsTrace n 0 = 0 :=
  gfPartialTrace_zero n n

lemma gfAbsTrace_add (n : ℕ) (a b : GF2 n) :
    gfAbsTrace n (a + b) = gfAbsTrace n a + gfAbsTrace n b :=
  gfPartialTrace_add n n a b

lemma gfAbsTrace_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → GF2 n) :
    gfAbsTrace n (∑ k ∈ S, f k) = ∑ k ∈ S, gfAbsTrace n (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, gfAbsTrace_add, ih, Finset.sum_insert ha]

/-- For any `a : GF(2^n)`, `gfAbsTrace n a` is `0` or `1`. -/
lemma gfAbsTrace_eq_zero_or_one (n : ℕ) (a : GF2 n) :
    gfAbsTrace n a = 0 ∨ gfAbsTrace n a = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left; simp [gfAbsTrace_eq_sum]
  · exact gfPartialTrace_eq_zero_or_one_of_fixed (gf2_pow_two_pow hn.ne' a)

lemma sum_gfAbsTrace_eq_zero_or_one {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → GF2 n) :
    (∑ k ∈ S, gfAbsTrace n (f k)) = 0 ∨ (∑ k ∈ S, gfAbsTrace n (f k)) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases gfAbsTrace_eq_zero_or_one n (f a) with h1 | h1 <;> rcases ih with h2 | h2 <;>
      rw [h1, h2] <;> simp [CharTwo.add_self_eq_zero]

lemma gfAbsTrace_pow_two (n : ℕ) (a : GF2 n) :
    gfAbsTrace n (a ^ 2) = gfAbsTrace n a := by
  have h1 : (gfAbsTrace n a) ^ 2 = gfAbsTrace n a := by
    rcases gfAbsTrace_eq_zero_or_one n a with h | h <;> simp [h]
  have h2 : (gfAbsTrace n a) ^ 2 = gfAbsTrace n (a ^ 2) := by
    rw [gfAbsTrace_eq_sum]
    conv_lhs => arg 2; rw [← pow_one 2]
    rw [sum_pow_char_pow (R := GF2 n) 2 1]
    simp only [pow_one]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm (2 ^ r) 2, pow_mul]
  exact h2.symm.trans h1

lemma gfAbsTrace_pow_two_pow (n k : ℕ) (a : GF2 n) :
    gfAbsTrace n (a ^ (2 ^ k)) = gfAbsTrace n a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, gfAbsTrace_pow_two, ih]

/-- Transitivity of finite-field trace `tr_1^e(tr_e^{e*m}(a)) = tr_1^{e*m}(a)` inside
`GF(2^{e*m})`. -/
lemma gfPartialTrace_gfTrace (e m : ℕ) (a : GF2 (e * m)) :
    gfPartialTrace e (e * m) (gfTrace e m a) = gfAbsTrace (e * m) a := by
  simp only [gfPartialTrace_def, gfTrace_def, gfAbsTrace_eq_sum]
  simp_rw [sum_pow_char_pow (R := GF2 (e * m)) 2, ← pow_mul, ← pow_add]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ e * p.1 + p.2) (fun k ↦ (k / e, k % e))
    (fun p hp ↦ ?_) (fun k hk ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ Nat.div_add_mod k e)
    (fun _ _ ↦ rfl)
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢; nlinarith
  · rw [Finset.mem_range] at hk
    have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hk),
      Finset.mem_range.mpr (Nat.mod_lt k he)⟩
  · rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
    rw [Finset.mem_range] at hp2
    have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hp2)
    ext <;> dsimp only
    · rw [Nat.mul_add_div he, Nat.div_eq_of_lt hp2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]

/-- Self-adjointness of relative trace with respect to the absolute trace pairing:
`tr_1^{em}(u * tr_e^{em}(v)) = tr_1^{em}(v * tr_e^{em}(u))`. -/
lemma gfAbsTrace_mul_gfTrace_symm (e m : ℕ) (u v : GF2 (e * m)) :
    gfAbsTrace (e * m) (u * gfTrace e m v) = gfAbsTrace (e * m) (v * gfTrace e m u) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [gfTrace_def, zero_mul, pow_zero, pow_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    congr 1; ring
  · rw [← gfPartialTrace_gfTrace e m (u * gfTrace e m v),
      ← gfPartialTrace_gfTrace e m (v * gfTrace e m u)]
    congr 1
    rw [mul_comm u, gfTrace_mul_left (gfTrace_pow_two_pow he.ne' m v),
      mul_comm v, gfTrace_mul_left (gfTrace_pow_two_pow he.ne' m u)]
    exact mul_comm _ _

/-- Relative Galois ring trace `Tr_e^{e*m} : GR(4, e*m) → GR(4, e*m)` (landing in `GR(4, e)`). -/
noncomputable def grTrace (e m : ℕ) (x : GR4 (e * m)) : GR4 (e * m) :=
  ∑ r ∈ Finset.range m, (frobeniusEnd e (e * m) ^ r) x

lemma grTrace_def (e m : ℕ) (x : GR4 (e * m)) :
    grTrace e m x = ∑ r ∈ Finset.range m, (frobeniusEnd e (e * m) ^ r) x := rfl

@[simp]
lemma grTrace_zero (e m : ℕ) : grTrace e m 0 = 0 := by
  simp only [grTrace_def, map_zero, Finset.sum_const_zero]

lemma grTrace_add (e m : ℕ) (x y : GR4 (e * m)) :
    grTrace e m (x + y) = grTrace e m x + grTrace e m y := by
  simp only [grTrace_def, map_add, Finset.sum_add_distrib]

/-- Reduction compatibility `\overline{Tr_e^n(x)} = tr_e^n(\overline{x})`. -/
@[simp]
lemma modTwo_grTrace (e m : ℕ) (x : GR4 (e * m)) :
    modTwo (e * m) (grTrace e m x) = gfTrace e m (modTwo (e * m) x) := by
  simp only [grTrace_def, map_sum, gfTrace_def]
  exact Finset.sum_congr rfl fun r _ ↦ modTwo_frobeniusEnd_pow e (e * m) r x

private lemma frobeniusEnd_pow_coeff (e n r : ℕ) (x : GR4 n) :
    ((frobeniusEnd e n ^ r) x).coeff 0 = (x.coeff 0) ^ (2 ^ (e * r)) ∧
      ((frobeniusEnd e n ^ r) x).coeff 1 = (x.coeff 1) ^ (2 ^ (e * r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
    simp only [frobeniusEnd_apply, coeff_zero_mapGR4, coeff_one_mapGR4, gfFrobPow_apply]
    exact ⟨by rw [ih.1, ← pow_mul, ← pow_add, mul_add, mul_one],
      by rw [ih.2, ← pow_mul, ← pow_add, mul_add, mul_one]⟩

/-- The relative trace `Tr_e^{e*m}(x)` is fixed by `σ_e = frobeniusEnd e (e * m)`, so it lands in
the subring `GR(4, e)` (`he : e ≠ 0`, `hm : m ≠ 0`). -/
lemma frobeniusEnd_grTrace {e m : ℕ} (he : e ≠ 0) (hm : m ≠ 0) (x : GR4 (e * m)) :
    frobeniusEnd e (e * m) (grTrace e m x) = grTrace e m x := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [grTrace_def, map_sum]
  simp_rw [← Function.comp_apply (f := frobeniusEnd e (e * (m' + 1))), ← RingHom.coe_mul,
    ← pow_succ']
  rw [Finset.sum_range_succ (fun r ↦ (frobeniusEnd e (e * (m' + 1)) ^ (r + 1)) x) m',
    Finset.sum_range_succ' (fun r ↦ (frobeniusEnd e (e * (m' + 1)) ^ r) x) m']
  congr 1
  have hpow : (frobeniusEnd e (e * (m' + 1)) ^ (m' + 1)) x = x := by
    have hc := frobeniusEnd_pow_coeff e (e * (m' + 1)) (m' + 1) x
    ext i; fin_cases i
    · exact hc.1.trans (gf2_pow_two_pow (mul_ne_zero he (Nat.succ_ne_zero m')) _)
    · exact hc.2.trans (gf2_pow_two_pow (mul_ne_zero he (Nat.succ_ne_zero m')) _)
  exact hpow.trans (by rw [pow_zero]; rfl)

/-- Partial Galois ring trace `Tr_1^k : GR(4, n) → ZMod 4` (`∑ r < k, σ₁^r(x)`). -/
noncomputable def grPartialTrace (k n : ℕ) (x : GR4 n) : ZMod 4 :=
  let := Classical.decEq (GF2 n)
  let z : GR4 n := ∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x
  (if z.coeff 0 = 0 then 0 else 1) + 2 * (if z.coeff 1 = 0 then 0 else 1)

lemma grPartialTrace_def (k n : ℕ) (x : GR4 n) :
    grPartialTrace k n x =
      let := Classical.decEq (GF2 n)
      let z : GR4 n := ∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x
      (if z.coeff 0 = 0 then 0 else 1) + 2 * (if z.coeff 1 = 0 then 0 else 1) := rfl

@[simp]
lemma grPartialTrace_zero (k n : ℕ) : grPartialTrace k n 0 = 0 := by
  classical
  simp [grPartialTrace_def]

/-- Absolute Galois ring trace `Tr_1^n : GR(4, n) → ZMod 4`. -/
noncomputable def grAbsTrace (n : ℕ) (x : GR4 n) : ZMod 4 :=
  let := Classical.decEq (GF2 n)
  let z : GR4 n := ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x
  (if z.coeff 0 = 0 then 0 else 1) + 2 * (if z.coeff 1 = 0 then 0 else 1)

lemma grAbsTrace_def (n : ℕ) (x : GR4 n) :
    grAbsTrace n x =
      let := Classical.decEq (GF2 n)
      let z : GR4 n := ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x
      (if z.coeff 0 = 0 then 0 else 1) + 2 * (if z.coeff 1 = 0 then 0 else 1) := rfl

lemma grAbsTrace_eq_grPartialTrace (n : ℕ) (x : GR4 n) :
    grAbsTrace n x = grPartialTrace n n x := rfl

private lemma frobeniusEnd_one_sum_eq (n : ℕ) (x : GR4 n) :
    frobeniusEnd 1 n (∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x) =
      ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x := by
  rcases n with _ | n
  · simp
  · rw [map_sum]
    simp_rw [← Function.comp_apply (f := frobeniusEnd 1 (n + 1)), ← RingHom.coe_mul, ← pow_succ']
    rw [Finset.sum_range_succ (fun r ↦ (frobeniusEnd 1 (n + 1) ^ (r + 1)) x) n,
      Finset.sum_range_succ' (fun r ↦ (frobeniusEnd 1 (n + 1) ^ r) x) n]
    congr 1
    exact frobeniusEnd_one_pow_card (n + 1) x

private lemma grAbsTrace_sum_coeff_zero_or_one (n : ℕ) (x : GR4 n) :
    let z := ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x
    (z.coeff 0 = 0 ∨ z.coeff 0 = 1) ∧ (z.coeff 1 = 0 ∨ z.coeff 1 = 1) := by
  intro z
  have hfix : frobeniusEnd 1 n z = z := frobeniusEnd_one_sum_eq n x
  have h0 : z.coeff 0 ^ 2 = z.coeff 0 := by
    have hc := congrArg (coeff 0) hfix
    simpa [frobeniusEnd_apply, gfFrobPow_apply, pow_one] using hc
  have h1 : z.coeff 1 ^ 2 = z.coeff 1 := by
    have hc := congrArg (coeff 1) hfix
    simpa [frobeniusEnd_apply, gfFrobPow_apply, pow_one] using hc
  exact ⟨eq_zero_or_one_of_sq_eq_self h0, eq_zero_or_one_of_sq_eq_self h1⟩

private lemma zmod4_bit_formula {n : ℕ} {a b c d : GF2 n}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    ((if a + b = 0 then (0 : ZMod 4) else 1) + 2 * (if c + d + a * b = 0 then 0 else 1)) =
      ((if a = 0 then 0 else 1) + 2 * (if c = 0 then 0 else 1)) +
        ((if b = 0 then 0 else 1) + 2 * (if d = 0 then 0 else 1)) := by
  have h11 : (1 : GF2 n) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [zero_add, add_zero, mul_zero, mul_one, h11, ↓reduceIte, one_ne_zero] <;>
    decide

@[simp]
lemma grAbsTrace_zero (n : ℕ) : grAbsTrace n 0 = 0 := by
  classical
  simp [grAbsTrace_def]

lemma grAbsTrace_add (n : ℕ) (x y : GR4 n) :
    grAbsTrace n (x + y) = grAbsTrace n x + grAbsTrace n y := by
  classical
  rw [grAbsTrace_def, grAbsTrace_def, grAbsTrace_def]
  simp_rw [map_add, Finset.sum_add_distrib]
  set u := ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) x
  set v := ∑ r ∈ Finset.range n, (frobeniusEnd 1 n ^ r) y
  rw [coeff_zero_add_two, coeff_one_add_two]
  have hu := grAbsTrace_sum_coeff_zero_or_one n x
  have hv := grAbsTrace_sum_coeff_zero_or_one n y
  exact zmod4_bit_formula hu.1 hv.1 hu.2 hv.2

lemma grAbsTrace_neg (n : ℕ) (x : GR4 n) :
    grAbsTrace n (-x) = -grAbsTrace n x := by
  have h : grAbsTrace n x + grAbsTrace n (-x) = 0 := by
    rw [← grAbsTrace_add, add_neg_cancel, grAbsTrace_zero]
  exact eq_neg_of_add_eq_zero_right h

lemma grAbsTrace_sub (n : ℕ) (x y : GR4 n) :
    grAbsTrace n (x - y) = grAbsTrace n x - grAbsTrace n y := by
  rw [sub_eq_add_neg, grAbsTrace_add, grAbsTrace_neg, ← sub_eq_add_neg]

lemma grAbsTrace_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → GR4 n) :
    grAbsTrace n (∑ k ∈ S, f k) = ∑ k ∈ S, grAbsTrace n (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, grAbsTrace_add, ih, Finset.sum_insert ha]

lemma grAbsTrace_frobeniusEnd {n : ℕ} (hn : 1 ≤ n) (x : GR4 n) :
    grAbsTrace n (frobeniusEnd 1 n x) = grAbsTrace n x := by
  rw [grAbsTrace_def, grAbsTrace_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum :
      (∑ r ∈ Finset.range (m + 1), (frobeniusEnd 1 (m + 1) ^ r) (frobeniusEnd 1 (m + 1) x)) =
        ∑ r ∈ Finset.range (m + 1), (frobeniusEnd 1 (m + 1) ^ r) x := by
    have hmul : ∀ r : ℕ,
        (frobeniusEnd 1 (m + 1) ^ r) (frobeniusEnd 1 (m + 1) x) =
          (frobeniusEnd 1 (m + 1) ^ (r + 1)) x := by
      intro r
      rw [pow_succ, RingHom.coe_mul, Function.comp_apply]
    simp_rw [hmul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r ↦ (frobeniusEnd 1 (m + 1) ^ r) x) m,
      pow_zero, RingHom.coe_one, id_eq, frobeniusEnd_one_pow_card (m + 1) x]
  simp only [hsum]

lemma grAbsTrace_zmodFourRingHom_mul {n : ℕ} (a : ZMod 4) (x : GR4 n) :
    grAbsTrace n (zmodFourRingHom (GF2 n) a * x) = a * grAbsTrace n x := by
  let emb := zmodFourRingHom (GF2 n)
  change grAbsTrace n (emb a * x) = a * grAbsTrace n x
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · simp
  · simp
  · have h2 : emb 2 = 2 := map_ofNat emb 2
    rw [h2, two_mul x, grAbsTrace_add]; ring
  · have h3 : emb 3 = 2 + 1 := by
      rw [show (3 : ZMod 4) = 2 + 1 by decide, map_add, map_ofNat, map_one]
    rw [h3, add_mul, one_mul, grAbsTrace_add, two_mul x, grAbsTrace_add]; ring

/-- Embed `GF(2^n)` elements in `{0, 1}` as `{0, 2} ⊆ ZMod 4`. -/
noncomputable def twoMulOfGF2 {n : ℕ} (u : GF2 n) : ZMod 4 :=
  let := Classical.decEq (GF2 n)
  if u = 0 then 0 else 2

lemma twoMulOfGF2_def {n : ℕ} (u : GF2 n) :
    twoMulOfGF2 u =
      let := Classical.decEq (GF2 n)
      if u = 0 then 0 else 2 := rfl

@[simp]
lemma twoMulOfGF2_zero {n : ℕ} : twoMulOfGF2 (0 : GF2 n) = 0 := by
  classical
  simp [twoMulOfGF2]

@[simp]
lemma twoMulOfGF2_one {n : ℕ} : twoMulOfGF2 (1 : GF2 n) = 2 := by
  classical
  simp [twoMulOfGF2]

lemma twoMulOfGF2_eq_zero_iff {n : ℕ} {u : GF2 n} (hu : u = 0 ∨ u = 1) :
    twoMulOfGF2 u = 0 ↔ u = 0 := by
  rcases hu with rfl | rfl
  · simp
  · simp only [twoMulOfGF2_one, one_ne_zero, iff_false]; decide

lemma twoMulOfGF2_add {n : ℕ} {u v : GF2 n} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    twoMulOfGF2 (u + v) = twoMulOfGF2 u + twoMulOfGF2 v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : GF2 n) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h11, twoMulOfGF2_zero, twoMulOfGF2_one]
    decide

lemma twoMulOfGF2_sum_gfAbsTrace {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → GF2 n) :
    twoMulOfGF2 (∑ i ∈ S, gfAbsTrace n (f i)) = ∑ i ∈ S, twoMulOfGF2 (gfAbsTrace n (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, twoMulOfGF2_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n (f a)) (sum_gfAbsTrace_eq_zero_or_one s f),
      Finset.sum_insert ha, ih]

/-- `2 * Tr_1^k(x)` equals `twoMulOfGF2 (tr_1^k(\overline{x}))` in `ZMod 4`. -/
lemma two_mul_grPartialTrace (k n : ℕ) (x : GR4 n) :
    (2 : ZMod 4) * grPartialTrace k n x = twoMulOfGF2 (gfPartialTrace k n (modTwo n x)) := by
  classical
  dsimp only [grPartialTrace, twoMulOfGF2]
  have h0 : (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x).coeff 0 =
      gfPartialTrace k n (modTwo n x) := by
    change modTwo n (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x) = _
    rw [map_sum, gfPartialTrace_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [modTwo_frobeniusEnd_pow 1 n r x, one_mul]
  rw [h0]
  split_ifs <;> decide

/-- `2 * Tr_1^n(x)` equals `twoMulOfGF2 (tr_1^n(\overline{x}))` in `ZMod 4`. -/
lemma two_mul_grAbsTrace (n : ℕ) (x : GR4 n) :
    (2 : ZMod 4) * grAbsTrace n x = twoMulOfGF2 (gfAbsTrace n (modTwo n x)) := by
  rw [grAbsTrace_eq_grPartialTrace, two_mul_grPartialTrace, gfAbsTrace]

/-- `2 * Tr_1^n(x + y) = 2 * Tr_1^n(x) + 2 * Tr_1^n(y)` in `ZMod 4`. -/
lemma two_mul_grAbsTrace_add (n : ℕ) (x y : GR4 n) :
    (2 : ZMod 4) * grAbsTrace n (x + y) =
      (2 : ZMod 4) * grAbsTrace n x + (2 : ZMod 4) * grAbsTrace n y := by
  rw [two_mul_grAbsTrace, two_mul_grAbsTrace, two_mul_grAbsTrace, map_add, gfAbsTrace_add]
  exact twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n _) (gfAbsTrace_eq_zero_or_one n _)

lemma two_mul_sum_grAbsTrace {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → GR4 n) :
    (2 : ZMod 4) * ∑ k ∈ S, grAbsTrace n (f k) =
      twoMulOfGF2 (∑ k ∈ S, gfAbsTrace n (modTwo n (f k))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, two_mul_grAbsTrace, ih,
      ← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one _ _) (sum_gfAbsTrace_eq_zero_or_one _ _)]

/-- The quadratic form `P(x)` over `GR(4, e * m)` (Section 3 of the paper). -/
noncomputable def quadFormP (e m : ℕ) (x : GR4 (e * m)) : ZMod 4 :=
  if Even m then
    let l := m / 2
    (∑ j ∈ Finset.Ico 1 l, grAbsTrace (e * m) (x ^ (2 ^ (e * j) + 1))) +
      grPartialTrace (e * l) (e * m) (x ^ (2 ^ (e * l) + 1))
  else
    let l := m / 2
    ∑ j ∈ Finset.Icc 1 l, grAbsTrace (e * m) (x ^ (2 ^ (e * j) + 1))

lemma quadFormP_def (e m : ℕ) (x : GR4 (e * m)) :
    quadFormP e m x =
      if Even m then
        let l := m / 2
        (∑ j ∈ Finset.Ico 1 l, grAbsTrace (e * m) (x ^ (2 ^ (e * j) + 1))) +
          grPartialTrace (e * l) (e * m) (x ^ (2 ^ (e * l) + 1))
      else
        let l := m / 2
        ∑ j ∈ Finset.Icc 1 l, grAbsTrace (e * m) (x ^ (2 ^ (e * j) + 1)) := rfl

/-- For even `m = 2l`, `u ^ (2 ^ (el) + 1)` in `GF(2^{e*m})` is fixed by `y ↦ y ^ (2 ^ (el))`. -/
lemma pow_half_fixed_of_even {e m : ℕ} (hm : Even m) (u : GF2 (e * m)) :
    (u ^ (2 ^ (e * (m / 2)) + 1)) ^ (2 ^ (e * (m / 2))) = u ^ (2 ^ (e * (m / 2)) + 1) := by
  rcases Nat.eq_zero_or_pos (e * m) with h0 | hn
  · have hm0 : e * (m / 2) = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with rfl | rfl <;> simp
    rw [hm0, pow_zero, pow_one]
  · rw [← pow_mul, add_mul, one_mul, ← pow_add]
    have h2l : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even hm
    have hexp : e * (m / 2) + e * (m / 2) = e * m := by
      calc
        e * (m / 2) + e * (m / 2) = e * (2 * (m / 2)) := by ring
        _ = e * m := by rw [h2l]
    rw [hexp, pow_add, gf2_pow_two_pow hn.ne' u, mul_comm u, ← pow_succ]

private lemma frobeniusEnd_one_teichmullerTwo (n : ℕ) (a : GF2 n) :
    frobeniusEnd 1 n (teichmullerTwo a) = teichmullerTwo (a ^ 2) := by
  have h0 : teichmullerTwo a + 2 * teichmullerTwo (0 : GF2 n) = teichmullerTwo a := by
    rw [teichmullerTwo_zero, mul_zero, add_zero]
  rw [← h0, frobeniusEnd_teichmullerTwo_add_two_mul 1 n a 0, pow_one, zero_pow (by decide),
    teichmullerTwo_zero, mul_zero, add_zero]

private lemma frobeniusEnd_one_pow_teichmullerTwo (n r : ℕ) (a : GF2 n) :
    (frobeniusEnd 1 n ^ r) (teichmullerTwo a) = teichmullerTwo (a ^ (2 ^ r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, frobeniusEnd_one_teichmullerTwo,
      ← pow_mul, ← pow_succ]

private lemma gr4_ext_coeff {n : ℕ} {x y : GR4 n}
    (h0 : x.coeff 0 = y.coeff 0) (h1 : x.coeff 1 = y.coeff 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma zmodFourRingHom_grPartialTrace_eq_of_coeffs_zero_or_one (k n : ℕ) (x : GR4 n)
    (h0 : (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x).coeff 0 = 0 ∨
      (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x).coeff 0 = 1)
    (h1 : (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x).coeff 1 = 0 ∨
      (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x).coeff 1 = 1) :
    zmodFourRingHom (GF2 n) (grPartialTrace k n x) =
      ∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) x := by
  classical
  have h2c0 : ((2 : GR4 n)).coeff 0 = 0 := by rw [← mul_one (2 : GR4 n), coeff_zero_two_mul]
  have h2c1 : ((2 : GR4 n)).coeff 1 = 1 := by
    rw [← mul_one (2 : GR4 n), coeff_one_two_mul, coeff_zero_one_two, one_pow]
  have h3eq : (3 : GR4 n) = 1 + 2 := by norm_num
  have h3c0 : ((3 : GR4 n)).coeff 0 = 1 := by
    rw [h3eq, coeff_zero_add_two, coeff_zero_one_two, h2c0, add_zero]
  have h3c1 : ((3 : GR4 n)).coeff 1 = 1 := by
    rw [h3eq, coeff_one_add_two, coeff_one_one_two, h2c1, coeff_zero_one_two, h2c0]
    simp only [mul_zero, zero_add, add_zero]
  dsimp only [grPartialTrace]
  rcases h0 with hc0 | hc0 <;> rcases h1 with hc1 | hc1
  · simp only [hc0, hc1, ↓reduceIte, mul_zero, add_zero, map_zero]
    exact gr4_ext_coeff (by rw [coeff_zero, hc0]) (by rw [coeff_zero, hc1])
  · simp only [hc0, hc1, ↓reduceIte, one_ne_zero, mul_one, zero_add, map_ofNat]
    exact gr4_ext_coeff (h2c0.trans hc0.symm) (h2c1.trans hc1.symm)
  · simp only [hc0, hc1, ↓reduceIte, one_ne_zero, mul_zero, add_zero, map_one]
    exact gr4_ext_coeff (coeff_zero_one_two.trans hc0.symm) (coeff_one_one_two.trans hc1.symm)
  · simp only [hc0, hc1, ↓reduceIte, one_ne_zero, show (1 : ZMod 4) + 2 * 1 = 3 by decide,
      map_ofNat]
    exact gr4_ext_coeff (h3c0.trans hc0.symm) (h3c1.trans hc1.symm)

private lemma frobeniusEnd_sum_range_eq_of_pow_fixed (k n : ℕ) (w : GR4 n)
    (hw : (frobeniusEnd 1 n ^ k) w = w) :
    frobeniusEnd 1 n (∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) w) =
      ∑ r ∈ Finset.range k, (frobeniusEnd 1 n ^ r) w := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Finset.range_zero, Finset.sum_empty, map_zero]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rw [map_sum, Finset.sum_range_succ,
      Finset.sum_range_succ' (fun r ↦ (frobeniusEnd 1 n ^ r) w) k']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
    · rw [← Function.comp_apply (f := frobeniusEnd 1 n), ← RingHom.coe_mul, ← pow_succ']
    · rw [← Function.comp_apply (f := frobeniusEnd 1 n), ← RingHom.coe_mul, ← pow_succ', hw,
        pow_zero]; rfl

/-- For `Even m` (`l = m / 2`) and `a : GF2 (e * m)`, the half-trace `Tr_1^{e*l}(ω(a)^{2^{e*l}+1})`
in `ZMod 4` lifts via `zmodFourRingHom` directly to the Frobenius partial sum in `GR(4, e * m)`. -/
lemma zmodFourRingHom_grPartialTrace_teichmullerTwo_pow_half {e m : ℕ} (hm : Even m)
    (a : GF2 (e * m)) :
    let l := m / 2
    zmodFourRingHom (GF2 (e * m))
        (grPartialTrace (e * l) (e * m) (teichmullerTwo a ^ (2 ^ (e * l) + 1))) =
      ∑ r ∈ Finset.range (e * l),
        (frobeniusEnd 1 (e * m) ^ r) (teichmullerTwo a ^ (2 ^ (e * l) + 1)) := by
  intro l
  set w := teichmullerTwo a ^ (2 ^ (e * l) + 1)
  have hw_fix : (frobeniusEnd 1 (e * m) ^ (e * l)) w = w := by
    dsimp only [w]
    rw [teichmullerTwo_pow, frobeniusEnd_one_pow_teichmullerTwo, pow_half_fixed_of_even hm a]
  have hz_fix := frobeniusEnd_sum_range_eq_of_pow_fixed (e * l) (e * m) w hw_fix
  have h0 : (∑ r ∈ Finset.range (e * l), (frobeniusEnd 1 (e * m) ^ r) w).coeff 0 = 0 ∨
      (∑ r ∈ Finset.range (e * l), (frobeniusEnd 1 (e * m) ^ r) w).coeff 0 = 1 :=
    eq_zero_or_one_of_sq_eq_self <| by
      simpa only [frobeniusEnd, coeff_zero_mapGR4, gfFrobPow_apply, pow_one] using
        congrArg (coeff 0) hz_fix
  have h1 : (∑ r ∈ Finset.range (e * l), (frobeniusEnd 1 (e * m) ^ r) w).coeff 1 = 0 ∨
      (∑ r ∈ Finset.range (e * l), (frobeniusEnd 1 (e * m) ^ r) w).coeff 1 = 1 :=
    eq_zero_or_one_of_sq_eq_self <| by
      simpa only [frobeniusEnd, coeff_one_mapGR4, gfFrobPow_apply, pow_one] using
        congrArg (coeff 1) hz_fix
  exact zmodFourRingHom_grPartialTrace_eq_of_coeffs_zero_or_one (e * l) (e * m) w h0 h1

/-- Helper for `Finset.sum_induction` on `{0, 1}`-valued sums in `GF2 n`. -/
lemma sum_eq_zero_or_one_of_mem {n : ℕ} (S : Finset ℕ) (f : ℕ → GF2 n)
    (hf : ∀ j ∈ S, f j = 0 ∨ f j = 1) :
    (∑ j ∈ S, f j) = 0 ∨ (∑ j ∈ S, f j) = 1 := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with ha0 | ha1 <;>
      rcases ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) with hs0 | hs1
    · rw [ha0, hs0, add_zero]; exact Or.inl rfl
    · rw [ha0, hs1, zero_add]; exact Or.inr rfl
    · rw [ha1, hs0, add_zero]; exact Or.inr rfl
    · rw [ha1, hs1, CharTwo.add_self_eq_zero]; exact Or.inl rfl

/-- `2 * P(x)` depends only on `u = modTwo (e * m) x` via finite-field traces. -/
lemma two_mul_quadFormP_eq (e m : ℕ) (x : GR4 (e * m)) :
    (2 : ZMod 4) * quadFormP e m x =
      if Even m then
        let l := m / 2
        twoMulOfGF2
          ((∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) ((modTwo (e * m) x) ^ (2 ^ (e * j) + 1))) +
            gfPartialTrace (e * l) (e * m) ((modTwo (e * m) x) ^ (2 ^ (e * l) + 1)))
      else
        let l := m / 2
        twoMulOfGF2
          (∑ j ∈ Finset.Icc 1 l, gfAbsTrace (e * m) ((modTwo (e * m) x) ^ (2 ^ (e * j) + 1))) := by
  classical
  by_cases hm : Even m
  · simp only [quadFormP, hm, ↓reduceIte, mul_add, two_mul_sum_grAbsTrace, two_mul_grPartialTrace,
      map_pow]
    rw [← twoMulOfGF2_add (sum_gfAbsTrace_eq_zero_or_one _ _)
      (gfPartialTrace_eq_zero_or_one_of_fixed (pow_half_fixed_of_even hm _))]
  · simp only [quadFormP, hm, ↓reduceIte, two_mul_sum_grAbsTrace, map_pow]

/-- `2 * P(x * y)` depends on `x` only through its Teichmüller part `teichmullerTwo (modTwo x)`. -/
lemma two_mul_quadFormP_mul_eq (e m : ℕ) (x y : GR4 (e * m)) :
    (2 : ZMod 4) * quadFormP e m (x * y) =
      (2 : ZMod 4) * quadFormP e m (teichmullerTwo (modTwo (e * m) x) * y) := by
  rw [two_mul_quadFormP_eq, two_mul_quadFormP_eq, map_mul, map_mul, modTwo_teichmullerTwo]

/-- **Identity (2) of Section 3**: for any `x, y ∈ GR(4, e * m)`,
`2 P(x) + 2 P(y) + 2 P(x + y) = 2 Tr_1^n [y (x + Tr_e^n(x))]` in `ZMod 4`. -/
theorem two_mul_quadFormP_add (e m : ℕ) (x y : GR4 (e * m)) :
    (2 : ZMod 4) * quadFormP e m x + (2 : ZMod 4) * quadFormP e m y +
      (2 : ZMod 4) * quadFormP e m (x + y) =
      (2 : ZMod 4) * grAbsTrace (e * m) (y * (x + grTrace e m x)) := by
  rcases Nat.eq_zero_or_pos (e * m) with h0 | hn
  · rcases Nat.mul_eq_zero.mp h0 with rfl | rfl <;>
      simp [quadFormP, grAbsTrace, grPartialTrace, grTrace]
  let u := modTwo (e * m) x
  let v := modTwo (e * m) y
  have h2 : ∀ z : GF2 (e * m), z + z = 0 := CharTwo.add_self_eq_zero
  have hpol : ∀ k : ℕ, (u + v) ^ (2 ^ k + 1) + u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1) =
      u ^ (2 ^ k) * v + v ^ (2 ^ k) * u := fun k ↦ by
    rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_char_pow u v 2 k]
    calc
      (u ^ 2 ^ k + v ^ 2 ^ k) * (u + v) + u ^ 2 ^ k * u + v ^ 2 ^ k * v
        = (u ^ 2 ^ k * u + u ^ 2 ^ k * u) + (v ^ 2 ^ k * v + v ^ 2 ^ k * v) +
            (u ^ 2 ^ k * v + v ^ 2 ^ k * u) := by ring
      _ = u ^ 2 ^ k * v + v ^ 2 ^ k * u := by rw [h2, h2, zero_add, zero_add]
  have hsym : ∀ j ≤ m, gfAbsTrace (e * m) (u ^ (2 ^ (e * j)) * v + v ^ (2 ^ (e * j)) * u) =
      gfAbsTrace (e * m) (v * (u ^ (2 ^ (e * j)) + u ^ (2 ^ (e * (m - j))))) := fun j hj ↦ by
    rw [gfAbsTrace_add, mul_add, gfAbsTrace_add]; congr 1
    · ring_nf
    · rw [← gfAbsTrace_pow_two_pow (e * m) (e * (m - j)), mul_pow, ← pow_mul, ← pow_add,
        ← mul_add, Nat.add_sub_of_le hj, gf2_pow_two_pow hn.ne' v]
  have hsum_range : u + gfTrace e m u = ∑ r ∈ Finset.Ico 1 m, u ^ (2 ^ (e * r)) := by
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [gfTrace_def, Finset.sum_range_succ', mul_zero, pow_zero, pow_one, add_comm _ u,
      ← add_assoc, h2, zero_add]
    exact Finset.sum_nbij' (· + 1) (· - 1) (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 k,
      Nat.add_lt_add_right (Finset.mem_range.mp hk) 1⟩)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
      (fun k _ ↦ Nat.add_sub_cancel k 1)
      (fun r hr ↦ Nat.sub_add_cancel (Finset.mem_Ico.mp hr).1) (fun _ _ ↦ rfl)
  have h01 : ∀ {a b : GF2 (e * m)}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      a + b = 0 ∨ a + b = 1 := fun ha hb ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h2]
  rw [two_mul_quadFormP_eq, two_mul_quadFormP_eq, two_mul_quadFormP_eq, two_mul_grAbsTrace,
    map_add (modTwo (e * m)), map_mul, map_add, modTwo_grTrace e m x]
  dsimp only [u, v]
  rw [hsum_range, Finset.mul_sum]
  split_ifs with hm
  · set l := m / 2
    have h2l : 2 * l = m := Nat.two_mul_div_two_of_even hm
    have hico : (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) (u ^ (2 ^ (e * j) + 1))) +
        (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) (v ^ (2 ^ (e * j) + 1))) +
        (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) ((u + v) ^ (2 ^ (e * j) + 1))) =
        ∑ j ∈ Finset.Ico 1 l,
          gfAbsTrace (e * m) (v * (u ^ (2 ^ (e * j)) + u ^ (2 ^ (e * (m - j))))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← gfAbsTrace_add, ← gfAbsTrace_add, add_comm _ ((u + v) ^ _), ← add_assoc, hpol,
        hsym j (by have := Finset.mem_Ico.mp hj; omega)]
    have hmid : gfPartialTrace (e * l) (e * m) (u ^ (2 ^ (e * l) + 1)) +
        gfPartialTrace (e * l) (e * m) (v ^ (2 ^ (e * l) + 1)) +
        gfPartialTrace (e * l) (e * m) ((u + v) ^ (2 ^ (e * l) + 1)) =
        gfAbsTrace (e * m) (v * u ^ (2 ^ (e * l))) := by
      rw [← gfPartialTrace_add, ← gfPartialTrace_add, add_comm _ ((u + v) ^ _), ← add_assoc, hpol]
      have hexp : e * m = e * l + e * l := by rw [← h2l]; ring
      have hrot : (u ^ (2 ^ (e * l)) * v) ^ (2 ^ (e * l)) = v ^ (2 ^ (e * l)) * u := by
        rw [mul_pow, ← pow_mul, ← pow_add, ← hexp, gf2_pow_two_pow hn.ne' u, mul_comm u]
      rw [← hrot, gfPartialTrace_add, gfPartialTrace_def, gfPartialTrace_def, gfAbsTrace_eq_sum]
      have hsplit := Finset.sum_range_add (fun r ↦ (v * u ^ (2 ^ (e * l))) ^ (2 ^ r))
        (e * l) (e * l)
      rw [← hexp] at hsplit; rw [hsplit]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (u ^ 2 ^ (e * l)) v])
        (Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, ← pow_add, add_comm, mul_comm _ v])
    have hev01 : ∀ z : GR4 (e * m),
        (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) ((modTwo (e * m) z) ^ (2 ^ (e * j) + 1))) +
          gfPartialTrace (e * l) (e * m) ((modTwo (e * m) z) ^ (2 ^ (e * l) + 1)) = 0 ∨
        (∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) ((modTwo (e * m) z) ^ (2 ^ (e * j) + 1))) +
          gfPartialTrace (e * l) (e * m) ((modTwo (e * m) z) ^ (2 ^ (e * l) + 1)) = 1 :=
      fun z ↦ h01 (sum_gfAbsTrace_eq_zero_or_one (Finset.Ico 1 l)
        fun j ↦ (modTwo (e * m) z) ^ (2 ^ (e * j) + 1))
        (gfPartialTrace_eq_zero_or_one_of_fixed (pow_half_fixed_of_even hm (modTwo (e * m) z)))
    have hev_xy :
        (∑ j ∈ Finset.Ico 1 l,
            gfAbsTrace (e * m) ((modTwo (e * m) x + modTwo (e * m) y) ^ (2 ^ (e * j) + 1))) +
          gfPartialTrace (e * l) (e * m)
            ((modTwo (e * m) x + modTwo (e * m) y) ^ (2 ^ (e * l) + 1)) = 0 ∨
        (∑ j ∈ Finset.Ico 1 l,
            gfAbsTrace (e * m) ((modTwo (e * m) x + modTwo (e * m) y) ^ (2 ^ (e * j) + 1))) +
          gfPartialTrace (e * l) (e * m)
            ((modTwo (e * m) x + modTwo (e * m) y) ^ (2 ^ (e * l) + 1)) = 1 := by
      simpa only [map_add] using hev01 (x + y)
    rw [← twoMulOfGF2_add (hev01 x) (hev01 y),
      ← twoMulOfGF2_add (h01 (hev01 x) (hev01 y)) hev_xy]
    congr 1
    rw [show ((∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) (u ^ (2 ^ (e * j) + 1))) +
        gfPartialTrace (e * l) (e * m) (u ^ (2 ^ (e * l) + 1))) +
        ((∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) (v ^ (2 ^ (e * j) + 1))) +
        gfPartialTrace (e * l) (e * m) (v ^ (2 ^ (e * l) + 1))) +
        ((∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) ((u + v) ^ (2 ^ (e * j) + 1))) +
        gfPartialTrace (e * l) (e * m) ((u + v) ^ (2 ^ (e * l) + 1))) =
        (∑ j ∈ Finset.Ico 1 l,
          gfAbsTrace (e * m) (v * (u ^ (2 ^ (e * j)) + u ^ (2 ^ (e * (m - j)))))) +
        gfAbsTrace (e * m) (v * u ^ (2 ^ (e * l))) by rw [← hico, ← hmid]; ring,
      gfAbsTrace_sum]
    simp_rw [mul_add, gfAbsTrace_add, Finset.sum_add_distrib]
    have hl : 0 < l := by
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hn
      omega
    have hunion : Finset.Ico 1 m = (Finset.Ico 1 l ∪ {l}) ∪ Finset.Ioo l m := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp at h1 h2; omega),
      Finset.sum_union (by simp), Finset.sum_singleton]
    have hmirror : ∑ r ∈ Finset.Ioo l m, gfAbsTrace (e * m) (v * u ^ (2 ^ (e * r))) =
        ∑ j ∈ Finset.Ico 1 l, gfAbsTrace (e * m) (v * u ^ (2 ^ (e * (m - j)))) :=
      Finset.sum_nbij' (m - ·) (m - ·)
        (fun r hr ↦ by simp only [Finset.mem_Ioo, Finset.mem_Ico] at hr ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Ioo] at hj ⊢; omega)
        (fun r hr ↦ by simp only [Finset.mem_Ioo] at hr; omega)
        (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
        (fun r hr ↦ by simp only [Finset.mem_Ioo] at hr; rw [show m - (m - r) = r by omega])
    rw [hmirror]; ring
  · set l := m / 2
    have hm_odd : m = 2 * l + 1 := by have hmod := Nat.not_even_iff.mp hm; omega
    rw [← twoMulOfGF2_add (sum_gfAbsTrace_eq_zero_or_one _ _)
        (sum_gfAbsTrace_eq_zero_or_one _ _),
      ← twoMulOfGF2_add
        (h01 (sum_gfAbsTrace_eq_zero_or_one _ _) (sum_gfAbsTrace_eq_zero_or_one _ _))
        (sum_gfAbsTrace_eq_zero_or_one _ _)]
    congr 1
    have h1 : (∑ j ∈ Finset.Icc 1 l, gfAbsTrace (e * m) (u ^ (2 ^ (e * j) + 1))) +
        (∑ j ∈ Finset.Icc 1 l, gfAbsTrace (e * m) (v ^ (2 ^ (e * j) + 1))) +
        (∑ j ∈ Finset.Icc 1 l, gfAbsTrace (e * m) ((u + v) ^ (2 ^ (e * j) + 1))) =
        ∑ j ∈ Finset.Icc 1 l,
          gfAbsTrace (e * m) (v * (u ^ (2 ^ (e * j)) + u ^ (2 ^ (e * (m - j))))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← gfAbsTrace_add, ← gfAbsTrace_add, add_comm _ ((u + v) ^ _), ← add_assoc, hpol,
        hsym j (by have := Finset.mem_Icc.mp hj; omega)]
    rw [h1, gfAbsTrace_sum]; simp_rw [mul_add, gfAbsTrace_add, Finset.sum_add_distrib]
    have hunion : Finset.Ico 1 m = Finset.Icc 1 l ∪ Finset.Ioc l (2 * l) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by simp at h1 h2; omega)]
    congr 1
    exact Finset.sum_nbij' (m - ·) (m - ·)
      (fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at hr ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢; omega)
      (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; omega)
      (fun j hj ↦ by simp only [Finset.mem_Ioc] at hj; omega)
      (fun _ _ ↦ rfl)

lemma two_mul_quadFormP_teichmullerTwo_add {e m : ℕ} (c y z : GF2 (e * m)) :
    (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo (y + z)) -
        (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo y) =
      (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace (e * m) (y * (c * (c * z + gfTrace e m (c * z))))) := by
  have hp_eq : (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo (y + z)) =
      (2 : ZMod 4) * quadFormP e m
        (teichmullerTwo c * teichmullerTwo y + teichmullerTwo c * teichmullerTwo z) := by
    rw [two_mul_quadFormP_eq, two_mul_quadFormP_eq,
      show modTwo (e * m) (teichmullerTwo c * teichmullerTwo (y + z)) =
        modTwo (e * m) (teichmullerTwo c * teichmullerTwo y + teichmullerTwo c * teichmullerTwo z)
        by simp only [map_mul, map_add, modTwo_teichmullerTwo]; ring]
  have hp_add := two_mul_quadFormP_add e m
    (teichmullerTwo c * teichmullerTwo y) (teichmullerTwo c * teichmullerTwo z)
  have htr : (2 : ZMod 4) * grAbsTrace (e * m) (teichmullerTwo c * teichmullerTwo z *
        (teichmullerTwo c * teichmullerTwo y + grTrace e m (teichmullerTwo c * teichmullerTwo y))) =
      twoMulOfGF2 (gfAbsTrace (e * m) (y * (c * (c * z + gfTrace e m (c * z))))) := by
    rw [two_mul_grAbsTrace]; congr 1
    simp only [map_mul, map_add, modTwo_teichmullerTwo, modTwo_grTrace]
    rw [mul_add, gfAbsTrace_add, gfAbsTrace_mul_gfTrace_symm,
      show gfAbsTrace (e * m) (y * (c * (c * z + gfTrace e m (c * z)))) =
        gfAbsTrace (e * m) (y * (c * (c * z))) + gfAbsTrace (e * m) (y * (c * gfTrace e m (c * z)))
        by rw [← gfAbsTrace_add]; congr 1; ring]
    congr 1 <;> congr 1 <;> ring
  have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  rw [hp_eq]
  calc
    (2 : ZMod 4) * quadFormP e m
        (teichmullerTwo c * teichmullerTwo y + teichmullerTwo c * teichmullerTwo z) -
      (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo y)
      = ((2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo y) +
          (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo z) +
          (2 : ZMod 4) * quadFormP e m
            (teichmullerTwo c * teichmullerTwo y + teichmullerTwo c * teichmullerTwo z)) +
        (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo z) -
        (4 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo y) -
        (4 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo z) := by ring
    _ = (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo z) +
          twoMulOfGF2 (gfAbsTrace (e * m) (y * (c * (c * z + gfTrace e m (c * z))))) := by
      rw [hp_add, hfour, hfour, sub_zero, sub_zero, add_comm, htr]

end FrobeniusAndTrace

end

end Papers.arxiv_1101_3398
