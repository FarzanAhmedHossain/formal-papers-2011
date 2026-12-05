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

public import Papers.arxiv_1101_3398.FamilyL
public import Papers.arxiv_1101_3398.FamilyW

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Content

/-!
# Periodic LFSR Linear Span over `ℤ₄`, Hensel Lifts, and Cyclotomic Trace Polynomials

This module establishes the periodic linear feedback shift register (LFSR) and minimal-polynomial
machinery over `ZMod 4` and `GF(2^n)` for Section 2.3, Theorem 2, and Theorem 5 of Wenping Ma
(`arXiv:1101.3398v1`):

- `IsCharacteristicPoly s f` and `linearSpan s`: periodic LFSR characteristic polynomials over
  `ZMod 4` and the minimum monic characteristic polynomial degree `LS(s)`.
- `modTwoZ4`, `twoMulOfZ2`, `polyMod2`, `polyLift2`, and `IsCharacteristicPolyGF2`:
  mod-`2` reduction between `ZMod 4`-sequences `2 * u(t)` and characteristic polynomials over
  `ZMod 2`.
- `exists_henselLift_factor_X_pow_sub_one` and `isCharacteristicPoly_grAbsTrace_hensel`:
  constructive Hensel lift of `minpoly (ZMod 2) α` to a monic factor of `X ^ (2 ^ n - 1) - 1`
  over `ZMod 4` annihilating `β ∈ GR(4, n)` and `Tr_1^n(c * β ^ t)`.
- `prod_minpoly_dvd_of_isCharacteristicPolyGF2`, `natDegree_minpoly_pow_one_add_two_pow`, and
  `minpoly_pow_one_add_two_pow_ne`: linear independence of distinct `2`-cyclotomic trace spaces
  and exact degrees `n` (for `1 + 2^k`, `2k < n`) and `e * l` (for `1 + 2^{el}`, `n = 2el`).
- `familyLTopSeq_linearSpan` (**Theorem 2 (2)**): `LS(s_{2^{ρ n} + 1}) = n`.

## Main declarations

- `Papers.arxiv_1101_3398.IsCharacteristicPoly`, `Papers.arxiv_1101_3398.linearSpan`,
  `Papers.arxiv_1101_3398.linearSpan_def`.
- `Papers.arxiv_1101_3398.modTwoZ4`, `Papers.arxiv_1101_3398.twoMulOfZ2`,
  `Papers.arxiv_1101_3398.polyMod2`, `Papers.arxiv_1101_3398.polyLift2`,
  `Papers.arxiv_1101_3398.IsCharacteristicPolyGF2`.
- `Papers.arxiv_1101_3398.isCharacteristicPoly_grAbsTrace_hensel`.
- `Papers.arxiv_1101_3398.gfPartialTraceZ2`, `Papers.arxiv_1101_3398.gfAbsTraceZ2`,
  `Papers.arxiv_1101_3398.prod_minpoly_dvd_of_isCharacteristicPolyGF2`,
  `Papers.arxiv_1101_3398.natDegree_minpoly_pow_one_add_two_pow`,
  `Papers.arxiv_1101_3398.minpoly_pow_one_add_two_pow_ne`.
- `Papers.arxiv_1101_3398.familyLTopSeq_linearSpan`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.3 (`Linear Span`): `IsCharacteristicPoly`, `linearSpan`, and cyclotomic trace
    minimal-polynomial degrees.
  - Section 3.2, Theorem 2 `(2)`: `familyLTopSeq_linearSpan`.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

/-- A polynomial `f : Polynomial (ZMod 4)` is a characteristic polynomial of a periodic
quadriphase sequence `s : ZMod L → ZMod 4` if `∑_{k=0}^{deg f} f_k s(t + k) = 0` for all `t`. -/
def IsCharacteristicPoly {L : ℕ} (s : QuadriphaseSeq L) (f : Polynomial (ZMod 4)) : Prop :=
  ∀ t : ZMod L,
    ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * s (t + (k : ZMod L)) = 0

lemma isCharacteristicPoly_def {L : ℕ} (s : QuadriphaseSeq L) (f : Polynomial (ZMod 4)) :
    IsCharacteristicPoly s f ↔
      ∀ t : ZMod L,
        ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * s (t + (k : ZMod L)) = 0 :=
  Iff.rfl

/-- The periodic LFSR linear span `LS(s)` of `s : ZMod L → ZMod 4`: the minimum degree of a
monic characteristic polynomial in `(ZMod 4)[X]` generating `s` (Section 2.2). -/
noncomputable def linearSpan {L : ℕ} (s : QuadriphaseSeq L) : ℕ :=
  sInf {d : ℕ | ∃ f : Polynomial (ZMod 4), f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f}

lemma linearSpan_def {L : ℕ} (s : QuadriphaseSeq L) :
    linearSpan s =
      sInf {d : ℕ | ∃ f : Polynomial (ZMod 4),
        f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f} := by
  unfold linearSpan; rfl

section LFSRBasics

private lemma zmod4_nontrivial : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)

private lemma natDegree_X_pow_sub_one_zmod4 {L : ℕ} (hL : 1 ≤ L) :
    (Polynomial.X ^ L - (1 : Polynomial (ZMod 4))).natDegree = L := by
  have : Nontrivial (ZMod 4) := zmod4_nontrivial
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow L
  · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega

lemma isCharacteristicPoly_X_pow_sub_one {L : ℕ} (hL : 1 ≤ L) (s : QuadriphaseSeq L) :
    IsCharacteristicPoly s (Polynomial.X ^ L - 1) := by
  intro t
  have hdeg : (Polynomial.X ^ L - (1 : Polynomial (ZMod 4))).natDegree = L :=
    natDegree_X_pow_sub_one_zmod4 hL
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
    Nat.cast_zero, add_zero, ZMod.natCast_self]
  have hmid : ∑ k ∈ Finset.range L',
      ((if k + 1 = L' + 1 then (1 : ZMod 4) else 0) - if k + 1 = 0 then 1 else 0) *
        s (t + ((k + 1 : ℕ) : ZMod (L' + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero, zero_mul]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hmid]
  ring

lemma linearSpan_le_period {L : ℕ} (hL : 1 ≤ L) (s : QuadriphaseSeq L) :
    linearSpan s ≤ L := by
  refine Nat.sInf_le ⟨Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_,
    isCharacteristicPoly_X_pow_sub_one hL s⟩
  exact natDegree_X_pow_sub_one_zmod4 hL

lemma linearSpan_le_of_monic {L : ℕ} {s : QuadriphaseSeq L} {f : Polynomial (ZMod 4)}
    (hf : f.Monic) (hchar : IsCharacteristicPoly s f) :
    linearSpan s ≤ f.natDegree :=
  Nat.sInf_le ⟨f, hf, rfl, hchar⟩

lemma le_linearSpan {L : ℕ} {s : QuadriphaseSeq L} {b : ℕ}
    (hne : {d : ℕ | ∃ f : Polynomial (ZMod 4),
      f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f}.Nonempty)
    (hb : ∀ d, (∃ f : Polynomial (ZMod 4),
      f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f) → b ≤ d) :
    b ≤ linearSpan s :=
  le_csInf hne hb

lemma isCharacteristicPoly_add {L : ℕ} {s₁ s₂ : QuadriphaseSeq L} {f : Polynomial (ZMod 4)}
    (h₁ : IsCharacteristicPoly s₁ f) (h₂ : IsCharacteristicPoly s₂ f) :
    IsCharacteristicPoly (fun t ↦ s₁ t + s₂ t) f := by
  intro t
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h₁ t, h₂ t, add_zero]

lemma isCharacteristicPoly_two_mul {L : ℕ} {s : QuadriphaseSeq L} {f : Polynomial (ZMod 4)}
    (hchar : IsCharacteristicPoly s f) :
    IsCharacteristicPoly (fun t ↦ (2 : ZMod 4) * s t) f := by
  intro t
  have h := congrArg ((2 : ZMod 4) * ·) (hchar t)
  rw [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma isCharacteristicPoly_poly_add {L : ℕ} {s : QuadriphaseSeq L}
    {p q : Polynomial (ZMod 4)} (hp : IsCharacteristicPoly s p) (hq : IsCharacteristicPoly s q) :
    IsCharacteristicPoly s (p + q) := by
  intro t
  have hdeg : (p + q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_add_le p q
  have hsum_eq : ∀ (h : Polynomial (ZMod 4)) (M : ℕ), h.natDegree ≤ M →
      (∑ k ∈ Finset.range (h.natDegree + 1), h.coeff k * s (t + (k : ZMod L))) =
      ∑ k ∈ Finset.range (M + 1), h.coeff k * s (t + (k : ZMod L)) := by
    intro h M hM
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range] at hk_not
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsum_eq (p + q) (max p.natDegree q.natDegree) hdeg]
  simp_rw [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  rw [← hsum_eq p (max p.natDegree q.natDegree) (le_max_left _ _),
    ← hsum_eq q (max p.natDegree q.natDegree) (le_max_right _ _), hp t, hq t, add_zero]

private lemma isCharacteristicPoly_C_mul_X_pow_mul {L : ℕ} {s : QuadriphaseSeq L}
    (m : ℕ) (a : ZMod 4) {g : Polynomial (ZMod 4)} (hg : IsCharacteristicPoly s g) :
    IsCharacteristicPoly s (Polynomial.C a * Polynomial.X ^ m * g) := by
  intro t
  have hdeg : (Polynomial.C a * Polynomial.X ^ m * g).natDegree ≤ m + g.natDegree := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C a * Polynomial.X ^ m).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le a _).trans (Polynomial.natDegree_X_pow_le m)
    omega
  have hrew :
      (∑ k ∈ Finset.range ((Polynomial.C a * Polynomial.X ^ m * g).natDegree + 1),
        (Polynomial.C a * Polynomial.X ^ m * g).coeff k * s (t + (k : ZMod L))) =
      ∑ k ∈ Finset.range (m + g.natDegree + 1),
        (Polynomial.C a * Polynomial.X ^ m * g).coeff k * s (t + (k : ZMod L)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range] at hk_not
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hrew, show m + g.natDegree + 1 = m + (g.natDegree + 1) by omega]
  let term : ℕ → ZMod 4 :=
    fun k ↦ (Polynomial.C a * Polynomial.X ^ m * g).coeff k * s (t + (k : ZMod L))
  change ∑ k ∈ Finset.range (m + (g.natDegree + 1)), term k = 0
  rw [Finset.sum_range_add (f := term)]
  dsimp only [term]
  have hlow : ∑ k ∈ Finset.range m,
      (Polynomial.C a * Polynomial.X ^ m * g).coeff k * s (t + (k : ZMod L)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega), mul_zero, zero_mul]
  rw [hlow, zero_add]
  have hhigh :
      (∑ k ∈ Finset.range (g.natDegree + 1),
        (Polynomial.C a * Polynomial.X ^ m * g).coeff (m + k) * s (t + ((m + k : ℕ) : ZMod L))) =
      a * ∑ k ∈ Finset.range (g.natDegree + 1),
        g.coeff k * s ((t + (m : ZMod L)) + (k : ZMod L)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, add_comm m k, Polynomial.coeff_X_pow_mul,
      Nat.cast_add, add_comm (k : ZMod L), ← add_assoc]
    ring
  rw [hhigh, hg (t + (m : ZMod L)), mul_zero]

lemma isCharacteristicPoly_mul_left {L : ℕ} {s : QuadriphaseSeq L}
    (f : Polynomial (ZMod 4)) {g : Polynomial (ZMod 4)} (hg : IsCharacteristicPoly s g) :
    IsCharacteristicPoly s (f * g) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_mul]
    exact isCharacteristicPoly_poly_add ihp ihq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact isCharacteristicPoly_C_mul_X_pow_mul m a hg

lemma linearSpan_two_mul_le {L : ℕ} (hL : 1 ≤ L) (s : QuadriphaseSeq L) :
    linearSpan (fun t ↦ (2 : ZMod 4) * s t) ≤ linearSpan s := by
  have hne : {d : ℕ | ∃ f : Polynomial (ZMod 4), f.Monic ∧ f.natDegree = d ∧
      IsCharacteristicPoly s f}.Nonempty :=
    ⟨L, Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_C 1 (by omega),
      natDegree_X_pow_sub_one_zmod4 hL, isCharacteristicPoly_X_pow_sub_one hL s⟩
  obtain ⟨f, hf, hdeg, hchar⟩ := Nat.sInf_mem hne
  change linearSpan (fun t ↦ (2 : ZMod 4) * s t) ≤ sInf _
  rw [← hdeg]
  exact linearSpan_le_of_monic hf (isCharacteristicPoly_two_mul hchar)

end LFSRBasics

section ModTwoBridge

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ S, P i).coeff k = ∑ i ∈ S, (P i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Canonical ring homomorphism `ZMod 4 →+* ZMod 2` reducing modulo `2`. -/
def modTwoZ4 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- Lift `a : ZMod 2` to `{0, 1} ⊆ ZMod 4`. -/
def liftZ2 (a : ZMod 2) : ZMod 4 := (a.val : ZMod 4)

/-- Embed `a : ZMod 2` into `{0, 2} ⊆ ZMod 4` via `a ↦ 2 * a.val`. -/
def twoMulOfZ2 (a : ZMod 2) : ZMod 4 := 2 * (a.val : ZMod 4)

@[simp]
lemma modTwoZ4_liftZ2 (a : ZMod 2) : modTwoZ4 (liftZ2 a) = a := by
  revert a; decide

@[simp]
lemma liftZ2_zero : liftZ2 0 = 0 := by decide

@[simp]
lemma twoMulOfZ2_zero : twoMulOfZ2 0 = 0 := by decide

@[simp]
lemma twoMulOfZ2_one : twoMulOfZ2 1 = 2 := by decide

lemma twoMulOfZ2_add (a b : ZMod 2) :
    twoMulOfZ2 (a + b) = twoMulOfZ2 a + twoMulOfZ2 b := by
  revert a b; decide

private lemma twoMulOfZ2_sub (a b : ZMod 2) :
    twoMulOfZ2 (a - b) = twoMulOfZ2 a - twoMulOfZ2 b := by
  revert a b; decide

lemma twoMulOfZ2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    twoMulOfZ2 (∑ i ∈ s, f i) = ∑ i ∈ s, twoMulOfZ2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, twoMulOfZ2_add, ih, Finset.sum_insert ha]

lemma mul_twoMulOfZ2 (c : ZMod 4) (b : ZMod 2) :
    c * twoMulOfZ2 b = twoMulOfZ2 (modTwoZ4 c * b) := by
  revert c b; decide

lemma twoMulOfZ2_eq_zero_iff (a : ZMod 2) : twoMulOfZ2 a = 0 ↔ a = 0 := by
  revert a; decide

/-- Reduction modulo `2` on polynomials `(ZMod 4)[X] →+* (ZMod 2)[X]`. -/
noncomputable def polyMod2 : Polynomial (ZMod 4) →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom modTwoZ4

/-- Coefficient-wise lift `(ZMod 2)[X] → (ZMod 4)[X]`. -/
noncomputable def polyLift2 (p : Polynomial (ZMod 2)) : Polynomial (ZMod 4) :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (liftZ2 (p.coeff k)) * Polynomial.X ^ k

lemma coeff_polyMod2 (f : Polynomial (ZMod 4)) (k : ℕ) :
    (polyMod2 f).coeff k = modTwoZ4 (f.coeff k) := by
  rw [polyMod2, Polynomial.coe_mapRingHom, Polynomial.coeff_map]

lemma eq_two_mul_liftZ2_of_modTwoZ4_eq_zero {a : ZMod 4} (ha : modTwoZ4 a = 0) :
    a = 2 * liftZ2 (if a.val = 2 then 1 else 0) := by
  revert a; decide

lemma coeff_polyLift2 (p : Polynomial (ZMod 2)) (k : ℕ) :
    (polyLift2 p).coeff k = liftZ2 (p.coeff k) := by
  dsimp only [polyLift2]
  rw [poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), liftZ2_zero]
    · intro j hj; rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]

lemma polyMod2_monic {f : Polynomial (ZMod 4)} (hf : f.Monic) :
    (polyMod2 f).Monic :=
  hf.map modTwoZ4

lemma natDegree_polyMod2_le (f : Polynomial (ZMod 4)) :
    (polyMod2 f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_map_le

lemma natDegree_polyMod2_of_monic {f : Polynomial (ZMod 4)} (hf : f.Monic) :
    (polyMod2 f).natDegree = f.natDegree :=
  hf.natDegree_map modTwoZ4

@[simp]
lemma polyMod2_polyLift2 (p : Polynomial (ZMod 2)) :
    polyMod2 (polyLift2 p) = p := by
  ext n
  rw [polyMod2, Polynomial.coe_mapRingHom, Polynomial.coeff_map, coeff_polyLift2, modTwoZ4_liftZ2]

lemma natDegree_polyLift2 (p : Polynomial (ZMod 2)) :
    (polyLift2 p).natDegree = p.natDegree := by
  have : Nontrivial (ZMod 4) := zmod4_nontrivial
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : polyLift2 0 = 0 := by ext k; rw [coeff_polyLift2]; simp
    simp [h0]
  · refine le_antisymm ?_ ?_
    · dsimp only [polyLift2]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
      rw [Finset.mem_range] at hk
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_polyLift2, ← Polynomial.leadingCoeff]
      have hlc : p.leadingCoeff = 1 := by
        have h01 : p.leadingCoeff = 0 ∨ p.leadingCoeff = 1 := by
          generalize p.leadingCoeff = a; revert a; decide
        exact h01.resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      rw [hlc]
      decide

lemma polyLift2_monic {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    (polyLift2 p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyLift2, coeff_polyLift2,
    ← Polynomial.leadingCoeff, hp.leadingCoeff]
  decide

/-- A polynomial `p : Polynomial (ZMod 2)` is a characteristic polynomial of `u : ZMod L → ZMod 2`.
-/
@[expose]
def IsCharacteristicPolyGF2 {L : ℕ} (u : ZMod L → ZMod 2) (p : Polynomial (ZMod 2)) : Prop :=
  ∀ t : ZMod L,
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * u (t + (k : ZMod L)) = 0

lemma isCharacteristicPolyGF2_def {L : ℕ} (u : ZMod L → ZMod 2) (p : Polynomial (ZMod 2)) :
    IsCharacteristicPolyGF2 u p ↔
      ∀ t : ZMod L,
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * u (t + (k : ZMod L)) = 0 :=
  Iff.rfl

lemma isCharacteristicPoly_twoMulOfZ2_iff {L : ℕ} (u : ZMod L → ZMod 2)
    (f : Polynomial (ZMod 4)) :
    IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (u t)) f ↔ IsCharacteristicPolyGF2 u (polyMod2 f) := by
  have hrew : ∀ t : ZMod L,
      (∑ k ∈ Finset.range ((polyMod2 f).natDegree + 1),
        (polyMod2 f).coeff k * u (t + (k : ZMod L))) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        (polyMod2 f).coeff k * u (t + (k : ZMod L)) := fun t ↦ by
    have hdeg : (polyMod2 f).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range] at hk_not
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hmul : ∀ t : ZMod L,
      twoMulOfZ2 (∑ k ∈ Finset.range (f.natDegree + 1),
        (polyMod2 f).coeff k * u (t + (k : ZMod L))) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        f.coeff k * twoMulOfZ2 (u (t + (k : ZMod L))) := fun t ↦ by
    rw [twoMulOfZ2_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [polyMod2, Polynomial.coe_mapRingHom, Polynomial.coeff_map, mul_twoMulOfZ2]
  constructor
  · intro hf t
    rw [hrew t, ← twoMulOfZ2_eq_zero_iff, hmul t]
    exact hf t
  · intro hp t
    rw [← hmul t, ← hrew t, hp t, twoMulOfZ2_zero]

lemma isCharacteristicPolyGF2_add {L : ℕ} {u₁ u₂ : ZMod L → ZMod 2}
    {p : Polynomial (ZMod 2)}
    (h₁ : IsCharacteristicPolyGF2 u₁ p) (h₂ : IsCharacteristicPolyGF2 u₂ p) :
    IsCharacteristicPolyGF2 (fun t ↦ u₁ t + u₂ t) p := by
  intro t
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h₁ t, h₂ t, add_zero]

lemma isCharacteristicPolyGF2_mul_left {L : ℕ} {u : ZMod L → ZMod 2}
    (p : Polynomial (ZMod 2)) {q : Polynomial (ZMod 2)} (hq : IsCharacteristicPolyGF2 u q) :
    IsCharacteristicPolyGF2 u (p * q) := by
  have hlift : IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (u t)) (polyLift2 p * polyLift2 q) := by
    apply isCharacteristicPoly_mul_left
    rw [isCharacteristicPoly_twoMulOfZ2_iff, polyMod2_polyLift2]
    exact hq
  rw [isCharacteristicPoly_twoMulOfZ2_iff, map_mul, polyMod2_polyLift2, polyMod2_polyLift2] at hlift
  exact hlift

lemma isCharacteristicPolyGF2_of_dvd {L : ℕ} {u : ZMod L → ZMod 2}
    {p q : Polynomial (ZMod 2)} (hdvd : p ∣ q) (hp : IsCharacteristicPolyGF2 u p) :
    IsCharacteristicPolyGF2 u q := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [mul_comm]
  exact isCharacteristicPolyGF2_mul_left r hp

end ModTwoBridge

section TraceAndCyclotomic

/-- Convert `gfPartialTrace d n x ∈ {0, 1}` in `GF(2^n)` to `ZMod 2`. -/
noncomputable def gfPartialTraceZ2 (d n : ℕ) (x : GF2 n) : ZMod 2 :=
  if gfPartialTrace d n x = 0 then 0 else 1

/-- Convert `gfAbsTrace n x ∈ {0, 1}` in `GF(2^n)` to `ZMod 2`. -/
noncomputable def gfAbsTraceZ2 (n : ℕ) (x : GF2 n) : ZMod 2 :=
  gfPartialTraceZ2 n n x

lemma gfAbsTraceZ2_def (n : ℕ) (x : GF2 n) :
    gfAbsTraceZ2 n x = gfPartialTraceZ2 n n x := by
  unfold gfAbsTraceZ2; rfl

lemma twoMulOfZ2_gfPartialTraceZ2 {d n : ℕ} {x : GF2 n}
    (hx : gfPartialTrace d n x = 0 ∨ gfPartialTrace d n x = 1) :
    twoMulOfZ2 (gfPartialTraceZ2 d n x) = twoMulOfGF2 (gfPartialTrace d n x) := by
  dsimp only [gfPartialTraceZ2]
  rcases hx with h0 | h1
  · simp [h0]
  · simp [h1, one_ne_zero]

lemma twoMulOfZ2_gfAbsTraceZ2 (n : ℕ) (x : GF2 n) :
    twoMulOfZ2 (gfAbsTraceZ2 n x) = twoMulOfGF2 (gfAbsTrace n x) :=
  twoMulOfZ2_gfPartialTraceZ2 (gfAbsTrace_eq_zero_or_one n x)

lemma gfPartialTraceZ2_zero (d n : ℕ) : gfPartialTraceZ2 d n 0 = 0 := by
  simp [gfPartialTraceZ2]

lemma gfPartialTraceZ2_add {d n : ℕ} {x y : GF2 n}
    (hx : gfPartialTrace d n x = 0 ∨ gfPartialTrace d n x = 1)
    (hy : gfPartialTrace d n y = 0 ∨ gfPartialTrace d n y = 1) :
    gfPartialTraceZ2 d n (x + y) = gfPartialTraceZ2 d n x + gfPartialTraceZ2 d n y := by
  have hxy : gfPartialTrace d n (x + y) = 0 ∨ gfPartialTrace d n (x + y) = 1 := by
    rw [gfPartialTrace_add]
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · left; rw [hx0, hy0, add_zero]
    · right; rw [hx0, hy1, zero_add]
    · right; rw [hx1, hy0, add_zero]
    · left; rw [hx1, hy1, CharTwo.add_self_eq_zero]
  apply sub_eq_zero.mp
  apply (twoMulOfZ2_eq_zero_iff _).mp
  rw [twoMulOfZ2_sub, twoMulOfZ2_add, twoMulOfZ2_gfPartialTraceZ2 hxy,
    twoMulOfZ2_gfPartialTraceZ2 hx, twoMulOfZ2_gfPartialTraceZ2 hy, gfPartialTrace_add,
    twoMulOfGF2_add hx hy, sub_self]

lemma gfPartialTraceZ2_smul (d n : ℕ) (a : ZMod 2) (x : GF2 n) :
    gfPartialTraceZ2 d n (algebraMap (ZMod 2) (GF2 n) a * x) = a * gfPartialTraceZ2 d n x := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  rcases ha with rfl | rfl
  · simp [gfPartialTraceZ2_zero]
  · simp

lemma gfPartialTrace_fixed_of_mem_adjoin {d n : ℕ} {y : GF2 n} (hy : y ^ (2 ^ d) = y)
    {z : GF2 n} (hz : z ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))) :
    z ^ (2 ^ d) = z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx, hy]
  | algebraMap r =>
    have h01 : r = 0 ∨ r = 1 := by revert r; decide
    rcases h01 with rfl | rfl <;> simp
  | add u v _ _ ihu ihv =>
    rw [add_pow_char_pow u v 2 d, ihu, ihv]
  | mul u v _ _ ihu ihv =>
    rw [mul_pow, ihu, ihv]

/-- Evaluation of a `(ZMod 2)[X]` polynomial on a cyclotomic trace sequence `tr_1^d(c * γ^t)`. -/
lemma sum_coeff_gfPartialTraceZ2_pow {d n L : ℕ} [NeZero L] {γ : GF2 n} (hγL : γ ^ L = 1)
    {c : GF2 n} (hfix : ∀ k : ℕ, (c * γ ^ k) ^ (2 ^ d) = c * γ ^ k)
    (p : Polynomial (ZMod 2)) (t : ZMod L) :
    (∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * gfPartialTraceZ2 d n (c * γ ^ (t + (k : ZMod L)).val)) =
      gfPartialTraceZ2 d n (c * γ ^ t.val * p.eval₂ (algebraMap (ZMod 2) (GF2 n)) γ) := by
  have hpow : ∀ k : ℕ, γ ^ (t + (k : ZMod L)).val = γ ^ t.val * γ ^ k := by
    intro k
    have hval : (t + (k : ZMod L)).val + L * ((t.val + k) / L) = t.val + k := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm, Nat.div_add_mod]
    calc
      γ ^ (t + (k : ZMod L)).val
        = γ ^ (t + (k : ZMod L)).val * (γ ^ L) ^ ((t.val + k) / L) := by
            rw [hγL, one_pow, mul_one]
      _ = γ ^ ((t + (k : ZMod L)).val + L * ((t.val + k) / L)) := by
            rw [← pow_mul, ← pow_add]
      _ = γ ^ (t.val + k) := by rw [hval]
      _ = γ ^ t.val * γ ^ k := pow_add _ _ _
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  induction (p.natDegree + 1) with
  | zero => simp [gfPartialTraceZ2_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, gfPartialTraceZ2_add, ← ih, hpow,
      ← mul_assoc c (γ ^ t.val) (γ ^ m),
      mul_left_comm (c * γ ^ t.val) (algebraMap (ZMod 2) (GF2 n) (p.coeff m)) (γ ^ m),
      gfPartialTraceZ2_smul]
    · exact gfPartialTrace_eq_zero_or_one_of_fixed
        (by
          have hsum_fix : ∀ N : ℕ,
              (∑ r ∈ Finset.range N,
                c * γ ^ t.val * (algebraMap (ZMod 2) (GF2 n) (p.coeff r) * γ ^ r)) ^ (2 ^ d) =
              ∑ r ∈ Finset.range N,
                c * γ ^ t.val * (algebraMap (ZMod 2) (GF2 n) (p.coeff r) * γ ^ r) := by
            intro N
            induction N with
            | zero => simp
            | succ N ihN =>
              rw [Finset.sum_range_succ, add_pow_char_pow _ _ 2 d, ihN]
              congr 1
              have h01 : p.coeff N = 0 ∨ p.coeff N = 1 := by
                generalize p.coeff N = a; revert a; decide
              rcases h01 with h0 | h1
              · simp [h0]
              · simp only [h1, map_one, one_mul]
                simpa only [mul_assoc, ← pow_add] using hfix (t.val + N)
          exact hsum_fix m)
    · have h01 : p.coeff m = 0 ∨ p.coeff m = 1 := by
        generalize p.coeff m = a; revert a; decide
      rcases h01 with h0 | h1
      · left; simp [h0]
      · simp only [h1, map_one, one_mul]
        exact gfPartialTrace_eq_zero_or_one_of_fixed
          (by simpa only [mul_assoc, ← pow_add] using hfix (t.val + m))

private lemma inv_mem_adjoin_of_ne_zero {n : ℕ} {y w : GF2 n}
    (hw : w ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))) (hw0 : w ≠ 0) :
    w⁻¹ ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n)) := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card K + 1) ↦ (⟨w ^ (k.1 + 1),
      Subalgebra.pow_mem K hw _⟩ : K)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  have hval : w ^ (a.1 + 1) = w ^ (b.1 + 1) := congrArg Subtype.val hab
  have hne' : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hne.symm hval.symm hne'.symm (by omega)
  have hpow1 : w ^ (b.1 - a.1) = 1 := by
    have hmul : w ^ (a.1 + 1) * w ^ (b.1 - a.1) = w ^ (a.1 + 1) * 1 := by
      rw [← pow_add, mul_one, show a.1 + 1 + (b.1 - a.1) = b.1 + 1 by omega, hval]
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) hmul
  have hinv : w⁻¹ = w ^ (b.1 - a.1 - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', show b.1 - a.1 - 1 + 1 = b.1 - a.1 by omega, hpow1]
  rw [hinv]
  exact Subalgebra.pow_mem K hw _

private lemma exists_gfPartialTrace_eq_one_of_adjoin {d n : ℕ} (hd : 1 ≤ d) {y : GF2 n}
    (hy_deg : (minpoly (ZMod 2) y).natDegree = d) :
    ∃ z₀ ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n)), gfPartialTrace d n z₀ = 1 := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  let basisMap : (Fin d → ZMod 2) → K := fun v ↦
    ⟨∑ i : Fin d, algebraMap (ZMod 2) (GF2 n) (v i) * y ^ i.1,
      Subalgebra.sum_mem K fun i _ ↦ Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K _)
        (Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)⟩
  have hinj : Function.Injective basisMap := by
    intro v₁ v₂ hEq
    have hval : (basisMap v₁).1 = (basisMap v₂).1 := congrArg Subtype.val hEq
    let Q : Polynomial (ZMod 2) := ∑ i : Fin d, Polynomial.C (v₁ i - v₂ i) * Polynomial.X ^ i.1
    have hQ_eval : Q.eval₂ (algebraMap (ZMod 2) (GF2 n)) y = 0 := by
      dsimp only [Q]
      rw [← Polynomial.coe_eval₂RingHom, map_sum]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hval
    have hQ_zero : Q = 0 := by
      by_contra hQ0
      have hdvd : minpoly (ZMod 2) y ∣ Q := minpoly.dvd (ZMod 2) y hQ_eval
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hQ0
      have hQ_deg : Q.natDegree < d := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hd, fun i _ ↦ ?_⟩
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_pow]
        exact i.2
      omega
    ext i
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i.1) hQ_zero
    simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simp only [↓reduceIte, mul_one] at hc; exact sub_eq_zero.mp hc
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
  have hcardK : 2 ^ d ≤ Fintype.card K := by
    have hle := Fintype.card_le_of_injective basisMap hinj
    simpa [Fintype.card_fun, ZMod.card] using hle
  by_contra hnone
  push Not at hnone
  let P : Polynomial (GF2 n) := ∑ r ∈ Finset.range d, Polynomial.X ^ (2 ^ r)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hc := congrArg (fun p : Polynomial (GF2 n) ↦ p.coeff 1) hP0
    simp only [P, poly_coeff_sum, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro r _ hr0
      have h1r : (1 : ℕ) ≠ 2 ^ r := Nat.ne_of_lt (Nat.one_lt_two_pow hr0)
      simp [h1r]
    · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
  have hsub : (Finset.univ.image (fun z : K ↦ z.1)).val ≤ P.roots := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun x hx ↦ ?_
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨z, _, rfl⟩ := hx
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp only [P]
    have hmap : (∑ r ∈ Finset.range d, (Polynomial.X ^ (2 ^ r) : Polynomial (GF2 n))).eval z.1 =
        ∑ r ∈ Finset.range d, z.1 ^ (2 ^ r) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by simp
    rw [hmap]
    have hfix_z := gfPartialTrace_eq_zero_or_one_of_fixed
      (gfPartialTrace_fixed_of_mem_adjoin
        (by
          have hpow_y : y ^ (2 ^ d) = y := by
            have hcard_eq : Fintype.card K = 2 ^ d := by
              refine le_antisymm ?_ hcardK
              let surjMap : (Fin d → ZMod 2) → K := basisMap
              have hsurj : Function.Surjective surjMap := by
                rintro ⟨w, hw⟩
                dsimp only [K] at hw
                rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
                obtain ⟨q, rfl⟩ := hw
                let r := q %ₘ minpoly (ZMod 2) y
                have hd_pos : 0 < d := by omega
                have hr_deg : r.natDegree < d := by
                  rw [← hy_deg]
                  exact Polynomial.natDegree_modByMonic_lt q
                    (minpoly.monic (Algebra.IsIntegral.isIntegral y))
                    (fun h1 ↦ by
                      have hpos := minpoly.natDegree_pos
                        (Algebra.IsIntegral.isIntegral (R := ZMod 2) y)
                      rw [h1, Polynomial.natDegree_one] at hpos
                      omega)
                have hr_eval : r.eval₂ (algebraMap (ZMod 2) (GF2 n)) y = Polynomial.aeval y q := by
                  have hdiv := Polynomial.modByMonic_add_div q (minpoly (ZMod 2) y)
                  have h1 := congrArg (Polynomial.aeval y) hdiv
                  rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
                  exact h1
                refine ⟨fun i ↦ r.coeff i.1, Subtype.ext ?_⟩
                dsimp only [surjMap, basisMap]
                change _ = Polynomial.aeval y q
                rw [← hr_eval,
                  Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) (GF2 n)) hr_deg y,
                  Finset.sum_fin_eq_sum_range]
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_range] at hk
                simp [hk]
              have hle2 := Fintype.card_le_of_surjective surjMap hsurj
              simpa [Fintype.card_fun, ZMod.card] using hle2
            by_cases hy0 : y = 0
            · subst hy0; simp [zero_pow (pow_ne_zero d (by decide : (2 : ℕ) ≠ 0))]
            · have hyK : y ∈ K := Algebra.self_mem_adjoin_singleton _ _
              have hyinvK : y⁻¹ ∈ K := inv_mem_adjoin_of_ne_zero hyK hy0
              let yu : Kˣ := ⟨⟨y, hyK⟩, ⟨y⁻¹, hyinvK⟩,
                Subtype.ext (mul_inv_cancel₀ hy0), Subtype.ext (inv_mul_cancel₀ hy0)⟩
              have hord_dvd : orderOf yu ∣ Fintype.card Kˣ := orderOf_dvd_card
              have hcard_u : Fintype.card Kˣ = 2 ^ d - 1 := by
                have hbij : Fintype.card Kˣ = Fintype.card {x : K // x ≠ 0} :=
                  Fintype.card_of_bijective
                    (f := fun u : Kˣ ↦ (⟨u.1, Units.ne_zero u⟩ : {x : K // x ≠ 0}))
                    ⟨fun a b hab ↦ Units.ext (congrArg Subtype.val hab),
                     fun ⟨⟨x, hxK⟩, hx0⟩ ↦
                       have hxne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
                       ⟨⟨⟨x, hxK⟩, ⟨x⁻¹, inv_mem_adjoin_of_ne_zero hxK hxne⟩,
                         Subtype.ext (mul_inv_cancel₀ hxne),
                         Subtype.ext (inv_mul_cancel₀ hxne)⟩, rfl⟩⟩
                rw [hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : K), hcard_eq]
              rw [hcard_u] at hord_dvd
              have hpow_u : yu ^ (2 ^ d - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
              have hpow_y1 : y ^ (2 ^ d - 1) = 1 :=
                congrArg (fun u : Kˣ ↦ (u.1 : GF2 n)) hpow_u
              have hsub1 : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
              rw [← hsub1, pow_succ, hpow_y1, one_mul]
          exact hpow_y) z.2)
    rcases hfix_z with h0 | h1
    · exact h0
    · exact absurd h1 (hnone z.1 z.2)
  have hcard_img : (Finset.univ.image (fun z : K ↦ z.1)).card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  have hle_roots := Multiset.card_le_card hsub
  rw [Finset.card_val, hcard_img] at hle_roots
  have hdegP : P.natDegree ≤ 2 ^ (d - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r hr ↦ ?_⟩
    rw [Finset.mem_range] at hr
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlt2 : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcard_roots := Polynomial.card_roots' P
  omega

/-- Linear independence of distinct `2`-cyclotomic trace spaces over `ZMod 2`:
if `x i : GF2 n` satisfy `(x i) ^ (2 ^ d i) = x i` with `(minpoly (ZMod 2) (x i)).natDegree = d i`,
have pairwise distinct minimal polynomials over `ZMod 2`, and `c i ∈ Algebra.adjoin (ZMod 2) {x i}`,
then any `p : Polynomial (ZMod 2)` annihilating `t ↦ ∑ i ∈ S, tr_1^{d_i}(c_i * x_i^t)` is
divisible by `∏ i ∈ S.filter (fun i ↦ c i ≠ 0), minpoly (ZMod 2) (x i)`. -/
lemma prod_minpoly_dvd_of_isCharacteristicPolyGF2 {n L : ℕ} [NeZero L]
    {ι : Type*} (S : Finset ι)
    (d : ι → ℕ) (x c : ι → GF2 n)
    (hd1 : ∀ i ∈ S, 1 ≤ d i)
    (hxL : ∀ i ∈ S, (x i) ^ L = 1)
    (hxd : ∀ i ∈ S, (x i) ^ (2 ^ d i) = x i)
    (hd_deg : ∀ i ∈ S, (minpoly (ZMod 2) (x i)).natDegree = d i)
    (hc_mem : ∀ i ∈ S, c i ∈ Algebra.adjoin (ZMod 2) ({x i} : Set (GF2 n)))
    (hdistinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → minpoly (ZMod 2) (x i) ≠ minpoly (ZMod 2) (x j))
    {p : Polynomial (ZMod 2)}
    (hp : IsCharacteristicPolyGF2
      (fun t : ZMod L ↦ ∑ i ∈ S, gfPartialTraceZ2 (d i) n (c i * (x i) ^ t.val)) p) :
    (∏ i ∈ S.filter (fun i ↦ c i ≠ 0), minpoly (ZMod 2) (x i)) ∣ p := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    refine (Irreducible.coprime_iff_not_dvd
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))).mpr fun hdvd ↦ ?_
    exact hdistinct i hi.1 j hj.1 hij
      (Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
        (minpoly.monic (Algebra.IsIntegral.isIntegral _))
        (associated_of_dvd_dvd hdvd (Irreducible.dvd_symm
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) hdvd)))
  · intro i₀ hi₀
    rw [Finset.mem_filter] at hi₀
    let M : Polynomial (ZMod 2) := ∏ i ∈ S.erase i₀, minpoly (ZMod 2) (x i)
    have hMp : IsCharacteristicPolyGF2
        (fun t : ZMod L ↦ ∑ i ∈ S, gfPartialTraceZ2 (d i) n (c i * (x i) ^ t.val)) (M * p) :=
      isCharacteristicPolyGF2_mul_left M hp
    have hfix : ∀ i ∈ S, ∀ k : ℕ, (c i * (x i) ^ k) ^ (2 ^ d i) = c i * (x i) ^ k :=
      fun i hi k ↦ gfPartialTrace_fixed_of_mem_adjoin (hxd i hi)
        (Subalgebra.mul_mem _ (hc_mem i hi)
          (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _))
    have hsingle : IsCharacteristicPolyGF2
        (fun t : ZMod L ↦ gfPartialTraceZ2 (d i₀) n (c i₀ * (x i₀) ^ t.val)) (M * p) := by
      intro t
      have h0 := hMp t
      have hother : ∀ i ∈ S, i ≠ i₀ →
          (∑ k ∈ Finset.range ((M * p).natDegree + 1),
            (M * p).coeff k * gfPartialTraceZ2 (d i) n (c i * (x i) ^ (t + (k : ZMod L)).val)) =
            0 := by
        intro i hi hne
        rw [sum_coeff_gfPartialTraceZ2_pow (hxL i hi) (hfix i hi) (M * p) t,
          Polynomial.eval₂_mul]
        have hM0 : M.eval₂ (algebraMap (ZMod 2) (GF2 n)) (x i) = 0 := by
          dsimp only [M]
          rw [← Polynomial.coe_eval₂RingHom, map_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (minpoly.aeval (ZMod 2) (x i))
        rw [hM0, zero_mul, mul_zero, gfPartialTraceZ2_zero]
      have hswap :
          (∑ k ∈ Finset.range ((M * p).natDegree + 1),
            (M * p).coeff k *
              ∑ i ∈ S, gfPartialTraceZ2 (d i) n (c i * (x i) ^ (t + (k : ZMod L)).val)) =
          ∑ i ∈ S, ∑ k ∈ Finset.range ((M * p).natDegree + 1),
            (M * p).coeff k * gfPartialTraceZ2 (d i) n (c i * (x i) ^ (t + (k : ZMod L)).val) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap, Finset.sum_eq_single i₀ hother (fun hnot ↦ absurd hi₀.1 hnot)] at h0
      exact h0
    let K := Algebra.adjoin (ZMod 2) ({x i₀} : Set (GF2 n))
    let w : GF2 n := c i₀ * (M * p).eval₂ (algebraMap (ZMod 2) (GF2 n)) (x i₀)
    have hwK : w ∈ K := Subalgebra.mul_mem K (hc_mem i₀ hi₀.1)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
    have hw_orth : ∀ z ∈ K, gfPartialTrace (d i₀) n (w * z) = 0 := by
      intro z hz
      dsimp only [K] at hz
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
      obtain ⟨q, rfl⟩ := hz
      change gfPartialTrace (d i₀) n (w * Polynomial.aeval (x i₀) q) = 0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      have htr_sum : ∀ (T : Finset ℕ) (g : ℕ → GF2 n),
          gfPartialTrace (d i₀) n (∑ k ∈ T, g k) = ∑ k ∈ T, gfPartialTrace (d i₀) n (g k) := by
        intro T g
        refine Finset.induction_on T ?_ ?_
        · simp
        · intro a T ha ih
          rw [Finset.sum_insert ha, gfPartialTrace_add, ih, Finset.sum_insert ha]
      rw [htr_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h01 : q.coeff k = 0 ∨ q.coeff k = 1 := by generalize q.coeff k = a; revert a; decide
      rcases h01 with h0 | h1
      · simp [h0]
      · simp only [h1, map_one, one_mul]
        have hpow_mod : (x i₀) ^ k = (x i₀) ^ ((k : ZMod L).val) := by
          have hval : ((k : ZMod L).val) + L * (k / L) = k := by
            rw [ZMod.val_natCast, add_comm, Nat.div_add_mod]
          calc
            (x i₀) ^ k = (x i₀) ^ (((k : ZMod L).val) + L * (k / L)) := by rw [hval]
            _ = (x i₀) ^ ((k : ZMod L).val) * ((x i₀) ^ L) ^ (k / L) := by
                rw [pow_add, pow_mul]
            _ = (x i₀) ^ ((k : ZMod L).val) := by rw [hxL i₀ hi₀.1, one_pow, mul_one]
        rw [hpow_mod]
        have hstep := hsingle (k : ZMod L)
        rw [sum_coeff_gfPartialTraceZ2_pow (hxL i₀ hi₀.1)
          (hfix i₀ hi₀.1) (M * p) (k : ZMod L)] at hstep
        dsimp only [gfPartialTraceZ2, w] at hstep ⊢
        split_ifs at hstep with hzero
        · simpa only [mul_right_comm] using hzero
        · exact absurd hstep one_ne_zero
    have hw0 : w = 0 := by
      by_contra hw_ne
      obtain ⟨z₀, hz₀K, hz₀⟩ :=
        exists_gfPartialTrace_eq_one_of_adjoin (hd1 i₀ hi₀.1) (hd_deg i₀ hi₀.1)
      have hzK : w⁻¹ * z₀ ∈ K := Subalgebra.mul_mem K (inv_mem_adjoin_of_ne_zero hwK hw_ne) hz₀K
      have h1 := hw_orth (w⁻¹ * z₀) hzK
      rw [← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul, hz₀] at h1
      exact one_ne_zero h1
    have heval0 : (M * p).eval₂ (algebraMap (ZMod 2) (GF2 n)) (x i₀) = 0 :=
      (mul_eq_zero.mp hw0).resolve_left hi₀.2
    have hdvd_Mp : minpoly (ZMod 2) (x i₀) ∣ M * p := minpoly.dvd (ZMod 2) (x i₀) heval0
    refine ((minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).prime.dvd_mul.mp
      hdvd_Mp).resolve_left fun hdvd_M ↦ ?_
    have hdvd_any : ∀ T : Finset ι,
        minpoly (ZMod 2) (x i₀) ∣ ∏ i ∈ T, minpoly (ZMod 2) (x i) →
        ∃ j ∈ T, minpoly (ZMod 2) (x i₀) ∣ minpoly (ZMod 2) (x j) := by
      intro T
      refine Finset.induction_on T
        (motive := fun T ↦ minpoly (ZMod 2) (x i₀) ∣ ∏ i ∈ T, minpoly (ZMod 2) (x i) →
          ∃ j ∈ T, minpoly (ZMod 2) (x i₀) ∣ minpoly (ZMod 2) (x j)) ?_ ?_
      · rw [Finset.prod_empty]
        intro h1
        have hdeg1 := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
        have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod 2) (x i₀))
        rw [Polynomial.natDegree_one] at hdeg1
        omega
      · intro a T ha ih
        rw [Finset.prod_insert ha]
        intro hdvd_ins
        rcases (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).prime.dvd_mul.mp
          hdvd_ins with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a T, h1⟩
        · obtain ⟨j, hj, hdj⟩ := ih h2
          exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩
    obtain ⟨j, hj, hdvd_j⟩ := hdvd_any (S.erase i₀) hdvd_M
    rw [Finset.mem_erase] at hj
    exact hdistinct j hj.2 i₀ hi₀.1 hj.1 (Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (associated_of_dvd_dvd hdvd_j (Irreducible.dvd_symm
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) hdvd_j))).symm

end TraceAndCyclotomic

section HenselAndDegrees

private lemma two_mul_liftZ2_add (a b : ZMod 2) :
    (2 : ZMod 4) * liftZ2 (a + b) = (2 : ZMod 4) * liftZ2 a + (2 : ZMod 4) * liftZ2 b := by
  revert a b; decide

private lemma two_mul_liftZ2_mul (a b : ZMod 2) :
    (2 : ZMod 4) * liftZ2 (a * b) = (2 : ZMod 4) * liftZ2 a * liftZ2 b := by
  revert a b; decide

private lemma two_mul_liftZ2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 4) * liftZ2 (∑ i ∈ s, f i) = ∑ i ∈ s, (2 : ZMod 4) * liftZ2 (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, two_mul_liftZ2_add, ih, Finset.sum_insert ha]

/-- Constructive Hensel lift of a monic factor `p` of `X ^ L - 1` (`Odd L`) from `(ZMod 2)[X]`
to a monic polynomial `P : Polynomial (ZMod 4)` of the same degree with `polyMod2 P = p` and
`P ∣ Polynomial.X ^ L - 1` in `(ZMod 4)[X]`. -/
lemma exists_henselLift_factor_X_pow_sub_one {L : ℕ} (hL : Odd L) {p : Polynomial (ZMod 2)}
    (hp_monic : p.Monic) (hp_dvd : p ∣ Polynomial.X ^ L - 1) :
    ∃ P : Polynomial (ZMod 4),
      P.Monic ∧ P.natDegree = p.natDegree ∧ polyMod2 P = p ∧ P ∣ Polynomial.X ^ L - 1 := by
  have : Nontrivial (ZMod 4) := zmod4_nontrivial
  have hL_pos : 1 ≤ L := by obtain ⟨k, rfl⟩ := hL; omega
  by_cases hp_deg0 : p.natDegree = 0
  · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hp_deg0
    subst hp1
    exact ⟨1, Polynomial.monic_one, by simp, by simp [polyMod2], one_dvd _⟩
  · obtain ⟨q, hq_eq⟩ := hp_dvd
    have hXL_monic : (Polynomial.X ^ L - (1 : Polynomial (ZMod 2))).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hq_monic : q.Monic := by
      rw [hq_eq] at hXL_monic
      exact hp_monic.of_mul_monic_left hXL_monic
    have hdeg_XL : (Polynomial.X ^ L - (1 : Polynomial (ZMod 2))).natDegree = L := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow L
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
    have hdeg_pq : p.natDegree + q.natDegree = L := by
      rw [← Polynomial.natDegree_mul hp_monic.ne_zero hq_monic.ne_zero, ← hq_eq, hdeg_XL]
    by_cases hq_deg0 : q.natDegree = 0
    · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg0
      rw [hq1, mul_one] at hq_eq
      refine ⟨Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_, ?_, dvd_rfl⟩
      · rw [← hq_eq, hdeg_XL]
        exact natDegree_X_pow_sub_one_zmod4 hL_pos
      · rw [← hq_eq, map_sub, map_pow, map_one, polyMod2, Polynomial.coe_mapRingHom,
          Polynomial.map_X]
    · have hcop_deriv :
          IsCoprime (Polynomial.X ^ L - (1 : Polynomial (ZMod 2)))
            (Polynomial.derivative (Polynomial.X ^ L - (1 : Polynomial (ZMod 2)))) := by
        have hderiv : Polynomial.derivative (Polynomial.X ^ L - (1 : Polynomial (ZMod 2))) =
            Polynomial.X ^ (L - 1) := by
          rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
            Polynomial.derivative_X_pow]
          have hL2 : (L : ZMod 2) = 1 := by
            obtain ⟨k, hk⟩ := hL
            rw [hk]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            rw [h2, zero_mul, zero_add]
          rw [hL2, Polynomial.C_1, one_mul]
        rw [hderiv]
        refine ⟨-1, Polynomial.X, ?_⟩
        calc
          (-1 : Polynomial (ZMod 2)) * (Polynomial.X ^ L - 1) +
              Polynomial.X * Polynomial.X ^ (L - 1)
            = 1 - Polynomial.X ^ L + Polynomial.X ^ 1 * Polynomial.X ^ (L - 1) := by
                rw [pow_one]; ring
          _ = 1 - Polynomial.X ^ L + Polynomial.X ^ (1 + (L - 1)) := by rw [← pow_add]
          _ = 1 := by rw [show 1 + (L - 1) = L by omega]; ring
      have hcop_pq : IsCoprime p q := by
        rw [hq_eq] at hcop_deriv
        have h1 := IsCoprime.of_mul_left_left hcop_deriv
        rw [Polynomial.derivative_mul, mul_comm p] at h1
        exact (IsCoprime.of_add_mul_right_right h1).of_mul_right_right
      let P₀ : Polynomial (ZMod 4) := polyLift2 p
      let Q₀ : Polynomial (ZMod 4) := polyLift2 q
      let D : Polynomial (ZMod 4) := Polynomial.X ^ L - 1 - P₀ * Q₀
      have hD_mod : polyMod2 D = 0 := by
        dsimp only [D, P₀, Q₀]
        rw [map_sub, map_sub, map_pow, map_one, map_mul, polyMod2_polyLift2, polyMod2_polyLift2,
          polyMod2, Polynomial.coe_mapRingHom, Polynomial.map_X, hq_eq, sub_self]
      let R : Polynomial (ZMod 2) :=
        ∑ k ∈ Finset.range (L + 1),
          Polynomial.C (if (D.coeff k).val = 2 then (1 : ZMod 2) else 0) * Polynomial.X ^ k
      have hR_coeff : ∀ k : ℕ, R.coeff k =
          if k < L + 1 then (if (D.coeff k).val = 2 then (1 : ZMod 2) else 0) else 0 := by
        intro k
        dsimp only [R]
        rw [poly_coeff_sum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k < L + 1
        · rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro j _ hj; simp [hj.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
        · rw [Finset.sum_eq_zero]
          · simp [hk]
          · intro j hj; rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]
      have hD_deg : D.natDegree ≤ L := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [max_le_iff]
        refine ⟨?_, ?_⟩
        · exact (Polynomial.natDegree_sub_le _ _).trans
            (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow];
                exact max_le le_rfl (by omega))
        · exact (Polynomial.natDegree_mul_le).trans
            (by rw [natDegree_polyLift2, natDegree_polyLift2]; omega)
      have hD_eq : D = 2 * polyLift2 R := by
        ext k
        have hk_mod : modTwoZ4 (D.coeff k) = 0 := by
          have hc := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff k) hD_mod
          simpa [polyMod2] using hc
        rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2, hR_coeff k]
        by_cases hk : k < L + 1
        · simp only [hk, ↓reduceIte]
          generalize D.coeff k = c at hk_mod ⊢
          revert c; decide
        · simp only [hk, ↓reduceIte]
          have hc0 : D.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hc0]; decide
      obtain ⟨A₀, B₀, hbez⟩ := hcop_pq
      obtain ⟨A₁, B₁, hbezR⟩ : ∃ A₁ B₁ : Polynomial (ZMod 2), A₁ * p + B₁ * q = R :=
        ⟨A₀ * R, B₀ * R, by linear_combination R * hbez⟩
      let A : Polynomial (ZMod 2) := A₁ %ₘ q
      let B : Polynomial (ZMod 2) := B₁ + (A₁ /ₘ q) * p
      have hAB_eq : A * p + B * q = R := by
        have hdiv := Polynomial.modByMonic_add_div A₁ q
        dsimp only [A, B]
        linear_combination p * hdiv + hbezR
      have hq_ne1 : q ≠ 1 := fun h1 ↦ hq_deg0 (by rw [h1, Polynomial.natDegree_one])
      have hA_deg : A.natDegree < q.natDegree :=
        Polynomial.natDegree_modByMonic_lt A₁ hq_monic hq_ne1
      have hD_deg_lt : D.natDegree < L := by
        have hD_coeff_L : D.coeff L = 0 := by
          have hP₀Q₀_monic : (P₀ * Q₀).Monic :=
            (polyLift2_monic hp_monic).mul (polyLift2_monic hq_monic)
          have hdeg2 : (P₀ * Q₀).natDegree = L := by
            rw [(polyLift2_monic hp_monic).natDegree_mul (polyLift2_monic hq_monic),
              natDegree_polyLift2, natDegree_polyLift2, hdeg_pq]
          have hlc2 : (P₀ * Q₀).coeff L = 1 := by
            rw [← hdeg2]; exact hP₀Q₀_monic.leadingCoeff
          have h1L : ((1 : Polynomial (ZMod 4))).coeff L = 0 := by
            rw [Polynomial.coeff_one]; exact ite_eq_right_iff.mpr (by omega)
          dsimp only [D]
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, h1L,
            sub_zero, hlc2, sub_self]
        refine lt_of_le_of_ne hD_deg fun hEq ↦ ?_
        have hne0 : D ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hEq; omega
        have hlc0 : D.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hEq]; exact hD_coeff_L
        exact Polynomial.leadingCoeff_ne_zero.mpr hne0 hlc0
      have hR_deg_lt : R.natDegree < L := by
        have h2R : (2 * polyLift2 R).natDegree = R.natDegree := by
          rw [← natDegree_polyLift2 R]
          refine le_antisymm (Polynomial.natDegree_C_mul_le 2 _) ?_
          by_cases hR0 : R = 0
          · have h0 : (2 : Polynomial (ZMod 4)) * polyLift2 R = 0 := by
              ext k; rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2, hR0]; simp
            rw [h0, Polynomial.natDegree_zero, natDegree_polyLift2, hR0, Polynomial.natDegree_zero]
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2]
            have hlc : R.coeff (polyLift2 R).natDegree = 1 := by
              rw [natDegree_polyLift2, ← Polynomial.leadingCoeff]
              have h01 : R.leadingCoeff = 0 ∨ R.leadingCoeff = 1 := by
                generalize R.leadingCoeff = a; revert a; decide
              exact h01.resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hR0)
            rw [hlc]
            decide
        rw [← h2R, ← hD_eq]; exact hD_deg_lt
      have hB_deg : B.natDegree < p.natDegree := by
        have hBq_eq : B * q = R - A * p := eq_sub_of_add_eq' hAB_eq
        have hBq_deg : (B * q).natDegree < p.natDegree + q.natDegree := by
          rw [hBq_eq]
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (hR_deg_lt.trans_eq hdeg_pq.symm) ?_)
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        by_cases hB0 : B = 0
        · simp only [hB0, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.natDegree_mul hB0 hq_monic.ne_zero] at hBq_deg
          omega
      let P : Polynomial (ZMod 4) := P₀ + 2 * polyLift2 B
      let Q : Polynomial (ZMod 4) := Q₀ + 2 * polyLift2 A
      have h2B_deg : (2 * polyLift2 B).degree < P₀.degree := by
        refine Polynomial.degree_lt_degree ?_
        rw [natDegree_polyLift2]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le 2 _)
          (lt_of_le_of_lt (natDegree_polyLift2 B).le hB_deg)
      refine ⟨P, (polyLift2_monic hp_monic).add_of_left h2B_deg, ?_, ?_, ⟨Q, ?_⟩⟩
      · dsimp only [P]
        have h2B_ndeg : (2 * polyLift2 B).natDegree < P₀.natDegree := by
          rw [natDegree_polyLift2]
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le 2 _)
            (lt_of_le_of_lt (natDegree_polyLift2 B).le hB_deg)
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2B_ndeg, natDegree_polyLift2]
      · ext k
        simp only [P, P₀, polyMod2, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, coeff_polyLift2]
        generalize p.coeff k = a; generalize B.coeff k = b; revert a b; decide
      · have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
          ext k
          have h4z : (4 : ZMod 4) = 0 := by decide
          rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C (4 : ZMod 4) from rfl,
            Polynomial.coeff_C, h4z, ite_self, Polynomial.coeff_zero]
        have hcross : 2 * polyLift2 B * Q₀ + P₀ * (2 * polyLift2 A) = 2 * polyLift2 R := by
          ext k
          generalize hR_var : R = R' at hAB_eq
          have hc := congrArg (fun f : Polynomial (ZMod 2) ↦ (2 : ZMod 4) * liftZ2 (f.coeff k))
            hAB_eq
          simp only [Polynomial.coeff_add, Polynomial.coeff_mul, two_mul_liftZ2_add,
            two_mul_liftZ2_sum] at hc
          conv_rhs => rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2, ← hc]
          rw [show (2 : Polynomial (ZMod 4)) * polyLift2 B * Q₀ +
              P₀ * (2 * polyLift2 A) =
              2 * (polyLift2 A * P₀ + polyLift2 B * Q₀) by ring]
          rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_add, Polynomial.coeff_mul,
            Polynomial.coeff_mul, mul_add]
          simp only [coeff_polyLift2, P₀, Q₀, Finset.mul_sum]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [two_mul_liftZ2_mul]; ring
          · refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [two_mul_liftZ2_mul]; ring
        calc
          Polynomial.X ^ L - 1 = P₀ * Q₀ + 2 * polyLift2 R := by
            dsimp only [D] at hD_eq; linear_combination hD_eq
          _ = P₀ * Q₀ + (2 * polyLift2 B * Q₀ + P₀ * (2 * polyLift2 A)) +
              4 * (polyLift2 B * polyLift2 A) := by rw [hcross, h4, zero_mul, add_zero]
          _ = P * Q := by dsimp only [P, Q]; ring

/-- Generalized Hensel-lift characteristic polynomial theorem for any element `β : GR4 n`
whose mod-`2` projection `α = modTwo n β` generates `(GF2 n)ˣ` (`β ^ (2 ^ n - 1) = 1`). -/
theorem isCharacteristicPoly_grAbsTrace_hensel_of_gen {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n)
    {β : GR4 n} (hβL : β ^ (2 ^ n - 1) = 1)
    (hgen : ∀ a : GF2 n, a ≠ 0 → ∃ t : Fin (2 ^ n - 1), (modTwo n β) ^ (t : ℕ) = a) :
    ∃ P : Polynomial (ZMod 4),
      P.Monic ∧ P.natDegree = n ∧
      polyMod2 P = minpoly (ZMod 2) (modTwo n β) ∧
      ∀ c : GR4 n,
        IsCharacteristicPoly
          (fun t : ZMod (2 ^ n - 1) ↦ grAbsTrace n (c * β ^ t.val)) P := by
  let L := 2 ^ n - 1
  let α := modTwo n β
  have hoddL : Odd L := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    refine ⟨2 ^ (n - 1) - 1, ?_⟩
    dsimp only [L]; omega
  have hαL : α ^ L = 1 := by
    simpa only [map_pow, map_one] using congrArg (modTwo n) hβL
  have hp_dvd : minpoly (ZMod 2) α ∣ Polynomial.X ^ L - 1 := by
    refine minpoly.dvd (ZMod 2) α ?_
    simp [hαL]
  have hp_deg : (minpoly (ZMod 2) α).natDegree = n := by
    have hle : (minpoly (ZMod 2) α).natDegree ≤ n := by
      have hcard : Module.finrank (ZMod 2) (GF2 n) = n := by
        have h1 : Fintype.card (GF2 n) =
            Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (GF2 n) :=
          Module.card_eq_pow_finrank (K := ZMod 2) (V := GF2 n)
        rw [card_gf2 (by omega : n ≠ 0), ZMod.card] at h1
        exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm
      exact (minpoly.natDegree_le α).trans_eq hcard
    have hge : n ≤ (minpoly (ZMod 2) α).natDegree := by
      classical
      let K := Algebra.adjoin (ZMod 2) ({α} : Set (GF2 n))
      have : Fintype K := Fintype.ofFinite K
      have hsub_all : ∀ x : GF2 n, x ∈ K := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0; exact Subalgebra.zero_mem K
        · obtain ⟨t, ht⟩ := hgen x hx0
          rw [← ht]
          exact Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _
      have hcardK : Fintype.card K = 2 ^ n := by
        have heq : Fintype.card K = Fintype.card (GF2 n) :=
          Fintype.card_of_bijective (f := fun z : K ↦ z.1)
            ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hsub_all x⟩, rfl⟩⟩
        rw [heq, card_gf2 (by omega : n ≠ 0)]
      let d := (minpoly (ZMod 2) α).natDegree
      have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
      have hspan : ∀ z ∈ K, ∃ v : Fin d → ZMod 2,
          z = ∑ i : Fin d, algebraMap (ZMod 2) (GF2 n) (v i) * α ^ i.1 := by
        intro z hz
        dsimp only [K] at hz
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
        obtain ⟨q, rfl⟩ := hz
        let r := q %ₘ minpoly (ZMod 2) α
        have hr_deg : r.natDegree < d :=
          Polynomial.natDegree_modByMonic_lt q (minpoly.monic (Algebra.IsIntegral.isIntegral α))
            (fun h1 ↦ by
              have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod 2) α)
              rw [h1, Polynomial.natDegree_one] at hpos
              omega)
        have hr_eval : r.eval₂ (algebraMap (ZMod 2) (GF2 n)) α = Polynomial.aeval α q := by
          have hdiv := Polynomial.modByMonic_add_div q (minpoly (ZMod 2) α)
          have h1 := congrArg (Polynomial.aeval α) hdiv
          rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
          exact h1
        refine ⟨fun i ↦ r.coeff i.1, ?_⟩
        change Polynomial.aeval α q = _
        rw [← hr_eval, Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) (GF2 n)) hr_deg α,
          Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [hk]
      let surjMap : (Fin d → ZMod 2) → K := fun v ↦
        ⟨∑ i : Fin d, algebraMap (ZMod 2) (GF2 n) (v i) * α ^ i.1,
          Subalgebra.sum_mem K fun i _ ↦ Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K _)
            (Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)⟩
      have hsurj : Function.Surjective surjMap := by
        rintro ⟨z, hz⟩
        obtain ⟨v, hv⟩ := hspan z hz
        exact ⟨v, Subtype.ext hv.symm⟩
      have hle_card := Fintype.card_le_of_surjective surjMap hsurj
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle_card
      rw [hcardK] at hle_card
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_card
    omega
  obtain ⟨P, hP_monic, hP_deg, hP_mod, Q, hPQ⟩ :=
    exists_henselLift_factor_X_pow_sub_one hoddL
      (minpoly.monic (Algebra.IsIntegral.isIntegral α)) hp_dvd
  have hQ_mod : minpoly (ZMod 2) α * polyMod2 Q = Polynomial.X ^ L - 1 := by
    have hm := congrArg polyMod2 hPQ
    rw [map_mul, hP_mod, map_sub, map_pow, map_one, polyMod2, Polynomial.coe_mapRingHom,
      Polynomial.map_X] at hm
    exact hm.symm
  have hQ_eval_ne : (polyMod2 Q).eval₂ (algebraMap (ZMod 2) (GF2 n)) α ≠ 0 := by
    intro h0
    have hdvdQ : minpoly (ZMod 2) α ∣ polyMod2 Q := minpoly.dvd (ZMod 2) α h0
    obtain ⟨R, hR⟩ := hdvdQ
    rw [hR, ← mul_assoc, ← sq] at hQ_mod
    have hderiv := congrArg Polynomial.derivative hQ_mod
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, sub_zero, Polynomial.derivative_X_pow] at hderiv
    have hL2 : (L : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hoddL
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hL2, Polynomial.C_1, one_mul] at hderiv
    have hα_deriv : (Polynomial.X ^ (L - 1) : Polynomial (ZMod 2)).eval₂
        (algebraMap (ZMod 2) (GF2 n)) α = 0 := by
      rw [← hderiv]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C]
      have hmin : (minpoly (ZMod 2) α).eval₂ (algebraMap (ZMod 2) (GF2 n)) α = 0 :=
        minpoly.aeval (ZMod 2) α
      rw [hmin]
      simp [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    simp only [Polynomial.eval₂_X_pow] at hα_deriv
    have hα0 : α ≠ 0 := by
      intro h0'
      rw [h0', zero_pow (by obtain ⟨k, hk⟩ := hoddL; omega)] at hαL
      exact zero_ne_one hαL
    exact pow_ne_zero _ hα0 hα_deriv
  let emb : ZMod 4 →+* GR4 n := zmodFourRingHom (GF2 n)
  have hP_eval_zero : P.eval₂ emb β = 0 := by
    have hPQ_eval : (P * Q).eval₂ emb β = 0 := by
      rw [← hPQ, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hβL, sub_self]
    rw [Polynomial.eval₂_mul] at hPQ_eval
    set u := Q.eval₂ emb β
    have hmod_u : modTwo n u ≠ 0 := by
      have hcomm : modTwo n u = (polyMod2 Q).eval₂ (algebraMap (ZMod 2) (GF2 n)) α := by
        dsimp only [u, α]
        have hdegQ : (polyMod2 Q).natDegree < Q.natDegree + 1 :=
          Nat.lt_succ_of_le Polynomial.natDegree_map_le
        rw [Polynomial.eval₂_eq_sum_range,
          Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) (GF2 n)) hdegQ (modTwo n β),
          map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, map_pow, polyMod2, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
        have hcast : ∀ a : ZMod 4,
            modTwo n (emb a) = algebraMap (ZMod 2) (GF2 n) (modTwoZ4 a) := by
          intro a
          change (zmodFourRingHom (GF2 n) a).coeff 0 = _
          rw [coeff_zero_zmodFourRingHom]
          have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
          rcases ha with rfl | rfl | rfl | rfl
          · simp [modTwoZ4]
          · simp [modTwoZ4]
          · have h2 : (2 : ZMod 4) = 1 + 1 := by decide
            have hm2 : modTwoZ4 2 = 0 := by decide
            rw [hm2, h2, map_add, map_one, map_zero, CharTwo.add_self_eq_zero]
          · have h3 : (3 : ZMod 4) = 1 + 1 + 1 := by decide
            have hm3 : modTwoZ4 3 = 1 := by decide
            rw [hm3, h3, map_add, map_add, map_one, CharTwo.add_self_eq_zero, zero_add, map_one]
        rw [hcast]
      rw [hcomm]; exact hQ_eval_ne
    let v0 : GR4 n := teichmullerTwo (modTwo n u)⁻¹
    let v : GR4 n := v0 * (2 - u * v0)
    have huv : u * v = 1 := by
      have h1 : modTwo n (u * v0) = 1 := by
        rw [map_mul]; dsimp only [v0]; rw [modTwo_teichmullerTwo, mul_inv_cancel₀ hmod_u]
      have hsq0 : (1 - u * v0) ^ 2 = 0 := by
        ext i; fin_cases i
        · have hc0 : (1 - u * v0).coeff 0 = 0 := by
            change modTwo n (1 - u * v0) = 0; rw [map_sub, map_one, h1, sub_self]
          simp [sq, coeff_zero_mul_two, hc0]
        · have hc0 : (1 - u * v0).coeff 0 = 0 := by
            change modTwo n (1 - u * v0) = 0; rw [map_sub, map_one, h1, sub_self]
          simp [sq, coeff_one_mul_two, hc0]
      calc
        u * v = 1 - (1 - u * v0) ^ 2 := by dsimp only [v]; ring
        _ = 1 := by rw [hsq0, sub_zero]
    calc
      P.eval₂ emb β = P.eval₂ emb β * u * v := by
        rw [mul_assoc, huv, mul_one]
      _ = 0 := by rw [hPQ_eval, zero_mul]
  refine ⟨P, hP_monic, hP_deg.trans hp_deg, hP_mod, fun c t ↦ ?_⟩
  have hpow : ∀ k : ℕ, β ^ (t + (k : ZMod L)).val = β ^ t.val * β ^ k := by
    intro k
    have hval : (t + (k : ZMod L)).val + L * ((t.val + k) / L) = t.val + k := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm, Nat.div_add_mod]
    calc
      β ^ (t + (k : ZMod L)).val
        = β ^ (t + (k : ZMod L)).val * (β ^ L) ^ ((t.val + k) / L) := by rw [hβL, one_pow, mul_one]
      _ = β ^ ((t + (k : ZMod L)).val + L * ((t.val + k) / L)) := by rw [← pow_mul, ← pow_add]
      _ = β ^ (t.val + k) := by rw [hval]
      _ = β ^ t.val * β ^ k := pow_add _ _ _
  have hsum_gr : (∑ k ∈ Finset.range (P.natDegree + 1),
      emb (P.coeff k) * (c * β ^ (t + (k : ZMod L)).val)) = 0 := by
    have hfactor : (∑ k ∈ Finset.range (P.natDegree + 1),
        emb (P.coeff k) * (c * β ^ (t + (k : ZMod L)).val)) =
        c * β ^ t.val * P.eval₂ emb β := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpow k]; ring
    rw [hfactor, hP_eval_zero, mul_zero]
  have htr0 := congrArg (grAbsTrace n) hsum_gr
  rw [grAbsTrace_zero] at htr0
  have htr_sum : ∀ (S : Finset ℕ) (f : ℕ → GR4 n),
      grAbsTrace n (∑ k ∈ S, f k) = ∑ k ∈ S, grAbsTrace n (f k) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [grAbsTrace_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, grAbsTrace_add, ih, Finset.sum_insert ha]
  have htr_emb : ∀ (a : ZMod 4) (x : GR4 n),
      grAbsTrace n (emb a * x) = a * grAbsTrace n x := by
    intro a x
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
    rcases ha with rfl | rfl | rfl | rfl
    · simp [grAbsTrace_zero]
    · simp
    · have h2 : emb 2 = 2 := map_ofNat emb 2
      rw [h2, two_mul x, grAbsTrace_add]; ring
    · have h3 : emb 3 = 2 + 1 := by
        rw [show (3 : ZMod 4) = 2 + 1 by decide, map_add, map_ofNat, map_one]
      rw [h3, add_mul, one_mul, grAbsTrace_add, two_mul x, grAbsTrace_add]; ring
  rw [htr_sum] at htr0
  rw [← htr0]
  refine Finset.sum_congr rfl fun k _ ↦ (htr_emb (P.coeff k) _).symm

/-- For `1 ≤ n` and `L = 2 ^ n - 1`, the Hensel lift `P` of `minpoly (ZMod 2) (modTwo n β)`
is monic of degree `n`, satisfies `polyMod2 P = minpoly (ZMod 2) (modTwo n β)`, and is a
characteristic polynomial of `t ↦ Tr_1^n(c * β ^ t.val)` for every `c : GR4 n`. -/
theorem isCharacteristicPoly_grAbsTrace_hensel {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n) :
    ∃ P : Polynomial (ZMod 4),
      P.Monic ∧ P.natDegree = n ∧
      polyMod2 P = minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ∧
      ∀ c : GR4 n,
        IsCharacteristicPoly
          (fun t : ZMod (2 ^ n - 1) ↦ grAbsTrace n (c * teichmullerGen n ^ t.val)) P :=
  isCharacteristicPoly_grAbsTrace_hensel_of_gen hn (teichmullerGen_pow_period hn)
    (fun _ ha ↦ exists_pow_modTwo_teichmullerGen hn ha)

/-- **Theorem 2 (2)**: for `2 ≤ e` and `2 ≤ m`, the top sequence `s_{2^{ρ n} + 1}` of Family `ℒ`
has linear span equal to `n = e * m`. -/
theorem familyLTopSeq_linearSpan {e m : ℕ} [NeZero (2 ^ (e * m) - 1)] (he : 2 ≤ e) (hm : 2 ≤ m) :
    linearSpan (familyLTopSeq e m) = e * m := by
  have hn : 1 ≤ e * m := by nlinarith
  obtain ⟨P, hP_monic, hP_deg, hP_mod, hP_char⟩ := isCharacteristicPoly_grAbsTrace_hensel hn
  have hP_top : IsCharacteristicPoly (familyLTopSeq e m) P := fun t ↦ by
    simp_rw [familyLTopSeq_def]
    have h := congrArg ((2 : ZMod 4) * ·) (hP_char 1 t)
    simp only [one_mul, mul_zero, Finset.mul_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  apply le_antisymm
  · exact (linearSpan_le_of_monic hP_monic hP_top).trans_eq hP_deg
  · refine le_csInf ⟨e * m, P, hP_monic, hP_deg, hP_top⟩ ?_
    · rintro d ⟨f, hf_monic, rfl, hf_char⟩
      have hf_gf2 : IsCharacteristicPolyGF2
          (fun t : ZMod (2 ^ (e * m) - 1) ↦
            gfAbsTraceZ2 (e * m) ((modTwo (e * m) (teichmullerGen (e * m))) ^ t.val))
          (polyMod2 f) := by
        rw [← isCharacteristicPoly_twoMulOfZ2_iff]
        intro t
        have ht := hf_char t
        rw [← ht]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only
        congr 1
        rw [familyLTopSeq_def, ← map_pow, twoMulOfZ2_gfAbsTraceZ2, two_mul_grAbsTrace]
      have hdvd : minpoly (ZMod 2) (modTwo (e * m) (teichmullerGen (e * m))) ∣ polyMod2 f := by
        have h1 := prod_minpoly_dvd_of_isCharacteristicPolyGF2 (S := ({()} : Finset Unit))
          (fun _ ↦ e * m) (fun _ ↦ modTwo (e * m) (teichmullerGen (e * m))) (fun _ ↦ 1)
          (fun _ _ ↦ hn)
          (fun _ _ ↦ by
            simpa only [map_pow, map_one] using
              congrArg (modTwo (e * m)) (teichmullerGen_pow_period hn))
          (fun _ _ ↦ gf2_pow_two_pow (by omega : e * m ≠ 0) _)
          (fun _ _ ↦ by
            calc
              (minpoly (ZMod 2) (modTwo (e * m) (teichmullerGen (e * m)))).natDegree
                = (polyMod2 P).natDegree := by rw [hP_mod]
              _ = P.natDegree := natDegree_polyMod2_of_monic hP_monic
              _ = e * m := hP_deg)
          (fun _ _ ↦ Subalgebra.one_mem _)
          (fun _ _ _ _ hne ↦ absurd (Subsingleton.elim _ _) hne)
          (by
            dsimp only [gfAbsTraceZ2] at hf_gf2
            simpa only [Finset.sum_singleton, one_mul] using hf_gf2)
        simpa only [Finset.filter_true_of_mem (fun _ _ ↦ one_ne_zero), Finset.prod_singleton]
          using h1
      have hle := Polynomial.natDegree_le_of_dvd hdvd (polyMod2_monic hf_monic).ne_zero
      rw [natDegree_polyMod2_of_monic hf_monic, ← hP_mod, natDegree_polyMod2_of_monic hP_monic,
        hP_deg] at hle
      exact hle

end HenselAndDegrees

end

end Papers.arxiv_1101_3398
