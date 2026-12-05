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

public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Compare

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.MulP

/-!
# Galois Ring `GR(4, n)` Carrier, Length-`2` Witt Arithmetic, and Unit Group

This module establishes the base Galois ring infrastructure for
`GR(4, n) = TruncatedWittVector 2 2 (GF2 n)` on top of `Mathlib` and
`PaperLib.RingTheory.WittVector.Truncated`:

- Length-`2` characteristic-`2` Witt coordinate arithmetic (`coeff_zero_add_two`,
  `coeff_one_add_two`, `coeff_one_sub_two`, `coeff_zero_mul_two`, `coeff_one_mul_two`,
  `four_eq_zero_two`), Teichmüller lift `teichmullerTwo` and `teichmullerSet`, `2`-multiple map
  `galoisRingTwoMul`, coordinate equivalence `lengthTwoEquivProd`, and embedding `zmodFourRingHom`.
- The ring projection `modTwo n : GR4 n →+* GF2 n` (`x ↦ x.coeff 0`) and unique `2`-adic
  Teichmüller expansion `existsUnique_twoAdic_teichmullerTwo` (`x = x₀ + 2 * x₁`, Eq. `(1)`).
- The unit-group decomposition `gr4UnitsMulEquiv` (`(GR4 n)ˣ ≃* (GF2 n)ˣ × principalUnitsGR4 n`,
  realizing `GR*(4, n) = G_A ⊗ G_C`), cyclic group `G_C` of order `2 ^ n - 1`
  (`natCard_gf2_units`, `teichmullerGen n`), abelian principal unit group `G_A` of order `2 ^ n`
  (`natCard_gr4_principalUnits`), and Teichmüller set of size `2 ^ n`.

## Main declarations

- `Papers.arxiv_1101_3398.GF2`, `Papers.arxiv_1101_3398.GR4`: canonical carriers
  `GaloisField 2 n` and `TruncatedWittVector 2 2 (GaloisField 2 n)`.
- `Papers.arxiv_1101_3398.teichmullerTwo`, `Papers.arxiv_1101_3398.galoisRingTwoMul`,
  `Papers.arxiv_1101_3398.lengthTwoEquivProd`, `Papers.arxiv_1101_3398.zmodFourRingHom`.
- `Papers.arxiv_1101_3398.modTwo`,
  `Papers.arxiv_1101_3398.existsUnique_twoAdic_teichmullerTwo`:
  mod-`2` reduction ring homomorphism `GR4 n →+* GF2 n` and unique `2`-adic representation `(1)`.
- `Papers.arxiv_1101_3398.principalUnitsGR4`, `Papers.arxiv_1101_3398.gr4UnitsMulEquiv`,
  `Papers.arxiv_1101_3398.natCard_gf2_units`,
  `Papers.arxiv_1101_3398.natCard_gr4_principalUnits`, `Papers.arxiv_1101_3398.teichmullerGen`:
  unit-group decomposition `G_A ⊗ G_C` and primitive generator `β` of `G_C`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.2 (`Galois Ring`): 2-adic representation `\label{eq1}`, unit decomposition
    `G_A ⊗ G_C`, primitive generator `β`, and mod-`2` reduction homomorphism.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

@[expose] public section

/-- Canonical finite field `GF(2^n)`. -/
abbrev GF2 (n : ℕ) : Type := GaloisField 2 n

/-- Scoped `Fintype` instance on `GF2 n`. -/
noncomputable scoped instance instFintypeGF2 (n : ℕ) : Fintype (GF2 n) :=
  Fintype.ofFinite (GF2 n)

/-- Scoped `DecidableEq` instance on `GF2 n`. -/
noncomputable scoped instance instDecidableEqGF2 (n : ℕ) : DecidableEq (GF2 n) :=
  Classical.decEq (GF2 n)

/-- Canonical Galois ring `GR(4, n) ≅ W₂(GF(2^n))`. -/
abbrev GR4 (n : ℕ) : Type := TruncatedWittVector 2 2 (GF2 n)

section WittCharTwo

/-- Coordinate equivalence `TruncatedWittVector 2 2 F ≃ F × F`. -/
def lengthTwoEquivProd (F : Type*) : TruncatedWittVector 2 2 F ≃ F × F where
  toFun x := (x.coeff 0, x.coeff 1)
  invFun p := TruncatedWittVector.mk 2 ![p.1, p.2]
  left_inv x := ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

section WittCharTwoCoeff

variable {F : Type*} [CommRing F]

theorem coeff_zero_add_two (x y : TruncatedWittVector 2 2 F) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    Fin.val_zero, WittVector.add_coeff_zero]

theorem coeff_zero_mul_two (x y : TruncatedWittVector 2 2 F) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    Fin.val_zero, WittVector.mul_coeff_zero]

private lemma wittVector_add_coeff_one_charTwo [CharP F 2] (u v : WittVector 2 F) :
    (u + v).coeff 1 = u.coeff 1 + v.coeff 1 + u.coeff 0 * v.coeff 0 := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let U : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (0, i)
  let V : WittVector 2 P := WittVector.mk 2 fun i ↦ MvPolynomial.X (1, i)
  have hg := map_add (WittVector.ghostComponent (p := 2) 1) U V
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, pow_zero, tsub_zero, pow_one, one_mul, tsub_self,
    Nat.cast_ofNat, WittVector.add_coeff_zero] at hg
  have hP : (U + V).coeff 1 = U.coeff 1 + V.coeff 1 - U.coeff 0 * V.coeff 0 :=
    mul_left_cancel₀ (by norm_num : (2 : P) ≠ 0) (by linear_combination hg)
  let φ : P →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F)
    fun ik ↦ if ik.1 = 0 then u.coeff ik.2 else v.coeff ik.2
  have hφU : WittVector.map φ U = u :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφV : WittVector.map φ V = v :=
    WittVector.ext fun i ↦ by rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rw [← WittVector.map_coeff, map_add (WittVector.map φ), hφU, hφV, map_sub, map_add, map_mul,
    ← WittVector.map_coeff, ← WittVector.map_coeff, ← WittVector.map_coeff, ← WittVector.map_coeff,
    hφU, hφV, CharTwo.sub_eq_add] at hev
  exact hev

theorem coeff_one_add_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + x.coeff 0 * y.coeff 0 := by
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective 2 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective 2 2 F y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.coeff_truncate, WittVector.coeff_truncate, Fin.val_one, Fin.val_zero]
  exact wittVector_add_coeff_one_charTwo u v

theorem coeff_zero_neg_two [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    (-x).coeff 0 = x.coeff 0 := by
  have h0 : (x + -x).coeff 0 = 0 := by rw [add_neg_cancel, coeff_zero]
  rw [coeff_zero_add_two] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

theorem coeff_one_neg_two [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    (-x).coeff 1 = x.coeff 1 + x.coeff 0 ^ 2 := by
  have h1 : (x + -x).coeff 1 = 0 := by rw [add_neg_cancel, coeff_zero]
  rw [coeff_one_add_two, coeff_zero_neg_two, ← sq] at h1
  exact CharTwo.add_eq_zero.mp (by linear_combination h1)

@[scoped simp]
theorem coeff_zero_sub_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x - y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  rw [sub_eq_add_neg, coeff_zero_add_two, coeff_zero_neg_two]

theorem coeff_one_sub_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x - y).coeff 1 = x.coeff 1 + y.coeff 1 + y.coeff 0 ^ 2 + x.coeff 0 * y.coeff 0 := by
  rw [sub_eq_add_neg, coeff_one_add_two, coeff_one_neg_two, coeff_zero_neg_two]; ring

theorem coeff_zero_one_two : (1 : TruncatedWittVector 2 2 F).coeff 0 = 1 := by
  rw [← map_one (WittVector.truncate (p := 2) (R := F) 2), WittVector.coeff_truncate,
    Fin.val_zero, WittVector.one_coeff_zero]

theorem coeff_one_one_two : (1 : TruncatedWittVector 2 2 F).coeff 1 = 0 := by
  rw [← map_one (WittVector.truncate (p := 2) (R := F) 2), WittVector.coeff_truncate, Fin.val_one]
  exact WittVector.one_coeff_eq_of_pos (p := 2) F 1 Nat.one_pos

@[scoped simp]
theorem coeff_zero_two_mul [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    ((2 : TruncatedWittVector 2 2 F) * x).coeff 0 = 0 := by
  rw [two_mul, coeff_zero_add_two, CharTwo.add_self_eq_zero]

@[scoped simp]
theorem coeff_one_two_mul [CharP F 2] (x : TruncatedWittVector 2 2 F) :
    ((2 : TruncatedWittVector 2 2 F) * x).coeff 1 = x.coeff 0 ^ 2 := by
  rw [two_mul, coeff_one_add_two, CharTwo.add_self_eq_zero, zero_add, sq]

theorem four_eq_zero_two [CharP F 2] : (4 : TruncatedWittVector 2 2 F) = 0 := by
  rw [show (4 : TruncatedWittVector 2 2 F) = 2 * (2 * 1) by norm_num]
  ext i; fin_cases i
  · change ((2 : TruncatedWittVector 2 2 F) * ((2 : TruncatedWittVector 2 2 F) * 1)).coeff 0 =
      (0 : TruncatedWittVector 2 2 F).coeff 0
    rw [coeff_zero_two_mul, coeff_zero]
  · change ((2 : TruncatedWittVector 2 2 F) * ((2 : TruncatedWittVector 2 2 F) * 1)).coeff 1 =
      (0 : TruncatedWittVector 2 2 F).coeff 1
    rw [coeff_one_two_mul, coeff_zero_two_mul, zero_pow two_ne_zero, coeff_zero]

/-- The Teichmüller lift `F →* TruncatedWittVector 2 2 F` sending `a ↦ (a, 0)`. -/
noncomputable abbrev teichmullerTwo (a : F) :
    TruncatedWittVector 2 2 F :=
  TruncatedWittVector.teichmuller a

lemma coeff_zero_teichmullerTwo (a : F) : (teichmullerTwo a).coeff 0 = a :=
  TruncatedWittVector.coeff_teichmuller_zero a

lemma coeff_one_teichmullerTwo (a : F) : (teichmullerTwo a).coeff 1 = 0 :=
  TruncatedWittVector.coeff_teichmuller_of_ne_zero a (by decide : ((1 : Fin 2) : ℕ) ≠ 0)

lemma teichmullerTwo_zero : teichmullerTwo (0 : F) = 0 :=
  TruncatedWittVector.teichmuller_zero

lemma teichmullerTwo_one : teichmullerTwo (1 : F) = 1 :=
  map_one (TruncatedWittVector.teichmuller (p := 2) (n := 2) (R := F))

@[scoped simp]
lemma teichmullerTwo_mul (a b : F) :
    teichmullerTwo (a * b) = teichmullerTwo a * teichmullerTwo b :=
  map_mul (TruncatedWittVector.teichmuller (p := 2) (n := 2) (R := F)) a b

end WittCharTwoCoeff

/-- The Teichmüller set `𝓣 = {0} ∪ range teichmullerTwo = range teichmullerTwo` in `W₂(F)`. -/
noncomputable def teichmullerSet (F : Type*) [CommRing F] :
    Set (TruncatedWittVector 2 2 F) :=
  {0} ∪ Set.range (teichmullerTwo (F := F))

section WittCharTwoMul

variable {F : Type*} [CommRing F]

lemma teichmullerSet_eq_range :
    teichmullerSet F = Set.range (teichmullerTwo (F := F)) := by
  ext x
  simp only [teichmullerSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    or_iff_right_iff_imp]
  rintro rfl
  exact ⟨0, teichmullerTwo_zero⟩

/-- Embed `a : F` into the `p`-multiple ideal `V(W₁(F)) ⊆ W₂(F)` via `verschiebung`. -/
noncomputable def galoisRingTwoMul (a : F) :
    TruncatedWittVector 2 2 F :=
  TruncatedWittVector.verschiebung (TruncatedWittVector.lengthOneRingEquiv.symm a)

@[simp]
lemma coeff_zero_galoisRingTwoMul (a : F) : (galoisRingTwoMul a).coeff 0 = 0 :=
  TruncatedWittVector.coeff_verschiebung_zero _

@[simp]
lemma coeff_one_galoisRingTwoMul (a : F) : (galoisRingTwoMul a).coeff 1 = a := by
  change (TruncatedWittVector.verschiebung
    (TruncatedWittVector.lengthOneRingEquiv (p := 2) (R := F).symm a)).coeff
    (0 : Fin 1).succ = a
  rw [TruncatedWittVector.coeff_verschiebung_succ,
    TruncatedWittVector.coeff_lengthOneRingEquiv_symm]

lemma two_mul_teichmullerTwo [CharP F 2] (a : F) :
    (2 : TruncatedWittVector 2 2 F) * teichmullerTwo a = galoisRingTwoMul (a ^ 2) := by
  ext i; fin_cases i
  · exact (coeff_zero_two_mul _).trans (coeff_zero_galoisRingTwoMul _).symm
  · change ((2 : TruncatedWittVector 2 2 F) * teichmullerTwo a).coeff 1 =
      (galoisRingTwoMul (a ^ 2)).coeff 1
    rw [coeff_one_two_mul, coeff_zero_teichmullerTwo, coeff_one_galoisRingTwoMul]

lemma galoisRingTwoMul_add (a b : F) :
    galoisRingTwoMul (a + b) = galoisRingTwoMul a + galoisRingTwoMul b := by
  rw [galoisRingTwoMul, map_add, map_add]; rfl

private lemma galoisRingTwoMul_mul [CharP F 2] (d : F) (x : TruncatedWittVector 2 2 F) :
    galoisRingTwoMul d * x = galoisRingTwoMul (d * x.coeff 0 ^ 2) := by
  have h1 : galoisRingTwoMul d * x =
      verschiebung (lengthOneRingEquiv.symm d * TruncatedWittVector.frobenius x) := by
    rw [galoisRingTwoMul, verschiebung_mul_frobenius]
  have hc0 : (lengthOneRingEquiv.symm d * TruncatedWittVector.frobenius x).coeff 0 =
      d * x.coeff 0 ^ 2 := by
    rw [← lengthOneRingEquiv_apply (p := 2) (R := F), map_mul, RingEquiv.apply_symm_apply,
      lengthOneRingEquiv_apply, ← frobeniusEnd_truncate_succ_eq_frobenius, coeff_frobeniusEnd,
      coeff_truncate]
    rfl
  ext i; fin_cases i
  · change (galoisRingTwoMul d * x).coeff 0 = (galoisRingTwoMul (d * x.coeff 0 ^ 2)).coeff 0
    rw [h1, coeff_verschiebung_zero, coeff_zero_galoisRingTwoMul]
  · change (galoisRingTwoMul d * x).coeff (0 : Fin 1).succ = (galoisRingTwoMul _).coeff 1
    rw [h1, coeff_verschiebung_succ, hc0, coeff_one_galoisRingTwoMul]

private lemma eq_teichmullerTwo_add_galoisRingTwoMul [CharP F 2]
    (x : TruncatedWittVector 2 2 F) :
    x = teichmullerTwo (x.coeff 0) + galoisRingTwoMul (x.coeff 1) := by
  ext i; fin_cases i
  · change x.coeff 0 = (teichmullerTwo (x.coeff 0) + galoisRingTwoMul (x.coeff 1)).coeff 0
    rw [coeff_zero_add_two, coeff_zero_teichmullerTwo, coeff_zero_galoisRingTwoMul, add_zero]
  · change x.coeff 1 = (teichmullerTwo (x.coeff 0) + galoisRingTwoMul (x.coeff 1)).coeff 1
    rw [coeff_one_add_two, coeff_one_teichmullerTwo, coeff_one_galoisRingTwoMul,
      coeff_zero_galoisRingTwoMul, mul_zero, zero_add, add_zero]

theorem coeff_one_mul_two [CharP F 2] (x y : TruncatedWittVector 2 2 F) :
    (x * y).coeff 1 = x.coeff 0 ^ 2 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ 2 := by
  conv_lhs =>
    rw [eq_teichmullerTwo_add_galoisRingTwoMul x, eq_teichmullerTwo_add_galoisRingTwoMul y]
  rw [add_mul, mul_add, mul_add, ← teichmullerTwo_mul, mul_comm (teichmullerTwo (x.coeff 0))]
  simp_rw [galoisRingTwoMul_mul, coeff_zero_teichmullerTwo, coeff_zero_galoisRingTwoMul]
  have hg0 : galoisRingTwoMul (x.coeff 1 * (0 : F) ^ 2) = 0 := by
    rw [zero_pow two_ne_zero, mul_zero]; ext i; fin_cases i <;> simp
  rw [hg0, add_zero]
  simp only [coeff_one_add_two, coeff_one_teichmullerTwo, coeff_one_galoisRingTwoMul,
    coeff_zero_add_two, coeff_zero_teichmullerTwo, coeff_zero_galoisRingTwoMul,
    zero_add, add_zero, mul_zero, mul_comm (y.coeff 1)]

end WittCharTwoMul

/-- Canonical ring homomorphism `ZMod 4 →+* TruncatedWittVector 2 2 F` when `[CharP F 2]`. -/
noncomputable def zmodFourRingHom (F : Type*) [CommRing F] [CharP F 2] :
    ZMod 4 →+* TruncatedWittVector 2 2 F :=
  (TruncatedWittVector.map (ZMod.castHom (dvd_refl 2) F)).comp
    (TruncatedWittVector.zmodEquivTrunc 2 2).toRingHom

lemma coeff_zero_zmodFourRingHom {F : Type*} [CommRing F] [CharP F 2] (a : ZMod 4) :
    (zmodFourRingHom F a).coeff 0 = ZMod.castHom (by decide : 2 ∣ 4) F a := by
  let f : ZMod 4 →+* F := (TruncatedWittVector.constantCoeff 2 2 F).comp (zmodFourRingHom F)
  exact DFunLike.congr_fun (Subsingleton.elim f (ZMod.castHom (by decide : 2 ∣ 4) F)) a

end WittCharTwo

section BasicGR4

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

lemma zmod4_two_mul_self (z : ZMod 4) : (2 : ZMod 4) * z + (2 : ZMod 4) * z = 0 := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> decide

lemma zmod4_two_mul_two_mul (z : ZMod 4) : (2 : ZMod 4) * ((2 : ZMod 4) * z) = 0 := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> decide

lemma zmod4_two_mul_sub (x y : ZMod 4) :
    (2 : ZMod 4) * x - (2 : ZMod 4) * y = (2 : ZMod 4) * x + (2 : ZMod 4) * y := by
  have hy : -(2 : ZMod 4) * y = (2 : ZMod 4) * y := by
    rcases zmod4_cases y with rfl | rfl | rfl | rfl <;> decide
  rw [sub_eq_add_neg, ← neg_mul, hy]

variable {n : ℕ}

/-- The canonical mod-`2` reduction ring homomorphism `GR(4, n) →+* GF(2^n)`. -/
def modTwo (n : ℕ) : GR4 n →+* GF2 n where
  toFun x := x.coeff 0
  map_one' := coeff_zero_one_two
  map_mul' := coeff_zero_mul_two
  map_zero' := coeff_zero 2 2 (GF2 n) 0
  map_add' := coeff_zero_add_two

lemma modTwo_def (x : GR4 n) : modTwo n x = x.coeff 0 := rfl

lemma modTwo_apply (x : GR4 n) : modTwo n x = x.coeff 0 := rfl

@[simp]
lemma modTwo_teichmullerTwo (a : GF2 n) : modTwo n (teichmullerTwo a) = a :=
  coeff_zero_teichmullerTwo a

@[simp]
lemma modTwo_two_mul (x : GR4 n) : modTwo n (2 * x) = 0 :=
  coeff_zero_two_mul x

/-- Two elements of `GR(4, n)` have the same mod-`2` projection if and only if their multiples
by `2` are equal. -/
lemma two_mul_eq_two_mul_iff (x y : GR4 n) :
    (2 : GR4 n) * x = (2 : GR4 n) * y ↔ modTwo n x = modTwo n y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (coeff 1) h
    rw [coeff_one_two_mul, coeff_one_two_mul] at h1
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hinj : Function.Injective (fun t : GF2 n ↦ t ^ 2) := by
      simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GF2 n)).injective
    exact hinj h1
  · ext i; fin_cases i
    · change ((2 : GR4 n) * x).coeff 0 = ((2 : GR4 n) * y).coeff 0
      rw [coeff_zero_two_mul, coeff_zero_two_mul]
    · change ((2 : GR4 n) * x).coeff 1 = ((2 : GR4 n) * y).coeff 1
      rw [coeff_one_two_mul, coeff_one_two_mul]
      exact congrArg (· ^ 2) h

/-- Multiplying `teichmullerTwo a` by `2` is additive in `a : GF2 n`. -/
lemma two_mul_teichmullerTwo_add (a b : GF2 n) :
    (2 : GR4 n) * teichmullerTwo (a + b) =
      (2 : GR4 n) * teichmullerTwo a + (2 : GR4 n) * teichmullerTwo b := by
  rw [two_mul_teichmullerTwo, two_mul_teichmullerTwo, two_mul_teichmullerTwo,
    ← galoisRingTwoMul_add, add_sq', mul_assoc 2 a b, two_mul (a * b),
    CharTwo.add_self_eq_zero, add_zero]

/-- Equation `(1)` of Section 2.2 (`main.tex:143-148`): every `x : GR4 n` has a unique `2`-adic
Teichmüller representation `x = teichmullerTwo x₀ + 2 * teichmullerTwo x₁` with
`x₀, x₁ : GF2 n`. -/
theorem existsUnique_twoAdic_teichmullerTwo {n : ℕ} (x : GR4 n) :
    ∃! p : GF2 n × GF2 n, x = teichmullerTwo p.1 + 2 * teichmullerTwo p.2 := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hinj : Function.Injective (fun t : GF2 n ↦ t ^ 2) := by
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GF2 n)).injective
  obtain ⟨x₁, hx₁⟩ := Finite.surjective_of_injective hinj (x.coeff 1)
  have hx₁' : x₁ ^ 2 = x.coeff 1 := hx₁
  have hex : x = teichmullerTwo (x.coeff 0) + 2 * teichmullerTwo x₁ := by
    rw [two_mul_teichmullerTwo, hx₁']
    exact eq_teichmullerTwo_add_galoisRingTwoMul x
  refine ⟨(x.coeff 0, x₁), hex, ?_⟩
  rintro ⟨p₀, p₁⟩ hp
  have hp0 : p₀ = x.coeff 0 := by
    have hmod := congrArg (modTwo n) hp
    rw [map_add, modTwo_teichmullerTwo, modTwo_two_mul, add_zero, modTwo_apply] at hmod
    exact hmod.symm
  have hp1 : p₁ = x₁ := by
    have hmul : (2 : GR4 n) * teichmullerTwo p₁ = (2 : GR4 n) * teichmullerTwo x₁ := by
      have hsum : teichmullerTwo (x.coeff 0) + (2 : GR4 n) * teichmullerTwo p₁ =
          teichmullerTwo (x.coeff 0) + (2 : GR4 n) * teichmullerTwo x₁ := by
        calc
          teichmullerTwo (x.coeff 0) + (2 : GR4 n) * teichmullerTwo p₁
            = teichmullerTwo p₀ + (2 : GR4 n) * teichmullerTwo p₁ := by rw [hp0]
          _ = x := hp.symm
          _ = teichmullerTwo (x.coeff 0) + (2 : GR4 n) * teichmullerTwo x₁ := hex
      exact add_left_cancel hsum
    have hmod := (two_mul_eq_two_mul_iff (teichmullerTwo p₁) (teichmullerTwo x₁)).mp hmul
    rw [modTwo_teichmullerTwo, modTwo_teichmullerTwo] at hmod
    exact hmod
  exact Prod.ext hp0 hp1

/-- Cardinality of `GF(2^n)` is `2 ^ n` for `n ≠ 0`. -/
lemma natCard_gf2 {n : ℕ} (hn : n ≠ 0) : Nat.card (GF2 n) = 2 ^ n :=
  GaloisField.card 2 n hn

/-- Cardinality of `GF(2^n)` for any `Fintype` instance is `2 ^ n` (`n ≠ 0`). -/
lemma card_gf2 {n : ℕ} (hn : n ≠ 0) [Fintype (GF2 n)] : Fintype.card (GF2 n) = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, natCard_gf2 hn]

/-- Frobenius identity `a ^ (2 ^ n) = a` in `GF(2^n)` for `n ≠ 0`. -/
lemma gf2_pow_two_pow {n : ℕ} (hn : n ≠ 0) (a : GF2 n) : a ^ (2 ^ n) = a := by
  have : Fintype (GF2 n) := Fintype.ofFinite (GF2 n)
  rw [← card_gf2 hn]
  exact FiniteField.pow_card a

/-- Exponent reduction `x ^ (2 ^ m) = x ^ (2 ^ (m % n))` in `GF(2^n)` (`1 ≤ n`). -/
lemma gf2_pow_two_pow_mod {n : ℕ} (hn : 1 ≤ n) (x : GF2 n) (m : ℕ) :
    x ^ (2 ^ m) = x ^ (2 ^ (m % n)) := by
  have hcard : x ^ (2 ^ n) = x := gf2_pow_two_pow (by omega) x
  have hpow_n : ∀ q : ℕ, x ^ (2 ^ (n * q)) = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hcard]
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hpow_n]

/-- In `GF(2^n)`, `x ^ 2 + 1 ≠ 0` whenever `x ≠ 1`. -/
lemma sq_add_one_ne_zero_of_ne_one {n : ℕ} {x : GF2 n} (hx : x ≠ 1) :
    x ^ 2 + 1 ≠ 0 := by
  have hx1 : x + 1 ≠ 0 := by
    intro h0
    apply hx
    calc
      x = x + 1 + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
      _ = 1 := by rw [h0, zero_add]
  rw [← one_pow (n := 2), ← add_pow_char x 1 2]
  exact pow_ne_zero 2 hx1

/-- Cardinality of `GR(4, n)` is `4 ^ n` for `n ≠ 0`. -/
lemma natCard_gr4 {n : ℕ} (hn : n ≠ 0) : Nat.card (GR4 n) = 4 ^ n := by
  rw [Nat.card_congr (lengthTwoEquivProd (GF2 n)), Nat.card_prod, natCard_gf2 hn, ← mul_pow]
  norm_num

/-- Bijection between the Teichmüller set `teichmullerSet (GF2 n)` and `GF2 n`. -/
noncomputable def teichmullerSetEquiv (n : ℕ) : teichmullerSet (GF2 n) ≃ GF2 n where
  toFun x := modTwo n x.1
  invFun a := ⟨teichmullerTwo a, by rw [teichmullerSet_eq_range]; exact ⟨a, rfl⟩⟩
  left_inv x := by
    have hx : x.1 ∈ Set.range (teichmullerTwo (F := GF2 n)) := by
      rw [← teichmullerSet_eq_range]; exact x.2
    obtain ⟨a, ha⟩ := hx
    apply Subtype.ext
    dsimp only
    rw [← ha, modTwo_teichmullerTwo]
  right_inv a := modTwo_teichmullerTwo a

/-- Cardinality of the Teichmüller set in `GR(4, n)` is `2 ^ n` for `n ≠ 0`. -/
lemma natCard_teichmullerSet {n : ℕ} (hn : n ≠ 0) :
    Nat.card (teichmullerSet (GF2 n)) = 2 ^ n := by
  rw [Nat.card_congr (teichmullerSetEquiv n), natCard_gf2 hn]

/-- Principal unit subgroup `G_A = ker(modTwo n : (GR4 n)ˣ →* (GF2 n)ˣ)` (`main.tex:133`). -/
noncomputable def principalUnitsGR4 (n : ℕ) : Subgroup (GR4 n)ˣ :=
  MonoidHom.ker (Units.map (modTwo n).toMonoidHom)

/-- Section 2.2 unit-group decomposition `GR*(4, n) = G_A ⊗ G_C` (`main.tex:133`):
`(GR4 n)ˣ ≃* (GF2 n)ˣ × principalUnitsGR4 n`. -/
noncomputable def gr4UnitsMulEquiv (n : ℕ) :
    (GR4 n)ˣ ≃* (GF2 n)ˣ × principalUnitsGR4 n :=
  let π : (GR4 n)ˣ →* (GF2 n)ˣ := Units.map (modTwo n).toMonoidHom
  let τ : (GF2 n)ˣ →* (GR4 n)ˣ :=
    Units.map (TruncatedWittVector.teichmuller (p := 2) (n := 2) (R := GF2 n))
  have hπτ : ∀ c : (GF2 n)ˣ, π (τ c) = c := fun c ↦ by
    ext; exact modTwo_teichmullerTwo c.1
  { toFun := fun u ↦ ⟨π u, ⟨u * (τ (π u))⁻¹, by
      rw [principalUnitsGR4, MonoidHom.mem_ker, map_mul, map_inv, hπτ, mul_inv_cancel]⟩⟩
    invFun := fun cp ↦ τ cp.1 * cp.2.1
    left_inv := fun u ↦ by dsimp only; rw [mul_comm (τ (π u)), mul_assoc, inv_mul_cancel, mul_one]
    right_inv := fun ⟨c, ⟨p, hp⟩⟩ ↦ by
      have hp' : π p = 1 := hp
      apply Prod.ext
      · dsimp only; rw [map_mul, hπτ, hp', mul_one]
      · apply Subtype.ext; dsimp only
        rw [map_mul, hπτ, hp', mul_one, mul_comm (τ c) p, mul_assoc, mul_inv_cancel, mul_one]
    map_mul' := fun u v ↦ by
      apply Prod.ext
      · exact map_mul π u v
      · apply Subtype.ext
        simp only [Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_inv]
        ac_rfl }

/-- Cardinality of the cyclic Teichmüller factor `(GF2 n)ˣ` (`G_C`) is `2 ^ n - 1` (`n ≠ 0`). -/
lemma natCard_gf2_units {n : ℕ} (hn : n ≠ 0) : Nat.card (GF2 n)ˣ = 2 ^ n - 1 := by
  rw [Nat.card_units, natCard_gf2 hn]

/-- Cardinality of the principal unit subgroup `principalUnitsGR4 n` (`G_A`) is `2 ^ n`
(`n ≠ 0`). -/
lemma natCard_gr4_principalUnits {n : ℕ} (hn : n ≠ 0) :
    Nat.card (principalUnitsGR4 n) = 2 ^ n := by
  have hc0 : ∀ a : GF2 n, IsUnit ((TruncatedWittVector.mk 2 ![1, a]).coeff 0) :=
    fun _ ↦ by simp
  let e : principalUnitsGR4 n ≃ GF2 n :=
    { toFun := fun u ↦ u.1.1.coeff 1
      invFun := fun a ↦
        ⟨(TruncatedWittVector.isUnit_iff_isUnit_coeff_zero.mpr (hc0 a)).unit, by
          rw [principalUnitsGR4, MonoidHom.mem_ker]
          ext; change modTwo n (TruncatedWittVector.mk 2 ![1, a]) = 1
          simp [modTwo_apply]⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Units.ext; ext i; fin_cases i
        · have hu : modTwo n u.1.1 = 1 := congrArg Units.val u.2
          change (TruncatedWittVector.mk 2 ![1, u.1.1.coeff 1]).coeff 0 = u.1.1.coeff 0
          rw [coeff_mk, Matrix.cons_val_zero, ← modTwo_apply, hu]
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, natCard_gf2 hn]

/-- Cardinality of `(GR4 n)ˣ` is `(2 ^ n - 1) * 2 ^ n` for `n ≠ 0`. -/
lemma natCard_gr4_units {n : ℕ} (hn : n ≠ 0) :
    Nat.card (GR4 n)ˣ = (2 ^ n - 1) * 2 ^ n := by
  rw [Nat.card_congr (gr4UnitsMulEquiv n).toEquiv, Nat.card_prod, natCard_gf2_units hn,
    natCard_gr4_principalUnits hn]

/-- A primitive generator `β` of the cyclic Teichmüller group `G_C` in `GR(4, n)`. -/
noncomputable def teichmullerGen (n : ℕ) : GR4 n :=
  teichmullerTwo (Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))).1

lemma modTwo_teichmullerGen (n : ℕ) :
    modTwo n (teichmullerGen n) =
      (Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))).1 :=
  modTwo_teichmullerTwo _

lemma modTwo_teichmullerGen_ne_zero (n : ℕ) :
    modTwo n (teichmullerGen n) ≠ 0 := by
  rw [modTwo_teichmullerGen]; exact Units.ne_zero _

lemma teichmullerTwo_pow {n : ℕ} (a : GF2 n) (k : ℕ) :
    (teichmullerTwo a) ^ k = teichmullerTwo (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, teichmullerTwo_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]

lemma teichmullerGen_pow (n k : ℕ) :
    (teichmullerGen n) ^ k = teichmullerTwo ((modTwo n (teichmullerGen n)) ^ k) :=
  teichmullerTwo_pow _ k

private lemma gf2_gen_orderOf {n : ℕ} (hn : n ≠ 0) :
    let g := Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))
    (∀ u : (GF2 n)ˣ, u ∈ Subgroup.zpowers g) ∧ orderOf g = 2 ^ n - 1 := by
  have hg := Classical.choose_spec (IsCyclic.exists_generator (α := (GF2 n)ˣ))
  exact ⟨hg, by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, natCard_gf2 hn]⟩

/-- The mod-`2` projection of `teichmullerGen n` has multiplicative order dividing `2 ^ n - 1`
(`1 ≤ n`). -/
lemma modTwo_teichmullerGen_pow_period {n : ℕ} (hn : 1 ≤ n) :
    (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
  obtain ⟨_, hord⟩ := gf2_gen_orderOf (by omega : n ≠ 0)
  have hpow : (Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))) ^ (2 ^ n - 1) = 1 :=
    by rw [← hord, pow_orderOf_eq_one]
  simpa only [modTwo_teichmullerGen, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val hpow

/-- The primitive Teichmüller generator `teichmullerGen n` satisfies `β ^ (2 ^ n - 1) = 1`
(`1 ≤ n`). -/
lemma teichmullerGen_pow_period {n : ℕ} (hn : 1 ≤ n) :
    (teichmullerGen n) ^ (2 ^ n - 1) = 1 := by
  have hgen : teichmullerGen n = teichmullerTwo (modTwo n (teichmullerGen n)) := by
    rw [teichmullerGen, modTwo_teichmullerTwo]
  rw [hgen, teichmullerTwo_pow, modTwo_teichmullerGen_pow_period hn, teichmullerTwo_one]

lemma teichmullerGen_pow_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (teichmullerGen n) ^ (k % (2 ^ n - 1)) = (teichmullerGen n) ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (2 ^ n - 1)]
  rw [pow_add, pow_mul, teichmullerGen_pow_period hn, one_pow, one_mul]

lemma teichmullerGen_val_add {n : ℕ} (hn : 2 ≤ n) (t τ : ZMod (2 ^ n - 1)) :
    (teichmullerGen n) ^ (t + τ).val =
      (teichmullerGen n) ^ t.val * (teichmullerGen n) ^ τ.val := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have : NeZero (2 ^ n - 1) := ⟨by omega⟩
  rw [ZMod.val_add, teichmullerGen_pow_mod (by omega), pow_add]

lemma modTwo_teichmullerGen_val_add {n : ℕ} (hn : 2 ≤ n) (t τ : ZMod (2 ^ n - 1)) :
    (modTwo n (teichmullerGen n)) ^ (t + τ).val =
      (modTwo n (teichmullerGen n)) ^ t.val * (modTwo n (teichmullerGen n)) ^ τ.val := by
  simpa only [map_pow, map_mul] using congrArg (modTwo n) (teichmullerGen_val_add hn t τ)

lemma modTwo_teichmullerGen_pow_ne_one {n k : ℕ} (hn : 1 ≤ n)
    (hk0 : 0 < k) (hk_lt : k < 2 ^ n - 1) :
    (modTwo n (teichmullerGen n)) ^ k ≠ 1 := by
  intro h1
  obtain ⟨_, hord⟩ := gf2_gen_orderOf (by omega : n ≠ 0)
  have hg_pow : (Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))) ^ k = 1 := by
    ext; rw [Units.val_pow_eq_pow_val, Units.val_one, ← modTwo_teichmullerGen n]; exact h1
  have hdvd : 2 ^ n - 1 ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hg_pow
  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hk_lt)

/-- Every nonzero element of `GF(2^n)` (`1 ≤ n`) is a power of `modTwo n (teichmullerGen n)`. -/
lemma exists_pow_modTwo_teichmullerGen {n : ℕ} (hn : 1 ≤ n) {a : GF2 n} (ha : a ≠ 0) :
    ∃ t : Fin (2 ^ n - 1), (modTwo n (teichmullerGen n)) ^ (t : ℕ) = a := by
  classical
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hg, hord⟩ := gf2_gen_orderOf hn0
  let g := Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha))
  have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow_iff.mpr hn0)
  have hposZ : (0 : ℤ) < ((2 ^ n - 1 : ℕ) : ℤ) := by exact_mod_cast hpos
  let r : ℕ := (k % ((2 ^ n - 1 : ℕ) : ℤ)).toNat
  have hr_lt : r < 2 ^ n - 1 := by
    have := Int.emod_nonneg k hposZ.ne'
    have := Int.emod_lt_of_pos k hposZ
    omega
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  have hpow_eq : g ^ k = g ^ r := by
    have hr_int : (r : ℤ) = k % ((2 ^ n - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hposZ.ne')
    rw [← zpow_natCast, hr_int, ← hord, zpow_mod_orderOf]
  simpa only [modTwo_teichmullerGen, Units.val_pow_eq_pow_val, Units.val_mk0] using
    congrArg Units.val (hpow_eq.symm.trans hk)

/-- Any element `γ : GF(2^n)` whose minimal polynomial over `ZMod 2` has degree `n` generates
`GF(2^n)` over `ZMod 2`. -/
lemma mem_adjoin_of_natDegree_minpoly_eq {n : ℕ} (hn : 1 ≤ n) {γ : GF2 n}
    (hdeg : (minpoly (ZMod 2) γ).natDegree = n) (z : GF2 n) :
    z ∈ Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n)) := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  let basisMap : (Fin n → ZMod 2) → K := fun v ↦
    ⟨∑ i : Fin n, algebraMap (ZMod 2) (GF2 n) (v i) * γ ^ i.1,
      Subalgebra.sum_mem K fun i _ ↦ Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K _)
        (Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)⟩
  have hinj : Function.Injective basisMap := fun v₁ v₂ hv ↦ by
    have hval : (∑ i : Fin n, algebraMap (ZMod 2) (GF2 n) (v₁ i - v₂ i) * γ ^ i.1) = 0 := by
      have hsub := sub_eq_zero.mpr (congrArg Subtype.val hv)
      rw [← Finset.sum_sub_distrib] at hsub
      convert hsub using 2 with i; rw [map_sub, sub_mul]
    let p : Polynomial (ZMod 2) := ∑ i : Fin n, Polynomial.C (v₁ i - v₂ i) * Polynomial.X ^ i.1
    have hp_eval : p.eval₂ (algebraMap (ZMod 2) (GF2 n)) γ = 0 := by
      dsimp only [p]; rw [← Polynomial.coe_eval₂RingHom, map_sum]
      convert hval using 2 with i; simp
    have hp_deg : p.natDegree < n := (Polynomial.natDegree_sum_le _ _).trans_lt <| by
      rw [Finset.fold_max_lt]
      exact ⟨hn, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt
        ((Polynomial.natDegree_X_pow_le _).trans_lt i.2)⟩
    have hp0 : p = 0 := by
      by_contra hp_ne
      have := Polynomial.natDegree_le_of_dvd
        (minpoly.dvd (ZMod 2) γ (by rwa [Polynomial.aeval_def])) hp_ne
      omega
    ext i
    have hc : (Polynomial.lcoeff (ZMod 2) i.1) p = 0 := by simp [hp0]
    dsimp only [p] at hc
    rw [map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hji)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hc
    simp only [↓reduceIte] at hc
    exact sub_eq_zero.mp hc
  have hcardK : Fintype.card K = Fintype.card (GF2 n) := by
    have hge : 2 ^ n ≤ Fintype.card K := by
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
        Fintype.card_le_of_injective basisMap hinj
    have hle : Fintype.card K ≤ 2 ^ n := by
      have h := Fintype.card_le_of_injective (Subtype.val : K → GF2 n) Subtype.val_injective
      rwa [card_gf2 (by omega : n ≠ 0)] at h
    rw [card_gf2 (by omega : n ≠ 0)]; exact le_antisymm hle hge
  obtain ⟨⟨y, hy⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card Subtype.val).mpr
    ⟨Subtype.val_injective, hcardK⟩).2 z
  exact hy

end BasicGR4

end

end Papers.arxiv_1101_3398
