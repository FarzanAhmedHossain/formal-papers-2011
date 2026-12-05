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

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Papers.arxiv_1101_3398.LinearSpan

import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Minpoly.Field
import all Papers.arxiv_1101_3398.LinearSpan

/-!
# Basic Primitive Quotient Representation of `GR(4, n)` and LFSR Recurrence Equivalence

This module establishes the Galois ring quotient representation of `GR(4, n)` via basic primitive
polynomials over `ZMod 4` (Section 2.2 of Wenping Ma, `arXiv:1101.3398v1`, `main.tex:121-141`)
and the equivalence between monic characteristic polynomials and periodic LFSR recurrences
(Section 2.3, `main.tex:178-179`):

- `IsPrimitivePolyGF2`: primitive polynomials over `ZMod 2`.
- `IsBasicPrimitiveZ4`: basic primitive polynomials over `ZMod 4` (`f` monic of degree `≥ 1`
  with primitive mod-`2` reduction `polyMod2 f`).
- `isPrimitivePolyGF2_minpoly_modTwo_teichmullerGen`: `minpoly (ZMod 2) (modTwo n β)` is
  primitive of degree `n`.
- `grAbsTrace_nondegenerate`: nondegeneracy of the bilinear trace pairing `(c, z) ↦ Tr_1^n(c * z)`
  on `GR(4, n)`.
- `exists_isBasicPrimitive_quotientEquiv_GR4`: existence of a degree-`n` basic primitive
  polynomial `f : Polynomial (ZMod 4)` lifting `minpoly (ZMod 2) (modTwo n β)` together with a
  ring isomorphism `(ZMod 4)[X] ⧸ Ideal.span {f} ≃+* GR4 n` sending `X` to `teichmullerGen n` and
  scalars `C a` to `zmodFourRingHom (GF2 n) a`.
- `IsPeriodicLFSRRecurrence`, `exists_monic_isCharacteristicPoly_iff_isPeriodicLFSRRecurrence`,
  and `linearSpan_eq_sInf_lfsr`: equivalence between monic characteristic polynomials of degree `d`
  and `d`-stage periodic LFSR recurrences, showing `linearSpan s` equals the shortest LFSR degree.

## Main declarations

- `Papers.arxiv_1101_3398.IsPrimitivePolyGF2`,
  `Papers.arxiv_1101_3398.isPrimitivePolyGF2_def`.
- `Papers.arxiv_1101_3398.IsBasicPrimitiveZ4`,
  `Papers.arxiv_1101_3398.isBasicPrimitiveZ4_def`.
- `Papers.arxiv_1101_3398.isPrimitivePolyGF2_minpoly_modTwo_teichmullerGen`.
- `Papers.arxiv_1101_3398.grAbsTrace_nondegenerate`.
- `Papers.arxiv_1101_3398.exists_isBasicPrimitive_quotientEquiv_GR4`.
- `Papers.arxiv_1101_3398.IsPeriodicLFSRRecurrence`,
  `Papers.arxiv_1101_3398.isPeriodicLFSRRecurrence_def`.
- `Papers.arxiv_1101_3398.exists_monic_isCharacteristicPoly_iff_isPeriodicLFSRRecurrence`,
  `Papers.arxiv_1101_3398.linearSpan_eq_sInf_lfsr`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.2 (`Galois Ring`, `main.tex:121-141`): `IsPrimitivePolyGF2`, `IsBasicPrimitiveZ4`,
    `isPrimitivePolyGF2_minpoly_modTwo_teichmullerGen`, `grAbsTrace_nondegenerate`,
    `exists_isBasicPrimitive_quotientEquiv_GR4`.
  - Section 2.3 (`Linear Span`, `main.tex:178-179`): `IsPeriodicLFSRRecurrence`,
    `exists_monic_isCharacteristicPoly_iff_isPeriodicLFSRRecurrence`, `linearSpan_eq_sInf_lfsr`.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section GaloisRingQuotient

/-- A polynomial `g : Polynomial (ZMod 2)` is primitive if it is monic, irreducible, has degree
`n ≥ 1`, divides `X ^ (2 ^ n - 1) - 1`, and divides no `X ^ k - 1` for `0 < k < 2 ^ n - 1`. -/
def IsPrimitivePolyGF2 (g : Polynomial (ZMod 2)) : Prop :=
  g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧
    g ∣ Polynomial.X ^ (2 ^ g.natDegree - 1) - 1 ∧
    ∀ k : ℕ, 0 < k → k < 2 ^ g.natDegree - 1 → ¬ g ∣ Polynomial.X ^ k - 1

lemma isPrimitivePolyGF2_def (g : Polynomial (ZMod 2)) :
    IsPrimitivePolyGF2 g ↔
      g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧
        g ∣ Polynomial.X ^ (2 ^ g.natDegree - 1) - 1 ∧
        ∀ k : ℕ, 0 < k → k < 2 ^ g.natDegree - 1 → ¬ g ∣ Polynomial.X ^ k - 1 :=
  Iff.rfl

/-- A polynomial `f : Polynomial (ZMod 4)` is basic primitive if it is monic, has degree `≥ 1`,
and its mod-`2` reduction `polyMod2 f` is primitive over `ZMod 2` (Section 2.2). -/
def IsBasicPrimitiveZ4 (f : Polynomial (ZMod 4)) : Prop :=
  f.Monic ∧ 1 ≤ f.natDegree ∧ IsPrimitivePolyGF2 (polyMod2 f)

lemma isBasicPrimitiveZ4_def (f : Polynomial (ZMod 4)) :
    IsBasicPrimitiveZ4 f ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ IsPrimitivePolyGF2 (polyMod2 f) :=
  Iff.rfl

/-- For `1 ≤ n`, the minimal polynomial over `ZMod 2` of `modTwo n (teichmullerGen n)` is
primitive of degree `n`. -/
theorem isPrimitivePolyGF2_minpoly_modTwo_teichmullerGen {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitivePolyGF2 (minpoly (ZMod 2) (modTwo n (teichmullerGen n))) := by
  have hne : 2 ^ n - 1 ≠ 0 := by
    have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega : n ≠ 0) 2
    omega
  have : NeZero (2 ^ n - 1) := ⟨hne⟩
  let α : GF2 n := modTwo n (teichmullerGen n)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  obtain ⟨P, hP_monic, hP_deg, hP_mod, _⟩ := isCharacteristicPoly_grAbsTrace_hensel hn
  have hdeg : (minpoly (ZMod 2) α).natDegree = n := by
    calc
      (minpoly (ZMod 2) α).natDegree = (polyMod2 P).natDegree := by rw [hP_mod]
      _ = P.natDegree := natDegree_polyMod2_of_monic hP_monic
      _ = n := hP_deg
  refine ⟨minpoly.monic hint, minpoly.irreducible hint, hdeg.symm ▸ hn, ?_, ?_⟩
  · rw [hdeg]
    refine minpoly.dvd (ZMod 2) α ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
      modTwo_teichmullerGen_pow_period hn, sub_self]
  · intro k hk0 hk_lt hdvd
    rw [hdeg] at hk_lt
    have h0 : Polynomial.aeval α (Polynomial.X ^ k - 1 : Polynomial (ZMod 2)) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval (ZMod 2) α)
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
      sub_eq_zero] at h0
    exact modTwo_teichmullerGen_pow_ne_one hn hk0 hk_lt h0

/-- Nondegeneracy of the absolute trace pairing `(c, z) ↦ Tr_1^n(c * z)` on `GR(4, n)` (`1 ≤ n`).
-/
lemma grAbsTrace_nondegenerate {n : ℕ} (hn : 1 ≤ n) {z : GR4 n}
    (hz : ∀ c : GR4 n, grAbsTrace n (c * z) = 0) : z = 0 := by
  have hmod_zero : modTwo n z = 0 := by
    have htr0 : ∀ a : GF2 n, gfAbsTrace n (a * modTwo n z) = 0 := by
      intro a
      have h2 := congrArg ((2 : ZMod 4) * ·) (hz (teichmullerTwo a))
      rw [mul_zero, two_mul_grAbsTrace, map_mul, modTwo_teichmullerTwo] at h2
      exact (twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one n _)).mp h2
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
    have h := htr0 (x₀ * (modTwo n z)⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, hx₀] at h
    exact one_ne_zero h
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsurj_sq : Function.Surjective (fun t : GF2 n ↦ t ^ 2) := by
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard2] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GF2 n)).surjective
  obtain ⟨u, hu⟩ := hsurj_sq (z.coeff 1)
  have hu' : u ^ 2 = z.coeff 1 := hu
  have hz_eq : z = 2 * teichmullerTwo u := by
    ext i; fin_cases i
    · change z.coeff 0 = (2 * teichmullerTwo u).coeff 0
      rw [coeff_zero_two_mul, ← modTwo_apply, hmod_zero]
    · change z.coeff 1 = (2 * teichmullerTwo u).coeff 1
      rw [coeff_one_two_mul, coeff_zero_teichmullerTwo, hu']
  have hu0 : u = 0 := by
    have htr0 : ∀ a : GF2 n, gfAbsTrace n (a * u) = 0 := by
      intro a
      have h := hz (teichmullerTwo a)
      rw [hz_eq, mul_left_comm, ← teichmullerTwo_mul, two_mul (teichmullerTwo (a * u)),
        grAbsTrace_add, ← two_mul, two_mul_grAbsTrace, modTwo_teichmullerTwo] at h
      exact (twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one n _)).mp h
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
    have h := htr0 (x₀ * u⁻¹)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, hx₀] at h
    exact one_ne_zero h
  rw [hz_eq, hu0, teichmullerTwo_zero, mul_zero]

private lemma modTwo_eval₂_zmodFourRingHom {n : ℕ} (f : Polynomial (ZMod 4)) (x : GR4 n) :
    modTwo n (f.eval₂ (zmodFourRingHom (GF2 n)) x) =
      (polyMod2 f).eval₂ (algebraMap (ZMod 2) (GF2 n)) (modTwo n x) := by
  have hring : ∀ a : ZMod 4,
      modTwo n (zmodFourRingHom (GF2 n) a) = algebraMap (ZMod 2) (GF2 n) (modTwoZ4 a) :=
    DFunLike.congr_fun
      (Subsingleton.elim ((modTwo n).comp (zmodFourRingHom (GF2 n)))
        ((algebraMap (ZMod 2) (GF2 n)).comp modTwoZ4))
  rw [Polynomial.eval₂_eq_sum_range, map_sum,
    Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) (GF2 n))
      (Nat.lt_succ_of_le (natDegree_polyMod2_le f)) (modTwo n x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, hring, ← coeff_polyMod2]

/-- Quotient-ring characterization of `GR(4, n)` (Section 2.2): for `1 ≤ n`, there exists a
basic primitive polynomial `f : Polynomial (ZMod 4)` of degree `n` lifting
`minpoly (ZMod 2) (modTwo n (teichmullerGen n))` together with a ring isomorphism
`(ZMod 4)[X] ⧸ Ideal.span {f} ≃+* GR4 n` sending `X` to `teichmullerGen n` and `C a` to
`zmodFourRingHom (GF2 n) a`. -/
theorem exists_isBasicPrimitive_quotientEquiv_GR4 {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : Polynomial (ZMod 4)) (e : (Polynomial (ZMod 4) ⧸ Ideal.span {f}) ≃+* GR4 n),
      IsBasicPrimitiveZ4 f ∧ f.natDegree = n ∧
        polyMod2 f = minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ∧
        e (Ideal.Quotient.mk (Ideal.span {f}) Polynomial.X) = teichmullerGen n ∧
        ∀ a : ZMod 4,
          e (Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.C a)) =
            zmodFourRingHom (GF2 n) a := by
  have hneL : 2 ^ n - 1 ≠ 0 := by
    have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega : n ≠ 0) 2
    omega
  have : NeZero (2 ^ n - 1) := ⟨hneL⟩
  obtain ⟨P, hP_monic, hP_deg, hP_mod, hP_char⟩ := isCharacteristicPoly_grAbsTrace_hensel hn
  have hP_bp : IsBasicPrimitiveZ4 P :=
    ⟨hP_monic, by omega, hP_mod ▸ isPrimitivePolyGF2_minpoly_modTwo_teichmullerGen hn⟩
  let emb : ZMod 4 →+* GR4 n := zmodFourRingHom (GF2 n)
  let β : GR4 n := teichmullerGen n
  have hz0 : P.eval₂ emb β = 0 := by
    refine grAbsTrace_nondegenerate hn fun c ↦ ?_
    have hsum :
        grAbsTrace n (c * P.eval₂ emb β) =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k *
              grAbsTrace n
                (c * β ^ ((0 : ZMod (2 ^ n - 1)) + (k : ZMod (2 ^ n - 1))).val) := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, grAbsTrace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm c (emb (P.coeff k)) (β ^ k), grAbsTrace_zmodFourRingHom_mul,
        zero_add, ZMod.val_natCast, teichmullerGen_pow_mod hn]
    rw [hsum]
    exact (isCharacteristicPoly_def _ _).mp (hP_char c) 0
  let I : Ideal (Polynomial (ZMod 4)) := Ideal.span {P}
  let evalHom : Polynomial (ZMod 4) →+* GR4 n := Polynomial.eval₂RingHom emb β
  have hker : ∀ q ∈ I, evalHom q = 0 := by
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul]
    have hP0 : evalHom P = 0 := hz0
    rw [hP0, zero_mul]
  let φ : (Polynomial (ZMod 4) ⧸ I) →+* GR4 n := Ideal.Quotient.lift I evalHom hker
  let repMap : (Fin n → ZMod 4) → (Polynomial (ZMod 4) ⧸ I) := fun v ↦
    Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.1)
  have hrep_bij : Function.Bijective repMap := by
    constructor
    · intro v₁ v₂ hv
      let q₁ : Polynomial (ZMod 4) := ∑ i : Fin n, Polynomial.C (v₁ i) * Polynomial.X ^ i.1
      let q₂ : Polynomial (ZMod 4) := ∑ i : Fin n, Polynomial.C (v₂ i) * Polynomial.X ^ i.1
      have hdvd : P ∣ q₁ - q₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hv)
      have hdeg_lt : ∀ v : Fin n → ZMod 4,
          (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.1).natDegree < n := by
        intro v
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨hn, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((Polynomial.natDegree_X_pow_le _).trans_lt i.2)⟩
      have hdiff_deg : (q₁ - q₂).natDegree < P.natDegree := by
        rw [hP_deg]
        exact (Polynomial.natDegree_sub_le q₁ q₂).trans_lt (max_lt (hdeg_lt v₁) (hdeg_lt v₂))
      have hdiff0 : q₁ - q₂ = 0 := by
        by_contra hne
        exact hP_monic.not_dvd_of_natDegree_lt hne hdiff_deg hdvd
      have hq_eq : q₁ = q₂ := sub_eq_zero.mp hdiff0
      ext i
      have hc := congrArg (fun p : Polynomial (ZMod 4) ↦ p.coeff i.1) hq_eq
      simp only [q₁, q₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hji)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Finset.sum_eq_single i
          (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hji)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
      exact hc
    · intro x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      let r : Polynomial (ZMod 4) := q %ₘ P
      have hP_ne1 : P ≠ 1 := by
        intro h1
        rw [h1, Polynomial.natDegree_one] at hP_deg
        omega
      have hr_deg : r.natDegree < n := by
        rw [← hP_deg]
        exact Polynomial.natDegree_modByMonic_lt q hP_monic hP_ne1
      refine ⟨fun i ↦ r.coeff i.1, ?_⟩
      dsimp only [repMap]
      have hr_sum : (∑ i : Fin n, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1) = r := by
        ext k
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k < n
        · rw [Finset.sum_eq_single ⟨k, hk⟩
            (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hji)
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          intro j _
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.2) hk
      rw [hr_sum, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (Polynomial.dvd_modByMonic_sub q P)
  have hmin_deg : (minpoly (ZMod 2) (modTwo n β)).natDegree = n := by
    calc
      (minpoly (ZMod 2) (modTwo n β)).natDegree = (polyMod2 P).natDegree := by rw [hP_mod]
      _ = P.natDegree := natDegree_polyMod2_of_monic hP_monic
      _ = n := hP_deg
  have hmod_lift : ∀ a : GF2 n, ∃ g : Polynomial (ZMod 4), modTwo n (g.eval₂ emb β) = a := by
    intro a
    have ha_mem := mem_adjoin_of_natDegree_minpoly_eq hn hmin_deg a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha_mem
    obtain ⟨q, hq⟩ := ha_mem
    refine ⟨polyLift2 q, ?_⟩
    rw [modTwo_eval₂_zmodFourRingHom, polyMod2_polyLift2, ← Polynomial.aeval_def]
    exact hq
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsurj_sq : Function.Surjective (fun t : GF2 n ↦ t ^ 2) := by
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hcard2] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GF2 n)).surjective
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨g₁, hg₁⟩ := hmod_lift (modTwo n x)
    let y : GR4 n := x - g₁.eval₂ emb β
    have hy0 : y.coeff 0 = 0 := by
      rw [← modTwo_apply]
      dsimp only [y]
      rw [map_sub, hg₁, sub_self]
    obtain ⟨u, hu⟩ := hsurj_sq (y.coeff 1)
    have hu' : u ^ 2 = y.coeff 1 := hu
    obtain ⟨g₂, hg₂⟩ := hmod_lift u
    have hy_eq : y = 2 * g₂.eval₂ emb β := by
      ext i; fin_cases i
      · change y.coeff 0 = (2 * g₂.eval₂ emb β).coeff 0
        rw [coeff_zero_two_mul, hy0]
      · change y.coeff 1 = (2 * g₂.eval₂ emb β).coeff 1
        rw [coeff_one_two_mul, ← modTwo_apply, hg₂, hu']
    refine ⟨Ideal.Quotient.mk I (g₁ + 2 * g₂), ?_⟩
    dsimp only [φ]
    rw [Ideal.Quotient.lift_mk, map_add, map_mul, map_ofNat]
    change g₁.eval₂ emb β + 2 * g₂.eval₂ emb β = x
    rw [← hy_eq]
    dsimp only [y]
    ring
  have : Fintype (Polynomial (ZMod 4) ⧸ I) :=
    Fintype.ofEquiv (Fin n → ZMod 4) (Equiv.ofBijective repMap hrep_bij)
  have hcard_eq : Fintype.card (Polynomial (ZMod 4) ⧸ I) = Fintype.card (GR4 n) := by
    have hq : Fintype.card (Polynomial (ZMod 4) ⧸ I) = 4 ^ n := by
      rw [Fintype.card_congr (Equiv.ofBijective repMap hrep_bij).symm, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    have hg : Fintype.card (GR4 n) = 4 ^ n := by
      rw [← Nat.card_eq_fintype_card, natCard_gr4 (by omega : n ≠ 0)]
    exact hq.trans hg.symm
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩
  let e : (Polynomial (ZMod 4) ⧸ I) ≃+* GR4 n := RingEquiv.ofBijective φ hbij
  refine ⟨P, e, hP_bp, hP_deg, hP_mod, ?_, fun a ↦ ?_⟩
  · dsimp only [e, φ, evalHom, β]
    rw [RingEquiv.ofBijective_apply, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
  · dsimp only [e, φ, evalHom, emb]
    rw [RingEquiv.ofBijective_apply, Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]

end GaloisRingQuotient

section LFSRRecurrence

/-- A periodic quadriphase sequence `s : ZMod L → ZMod 4` satisfies a periodic LFSR recurrence of
order `d` with feedback coefficients `c : Fin d → ZMod 4` if
`s (t + d) = ∑ k, c k * s (t + k)` for all `t : ZMod L` (Section 2.3). -/
def IsPeriodicLFSRRecurrence {L : ℕ} (d : ℕ) (c : Fin d → ZMod 4)
    (s : QuadriphaseSeq L) : Prop :=
  ∀ t : ZMod L, s (t + (d : ZMod L)) = ∑ k : Fin d, c k * s (t + (k.1 : ZMod L))

lemma isPeriodicLFSRRecurrence_def {L : ℕ} (d : ℕ) (c : Fin d → ZMod 4)
    (s : QuadriphaseSeq L) :
    IsPeriodicLFSRRecurrence d c s ↔
      ∀ t : ZMod L, s (t + (d : ZMod L)) = ∑ k : Fin d, c k * s (t + (k.1 : ZMod L)) :=
  Iff.rfl

/-- A quadriphase sequence `s` admits a monic characteristic polynomial of degree `d` over
`ZMod 4` if and only if `s` satisfies a periodic LFSR recurrence of order `d`. -/
theorem exists_monic_isCharacteristicPoly_iff_isPeriodicLFSRRecurrence {L : ℕ}
    (s : QuadriphaseSeq L) (d : ℕ) :
    (∃ f : Polynomial (ZMod 4), f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f) ↔
      ∃ c : Fin d → ZMod 4, IsPeriodicLFSRRecurrence d c s := by
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  constructor
  · rintro ⟨f, hf_monic, rfl, hchar⟩
    refine ⟨fun k ↦ -f.coeff k.1, fun t ↦ ?_⟩
    have ht := (isCharacteristicPoly_def s f).mp hchar t
    rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hf_monic.leadingCoeff, one_mul] at ht
    have hneg : s (t + (f.natDegree : ZMod L)) =
        -∑ k ∈ Finset.range f.natDegree, f.coeff k * s (t + (k : ZMod L)) :=
      eq_neg_of_add_eq_zero_right ht
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin f.natDegree))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, by ext; rfl⟩)
      fun _ _ ↦ by dsimp only; rw [neg_mul]
  · rintro ⟨c, hc⟩
    let tail : Polynomial (ZMod 4) := ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.1
    let f : Polynomial (ZMod 4) := Polynomial.X ^ d - tail
    have htail_deg_lt : d = 0 ∨ tail.natDegree < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inl rfl
      · right
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hd, fun k _ ↦ ?_⟩
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((Polynomial.natDegree_X_pow_le _).trans_lt k.2)
    have hf_monic : f.Monic := by
      rcases htail_deg_lt with rfl | hlt
      · have htail0 : tail = 0 := Finset.sum_eq_zero fun k _ ↦ k.elim0
        dsimp only [f]
        rw [htail0, pow_zero, sub_zero]
        exact Polynomial.monic_one
      · have hdeg_lt : tail.degree < (Polynomial.X ^ d : Polynomial (ZMod 4)).degree := by
          refine Polynomial.degree_lt_degree ?_
          rw [Polynomial.natDegree_X_pow]
          exact hlt
        exact (Polynomial.monic_X_pow d).sub_of_left hdeg_lt
    have hf_deg : f.natDegree = d := by
      rcases htail_deg_lt with rfl | hlt
      · have htail0 : tail = 0 := Finset.sum_eq_zero fun k _ ↦ k.elim0
        dsimp only [f]
        rw [htail0, pow_zero, sub_zero, Polynomial.natDegree_one]
      · dsimp only [f]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow d
        · rw [Polynomial.natDegree_X_pow]; exact hlt
    refine ⟨f, hf_monic, hf_deg, (isCharacteristicPoly_def s f).mpr fun t ↦ ?_⟩
    rw [hf_deg, Finset.sum_range_succ]
    have hcoeff_d : f.coeff d = 1 := by
      rw [← hf_deg, ← Polynomial.leadingCoeff, hf_monic.leadingCoeff]
    have hsum_tail :
        (∑ k ∈ Finset.range d, f.coeff k * s (t + (k : ZMod L))) =
          -∑ k : Fin d, c k * s (t + (k.1 : ZMod L)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, by ext; rfl⟩)
        fun k hk ↦ ?_
      have hkd : k < d := Finset.mem_range.mp hk
      have hc_k : f.coeff k = -c ⟨k, hkd⟩ := by
        dsimp only [f, tail]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
          zero_sub, Polynomial.finsetSum_coeff]
        congr 1
        rw [Finset.sum_eq_single ⟨k, hkd⟩]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
        · intro j _ hjk
          have hjne : j.1 ≠ k := fun h ↦ hjk (Fin.ext h)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hc_k, neg_mul]
    rw [hsum_tail, hcoeff_d, one_mul, hc t, neg_add_cancel]

/-- The linear span `linearSpan s` equals the minimum order `d` of a periodic LFSR recurrence
generating `s` (Section 2.3). -/
theorem linearSpan_eq_sInf_lfsr {L : ℕ} (s : QuadriphaseSeq L) :
    linearSpan s =
      sInf {d : ℕ | ∃ c : Fin d → ZMod 4, IsPeriodicLFSRRecurrence d c s} := by
  have hset :
      {d : ℕ |
          ∃ f : Polynomial (ZMod 4), f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f} =
        {d : ℕ | ∃ c : Fin d → ZMod 4, IsPeriodicLFSRRecurrence d c s} := by
    ext d
    exact exists_monic_isCharacteristicPoly_iff_isPeriodicLFSRRecurrence s d
  rw [linearSpan_def, hset]

end LFSRRecurrence

end

end Papers.arxiv_1101_3398
