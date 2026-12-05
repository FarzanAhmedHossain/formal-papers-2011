module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Liu, Quan-Hui Yang, "An identity on
   the $2m$-th power mean value of the generalized Gauss sums", arXiv:1107.2470 (v1),
   https://arxiv.org/abs/1107.2470. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Papers.arxiv_1107_2470.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.MulChar.Lemmas
import Papers.arxiv_1107_2470.CharacterSums

/-!
# $2m$-th Power Mean Value of Generalized Quadratic Gauss Sums

This module completes the formalization under standard Lean axioms of the paper
*An identity on the $2m$-th power mean value of the generalized Gauss sums* by Feng Liu and
Quan-Hui Yang (`arXiv:1107.2470v1`). Building on `Papers.arxiv_1107_2470.Defs` and
`Papers.arxiv_1107_2470.CharacterSums`, it proves the exact prime-power $2m$-th power mean value
identity and deduces the general odd square-full identity by induction via the Chinese Remainder
Theorem, together with concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_1107_2470.sum_norm_genGaussSum_prime_pow`: for an odd prime $p$,
  $\alpha \ge 2$, $m \ge 2$, and $\gcd(n, p) = 1$,
  $$\sum_{\chi \bmod p^\alpha} |G(n, \chi; p^\alpha)|^{2m} =
    4^{m-1} \varphi(p^\alpha)^2 p^{(m-1)\alpha}.$$
- `Papers.arxiv_1107_2470.sum_norm_genGaussSum_eq`: for an odd square-full integer $q > 1$,
  $m \ge 2$, and $\gcd(n, q) = 1$,
  $$\sum_{\chi \bmod q} |G(n, \chi; q)|^{2m} =
    4^{(m-1)\omega(q)} q^{m-1} \varphi(q)^2.$$
- `Papers.arxiv_1107_2470.sum_norm_genGaussSum_nine_witness`,
  `Papers.arxiv_1107_2470.sum_norm_genGaussSum_twoTwoFive_witness`: concrete non-vacuity
  witnesses at $q = 3^2 = 9$ and $q = 3^2 \cdot 5^2 = 225$ with $m = 2$ and $n = 1$.

## Source correspondence (`main.tex`, `arXiv:1107.2470v1`)

- Section 2, Lemma 9: `Papers.arxiv_1107_2470.sum_norm_genGaussSum_prime_pow`.
- Section 1 & Section 2, Theorem 1: `Papers.arxiv_1107_2470.sum_norm_genGaussSum_eq`.
-/

public section

namespace Papers.arxiv_1107_2470

open Complex Finset PaperLib
open scoped ArithmeticFunction.omega ComplexConjugate Real

/-! ### Conjugation, norm-squared expansion, and character orthogonality -/

section CharacterReduction

private lemma star_dirichlet_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    starRingEnd ℂ (χ (u : ZMod q)) = χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h1 : starRingEnd ℂ (χ (u : ZMod q)) = χ⁻¹ (u : ZMod q) := MulChar.star_apply' χ u
  have h2 : χ⁻¹ (u : ZMod q) = (χ (u : ZMod q))⁻¹ := MulChar.inv_apply_eq_inv' χ u
  have h3 : χ (u : ZMod q) * χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h1, h2, inv_eq_of_mul_eq_one_right h3]

private lemma star_stdAddChar {q : ℕ} [NeZero q] (y : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar y) = ZMod.stdAddChar (-y) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← (Circle.coe_inv_eq_conj (ZMod.toCircle y)),
    ← AddChar.map_neg_eq_inv]

private lemma star_genGaussSum (n : ℤ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    starRingEnd ℂ (genGaussSum n χ) =
      ∑ b : (ZMod q)ˣ, χ ((b⁻¹ : (ZMod q)ˣ) : ZMod q) *
        ZMod.stdAddChar (-((n : ZMod q) * (b : ZMod q) ^ 2)) := by
  rw [genGaussSum_eq_sum_units, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul, star_dirichlet_unit, star_stdAddChar]

private lemma norm_sq_genGaussSum_primePow {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hα : 1 ≤ α) (n : ℤ) (χ : DirichletCharacter ℂ (p ^ α)) :
    ((‖genGaussSum n χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ u : (ZMod (p ^ α))ˣ,
        χ (u : ZMod (p ^ α)) * primePowUnitExpSum p α n ((u : ZMod (p ^ α)).val : ℤ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, star_genGaussSum, genGaussSum_eq_sum_units,
    Finset.sum_mul_sum, Finset.sum_comm]
  have hshift (b : (ZMod (p ^ α))ˣ) :
      (∑ a : (ZMod (p ^ α))ˣ,
        χ (a : ZMod (p ^ α)) * ZMod.stdAddChar ((n : ZMod (p ^ α)) * (a : ZMod (p ^ α)) ^ 2) *
          (χ ((b⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
            ZMod.stdAddChar (-((n : ZMod (p ^ α)) * (b : ZMod (p ^ α)) ^ 2)))) =
        ∑ u : (ZMod (p ^ α))ˣ,
          χ (u : ZMod (p ^ α)) *
            ZMod.stdAddChar ((n : ZMod (p ^ α)) * (b : ZMod (p ^ α)) ^ 2 *
              ((u : ZMod (p ^ α)) ^ 2 - 1)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight b)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hχ : χ ((u * b : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
        χ ((b⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) = χ (u : ZMod (p ^ α)) := by
      rw [← map_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
    have hadd : ZMod.stdAddChar ((n : ZMod (p ^ α)) *
          ((u * b : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2) *
        ZMod.stdAddChar (-((n : ZMod (p ^ α)) * (b : ZMod (p ^ α)) ^ 2)) =
          ZMod.stdAddChar ((n : ZMod (p ^ α)) * (b : ZMod (p ^ α)) ^ 2 *
            ((u : ZMod (p ^ α)) ^ 2 - 1)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; rw [Units.val_mul]; ring
    simp only [Equiv.coe_mulRight]; rw [← hχ, ← hadd]; ring
  simp_rw [hshift]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [← sum_units_stdAddChar_sq_mul_sub_one hp.two_le hα n ((u : ZMod (p ^ α)).val : ℤ)]
  exact Finset.sum_congr rfl fun b _ ↦ by congr 3; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma sum_pow_eq_sum_pi {α R : Type*} [Fintype α] [CommSemiring R] (f : α → R)
    (m : ℕ) : (∑ a : α, f a) ^ m = ∑ x : Fin m → α, ∏ i, f (x i) := by
  classical
  rw [Finset.sum_pow', Fintype.piFinset_univ]

private lemma sum_norm_sq_pow_eq_sum_pi {p α m : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hα : 1 ≤ α) (n : ℤ) :
    ∑ χ : DirichletCharacter ℂ (p ^ α), ((‖genGaussSum n χ‖ ^ 2 : ℝ) : ℂ) ^ m =
      ((p ^ α).totient : ℂ) * ∑ x : Fin m → (ZMod (p ^ α))ˣ,
        if ∏ i, x i = 1 then
          ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ)
        else 0 := by
  have hterm (χ : DirichletCharacter ℂ (p ^ α)) :
      ((‖genGaussSum n χ‖ ^ 2 : ℝ) : ℂ) ^ m =
        ∑ x : Fin m → (ZMod (p ^ α))ˣ,
          χ ((∏ i, x i : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
            ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ) := by
    rw [norm_sq_genGaussSum_primePow hp hα n χ, sum_pow_eq_sum_pi]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.prod_mul_distrib, Units.coe_prod, map_prod]
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ]
  have h1 : (((∏ i, x i : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) = 1) ↔ ∏ i, x i = 1 := by
    rw [← Units.val_one, Units.ext_iff]
  by_cases hprod : ∏ i, x i = 1
  · rw [ite_eq_left (h1.mpr hprod), ite_eq_left hprod]
  · rw [ite_eq_right (mt h1.mp hprod), ite_eq_right hprod, zero_mul, mul_zero]

end CharacterReduction

/-! ### Partition into exact-power and full-power coordinates -/

section Partition

private def isExactPow (p α : ℕ) (u : (ZMod (p ^ α))ˣ) : Prop :=
  (p ^ (α - 1) : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 ∧
    ¬ (p ^ α : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1

private instance decidableIsExactPow (p α : ℕ) (u : (ZMod (p ^ α))ˣ) :
    Decidable (isExactPow p α u) :=
  inferInstanceAs (Decidable ((p ^ (α - 1) : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 ∧
    ¬ (p ^ α : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1))

private def isFullPow (p α : ℕ) (u : (ZMod (p ^ α))ˣ) : Prop :=
  (p ^ α : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1

private instance decidableIsFullPow (p α : ℕ) (u : (ZMod (p ^ α))ˣ) :
    Decidable (isFullPow p α u) :=
  inferInstanceAs (Decidable ((p ^ α : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1))

private noncomputable def momentTerm (p α m k : ℕ) [NeZero (p ^ α)] (n : ℤ) : ℂ :=
  ∑ x : Fin m → (ZMod (p ^ α))ˣ,
    if ∏ i, x i = 1 ∧ (∀ i : Fin m, (i : ℕ) < k → isExactPow p α (x i)) ∧
        (∀ i : Fin m, k ≤ (i : ℕ) → isFullPow p α (x i)) then
      ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ)
    else 0

private lemma sum_ite_bij {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q] {f : α → M} {g : β → M}
    (φ : α → β) (hmap : ∀ a, P a → Q (φ a))
    (hinj : ∀ a₁ a₂, P a₁ → P a₂ → φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b, Q b → ∃ a, P a ∧ φ a = b) (hval : ∀ a, P a → f a = g (φ a)) :
    (∑ a : α, if P a then f a else 0) = ∑ b : β, if Q b then g b else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ φ a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap a (Finset.mem_filter.mp ha).2⟩)
    (fun a₁ ha₁ a₂ ha₂ h ↦ hinj a₁ a₂ (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2 h)
    (fun b hb ↦ let ⟨a, ha, heq⟩ := hsurj b (Finset.mem_filter.mp hb).2
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, heq⟩)
    (fun a ha ↦ hval a (Finset.mem_filter.mp ha).2)

private lemma unit_val_bounds {p α : ℕ} [NeZero (p ^ α)] (hp3 : 3 ≤ p) (hα : 1 ≤ α)
    (u : (ZMod (p ^ α))ˣ) :
    1 ≤ ((u : ZMod (p ^ α)).val : ℤ) ∧ ((u : ZMod (p ^ α)).val : ℤ) ≤ (p ^ α : ℤ) - 1 := by
  have hq : 3 ≤ p ^ α := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have : Nontrivial (ZMod (p ^ α)) := ZMod.nontrivial_iff.mpr (by omega)
  have hpos : 0 < (u : ZMod (p ^ α)).val :=
    Nat.pos_of_ne_zero fun h0 ↦ Units.ne_zero u ((ZMod.val_eq_zero _).mp h0)
  have hlt : ((u : ZMod (p ^ α)).val : ℤ) < (p ^ α : ℤ) := by exact_mod_cast ZMod.val_lt _
  omega

private noncomputable def permOfSubset {m : ℕ} (S : Finset (Fin m)) : Fin m ≃ Fin m :=
  let e1 : {i : Fin m // i ∈ S} ≃ Fin S.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe S))
  let e2 : {i : Fin m // i ∉ S} ≃ Fin (m - S.card) :=
    (Fintype.equivFin _).trans
      (finCongr (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]))
  have hcard : S.card + (m - S.card) = m := Nat.add_sub_of_le (by simpa using S.card_le_univ)
  (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr e1 e2).trans (finSumFinEquiv.trans (finCongr hcard)))

private lemma permOfSubset_lt_iff {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    ((permOfSubset S i : Fin m) : ℕ) < S.card ↔ i ∈ S := by
  classical
  by_cases hi : i ∈ S
  · have hs : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.sumCompl (· ∈ S)).injective (by rw [Equiv.apply_symm_apply]; rfl)
    dsimp only [permOfSubset]
    simp only [Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inl, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
    exact iff_of_true (by simpa [Fintype.card_coe] using ((Fintype.equivFin S) ⟨i, hi⟩).isLt) hi
  · have hs : (Equiv.sumCompl (· ∈ S)).symm i = Sum.inr ⟨i, hi⟩ :=
      (Equiv.sumCompl (· ∈ S)).injective (by rw [Equiv.apply_symm_apply]; rfl)
    dsimp only [permOfSubset]
    simp only [Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply,
      Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact iff_of_false (by omega) hi

private lemma sum_pi_eq_sum_choose_momentTerm {p α m : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) {n : ℤ} (hn : Int.gcd n p = 1) :
    (∑ x : Fin m → (ZMod (p ^ α))ˣ,
      if ∏ i, x i = 1 then
        ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ)
      else 0) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * momentTerm p α m k n := by
  have hpart (x : Fin m → (ZMod (p ^ α))ˣ) :
      (if ∏ i, x i = 1 then
        ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ) else 0) =
        ∑ S : Finset (Fin m),
          if ∏ i, x i = 1 ∧ (∀ i ∈ S, isExactPow p α (x i)) ∧
              (∀ i ∉ S, isFullPow p α (x i)) then
            ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ) else 0 := by
    by_cases hvalid : ∀ i, isExactPow p α (x i) ∨ isFullPow p α (x i)
    · let S₀ : Finset (Fin m) := Finset.univ.filter (fun i ↦ isExactPow p α (x i))
      have hS1 : ∀ i ∈ S₀, isExactPow p α (x i) := fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hS2 : ∀ i ∉ S₀, isFullPow p α (x i) := fun i hi ↦
        (hvalid i).resolve_left fun hx ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
      symm; rw [Finset.sum_eq_single S₀]
      · by_cases hprod : ∏ i, x i = 1
        · rw [ite_eq_left hprod, ite_eq_left ⟨hprod, hS1, hS2⟩]
        · rw [ite_eq_right hprod, ite_eq_right (fun h ↦ hprod h.1)]
      · intro S _ hSne; refine ite_eq_right_iff.mpr fun ⟨_, h1, h2⟩ ↦ False.elim (hSne ?_)
        ext i; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi ↦ h1 i hi, fun hx ↦ by by_contra hi; exact hx.2 (h2 i hi)⟩
      · intro h; exact absurd (Finset.mem_univ S₀) h
    · push Not at hvalid; obtain ⟨i₀, hne1, hne2⟩ := hvalid
      have hndvd : ¬ (p ^ (α - 1) : ℤ) ∣ ((x i₀ : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 :=
        fun hd ↦ hne1 ⟨hd, hne2⟩
      have hprod0 : (∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (primePowUnitExpSum_eq_zero_of_not_dvd hp hp3 hα hn hndvd)
      conv_lhs => rw [hprod0, ite_self]
      symm; refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hcond : ∏ i, x i = 1 ∧ (∀ i ∈ S, isExactPow p α (x i)) ∧
          (∀ i ∉ S, isFullPow p α (x i))
      · exfalso; by_cases hi₀ : i₀ ∈ S
        · exact hne1 (hcond.2.1 i₀ hi₀)
        · exact hne2 (hcond.2.2 i₀ hi₀)
      · exact ite_eq_right hcond
  simp_rw [hpart]; rw [Finset.sum_comm]
  have hS_eq (S : Finset (Fin m)) :
      (∑ x : Fin m → (ZMod (p ^ α))ˣ,
        if ∏ i, x i = 1 ∧ (∀ i ∈ S, isExactPow p α (x i)) ∧
            (∀ i ∉ S, isFullPow p α (x i)) then
          ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ) else 0) =
        momentTerm p α m S.card n := by
    let e : Fin m ≃ Fin m := permOfSubset S
    let Φ : (Fin m → (ZMod (p ^ α))ˣ) ≃ (Fin m → (ZMod (p ^ α))ˣ) :=
      { toFun := fun x i ↦ x (e i), invFun := fun y j ↦ y (e.symm j),
        left_inv := fun x ↦ funext fun i ↦ by simp,
        right_inv := fun y ↦ funext fun j ↦ by simp }
    rw [momentTerm, ← Equiv.sum_comp Φ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod_x : (∏ i, Φ x i) = ∏ j, x j := e.prod_comp x
    have hprod_e : (∏ i, primePowUnitExpSum p α n ((Φ x i : ZMod (p ^ α)).val : ℤ)) =
        ∏ j, primePowUnitExpSum p α n ((x j : ZMod (p ^ α)).val : ℤ) :=
      e.prod_comp (fun j ↦ primePowUnitExpSum p α n ((x j : ZMod (p ^ α)).val : ℤ))
    have hiff : (∏ i, Φ x i = 1 ∧ (∀ i ∈ S, isExactPow p α (Φ x i)) ∧
          (∀ i ∉ S, isFullPow p α (Φ x i))) ↔
        (∏ j, x j = 1 ∧ (∀ j : Fin m, (j : ℕ) < S.card → isExactPow p α (x j)) ∧
          (∀ j : Fin m, S.card ≤ (j : ℕ) → isFullPow p α (x j))) := by
      refine and_congr (by rw [hprod_x]) (and_congr ?_ ?_)
      · refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ h (e i) ((permOfSubset_lt_iff S i).mpr hi)⟩
        simpa [Φ] using h (e.symm j)
          (by rw [← permOfSubset_lt_iff S (e.symm j)]; simpa [e] using hj)
      · refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
        · have hnot : e.symm j ∉ S := by
            rw [← permOfSubset_lt_iff S (e.symm j)]; simp only [e, Equiv.apply_symm_apply]; omega
          simpa [Φ] using h (e.symm j) hnot
        · have hnot : ¬ ((e i : Fin m) : ℕ) < S.card := by rwa [permOfSubset_lt_iff S i]
          exact h (e i) (by omega)
    by_cases h1 : ∏ i, Φ x i = 1 ∧ (∀ i ∈ S, isExactPow p α (Φ x i)) ∧
        (∀ i ∉ S, isFullPow p α (Φ x i))
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hprod_e]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hiff.mpr h2))]
  simp_rw [hS_eq]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1))
    (f := fun S ↦ momentTerm p α m S.card n) (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [Fintype.card_fin] using (S.card_le_univ : S.card ≤ Fintype.card (Fin m)))))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = k),
      momentTerm p α m S.card n =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = k),
        momentTerm p α m k n :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Finset.powerset_univ,
    ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Partition

/-! ### Evaluation of `momentTerm p α m k n` -/

section MomentEval

private def bToUnit (q : ℕ) (b : Bool) : (ZMod q)ˣ := if b then 1 else -1

private lemma bToUnit_mem (q : ℕ) (b : Bool) : bToUnit q b = 1 ∨ bToUnit q b = -1 := by
  cases b <;> simp [bToUnit]

private lemma one_ne_neg_one_units {p α : ℕ} (hp3 : 3 ≤ p) (hα : 1 ≤ α) :
    (1 : (ZMod (p ^ α))ˣ) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod (p ^ α)) = 0 := by
    have hval := congrArg Units.val h
    rw [Units.val_one, Units.val_neg, Units.val_one] at hval
    calc (2 : ZMod (p ^ α)) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [← hval]
      _ = 0 := sub_self 1
  have hd := Nat.le_of_dvd zero_lt_two
    ((ZMod.natCast_eq_zero_iff 2 (p ^ α)).mp (by simpa using h2))
  have hge : 3 ≤ p ^ α := le_trans hp3 (Nat.le_self_pow (by omega) p)
  omega

private lemma bToUnit_inj {p α : ℕ} (hp3 : 3 ≤ p) (hα : 1 ≤ α) :
    Function.Injective (bToUnit (p ^ α)) := by
  have hne := one_ne_neg_one_units (α := α) hp3 hα
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [bToUnit]

private lemma isFullPow_iff_eq_one_or_neg_one {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hα : 1 ≤ α) (u : (ZMod (p ^ α))ˣ) :
    isFullPow p α u ↔ u = 1 ∨ u = -1 := by
  have hq : 3 ≤ p ^ α := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hqZ : (3 : ℤ) ≤ (p : ℤ) ^ α := by exact_mod_cast hq
  have h1lt : 1 < p ^ α := by omega
  constructor
  · intro hdvd; rw [isFullPow] at hdvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨hb1, hb2⟩ := unit_val_bounds hp3 hα u
    set a : ℤ := ((u : ZMod (p ^ α)).val : ℤ)
    have hnot_both : ¬ (p : ℤ) ∣ a - 1 ∨ ¬ (p : ℤ) ∣ a + 1 := by
      by_contra! hboth
      have h2 : (p : ℤ) ∣ 2 := by
        simpa [show (a + 1) - (a - 1) = 2 by ring] using dvd_sub hboth.2 hboth.1
      have : (p : ℤ) ≤ 2 := Int.le_of_dvd zero_lt_two h2; omega
    have hprod : (p : ℤ) ^ α ∣ (a - 1) * (a + 1) := by
      simpa [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring] using hdvd
    rcases hnot_both with h | h
    · right
      have hcop : IsCoprime ((p : ℤ) ^ α) (a - 1) := (hpZ.coprime_iff_not_dvd.mpr h).pow_left
      obtain ⟨k, hk⟩ : (p : ℤ) ^ α ∣ a + 1 := hcop.dvd_of_dvd_mul_left (by simpa using hprod)
      have hk1 : k = 1 := le_antisymm (by nlinarith) (by nlinarith)
      rw [hk1, mul_one] at hk; have ha_eq : a = (p : ℤ) ^ α - 1 := by linarith
      apply Units.ext
      rw [Units.val_neg, Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod (p ^ α)),
        show ((u : ZMod (p ^ α)).val : ZMod (p ^ α)) = ((a : ℤ) : ZMod (p ^ α)) by simp [a],
        ha_eq, Int.cast_sub, ← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self, Int.cast_one,
        zero_sub]
    · left
      have hcop : IsCoprime ((p : ℤ) ^ α) (a + 1) := (hpZ.coprime_iff_not_dvd.mpr h).pow_left
      obtain ⟨k, hk⟩ : (p : ℤ) ^ α ∣ a - 1 := hcop.dvd_of_dvd_mul_right (by simpa using hprod)
      have hk0 : k = 0 := le_antisymm (by nlinarith) (by nlinarith)
      rw [hk0, mul_zero] at hk; have ha_eq : a = 1 := by linarith
      apply Units.ext
      rw [Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod (p ^ α)),
        show ((u : ZMod (p ^ α)).val : ZMod (p ^ α)) = ((a : ℤ) : ZMod (p ^ α)) by simp [a],
        ha_eq, Int.cast_one]
  · rintro (rfl | rfl)
    · have : Fact (1 < p ^ α) := ⟨h1lt⟩
      rw [isFullPow, Units.val_one, ZMod.val_one (p ^ α)]; norm_num
    · have hneg : (-1 : ZMod (p ^ α)) = ((p ^ α - 1 : ℕ) : ZMod (p ^ α)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [isFullPow, Units.val_neg, Units.val_one, hneg, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨(p ^ α : ℤ) - 2, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring

private lemma prod_one_or_neg_one {G : Type*} [CommMonoid G] [HasDistribNeg G]
    {k : ℕ} (f : Fin k → G) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∏ i, f i) = 1 ∨ (∏ i, f i) = -1 := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    rcases hf 0 with h0 | h0 <;> rcases ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) with ht | ht <;>
      simp [h0, ht]

private lemma momentTerm_zero {p α m : ℕ} [NeZero (p ^ α)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (hm : 1 ≤ m) (n : ℤ) :
    momentTerm p α m 0 n = 2 ^ (m - 1) * ((p ^ α).totient : ℂ) ^ m := by
  have hne := one_ne_neg_one_units (α := α) hp3 (by omega)
  have hinj_b := bToUnit_inj (α := α) hp3 (by omega)
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  let inj (g : Fin (m - 1) → Bool) (i : Fin m) : (ZMod (p ^ α))ˣ :=
    if h : (i : ℕ) < m - 1 then bToUnit (p ^ α) (g ⟨i, h⟩)
    else (∏ j, bToUnit (p ^ α) (g j))⁻¹
  have hinj : Function.Injective inj := fun g₁ g₂ h ↦ funext fun j ↦ hinj_b <| by
    have hj : (e (Fin.castSucc j) : ℕ) < m - 1 := by simp [e]
    simpa [inj, e, hj] using congrFun h (e (Fin.castSucc j))
  have hprod_one (g : Fin (m - 1) → Bool) : (∏ i, inj g i) = 1 := by
    rw [← e.prod_comp (inj g), Fin.prod_univ_castSucc]
    have hc : ∀ j : Fin (m - 1), inj g (e (Fin.castSucc j)) = bToUnit (p ^ α) (g j) :=
      fun j ↦ by simp [inj, e, Fin.is_lt]
    have hl : inj g (e (Fin.last (m - 1))) = (∏ j, bToUnit (p ^ α) (g j))⁻¹ := by simp [inj, e]
    simp_rw [hc, hl, mul_inv_cancel]
  have hfull_g (g : Fin (m - 1) → Bool) (i : Fin m) : isFullPow p α (inj g i) := by
    rw [isFullPow_iff_eq_one_or_neg_one hp hp3 (by omega)]
    by_cases hi : (i : ℕ) < m - 1
    · simpa [inj, hi] using bToUnit_mem (p ^ α) (g ⟨i, hi⟩)
    · rcases prod_one_or_neg_one (fun j ↦ bToUnit (p ^ α) (g j))
          (fun j ↦ bToUnit_mem (p ^ α) (g j)) with hp1 | hp1 <;> simp [inj, hi, hp1]
  have hval_g (g : Fin (m - 1) → Bool) :
      (∏ i, primePowUnitExpSum p α n ((inj g i : ZMod (p ^ α)).val : ℤ)) =
        ((p ^ α).totient : ℂ) ^ m := by
    have hpt (i : Fin m) :
        primePowUnitExpSum p α n ((inj g i : ZMod (p ^ α)).val : ℤ) = ((p ^ α).totient : ℂ) :=
      primePowUnitExpSum_eq_totient_of_dvd hp (by omega) n (hfull_g g i)
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbij := sum_ite_bij (P := fun _ : Fin (m - 1) → Bool ↦ True)
    (Q := fun x : Fin m → (ZMod (p ^ α))ˣ ↦ ∏ i, x i = 1 ∧
      (∀ i : Fin m, (i : ℕ) < 0 → isExactPow p α (x i)) ∧
      (∀ i : Fin m, 0 ≤ (i : ℕ) → isFullPow p α (x i)))
    (f := fun g ↦ ∏ i, primePowUnitExpSum p α n ((inj g i : ZMod (p ^ α)).val : ℤ))
    (g := fun x ↦ ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ))
    inj (fun g _ ↦ ⟨hprod_one g, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun i _ ↦ hfull_g g i⟩)
    (fun g₁ g₂ _ _ h ↦ hinj h)
    (fun x hcond ↦ by
      have hfull : ∀ i, x i = 1 ∨ x i = -1 := fun i ↦
        (isFullPow_iff_eq_one_or_neg_one hp hp3 (by omega) (x i)).mp (hcond.2.2 i (Nat.zero_le _))
      let g : Fin (m - 1) → Bool := fun j ↦ decide (x (e (Fin.castSucc j)) = 1)
      have hb_eval (u : (ZMod (p ^ α))ˣ) (hu : u = 1 ∨ u = -1) :
          bToUnit (p ^ α) (decide (u = 1)) = u := by
        rcases hu with rfl | rfl
        · simp [bToUnit]
        · cases hd : decide ((-1 : (ZMod (p ^ α))ˣ) = 1)
          · rfl
          · exact False.elim (hne.symm (of_decide_eq_true hd))
      refine ⟨g, trivial, funext fun i ↦ ?_⟩
      by_cases hi : (i : ℕ) < m - 1
      · have heq : e (Fin.castSucc ⟨i, hi⟩) = i := Fin.ext rfl
        have hsub : bToUnit (p ^ α) (g ⟨i, hi⟩) = x i := by
          dsimp only [g]; rw [heq]; exact hb_eval (x i) (hfull i)
        simpa [inj, hi] using hsub
      · have heq : e (Fin.last (m - 1)) = i := Fin.ext (by simp [e]; omega)
        have hx_prod : (∏ t : Fin ((m - 1) + 1), x (e t)) = 1 := by
          rw [e.prod_comp x]; exact hcond.1
        rw [Fin.prod_univ_castSucc, heq] at hx_prod
        have hprefix (j : Fin (m - 1)) : bToUnit (p ^ α) (g j) = x (e (Fin.castSucc j)) :=
          hb_eval _ (hfull (e (Fin.castSucc j)))
        have hlast : x i = (∏ j, bToUnit (p ^ α) (g j))⁻¹ := by
          simp_rw [hprefix]; exact eq_inv_of_mul_eq_one_right hx_prod
        simp [inj, hi, hlast])
    (fun _ _ ↦ rfl)
  rw [momentTerm, ← hbij]
  simp only [↓reduceIte, hval_g, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma isExactPow_neg_iff {p α : ℕ} [NeZero (p ^ α)] (_hα : 2 ≤ α) (u : (ZMod (p ^ α))ˣ) :
    isExactPow p α (-u) ↔ isExactPow p α u := by
  have hdvd_full : (p ^ α : ℤ) ∣
      ((((-u : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)).val : ℤ) ^ 2 - 1) -
        (((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sq, sub_self]
  have hdvd_prev : (p ^ (α - 1) : ℤ) ∣
      ((((-u : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)).val : ℤ) ^ 2 - 1) -
        (((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.sub_le α 1))) hdvd_full
  have h1 : (p ^ (α - 1) : ℤ) ∣ (((-u : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 ↔
      (p ^ (α - 1) : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 :=
    ⟨fun h ↦ by simpa using dvd_sub h hdvd_prev, fun h ↦ by simpa using dvd_add hdvd_prev h⟩
  have h2 : (p ^ α : ℤ) ∣ (((-u : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 ↔
      (p ^ α : ℤ) ∣ ((u : ZMod (p ^ α)).val : ℤ) ^ 2 - 1 :=
    ⟨fun h ↦ by simpa using dvd_sub h hdvd_full, fun h ↦ by simpa using dvd_add hdvd_full h⟩
  simp only [isExactPow, h1, h2]

private lemma primePowUnitExpSum_neg {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime) (hα : 1 ≤ α)
    (n : ℤ) (u : (ZMod (p ^ α))ˣ) :
    primePowUnitExpSum p α n (((-u : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)).val : ℤ) =
      primePowUnitExpSum p α n ((u : ZMod (p ^ α)).val : ℤ) := by
  rw [← sum_units_stdAddChar_sq_mul_sub_one hp.two_le hα n,
    ← sum_units_stdAddChar_sq_mul_sub_one hp.two_le hα n]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    congr 3; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sq]

private lemma momentTerm_self_mul_neg_one {p α k : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hα : 2 ≤ α) (hk : 1 ≤ k) (n : ℤ) (η : (ZMod (p ^ α))ˣ) (hη : η = 1 ∨ η = -1) :
    (∑ xL : Fin k → (ZMod (p ^ α))ˣ,
      if (∏ i, xL i) * η = 1 ∧ ∀ i : Fin k, isExactPow p α (xL i) then
        ∏ i, primePowUnitExpSum p α n ((xL i : ZMod (p ^ α)).val : ℤ)
      else 0) = momentTerm p α k k n := by
  have hvac (xL : Fin k → (ZMod (p ^ α))ˣ) :
      ∀ i : Fin k, k ≤ (i : ℕ) → isFullPow p α (xL i) :=
    fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
  rcases hη with rfl | rfl
  · simp only [mul_one, momentTerm]
    refine Finset.sum_congr rfl fun xL _ ↦ ?_
    by_cases h1 : ∏ i, xL i = 1 ∧ ∀ i : Fin k, isExactPow p α (xL i)
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, fun i _ ↦ h1.2 i, hvac xL⟩]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, fun i ↦ h.2.1 i i.isLt⟩)]
  · let i0 : Fin k := ⟨0, hk⟩
    let flip : (Fin k → (ZMod (p ^ α))ˣ) ≃ (Fin k → (ZMod (p ^ α))ˣ) :=
      { toFun := fun xL ↦ Function.update xL i0 (-xL i0)
        invFun := fun xL ↦ Function.update xL i0 (-xL i0)
        left_inv := fun xL ↦ by ext i; by_cases hi : i = i0 <;> simp [hi]
        right_inv := fun xL ↦ by ext i; by_cases hi : i = i0 <;> simp [hi] }
    symm; rw [momentTerm, ← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun xL _ ↦ ?_
    have hflip_prod : (∏ i, flip xL i) = -(∏ i, xL i) := by
      change (∏ i, Function.update xL i0 (-xL i0) i) = -(∏ i, xL i)
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update xL i0 (-xL i0) i)
          (Finset.mem_univ i0), ← Finset.mul_prod_erase Finset.univ xL (Finset.mem_univ i0)]
      simp only [Function.update_self, neg_mul]; congr 2
      exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
    have hflip_p1 : (∏ i, flip xL i) = 1 ↔ (∏ i, xL i) * (-1 : (ZMod (p ^ α))ˣ) = 1 := by
      simp [hflip_prod]
    have hflip_ex : (∀ i, isExactPow p α (flip xL i)) ↔ ∀ i, isExactPow p α (xL i) :=
      forall_congr' fun i ↦ by by_cases hi : i = i0 <;> simp [flip, hi, isExactPow_neg_iff hα]
    have hflip_val :
        (∏ i, primePowUnitExpSum p α n ((flip xL i : ZMod (p ^ α)).val : ℤ)) =
          ∏ i, primePowUnitExpSum p α n ((xL i : ZMod (p ^ α)).val : ℤ) :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : i = i0
        · subst hi; dsimp only [flip, Equiv.coe_fn_mk]
          rw [Function.update_self, primePowUnitExpSum_neg hp (by omega)]
        · dsimp only [flip, Equiv.coe_fn_mk]; rw [Function.update_of_ne hi]
    by_cases h1 : (∏ i, xL i) * (-1 : (ZMod (p ^ α))ˣ) = 1 ∧ ∀ i : Fin k, isExactPow p α (xL i)
    · rw [ite_eq_left ⟨hflip_p1.mpr h1.1, fun i _ ↦ hflip_ex.mpr h1.2 i, hvac (flip xL)⟩,
        ite_eq_left h1, hflip_val]
    · rw [ite_eq_right
          (fun h ↦ h1 ⟨hflip_p1.mp h.1, fun i ↦ (hflip_ex.mp fun j ↦ h.2.1 j j.isLt) i⟩),
        ite_eq_right h1]

private lemma momentTerm_eq_mul_self {p α m k : ℕ} [NeZero (p ^ α)] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) (hk : 1 ≤ k) (hkm : k ≤ m) (n : ℤ) :
    momentTerm p α m k n =
      2 ^ (m - k) * ((p ^ α).totient : ℂ) ^ (m - k) * momentTerm p α k k n := by
  have hne := one_ne_neg_one_units (α := α) hp3 (by omega)
  have hinj_b := bToUnit_inj (α := α) hp3 (by omega)
  let eSplit : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm))
  let Φ : (Fin k → (ZMod (p ^ α))ˣ) × (Fin (m - k) → (ZMod (p ^ α))ˣ) ≃
      (Fin m → (ZMod (p ^ α))ˣ) :=
    { toFun := fun p t ↦ Sum.elim p.1 p.2 (eSplit.symm t)
      invFun := fun x ↦ (fun i ↦ x (eSplit (Sum.inl i)), fun j ↦ x (eSplit (Sum.inr j)))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      right_inv := fun x ↦ funext fun t ↦ by
        rcases h : eSplit.symm t with i | j
        · simp [show t = eSplit (Sum.inl i) by rw [← h, Equiv.apply_symm_apply]]
        · simp [show t = eSplit (Sum.inr j) by rw [← h, Equiv.apply_symm_apply]] }
  rw [momentTerm, ← Equiv.sum_comp Φ, Fintype.sum_prod_type, Finset.sum_comm]
  have hsplit_cond (xL : Fin k → (ZMod (p ^ α))ˣ) (xR : Fin (m - k) → (ZMod (p ^ α))ˣ) :
      (∏ t, Φ (xL, xR) t = 1 ∧
        (∀ t : Fin m, (t : ℕ) < k → isExactPow p α (Φ (xL, xR) t)) ∧
        (∀ t : Fin m, k ≤ (t : ℕ) → isFullPow p α (Φ (xL, xR) t))) ↔
      ((∏ i, xL i) * (∏ j, xR j) = 1 ∧
        (∀ i : Fin k, isExactPow p α (xL i)) ∧
        (∀ j : Fin (m - k), isFullPow p α (xR j))) := by
    have hprod : (∏ t, Φ (xL, xR) t) = (∏ i, xL i) * (∏ j, xR j) := by
      rw [← eSplit.prod_comp (Φ (xL, xR)), Fintype.prod_sum_type]
      congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [Φ]
    have hc1 : (∀ t : Fin m, (t : ℕ) < k → isExactPow p α (Φ (xL, xR) t)) ↔
        ∀ i : Fin k, isExactPow p α (xL i) := by
      refine ⟨fun h i ↦ by simpa [Φ, eSplit] using h (eSplit (Sum.inl i)) (by simp [eSplit]),
        fun h t ht ↦ ?_⟩
      rcases hst : eSplit.symm t with i | j
      · simpa [Φ, show t = eSplit (Sum.inl i) by rw [← hst, Equiv.apply_symm_apply]] using h i
      · have hge : k ≤ (t : ℕ) := by
          simp [show t = eSplit (Sum.inr j) by rw [← hst, Equiv.apply_symm_apply], eSplit]
        omega
    have hc2 : (∀ t : Fin m, k ≤ (t : ℕ) → isFullPow p α (Φ (xL, xR) t)) ↔
        ∀ j : Fin (m - k), isFullPow p α (xR j) := by
      refine ⟨fun h j ↦ by simpa [Φ, eSplit] using h (eSplit (Sum.inr j)) (by simp [eSplit]),
        fun h t ht ↦ ?_⟩
      rcases hst : eSplit.symm t with i | j
      · have hlt : (t : ℕ) < k := by
          simp [show t = eSplit (Sum.inl i) by rw [← hst, Equiv.apply_symm_apply], eSplit]
        omega
      · simpa [Φ, show t = eSplit (Sum.inr j) by rw [← hst, Equiv.apply_symm_apply]] using h j
    simp only [hprod, hc1, hc2]
  have hsplit_prod (xL : Fin k → (ZMod (p ^ α))ˣ) (xR : Fin (m - k) → (ZMod (p ^ α))ˣ) :
      (∏ t, primePowUnitExpSum p α n ((Φ (xL, xR) t : ZMod (p ^ α)).val : ℤ)) =
        (∏ i, primePowUnitExpSum p α n ((xL i : ZMod (p ^ α)).val : ℤ)) *
          (∏ j, primePowUnitExpSum p α n ((xR j : ZMod (p ^ α)).val : ℤ)) := by
    rw [← eSplit.prod_comp (fun t ↦
        primePowUnitExpSum p α n ((Φ (xL, xR) t : ZMod (p ^ α)).val : ℤ)), Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [Φ]
  have houter (xR : Fin (m - k) → (ZMod (p ^ α))ˣ) :
      (∑ xL : Fin k → (ZMod (p ^ α))ˣ,
        if ∏ t, Φ (xL, xR) t = 1 ∧
            (∀ t : Fin m, (t : ℕ) < k → isExactPow p α (Φ (xL, xR) t)) ∧
            (∀ t : Fin m, k ≤ (t : ℕ) → isFullPow p α (Φ (xL, xR) t)) then
          ∏ t, primePowUnitExpSum p α n ((Φ (xL, xR) t : ZMod (p ^ α)).val : ℤ)
        else 0) =
        if ∀ j : Fin (m - k), isFullPow p α (xR j) then
          ((p ^ α).totient : ℂ) ^ (m - k) * momentTerm p α k k n
        else 0 := by
    by_cases hR : ∀ j : Fin (m - k), isFullPow p α (xR j)
    · rw [ite_eq_left hR]
      have hR_one_neg := prod_one_or_neg_one xR fun j ↦
        (isFullPow_iff_eq_one_or_neg_one hp hp3 (by omega) (xR j)).mp (hR j)
      have hR_val : (∏ j, primePowUnitExpSum p α n ((xR j : ZMod (p ^ α)).val : ℤ)) =
          ((p ^ α).totient : ℂ) ^ (m - k) := by
        have hpt (j : Fin (m - k)) :
            primePowUnitExpSum p α n ((xR j : ZMod (p ^ α)).val : ℤ) = ((p ^ α).totient : ℂ) :=
          primePowUnitExpSum_eq_totient_of_dvd hp (by omega) n (hR j)
        simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hrew (xL : Fin k → (ZMod (p ^ α))ˣ) :
          (if ∏ t, Φ (xL, xR) t = 1 ∧
              (∀ t : Fin m, (t : ℕ) < k → isExactPow p α (Φ (xL, xR) t)) ∧
              (∀ t : Fin m, k ≤ (t : ℕ) → isFullPow p α (Φ (xL, xR) t)) then
            ∏ t, primePowUnitExpSum p α n ((Φ (xL, xR) t : ZMod (p ^ α)).val : ℤ) else 0) =
            (if (∏ i, xL i) * (∏ j, xR j) = 1 ∧ ∀ i : Fin k, isExactPow p α (xL i) then
              ∏ i, primePowUnitExpSum p α n ((xL i : ZMod (p ^ α)).val : ℤ) else 0) *
              ((p ^ α).totient : ℂ) ^ (m - k) := by
        by_cases h1 : (∏ i, xL i) * (∏ j, xR j) = 1 ∧ ∀ i : Fin k, isExactPow p α (xL i)
        · rw [ite_eq_left ((hsplit_cond xL xR).mpr ⟨h1.1, h1.2, hR⟩), ite_eq_left h1, hsplit_prod,
            hR_val]
        · rw [ite_eq_right (fun h ↦ h1 ⟨((hsplit_cond xL xR).mp h).1,
            ((hsplit_cond xL xR).mp h).2.1⟩), ite_eq_right h1, zero_mul]
      simp_rw [hrew, ← Finset.sum_mul,
        momentTerm_self_mul_neg_one hp hα hk n (∏ j, xR j) hR_one_neg, mul_comm]
    · rw [ite_eq_right hR]
      exact Finset.sum_eq_zero fun xL _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((hsplit_cond xL xR).mp h).2.2 hR
  simp_rw [houter]
  have hbij := sum_ite_bij (P := fun _ : Fin (m - k) → Bool ↦ True)
    (Q := fun xR : Fin (m - k) → (ZMod (p ^ α))ˣ ↦ ∀ j : Fin (m - k), isFullPow p α (xR j))
    (f := fun _ ↦ ((p ^ α).totient : ℂ) ^ (m - k) * momentTerm p α k k n)
    (g := fun _ ↦ ((p ^ α).totient : ℂ) ^ (m - k) * momentTerm p α k k n)
    (fun g j ↦ bToUnit (p ^ α) (g j))
    (fun g _ j ↦ (isFullPow_iff_eq_one_or_neg_one hp hp3 (by omega) _).mpr
      (bToUnit_mem (p ^ α) (g j)))
    (fun _ _ _ _ h ↦ funext fun j ↦ hinj_b (congrFun h j))
    (fun xR hxR ↦ ⟨fun j ↦ decide (xR j = 1), trivial, funext fun j ↦ by
      dsimp only
      rcases (isFullPow_iff_eq_one_or_neg_one hp hp3 (by omega) (xR j)).mp (hxR j) with h1 | h1
      · rw [h1]; simp [bToUnit]
      · rw [h1]; cases hd : decide ((-1 : (ZMod (p ^ α))ˣ) = 1)
        · rfl
        · exact False.elim (hne.symm (of_decide_eq_true hd))⟩)
    (fun _ _ ↦ rfl)
  rw [← hbij]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

/-! ### Self-moment `momentTerm p α k k n` via `tpSum` -/

private lemma prod_add_sq_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a b : ι → R) {H : R} (hH : H ^ 2 = 0) :
    (∏ i : ι, (a i * H + b i)) =
      (∏ i : ι, b i) + H * ∑ i : ι, a i * ∏ j ∈ Finset.univ.erase i, b j := by
  rw [Finset.prod_add]
  have hsplit : (Finset.univ : Finset (Finset ι)) =
      insert ∅ (Finset.univ.filter (fun T : Finset ι ↦ 1 ≤ T.card)) := by
    ext T; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    rcases Nat.eq_zero_or_pos T.card with h0 | h1
    · left; exact Finset.card_eq_zero.mp h0
    · right; exact h1
  have h1mem : (Finset.univ.filter (fun T : Finset ι ↦ T.card = 1)) ⊆
      Finset.univ.filter (fun T : Finset ι ↦ 1 ≤ T.card) := fun T hT ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢; omega
  rw [Finset.powerset_univ, hsplit, Finset.sum_insert (by simp)]
  have hzero : ∀ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 1 ≤ T.card) \
      Finset.univ.filter (fun T : Finset ι ↦ T.card = 1),
      (∏ i ∈ T, a i * H) * ∏ i ∈ Finset.univ \ T, b i = 0 := fun T hT ↦ by
    have hge2 : 2 ≤ T.card := by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hT; omega
    have hpow : H ^ T.card = 0 := by
      rw [show T.card = 2 + (T.card - 2) by omega, pow_add, hH, zero_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hpow, mul_zero, zero_mul]
  rw [← Finset.sum_sdiff h1mem, Finset.sum_eq_zero hzero, zero_add]
  have h0 : (∏ i ∈ (∅ : Finset ι), a i * H) * ∏ i ∈ Finset.univ \ (∅ : Finset ι), b i =
      ∏ i : ι, b i := by simp
  have h1 : H * ∑ i : ι, a i * ∏ j ∈ Finset.univ.erase i, b j =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.card = 1),
        (∏ i ∈ T, a i * H) * ∏ i ∈ Finset.univ \ T, b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ ({i} : Finset ι)) (fun i _ ↦ by simp)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun T hT ↦ let ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
        ⟨i, Finset.mem_univ i, hi.symm⟩)
      (fun i _ ↦ by simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]; ring)
  rw [h0, ← h1]

private def signInt (b : Bool) : ℤ := if b then 1 else -1

private lemma signInt_sq (b : Bool) : signInt b ^ 2 = 1 := by
  cases b <;> norm_num [signInt]

private lemma sum_ite_fin_bool_prod_eq_one (k : ℕ) (hk : 1 ≤ k) :
    (∑ b : Fin k → Bool, if (∏ i, signInt (b i)) = 1 then (1 : ℂ) else 0) = 2 ^ (k - 1) := by
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (Nat.sub_add_cancel hk)
  let f (b₀ : Fin (k - 1) → Bool) (i : Fin k) : Bool :=
    if h : (i : ℕ) < k - 1 then b₀ ⟨i, h⟩ else decide ((∏ j, signInt (b₀ j)) = 1)
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ funext fun j ↦ by
    have hj : (e (Fin.castSucc j) : ℕ) < k - 1 := by simp [e]
    simpa [f, e, hj] using congrFun h (e (Fin.castSucc j))
  have hf_mem (b₀ : Fin (k - 1) → Bool) : (∏ i, signInt (f b₀ i)) = 1 := by
    rw [← e.prod_comp (fun i ↦ signInt (f b₀ i)), Fin.prod_univ_castSucc]
    have hc : ∀ j : Fin (k - 1), signInt (f b₀ (e (Fin.castSucc j))) = signInt (b₀ j) :=
      fun j ↦ by simp [f, e, Fin.is_lt]
    have hl : signInt (f b₀ (e (Fin.last (k - 1)))) =
        signInt (decide ((∏ j, signInt (b₀ j)) = 1)) := by simp [f, e]
    simp_rw [hc, hl]
    rcases prod_one_or_neg_one (fun j ↦ signInt (b₀ j))
        (fun j ↦ by cases b₀ j <;> simp [signInt]) with hp | hp <;> rw [hp] <;> simp [signInt]
  have himage : Finset.univ.image f = Finset.univ.filter (fun b : Fin k → Bool ↦
      (∏ i, signInt (b i)) = 1) := by
    ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨by rintro ⟨b₀, rfl⟩; exact hf_mem b₀, fun hb ↦ ⟨fun j ↦ b (e (Fin.castSucc j)), ?_⟩⟩
    ext i; by_cases hi : (i : ℕ) < k - 1
    · have heq : e (Fin.castSucc ⟨i, hi⟩) = i := Fin.ext rfl
      have hsub : f (fun j ↦ b (e (Fin.castSucc j))) i = b (e (Fin.castSucc ⟨i, hi⟩)) := by
        simp [f, hi]
      rw [hsub, heq]
    · have heq : e (Fin.last (k - 1)) = i := Fin.ext (by simp [e]; omega)
      have hprod : (∏ t : Fin ((k - 1) + 1), signInt (b (e t))) = 1 := by
        rw [e.prod_comp (fun i ↦ signInt (b i))]; exact hb
      rw [Fin.prod_univ_castSucc, heq] at hprod
      rcases prod_one_or_neg_one (fun j ↦ signInt (b (e (Fin.castSucc j))))
          (fun j ↦ by cases b (e (Fin.castSucc j)) <;> simp [signInt]) with hp | hp
      · rw [hp, one_mul] at hprod
        have hbt : b i = true := by cases hb' : b i <;> simp_all [signInt]
        simp [f, hi, hp, hbt]
      · rw [hp] at hprod
        have hbf : b i = false := by cases hb' : b i <;> simp_all [signInt]
        simp [f, hi, hp, hbf]
  rw [Finset.sum_boole, ← himage, Finset.card_image_of_injective Finset.univ hf_inj,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]

private lemma exactPair_unit_props {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hα : 2 ≤ α)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) (b : Bool) :
    let a : ℤ := (r : ℤ) * (p ^ (α - 1) : ℤ) + signInt b
    1 ≤ a ∧ a ≤ (p ^ α : ℤ) - 1 ∧ Nat.Coprime a.toNat (p ^ α) ∧
      ((p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1) ∧ (¬ (p ^ α : ℤ) ∣ a ^ 2 - 1) := by
  intro a
  have hpow_ge : (3 : ℤ) ≤ (p ^ (α - 1) : ℤ) := by
    exact_mod_cast le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hpow_eq : (p ^ α : ℤ) = (p : ℤ) * (p ^ (α - 1) : ℤ) := by
    have : p ^ α = p * p ^ (α - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    exact_mod_cast this
  have hε : signInt b = 1 ∨ signInt b = -1 := by cases b <;> simp [signInt]
  have hr2' : (r : ℤ) ≤ (p : ℤ) - 1 := by omega
  have ha1 : 1 ≤ a := by rcases hε with h | h <;> nlinarith
  have ha2 : a ≤ (p ^ α : ℤ) - 1 := by rcases hε with h | h <;> nlinarith
  have hnot_dvd_p : ¬ (p : ℤ) ∣ a := fun hd ↦ by
    have hpd : (p : ℤ) ∣ (r : ℤ) * (p ^ (α - 1) : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) _
    have hpe : (p : ℤ) ∣ signInt b := by simpa [a] using dvd_sub hd hpd
    have hle : (p : ℤ) ≤ 1 := by
      rcases hε with h | h <;> rw [h] at hpe
      · exact Int.le_of_dvd zero_lt_one hpe
      · exact Int.le_of_dvd zero_lt_one (dvd_neg.mp hpe)
    omega
  have hcop : Nat.Coprime a.toNat (p ^ α) := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ hnot_dvd_p ?_).symm.pow_right α
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)] at hd; exact hd
  have hsq_eq : a ^ 2 - 1 =
      (p ^ (α - 1) : ℤ) * (2 * signInt b * (r : ℤ) + (r : ℤ) ^ 2 * (p ^ (α - 1) : ℤ)) := by
    have hεsq : signInt b ^ 2 = 1 := signInt_sq b
    have hrew : a ^ 2 - 1 = (p ^ (α - 1) : ℤ) *
        (2 * signInt b * (r : ℤ) + (r : ℤ) ^ 2 * (p ^ (α - 1) : ℤ)) + (signInt b ^ 2 - 1) := by
      dsimp only [a]; ring
    rw [hrew, hεsq, sub_self, add_zero]
  have hndvd2 : ¬ (p ^ α : ℤ) ∣ a ^ 2 - 1 := by
    rintro ⟨k, hk⟩
    have hmul : (p ^ (α - 1) : ℤ) * (2 * signInt b * (r : ℤ) +
        (r : ℤ) ^ 2 * (p ^ (α - 1) : ℤ)) = (p ^ (α - 1) : ℤ) * ((p : ℤ) * k) := by
      rw [← hsq_eq, hk, hpow_eq]; ring
    have hcancel := mul_left_cancel₀ (by omega : (p ^ (α - 1) : ℤ) ≠ 0) hmul
    have hpd1 : (p : ℤ) ∣ (r : ℤ) ^ 2 * (p ^ (α - 1) : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) _
    have hpd2 : (p : ℤ) ∣ 2 * signInt b * (r : ℤ) := by simpa using dvd_sub ⟨k, hcancel⟩ hpd1
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ by have := Int.le_of_dvd zero_lt_two h; omega
    have hnots : ¬ (p : ℤ) ∣ signInt b := by
      rcases hε with h | h <;> rw [h]
      · exact fun h1 ↦ by have := Int.le_of_dvd zero_lt_one h1; omega
      · exact fun h1 ↦ by have := Int.le_of_dvd zero_lt_one (dvd_neg.mp h1); omega
    have hp_r : (p : ℤ) ∣ (r : ℤ) :=
      ((hpZ.dvd_or_dvd hpd2).resolve_left fun h2s ↦ (hpZ.dvd_or_dvd h2s).elim hnot2 hnots)
    have : (p : ℤ) ≤ (r : ℤ) := Int.le_of_dvd (by omega) hp_r
    omega
  exact ⟨ha1, ha2, hcop, ⟨_, hsq_eq⟩, hndvd2⟩

private def rOf (p : ℕ) (b : Bool) (v : (ZMod p)ˣ) : ℕ :=
  ((if b then v else -v : (ZMod p)ˣ) : ZMod p).val

private lemma rOf_bounds {p : ℕ} (hp : p.Prime) (b : Bool) (v : (ZMod p)ˣ) :
    1 ≤ rOf p b v ∧ rOf p b v ≤ p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have hlt : rOf p b v < p := ZMod.val_lt _
  have hpos : 0 < rOf p b v := Nat.pos_of_ne_zero fun h0 ↦
    Units.ne_zero (if b then v else -v) ((ZMod.val_eq_zero _).mp h0)
  omega

private noncomputable def exactPairUnit {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hα : 2 ≤ α)
    (b : Bool) (v : (ZMod p)ˣ) : (ZMod (p ^ α))ˣ :=
  let a : ℤ := (rOf p b v : ℤ) * (p ^ (α - 1) : ℤ) + signInt b
  ZMod.unitOfCoprime a.toNat
    (exactPair_unit_props hp hp3 hα (rOf_bounds hp b v).1 (rOf_bounds hp b v).2 b).2.2.1

private lemma exactPairUnit_val {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (b : Bool) (v : (ZMod p)ˣ) :
    ((exactPairUnit hp hp3 hα b v : ZMod (p ^ α)).val : ℤ) =
      (rOf p b v : ℤ) * (p ^ (α - 1) : ℤ) + signInt b := by
  set a : ℤ := (rOf p b v : ℤ) * (p ^ (α - 1) : ℤ) + signInt b
  have hprops := exactPair_unit_props hp hp3 hα (rOf_bounds hp b v).1 (rOf_bounds hp b v).2 b
  have hlt : a.toNat < p ^ α := by
    have : (a.toNat : ℤ) < (p ^ α : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; omega
    exact_mod_cast this
  rw [exactPairUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt,
    Int.toNat_of_nonneg (by omega)]

private lemma exactPairUnit_exact {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (b : Bool) (v : (ZMod p)ˣ) :
    isExactPow p α (exactPairUnit hp hp3 hα b v) := by
  have hprops := exactPair_unit_props hp hp3 hα (rOf_bounds hp b v).1 (rOf_bounds hp b v).2 b
  rw [isExactPow, exactPairUnit_val]; exact ⟨hprops.2.2.2.1, hprops.2.2.2.2⟩

private lemma exactPairUnit_inj {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) :
    Function.Injective (fun bv : Bool × (ZMod p)ˣ ↦ exactPairUnit hp hp3 hα bv.1 bv.2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h
  have hv := congrArg (fun u : (ZMod (p ^ α))ˣ ↦ ((u : ZMod (p ^ α)).val : ℤ)) h
  rw [exactPairUnit_val, exactPairUnit_val] at hv
  have hprops₁ := exactPair_unit_props hp hp3 hα (rOf_bounds hp b₁ v₁).1
    (rOf_bounds hp b₁ v₁).2 b₁
  obtain ⟨_, _, huniq⟩ := existsUnique_decomp_of_exact_pow_dvd hp hp3 hα hprops₁.1 hprops₁.2.1
    hprops₁.2.2.2.1 hprops₁.2.2.2.2
  have h1 : (rOf p b₁ v₁, signInt b₁) = (rOf p b₂ v₂, signInt b₂) :=
    (huniq (rOf p b₁ v₁, signInt b₁)
      ⟨rOf_bounds hp b₁ v₁, by cases b₁ <;> simp [signInt], rfl⟩).trans
    (huniq (rOf p b₂ v₂, signInt b₂)
      ⟨rOf_bounds hp b₂ v₂, by cases b₂ <;> simp [signInt], hv⟩).symm
  have hb_eq : b₁ = b₂ := by
    have hs := congrArg Prod.snd h1; cases b₁ <;> cases b₂ <;> simp_all [signInt]
  subst hb_eq
  have hvu : (if b₁ then v₁ else -v₁) = (if b₁ then v₂ else -v₂) :=
    Units.ext (ZMod.val_injective p (congrArg Prod.fst h1))
  have hv_eq : v₁ = v₂ := by cases b₁ <;> simp_all
  exact Prod.ext rfl hv_eq

private lemma exactPairUnit_surj {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (u : (ZMod (p ^ α))ˣ) (hu : isExactPow p α u) :
    ∃ bv : Bool × (ZMod p)ˣ, exactPairUnit hp hp3 hα bv.1 bv.2 = u := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hb1, hb2⟩ := unit_val_bounds hp3 (by omega) u
  obtain ⟨⟨r, ε⟩, ⟨hr, hε, hval_eq⟩, _⟩ :=
    existsUnique_decomp_of_exact_pow_dvd hp hp3 hα hb1 hb2 hu.1 hu.2
  let b : Bool := decide (ε = 1)
  have hb_sign : signInt b = ε := by rcases hε with rfl | rfl <;> simp [b, signInt]
  have hcop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd hr.1 hd; omega).symm
  let w : (ZMod p)ˣ := ZMod.unitOfCoprime r hcop
  let v : (ZMod p)ˣ := if b then w else -w
  refine ⟨(b, v), Units.ext ?_⟩
  have hr_eq : rOf p b v = r := by
    have hif : (if b then v else -v) = w := by by_cases hb : b = true <;> simp [v, hb]
    simp [rOf, hif, w, ZMod.val_natCast_of_lt (by omega : r < p)]
  rw [← ZMod.natCast_zmod_val (exactPairUnit hp hp3 hα b v : ZMod (p ^ α)),
    ← ZMod.natCast_zmod_val (u : ZMod (p ^ α)), ← Int.cast_natCast,
    ← Int.cast_natCast (u : ZMod (p ^ α)).val, exactPairUnit_val, hr_eq, hb_sign, ← hval_eq]

private lemma primePowUnitExpSum_exactPairUnit {p α : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) {n : ℤ} (hn : Int.gcd n p = 1) (b : Bool) (v : (ZMod p)ˣ) :
    primePowUnitExpSum p α n ((exactPairUnit Fact.out hp3 hα b v : ZMod (p ^ α)).val : ℤ) =
      ((p ^ (α - 1) : ℕ) : ℂ) *
        ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
          (quadraticChar (ZMod p) (v : ZMod p) : ℂ) - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hε : signInt b = 1 ∨ signInt b = -1 := by cases b <;> simp [signInt]
  rw [primePowUnitExpSum_eq_of_exact_pow_dvd hp3 hα hn (rOf_bounds hp b v).1
      (rOf_bounds hp b v).2 hε (exactPairUnit_val hp hp3 hα b v)]
  have hleg : legendreSym p (2 * signInt b * (rOf p b v : ℤ) * n) =
      legendreSym p (2 * n) * quadraticChar (ZMod p) (v : ZMod p) := by
    change quadraticChar (ZMod p) ((2 * signInt b * (rOf p b v : ℤ) * n : ℤ) : ZMod p) =
      quadraticChar (ZMod p) ((2 * n : ℤ) : ZMod p) * quadraticChar (ZMod p) (v : ZMod p)
    rw [← map_mul]; congr 1; dsimp only [rOf]; push_cast; rw [ZMod.natCast_zmod_val]
    cases b <;> simp [signInt] <;> ring
  rw [hleg, Int.cast_mul]; ring

private lemma prod_exactPairUnit_eq_one_iff {p α k : ℕ} [NeZero (p ^ α)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hα : 2 ≤ α) (b : Fin k → Bool) (v : Fin k → (ZMod p)ˣ) :
    (∏ i, exactPairUnit hp hp3 hα (b i) (v i) = 1) ↔
      ((∏ i, signInt (b i)) = 1 ∧ (∑ i, (v i : ZMod p)) = 0) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hH : ((p ^ (α - 1) : ℤ) : ZMod (p ^ α)) ^ 2 = 0 := by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast (show p ^ α ∣ (p ^ (α - 1)) ^ 2 by
      rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p (by omega))
  have hprod_zmod :
      ((∏ i, exactPairUnit hp hp3 hα (b i) (v i) : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) =
        ((∏ i, signInt (b i) : ℤ) : ZMod (p ^ α)) +
          ((p ^ (α - 1) : ℤ) : ZMod (p ^ α)) *
            ∑ i : Fin k, ((rOf p (b i) (v i) : ℤ) : ZMod (p ^ α)) *
              ∏ j ∈ Finset.univ.erase i, ((signInt (b j) : ℤ) : ZMod (p ^ α)) := by
    rw [Units.coe_prod]
    have hterm (i : Fin k) :
        ((exactPairUnit hp hp3 hα (b i) (v i) : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) =
          ((rOf p (b i) (v i) : ℤ) : ZMod (p ^ α)) * ((p ^ (α - 1) : ℤ) : ZMod (p ^ α)) +
            ((signInt (b i) : ℤ) : ZMod (p ^ α)) := by
      rw [← ZMod.natCast_zmod_val (exactPairUnit hp hp3 hα (b i) (v i) : ZMod (p ^ α)),
        ← Int.cast_natCast, exactPairUnit_val]; push_cast; rfl
    simp_rw [hterm]; rw [prod_add_sq_zero _ _ hH]; push_cast; rfl
  rw [Units.ext_iff, Units.val_one, hprod_zmod]
  have hsign_val := prod_one_or_neg_one (fun i ↦ signInt (b i))
    fun i ↦ by cases b i <;> simp [signInt]
  have hsum_mod : (∑ i : Fin k, signInt (b i) * (rOf p (b i) (v i) : ℤ)) ≡
      0 [ZMOD p] ↔ (∑ i : Fin k, (v i : ZMod p)) = 0 := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hterm_p (i : Fin k) :
        ((signInt (b i) * (rOf p (b i) (v i) : ℤ) : ℤ) : ZMod p) = (v i : ZMod p) := by
      dsimp only [rOf]; push_cast; rw [ZMod.natCast_zmod_val]; cases b i <;> simp [signInt]
    simp only [Int.cast_sum, hterm_p]
  have hpow_eq : (p ^ α : ℤ) = (p ^ (α - 1) : ℤ) * (p : ℤ) := by
    have : p ^ α = p ^ (α - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact_mod_cast this
  have hsum_cast (hsign1 : (∏ i, signInt (b i)) = 1) :
      (∑ i : Fin k, ((rOf p (b i) (v i) : ℤ) : ZMod (p ^ α)) *
        ∏ j ∈ Finset.univ.erase i, ((signInt (b j) : ℤ) : ZMod (p ^ α))) =
      ((∑ i : Fin k, signInt (b i) * (rOf p (b i) (v i) : ℤ) : ℤ) : ZMod (p ^ α)) := by
    simp only [Int.cast_sum, Int.cast_mul, ← Int.cast_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : signInt (b i) * ∏ j ∈ Finset.univ.erase i, signInt (b j) = 1 := by
      rw [Finset.mul_prod_erase Finset.univ (fun j ↦ signInt (b j)) (Finset.mem_univ i), hsign1]
    have hmul2 := congrArg (signInt (b i) * ·) hmul
    rw [← mul_assoc, ← sq, signInt_sq, one_mul, mul_one] at hmul2; rw [hmul2]; ring
  constructor
  · intro heq
    have hcast := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le α 1))
      (ZMod (p ^ (α - 1)))) heq
    have hH0 : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le α 1)) (ZMod (p ^ (α - 1)))
        ((p ^ (α - 1) : ℤ) : ZMod (p ^ α)) = 0 := by
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Nat.cast_pow]
    rw [map_add, map_mul, hH0, zero_mul, add_zero, map_intCast, map_one] at hcast
    have hsign1 : (∏ i, signInt (b i)) = 1 := by
      rcases hsign_val with hs | hs
      · exact hs
      · exfalso; rw [hs, Int.cast_neg, Int.cast_one] at hcast
        have h2 : (2 : ZMod (p ^ (α - 1))) = 0 := by
          calc (2 : ZMod (p ^ (α - 1))) = 1 - (-1) := by ring
            _ = 1 - 1 := by rw [hcast]
            _ = 0 := sub_self 1
        have hd := Nat.le_of_dvd zero_lt_two
          ((ZMod.natCast_eq_zero_iff 2 (p ^ (α - 1))).mp (by simpa using h2))
        have : 3 ≤ p ^ (α - 1) := le_trans hp3 (Nat.le_self_pow (by omega) p)
        omega
    refine ⟨hsign1, hsum_mod.mp ?_⟩
    rw [hsign1, Int.cast_one, hsum_cast hsign1, add_eq_left] at heq
    have heq' : (((p ^ (α - 1) : ℤ) *
        ∑ i : Fin k, signInt (b i) * (rOf p (b i) (v i) : ℤ) : ℤ) : ZMod (p ^ α)) = 0 := by
      rw [Int.cast_mul, ← Nat.cast_pow]; exact heq
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, hpow_eq] at heq'
    rw [Int.modEq_zero_iff_dvd]
    exact (mul_dvd_mul_iff_left (by positivity : (p ^ (α - 1) : ℤ) ≠ 0)).mp heq'
  · rintro ⟨hsign1, hsum0⟩
    have hdvd_pa : (p : ℤ) ^ α ∣ (p ^ (α - 1) : ℤ) *
        ∑ i : Fin k, signInt (b i) * (rOf p (b i) (v i) : ℤ) := by
      rw [hpow_eq]; exact mul_dvd_mul_left _ (Int.modEq_zero_iff_dvd.mp (hsum_mod.mpr hsum0))
    have hzero : (((p ^ (α - 1) : ℤ) *
        ∑ i : Fin k, signInt (b i) * (rOf p (b i) (v i) : ℤ) : ℤ) : ZMod (p ^ α)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hdvd_pa
    rw [hsign1, Int.cast_one, hsum_cast hsign1]
    push_cast at hzero ⊢; rw [hzero, add_zero]

private lemma sum_exact_prod_eq_sum_bv {p α k : ℕ} [Fact p.Prime] [NeZero (p ^ α)]
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) {n : ℤ} (hn : Int.gcd n p = 1) :
    momentTerm p α k k n =
      ∑ bv : (Fin k → Bool) × (Fin k → (ZMod p)ˣ),
        if (∏ i, signInt (bv.1 i)) = 1 ∧ (∑ i, (bv.2 i : ZMod p)) = 0 then
          ((p ^ (α - 1) : ℕ) : ℂ) ^ k *
            ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
              (quadraticChar (ZMod p) (bv.2 i : ZMod p) : ℂ) - 1)
        else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let mapBV (bv : (Fin k → Bool) × (Fin k → (ZMod p)ˣ)) : Fin k → (ZMod (p ^ α))ˣ :=
    fun i ↦ exactPairUnit hp hp3 hα (bv.1 i) (bv.2 i)
  have hmapBV_inj : Function.Injective mapBV := fun bv₁ bv₂ h ↦ Prod.ext
    (funext fun i ↦ (Prod.ext_iff.mp (exactPairUnit_inj hp hp3 hα
      (a₁ := (bv₁.1 i, bv₁.2 i)) (a₂ := (bv₂.1 i, bv₂.2 i)) (congrFun h i))).1)
    (funext fun i ↦ (Prod.ext_iff.mp (exactPairUnit_inj hp hp3 hα
      (a₁ := (bv₁.1 i, bv₁.2 i)) (a₂ := (bv₂.1 i, bv₂.2 i)) (congrFun h i))).2)
  have hval (bv : (Fin k → Bool) × (Fin k → (ZMod p)ˣ)) :
      ((p ^ (α - 1) : ℕ) : ℂ) ^ k *
          ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
            (quadraticChar (ZMod p) (bv.2 i : ZMod p) : ℂ) - 1) =
        ∏ i, primePowUnitExpSum p α n ((mapBV bv i : ZMod (p ^ α)).val : ℤ) := by
    simp_rw [mapBV, primePowUnitExpSum_exactPairUnit hp3 hα hn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsurj (x : Fin k → (ZMod (p ^ α))ˣ)
      (hx : ∏ i, x i = 1 ∧ (∀ i : Fin k, (i : ℕ) < k → isExactPow p α (x i)) ∧
        (∀ i : Fin k, k ≤ (i : ℕ) → isFullPow p α (x i))) :
      ∃ bv : (Fin k → Bool) × (Fin k → (ZMod p)ˣ),
        ((∏ i, signInt (bv.1 i)) = 1 ∧ (∑ i, (bv.2 i : ZMod p)) = 0) ∧ mapBV bv = x := by
    choose bv hbv using fun i ↦ exactPairUnit_surj hp hp3 hα (x i) (hx.2.1 i i.isLt)
    exact ⟨(fun i ↦ (bv i).1, fun i ↦ (bv i).2),
      (prod_exactPairUnit_eq_one_iff hp hp3 hα _ _).mp (by simp_rw [hbv]; exact hx.1),
      funext hbv⟩
  rw [momentTerm]
  exact (sum_ite_bij
    (P := fun bv : (Fin k → Bool) × (Fin k → (ZMod p)ˣ) ↦
      (∏ i, signInt (bv.1 i)) = 1 ∧ (∑ i, (bv.2 i : ZMod p)) = 0)
    (Q := fun x : Fin k → (ZMod (p ^ α))ˣ ↦ ∏ i, x i = 1 ∧
      (∀ i : Fin k, (i : ℕ) < k → isExactPow p α (x i)) ∧
      (∀ i : Fin k, k ≤ (i : ℕ) → isFullPow p α (x i)))
    (f := fun bv ↦ ((p ^ (α - 1) : ℕ) : ℂ) ^ k *
      ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
        (quadraticChar (ZMod p) (bv.2 i : ZMod p) : ℂ) - 1))
    (g := fun x ↦ ∏ i, primePowUnitExpSum p α n ((x i : ZMod (p ^ α)).val : ℤ))
    mapBV
    (fun ⟨b, v⟩ hbv ↦ ⟨(prod_exactPairUnit_eq_one_iff hp hp3 hα b v).mpr hbv,
      fun i _ ↦ exactPairUnit_exact hp hp3 hα (b i) (v i),
      fun i hi ↦ absurd hi (not_le_of_gt i.isLt)⟩)
    (fun _ _ _ _ h ↦ hmapBV_inj h) hsurj (fun bv _ ↦ hval bv)).symm

private lemma momentTerm_self_eq_sum_bv {p α k : ℕ} [Fact p.Prime] [NeZero (p ^ α)]
    (hp3 : 3 ≤ p) (hα : 2 ≤ α) (hk : 1 ≤ k) {n : ℤ} (hn : Int.gcd n p = 1) :
    momentTerm p α k k n =
      2 ^ (k - 1) * ((p ^ (α - 1) : ℕ) : ℂ) ^ k *
        ∑ v : Fin k → (ZMod p)ˣ,
          if (∑ i, (v i : ZMod p)) = 0 then
            ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
              (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1)
          else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [sum_exact_prod_eq_sum_bv hp3 hα hn, Fintype.sum_prod_type]
  have hterm_b (b : Fin k → Bool) :
      (∑ v : Fin k → (ZMod p)ˣ,
        if (∏ i, signInt (b i)) = 1 ∧ (∑ i, (v i : ZMod p)) = 0 then
          ((p ^ (α - 1) : ℕ) : ℂ) ^ k *
            ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
              (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1) else 0) =
        (if (∏ i, signInt (b i)) = 1 then (1 : ℂ) else 0) * (((p ^ (α - 1) : ℕ) : ℂ) ^ k *
          ∑ v : Fin k → (ZMod p)ˣ, if (∑ i, (v i : ZMod p)) = 0 then
            ∏ i, ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p *
              (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1) else 0) := by
    by_cases hb : (∏ i, signInt (b i)) = 1
    · simp only [hb, true_and, ↓reduceIte, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    · simp [hb]
  simp_rw [hterm_b]
  rw [← Finset.sum_mul, sum_ite_fin_bool_prod_eq_one k hk, mul_assoc]

private lemma sum_units_prod_sub_one_eq_sum_tpSum (p k : ℕ) [Fact p.Prime] (c : ℂ) :
    (∑ v : Fin k → (ZMod p)ˣ,
      if (∑ i, (v i : ZMod p)) = 0 then
        ∏ i, (c * (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1)
      else 0) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * c ^ j * (-1 : ℂ) ^ (k - j) *
        (tpSum p k j 0 : ℂ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hexpand (v : Fin k → (ZMod p)ˣ) :
      (∏ i : Fin k, (c * (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1)) =
        ∑ S : Finset (Fin k), c ^ S.card * (-1 : ℂ) ^ (k - S.card) *
          (quadraticChar (ZMod p) (∏ i ∈ S, (v i : ZMod p)) : ℂ) := by
    have hsub : (fun i : Fin k ↦ c * (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1) =
        fun i : Fin k ↦ c * (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) + (-1) :=
      funext fun _ ↦ by ring
    rw [hsub, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      map_prod, Int.cast_prod]; ring
  have hrew (v : Fin k → (ZMod p)ˣ) :
      (if (∑ i, (v i : ZMod p)) = 0 then
        ∏ i, (c * (quadraticChar (ZMod p) (v i : ZMod p) : ℂ) - 1) else 0) =
        ∑ S : Finset (Fin k), c ^ S.card * (-1 : ℂ) ^ (k - S.card) *
          if (∑ i, (v i : ZMod p)) = 0 then
            (quadraticChar (ZMod p) (∏ i ∈ S, (v i : ZMod p)) : ℂ) else 0 := by
    by_cases hv : (∑ i, (v i : ZMod p)) = 0
    · simp only [hv, ↓reduceIte, hexpand]
    · simp [hv]
  simp_rw [hrew]; rw [Finset.sum_comm]
  have hS (S : Finset (Fin k)) :
      (∑ v : Fin k → (ZMod p)ˣ, if (∑ i, (v i : ZMod p)) = 0 then
        (quadraticChar (ZMod p) (∏ i ∈ S, (v i : ZMod p)) : ℂ) else 0) =
        (tpSum p k S.card 0 : ℂ) := by
    let e : Fin k ≃ Fin k := permOfSubset S
    let Φv : (Fin k → (ZMod p)ˣ) ≃ (Fin k → (ZMod p)ˣ) :=
      { toFun := fun v j ↦ v (e j), invFun := fun w i ↦ w (e.symm i),
        left_inv := fun v ↦ funext fun i ↦ by simp,
        right_inv := fun w ↦ funext fun j ↦ by simp }
    rw [← Equiv.sum_comp Φv]
    have hS_rew (v : Fin k → (ZMod p)ˣ) :
        (if (∑ j, (Φv v j : ZMod p)) = 0 then
          (quadraticChar (ZMod p) (∏ i ∈ S, (Φv v i : ZMod p)) : ℂ) else 0) =
        (if (∑ i, (v i : ZMod p)) = ((0 : ℤ) : ZMod p) then
          (quadraticChar (ZMod p)
            (∏ i : Fin k, if (i : ℕ) < S.card then (v i : ZMod p) else 1) : ℂ) else 0) := by
      have hsum_e : (∑ j, (Φv v j : ZMod p)) = ∑ i, (v i : ZMod p) :=
        e.sum_comp (fun i ↦ (v i : ZMod p))
      have hprod_e : (∏ i ∈ S, (Φv v i : ZMod p)) =
          ∏ i : Fin k, if (i : ℕ) < S.card then (v i : ZMod p) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_bij (fun i _ ↦ e i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (permOfSubset_lt_iff S i).mpr hi⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun j hj ↦ ⟨e.symm j,
            (permOfSubset_lt_iff S (e.symm j)).mp (by simpa [e] using (Finset.mem_filter.mp hj).2),
            e.apply_symm_apply j⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_e, hprod_e, Int.cast_zero]
    simp_rw [hS_rew, tpSum_eq_sum_units, Int.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hS' (S : Finset (Fin k)) :
      (∑ x : Fin k → (ZMod p)ˣ, c ^ S.card * (-1 : ℂ) ^ (k - S.card) *
        if (∑ i, (x i : ZMod p)) = 0 then
          (quadraticChar (ZMod p) (∏ i ∈ S, (x i : ZMod p)) : ℂ) else 0) =
        c ^ S.card * (-1 : ℂ) ^ (k - S.card) * (tpSum p k S.card 0 : ℂ) := by
    rw [← Finset.mul_sum, hS S]
  simp_rw [hS']
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (k + 1))
    (f := fun S ↦ c ^ S.card * (-1 : ℂ) ^ (k - S.card) * (tpSum p k S.card 0 : ℂ))
    (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [Fintype.card_fin] using (S.card_le_univ : S.card ≤ Fintype.card (Fin k)))))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = j),
      c ^ S.card * (-1 : ℂ) ^ (k - S.card) * (tpSum p k S.card 0 : ℂ) =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card = j),
        c ^ j * (-1 : ℂ) ^ (k - j) * (tpSum p k j 0 : ℂ) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma two_mul_sum_even_choose_pow (p k : ℕ) :
    (2 : ℂ) * ∑ j ∈ Finset.range (k + 1),
        (if Even j then (k.choose j : ℂ) * (p : ℂ) ^ j else 0) =
      (p + 1 : ℂ) ^ k + (1 - p : ℂ) ^ k := by
  have hsum : (p + 1 : ℂ) ^ k + (1 - p : ℂ) ^ k =
      ∑ j ∈ Finset.range (k + 1), ((p : ℂ) ^ j + (-(p : ℂ)) ^ j) * (k.choose j : ℂ) := by
    rw [show (1 - p : ℂ) = -(p : ℂ) + 1 by ring, add_pow (p : ℂ) 1 k, add_pow (-(p : ℂ)) 1 k,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]; ring
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.even_or_odd j with hev | hodd
  · rw [ite_eq_left hev, hev.neg_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_pow]; ring

private lemma momentTerm_self_closed {p α k : ℕ} [Fact p.Prime] [NeZero (p ^ α)] (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (hk : 1 ≤ k) {n : ℤ} (hn : Int.gcd n p = 1) :
    (2 : ℂ) * momentTerm p α k k n =
      2 ^ (k - 1) * (p : ℂ) ^ (k * (α - 1) - 1) *
        ((p + 1 : ℂ) * (1 - p : ℂ) ^ k + (p - 1 : ℂ) * (p + 1 : ℂ) ^ k) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2n_ne : ((2 * n : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
    have hd : (p : ℤ) ∣ 2 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * n) p).mp h0
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ by have := Int.le_of_dvd zero_lt_two h; omega
    have hpg : p ∣ Int.gcd n p :=
      Nat.dvd_gcd (Int.natCast_dvd.mp ((hpZ.dvd_or_dvd hd).resolve_left hnot2)) dvd_rfl
    rw [hn] at hpg; exact hp.not_dvd_one hpg
  have hleg2n : (legendreSym p (2 * n) : ℂ) ^ 2 = 1 := by
    exact_mod_cast legendreSym.sq_one p h2n_ne
  have hneg1_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
    have hd : (p : ℤ) ∣ (-1 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp h0
    have := Int.le_of_dvd zero_lt_one (dvd_neg.mp hd); omega
  have hleg_neg1 : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
    exact_mod_cast legendreSym.sq_one p hneg1_ne
  rw [momentTerm_self_eq_sum_bv hp3 hα hk hn, sum_units_prod_sub_one_eq_sum_tpSum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      (p : ℂ) * ((k.choose j : ℂ) * ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p) ^ j *
          (-1 : ℂ) ^ (k - j) * (tpSum p k j 0 : ℂ)) =
        if j = 0 then (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ)
        else if Even j then (k.choose j : ℂ) * (p - 1 : ℂ) * (p : ℂ) ^ j else 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [↓reduceIte, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
        one_mul]
      rw [tpSum_zero_right 0]
      have hdvd_num : (p : ℤ) ∣ (p - 1 : ℤ) ^ k + (p - 1 : ℤ) * (-1 : ℤ) ^ k :=
        dvd_sub_one_pow_add_mul_neg_one_pow p k
      rw [ite_eq_left (dvd_zero _), show (p : ℂ) = ((p : ℤ) : ℂ) by rfl, mul_left_comm,
        ← Int.cast_mul, ← Int.mul_ediv_assoc _ hdvd_num,
        Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      push_cast
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [mul_add, mul_left_comm ((-1 : ℂ) ^ k) ((p : ℂ) - 1), hsq, mul_one]
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right hjpos.ne', tpSum_eq hp_odd hjpos hjk 0]
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | hodd
      · have hev : Even (t + t) := ⟨t, rfl⟩
        rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left (dvd_zero _)]
        have hgauss_pow : ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p) ^ (t + t) =
            (legendreSym p (-1) : ℂ) ^ t * (p : ℂ) ^ t := by
          rw [← two_mul, mul_pow, pow_mul, pow_mul, hleg2n, one_pow, one_mul,
            classicalGaussSum_one_sq hp_odd, mul_pow]
        rw [hgauss_pow]; push_cast
        have hsign : (-1 : ℂ) ^ (k - (t + t)) * (-1 : ℂ) ^ (k - (t + t)) = 1 := by
          rw [← mul_pow]; norm_num
        have hleg_prod : (legendreSym p (-1) : ℂ) ^ t *
            (legendreSym p (-1) : ℂ) ^ ((t + t) / 2) = 1 := by
          rw [show (t + t) / 2 = t by omega, ← mul_pow, ← sq, hleg_neg1, one_pow]
        have hp_prod : (p : ℂ) * (p : ℂ) ^ t * (p : ℂ) ^ ((t + t - 2) / 2) =
            (p : ℂ) ^ (t + t) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [show (p : ℂ) * ((k.choose (t + t) : ℂ) * ((legendreSym p (-1) : ℂ) ^ t *
            (p : ℂ) ^ t) * (-1 : ℂ) ^ (k - (t + t)) * ((-1 : ℂ) ^ (k - (t + t)) *
            ((p : ℂ) - 1) * (legendreSym p (-1) : ℂ) ^ ((t + t) / 2) *
            (p : ℂ) ^ ((t + t - 2) / 2))) = (k.choose (t + t) : ℂ) * ((p : ℂ) - 1) *
            ((-1 : ℂ) ^ (k - (t + t)) * (-1 : ℂ) ^ (k - (t + t))) *
            ((legendreSym p (-1) : ℂ) ^ t * (legendreSym p (-1) : ℂ) ^ ((t + t) / 2)) *
            ((p : ℂ) * (p : ℂ) ^ t * (p : ℂ) ^ ((t + t - 2) / 2)) by ring,
          hsign, hleg_prod, hp_prod, mul_one, mul_one]
      · have hnev : ¬ Even j := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_right hnev, ite_eq_right hnev, ite_eq_left (dvd_zero _)]; simp
  have hsum_p : (p : ℂ) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p) ^ j * (-1 : ℂ) ^ (k - j) *
          (tpSum p k j 0 : ℂ) = (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ) *
        ∑ j ∈ Finset.range (k + 1), if Even j then (k.choose j : ℂ) * (p : ℂ) ^ j else 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_range_succ',
      Finset.sum_range_succ' (fun j ↦ if Even j then (k.choose j : ℂ) * (p : ℂ) ^ j else 0)]
    have h0_l : (if (0 : ℕ) = 0 then (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ) else
        if Even 0 then (k.choose 0 : ℂ) * (p - 1 : ℂ) * (p : ℂ) ^ 0 else 0) =
        (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ) := by simp
    have h0_r : (if Even (0 : ℕ) then (k.choose 0 : ℂ) * (p : ℂ) ^ 0 else 0) = 1 := by
      rw [ite_eq_left (by decide : Even 0)]; simp
    have htail : (∑ j ∈ Finset.range k,
          if j + 1 = 0 then (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ)
          else if Even (j + 1) then (k.choose (j + 1) : ℂ) * (p - 1 : ℂ) * (p : ℂ) ^ (j + 1)
          else 0) = (p - 1 : ℂ) * ∑ j ∈ Finset.range k,
          if Even (j + 1) then (k.choose (j + 1) : ℂ) * (p : ℂ) ^ (j + 1) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ite_eq_right (Nat.succ_ne_zero j)]; split_ifs <;> ring
    rw [h0_l, h0_r, htail]; ring
  have hpow_split : (p : ℂ) ^ (k * (α - 1)) = (p : ℂ) ^ (k * (α - 1) - 1) * (p : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hk (by omega))]
  push_cast; rw [← pow_mul, mul_comm (α - 1) k, hpow_split]
  rw [show (2 : ℂ) * (2 ^ (k - 1) * ((p : ℂ) ^ (k * (α - 1) - 1) * (p : ℂ)) *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * ((legendreSym p (2 * n) : ℂ) *
        classicalGaussSum 1 p) ^ j * (-1 : ℂ) ^ (k - j) * (tpSum p k j 0 : ℂ)) =
    2 ^ (k - 1) * (p : ℂ) ^ (k * (α - 1) - 1) * ((2 : ℂ) * ((p : ℂ) * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℂ) * ((legendreSym p (2 * n) : ℂ) * classicalGaussSum 1 p) ^ j *
        (-1 : ℂ) ^ (k - j) * (tpSum p k j 0 : ℂ))) by ring, hsum_p]
  rw [show (2 : ℂ) * ((-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k + (p - 1 : ℂ) *
      ∑ j ∈ Finset.range (k + 1), if Even j then (k.choose j : ℂ) * (p : ℂ) ^ j else 0) =
    2 * ((-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k) + (p - 1 : ℂ) * ((2 : ℂ) * ∑ j ∈ Finset.range (k + 1),
      if Even j then (k.choose j : ℂ) * (p : ℂ) ^ j else 0) by ring,
    two_mul_sum_even_choose_pow,
    show (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ k = (1 - p : ℂ) ^ k by rw [← mul_pow]; congr 1; ring]
  ring

private lemma momentTerm_eq_closed {p α m k : ℕ} [Fact p.Prime] [NeZero (p ^ α)] (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (hm : 2 ≤ m) (hk : k ≤ m) {n : ℤ} (hn : Int.gcd n p = 1) :
    momentTerm p α m k n =
      2 ^ (m - 2) * (p : ℂ) ^ (m * (α - 1) - 1) *
        ((-1 : ℂ) ^ k * (p + 1 : ℂ) * (p - 1 : ℂ) ^ m +
          (p - 1 : ℂ) ^ (m - k + 1) * (p + 1 : ℂ) ^ k) := by
  have hp : p.Prime := Fact.out
  have htot : ((p ^ α).totient : ℂ) = (p : ℂ) ^ (α - 1) * ((p : ℂ) - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hm1 : (2 : ℂ) ^ (m - 1) = (2 : ℂ) ^ (m - 2) * 2 := by
      rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hppow : (p : ℂ) ^ (m * (α - 1)) = (p : ℂ) ^ (m * (α - 1) - 1) * (p : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))]
    rw [momentTerm_zero hp hp3 hα (by omega), htot, mul_pow, ← pow_mul, mul_comm (α - 1) m,
      hm1, hppow]
    simp only [Nat.sub_zero, pow_zero, mul_one]; ring
  · apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [momentTerm_eq_mul_self hp hp3 hα hkpos hk n,
      show (2 : ℂ) * (2 ^ (m - k) * ((p ^ α).totient : ℂ) ^ (m - k) * momentTerm p α k k n) =
        2 ^ (m - k) * ((p ^ α).totient : ℂ) ^ (m - k) * ((2 : ℂ) * momentTerm p α k k n) by ring,
      momentTerm_self_closed hp3 hα hkpos hn, htot, mul_pow, ← pow_mul,
      mul_comm (α - 1) (m - k)]
    have h2pow : (2 : ℂ) ^ (m - k) * (2 : ℂ) ^ (k - 1) = (2 : ℂ) * (2 : ℂ) ^ (m - 2) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hppow : (p : ℂ) ^ ((m - k) * (α - 1)) * (p : ℂ) ^ (k * (α - 1) - 1) =
        (p : ℂ) ^ (m * (α - 1) - 1) := by
      have h1 : 1 ≤ k * (α - 1) := Nat.mul_pos hkpos (by omega)
      have h2 : 1 ≤ m * (α - 1) := Nat.mul_pos (by omega) (by omega)
      rw [← pow_add]; congr 1; zify [hk, h1, h2, show 1 ≤ α by omega]; ring
    have hp1_1 : (p - 1 : ℂ) ^ (m - k) * (1 - p : ℂ) ^ k = (-1 : ℂ) ^ k * (p - 1 : ℂ) ^ m := by
      rw [show (1 - p : ℂ) = (-1 : ℂ) * (p - 1 : ℂ) by ring, mul_pow, mul_left_comm, ← pow_add,
        Nat.sub_add_cancel hk]
    have hp1_2 : (p - 1 : ℂ) ^ (m - k) * (p - 1 : ℂ) = (p - 1 : ℂ) ^ (m - k + 1) :=
      (pow_succ (p - 1 : ℂ) (m - k)).symm
    rw [show (2 : ℂ) ^ (m - k) * ((p : ℂ) ^ ((m - k) * (α - 1)) * (p - 1 : ℂ) ^ (m - k)) *
        (2 ^ (k - 1) * (p : ℂ) ^ (k * (α - 1) - 1) * ((p + 1 : ℂ) * (1 - p : ℂ) ^ k +
          (p - 1 : ℂ) * (p + 1 : ℂ) ^ k)) = ((2 : ℂ) ^ (m - k) * 2 ^ (k - 1)) *
        ((p : ℂ) ^ ((m - k) * (α - 1)) * (p : ℂ) ^ (k * (α - 1) - 1)) * ((p + 1 : ℂ) *
          ((p - 1 : ℂ) ^ (m - k) * (1 - p : ℂ) ^ k) + ((p - 1 : ℂ) ^ (m - k) *
          (p - 1 : ℂ)) * (p + 1 : ℂ) ^ k) by ring, h2pow, hppow, hp1_1, hp1_2]
    ring

end MomentEval

/-! ### Prime-power $2m$-th power mean value identity -/

section PrimePowerMain

/-- For an odd prime $p$, integers $\alpha \ge 2$ and $m \ge 2$, and any integer $n$ with
$\gcd(n, p) = 1$,
$$\sum_{\chi \bmod p^\alpha} |G(n, \chi; p^\alpha)|^{2m} =
  4^{m-1} \varphi(p^\alpha)^2 p^{(m-1)\alpha}.$$ -/
theorem sum_norm_genGaussSum_prime_pow {p α m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) (hm : 2 ≤ m) {n : ℤ} (hn : Int.gcd n p = 1) :
    ∑ χ : DirichletCharacter ℂ (p ^ α), ‖genGaussSum n χ‖ ^ (2 * m) =
      4 ^ (m - 1) * ((p ^ α).totient : ℝ) ^ 2 * (p : ℝ) ^ ((m - 1) * α) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hcomplex :
      ∑ χ : DirichletCharacter ℂ (p ^ α), ((‖genGaussSum n χ‖ ^ 2 : ℝ) : ℂ) ^ m =
        (4 : ℂ) ^ (m - 1) * ((p ^ α).totient : ℂ) ^ 2 * (p : ℂ) ^ ((m - 1) * α) := by
    rw [sum_norm_sq_pow_eq_sum_pi hp (by omega), sum_pi_eq_sum_choose_momentTerm hp hp3 hα hn]
    have hsum_eq :
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * momentTerm p α m k n) =
          (2 : ℂ) ^ (m - 2) * (p : ℂ) ^ (m * (α - 1) - 1) * (p - 1 : ℂ) * (2 * p : ℂ) ^ m := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
          (m.choose k : ℂ) * momentTerm p α m k n =
            (2 : ℂ) ^ (m - 2) * (p : ℂ) ^ (m * (α - 1) - 1) *
              (((p + 1 : ℂ) * (p - 1 : ℂ) ^ m) * ((-1 : ℂ) ^ k * 1 ^ (m - k) * m.choose k) +
                (p - 1 : ℂ) * ((p + 1 : ℂ) ^ k * (p - 1 : ℂ) ^ (m - k) * m.choose k)) := by
        rw [momentTerm_eq_closed hp3 hα hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn,
          pow_succ' (p - 1 : ℂ) (m - k), one_pow]; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_pow]
      rw [show (-1 + 1 : ℂ) ^ m = 0 by rw [neg_add_cancel, zero_pow (by omega)],
        mul_zero, zero_add, show (p + 1 : ℂ) + (p - 1 : ℂ) = 2 * p by ring]; ring
    have htot : ((p ^ α).totient : ℂ) = (p : ℂ) ^ (α - 1) * ((p : ℂ) - 1) := by
      rw [Nat.totient_prime_pow hp (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
        Nat.cast_one]
    have h2pow : (2 : ℂ) ^ (m - 2) * (2 : ℂ) ^ m = (4 : ℂ) ^ (m - 1) := by
      rw [← pow_add, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
    have hppow : (p : ℂ) ^ (α - 1) * (p : ℂ) ^ (m * (α - 1) - 1) * (p : ℂ) ^ m =
        ((p : ℂ) ^ (α - 1)) ^ 2 * (p : ℂ) ^ ((m - 1) * α) := by
      have h1 : 1 ≤ m * (α - 1) := Nat.mul_pos (by omega) (by omega)
      rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]; congr 1
      zify [show 1 ≤ α by omega, show 1 ≤ m by omega, h1]; ring
    rw [hsum_eq, htot, mul_pow, show (p : ℂ) ^ (α - 1) * (p - 1 : ℂ) * (2 ^ (m - 2) *
        (p : ℂ) ^ (m * (α - 1) - 1) * (p - 1 : ℂ) * ((2 : ℂ) ^ m * p ^ m)) =
        (2 ^ (m - 2) * 2 ^ m) * ((p - 1 : ℂ) ^ 2) * ((p : ℂ) ^ (α - 1) *
        (p : ℂ) ^ (m * (α - 1) - 1) * (p : ℂ) ^ m) by ring, h2pow, hppow]; ring
  rw [← Complex.ofReal_inj]; push_cast
  simpa only [← Complex.ofReal_pow, ← pow_mul, mul_comm 2 m] using hcomplex

end PrimePowerMain

/-! ### Odd square-full $2m$-th power mean value identity -/

section SquareFullMain

private lemma isRFull_left_of_coprime {r a b : ℕ} (h : Nat.IsRFull r (a * b))
    (hcop : Nat.Coprime a b) : Nat.IsRFull r a := by
  rw [Nat.isRFull_iff] at h ⊢
  intro p hp hpa
  exact ((hcop.coprime_dvd_left hpa).pow_left r).dvd_of_dvd_mul_right
    (h p hp (hpa.trans (dvd_mul_right a b)))

private lemma norm_dirichlet_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℕ}
    (hcop : Nat.Coprime a q) : ‖χ (a : ZMod q)‖ = 1 := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  rw [← hu.unit_spec]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity hu.unit)

/-- For an odd square-full integer $q > 1$, integer $m \ge 2$, and any integer $n$ with
$\gcd(n, q) = 1$,
$$\sum_{\chi \bmod q} |G(n, \chi; q)|^{2m} =
  4^{(m-1)\omega(q)} q^{m-1} \varphi(q)^2.$$ -/
theorem sum_norm_genGaussSum_eq {q m : ℕ} (hq_gt : 1 < q) (hq_odd : Odd q)
    (hq_full : Nat.IsRFull 2 q) (hm : 2 ≤ m) {n : ℤ} (hn : Int.gcd n q = 1) :
    ∑ χ : DirichletCharacter ℂ q, ‖genGaussSum n χ‖ ^ (2 * m) =
      4 ^ ((m - 1) * ω q) * (q : ℝ) ^ (m - 1) * (q.totient : ℝ) ^ 2 := by
  revert hq_gt hq_odd hq_full n hn
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hq; exact absurd hq (by decide)
  | one => intro hq; exact absurd hq (by decide)
  | prime_pow p α hp hα_pos =>
    intro _ hodd hfull n hn
    have hp_odd : Odd p := by
      by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
      exact (Nat.not_even_iff_odd.mpr hodd) (hnot.pow_of_ne_zero hα_pos.ne')
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le; have hne2 : p ≠ 2 := by obtain ⟨k, hk⟩ := hp_odd; omega
      omega
    have hα2 : 2 ≤ α := by
      by_contra hlt; have hα1 : α = 1 := by omega
      subst hα1; rw [pow_one] at hfull; exact Nat.not_isRFull_prime hp le_rfl hfull
    have hnp : Int.gcd n p = 1 := by
      have hn' : Nat.Coprime n.natAbs (p ^ α) := by
        rw [Nat.Coprime, ← Int.natAbs_natCast (p ^ α), ← Int.gcd_eq_natAbs]; exact hn
      rw [Int.gcd_eq_natAbs]; exact hn'.coprime_dvd_right (dvd_pow_self p hα_pos.ne')
    rw [sum_norm_genGaussSum_prime_pow hp hp3 hα2 hm hnp,
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hα_pos.ne', mul_one]
    push_cast; rw [← pow_mul, mul_comm α (m - 1)]; ring
  | coprime a b ha hb hcop iha ihb =>
    intro _ hodd hfull n hn
    have hodd_ab : Odd a ∧ Odd b := Nat.odd_mul.mp hodd
    have hfull_a : Nat.IsRFull 2 a := isRFull_left_of_coprime hfull hcop
    have hfull_b : Nat.IsRFull 2 b := isRFull_left_of_coprime (by rwa [mul_comm]) hcop.symm
    have hn' : Nat.Coprime n.natAbs (a * b) := by
      rw [Nat.Coprime, ← Int.natAbs_natCast (a * b), ← Int.gcd_eq_natAbs]; exact hn
    have hna : Int.gcd (n * (b : ℤ)) a = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      exact (hn'.coprime_dvd_right (dvd_mul_right a b)).mul_left hcop.symm
    have hnb : Int.gcd (n * (a : ℤ)) b = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      exact (hn'.coprime_dvd_right (dvd_mul_left b a)).mul_left hcop
    have : NeZero a := ⟨by omega⟩; have : NeZero b := ⟨by omega⟩
    rw [← (DirichletCharacter.chineseRemainderMulEquiv (R := ℂ) hcop).toEquiv.sum_comp,
      Fintype.sum_prod_type]
    have hterm (χ₁ : DirichletCharacter ℂ a) (χ₂ : DirichletCharacter ℂ b) :
        ‖genGaussSum n ((DirichletCharacter.chineseRemainderMulEquiv hcop).toEquiv (χ₁, χ₂))‖ ^
            (2 * m) = ‖genGaussSum (n * (b : ℤ)) χ₁‖ ^ (2 * m) *
            ‖genGaussSum (n * (a : ℤ)) χ₂‖ ^ (2 * m) := by
      change ‖genGaussSum n (DirichletCharacter.chineseRemainderMulEquiv hcop (χ₁, χ₂))‖ ^
          (2 * m) = _
      rw [DirichletCharacter.chineseRemainderMulEquiv_apply,
        genGaussSum_chineseRemainderProd hcop χ₁ χ₂ n, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_mul, norm_dirichlet_unit χ₁ hcop.symm, norm_dirichlet_unit χ₂ hcop,
        one_mul, one_mul, mul_pow]
    simp_rw [hterm, ← Fintype.sum_mul_sum, iha ha hodd_ab.1 hfull_a hna,
      ihb hb hodd_ab.2 hfull_b hnb, ArithmeticFunction.cardDistinctFactors_mul hcop,
      Nat.totient_mul hcop, mul_add, pow_add]
    push_cast; rw [mul_pow, mul_pow]; ring

end SquareFullMain

/-! ### Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- Concrete prime-power witness for `sum_norm_genGaussSum_prime_pow` at $p = 3$, $\alpha = 2$,
$m = 2$, and $n = 1$. -/
theorem sum_norm_genGaussSum_nine_witness :
    ∑ χ : DirichletCharacter ℂ (3 ^ 2), ‖genGaussSum 1 χ‖ ^ 4 = 1296 := by
  have h := sum_norm_genGaussSum_prime_pow (p := 3) (α := 2) (m := 2)
    Nat.prime_three (by decide) (by decide) (by decide) (by decide : Int.gcd 1 3 = 1)
  rw [show (3 ^ 2 : ℕ).totient = 6 by decide] at h; norm_num at h ⊢; exact h

/-- Concrete composite odd square-full witness for `sum_norm_genGaussSum_eq` at
$q = 3^2 \cdot 5^2 = 225$, $m = 2$, and $n = 1$. -/
theorem sum_norm_genGaussSum_twoTwoFive_witness :
    Odd 225 ∧ Nat.IsRFull 2 225 ∧ ω 225 = 2 ∧ (225 : ℕ).totient = 120 ∧
      ∑ χ : DirichletCharacter ℂ 225, ‖genGaussSum 1 χ‖ ^ 4 = 51840000 := by
  have hodd : Odd 225 := by decide
  have hfull : Nat.IsRFull 2 225 := by
    rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 from rfl]
    exact Nat.isRFull_mul (Nat.isRFull_prime_pow Nat.prime_three le_rfl)
      (Nat.isRFull_prime_pow Nat.prime_five le_rfl)
  have homega : ω 225 = 2 := by
    rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 from rfl,
      ArithmeticFunction.cardDistinctFactors_mul (by decide),
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_three (by decide),
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_five (by decide)]
  have htot : (225 : ℕ).totient = 120 := by decide
  have hmain := sum_norm_genGaussSum_eq (q := 225) (m := 2) (by decide) hodd hfull (by decide)
    (by decide : Int.gcd 1 225 = 1)
  rw [homega, htot] at hmain; norm_num at hmain; exact ⟨hodd, hfull, homega, htot, hmain⟩

end Witnesses

end Papers.arxiv_1107_2470
