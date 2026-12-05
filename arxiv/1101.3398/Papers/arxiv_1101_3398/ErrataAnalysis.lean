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

public import Papers.arxiv_1101_3398.FamilyV
public import Papers.arxiv_1101_3398.Theorem5LinearSpan

import Mathlib.Algebra.Polynomial.Roots

/-!
# Trace Surjectivity, Parseval Identity, and Half-Set Exponential Sum Analysis

This module establishes the finite-field trace surjectivity, Parseval identity for `varsigma`,
zero/nonzero existence lemmas on valid half-sets `G ⊆ GF(2^n)`, and Case `(2)` odd-`e` real-part
estimates used in `Errata.lean`:

- `exists_case2_delta`: existence of `δ ≠ 0, 1` in Case `(2)` (`tr_e^n((1+δ)⁻¹) = (λ²+1)/λ²`).
- `exists_modTwo_teichmullerGen_pow_even_odd`: lifts `δ ≠ 0, 1` to both nontrivial even and
  non-half-period odd shifts in `ZMod (2 * (2 ^ n - 1))`.
- `varsigma_normSq_sum_eq`: Parseval identity `∑ γ₁, |ς(γ₁, γ₂, δ)|² = 2^(2n)`.
- `exists_varsigma_eq_zero_in_halfSet`: guarantees `η₁ ∈ G` with `ς(η₁, γ₂, δ) = 0` for any
  valid half-set `G` whenever `e ≥ 2` and `δ` lies in Case `(2)`.
- `exists_halfSet_varsigma_ne_zero`: guarantees `η₁, η₂ ∈ G` with `ς(η₁, η₂ + c_off, δ) ≠ 0`
  on the nonzero half-set `G = {x | tr_1^n(x₀ x) = 1}`.
- `varsigma_add_star_case2_odd` and `two_pow_k_add_one_ne_diffSet`: odd-`e` characterization of
  `w + w* = ± 2^((n+e+1)/2)` and its exclusion from `{-2, -2 ± 2^(n/2+1), -2 ± 2^((n+e)/2+1)}`.

## Main declarations

- `Papers.arxiv_1101_3398.exists_case2_delta`,
  `Papers.arxiv_1101_3398.exists_modTwo_teichmullerGen_pow_even_odd`,
  `Papers.arxiv_1101_3398.varsigma_normSq_sum_eq`,
  `Papers.arxiv_1101_3398.exists_varsigma_eq_zero_in_halfSet`,
  `Papers.arxiv_1101_3398.exists_halfSet_varsigma_ne_zero`,
  `Papers.arxiv_1101_3398.isValidHalfSet_oneTrace`,
  `Papers.arxiv_1101_3398.varsigma_add_star_case2_odd`,
  `Papers.arxiv_1101_3398.two_pow_k_add_one_ne_diffSet`.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

private lemma twoMulOfGF2_add_self_neg {n : ℕ} (u : GF2 n) :
    -twoMulOfGF2 u = twoMulOfGF2 u := by
  rw [twoMulOfGF2_def]
  dsimp only
  split_ifs <;> decide

private lemma grAbsTrace_two_mul {n : ℕ} (z : GR4 n) :
    grAbsTrace n (2 * z) = twoMulOfGF2 (gfAbsTrace n (modTwo n z)) := by
  rw [two_mul z, grAbsTrace_add, ← two_mul (grAbsTrace n z), two_mul_grAbsTrace]

private lemma exists_gfTrace_eq_of_fixed {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    {c : GF2 (e * (2 * l))} (hc : c ^ (2 ^ e) = c) :
    ∃ y : GF2 (e * (2 * l)), gfTrace e (2 * l) y = c := by
  classical
  let n := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  let F : Finset (GF2 n) := Finset.univ.filter fun a : GF2 n ↦ a ^ (2 ^ e) = a
  have hc_mem : c ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
  have hF_le : F.card ≤ 2 ^ e := by
    let P : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ e) - Polynomial.X
    have he_lt : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
    have hP_deg : P.natDegree = 2 ^ e := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (2 ^ e)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact he_lt
    have hP_ne : P ≠ 0 := by
      intro h0
      have hd := congrArg Polynomial.natDegree h0
      rw [hP_deg, Polynomial.natDegree_zero] at hd
      omega
    have hsub : F.val ≤ P.roots := by
      refine (Multiset.le_iff_subset F.nodup).mpr fun a ha ↦ ?_
      have ha' : a ^ (2 ^ e) = a := (Finset.mem_filter.mp ha).2
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact ha'
    calc
      F.card = F.val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 2 ^ e := hP_deg
  have hfiber_le : ∀ a : GF2 n,
      (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = a).card ≤
        2 ^ (e * (2 * l - 1)) := by
    intro a
    let Q : Polynomial (GF2 n) :=
      (∑ r ∈ Finset.range (2 * l), Polynomial.X ^ (2 ^ (e * r))) - Polynomial.C a
    have hcoeff1 : Q.coeff 1 = 1 := by
      have hpoly_coeff_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial (GF2 n)),
          (∑ r ∈ S, f r).coeff 1 = ∑ r ∈ S, (f r).coeff 1 := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
      simp only [Q, Polynomial.coeff_sub, hpoly_coeff_sum, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have hgt : 1 < 2 ^ (e * r) := Nat.one_lt_two_pow (Nat.mul_ne_zero (by omega) hr0)
        simp [hgt.ne]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff1
      exact zero_ne_one hcoeff1
    have hQ_deg : Q.natDegree ≤ 2 ^ (e * (2 * l - 1)) := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun r hr ↦ ?_⟩
      rw [Finset.mem_range] at hr
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e (by omega))
    have hsub : (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = a).val ≤ Q.roots := by
      refine (Multiset.le_iff_subset (Finset.nodup _)).mpr fun y hy ↦ ?_
      have hy' : gfTrace e (2 * l) y = a := (Finset.mem_filter.mp hy).2
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hpoly_eval_sum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial (GF2 n)),
          (∑ r ∈ S, f r).eval y = ∑ r ∈ S, (f r).eval y := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Polynomial.eval_add, ih, Finset.sum_insert hx]
      simp only [Q, Polynomial.eval_sub, hpoly_eval_sum, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact hy'
    calc
      (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = a).card
        ≤ Q.roots.card := Multiset.card_le_card hsub
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ 2 ^ (e * (2 * l - 1)) := hQ_deg
  by_contra hnone
  push Not at hnone
  have hfib_empty : (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = c).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ ↦ hnone y)
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (GF2 n))) (t := F)
    (f := fun y ↦ gfTrace e (2 * l) y) (fun y _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, gfTrace_pow_two_pow (by omega) (2 * l) y⟩)
  rw [Finset.card_univ, card_gf2 (by omega), ← Finset.add_sum_erase F _ hc_mem,
    hfib_empty, zero_add] at hpart
  have hsum_le :
      (∑ a ∈ F.erase c, (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = a).card) ≤
        (F.erase c).card * 2 ^ (e * (2 * l - 1)) :=
    Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hfiber_le a
  have herase_card : (F.erase c).card ≤ 2 ^ e - 1 := by
    rw [Finset.card_erase_of_mem hc_mem]; omega
  have hexp : n = e * (2 * l - 1) + e := by
    dsimp only [n]; rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  have h2_pos : 0 < 2 ^ (e * (2 * l - 1)) := Nat.two_pow_pos _
  have hlt : (2 ^ e - 1) * 2 ^ (e * (2 * l - 1)) < 2 ^ n := by
    rw [hexp, pow_add, mul_comm (2 ^ (e * (2 * l - 1))) (2 ^ e)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos e) (by decide)) h2_pos
  have hmul_le : (F.erase c).card * 2 ^ (e * (2 * l - 1)) ≤
      (2 ^ e - 1) * 2 ^ (e * (2 * l - 1)) :=
    Nat.mul_le_mul_right _ herase_card
  have hle_tot : 2 ^ n ≤ (2 ^ e - 1) * 2 ^ (e * (2 * l - 1)) := by
    calc
      2 ^ n = ∑ a ∈ F.erase c, (Finset.univ.filter fun y : GF2 n ↦ gfTrace e (2 * l) y = a).card :=
        hpart
      _ ≤ (F.erase c).card * 2 ^ (e * (2 * l - 1)) := hsum_le
      _ ≤ (2 ^ e - 1) * 2 ^ (e * (2 * l - 1)) := hmul_le
  exact (not_lt_of_ge hle_tot) hlt

/-- Existence of a shift ratio `δ ≠ 0, 1` realizing Case `(2)`:
`tr_e^n((1 + δ)⁻¹) = (λ² + 1) / λ²`. -/
lemma exists_case2_delta {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    ∃ δ : GF2 (e * (2 * l)),
      δ ≠ 0 ∧ δ ≠ 1 ∧ gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2 := by
  let c := (lam ^ 2 + 1) / lam ^ 2
  have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := by
    have hlam_add1 : lam + 1 ≠ 0 := by
      intro h0; exact hlam1 (CharTwo.add_eq_zero.mp h0)
    rw [← one_pow (n := 2), ← add_pow_char lam 1 2]
    exact pow_ne_zero 2 hlam_add1
  have hc0 : c ≠ 0 := div_ne_zero hlam2_add1 (pow_ne_zero 2 hlam0)
  have hc_fix : c ^ (2 ^ e) = c := by
    dsimp only [c]
    rw [div_pow, add_pow_char_pow _ _ 2 e, one_pow, ← pow_mul, mul_comm 2 (2 ^ e), pow_mul, hlam]
  obtain ⟨y, hy⟩ := exists_gfTrace_eq_of_fixed he hl hc_fix
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [gfTrace_zero] at hy
    exact hc0 hy.symm
  have hy1 : y ≠ 1 := by
    rintro rfl
    have htr1 : gfTrace e (2 * l) 1 = 0 := by
      simp only [gfTrace_def, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Nat.cast_mul, CharP.cast_eq_zero (GF2 (e * (2 * l))) 2, zero_mul]
    rw [htr1] at hy
    exact hc0 hy.symm
  let δ := y⁻¹ + 1
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro h0
    apply hy1
    have h0' : y⁻¹ + 1 = 0 := h0
    have hinv : y⁻¹ = 1 := by
      calc
        y⁻¹ = (y⁻¹ + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
        _ = 1 := by rw [h0', zero_add]
    exact inv_injective (hinv.trans inv_one.symm)
  · intro h1
    apply inv_ne_zero hy0
    have h1' : y⁻¹ + 1 = 1 := h1
    calc
      y⁻¹ = (y⁻¹ + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
      _ = 1 + 1 := by rw [h1']
      _ = 0 := CharTwo.add_self_eq_zero 1
  · have h1δ : 1 + δ = y⁻¹ := by
      dsimp only [δ]
      calc
        1 + (y⁻¹ + 1) = (1 + 1) + y⁻¹ := by ring
        _ = y⁻¹ := by rw [CharTwo.add_self_eq_zero 1, zero_add]
    rw [h1δ, inv_inv, hy]

/-- Every `δ ≠ 0, 1` in `GF(2^n)` (`2 ≤ n`) is realized by both a nonzero even shift `τ_ev ≠ 0`
and a non-half-period odd shift `τ_odd ≠ 2^n - 1` modulo `2 * (2 ^ n - 1)`. -/
lemma exists_modTwo_teichmullerGen_pow_even_odd {n : ℕ} (hn2 : 2 ≤ n)
    {δ : GF2 n} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    (∃ τ_ev : ZMod (2 * (2 ^ n - 1)),
      Even τ_ev.val ∧ τ_ev ≠ 0 ∧ (modTwo n (teichmullerGen n)) ^ (τ_ev.val / 2) = δ) ∧
    (∃ τ_odd : ZMod (2 * (2 ^ n - 1)),
      ¬ Even τ_odd.val ∧ τ_odd ≠ ((2 ^ n - 1 : ℕ) : _) ∧
        (modTwo n (teichmullerGen n)) ^ (τ_odd.val / 2 + 2 ^ (n - 1)) = δ) := by
  have hn1 : 1 ≤ n := by omega
  let L₀ := 2 ^ n - 1
  let h := 2 ^ (n - 1)
  have h2n : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  have hh_ge2 : 2 ≤ h := Nat.le_self_pow (by omega : n - 1 ≠ 0) 2
  have hL₀_eq : L₀ = 2 * h - 1 := by dsimp only [L₀]; omega
  obtain ⟨k, hk⟩ := exists_pow_modTwo_teichmullerGen hn1 hδ0
  have hk_ne0 : k.1 ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    exact hδ1 hk.symm
  have hk_lt : k.1 < L₀ := k.2
  have hα_per : (modTwo n (teichmullerGen n)) ^ L₀ = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff hn1 L₀).mpr dvd_rfl
  refine ⟨?_, ?_⟩
  · let τ_ev : ZMod (2 * L₀) := ((2 * k.1 : ℕ) : ZMod (2 * L₀))
    have hval : τ_ev.val = 2 * k.1 := ZMod.val_natCast_of_lt (by omega)
    refine ⟨τ_ev, ?_, ?_, ?_⟩
    · rw [hval]; exact even_two_mul k.1
    · intro h0
      have hv := congrArg ZMod.val h0
      rw [hval, ZMod.val_zero] at hv
      omega
    · rw [hval, Nat.mul_div_right _ (by decide), hk]
  · let q := if h ≤ k.1 then k.1 - h else k.1 + h - 1
    have hq_lt : q < L₀ := by dsimp only [q]; split_ifs <;> omega
    let τ_odd : ZMod (2 * L₀) := ((2 * q + 1 : ℕ) : ZMod (2 * L₀))
    have hval : τ_odd.val = 2 * q + 1 := ZMod.val_natCast_of_lt (by omega)
    have hdiv : τ_odd.val / 2 = q := by rw [hval]; omega
    have hne : τ_odd ≠ (L₀ : ZMod (2 * L₀)) := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [hval, ZMod.val_natCast_of_lt (by omega : L₀ < 2 * L₀)] at hv
      have hqh : q + h = L₀ := by omega
      dsimp only [q] at hqh
      split_ifs at hqh with hle
      · have hk_eq : k.1 = L₀ := by omega
        omega
      · have h0 : k.1 = 0 := by omega
        exact hk_ne0 h0
    refine ⟨τ_odd, ?_, hne, ?_⟩
    · rw [hval]; exact Nat.not_even_iff_odd.mpr ⟨q, rfl⟩
    · rw [hdiv]
      dsimp only [q]
      split_ifs with hle
      · rw [Nat.sub_add_cancel hle, hk]
      · have hadd : k.1 + h - 1 + h = k.1 + L₀ := by omega
        rw [hadd, pow_add, hα_per, mul_one, hk]

private noncomputable def varsigmaBasePhase (e l : ℕ) (lam γ₂ δ x : GF2 (e * (2 * l))) :
    ZMod 4 :=
  grAbsTrace (e * (2 * l))
      ((1 - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * teichmullerTwo x) +
    2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
      quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x))

private lemma varsigmaBasePhase_zero (e l : ℕ) (lam γ₂ δ : GF2 (e * (2 * l))) :
    varsigmaBasePhase e l lam γ₂ δ 0 = 0 := by
  simp [varsigmaBasePhase, grAbsTrace_zero, quadFormP_def]

private lemma varsigma_eq_sum_basePhase (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) :
    varsigma e l lam γ₁ γ₂ δ =
      ∑ x : GF2 (e * (2 * l)),
        omegaPow (varsigmaBasePhase e l lam γ₂ δ x) *
          omegaPow (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (γ₁ * x))) := by
  rw [varsigma_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← omegaPow_add]
  congr 1
  have hlin :
      (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
          teichmullerTwo x =
        (1 - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * teichmullerTwo x +
          2 * (teichmullerTwo γ₁ * teichmullerTwo x) := by
    ring
  rw [hlin, grAbsTrace_add, grAbsTrace_two_mul, map_mul, modTwo_teichmullerTwo,
    modTwo_teichmullerTwo]
  dsimp only [varsigmaBasePhase]
  ring

private lemma varsigmaBasePhase_add (e l : ℕ) (lam γ₂ η δ x : GF2 (e * (2 * l))) :
    varsigmaBasePhase e l lam (γ₂ + η) δ x =
      varsigmaBasePhase e l lam γ₂ δ x + twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (δ * x * η)) := by
  dsimp only [varsigmaBasePhase]
  have hlin :
      (1 - (1 + 2 * teichmullerTwo (γ₂ + η)) * teichmullerTwo δ) * teichmullerTwo x =
        (1 - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * teichmullerTwo x -
          2 * (teichmullerTwo δ * teichmullerTwo x * teichmullerTwo η) := by
    rw [two_mul_teichmullerTwo_add γ₂ η]
    ring
  rw [hlin, grAbsTrace_sub, grAbsTrace_two_mul, map_mul, map_mul, modTwo_teichmullerTwo,
    modTwo_teichmullerTwo, modTwo_teichmullerTwo, sub_eq_add_neg, twoMulOfGF2_add_self_neg]
  ring

/-- Parseval identity `∑ γ₁ : GF2 n, |ς(γ₁, γ₂, δ)|² = 2^(2n)`. -/
lemma varsigma_normSq_sum_eq {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    (lam γ₂ δ : GF2 (e * (2 * l))) :
    ∑ γ₁ : GF2 (e * (2 * l)), Complex.normSq (varsigma e l lam γ₁ γ₂ δ) =
      (2 : ℝ) ^ (2 * (e * (2 * l))) := by
  classical
  let n := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  let c : GF2 n → ℂ := fun x ↦ omegaPow (varsigmaBasePhase e l lam γ₂ δ x)
  have hcsq : ∀ x : GF2 n, c x * starRingEnd ℂ (c x) = 1 := fun x ↦ by
    dsimp only [c]
    rw [← omegaPow_neg, ← omegaPow_add, add_neg_cancel, omegaPow_zero]
  have hcomplex :
      ((∑ γ₁ : GF2 n, Complex.normSq (varsigma e l lam γ₁ γ₂ δ) : ℝ) : ℂ) =
        (2 : ℂ) ^ (2 * n) := by
    push_cast
    have hterm : ∀ γ₁ : GF2 n,
        (Complex.normSq (varsigma e l lam γ₁ γ₂ δ) : ℂ) =
          ∑ x : GF2 n, ∑ y : GF2 n,
            c x * starRingEnd ℂ (c y) *
              omegaPow (twoMulOfGF2 (gfAbsTrace n ((x + y) * γ₁))) := by
      intro γ₁
      rw [← Complex.mul_conj, varsigma_eq_sum_basePhase e l lam γ₁ γ₂ δ]
      change (∑ x : GF2 n, c x * omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * x)))) *
          starRingEnd ℂ (∑ y : GF2 n, c y * omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y)))) = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hconj :
          starRingEnd ℂ (omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y)))) =
            omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y))) := by
        rw [← omegaPow_neg, twoMulOfGF2_add_self_neg]
      rw [map_mul, hconj]
      have hmul_om :
          omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * x))) *
              omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y))) =
            omegaPow (twoMulOfGF2 (gfAbsTrace n ((x + y) * γ₁))) := by
        rw [← omegaPow_add, ← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n _)
          (gfAbsTrace_eq_zero_or_one n _), ← gfAbsTrace_add,
          show γ₁ * x + γ₁ * y = (x + y) * γ₁ by ring]
      calc
        c x * omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * x))) *
            (starRingEnd ℂ (c y) * omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y))))
          = c x * starRingEnd ℂ (c y) *
              (omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * x))) *
                omegaPow (twoMulOfGF2 (gfAbsTrace n (γ₁ * y)))) := by ring
        _ = _ := by rw [hmul_om]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ x : GF2 n,
        (∑ γ₁ : GF2 n, ∑ y : GF2 n,
          c x * starRingEnd ℂ (c y) *
            omegaPow (twoMulOfGF2 (gfAbsTrace n ((x + y) * γ₁)))) =
        (2 : ℂ) ^ n := by
      intro x
      rw [Finset.sum_comm]
      have horth : ∀ y : GF2 n,
          (∑ γ₁ : GF2 n,
            c x * starRingEnd ℂ (c y) *
              omegaPow (twoMulOfGF2 (gfAbsTrace n ((x + y) * γ₁)))) =
          if y = x then (2 : ℂ) ^ n else 0 := by
        intro y
        rw [← Finset.mul_sum, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn (x + y)]
        have hxy : x + y = 0 ↔ y = x := by
          constructor
          · intro h0
            calc
              y = (x + y) + x := by rw [add_comm x y, add_assoc, CharTwo.add_self_eq_zero x,
                add_zero]
              _ = x := by rw [h0, zero_add]
          · rintro rfl; exact CharTwo.add_self_eq_zero _
        simp only [hxy]
        split_ifs with h1
        · rw [h1, hcsq x, one_mul]
        · rw [mul_zero]
      simp_rw [horth]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_gf2 (by omega), nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← two_mul]
  exact_mod_cast hcomplex

/-- In Case `(2)`, only `2^(n - e) < 2^(n - 1)` values of `γ₁` give nonzero `ς(γ₁, γ₂, δ)`,
forcing `ς(η₁, γ₂, δ) = 0` for at least one `η₁ ∈ G` in EVERY valid half-set `G`. -/
lemma exists_varsigma_eq_zero_in_halfSet {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G)
    (γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1)
    (htrace : gfTrace e (2 * l) ((1 + δ)⁻¹) = (lam ^ 2 + 1) / lam ^ 2) :
    ∃ η₁ ∈ G, varsigma e l lam η₁ γ₂ δ = 0 := by
  classical
  let n := e * (2 * l)
  let NZ := Finset.univ.filter fun γ₁ : GF2 n ↦ varsigma e l lam γ₁ γ₂ δ ≠ 0
  have hsum := varsigma_normSq_sum_eq (by omega) hl lam γ₂ δ
  have hnz_eq :
      (∑ γ₁ : GF2 n, Complex.normSq (varsigma e l lam γ₁ γ₂ δ)) =
        (NZ.card : ℝ) * (2 : ℝ) ^ (n + e) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (GF2 n))
      (fun γ₁ ↦ varsigma e l lam γ₁ γ₂ δ ≠ 0)]
    have hzero_sum :
        (∑ γ₁ ∈ Finset.univ.filter (fun γ₁ : GF2 n ↦ ¬ varsigma e l lam γ₁ γ₂ δ ≠ 0),
          Complex.normSq (varsigma e l lam γ₁ γ₂ δ)) = 0 := by
      refine Finset.sum_eq_zero fun γ₁ hγ₁ ↦ ?_
      have h0 : varsigma e l lam γ₁ γ₂ δ = 0 := not_ne_iff.mp (Finset.mem_filter.mp hγ₁).2
      rw [h0, Complex.normSq_zero]
    have hconst : ∀ γ₁ ∈ NZ, Complex.normSq (varsigma e l lam γ₁ γ₂ δ) = (2 : ℝ) ^ (n + e) := by
      intro γ₁ hγ₁
      have hne : varsigma e l lam γ₁ γ₂ δ ≠ 0 := (Finset.mem_filter.mp hγ₁).2
      exact (varsigma_case2_normSq (by omega) hl hlam hlam0 hlam1 γ₁ γ₂ hδ1 htrace).resolve_right
        hne
    rw [hzero_sum, add_zero, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hnz_eq] at hsum
  have hnat_mul : NZ.card * 2 ^ (n + e) = 2 ^ (2 * n) := by
    have hcast : ((NZ.card * 2 ^ (n + e) : ℕ) : ℝ) = ((2 ^ (2 * n) : ℕ) : ℝ) := by
      push_cast; exact hsum
    exact Nat.cast_injective hcast
  have hle_exp : e ≤ n := Nat.le_mul_of_pos_right e (by omega)
  have hpow_mul : 2 ^ (2 * n) = 2 ^ (n - e) * 2 ^ (n + e) := by
    rw [← pow_add]; congr 1; omega
  have hNZ_card : NZ.card = 2 ^ (n - e) := by
    rw [hpow_mul] at hnat_mul
    exact Nat.mul_right_cancel (Nat.two_pow_pos (n + e)) hnat_mul
  have hn1 : 1 ≤ n := by dsimp only [n]; nlinarith
  have hlt_card : NZ.card < G.card := by
    rw [hNZ_card, hG.card]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  by_contra hall
  push Not at hall
  have hsub : G ⊆ NZ := fun γ₁ hγ₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ γ₁, hall γ₁ hγ₁⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma exists_gfAbsTrace_one_in_halfSet {n : ℕ} (hn : 1 ≤ n)
    {x₀ w : GF2 n} (hw0 : w ≠ 0) (hw_ne : w ≠ x₀) :
    ∃ η : GF2 n, gfAbsTrace n (x₀ * η) = 0 ∧ gfAbsTrace n (w * η) = 1 := by
  obtain ⟨z, hz⟩ := exists_gfAbsTrace_eq_one hn
  have hz1 : gfAbsTrace n (w * (w⁻¹ * z)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul, hz]
  by_cases hmem : gfAbsTrace n (x₀ * (w⁻¹ * z)) = 0
  · exact ⟨w⁻¹ * z, hmem, hz1⟩
  · have hxz1 : gfAbsTrace n (x₀ * (w⁻¹ * z)) = 1 :=
      (gfAbsTrace_eq_zero_or_one n (x₀ * (w⁻¹ * z))).resolve_left hmem
    have hwx_ne : w + x₀ ≠ 0 := by
      intro h0; exact hw_ne (CharTwo.add_eq_zero.mp h0)
    obtain ⟨u, hu⟩ := exists_gfAbsTrace_eq_one hn
    let v := (w + x₀)⁻¹ * u
    have hv1 : gfAbsTrace n ((w + x₀) * v) = 1 := by
      dsimp only [v]
      rw [← mul_assoc, mul_inv_cancel₀ hwx_ne, one_mul, hu]
    rw [add_mul, gfAbsTrace_add] at hv1
    by_cases hv_mem : gfAbsTrace n (x₀ * v) = 0
    · rw [hv_mem, add_zero] at hv1
      exact ⟨v, hv_mem, hv1⟩
    · have hxv1 : gfAbsTrace n (x₀ * v) = 1 :=
        (gfAbsTrace_eq_zero_or_one n (x₀ * v)).resolve_left hv_mem
      have hwv0 : gfAbsTrace n (w * v) = 0 := by
        rw [hxv1] at hv1
        rcases gfAbsTrace_eq_zero_or_one n (w * v) with h0 | h1
        · exact h0
        · rw [h1, CharTwo.add_self_eq_zero] at hv1
          exact absurd hv1 zero_ne_one
      refine ⟨v + w⁻¹ * z, ?_, ?_⟩
      · rw [mul_add, gfAbsTrace_add, hxv1, hxz1, CharTwo.add_self_eq_zero]
      · rw [mul_add, gfAbsTrace_add, hwv0, hz1, zero_add]

/-- On the nonzero half-set `G = {x | tr_1^n(x₀ x) = 1}` (`0 ∉ G`), for any `δ ≠ 0, 1` and any
offset `c_off`, there exist `η₁, η₂ ∈ G` such that `ς(η₁, η₂ + c_off, δ) ≠ 0`. -/
lemma exists_halfSet_varsigma_ne_zero {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    (lam c_off : GF2 (e * (2 * l))) {x₀ δ : GF2 (e * (2 * l))}
    (hx₀ : gfAbsTrace (e * (2 * l)) x₀ = 1) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    let G := Finset.univ.filter fun x : GF2 (e * (2 * l)) ↦ gfAbsTrace (e * (2 * l)) (x₀ * x) = 1
    ∃ η₁ ∈ G, ∃ η₂ ∈ G, varsigma e l lam η₁ (η₂ + c_off) δ ≠ 0 := by
  let n := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  let G : Finset (GF2 n) := Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 1
  have hsum_G : ∀ γ₂ : GF2 n,
      (2 : ℂ) * ∑ η₁ ∈ G, varsigma e l lam η₁ γ₂ δ =
        (2 : ℂ) ^ n * (1 - omegaPow (varsigmaBasePhase e l lam γ₂ δ x₀)) := by
    intro γ₂
    have hinner : ∀ x : GF2 n,
        (∑ η₁ ∈ G, (2 : ℂ) * omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x)))) =
          (if x = 0 then (2 : ℂ) ^ n else 0) - (if x = x₀ then (2 : ℂ) ^ n else 0) := by
      intro x
      have hrew :
          (∑ η₁ ∈ G, (2 : ℂ) * omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x)))) =
          ∑ η₁ : GF2 n,
            (1 - omegaPow (twoMulOfGF2 (gfAbsTrace n (x₀ * η₁)))) *
              omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x))) := by
        have hsum_ite :
            (∑ η₁ ∈ G, (2 : ℂ) * omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x)))) =
              ∑ η₁ : GF2 n,
                if η₁ ∈ G then (2 : ℂ) * omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x)))
                else 0 := by
          conv_lhs => rw [← Finset.univ_inter G, ← Finset.sum_ite_mem Finset.univ G]
        rw [hsum_ite]
        refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
        by_cases hmem : η₁ ∈ G
        · have htr1 : gfAbsTrace n (x₀ * η₁) = 1 := (Finset.mem_filter.mp hmem).2
          simp only [hmem, ↓reduceIte, htr1, twoMulOfGF2_one, omegaPow_two]
          ring
        · have htr0 : gfAbsTrace n (x₀ * η₁) = 0 :=
            (gfAbsTrace_eq_zero_or_one n (x₀ * η₁)).resolve_right fun h1 ↦
              hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          simp only [hmem, ↓reduceIte, htr0, twoMulOfGF2_zero, omegaPow_zero]
          ring
      rw [hrew]
      have hterm_add : ∀ η₁ : GF2 n,
          (1 - omegaPow (twoMulOfGF2 (gfAbsTrace n (x₀ * η₁)))) *
              omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x))) =
            omegaPow (twoMulOfGF2 (gfAbsTrace n (x * η₁))) -
              omegaPow (twoMulOfGF2 (gfAbsTrace n ((x + x₀) * η₁))) := by
        intro η₁
        rw [sub_mul, one_mul, mul_comm η₁ x, ← omegaPow_add,
          ← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one n _) (gfAbsTrace_eq_zero_or_one n _),
          ← gfAbsTrace_add, show x₀ * η₁ + x * η₁ = (x + x₀) * η₁ by ring]
      simp_rw [hterm_add, Finset.sum_sub_distrib, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn]
      congr 1
      have hxeq : x + x₀ = 0 ↔ x = x₀ := by
        constructor
        · intro h0
          calc
            x = (x + x₀) + x₀ := by rw [add_assoc, CharTwo.add_self_eq_zero x₀, add_zero]
            _ = x₀ := by rw [h0, zero_add]
        · rintro rfl; exact CharTwo.add_self_eq_zero _
      simp only [hxeq]
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl; rw [gfAbsTrace_zero] at hx₀; exact zero_ne_one hx₀
    have hsplit : ∀ x : GF2 n,
        omegaPow (varsigmaBasePhase e l lam γ₂ δ x) *
            ((if x = 0 then (2 : ℂ) ^ n else 0) - (if x = x₀ then (2 : ℂ) ^ n else 0)) =
          (if x = 0 then (2 : ℂ) ^ n else 0) -
            (if x = x₀ then (2 : ℂ) ^ n * omegaPow (varsigmaBasePhase e l lam γ₂ δ x₀)
              else 0) := fun x ↦ by
      by_cases h1 : x = 0
      · simp [h1, hx₀0.symm, varsigmaBasePhase_zero]
      · by_cases h2 : x = x₀
        · simp [h2, hx₀0, mul_comm]
        · simp [h1, h2]
    calc
      (2 : ℂ) * ∑ η₁ ∈ G, varsigma e l lam η₁ γ₂ δ
        = ∑ x : GF2 n,
            omegaPow (varsigmaBasePhase e l lam γ₂ δ x) *
              ∑ η₁ ∈ G, (2 : ℂ) * omegaPow (twoMulOfGF2 (gfAbsTrace n (η₁ * x))) := by
          simp_rw [varsigma_eq_sum_basePhase e l lam _ γ₂ δ]
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          refine Finset.sum_congr rfl fun η₁ _ ↦ by ring
      _ = ∑ x : GF2 n,
            omegaPow (varsigmaBasePhase e l lam γ₂ δ x) *
              ((if x = 0 then (2 : ℂ) ^ n else 0) - (if x = x₀ then (2 : ℂ) ^ n else 0)) := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [hinner x]
      _ = ∑ x : GF2 n,
            ((if x = 0 then (2 : ℂ) ^ n else 0) -
              (if x = x₀ then (2 : ℂ) ^ n * omegaPow (varsigmaBasePhase e l lam γ₂ δ x₀)
                else 0)) := by
          refine Finset.sum_congr rfl fun x _ ↦ hsplit x
      _ = (2 : ℂ) ^ n - (2 : ℂ) ^ n * omegaPow (varsigmaBasePhase e l lam γ₂ δ x₀) := by
          simp [Finset.sum_sub_distrib]
      _ = (2 : ℂ) ^ n * (1 - omegaPow (varsigmaBasePhase e l lam γ₂ δ x₀)) := by ring
  have h1_mem : (1 : GF2 n) ∈ G := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ 1, by rw [mul_one, hx₀]⟩
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl; rw [gfAbsTrace_zero] at hx₀; exact zero_ne_one hx₀
  have hwx_ne0 : δ * x₀ ≠ 0 := mul_ne_zero hδ0 hx₀0
  have hwx_nex₀ : δ * x₀ ≠ x₀ := by
    intro h0; exact hδ1 (mul_right_cancel₀ hx₀0 (h0.trans (one_mul x₀).symm))
  obtain ⟨v, hv0, hv_tr⟩ := exists_gfAbsTrace_one_in_halfSet hn hwx_ne0 hwx_nex₀
  let ηstar : GF2 n := 1 + v
  have hηstar_mem : ηstar ∈ G := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [ηstar]
    rw [mul_add, mul_one, gfAbsTrace_add, hx₀, hv0, add_zero]
  by_cases hzero_sum : 1 - omegaPow (varsigmaBasePhase e l lam (1 + c_off) δ x₀) ≠ 0
  · have hsum_ne : (∑ η₁ ∈ G, varsigma e l lam η₁ (1 + c_off) δ) ≠ 0 := by
      intro h0
      have hmul := hsum_G (1 + c_off)
      rw [h0, mul_zero] at hmul
      exact (mul_ne_zero (pow_ne_zero n (by norm_num)) hzero_sum) hmul.symm
    obtain ⟨η₁, hη₁, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨η₁, hη₁, 1, h1_mem, hne⟩
  · push Not at hzero_sum
    have hshift_eq :
        omegaPow (varsigmaBasePhase e l lam (ηstar + c_off) δ x₀) =
          -omegaPow (varsigmaBasePhase e l lam (1 + c_off) δ x₀) := by
      rw [show ηstar + c_off = (1 + c_off) + v by dsimp only [ηstar]; ring,
        varsigmaBasePhase_add, hv_tr, twoMulOfGF2_one, omegaPow_add, omegaPow_two, mul_neg_one]
    have hne1 : 1 - omegaPow (varsigmaBasePhase e l lam (ηstar + c_off) δ x₀) ≠ 0 := by
      rw [hshift_eq, show omegaPow (varsigmaBasePhase e l lam (1 + c_off) δ x₀) = 1 from
        (sub_eq_zero.mp hzero_sum).symm]
      norm_num
    have hsum_ne : (∑ η₁ ∈ G, varsigma e l lam η₁ (ηstar + c_off) δ) ≠ 0 := by
      intro h0
      have hmul := hsum_G (ηstar + c_off)
      rw [h0, mul_zero] at hmul
      exact (mul_ne_zero (pow_ne_zero n (by norm_num)) hne1) hmul.symm
    obtain ⟨η₁, hη₁, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ⟨η₁, hη₁, ηstar, hηstar_mem, hne⟩

/-- `{x | tr_1^n(x₀ x) = 1}` is a valid half-set excluding `0` whenever `tr_1^n(x₀) = 1`. -/
lemma isValidHalfSet_oneTrace {n : ℕ} (hn : 1 ≤ n) {x₀ : GF2 n}
    (hx₀ : gfAbsTrace n x₀ = 1) :
    IsValidHalfSet n (Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 1) ∧
      (0 : GF2 n) ∉ Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 1 := by
  let G : Finset (GF2 n) := Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 1
  refine ⟨(isValidHalfSet_iff n G).mpr ⟨?_, ?_⟩, ?_⟩
  · have hcompl : Finset.univ \ G = G.image (fun x : GF2 n ↦ x + 1) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_image, G]
      constructor
      · intro hy
        refine ⟨y + 1, ?_, ?_⟩
        · rw [mul_add, mul_one, gfAbsTrace_add, hx₀]
          rcases gfAbsTrace_eq_zero_or_one n (x₀ * y) with h0 | h1
          · rw [h0, zero_add]
          · exact absurd h1 hy
        · rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
      · rintro ⟨x, hx, rfl⟩
        rw [mul_add, mul_one, gfAbsTrace_add, hx, hx₀, CharTwo.add_self_eq_zero]
        exact zero_ne_one
    have hdisj : Disjoint G (G.image (fun x : GF2 n ↦ x + 1)) := by
      rw [← hcompl]; exact disjoint_sdiff_self_right
    have hunion : G ∪ G.image (fun x : GF2 n ↦ x + 1) = Finset.univ := by
      rw [← hcompl]; exact Finset.union_sdiff_of_subset (Finset.subset_univ G)
    have hsum : G.card + (G.image (fun x : GF2 n ↦ x + 1)).card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_gf2 (by omega)]
    have himg : (G.image (fun x : GF2 n ↦ x + 1)).card = G.card :=
      Finset.card_image_of_injective G (add_left_injective 1)
    rw [himg, ← two_mul] at hsum
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    exact Nat.mul_left_cancel (by decide : 0 < 2) (hsum.trans hpow)
  · intro x hx y hy hxy
    have hx' : gfAbsTrace n (x₀ * x) = 1 := (Finset.mem_filter.mp hx).2
    have hy' : gfAbsTrace n (x₀ * y) = 1 := (Finset.mem_filter.mp hy).2
    rw [hxy, mul_add, mul_one, gfAbsTrace_add, hy', hx₀, CharTwo.add_self_eq_zero] at hx'
    exact zero_ne_one hx'
  · intro h0
    have h := (Finset.mem_filter.mp h0).2
    rw [mul_zero, gfAbsTrace_zero] at h
    exact zero_ne_one h

/-- For odd `n + e = 2 * k + 1` and nonzero Case `(2)` `w = ς(γ₁, γ₂, δ)`,
`w + w* = ± 2 ^ (k + 1)`. -/
lemma varsigma_add_star_case2_odd {e l : ℕ}
    {lam γ₁ γ₂ δ : GF2 (e * (2 * l))}
    (hodd : Odd (e * (2 * l) + e))
    (hnorm : Complex.normSq (varsigma e l lam γ₁ γ₂ δ) = (2 : ℝ) ^ (e * (2 * l) + e)) :
    let w := varsigma e l lam γ₁ γ₂ δ
    let k := (e * (2 * l) + e) / 2
    w + starRingEnd ℂ w = (2 : ℂ) ^ (k + 1) ∨ w + starRingEnd ℂ w = -(2 : ℂ) ^ (k + 1) := by
  classical
  let n := e * (2 * l)
  obtain ⟨k, hk⟩ := hodd
  have hk_div : (n + e) / 2 = k := by omega
  obtain ⟨u, v, huv⟩ := exists_gaussianInt_sum_omegaPow Finset.univ
    (fun x : GF2 n ↦
      grAbsTrace n ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) *
          teichmullerTwo δ) * teichmullerTwo x) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)))
  have hw_eq : varsigma e l lam γ₁ γ₂ δ = (u : ℂ) + (v : ℂ) * omega := huv
  rw [hk] at hnorm
  rw [hw_eq] at hnorm ⊢
  have hmem := gaussianInt_mem_of_normSq_eq_two_pow_odd hnorm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  dsimp only
  rw [hk_div]
  rcases hmem with h | h | h | h <;> rw [h]
  · left; simp only [map_mul, map_add, map_one, map_pow, map_ofNat, star_omega, pow_succ]; ring
  · left; simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, star_omega, pow_succ]; ring
  · right; simp only [map_mul, map_add, map_neg, map_one, map_pow, map_ofNat, star_omega,
      pow_succ]; ring
  · right; simp only [map_mul, map_sub, map_neg, map_one, map_pow, map_ofNat, star_omega,
      pow_succ]; ring

/-- Exclusion of `± 2 ^ (k + 1)` from `{0, ± 2 ^ (e * l + 1), ± 2 ^ ((n + e) / 2 + 1)}`
when `2 * k + 1 = n + e` and `2 ≤ e`. -/
lemma two_pow_k_add_one_ne_diffSet {e l k : ℕ} (he : 2 ≤ e)
    (hk : 2 * k + 1 = e * (2 * l) + e)
    (z : ℂ) (hz : z = (2 : ℂ) ^ (k + 1) ∨ z = -(2 : ℂ) ^ (k + 1)) :
    z ∉ ({0, (2 : ℂ) ^ (e * l + 1), -(2 : ℂ) ^ (e * l + 1),
      (↑((2 : ℝ) ^ (((e * (2 * l) : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ),
      -(↑((2 : ℝ) ^ (((e * (2 * l) : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ)} : Set ℂ) := by
  intro hmem
  have hre_sq : (z.re) ^ 2 = (2 : ℝ) ^ (2 * k + 2) := by
    rcases hz with rfl | rfl
    · have : ((2 : ℂ) ^ (k + 1)).re = (2 : ℝ) ^ (k + 1) := by norm_cast
      rw [this, ← pow_mul]; congr 1; omega
    · have : ((2 : ℂ) ^ (k + 1)).re = (2 : ℝ) ^ (k + 1) := by norm_cast
      rw [Complex.neg_re, this, neg_sq, ← pow_mul]; congr 1; omega
  have hk_lin : 2 * k + 1 = 2 * (e * l) + e := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h
  · have hre := congrArg (fun c : ℂ ↦ c.re ^ 2) h
    rw [hre_sq, Complex.zero_re, zero_pow two_ne_zero] at hre
    exact (pow_ne_zero (2 * k + 2) (by norm_num : (2 : ℝ) ≠ 0)) hre
  · have hre := congrArg (fun c : ℂ ↦ c.re ^ 2) h
    have hr : ((2 : ℂ) ^ (e * l + 1)).re = (2 : ℝ) ^ (e * l + 1) := by norm_cast
    rw [hre_sq, hr, ← pow_mul] at hre
    have hinj : 2 * k + 2 = (e * l + 1) * 2 :=
      StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hre
    omega
  · have hre := congrArg (fun c : ℂ ↦ c.re ^ 2) h
    have hr : ((2 : ℂ) ^ (e * l + 1)).re = (2 : ℝ) ^ (e * l + 1) := by norm_cast
    rw [hre_sq, Complex.neg_re, hr, neg_sq, ← pow_mul] at hre
    have hinj : 2 * k + 2 = (e * l + 1) * 2 :=
      StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hre
    omega
  · have hre := congrArg (fun c : ℂ ↦ c.re ^ 2) h
    rw [hre_sq, Complex.ofReal_re, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)] at hre
    have hexp : (((e * (2 * l) : ℝ) + (e : ℝ)) / 2 + 1) * 2 = ((2 * k + 3 : ℕ) : ℝ) := by
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = ((e * (2 * l) + e : ℕ) : ℝ) := congrArg Nat.cast hk
      push_cast at hcast ⊢
      linarith
    rw [Nat.cast_ofNat, hexp, Real.rpow_natCast] at hre
    have hinj : 2 * k + 2 = 2 * k + 3 :=
      StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hre
    omega
  · have hre := congrArg (fun c : ℂ ↦ c.re ^ 2) h
    rw [hre_sq, Complex.neg_re, Complex.ofReal_re, neg_sq, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num)] at hre
    have hexp : (((e * (2 * l) : ℝ) + (e : ℝ)) / 2 + 1) * 2 = ((2 * k + 3 : ℕ) : ℝ) := by
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = ((e * (2 * l) + e : ℕ) : ℝ) := congrArg Nat.cast hk
      push_cast at hcast ⊢
      linarith
    rw [Nat.cast_ofNat, hexp, Real.rpow_natCast] at hre
    have hinj : 2 * k + 2 = 2 * k + 3 :=
      StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hre
    omega

end

end Papers.arxiv_1101_3398
