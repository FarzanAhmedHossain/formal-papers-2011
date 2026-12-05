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

public import Papers.arxiv_1101_3398.Correlation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Quadriphase Sequence Family `ℒ`, Cyclic Distinctness, and Cross-Correlation Bound

This module formalizes Definition 1, Lemma 1, and Theorem 1 from Section 3 of
Wenping Ma, *"New Quadriphase Sequences families with Larger Linear Span and Size"*:

- **Definition 1** (`LParams`, `familyLSeq`, `familyLTopSeq`, `familyL`, `card_familyL_index`):
  for `n = e * m` (`2 ≤ e`, `2 ≤ m`), `1 ≤ ρ < n / 2`, and `λ ∈ GF(2^e) \ {0, 1}`, the family `ℒ`
  consists of `2 ^ (ρ * n) + 1` quadriphase sequences over `ZMod 4` of period `2 ^ n - 1`.
- **Lemma 1** (`familyL_cyclically_distinct`, `familyL_injective`):
  all `2 ^ (ρ * n) + 1` sequences in `ℒ` are cyclically distinct.
- **Theorem 1** (`familyL_corr_eq6`, `familyL_corr_eq7`, `familyLTopSeq_corr_of_ne_zero`,
  `familyL_corr_eq8`, `familyL_corr_bound`, `familyL_maxCorrMagnitude_le`):
  explicit correlation bounds (6), (7), (8) and the maximum nontrivial correlation bound
  `R_max ≤ 1 + 2 ^ ((n + 2 * (ρ - 1) + 2 * e) / 2)`.

## Main declarations

- `Papers.arxiv_1101_3398.LParams`: parameter space `T^ρ` indexing the first `2 ^ (ρ * n)`
  sequences.
- `Papers.arxiv_1101_3398.familyLSeq`, `Papers.arxiv_1101_3398.familyLTopSeq`,
  `Papers.arxiv_1101_3398.familyL`: Definition 1 sequence family `ℒ`.
- `Papers.arxiv_1101_3398.card_familyL_index`: cardinality `2 ^ (ρ * (e * m)) + 1`.
- `Papers.arxiv_1101_3398.familyL_cyclically_distinct`,
  `Papers.arxiv_1101_3398.familyL_injective`: Lemma 1.
- `Papers.arxiv_1101_3398.familyL_corr_bound`,
  `Papers.arxiv_1101_3398.familyL_maxCorrMagnitude_le`: Theorem 1.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 3, Definition 1 (`familyLSeq`, `familyLTopSeq`, `familyL`).
  - Section 3, Lemma 1 (`familyL_cyclically_distinct`).
  - Section 3.1, Eqs. (3)–(8) and Theorem 1 (`familyL_corr_eq6`, `familyL_corr_eq7`,
    `familyL_corr_eq8`, `familyL_corr_bound`, `familyL_maxCorrMagnitude_le`).

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section BasicHelpers

private lemma twoMulOfGF2_sum_gfAbsTrace_add {n : ℕ} {ι : Type*} (S : Finset ι) (f g : ι → GF2 n) :
    twoMulOfGF2 (∑ k ∈ S, gfAbsTrace n (f k)) + twoMulOfGF2 (∑ k ∈ S, gfAbsTrace n (g k)) =
      twoMulOfGF2 (∑ k ∈ S, gfAbsTrace n (f k + g k)) := by
  rw [← twoMulOfGF2_add (sum_gfAbsTrace_eq_zero_or_one S f) (sum_gfAbsTrace_eq_zero_or_one S g),
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (gfAbsTrace_add n (f k) (g k)).symm

private lemma one_lt_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  omega

private noncomputable def zmodPeriodEquivNonzero {n : ℕ} (hn : 2 ≤ n) :
    ZMod (2 ^ n - 1) ≃ {x : GF2 n // x ≠ 0} := by
  classical
  let : Fintype (GF2 n) := Fintype.ofFinite (GF2 n)
  have : NeZero (2 ^ n - 1) := ⟨by have := one_lt_two_pow_sub_one hn; omega⟩
  let f : ZMod (2 ^ n - 1) → {x : GF2 n // x ≠ 0} := fun t ↦
    ⟨(modTwo n (teichmullerGen n)) ^ t.val, pow_ne_zero _ (modTwo_teichmullerGen_ne_zero n)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := exists_pow_modTwo_teichmullerGen (by omega) hx
    refine ⟨(r.1 : ZMod (2 ^ n - 1)), Subtype.ext ?_⟩
    dsimp only [f]
    rw [ZMod.val_natCast_of_lt r.2, hr]
  have hcard : Fintype.card (ZMod (2 ^ n - 1)) = Fintype.card {x : GF2 n // x ≠ 0} := by
    rw [ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : GF2 n),
      card_gf2 (by omega)]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩)

private lemma sum_zmod_period_eq_sum_nonzero {n : ℕ} [NeZero (2 ^ n - 1)]
    (hn : 2 ≤ n) (g : GF2 n → ℂ) :
    (∑ t : ZMod (2 ^ n - 1), g ((modTwo n (teichmullerGen n)) ^ t.val)) =
      ∑ x ∈ Finset.univ.filter (fun x : GF2 n ↦ x ≠ 0), g x := by
  classical
  rw [Fintype.sum_equiv (zmodPeriodEquivNonzero hn)
    (fun t ↦ g ((modTwo n (teichmullerGen n)) ^ t.val))
    (fun u : {x : GF2 n // x ≠ 0} ↦ g u.1) (fun _ ↦ rfl)]
  have hsub : ∑ u : {x : GF2 n // x ≠ 0}, g u.1 =
      ∑ x ∈ Finset.univ.filter (fun x : GF2 n ↦ x ≠ 0), g x :=
    (Finset.sum_subtype (Finset.univ.filter fun x : GF2 n ↦ x ≠ 0) (fun x ↦ by simp) g).symm
  exact hsub

private lemma sum_zmod_period_add_one {n : ℕ} [NeZero (2 ^ n - 1)]
    (hn : 2 ≤ n) {g : GF2 n → ℂ} (hg0 : g 0 = 1) :
    (∑ t : ZMod (2 ^ n - 1), g ((modTwo n (teichmullerGen n)) ^ t.val)) + 1 =
      ∑ x : GF2 n, g x := by
  classical
  rw [sum_zmod_period_eq_sum_nonzero hn, ← hg0]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (GF2 n))
    (fun x : GF2 n ↦ x ≠ 0) g
  have hfilt : Finset.univ.filter (fun x : GF2 n ↦ ¬x ≠ 0) = {0} := by ext x; simp
  rw [hfilt, Finset.sum_singleton] at hsplit
  exact hsplit

private lemma val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one {n : ℕ} (hn : 2 ≤ n)
    {τ : ZMod (2 ^ n - 1)} (h : (modTwo n (teichmullerGen n)) ^ τ.val = 1) :
    τ = 0 := by
  have : NeZero (2 ^ n - 1) := ⟨by have := one_lt_two_pow_sub_one hn; omega⟩
  have h0 : ((modTwo n (teichmullerGen n)) ^ (0 : ZMod (2 ^ n - 1)).val) = 1 := by simp
  refine (zmodPeriodEquivNonzero hn).injective (Subtype.ext ?_)
  dsimp only [zmodPeriodEquivNonzero, Equiv.ofBijective_apply]
  exact h.trans h0.symm

end BasicHelpers

section DefinitionOne

/-- Parameter space `T^ρ` indexing the first `2 ^ (ρ * n)` sequences of Family `ℒ`. -/
abbrev LParams (e m ρ : ℕ) : Type :=
  GF2 (e * m) × (Fin (ρ - 1) → GF2 (e * m))

/-- Sequence `s_i(t)` of period `2 ^ (e * m) - 1` in Family `ℒ` for `1 ≤ i ≤ 2 ^ (ρ * n)`
(Definition 1 of the paper). -/
@[expose] noncomputable def familyLSeq (e m ρ : ℕ) (lam : GF2 (e * m)) (p : LParams e m ρ) :
    QuadriphaseSeq (2 ^ (e * m) - 1) :=
  fun t ↦
    grAbsTrace (e * m) ((1 + 2 * teichmullerTwo p.1) * teichmullerGen (e * m) ^ t.val) +
      2 * ∑ k : Fin (ρ - 1),
        grAbsTrace (e * m)
          (teichmullerTwo (p.2 k) * (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) +
      2 * quadFormP e m (teichmullerTwo lam * teichmullerGen (e * m) ^ t.val)

lemma familyLSeq_def (e m ρ : ℕ) (lam : GF2 (e * m)) (p : LParams e m ρ)
    (t : ZMod (2 ^ (e * m) - 1)) :
    familyLSeq e m ρ lam p t =
      grAbsTrace (e * m) ((1 + 2 * teichmullerTwo p.1) * teichmullerGen (e * m) ^ t.val) +
        2 * ∑ k : Fin (ρ - 1),
          grAbsTrace (e * m)
            (teichmullerTwo (p.2 k) * (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) +
        2 * quadFormP e m (teichmullerTwo lam * teichmullerGen (e * m) ^ t.val) := rfl

/-- The `(2 ^ (ρ * n) + 1)`-st sequence `s_{2^(ρ n) + 1}(t) = 2 Tr_1^n(β^t)` in Family `ℒ`. -/
@[expose] noncomputable def familyLTopSeq (e m : ℕ) : QuadriphaseSeq (2 ^ (e * m) - 1) :=
  fun t ↦ 2 * grAbsTrace (e * m) (teichmullerGen (e * m) ^ t.val)

lemma familyLTopSeq_def (e m : ℕ) (t : ZMod (2 ^ (e * m) - 1)) :
    familyLTopSeq e m t = 2 * grAbsTrace (e * m) (teichmullerGen (e * m) ^ t.val) := rfl

/-- Quadriphase sequence family `ℒ` of size `2 ^ (ρ * n) + 1` and period `2 ^ n - 1`
(Definition 1 of the paper). -/
@[expose] noncomputable def familyL (e m ρ : ℕ) (lam : GF2 (e * m)) :
    Option (LParams e m ρ) → QuadriphaseSeq (2 ^ (e * m) - 1)
  | some p => familyLSeq e m ρ lam p
  | none => familyLTopSeq e m

@[simp]
lemma familyL_some (e m ρ : ℕ) (lam : GF2 (e * m)) (p : LParams e m ρ) :
    familyL e m ρ lam (some p) = familyLSeq e m ρ lam p := rfl

@[simp]
lemma familyL_none (e m ρ : ℕ) (lam : GF2 (e * m)) :
    familyL e m ρ lam none = familyLTopSeq e m := rfl

/-- The index set `Option (LParams e m ρ)` of Family `ℒ` has cardinality `2 ^ (ρ * (e * m)) + 1`. -/
theorem card_familyL_index (e m ρ : ℕ) [Fintype (GF2 (e * m))]
    (he : 1 ≤ e) (hm : 1 ≤ m) (hρ : 1 ≤ ρ) :
    Fintype.card (Option (LParams e m ρ)) = 2 ^ (ρ * (e * m)) + 1 := by
  have hem : e * m ≠ 0 := by nlinarith
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_gf2 hem,
    ← pow_mul, ← pow_add]
  congr 2
  calc
    e * m + (e * m) * (ρ - 1) = (e * m) * (1 + (ρ - 1)) := by ring
    _ = ρ * (e * m) := by rw [Nat.add_sub_of_le hρ]; ring

end DefinitionOne

section LemmaOne

private lemma two_mul_familyLSeq (e m ρ : ℕ) (lam : GF2 (e * m)) (p : LParams e m ρ)
    (t : ZMod (2 ^ (e * m) - 1)) :
    (2 : ZMod 4) * familyLSeq e m ρ lam p t =
      twoMulOfGF2 (gfAbsTrace (e * m) ((modTwo (e * m) (teichmullerGen (e * m))) ^ t.val)) := by
  dsimp only [familyLSeq]
  rw [mul_add, mul_add, zmod4_two_mul_two_mul, zmod4_two_mul_two_mul, add_zero, add_zero,
    two_mul_grAbsTrace]
  congr 1
  rw [map_mul, map_add, map_one, modTwo_two_mul, add_zero, one_mul, map_pow]

private lemma two_mul_familyLTopSeq (e m : ℕ) (t : ZMod (2 ^ (e * m) - 1)) :
    (2 : ZMod 4) * familyLTopSeq e m t = 0 :=
  zmod4_two_mul_two_mul _

private lemma eq_one_of_gfAbsTrace_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) {δ : GF2 n}
    (h : ∀ x : GF2 n, x ≠ 0 → gfAbsTrace n ((1 + δ) * x) = 0) :
    δ = 1 := by
  have hall : ∀ x : GF2 n, gfAbsTrace n ((1 + δ) * x) = 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact h x hx
  have h1d : 1 + δ = 0 := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
    have hev := hall ((1 + δ)⁻¹ * x₀)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, hx₀] at hev
    exact one_ne_zero hev
  exact (CharTwo.add_eq_zero.mp h1d).symm

private lemma exp_two_pow_add_two_pow_bounds {a b : ℕ} (hab : a ≠ b) :
    2 ^ max a b < 2 ^ a + 2 ^ b ∧ 2 ^ a + 2 ^ b < 2 ^ (max a b + 1) := by
  have hmin_lt : min a b < max a b := by omega
  have hmin_pos : 1 ≤ 2 ^ min a b := Nat.one_le_two_pow
  have hmin_lt_pow : 2 ^ min a b < 2 ^ max a b := Nat.pow_lt_pow_right (by decide) hmin_lt
  have hsum : 2 ^ a + 2 ^ b = 2 ^ min a b + 2 ^ max a b := by
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, add_comm]
  rw [hsum, pow_succ]
  omega

private lemma two_pow_ne_two_pow_add_two_pow (r a b : ℕ) (hab : a ≠ b) :
    2 ^ r ≠ 2 ^ a + 2 ^ b := by
  intro heq
  obtain ⟨hlt1, hlt2⟩ := exp_two_pow_add_two_pow_bounds hab
  rw [← heq] at hlt1 hlt2
  have h1 : max a b < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt1
  have h2 : r < max a b + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
  omega

private lemma two_pow_add_two_pow_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (heq : 2 ^ a₁ + 2 ^ b₁ = 2 ^ a₂ + 2 ^ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  obtain ⟨hlt1a, hlt1b⟩ := exp_two_pow_add_two_pow_bounds h₁
  obtain ⟨hlt2a, hlt2b⟩ := exp_two_pow_add_two_pow_bounds h₂
  have hmax : max a₁ b₁ = max a₂ b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ (max a₁ b₁ + 1) ≤ 2 ^ max a₂ b₂ :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hle : 2 ^ (max a₂ b₂ + 1) ≤ 2 ^ max a₁ b₁ :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hmax_pow : 2 ^ max a₁ b₁ = 2 ^ max a₂ b₂ := congrArg (2 ^ ·) hmax
  have hmin_pow : 2 ^ min a₁ b₁ = 2 ^ min a₂ b₂ := by
    have hs1 : 2 ^ a₁ + 2 ^ b₁ = 2 ^ min a₁ b₁ + 2 ^ max a₁ b₁ := by
      rcases le_total a₁ b₁ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
    have hs2 : 2 ^ a₂ + 2 ^ b₂ = 2 ^ min a₂ b₂ + 2 ^ max a₂ b₂ := by
      rcases le_total a₂ b₂ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
    omega
  have hmin : min a₁ b₁ = min a₂ b₂ :=
    (Nat.pow_right_injective (by decide : 1 < 2)) hmin_pow
  omega

private lemma linear_frob_trace_zero_imp_coeffs_zero {n ρ : ℕ} (hn : 4 ≤ n)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < n / 2) (c₀ : GF2 n) (c : Fin (ρ - 1) → GF2 n)
    (hall : ∀ x : GF2 n,
      gfAbsTrace n (c₀ * x + ∑ k : Fin (ρ - 1), c k * x ^ (1 + 2 ^ (k.1 + 1))) = 0) :
    c₀ = 0 ∧ c = 0 := by
  let exp1 : ℕ → ℕ := fun r ↦ 2 ^ r
  let exp2 : ℕ → Fin (ρ - 1) → ℕ := fun r k ↦ 2 ^ r + 2 ^ ((r + k.1 + 1) % n)
  have hexp2_ne : ∀ (r : ℕ) (k : Fin (ρ - 1)), r ≠ (r + k.1 + 1) % n := by
    intro r k h
    have hk_lt : k.1 + 1 < n := by omega
    have hr_lt : r < n := h ▸ Nat.mod_lt _ (by omega)
    have h1 : ((r + k.1 + 1) % n + (n - r)) % n = (r + (n - r)) % n := by rw [← h]
    have h1' : (r + k.1 + 1 + (n - r)) % n = (r + (n - r)) % n := by
      rw [Nat.add_mod (r + k.1 + 1) (n - r) n, ← h1, Nat.add_mod ((r + k.1 + 1) % n) (n - r) n,
        Nat.mod_mod]
    rw [show r + k.1 + 1 + (n - r) = n + (k.1 + 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hk_lt, Nat.add_sub_of_le (le_of_lt hr_lt), Nat.mod_self] at h1'
    omega
  have hexp1_lt : ∀ r < n, exp1 r < 2 ^ n := fun r hr ↦ Nat.pow_lt_pow_right (by decide) hr
  have hexp2_lt : ∀ (r : ℕ) (_ : r < n) (k : Fin (ρ - 1)), exp2 r k < 2 ^ n := by
    intro r hr k
    dsimp only [exp2]
    set s := (r + k.1 + 1) % n
    have hs : s < n := Nat.mod_lt _ (by omega)
    obtain ⟨_, hlt2⟩ := exp_two_pow_add_two_pow_bounds (hexp2_ne r k)
    exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hexp1_inj : ∀ r₁ r₂, exp1 r₁ = exp1 r₂ → r₁ = r₂ := fun r₁ r₂ h ↦
    Nat.pow_right_injective (by decide : 1 < 2) h
  have hexp1_ne_exp2 : ∀ r₁ r₂ (k : Fin (ρ - 1)), exp1 r₁ ≠ exp2 r₂ k := fun r₁ r₂ k ↦
    two_pow_ne_two_pow_add_two_pow r₁ r₂ ((r₂ + k.1 + 1) % n) (hexp2_ne r₂ k)
  have hexp2_inj : ∀ (r₁ : ℕ) (k₁ : Fin (ρ - 1)) (r₂ : ℕ) (k₂ : Fin (ρ - 1)),
      r₁ < n → r₂ < n → exp2 r₁ k₁ = exp2 r₂ k₂ → r₁ = r₂ ∧ k₁ = k₂ := by
    intro r₁ k₁ r₂ k₂ hr₁ hr₂ heq
    rcases two_pow_add_two_pow_eq_iff (hexp2_ne r₁ k₁) (hexp2_ne r₂ k₂) heq with
      ⟨hr, hs⟩ | ⟨hrs1, hrs2⟩
    · subst hr
      have hk1 : k₁.1 + 1 < n := by omega
      have hk2 : k₂.1 + 1 < n := by omega
      have h1 := congrArg (fun u ↦ (u + (n - r₁)) % n) hs
      have hsimp : ∀ t : ℕ, t + 1 < n → ((r₁ + t + 1) % n + (n - r₁)) % n = t + 1 := fun t ht ↦ by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r₁ + t + 1 + (n - r₁) = n + (t + 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
      rw [hsimp k₁.1 hk1, hsimp k₂.1 hk2] at h1
      exact ⟨rfl, Fin.ext (by omega)⟩
    · exfalso
      have hsum_lt : (k₁.1 + 1) + (k₂.1 + 1) < n := by omega
      have hmod : ((r₁ + (k₁.1 + 1)) % n + (k₂.1 + 1)) % n =
          (r₁ + ((k₁.1 + 1) + (k₂.1 + 1))) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hr1_eq : ((r₁ + (k₁.1 + 1)) % n + (k₂.1 + 1)) % n = r₁ := by
        have hrs2' : (r₁ + (k₁.1 + 1)) % n = r₂ := by simpa only [add_assoc] using hrs2
        have hrs1' : r₁ = (r₂ + (k₂.1 + 1)) % n := by simpa only [add_assoc] using hrs1
        rw [hrs2', ← hrs1']
      rw [hmod] at hr1_eq
      have h1 := congrArg (fun u ↦ (u + (n - r₁)) % n) hr1_eq
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show r₁ + ((k₁.1 + 1) + (k₂.1 + 1)) + (n - r₁) = n + ((k₁.1 + 1) + (k₂.1 + 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hsum_lt,
        show r₁ + (n - r₁) = n by omega, Nat.mod_self] at h1
      omega
  let P : Polynomial (GF2 n) :=
    (∑ r ∈ Finset.range n, Polynomial.C (c₀ ^ (2 ^ r)) * Polynomial.X ^ exp1 r) +
      ∑ r ∈ Finset.range n, ∑ k : Fin (ρ - 1),
        Polynomial.C ((c k) ^ (2 ^ r)) * Polynomial.X ^ exp2 r k
  have hP_eval : ∀ x : GF2 n, P.eval x = 0 := fun x ↦ by
    have hev := hall x
    rw [gfAbsTrace_add, gfAbsTrace_sum] at hev
    simp only [P, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hev, gfAbsTrace_eq_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ (mul_pow _ _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gfAbsTrace_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, ← pow_mul, add_mul, one_mul, ← pow_add 2 (k.1 + 1) r, pow_add x,
        ← gf2_pow_two_pow_mod (by omega) x (r + k.1 + 1),
        show r + k.1 + 1 = k.1 + 1 + r by omega, ← pow_add x]
  have hP_deg : P.natDegree < 2 ^ n := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
    · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.two_pow_pos n, fun r hr ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hexp1_lt r (Finset.mem_range.mp hr))
    · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.two_pow_pos n, fun r hr ↦ ?_⟩
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.two_pow_pos n, fun k _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hexp2_lt r (Finset.mem_range.mp hr) k)
  have hP_zero : P = 0 := by
    classical
    let : Fintype (GF2 n) := Fintype.ofFinite (GF2 n)
    by_contra hP_ne
    have hsub : (Finset.univ : Finset (GF2 n)).val ⊆ P.roots := fun x _ ↦ by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]; exact hP_eval x
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun x hx ↦ by
      rw [Finset.mem_val] at hx; exact hsub hx)
    rw [Finset.card_val, Finset.card_univ, card_gf2 (by omega)] at hle
    have hroots := Polynomial.card_roots' P
    omega
  have hc0 : c₀ = 0 := by
    have hc := congrArg (fun q : Polynomial (GF2 n) ↦ q.coeff (exp1 0)) hP_zero
    simp only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    have hsum2 : ∑ r ∈ Finset.range n, ∑ k : Fin (ρ - 1),
        (c k) ^ (2 ^ r) * (if exp1 0 = exp2 r k then (1 : GF2 n) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hexp1_ne_exp2 0 r k]
    rw [hsum2, add_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simpa only [↓reduceIte, mul_one, pow_zero, pow_one] using hc
    · intro r _ hr0; simp [show exp1 0 ≠ exp1 r from fun h ↦ hr0 (hexp1_inj 0 r h).symm]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  refine ⟨hc0, funext fun k ↦ ?_⟩
  have hc := congrArg (fun q : Polynomial (GF2 n) ↦ q.coeff (exp2 0 k)) hP_zero
  simp only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  have hsum1 : ∑ r ∈ Finset.range n,
      c₀ ^ (2 ^ r) * (if exp2 0 k = exp1 r then (1 : GF2 n) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [(hexp1_ne_exp2 r 0 k).symm]
  rw [hsum1, zero_add] at hc
  rw [Finset.sum_eq_single 0] at hc
  · rw [Finset.sum_eq_single k] at hc
    · simpa only [↓reduceIte, mul_one, pow_zero, pow_one, Pi.zero_apply] using hc
    · intro k' _ hk'
      have hne : exp2 0 k ≠ exp2 0 k' :=
        fun h ↦ hk' (hexp2_inj 0 k 0 k' (by omega) (by omega) h).2.symm
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  · intro r hr hr0
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [show exp2 0 k ≠ exp2 r k' from
      fun h ↦ hr0 (hexp2_inj 0 k r k' (by omega) (Finset.mem_range.mp hr) h).1.symm]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim

private lemma tau_eq_zero_of_twoMul_trace_shift {n : ℕ} (hn2 : 2 ≤ n) {τ : ZMod (2 ^ n - 1)}
    (h : ∀ t : ZMod (2 ^ n - 1),
      twoMulOfGF2 (gfAbsTrace n ((modTwo n (teichmullerGen n)) ^ t.val)) =
        twoMulOfGF2 (gfAbsTrace n ((modTwo n (teichmullerGen n)) ^ (t + τ).val))) :
    τ = 0 := by
  let α : GF2 n := modTwo n (teichmullerGen n)
  have h2self : ∀ u : GF2 n, twoMulOfGF2 u + twoMulOfGF2 u = 0 := fun u ↦ by
    rw [twoMulOfGF2_def]; split_ifs <;> decide
  refine val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one hn2
    (eq_one_of_gfAbsTrace_mul_eq_zero (by omega) fun x hx ↦ ?_)
  obtain ⟨t, ht⟩ := (zmodPeriodEquivNonzero hn2).surjective ⟨x, hx⟩
  have ht' : α ^ t.val = x := congrArg Subtype.val ht
  have hadd := congrArg (fun z : ZMod 4 ↦
    z + twoMulOfGF2 (gfAbsTrace n (α ^ (t + τ).val))) (h t)
  rw [h2self, ← twoMulOfGF2_add
    (gfAbsTrace_eq_zero_or_one _ _) (gfAbsTrace_eq_zero_or_one _ _),
    ← gfAbsTrace_add, twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _),
    modTwo_teichmullerGen_val_add hn2] at hadd
  have hfac : α ^ t.val + α ^ t.val * (modTwo n (teichmullerGen n)) ^ τ.val =
      (1 + (modTwo n (teichmullerGen n)) ^ τ.val) * x := by rw [← ht']; ring
  rw [hfac] at hadd; exact hadd

private lemma not_familyLTopSeq_eq_shift_familyLSeq {e m ρ : ℕ} (hn2 : 2 ≤ e * m)
    (lam : GF2 (e * m)) (p : LParams e m ρ) (τ : ZMod (2 ^ (e * m) - 1)) :
    ¬(∀ t : ZMod (2 ^ (e * m) - 1), familyLTopSeq e m t = familyLSeq e m ρ lam p (t + τ)) := by
  intro hshift
  obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one (by omega : 1 ≤ e * m)
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  obtain ⟨t', ht'⟩ := (zmodPeriodEquivNonzero hn2).surjective ⟨x₀, hx₀_ne⟩
  have ht'' : (modTwo (e * m) (teichmullerGen (e * m))) ^ t'.val = x₀ := congrArg Subtype.val ht'
  have hs := congrArg ((2 : ZMod 4) * ·) (hshift (t' - τ))
  rw [two_mul_familyLTopSeq, two_mul_familyLSeq, sub_add_cancel] at hs
  have h0 := (twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _)).mp hs.symm
  rw [ht'', hx₀] at h0
  exact one_ne_zero h0

/-- **Lemma 1**: All `2 ^ (ρ * (e * m)) + 1` sequences in Family `ℒ` are cyclically distinct. -/
theorem familyL_cyclically_distinct {e m ρ : ℕ} (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2) (lam : GF2 (e * m))
    {i j : Option (LParams e m ρ)} {τ : ZMod (2 ^ (e * m) - 1)}
    (hshift : ∀ t : ZMod (2 ^ (e * m) - 1),
      familyL e m ρ lam i t = familyL e m ρ lam j (t + τ)) :
    i = j ∧ τ = 0 := by
  have hn : 4 ≤ e * m := by nlinarith
  have hn2 : 2 ≤ e * m := by omega
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨rfl, tau_eq_zero_of_twoMul_trace_shift hn2 fun t ↦ ?_⟩
      have ht := hshift t
      rw [familyL_none, familyLTopSeq_def, familyLTopSeq_def] at ht
      simpa only [two_mul_grAbsTrace, map_pow] using ht
    | some q =>
      refine (not_familyLTopSeq_eq_shift_familyLSeq hn2 lam q τ fun t ↦ ?_).elim
      have ht := hshift t; rw [familyL_none, familyL_some] at ht; exact ht
  | some p =>
    cases j with
    | none =>
      refine (not_familyLTopSeq_eq_shift_familyLSeq hn2 lam p (-τ) fun t ↦ ?_).elim
      have ht := (hshift (t - τ)).symm
      rw [sub_add_cancel, familyL_none, familyL_some] at ht
      rw [← sub_eq_add_neg]; exact ht
    | some q =>
      have hτ : τ = 0 := tau_eq_zero_of_twoMul_trace_shift hn2 fun t ↦ by
        have hs := congrArg ((2 : ZMod 4) * ·) (hshift t)
        rw [familyL_some, familyL_some] at hs
        rw [two_mul_familyLSeq, two_mul_familyLSeq] at hs
        exact hs
      subst hτ
      refine ⟨?_, rfl⟩
      have hall : ∀ x : GF2 (e * m),
          gfAbsTrace (e * m) ((p.1 + q.1) * x +
            ∑ k : Fin (ρ - 1), (p.2 k + q.2 k) * x ^ (1 + 2 ^ (k.1 + 1))) = 0 := by
        intro x
        by_cases hx : x = 0
        · rw [hx]; simp
        · obtain ⟨t, ht⟩ := (zmodPeriodEquivNonzero hn2).surjective ⟨x, hx⟩
          have ht' : (modTwo (e * m) (teichmullerGen (e * m))) ^ t.val = x :=
            congrArg Subtype.val ht
          have hs := hshift t
          rw [familyL_some, familyL_some, add_zero, familyLSeq_def, familyLSeq_def] at hs
          have hcancel := add_right_cancel hs
          have hdiff :
              (grAbsTrace (e * m) ((1 + 2 * teichmullerTwo p.1) * teichmullerGen (e * m) ^ t.val) -
                grAbsTrace (e * m)
                  ((1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ t.val)) +
              (2 * ∑ k : Fin (ρ - 1),
                grAbsTrace (e * m)
                  (teichmullerTwo (p.2 k) *
                    (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) -
                2 * ∑ k : Fin (ρ - 1),
                  grAbsTrace (e * m)
                    (teichmullerTwo (q.2 k) *
                      (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1)))) = 0 := by
            rw [sub_add_sub_comm, hcancel, sub_self]
          have h2eq : (2 : GR4 (e * m)) * (teichmullerTwo p.1 - teichmullerTwo q.1) =
              (2 : GR4 (e * m)) * teichmullerTwo (p.1 + q.1) :=
            (two_mul_eq_two_mul_iff _ _).mpr (by simp [CharTwo.sub_eq_add])
          have hterm1 :
              grAbsTrace (e * m) ((1 + 2 * teichmullerTwo p.1) * teichmullerGen (e * m) ^ t.val) -
              grAbsTrace (e * m) ((1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ t.val) =
              twoMulOfGF2 (gfAbsTrace (e * m) ((p.1 + q.1) * x)) := by
            rw [← grAbsTrace_sub, ← sub_mul, add_sub_add_left_eq_sub, ← mul_sub, h2eq,
              mul_assoc, two_mul (teichmullerTwo (p.1 + q.1) * teichmullerGen (e * m) ^ t.val),
              grAbsTrace_add, ← two_mul, two_mul_grAbsTrace, map_mul, map_pow,
              modTwo_teichmullerTwo, ht']
          have hterm2 :
              (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
                grAbsTrace (e * m)
                  (teichmullerTwo (p.2 k) *
                    (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) -
              (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
                grAbsTrace (e * m)
                  (teichmullerTwo (q.2 k) *
                    (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) =
              twoMulOfGF2 (gfAbsTrace (e * m)
                (∑ k : Fin (ρ - 1), (p.2 k + q.2 k) * x ^ (1 + 2 ^ (k.1 + 1)))) := by
            rw [zmod4_two_mul_sub, two_mul_sum_grAbsTrace, two_mul_sum_grAbsTrace,
              twoMulOfGF2_sum_gfAbsTrace_add]
            congr 1; rw [gfAbsTrace_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; simp only [map_mul, map_pow, modTwo_teichmullerTwo, ht']; ring
          rw [hterm1, hterm2, ← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one _ _)
            (gfAbsTrace_eq_zero_or_one _ _), ← gfAbsTrace_add,
            twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _)] at hdiff
          exact hdiff
      obtain ⟨h1, h2⟩ := linear_frob_trace_zero_imp_coeffs_zero hn hρ1 hρn
        (p.1 + q.1) (fun k ↦ p.2 k + q.2 k) hall
      exact congrArg some (Prod.ext (CharTwo.add_eq_zero.mp h1)
        (funext fun k ↦ CharTwo.add_eq_zero.mp (congrFun h2 k)))

/-- Injectivity of the family map `familyL e m ρ lam` (immediate from Lemma 1 at shift `0`). -/
theorem familyL_injective {e m ρ : ℕ} (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2) (lam : GF2 (e * m)) :
    Function.Injective (familyL e m ρ lam) := by
  intro i j hij
  exact (familyL_cyclically_distinct he hm hρ1 hρn lam (τ := 0)
    (fun t ↦ by simpa only [add_zero] using congrFun hij t)).1

/-- The image of `familyL e m ρ lam` has cardinality `2 ^ (ρ * (e * m)) + 1`
("Thus, the family size of `ℒ` is `2^{nρ} + 1`", Lemma 1 / Theorem 1). -/
theorem card_range_familyL {e m ρ : ℕ} (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2) [Fintype (GF2 (e * m))]
    [DecidableEq (QuadriphaseSeq (2 ^ (e * m) - 1))] (lam : GF2 (e * m)) :
    (Finset.univ.image (familyL e m ρ lam)).card = 2 ^ (ρ * (e * m)) + 1 := by
  rw [Finset.card_image_of_injective _ (familyL_injective he hm hρ1 hρn lam),
    Finset.card_univ, card_familyL_index e m ρ (by omega) (by omega) hρ1]

end LemmaOne

section TheoremOne

private lemma norm_le_two_pow_half_of_normSq_le {z : ℂ} {k : ℕ}
    (h : Complex.normSq z ≤ (2 : ℝ) ^ k) :
    ‖z‖ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hnonneg1 : 0 ≤ ‖z‖ := norm_nonneg z
  have hnonneg2 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  refine (sq_le_sq₀ hnonneg1 hnonneg2).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Real.rpow_two,
    ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  exact h

private lemma card_frob_fixed_le {e n : ℕ} (he : 2 ≤ e) :
    (Finset.univ.filter fun u : GF2 n ↦ u ^ (2 ^ e) = u).card ≤ 2 ^ e := by
  let Q : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ e) - Polynomial.X
  have hne1 : 2 ^ e ≠ 1 := Nat.ne_of_gt (Nat.one_lt_two_pow (by omega))
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hc := congrArg (fun p : Polynomial (GF2 n) ↦ p.coeff (2 ^ e)) hQ0
    simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1.symm] at hc
  have hQ_deg : Q.natDegree ≤ 2 ^ e := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
    exact max_le le_rfl (Nat.one_le_two_pow)
  have hsub : (Finset.univ.filter fun u : GF2 n ↦ u ^ (2 ^ e) = u).val ⊆ Q.roots := by
    intro u hu
    rw [Finset.mem_val, Finset.mem_filter] at hu
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hu.2
  calc
    (Finset.univ.filter fun u : GF2 n ↦ u ^ (2 ^ e) = u).card ≤ Q.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun u hu ↦ by
        rw [Finset.mem_val] at hu; exact hsub hu)
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 ^ e := hQ_deg

private lemma card_roots_linFrob_relTrace {e m ρ : ℕ} (he : 2 ≤ e)
    (hρn : 2 * (ρ - 1) < e * m) {c₀ : GF2 (e * m)} (hc₀ : c₀ ≠ 0)
    (a b : Fin (ρ - 1) → GF2 (e * m)) (d₁ d₂ δ : GF2 (e * m)) :
    (Finset.univ.filter fun z : GF2 (e * m) ↦
      c₀ * z + ∑ k : Fin (ρ - 1),
        (a k * z ^ (2 ^ (e * m - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) =
        d₁ * gfTrace e m (δ * z) + d₂ * gfTrace e m z).card ≤
      2 ^ (2 * (ρ - 1) + 2 * e) := by
  let Fset : Finset (GF2 (e * m)) :=
    Finset.univ.filter fun u : GF2 (e * m) ↦ u ^ (2 ^ e) = u
  let Rset : Finset (GF2 (e * m)) :=
    Finset.univ.filter fun z : GF2 (e * m) ↦
      c₀ * z + ∑ k : Fin (ρ - 1),
        (a k * z ^ (2 ^ (e * m - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) =
        d₁ * gfTrace e m (δ * z) + d₂ * gfTrace e m z
  have hsub : Rset ⊆ (Fset ×ˢ Fset).biUnion (fun uv ↦
      Finset.univ.filter fun z : GF2 (e * m) ↦
        c₀ * z + ∑ k : Fin (ρ - 1),
          (a k * z ^ (2 ^ (e * m - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) =
          d₁ * uv.1 + d₂ * uv.2) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_biUnion]
    refine ⟨(gfTrace e m (δ * z), gfTrace e m z), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, gfTrace_pow_two_pow (by omega) m _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, gfTrace_pow_two_pow (by omega) m _⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩
  calc
    Rset.card ≤ ((Fset ×ˢ Fset).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ uv ∈ Fset ×ˢ Fset,
          (Finset.univ.filter fun z : GF2 (e * m) ↦
            c₀ * z + ∑ k : Fin (ρ - 1),
              (a k * z ^ (2 ^ (e * m - (k.1 + 1))) + b k * z ^ (2 ^ (k.1 + 1))) =
              d₁ * uv.1 + d₂ * uv.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _uv ∈ Fset ×ˢ Fset, 2 ^ (2 * (ρ - 1)) :=
      Finset.sum_le_sum fun uv _ ↦
        card_roots_linFrob hρn hc₀ a b (d₁ * uv.1 + d₂ * uv.2)
    _ = (Fset ×ˢ Fset).card * 2 ^ (2 * (ρ - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ e * 2 ^ e) * 2 ^ (2 * (ρ - 1)) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_frob_fixed_le he) (card_frob_fixed_le he))
    _ = 2 ^ (2 * (ρ - 1) + 2 * e) := by rw [← pow_add, ← pow_add]; congr 1; omega

private lemma normSq_teichmullerSum_le_of_card_roots {n : ℕ} (hn : 1 ≤ n)
    (F : GR4 n → ZMod 4) (Ψ : GF2 n → GF2 n)
    (hdiff : ∀ y z : GF2 n,
      F (teichmullerTwo (y + z)) - F (teichmullerTwo y) =
        F (teichmullerTwo z) + twoMulOfGF2 (gfAbsTrace n (y * Ψ z)))
    {K : ℕ} (hroots : (Finset.univ.filter fun z : GF2 n ↦ Ψ z = 0).card ≤ 2 ^ K) :
    Complex.normSq (∑ x : GF2 n, omegaPow (F (teichmullerTwo x))) ≤ (2 : ℝ) ^ (n + K) := by
  set S : ℂ := ∑ x : GF2 n, omegaPow (F (teichmullerTwo x))
  have hnorm := congrArg norm (normSq_teichmullerSum_eq hn F Ψ hdiff)
  rw [Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg S), norm_mul] at hnorm
  have h2n : ‖(2 ^ n : ℂ)‖ = (2 : ℝ) ^ n := by
    have hcast : ((2 ^ n : ℂ)) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2n] at hnorm
  have hsum_le : ‖∑ z ∈ Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0),
      omegaPow (F (teichmullerTwo z))‖ ≤ (2 : ℝ) ^ K := by
    calc
      ‖∑ z ∈ Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0), omegaPow (F (teichmullerTwo z))‖
        ≤ ∑ z ∈ Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0), ‖omegaPow (F (teichmullerTwo z))‖ :=
          norm_sum_le _ _
      _ = ((Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0)).card : ℝ) := by simp [norm_omegaPow]
      _ ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr hroots
      _ = (2 : ℝ) ^ K := by norm_cast
  calc
    Complex.normSq S = (2 : ℝ) ^ n *
        ‖∑ z ∈ Finset.univ.filter (fun z : GF2 n ↦ Ψ z = 0), omegaPow (F (teichmullerTwo z))‖ :=
      hnorm
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (n + K) := by rw [← pow_add]

private lemma gfAbsTrace_mul_pow_two_pow {n k : ℕ} (hk : k ≤ n) (a y : GF2 n) :
    gfAbsTrace n (a * y ^ (2 ^ k)) = gfAbsTrace n (a ^ (2 ^ (n - k)) * y) := by
  by_cases hn : n = 0
  · subst hn; simp only [nonpos_iff_eq_zero] at hk; subst hk; simp
  · rw [← gfAbsTrace_pow_two_pow n (n - k) (a * y ^ (2 ^ k)), mul_pow, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le hk, gf2_pow_two_pow hn y]

private noncomputable def phaseLin (n : ℕ) (Δ : GR4 n) (x : GR4 n) : ZMod 4 :=
  grAbsTrace n (Δ * x)

private lemma phaseLin_diff (n : ℕ) (Δ : GR4 n) (y z : GF2 n) :
    phaseLin n Δ (teichmullerTwo (y + z)) - phaseLin n Δ (teichmullerTwo y) =
      phaseLin n Δ (teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace n (y * ((modTwo n Δ) ^ 2 * z))) := by
  dsimp only [phaseLin]
  rw [← grAbsTrace_sub, ← mul_sub, teichmullerTwo_add_sub_teichmullerTwo, mul_add,
    grAbsTrace_add, grAbsTrace_mul_galoisRingTwoMul]
  congr 2; rw [mul_left_comm]

private noncomputable def phasePow (n ρ : ℕ) (η : Fin (ρ - 1) → GF2 n) (x : GR4 n) : ZMod 4 :=
  2 * ∑ k : Fin (ρ - 1), grAbsTrace n (teichmullerTwo (η k) * x ^ (1 + 2 ^ (k.1 + 1)))

private lemma phasePow_diff {n ρ : ℕ} (hρn : ρ ≤ n) (η : Fin (ρ - 1) → GF2 n) (y z : GF2 n) :
    phasePow n ρ η (teichmullerTwo (y + z)) - phasePow n ρ η (teichmullerTwo y) =
      phasePow n ρ η (teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace n (y * ∑ k : Fin (ρ - 1),
          (η k ^ (2 ^ (n - (k.1 + 1))) * z ^ (2 ^ (n - (k.1 + 1))) +
            η k * z ^ (2 ^ (k.1 + 1))))) := by
  dsimp only [phasePow]
  have hs1 := sum_gfAbsTrace_eq_zero_or_one (Finset.univ : Finset (Fin (ρ - 1)))
    (fun k : Fin (ρ - 1) ↦
      modTwo n (teichmullerTwo (η k) * teichmullerTwo (y + z) ^ (1 + 2 ^ (k.1 + 1))))
  have hs2 := sum_gfAbsTrace_eq_zero_or_one (Finset.univ : Finset (Fin (ρ - 1)))
    (fun k : Fin (ρ - 1) ↦
      modTwo n (teichmullerTwo (η k) * teichmullerTwo y ^ (1 + 2 ^ (k.1 + 1))))
  have hs3 := sum_gfAbsTrace_eq_zero_or_one (Finset.univ : Finset (Fin (ρ - 1)))
    (fun k : Fin (ρ - 1) ↦
      modTwo n (teichmullerTwo (η k) * teichmullerTwo z ^ (1 + 2 ^ (k.1 + 1))))
  rw [zmod4_two_mul_sub, two_mul_sum_grAbsTrace, two_mul_sum_grAbsTrace,
    two_mul_sum_grAbsTrace, ← twoMulOfGF2_add hs1 hs2,
    ← twoMulOfGF2_add hs3 (gfAbsTrace_eq_zero_or_one _ _)]
  congr 1
  rw [Finset.mul_sum, gfAbsTrace_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← gfAbsTrace_add]
  simp only [map_mul, map_pow, modTwo_teichmullerTwo]
  have hpow_sum : ∀ w : GF2 n, w ^ (1 + 2 ^ (k.1 + 1)) = w * w ^ (2 ^ (k.1 + 1)) :=
    fun w ↦ by rw [pow_add, pow_one]
  have hpol : η k * (y + z) ^ (1 + 2 ^ (k.1 + 1)) + η k * y ^ (1 + 2 ^ (k.1 + 1)) +
      η k * z ^ (1 + 2 ^ (k.1 + 1)) =
      η k * (y * z ^ (2 ^ (k.1 + 1))) + (η k * z) * y ^ (2 ^ (k.1 + 1)) := by
    rw [hpow_sum (y + z), hpow_sum y, hpow_sum z, add_pow_char_pow y z 2 (k.1 + 1)]
    have h2 : ∀ u : GF2 n, u + u = 0 := CharTwo.add_self_eq_zero
    calc
      η k * ((y + z) * (y ^ 2 ^ (k.1 + 1) + z ^ 2 ^ (k.1 + 1))) +
          η k * (y * y ^ 2 ^ (k.1 + 1)) + η k * (z * z ^ 2 ^ (k.1 + 1))
        = (η k * (y * y ^ 2 ^ (k.1 + 1)) + η k * (y * y ^ 2 ^ (k.1 + 1))) +
            (η k * (z * z ^ 2 ^ (k.1 + 1)) + η k * (z * z ^ 2 ^ (k.1 + 1))) +
            (η k * (y * z ^ 2 ^ (k.1 + 1)) + (η k * z) * y ^ 2 ^ (k.1 + 1)) := by ring
      _ = η k * (y * z ^ 2 ^ (k.1 + 1)) + (η k * z) * y ^ 2 ^ (k.1 + 1) := by
          rw [h2, h2, zero_add, zero_add]
  have h2self : ∀ u : GF2 n, gfAbsTrace n u + gfAbsTrace n u = 0 := fun u ↦ by
    rw [← gfAbsTrace_add, CharTwo.add_self_eq_zero, gfAbsTrace_zero]
  have h1 : gfAbsTrace n (η k * (y + z) ^ (1 + 2 ^ (k.1 + 1)) +
      η k * y ^ (1 + 2 ^ (k.1 + 1))) =
      gfAbsTrace n (η k * z ^ (1 + 2 ^ (k.1 + 1))) +
        gfAbsTrace n (η k * (y * z ^ 2 ^ (k.1 + 1)) + (η k * z) * y ^ 2 ^ (k.1 + 1)) := by
    have ha := congrArg (fun u ↦ gfAbsTrace n u + gfAbsTrace n (η k * z ^ (1 + 2 ^ (k.1 + 1))))
      hpol
    rw [gfAbsTrace_add, add_assoc, h2self, add_zero, add_comm _ (gfAbsTrace n (η k * z ^ _))] at ha
    exact ha
  rw [h1]
  congr 1
  rw [gfAbsTrace_add, gfAbsTrace_mul_pow_two_pow (by omega : k.1 + 1 ≤ n), mul_pow,
    ← gfAbsTrace_add]
  congr 1; ring

private noncomputable def phaseQuad (e m : ℕ) (c : GF2 (e * m)) (x : GR4 (e * m)) : ZMod 4 :=
  2 * quadFormP e m (teichmullerTwo c * x)

private lemma phaseQuad_zero (e m : ℕ) (x : GR4 (e * m)) : phaseQuad e m 0 x = 0 := by
  dsimp only [phaseQuad]; rw [teichmullerTwo_zero, zero_mul, two_mul_quadFormP_eq, map_zero]
  split_ifs <;> simp

private lemma phaseQuad_diff (e m : ℕ) (c y z : GF2 (e * m)) :
    phaseQuad e m c (teichmullerTwo (y + z)) - phaseQuad e m c (teichmullerTwo y) =
      phaseQuad e m c (teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace (e * m) (y * (c ^ 2 * z + c * gfTrace e m (c * z)))) := by
  dsimp only [phaseQuad]
  rw [zmod4_two_mul_sub]
  have hmod : (2 : ZMod 4) * quadFormP e m (teichmullerTwo c * teichmullerTwo (y + z)) =
      (2 : ZMod 4) * quadFormP e m (teichmullerTwo (c * y) + teichmullerTwo (c * z)) := by
    rw [two_mul_quadFormP_eq, two_mul_quadFormP_eq]
    have hm_eq : modTwo (e * m) (teichmullerTwo c * teichmullerTwo (y + z)) =
        modTwo (e * m) (teichmullerTwo (c * y) + teichmullerTwo (c * z)) := by
      simp only [map_mul, map_add, modTwo_teichmullerTwo]; ring
    rw [hm_eq]
  rw [hmod, ← teichmullerTwo_mul, ← teichmullerTwo_mul]
  have hadd := two_mul_quadFormP_add e m (teichmullerTwo (c * y)) (teichmullerTwo (c * z))
  have h1 := congrArg (· + 2 * quadFormP e m (teichmullerTwo (c * z))) hadd
  have hring : ∀ x y w : ZMod 4, (x + y + w) + y = (y + y) + (w + x) := fun _ _ _ ↦ by ring
  rw [hring, zmod4_two_mul_self, zero_add] at h1
  rw [h1, add_comm]
  congr 2
  simp only [two_mul_grAbsTrace, map_mul, map_add, modTwo_teichmullerTwo, modTwo_grTrace]
  rw [mul_add, gfAbsTrace_add, gfAbsTrace_mul_gfTrace_symm, ← gfAbsTrace_add]
  congr 1; ring_nf

private noncomputable def phaseFull (e m ρ : ℕ) (Δ : GR4 (e * m))
    (η : Fin (ρ - 1) → GF2 (e * m)) (c₁ c₂ : GF2 (e * m)) (x : GR4 (e * m)) : ZMod 4 :=
  phaseLin (e * m) Δ x + phasePow (e * m) ρ η x + phaseQuad e m c₁ x + phaseQuad e m c₂ x

private noncomputable def phaseFullDiffLin (e m ρ : ℕ) (Δ : GR4 (e * m))
    (η : Fin (ρ - 1) → GF2 (e * m)) (c₁ c₂ z : GF2 (e * m)) : GF2 (e * m) :=
  (modTwo (e * m) Δ) ^ 2 * z +
    (∑ k : Fin (ρ - 1),
      (η k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
        η k * z ^ (2 ^ (k.1 + 1)))) +
    (c₁ ^ 2 * z + c₁ * gfTrace e m (c₁ * z)) +
    (c₂ ^ 2 * z + c₂ * gfTrace e m (c₂ * z))

private lemma phaseFull_zero (e m ρ : ℕ) (Δ : GR4 (e * m))
    (η : Fin (ρ - 1) → GF2 (e * m)) (c₁ c₂ : GF2 (e * m)) :
    phaseFull e m ρ Δ η c₁ c₂ (teichmullerTwo 0) = 0 := by
  have hsum0 : ∑ k : Fin (ρ - 1),
      grAbsTrace (e * m) (teichmullerTwo (η k) * (0 : GR4 (e * m)) ^ (1 + 2 ^ (k.1 + 1))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (by positivity), mul_zero, grAbsTrace_zero]
  dsimp only [phaseFull, phaseLin, phasePow, phaseQuad]
  rw [teichmullerTwo_zero, mul_zero, grAbsTrace_zero, hsum0, mul_zero, mul_zero, mul_zero,
    two_mul_quadFormP_eq, map_zero]
  split_ifs <;> simp

private lemma phaseFull_diff {e m ρ : ℕ} (hρn : ρ ≤ e * m) (Δ : GR4 (e * m))
    (η : Fin (ρ - 1) → GF2 (e * m)) (c₁ c₂ y z : GF2 (e * m)) :
    phaseFull e m ρ Δ η c₁ c₂ (teichmullerTwo (y + z)) -
      phaseFull e m ρ Δ η c₁ c₂ (teichmullerTwo y) =
      phaseFull e m ρ Δ η c₁ c₂ (teichmullerTwo z) +
        twoMulOfGF2 (gfAbsTrace (e * m) (y * phaseFullDiffLin e m ρ Δ η c₁ c₂ z)) := by
  dsimp only [phaseFull, phaseFullDiffLin]
  have hsplit : ∀ a₁ b₁ c₁' d₁' a₂ b₂ c₂' d₂' : ZMod 4,
      (a₁ + b₁ + c₁' + d₁') - (a₂ + b₂ + c₂' + d₂') =
        (a₁ - a₂) + (b₁ - b₂) + (c₁' - c₂') + (d₁' - d₂') := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hsplit, phaseLin_diff, phasePow_diff hρn, phaseQuad_diff, phaseQuad_diff]
  have hrearr : ∀ a₁ t₁ a₂ t₂ a₃ t₃ a₄ t₄ : ZMod 4,
      (a₁ + t₁) + (a₂ + t₂) + (a₃ + t₃) + (a₄ + t₄) =
        (a₁ + a₂ + a₃ + a₄) + (t₁ + t₂ + t₃ + t₄) := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hrearr]
  congr 1
  have h2add : ∀ u v : GF2 (e * m),
      twoMulOfGF2 (gfAbsTrace (e * m) u) + twoMulOfGF2 (gfAbsTrace (e * m) v) =
        twoMulOfGF2 (gfAbsTrace (e * m) (u + v)) := fun u v ↦ by
    rw [← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one _ _) (gfAbsTrace_eq_zero_or_one _ _),
      ← gfAbsTrace_add]
  rw [h2add, h2add, h2add]
  congr 2; ring

private lemma corr_familyLSeq_add_one {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (hn2 : 2 ≤ e * m) (lam : GF2 (e * m))
    (p q : LParams e m ρ) (τ : ZMod (2 ^ (e * m) - 1)) :
    quadriphaseCorr (familyLSeq e m ρ lam p) (familyLSeq e m ρ lam q) τ + 1 =
      ∑ u : GF2 (e * m), omegaPow (phaseFull e m ρ
        ((1 + 2 * teichmullerTwo p.1) -
          (1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ τ.val)
        (fun k ↦ p.2 k +
          (modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)) ^ (1 + 2 ^ (k.1 + 1)) * q.2 k)
        lam (lam * modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)) (teichmullerTwo u)) := by
  let Δ := (1 + 2 * teichmullerTwo p.1) -
    (1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ τ.val
  let η : Fin (ρ - 1) → GF2 (e * m) := fun k ↦
    p.2 k + (modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)) ^ (1 + 2 ^ (k.1 + 1)) * q.2 k
  let c₂ := lam * modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)
  have h0 : omegaPow (phaseFull e m ρ Δ η lam c₂ (teichmullerTwo 0)) = 1 := by
    rw [phaseFull_zero, omegaPow_zero]
  rw [← sum_zmod_period_add_one hn2 h0]
  congr 1
  rw [quadriphaseCorr_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [← teichmullerGen_pow]
  dsimp only [familyLSeq, phaseFull, phaseLin, phasePow, phaseQuad, Δ, η, c₂]
  have hdiff_split : ∀ a₁ b₁ c₁' a₂ b₂ c₂' : ZMod 4,
      (a₁ + b₁ + c₁') - (a₂ + b₂ + c₂') = (a₁ - a₂) + (b₁ - b₂) + (c₁' - c₂') :=
    fun _ _ _ _ _ _ ↦ by ring
  have h4 : ∀ p₁ p₂ q₁ q₂ : ZMod 4, p₁ + p₂ + q₁ + q₂ = p₁ + p₂ + (q₁ + q₂) :=
    fun _ _ _ _ ↦ by ring
  rw [hdiff_split, h4]
  congr 1
  · congr 1
    · rw [← grAbsTrace_sub, teichmullerGen_val_add hn2]
      congr 1; ring
    · have hs1 := sum_gfAbsTrace_eq_zero_or_one (Finset.univ : Finset (Fin (ρ - 1)))
        (fun k : Fin (ρ - 1) ↦
          modTwo (e * m) (teichmullerTwo (p.2 k) *
            (teichmullerGen (e * m) ^ t.val) ^ (1 + 2 ^ (k.1 + 1))))
      have hs2 := sum_gfAbsTrace_eq_zero_or_one (Finset.univ : Finset (Fin (ρ - 1)))
        (fun k : Fin (ρ - 1) ↦
          modTwo (e * m) (teichmullerTwo (q.2 k) *
            (teichmullerGen (e * m) ^ (t + τ).val) ^ (1 + 2 ^ (k.1 + 1))))
      rw [zmod4_two_mul_sub, two_mul_sum_grAbsTrace, two_mul_sum_grAbsTrace,
        two_mul_sum_grAbsTrace, ← twoMulOfGF2_add hs1 hs2]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← gfAbsTrace_add]
      congr 1
      rw [teichmullerGen_val_add hn2]
      simp only [map_mul, map_pow, modTwo_teichmullerTwo]; ring
  · rw [zmod4_two_mul_sub]
    have hmul_τ :
        teichmullerTwo lam * (teichmullerGen (e * m) ^ (t + τ).val) =
          teichmullerTwo (lam * modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)) *
            teichmullerGen (e * m) ^ t.val := by
      rw [teichmullerGen_val_add hn2, teichmullerTwo_mul]
      have hτ_gen : teichmullerTwo (modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)) =
          teichmullerGen (e * m) ^ τ.val := by
        rw [map_pow, ← teichmullerGen_pow]
      rw [hτ_gen]; ring
    rw [hmul_τ]

private lemma corr_familyLSeq_top_add_one {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (hn2 : 2 ≤ e * m) (lam : GF2 (e * m))
    (p : LParams e m ρ) (τ : ZMod (2 ^ (e * m) - 1)) :
    quadriphaseCorr (familyLSeq e m ρ lam p) (familyLTopSeq e m) τ + 1 =
      ∑ u : GF2 (e * m), omegaPow (phaseFull e m ρ
        ((1 + 2 * teichmullerTwo p.1) - 2 * teichmullerGen (e * m) ^ τ.val)
        p.2 lam 0 (teichmullerTwo u)) := by
  let Δ := (1 + 2 * teichmullerTwo p.1) - 2 * teichmullerGen (e * m) ^ τ.val
  have h0 : omegaPow (phaseFull e m ρ Δ p.2 lam 0 (teichmullerTwo 0)) = 1 := by
    rw [phaseFull_zero, omegaPow_zero]
  rw [← sum_zmod_period_add_one hn2 h0]
  congr 1
  rw [quadriphaseCorr_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [← teichmullerGen_pow]
  dsimp only [familyLSeq, familyLTopSeq, phaseFull, phaseLin, phasePow, Δ]
  rw [phaseQuad_zero, add_zero]
  have hrearr : ∀ a b c d : ZMod 4, (a + b + c) - d = (a - d) + b + c := fun _ _ _ _ ↦ by ring
  rw [hrearr]
  congr 2
  rw [two_mul (grAbsTrace (e * m) _), ← grAbsTrace_add, ← two_mul, ← grAbsTrace_sub,
    teichmullerGen_val_add hn2, ← mul_assoc, sub_mul]
  congr 2; ring

/-- **Eq. (6) of Section 3.1**: for `p, q : LParams e m ρ` and `τ ≠ 0`,
`|R_{s_p, s_q}(τ) + 1| ≤ 2 ^ ((n + 2 * (ρ - 1) + 2 * e) / 2)`. -/
theorem familyL_corr_eq6 {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)] (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2)
    {lam : GF2 (e * m)} (hlam_fix : lam ^ (2 ^ e) = lam) (hlam1 : lam ≠ 1)
    (p q : LParams e m ρ) {τ : ZMod (2 ^ (e * m) - 1)} (hτ : τ ≠ 0) :
    ‖quadriphaseCorr (familyLSeq e m ρ lam p) (familyLSeq e m ρ lam q) τ + 1‖ ≤
      (2 : ℝ) ^ (((e * m + 2 * (ρ - 1) + 2 * e : ℕ) : ℝ) / 2) := by
  classical
  have hn : 4 ≤ e * m := by nlinarith
  have hn1 : 1 ≤ e * m := by omega
  have hn2 : 2 ≤ e * m := by omega
  have hρn' : 2 * (ρ - 1) < e * m := by omega
  let δbar : GF2 (e * m) := modTwo (e * m) (teichmullerGen (e * m) ^ τ.val)
  have hδbar_ne1 : δbar ≠ 1 := fun h1 ↦ hτ
    (val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one hn2 (by simpa [δbar, map_pow] using h1))
  let Δ : GR4 (e * m) := (1 + 2 * teichmullerTwo p.1) -
    (1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ τ.val
  let η : Fin (ρ - 1) → GF2 (e * m) := fun k ↦ p.2 k + δbar ^ (1 + 2 ^ (k.1 + 1)) * q.2 k
  let Ψ := phaseFullDiffLin e m ρ Δ η lam (lam * δbar)
  have hΨ_simp : ∀ z : GF2 (e * m),
      Ψ z = (lam ^ 2 + 1) * (δbar ^ 2 + 1) * z +
        (∑ k : Fin (ρ - 1),
          (η k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
            η k * z ^ (2 ^ (k.1 + 1)))) +
        lam ^ 2 * δbar * gfTrace e m (δbar * z) + lam ^ 2 * gfTrace e m z := fun z ↦ by
    have hmodΔ : modTwo (e * m) Δ = 1 + δbar := by
      dsimp only [Δ, δbar]
      rw [map_sub, map_add, map_one, modTwo_two_mul, add_zero, map_mul, map_add, map_one,
        modTwo_two_mul, add_zero, one_mul]
      exact CharTwo.sub_eq_add _ _
    have htr1 : lam * gfTrace e m (lam * z) = lam ^ 2 * gfTrace e m z := by
      rw [gfTrace_mul_left hlam_fix z, ← mul_assoc, ← sq]
    have htr2 : (lam * δbar) * gfTrace e m (lam * δbar * z) =
        lam ^ 2 * δbar * gfTrace e m (δbar * z) := by
      rw [mul_assoc lam δbar z, gfTrace_mul_left hlam_fix (δbar * z)]; ring
    have h2zero : (2 : GF2 (e * m)) * 1 * δbar = 0 := by
      have h2_gf : (2 : GF2 (e * m)) = 0 := CharTwo.two_eq_zero
      rw [h2_gf, zero_mul, zero_mul]
    dsimp only [Ψ, phaseFullDiffLin]
    rw [hmodΔ, add_sq', h2zero, add_zero, htr1, htr2]
    ring
  have hroots : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).card ≤
      2 ^ (2 * (ρ - 1) + 2 * e) := by
    let c₀ : GF2 (e * m) := (lam ^ 2 + 1) * (δbar ^ 2 + 1)
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (sq_add_one_ne_zero_of_ne_one hlam1)
      (sq_add_one_ne_zero_of_ne_one hδbar_ne1)
    have hsub : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0) ⊆
        (Finset.univ.filter fun z : GF2 (e * m) ↦
          c₀ * z + ∑ k : Fin (ρ - 1),
            (η k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
              η k * z ^ (2 ^ (k.1 + 1))) =
            (lam ^ 2 * δbar) * gfTrace e m (δbar * z) + lam ^ 2 * gfTrace e m z) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hz' := hz.2; rw [hΨ_simp, add_assoc] at hz'
      exact CharTwo.add_eq_zero.mp hz'
    exact (Finset.card_le_card hsub).trans
      (card_roots_linFrob_relTrace he hρn' hc₀
        (fun k ↦ η k ^ (2 ^ (e * m - (k.1 + 1)))) η (lam ^ 2 * δbar) (lam ^ 2) δbar)
  apply norm_le_two_pow_half_of_normSq_le
  rw [corr_familyLSeq_add_one hn2]
  have hns := normSq_teichmullerSum_le_of_card_roots hn1 _ Ψ
    (phaseFull_diff (by omega) _ _ _ _) hroots
  rw [← add_assoc] at hns
  exact hns

/-- **Eq. (7) of Section 3.1**: for `p : LParams e m ρ` and `τ : ZMod (2 ^ (e * m) - 1)`,
`|R_{s_p, s_{2^(ρ n) + 1}}(τ) + 1| ≤ 2 ^ ((n + 2 * (ρ - 1) + e) / 2)`. -/
theorem familyL_corr_eq7 {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)] (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2)
    {lam : GF2 (e * m)} (hlam_fix : lam ^ (2 ^ e) = lam) (hlam1 : lam ≠ 1)
    (p : LParams e m ρ) (τ : ZMod (2 ^ (e * m) - 1)) :
    ‖quadriphaseCorr (familyLSeq e m ρ lam p) (familyLTopSeq e m) τ + 1‖ ≤
      (2 : ℝ) ^ (((e * m + 2 * (ρ - 1) + e : ℕ) : ℝ) / 2) := by
  classical
  have hn : 4 ≤ e * m := by nlinarith
  have hn1 : 1 ≤ e * m := by omega
  have hn2 : 2 ≤ e * m := by omega
  have hρn' : 2 * (ρ - 1) < e * m := by omega
  let Δ : GR4 (e * m) := (1 + 2 * teichmullerTwo p.1) - 2 * teichmullerGen (e * m) ^ τ.val
  let Ψ := phaseFullDiffLin e m ρ Δ p.2 lam 0
  have hΨ_simp : ∀ z : GF2 (e * m),
      Ψ z = (lam ^ 2 + 1) * z +
        (∑ k : Fin (ρ - 1),
          (p.2 k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
            p.2 k * z ^ (2 ^ (k.1 + 1)))) +
        lam ^ 2 * gfTrace e m z := fun z ↦ by
    have hmodΔ : modTwo (e * m) Δ = 1 := by
      dsimp only [Δ]
      rw [map_sub, map_add, map_one, modTwo_two_mul, add_zero, modTwo_two_mul, sub_zero]
    have htr : lam * gfTrace e m (lam * z) = lam ^ 2 * gfTrace e m z := by
      rw [gfTrace_mul_left hlam_fix z, ← mul_assoc, ← sq]
    dsimp only [Ψ, phaseFullDiffLin]
    rw [hmodΔ, one_pow, one_mul, htr, zero_pow two_ne_zero, zero_mul, zero_mul, add_zero, add_zero]
    ring
  have hroots : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).card ≤
      2 ^ (2 * (ρ - 1) + e) := by
    let Fset : Finset (GF2 (e * m)) :=
      Finset.univ.filter fun u : GF2 (e * m) ↦ u ^ (2 ^ e) = u
    have hsub : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0) ⊆ Fset.biUnion (fun u ↦
        Finset.univ.filter fun z : GF2 (e * m) ↦
          (lam ^ 2 + 1) * z + ∑ k : Fin (ρ - 1),
            (p.2 k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
              p.2 k * z ^ (2 ^ (k.1 + 1))) = lam ^ 2 * u) := by
      intro z hz
      rw [Finset.mem_filter] at hz; rw [Finset.mem_biUnion]
      refine ⟨gfTrace e m z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, gfTrace_pow_two_pow (by omega) m z⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hz' := hz.2; rw [hΨ_simp] at hz'
      exact CharTwo.add_eq_zero.mp hz'
    calc
      (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).card ≤ (Fset.biUnion _).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Fset,
            (Finset.univ.filter fun z : GF2 (e * m) ↦
              (lam ^ 2 + 1) * z + ∑ k : Fin (ρ - 1),
                (p.2 k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
                  p.2 k * z ^ (2 ^ (k.1 + 1))) = lam ^ 2 * u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Fset, 2 ^ (2 * (ρ - 1)) :=
        Finset.sum_le_sum fun u _ ↦ card_roots_linFrob hρn'
          (sq_add_one_ne_zero_of_ne_one hlam1)
          (fun k ↦ p.2 k ^ (2 ^ (e * m - (k.1 + 1)))) p.2 (lam ^ 2 * u)
      _ = Fset.card * 2 ^ (2 * (ρ - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ e * 2 ^ (2 * (ρ - 1)) := Nat.mul_le_mul_right _ (card_frob_fixed_le he)
      _ = 2 ^ (2 * (ρ - 1) + e) := by rw [← pow_add, add_comm]
  apply norm_le_two_pow_half_of_normSq_le
  rw [corr_familyLSeq_top_add_one hn2]
  have hns := normSq_teichmullerSum_le_of_card_roots hn1 _ Ψ
    (phaseFull_diff (by omega) _ _ _ _) hroots
  rw [← add_assoc] at hns
  exact hns

/-- **Item (3) of Section 3.1**: the top sequence `familyLTopSeq e m` is an `m`-sequence with
nontrivial autocorrelation `R(τ) = -1` for all `τ ≠ 0`. -/
theorem familyLTopSeq_corr_of_ne_zero {e m : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (he : 2 ≤ e) (hm : 2 ≤ m) {τ : ZMod (2 ^ (e * m) - 1)} (hτ : τ ≠ 0) :
    quadriphaseCorr (familyLTopSeq e m) (familyLTopSeq e m) τ = -1 := by
  classical
  have hn : 4 ≤ e * m := by nlinarith
  have hn1 : 1 ≤ e * m := by omega
  have hn2 : 2 ≤ e * m := by omega
  let α : GF2 (e * m) := modTwo (e * m) (teichmullerGen (e * m))
  have h1 : quadriphaseCorr (familyLTopSeq e m) (familyLTopSeq e m) τ + 1 =
      ∑ x : GF2 (e * m), omegaPow (twoMulOfGF2 (gfAbsTrace (e * m) ((1 + α ^ τ.val) * x))) := by
    rw [← sum_zmod_period_add_one hn2
      (g := fun x : GF2 (e * m) ↦ omegaPow (twoMulOfGF2 (gfAbsTrace (e * m) ((1 + α ^ τ.val) * x))))
      (by simp)]
    congr 1
    rw [quadriphaseCorr_def]
    dsimp only [familyLTopSeq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [zmod4_two_mul_sub, two_mul_grAbsTrace, two_mul_grAbsTrace,
      ← twoMulOfGF2_add (gfAbsTrace_eq_zero_or_one _ _) (gfAbsTrace_eq_zero_or_one _ _),
      ← gfAbsTrace_add]
    congr 1
    rw [map_pow, map_pow, modTwo_teichmullerGen_val_add hn2, add_mul, one_mul, mul_comm (α ^ τ.val)]
  have hne : 1 + α ^ τ.val ≠ 0 := fun h0 ↦ hτ
    (val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one hn2 (CharTwo.add_eq_zero.mp h0).symm)
  rw [sum_omegaPow_twoMulOfGF2_gfAbsTrace hn1, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- **Eq. (8) of Section 3.1**: for distinct `p ≠ q` in `LParams e m ρ`,
`|R_{s_p, s_q}(0) + 1| ≤ 2 ^ ((n + 2 * (ρ - 1)) / 2)`. -/
theorem familyL_corr_eq8 {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)] (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2) (lam : GF2 (e * m))
    {p q : LParams e m ρ} (hpq : p ≠ q) :
    ‖quadriphaseCorr (familyLSeq e m ρ lam p) (familyLSeq e m ρ lam q) 0 + 1‖ ≤
      (2 : ℝ) ^ (((e * m + 2 * (ρ - 1) : ℕ) : ℝ) / 2) := by
  classical
  have hn : 4 ≤ e * m := by nlinarith
  have hn1 : 1 ≤ e * m := by omega
  have hn2 : 2 ≤ e * m := by omega
  have hρn' : 2 * (ρ - 1) < e * m := by omega
  let Δ : GR4 (e * m) := (1 + 2 * teichmullerTwo p.1) -
    (1 + 2 * teichmullerTwo q.1) * teichmullerGen (e * m) ^ (0 : ZMod (2 ^ (e * m) - 1)).val
  let η : Fin (ρ - 1) → GF2 (e * m) := fun k ↦
    p.2 k + (modTwo (e * m) (teichmullerGen (e * m) ^
      (0 : ZMod (2 ^ (e * m) - 1)).val)) ^ (1 + 2 ^ (k.1 + 1)) * q.2 k
  let c₂ : GF2 (e * m) :=
    lam * modTwo (e * m) (teichmullerGen (e * m) ^ (0 : ZMod (2 ^ (e * m) - 1)).val)
  let Ψ := phaseFullDiffLin e m ρ Δ η lam c₂
  have hΨ_simp : ∀ z : GF2 (e * m),
      Ψ z = ∑ k : Fin (ρ - 1),
        (η k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))) +
          η k * z ^ (2 ^ (k.1 + 1))) := fun z ↦ by
    have hmodΔ : modTwo (e * m) Δ = 0 := by
      dsimp only [Δ]
      simp only [ZMod.val_zero, pow_zero, mul_one, map_sub, map_add, map_one, modTwo_two_mul,
        add_zero, sub_self]
    have hc₂ : c₂ = lam := by
      dsimp only [c₂]
      rw [ZMod.val_zero, pow_zero, map_one, mul_one]
    dsimp only [Ψ, phaseFullDiffLin]
    rw [hmodΔ, zero_pow two_ne_zero, zero_mul, zero_add, hc₂, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  by_cases hη : ∃ k : Fin (ρ - 1), η k ≠ 0
  · let k₀ : Fin (ρ - 1) := Classical.choose hη
    have hk₀ : η k₀ ≠ 0 := Classical.choose_spec hη
    let r := ρ - 1
    let Q : Polynomial (GF2 (e * m)) := ∑ k : Fin r,
      (Polynomial.C ((η k ^ (2 ^ (e * m - (k.1 + 1)))) ^ (2 ^ r)) *
          Polynomial.X ^ (2 ^ (r - (k.1 + 1))) +
        Polynomial.C (η k ^ (2 ^ r)) * Polynomial.X ^ (2 ^ (r + (k.1 + 1))))
    have hQ_coeff : Q.coeff (2 ^ (r + (k₀.1 + 1))) = η k₀ ^ (2 ^ r) := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k₀]
      · have hne : 2 ^ (r + (k₀.1 + 1)) ≠ 2 ^ (r - (k₀.1 + 1)) :=
          Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))
        simp [hne]
      · intro k _ hk
        have h1 : 2 ^ (r + (k₀.1 + 1)) ≠ 2 ^ (r - (k.1 + 1)) :=
          Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))
        have h2 : 2 ^ (r + (k₀.1 + 1)) ≠ 2 ^ (r + (k.1 + 1)) := fun h ↦
          hk (Fin.ext (by have := Nat.pow_right_injective (by decide : 1 < 2) h; omega))
        simp [h1, h2]
      · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ pow_ne_zero _ hk₀ (by
      have hc := congrArg (fun p : Polynomial (GF2 (e * m)) ↦ p.coeff (2 ^ (r + (k₀.1 + 1)))) hQ0
      rwa [hQ_coeff, Polynomial.coeff_zero] at hc)
    have hQ_deg : Q.natDegree ≤ 2 ^ (2 * r) := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun k _ ↦ (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [Polynomial.natDegree_X_pow]; exact Nat.pow_le_pow_right (by decide) (by omega)))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [Polynomial.natDegree_X_pow]; exact Nat.pow_le_pow_right (by decide) (by omega))))⟩
    have hsub : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).val ⊆ Q.roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_filter] at hz
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hz' := hz.2; rw [hΨ_simp] at hz'
      have hpow := congrArg (fun w : GF2 (e * m) ↦ w ^ (2 ^ r)) hz'
      rw [zero_pow (pow_ne_zero _ (by decide)), sum_pow_char_pow (R := GF2 (e * m)) 2 r] at hpow
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_C_mul,
        Polynomial.eval_X_pow]
      rw [← hpow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2e : 2 ^ (e * m - (k.1 + 1)) * 2 ^ r = 2 ^ (e * m + (r - (k.1 + 1))) := by
        rw [← pow_add, show e * m - (k.1 + 1) + r = e * m + (r - (k.1 + 1)) by omega]
      have h2k : 2 ^ (k.1 + 1) * 2 ^ r = 2 ^ (r + (k.1 + 1)) := by
        rw [← pow_add, add_comm]
      rw [add_pow_char_pow (η k ^ (2 ^ (e * m - (k.1 + 1))) * z ^ (2 ^ (e * m - (k.1 + 1))))
        (η k * z ^ (2 ^ (k.1 + 1))) 2 r, mul_pow, mul_pow,
        ← pow_mul z (2 ^ (e * m - (k.1 + 1))) (2 ^ r), h2e, pow_add 2 (e * m) (r - (k.1 + 1)),
        pow_mul z (2 ^ (e * m)), gf2_pow_two_pow (by omega) z,
        ← pow_mul z (2 ^ (k.1 + 1)) (2 ^ r), h2k]
    have hroots : (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).card ≤
        2 ^ (2 * (ρ - 1)) := by
      calc
        (Finset.univ.filter fun z : GF2 (e * m) ↦ Ψ z = 0).card ≤ Q.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun z hz ↦ by
            rw [Finset.mem_val] at hz; exact hsub hz)
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ 2 ^ (2 * (ρ - 1)) := hQ_deg
    apply norm_le_two_pow_half_of_normSq_le
    rw [corr_familyLSeq_add_one hn2]
    exact normSq_teichmullerSum_le_of_card_roots hn1 _ Ψ (phaseFull_diff (by omega) _ _ _ _) hroots
  · push Not at hη
    have hp2 : p.2 = q.2 := funext fun k ↦ by
      have hk := hη k
      dsimp only [η] at hk
      rw [ZMod.val_zero, pow_zero, map_one, one_pow, one_mul] at hk
      exact CharTwo.add_eq_zero.mp hk
    have hp1_ne : p.1 ≠ q.1 := fun h1 ↦ hpq (Prod.ext h1 hp2)
    have hsum0 : quadriphaseCorr (familyLSeq e m ρ lam p) (familyLSeq e m ρ lam q) 0 + 1 = 0 := by
      rw [corr_familyLSeq_add_one hn2]
      have hterm : ∀ u : GF2 (e * m),
          omegaPow (phaseFull e m ρ Δ η lam c₂ (teichmullerTwo u)) =
            omegaPow (twoMulOfGF2 (gfAbsTrace (e * m) ((p.1 + q.1) * u))) := by
        intro u; congr 1
        dsimp only [phaseFull, phaseLin, phasePow, phaseQuad, Δ, η, c₂]
        have hpow0 : (0 : ZMod (2 ^ (e * m) - 1)).val = 0 := ZMod.val_zero
        simp only [hpow0, pow_zero, mul_one, map_one, one_pow, one_mul]
        have hη0 : ∑ k : Fin (ρ - 1),
            grAbsTrace (e * m) (teichmullerTwo (p.2 k + q.2 k) *
              (teichmullerTwo u) ^ (1 + 2 ^ (k.1 + 1))) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [hp2, CharTwo.add_self_eq_zero, teichmullerTwo_zero, zero_mul, grAbsTrace_zero]
        rw [hη0, mul_zero, add_zero, add_assoc, zmod4_two_mul_self, add_zero,
          add_sub_add_left_eq_sub, ← mul_sub]
        have h2eq : (2 : GR4 (e * m)) * (teichmullerTwo p.1 - teichmullerTwo q.1) =
            (2 : GR4 (e * m)) * teichmullerTwo (p.1 + q.1) :=
          (two_mul_eq_two_mul_iff _ _).mpr (by
            rw [map_sub, modTwo_teichmullerTwo, modTwo_teichmullerTwo, modTwo_teichmullerTwo,
              CharTwo.sub_eq_add])
        rw [h2eq, mul_assoc, ← teichmullerTwo_mul, two_mul (teichmullerTwo _), grAbsTrace_add,
          ← two_mul (grAbsTrace _ _), two_mul_grAbsTrace, modTwo_teichmullerTwo]
      have hsum_eq :
          (∑ u : GF2 (e * m), omegaPow (phaseFull e m ρ Δ η lam c₂ (teichmullerTwo u))) =
          ∑ u : GF2 (e * m), omegaPow (twoMulOfGF2 (gfAbsTrace (e * m) ((p.1 + q.1) * u))) :=
        Finset.sum_congr rfl fun u _ ↦ hterm u
      rw [hsum_eq, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn1,
        ite_eq_right_iff.mpr fun h0 ↦ absurd (CharTwo.add_eq_zero.mp h0) hp1_ne]
    rw [hsum0, norm_zero]; positivity

/-- **Theorem 1 (pairwise correlation bound)**: for all `i, j : Option (LParams e m ρ)` and
`τ : ZMod (2 ^ (e * m) - 1)` with `i ≠ j ∨ τ ≠ 0`,
`|R_{s_i, s_j}(τ)| ≤ 1 + 2 ^ ((n + 2 * (ρ - 1) + 2 * e) / 2)`. -/
theorem familyL_corr_bound {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)] (he : 2 ≤ e) (hm : 2 ≤ m)
    (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2)
    {lam : GF2 (e * m)} (hlam_fix : lam ^ (2 ^ e) = lam) (hlam1 : lam ≠ 1)
    (i j : Option (LParams e m ρ)) (τ : ZMod (2 ^ (e * m) - 1)) (hne : i ≠ j ∨ τ ≠ 0) :
    ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ‖ ≤
      1 + (2 : ℝ) ^ (((e * m + 2 * (ρ - 1) + 2 * e : ℕ) : ℝ) / 2) := by
  have htri : ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ‖ ≤
      1 + ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ + 1‖ := by
    calc ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ‖
        = ‖(quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ + 1) - 1‖ := by ring_nf
      _ ≤ ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ + 1‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖quadriphaseCorr (familyL e m ρ lam i) (familyL e m ρ lam j) τ + 1‖ := by
          rw [norm_one, add_comm]
  refine htri.trans (add_le_add_right ?_ 1)
  cases i with
  | none => cases j with
    | none =>
      have hτ : τ ≠ 0 := hne.resolve_left fun h ↦ h rfl
      simp only [familyL_none]
      rw [familyLTopSeq_corr_of_ne_zero he hm hτ, neg_add_cancel, norm_zero]; positivity
    | some q =>
      simp only [familyL_none, familyL_some]
      rw [norm_quadriphaseCorr_add_one_symm (familyLSeq e m ρ lam q) (familyLTopSeq e m)]
      refine (familyL_corr_eq7 he hm hρ1 hρn hlam_fix hlam1 q (-τ)).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; gcongr; omega
  | some p => cases j with
    | none =>
      simp only [familyL_some, familyL_none]
      refine (familyL_corr_eq7 he hm hρ1 hρn hlam_fix hlam1 p τ).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; gcongr; omega
    | some q =>
      simp only [familyL_some]
      by_cases hτ : τ = 0
      · subst hτ
        have hpq : p ≠ q := fun h ↦ by subst h; rcases hne with h1 | h2 <;> exact absurd rfl ‹_›
        refine (familyL_corr_eq8 he hm hρ1 hρn lam hpq).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (by norm_num)))
      · exact familyL_corr_eq6 he hm hρ1 hρn hlam_fix hlam1 p q hτ

/-- **Theorem 1 (`R_max` bound)**: the maximum nontrivial correlation magnitude of Family `ℒ`
satisfies `maxCorrMagnitude (familyL e m ρ lam) ≤ 1 + 2 ^ ((n + 2 * (ρ - 1) + 2 * e) / 2)`. -/
theorem familyL_maxCorrMagnitude_le {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (he : 2 ≤ e) (hm : 2 ≤ m) (hρ1 : 1 ≤ ρ) (hρn : ρ < e * m / 2)
    {lam : GF2 (e * m)} (hlam_fix : lam ^ (2 ^ e) = lam) (hlam1 : lam ≠ 1) :
    maxCorrMagnitude (familyL e m ρ lam) ≤
      1 + (2 : ℝ) ^ (((e * m + 2 * (ρ - 1) + 2 * e : ℕ) : ℝ) / 2) :=
  maxCorrMagnitude_le _ (by positivity) fun i j τ hne ↦
    familyL_corr_bound he hm hρ1 hρn hlam_fix hlam1 i j τ hne

end TheoremOne
end
end Papers.arxiv_1101_3398
