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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1101_3398.Varsigma

/-!
# Quadriphase Sequence Family `𝒲` of Period `2(2^n - 1)` and Correlation Spectrum (Theorem 4)

This module formalizes Section 4 (Definition 2 and Theorem 4) of Wenping Ma
(`arXiv:1101.3398v1`):

- `IsValidHalfSet n G`: predicate characterizing a maximum subset `G ⊆ GF(2^n)` of size
  `2 ^ (n - 1)` such that `x ≠ y + 1` (equivalently `2 * T(x) ≠ 2 * (T(y) + 1)` in `GR(4, n)`,
  `isValidHalfSet_iff_gr4`) for all `x, y ∈ G`, together with `isValidHalfSet_maximal` and
  `exists_validHalfSet` proving non-vacuity for all `1 ≤ n`.
- `familyWUSeq e l lam η`, `familyWVSeq e l lam η`, and `familyW e l lam G`: the quadriphase
  sequence family `𝒲 = {u_i(t), v_i(t) : 0 ≤ i < 2^{n-1}}` of period `2 * (2 ^ n - 1)` and
  size `2 ^ n` (`n = e * (2 * l)`), with `familyW_cyclically_distinct`, `familyW_injective`, and
  `card_range_familyW`.
- `varsigma_add_one_left`: the conjugate symmetry identity
  `ς(γ₁ + 1, γ₂, δ) = ς(γ₁, γ₂ + 1, δ)*` (`main.tex:552`).
- `corr_familyW_even_formulas`, `corr_familyW_odd_formulas`, `familyW_corr_halfPeriod`,
  `familyW_corr_zero`, `familyW_corr_oddShift_mem`, `familyW_corr_evenShift_mem`,
  `familyW_corr_oddShift_mem_of_even`, and `familyW_corr_evenShift_mem_of_even`
  (Theorem 4, items `(1)`–`(4)`).

## Main declarations

- `Papers.arxiv_1101_3398.IsValidHalfSet`, `Papers.arxiv_1101_3398.isValidHalfSet_iff`,
  `Papers.arxiv_1101_3398.isValidHalfSet_iff_gr4`,
  `Papers.arxiv_1101_3398.isValidHalfSet_maximal`, `Papers.arxiv_1101_3398.exists_validHalfSet`.
- `Papers.arxiv_1101_3398.halfStepSeq`, `Papers.arxiv_1101_3398.familyWUSeq`,
  `Papers.arxiv_1101_3398.familyWVSeq`, `Papers.arxiv_1101_3398.familyW`,
  `Papers.arxiv_1101_3398.card_familyW_index`,
  `Papers.arxiv_1101_3398.familyW_cyclically_distinct`,
  `Papers.arxiv_1101_3398.familyW_injective`, `Papers.arxiv_1101_3398.card_range_familyW`.
- `Papers.arxiv_1101_3398.varsigma_add_one_left`,
  `Papers.arxiv_1101_3398.corr_familyW_even_formulas`,
  `Papers.arxiv_1101_3398.corr_familyW_odd_formulas`.
- `Papers.arxiv_1101_3398.familyW_corr_halfPeriod`, `Papers.arxiv_1101_3398.familyW_corr_zero`,
  `Papers.arxiv_1101_3398.familyW_corr_oddShift_mem`,
  `Papers.arxiv_1101_3398.familyW_corr_evenShift_mem`,
  `Papers.arxiv_1101_3398.familyW_corr_oddShift_mem_of_even`,
  `Papers.arxiv_1101_3398.familyW_corr_evenShift_mem_of_even`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 4 (`Quadriphase Sequences with period 2(2^n-1)`):
    - Definition 2 (`main.tex:482-507`): `IsValidHalfSet`, `isValidHalfSet_iff_gr4`,
      `isValidHalfSet_maximal`, `familyWUSeq`, `familyWVSeq`, `familyW`, `card_range_familyW`.
    - Theorem 4 `(1)`–`(4)`: `familyW_corr_halfPeriod`, `familyW_corr_zero`,
      `familyW_corr_oddShift_mem`, `familyW_corr_evenShift_mem`,
      `familyW_corr_oddShift_mem_of_even`, `familyW_corr_evenShift_mem_of_even`.
    - Proof identities (`main.tex:552-569`): `varsigma_add_one_left`,
      `corr_familyW_even_formulas`, `corr_familyW_odd_formulas`.

## Formalization notes

- In Theorem 4 `(3)(c)` and `(4)(c)`, the paper states that `R_{u_i, v_j}(τ)` takes values in
  `{± 2^{n/2 + 1} ω, ± 2^{(n+e)/2 + 1} ω}`, omitting `0` (which occurs whenever
  `w = ς(η_i, η_j + 1, δ)` for odd `τ`, or `w = ς(η_i, η_j, δ)` for even `τ`, is real or zero,
  yielding `w - w* = 0` or `-w + w* = 0`). Both `familyW_corr_oddShift_mem` and
  `familyW_corr_evenShift_mem` include `0` in the target 5-element set.
- In Theorem 4 `(3)` and `(4)` (`main.tex:524-541`), the paper writes `2^{(n+e)/2 + 1}` without
  requiring `Even e`; for odd `e`, `(n + e) / 2` is a half-integer, whereas
  `familyW_corr_oddShift_mem` and `familyW_corr_evenShift_mem` use integer division
  `(e * (2 * l) + e) / 2` (`= ⌊(n+e)/2⌋`), corresponding to `Re(ς) = Im(ς) = ± 2^⌊(n+e)/2⌋`,
  and `familyW_corr_oddShift_mem_of_even` / `familyW_corr_evenShift_mem_of_even` specialize to
  `Even e`.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

/-- A subset `G : Finset (GF2 n)` is a valid half-set (`main.tex:482-484`) if `G.card = 2 ^ (n - 1)`
and `x ≠ y + 1` for all `x, y ∈ G` (equivalently `2 * T(x) ≠ 2 * (T(y) + 1)` in `GR(4, n)`). -/
def IsValidHalfSet (n : ℕ) (G : Finset (GF2 n)) : Prop :=
  G.card = 2 ^ (n - 1) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y + 1

lemma isValidHalfSet_iff (n : ℕ) (G : Finset (GF2 n)) :
    IsValidHalfSet n G ↔ G.card = 2 ^ (n - 1) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y + 1 :=
  Iff.rfl

/-- Characterization of `IsValidHalfSet` via the paper's exact `GR(4, n)` condition
`2 * T(x) ≠ 2 * (T(y) + 1)` (`main.tex:482-484`). -/
lemma isValidHalfSet_iff_gr4 (n : ℕ) (G : Finset (GF2 n)) :
    IsValidHalfSet n G ↔
      G.card = 2 ^ (n - 1) ∧
        ∀ x ∈ G, ∀ y ∈ G, (2 : GR4 n) * teichmullerTwo x ≠ 2 * (teichmullerTwo y + 1) := by
  simp only [isValidHalfSet_iff, ne_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ not_congr ?_
  rw [← teichmullerTwo_one, mul_add, ← two_mul_teichmullerTwo_add y 1, two_mul_eq_two_mul_iff,
    modTwo_teichmullerTwo, modTwo_teichmullerTwo]

/-- Every subset `S ⊆ GF(2^n)` satisfying `x ≠ y + 1` for all `x, y ∈ S` has size at most
`2 ^ (n - 1)`, showing valid half-sets are maximum (`main.tex:482-484`). -/
theorem isValidHalfSet_maximal {n : ℕ} (hn : 1 ≤ n) {S : Finset (GF2 n)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y + 1) : S.card ≤ 2 ^ (n - 1) := by
  classical
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    rintro x hx hmem
    rcases Finset.mem_image.mp hmem with ⟨y, hy, rfl⟩
    exact hS _ hx _ hy rfl
  have himg : (S.image (· + 1)).card = S.card :=
    Finset.card_image_of_injective S (add_left_injective 1)
  have hle : S.card + S.card ≤ 2 ^ n := by
    calc
      S.card + S.card = S.card + (S.image (· + 1)).card := by rw [himg]
      _ = (S ∪ S.image (· + 1)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (GF2 n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by rw [Finset.card_univ, card_gf2 (by omega)]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

lemma IsValidHalfSet.card {n : ℕ} {G : Finset (GF2 n)} (hG : IsValidHalfSet n G) :
    G.card = 2 ^ (n - 1) :=
  hG.1

/-- Non-vacuity of `IsValidHalfSet`: for every `1 ≤ n`, choosing `x₀ : GF2 n` with `tr_1^n(x₀) = 1`
gives a valid half-set `{x : GF2 n | tr_1^n(x₀ * x) = 0}` of cardinality `2 ^ (n - 1)`. -/
theorem exists_validHalfSet {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : Finset (GF2 n), IsValidHalfSet n G := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
  let G : Finset (GF2 n) := Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 0
  refine ⟨G, ?_, ?_⟩
  · have hcompl : Finset.univ \ G = G.image (fun x : GF2 n ↦ x + 1) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image,
        G]
      constructor
      · intro hy
        refine ⟨y + 1, ?_, ?_⟩
        · rw [mul_add, mul_one, gfAbsTrace_add, hx₀]
          rcases gfAbsTrace_eq_zero_or_one n (x₀ * y) with h0 | h1
          · exact absurd h0 hy
          · rw [h1]; exact CharTwo.add_self_eq_zero 1
        · rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
      · rintro ⟨x, hx, rfl⟩
        rw [mul_add, mul_one, gfAbsTrace_add, hx, hx₀, zero_add]
        exact one_ne_zero
    have hdisj : Disjoint G (G.image (fun x : GF2 n ↦ x + 1)) := by
      rw [← hcompl]; exact disjoint_sdiff_self_right
    have hunion : G ∪ G.image (fun x : GF2 n ↦ x + 1) = Finset.univ := by
      rw [← hcompl]; exact Finset.union_sdiff_of_subset (Finset.subset_univ G)
    have hsum : G.card + (G.image (fun x : GF2 n ↦ x + 1)).card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_gf2 (by omega)]
    have himg : (G.image (fun x : GF2 n ↦ x + 1)).card = G.card :=
      Finset.card_image_of_injective G (add_left_injective 1)
    rw [himg, ← two_mul] at hsum
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    omega
  · intro x hx y hy hxy
    have hx' : gfAbsTrace n (x₀ * x) = 0 := (Finset.mem_filter.mp hx).2
    have hy' : gfAbsTrace n (x₀ * y) = 0 := (Finset.mem_filter.mp hy).2
    rw [hxy, mul_add, mul_one, gfAbsTrace_add, hy', hx₀, zero_add] at hx'
    exact one_ne_zero hx'

/-- Base half-period sequence `grAbsTrace n ((1 + 2 * T(η)) * β^k) + 2 * P(λ β^k)` over `ZMod 4`. -/
@[expose] noncomputable def halfStepSeq (e l : ℕ) (lam η : GF2 (e * (2 * l))) (k : ℕ) : ZMod 4 :=
  grAbsTrace (e * (2 * l)) ((1 + 2 * teichmullerTwo η) * teichmullerGen (e * (2 * l)) ^ k) +
    2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerGen (e * (2 * l)) ^ k)

lemma halfStepSeq_def (e l : ℕ) (lam η : GF2 (e * (2 * l))) (k : ℕ) :
    halfStepSeq e l lam η k =
      grAbsTrace (e * (2 * l)) ((1 + 2 * teichmullerTwo η) * teichmullerGen (e * (2 * l)) ^ k) +
        2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerGen (e * (2 * l)) ^ k) := rfl

/-- Sequence `u_i(t)` of period `2 * (2 ^ n - 1)` in Family `𝒲` (`Definition 2 (1)`). -/
@[expose] noncomputable def familyWUSeq (e l : ℕ) (lam η : GF2 (e * (2 * l))) :
    QuadriphaseSeq (2 * (2 ^ (e * (2 * l)) - 1)) :=
  fun t ↦
    if Even t.val then
      halfStepSeq e l lam η (t.val / 2)
    else
      halfStepSeq e l lam (η + 1) (t.val / 2 + 2 ^ (e * (2 * l) - 1))

lemma familyWUSeq_def (e l : ℕ) (lam η : GF2 (e * (2 * l)))
    (t : ZMod (2 * (2 ^ (e * (2 * l)) - 1))) :
    familyWUSeq e l lam η t =
      if Even t.val then
        halfStepSeq e l lam η (t.val / 2)
      else
        halfStepSeq e l lam (η + 1) (t.val / 2 + 2 ^ (e * (2 * l) - 1)) := rfl

/-- Sequence `v_i(t)` of period `2 * (2 ^ n - 1)` in Family `𝒲` (`Definition 2 (2)`). -/
@[expose] noncomputable def familyWVSeq (e l : ℕ) (lam η : GF2 (e * (2 * l))) :
    QuadriphaseSeq (2 * (2 ^ (e * (2 * l)) - 1)) :=
  fun t ↦
    if Even t.val then
      halfStepSeq e l lam η (t.val / 2) + 2
    else
      halfStepSeq e l lam (η + 1) (t.val / 2 + 2 ^ (e * (2 * l) - 1))

lemma familyWVSeq_def (e l : ℕ) (lam η : GF2 (e * (2 * l)))
    (t : ZMod (2 * (2 ^ (e * (2 * l)) - 1))) :
    familyWVSeq e l lam η t =
      if Even t.val then
        halfStepSeq e l lam η (t.val / 2) + 2
      else
        halfStepSeq e l lam (η + 1) (t.val / 2 + 2 ^ (e * (2 * l) - 1)) := rfl

/-- Quadriphase sequence family `𝒲 = {u_i(t), v_i(t) : η_i ∈ G}` of period `2 * (2 ^ n - 1)`
and size `2 ^ n` (`Definition 2` of the paper). -/
noncomputable def familyW (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (G : Finset (GF2 (e * (2 * l)))) :
    G × Bool → QuadriphaseSeq (2 * (2 ^ (e * (2 * l)) - 1))
  | (η, false) => familyWUSeq e l lam η.1
  | (η, true) => familyWVSeq e l lam η.1

@[simp]
lemma familyW_false (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (G : Finset (GF2 (e * (2 * l)))) (η : G) :
    familyW e l lam G (η, false) = familyWUSeq e l lam η.1 := by
  dsimp only [familyW]

@[simp]
lemma familyW_true (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (G : Finset (GF2 (e * (2 * l)))) (η : G) :
    familyW e l lam G (η, true) = familyWVSeq e l lam η.1 := by
  dsimp only [familyW]

/-- The index set `G × Bool` of Family `𝒲` has cardinality `2 ^ n` (`n = e * (2 * l)`). -/
theorem card_familyW_index {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G) :
    Fintype.card (G × Bool) = 2 ^ (e * (2 * l)) := by
  have hn : 1 ≤ e * (2 * l) := by nlinarith
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hG.1, mul_comm,
    ← pow_succ', Nat.sub_add_cancel hn]

/-- **Identity at `main.tex:552`**: `ς(γ₁ + 1, γ₂, δ) = ς(γ₁, γ₂ + 1, δ)*`. -/
theorem varsigma_add_one_left (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) :
    varsigma e l lam (γ₁ + 1) γ₂ δ = starRingEnd ℂ (varsigma e l lam γ₁ (γ₂ + 1) δ) := by
  classical
  rw [varsigma_def, varsigma_def, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← omegaPow_neg]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
    have : (4 : ZMod 4) = 0 := by decide
    rw [this, zero_mul]
  have hq :
      2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)) = 0 := by
    calc
      2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x))
        = 4 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)) := by
            ring
      _ = 0 := hfour _
  have htr_zero :
      grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo (γ₁ + 1) - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
            teichmullerTwo x) +
        grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo (γ₂ + 1)) * teichmullerTwo δ) *
            teichmullerTwo x) = 0 := by
    rw [← grAbsTrace_add, ← add_mul]
    have hcoeff :
        (1 + 2 * teichmullerTwo (γ₁ + 1) - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) +
          (1 + 2 * teichmullerTwo γ₁ -
            (1 + 2 * teichmullerTwo (γ₂ + 1)) * teichmullerTwo δ) = 0 := by
      rw [two_mul_teichmullerTwo_add γ₁ 1, two_mul_teichmullerTwo_add γ₂ 1, teichmullerTwo_one]
      have hfour_gr : ∀ w : GR4 (e * (2 * l)), (4 : GR4 (e * (2 * l))) * w = 0 := fun w ↦ by
        have h4 : (4 : GR4 (e * (2 * l))) * w = 2 * (2 * w) := by ring
        rw [h4]
        ext i; fin_cases i
        · simp [coeff_zero_two_mul]
        · simp [coeff_one_two_mul, coeff_zero_two_mul]
      calc
        (1 + (2 * teichmullerTwo γ₁ + 2 * 1) - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) +
            (1 + 2 * teichmullerTwo γ₁ -
              (1 + (2 * teichmullerTwo γ₂ + 2 * 1)) * teichmullerTwo δ)
          = (4 : GR4 (e * (2 * l))) * 1 + 4 * teichmullerTwo γ₁ -
              4 * (teichmullerTwo γ₂ * teichmullerTwo δ) - 4 * teichmullerTwo δ := by ring
        _ = 0 := by rw [hfour_gr 1, hfour_gr _, hfour_gr _, hfour_gr _]; ring
    rw [hcoeff, zero_mul, grAbsTrace_zero]
  calc
    (grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo (γ₁ + 1) - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
            teichmullerTwo x) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x))) +
      (grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo (γ₂ + 1)) * teichmullerTwo δ) *
            teichmullerTwo x) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)))
      = (grAbsTrace (e * (2 * l))
            ((1 + 2 * teichmullerTwo (γ₁ + 1) - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
              teichmullerTwo x) +
          grAbsTrace (e * (2 * l))
            ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo (γ₂ + 1)) * teichmullerTwo δ) *
              teichmullerTwo x)) +
        (2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x)) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * teichmullerTwo x))) := by
        ring
    _ = 0 := by rw [htr_zero, hq, add_zero]

section Helpers

private lemma halfStepSeq_mod {e l : ℕ} (hn : 1 ≤ e * (2 * l))
    (lam η : GF2 (e * (2 * l))) (k : ℕ) :
    halfStepSeq e l lam η (k % (2 ^ (e * (2 * l)) - 1)) = halfStepSeq e l lam η k := by
  dsimp only [halfStepSeq]
  rw [teichmullerGen_pow_mod hn k]

private lemma sum_zmod_halfStep_diff {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (hn : 1 ≤ e * (2 * l)) (lam γ₁ γ₂ : GF2 (e * (2 * l))) (d : ℕ) :
    (∑ t₀ : ZMod (2 ^ (e * (2 * l)) - 1),
      omegaPow (halfStepSeq e l lam γ₁ t₀.val - halfStepSeq e l lam γ₂ (t₀.val + d))) =
      varsigma e l lam γ₁ γ₂
          ((modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ d) - 1 := by
  classical
  let n := e * (2 * l)
  let α := modTwo n (teichmullerGen n)
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  let δ := α ^ d
  let F : GR4 n → ZMod 4 := fun X ↦
    grAbsTrace n
        ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * X) +
      2 * (quadFormP e (2 * l) (teichmullerTwo lam * X) +
        quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * X))
  have hF0 : F 0 = 0 := by simp [F, grAbsTrace_zero, quadFormP_def]
  have hterm : ∀ t₀ : ZMod (2 ^ n - 1),
      omegaPow (halfStepSeq e l lam γ₁ t₀.val - halfStepSeq e l lam γ₂ (t₀.val + d)) =
        omegaPow (F (teichmullerGen n ^ t₀.val)) := by
    intro t₀
    congr 1
    dsimp only [halfStepSeq, F]
    rw [pow_add, teichmullerGen_pow n d]
    have hlin :
        (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
            (teichmullerGen n ^ t₀.val) =
          (1 + 2 * teichmullerTwo γ₁) * (teichmullerGen n ^ t₀.val) -
            (1 + 2 * teichmullerTwo γ₂) * (teichmullerGen n ^ t₀.val * teichmullerTwo δ) := by
      ring
    have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
      have : (4 : ZMod 4) = 0 := by decide
      rw [this, zero_mul]
    rw [hlin, grAbsTrace_sub]
    calc
      (grAbsTrace n ((1 + 2 * teichmullerTwo γ₁) * (teichmullerGen n ^ t₀.val)) +
          2 * quadFormP e (2 * l) (teichmullerTwo lam * (teichmullerGen n ^ t₀.val))) -
        (grAbsTrace n ((1 + 2 * teichmullerTwo γ₂) *
            (teichmullerGen n ^ t₀.val * teichmullerTwo δ)) +
          2 * quadFormP e (2 * l) (teichmullerTwo lam *
            (teichmullerGen n ^ t₀.val * teichmullerTwo δ)))
        = (grAbsTrace n ((1 + 2 * teichmullerTwo γ₁) * (teichmullerGen n ^ t₀.val)) -
            grAbsTrace n ((1 + 2 * teichmullerTwo γ₂) *
              (teichmullerGen n ^ t₀.val * teichmullerTwo δ))) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * (teichmullerGen n ^ t₀.val)) +
            quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ *
              (teichmullerGen n ^ t₀.val))) -
          4 * quadFormP e (2 * l) (teichmullerTwo lam *
            (teichmullerGen n ^ t₀.val * teichmullerTwo δ)) := by
          have hassoc :
              teichmullerTwo lam * (teichmullerGen n ^ t₀.val * teichmullerTwo δ) =
                teichmullerTwo lam * teichmullerTwo δ * (teichmullerGen n ^ t₀.val) := by
            ring
          rw [hassoc]; ring
      _ = _ := by rw [hfour, sub_zero]
  simp_rw [hterm]
  let S : Finset (GF2 n) := Finset.univ.erase 0
  let inv : GF2 n → ZMod (2 ^ n - 1) := fun x ↦
    if hx : x = 0 then 0 else ((Classical.choose (exists_pow_modTwo_teichmullerGen hn hx)).1 :
      ZMod (2 ^ n - 1))
  have hsum_S : (∑ t₀ : ZMod (2 ^ n - 1), omegaPow (F (teichmullerGen n ^ t₀.val))) =
      ∑ x ∈ S, omegaPow (F (teichmullerTwo x)) := by
    simp_rw [teichmullerGen_pow n]
    refine Finset.sum_nbij' (fun t₀ : ZMod (2 ^ n - 1) ↦ α ^ t₀.val) inv
      (fun t₀ _ ↦ Finset.mem_erase.mpr ⟨pow_ne_zero _ hα0, Finset.mem_univ _⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro t₀ _
      have ht0 : α ^ t₀.val ≠ 0 := pow_ne_zero _ hα0
      dsimp only [inv]
      split_ifs with h
      · exact absurd h ht0
      set r := Classical.choose (exists_pow_modTwo_teichmullerGen hn ht0)
      have hr : α ^ r.1 = α ^ t₀.val :=
        Classical.choose_spec (exists_pow_modTwo_teichmullerGen hn ht0)
      have hval_eq : r.1 = t₀.val := by
        by_contra hne_val
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          have hk_pos : 0 < k + 1 := by omega
          have hk_lt : k + 1 < 2 ^ n - 1 := by have := ZMod.val_lt t₀; omega
          have hpow1 : α ^ (k + 1) = 1 := by
            have hm : α ^ r.1 * α ^ (k + 1) = α ^ r.1 * 1 := by
              rw [← pow_add, ← add_assoc, ← hk, hr, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ hα0) hm
          exact modTwo_teichmullerGen_pow_ne_one hn hk_pos hk_lt hpow1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
          have hk_pos : 0 < k + 1 := by omega
          have hr2 : r.1 < 2 ^ n - 1 := r.2
          have hk_lt : k + 1 < 2 ^ n - 1 := by omega
          have hpow1 : α ^ (k + 1) = 1 := by
            have hm : α ^ t₀.val * α ^ (k + 1) = α ^ t₀.val * 1 := by
              rw [← pow_add, ← add_assoc, ← hk, hr, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ hα0) hm
          exact modTwo_teichmullerGen_pow_ne_one hn hk_pos hk_lt hpow1
      exact ZMod.val_injective (2 ^ n - 1)
        (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.2, hval_eq])
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      dsimp only [inv]
      split_ifs with h
      · exact absurd h hx0
      set r := Classical.choose (exists_pow_modTwo_teichmullerGen hn hx0)
      have hr : α ^ r.1 = x := Classical.choose_spec (exists_pow_modTwo_teichmullerGen hn hx0)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.2]
      exact hr
  have hS : S = Finset.univ.erase 0 := rfl
  have hadd := Finset.add_sum_erase Finset.univ
    (fun x : GF2 n ↦ omegaPow (F (teichmullerTwo x))) (Finset.mem_univ 0)
  rw [teichmullerTwo_zero, hF0, omegaPow_zero] at hadd
  rw [hsum_S, hS, varsigma_def]
  exact eq_sub_of_add_eq' hadd

private lemma sum_zmod_double_split {L₀ : ℕ} [NeZero L₀] [NeZero (2 * L₀)]
    (f : ZMod (2 * L₀) → ℂ) :
    (∑ t : ZMod (2 * L₀), f t) =
      (∑ t₀ : ZMod L₀, f ((2 * t₀.val : ℕ))) + (∑ t₀ : ZMod L₀, f ((2 * t₀.val + 1 : ℕ))) := by
  have hL₀_pos : 0 < L₀ := Nat.pos_of_ne_zero (NeZero.ne L₀)
  let evenPart := Finset.univ.filter fun t : ZMod (2 * L₀) ↦ Even t.val
  let oddPart := Finset.univ.filter fun t : ZMod (2 * L₀) ↦ ¬ Even t.val
  have hsplit : (∑ t : ZMod (2 * L₀), f t) =
      (∑ t ∈ evenPart, f t) + (∑ t ∈ oddPart, f t) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : ZMod (2 * L₀) ↦ Even t.val) f).symm
  have heven_eq : (∑ t ∈ evenPart, f t) = ∑ t₀ : ZMod L₀, f ((2 * t₀.val : ℕ)) := by
    refine Finset.sum_nbij' (fun t : ZMod (2 * L₀) ↦ ((t.val / 2 : ℕ) : ZMod L₀))
      (fun t₀ : ZMod L₀ ↦ ((2 * t₀.val : ℕ) : ZMod (2 * L₀))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₀ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : 2 * t₀.val < 2 * L₀ := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₀) (by decide)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact even_two_mul t₀.val
    · intro t ht
      have hev : Even t.val := (Finset.mem_filter.mp ht).2
      have hlt : t.val / 2 < L₀ := Nat.div_lt_of_lt_mul (ZMod.val_lt t)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel' (even_iff_two_dvd.mp hev),
        ZMod.natCast_zmod_val]
    · intro t₀ _
      have hlt : 2 * t₀.val < 2 * L₀ := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₀) (by decide)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide),
        ZMod.natCast_zmod_val]
    · intro t ht
      have hev : Even t.val := (Finset.mem_filter.mp ht).2
      have hlt : t.val / 2 < L₀ := Nat.div_lt_of_lt_mul (ZMod.val_lt t)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel' (even_iff_two_dvd.mp hev),
        ZMod.natCast_zmod_val]
  have hodd_eq : (∑ t ∈ oddPart, f t) = ∑ t₀ : ZMod L₀, f ((2 * t₀.val + 1 : ℕ)) := by
    refine Finset.sum_nbij' (fun t : ZMod (2 * L₀) ↦ ((t.val / 2 : ℕ) : ZMod L₀))
      (fun t₀ : ZMod L₀ ↦ ((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₀ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : 2 * t₀.val + 1 < 2 * L₀ := by have := ZMod.val_lt t₀; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩
    · intro t ht
      have hodd_t : Odd t.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ht).2
      have hlt : t.val / 2 < L₀ := Nat.div_lt_of_lt_mul (ZMod.val_lt t)
      obtain ⟨k, hk⟩ := hodd_t
      have hdiv : t.val / 2 = k := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hdiv, ← hk, ZMod.natCast_zmod_val]
    · intro t₀ _
      have hlt : 2 * t₀.val + 1 < 2 * L₀ := by have := ZMod.val_lt t₀; omega
      have hdiv : (2 * t₀.val + 1) / 2 = t₀.val := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hdiv, ZMod.natCast_zmod_val]
    · intro t ht
      have hodd_t : Odd t.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ht).2
      have hlt : t.val / 2 < L₀ := Nat.div_lt_of_lt_mul (ZMod.val_lt t)
      obtain ⟨k, hk⟩ := hodd_t
      have hdiv : t.val / 2 = k := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hdiv, ← hk, ZMod.natCast_zmod_val]
  rw [hsplit, heven_eq, hodd_eq]

private lemma varsigma_one_eq_zero {e l : ℕ} (hn : 1 ≤ e * (2 * l))
    (lam : GF2 (e * (2 * l))) {γ₁ γ₂ : GF2 (e * (2 * l))} (hne : γ₁ ≠ γ₂) :
    varsigma e l lam γ₁ γ₂ 1 = 0 := by
  classical
  have hsum_ne : γ₁ + γ₂ ≠ 0 := by
    intro h0
    apply hne
    calc
      γ₁ = (γ₁ + γ₂) + γ₂ := by rw [add_assoc, CharTwo.add_self_eq_zero γ₂, add_zero]
      _ = γ₂ := by rw [h0, zero_add]
  rw [varsigma_def, teichmullerTwo_one]
  have hterm :
      (∑ x : GF2 (e * (2 * l)),
        omegaPow
          (grAbsTrace (e * (2 * l))
              ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * 1) *
                teichmullerTwo x) +
            2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
              quadFormP e (2 * l) (teichmullerTwo lam * 1 * teichmullerTwo x)))) =
        ∑ x : GF2 (e * (2 * l)),
          omegaPow (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) ((γ₁ + γ₂) * x))) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
      have : (4 : ZMod 4) = 0 := by decide
      rw [this, zero_mul]
    have hlin :
        (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * 1) * teichmullerTwo x =
          2 * (teichmullerTwo γ₁ * teichmullerTwo x - teichmullerTwo γ₂ * teichmullerTwo x) := by
      ring
    have hq4 :
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
          quadFormP e (2 * l) (teichmullerTwo lam * 1 * teichmullerTwo x)) =
        4 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) := by
      rw [mul_one]; ring
    let D := teichmullerTwo γ₁ * teichmullerTwo x - teichmullerTwo γ₂ * teichmullerTwo x
    rw [hlin, hq4, hfour, add_zero]
    change grAbsTrace (e * (2 * l)) (2 * D) =
      twoMulOfGF2 (gfAbsTrace (e * (2 * l)) ((γ₁ + γ₂) * x))
    rw [two_mul D, grAbsTrace_add, ← two_mul (grAbsTrace (e * (2 * l)) D), two_mul_grAbsTrace]
    congr 2
    dsimp only [D]
    simp only [map_sub, map_mul, modTwo_teichmullerTwo, CharTwo.sub_eq_add]
    ring
  rw [hterm, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn (γ₁ + γ₂),
    ite_eq_right_iff.mpr fun h ↦ absurd h hsum_ne]

private lemma varsigma_one_self {e l : ℕ} (hn : 1 ≤ e * (2 * l))
    (lam γ : GF2 (e * (2 * l))) :
    varsigma e l lam γ γ 1 = (2 : ℂ) ^ (e * (2 * l)) := by
  classical
  rw [varsigma_def, teichmullerTwo_one]
  have hterm : ∀ x : GF2 (e * (2 * l)),
      omegaPow
        (grAbsTrace (e * (2 * l))
            ((1 + 2 * teichmullerTwo γ - (1 + 2 * teichmullerTwo γ) * 1) * teichmullerTwo x) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * 1 * teichmullerTwo x))) = 1 := by
    intro x
    have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
      have : (4 : ZMod 4) = 0 := by decide
      rw [this, zero_mul]
    have h0 :
        grAbsTrace (e * (2 * l))
            ((1 + 2 * teichmullerTwo γ - (1 + 2 * teichmullerTwo γ) * 1) * teichmullerTwo x) +
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * 1 * teichmullerTwo x)) = 0 := by
      rw [mul_one, sub_self, zero_mul, grAbsTrace_zero, zero_add]
      have hq :
          2 * (quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) +
            quadFormP e (2 * l) (teichmullerTwo lam * 1 * teichmullerTwo x)) =
          4 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo x) := by
        rw [mul_one]; ring
      rw [hq, hfour _]
    rw [h0, omegaPow_zero]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_gf2 (by omega), nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

private lemma odd_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : Odd (2 ^ n - 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  refine ⟨2 ^ (n - 1) - 1, ?_⟩
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

private lemma corr_even_part_u {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    [NeZero (2 * (2 ^ (e * (2 * l)) - 1))] (hn : 1 ≤ e * (2 * l))
    (lam η₁ η₂ : GF2 (e * (2 * l))) {k : ℕ} (hk2 : 2 * k < 2 * (2 ^ (e * (2 * l)) - 1)) :
    let L₀ := 2 ^ (e * (2 * l)) - 1
    let τ : ZMod (2 * L₀) := ((2 * k : ℕ) : _)
    (∑ t₀ : ZMod L₀, omegaPow (familyWUSeq e l lam η₁ ((2 * t₀.val : ℕ)) -
      familyWUSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ))) =
      varsigma e l lam η₁ η₂ ((modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ k) - 1 ∧
    (∑ t₀ : ZMod L₀, omegaPow (familyWUSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) -
      familyWUSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ))) =
      starRingEnd ℂ
        (varsigma e l lam η₁ η₂ ((modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ k)) -
        1 := by
  intro L₀ τ
  let n := e * (2 * l)
  have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hτ_val : τ.val = 2 * k := by dsimp only [τ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk2]
  have hodd_pair : ∀ m : ℕ, ¬ Even ((2 * m + 1) % (2 * L₀)) := fun m ↦ by
    rw [Nat.not_even_iff_odd]
    have h1 : 2 * m + 1 = 2 * L₀ * (m / L₀) + (2 * (m % L₀) + 1) := by
      have := Nat.div_add_mod m L₀; linarith
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hL₀_pos; omega)]
    exact ⟨m % L₀, rfl⟩
  have hmod_odd : ∀ m : ℕ, ((2 * m + 1) % (2 * L₀)) / 2 = m % L₀ := fun m ↦ by
    have h1 : 2 * m + 1 = 2 * L₀ * (m / L₀) + (2 * (m % L₀) + 1) := by
      have := Nat.div_add_mod m L₀; linarith
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hL₀_pos; omega)]; omega
  constructor
  · rw [← sum_zmod_halfStep_diff hn lam η₁ η₂ k]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast,
        Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t₀) (by decide))]
    have hadd_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ).val =
        (2 * (t₀.val + k)) % (2 * L₀) := by
      rw [ZMod.val_add, h1_val, hτ_val]; congr 1; ring
    have hev_add : Even ((2 * (t₀.val + k)) % (2 * L₀)) :=
      Even.mod_even (even_two_mul _) (even_two_mul _)
    have hdiv_add : ((2 * (t₀.val + k)) % (2 * L₀)) / 2 = (t₀.val + k) % L₀ := by
      rw [Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
    rw [familyWUSeq_def, familyWUSeq_def, h1_val, hadd_val]
    simp only [even_two_mul, hev_add, ↓reduceIte]
    rw [hdiv_add, show (2 * t₀.val) / 2 = t₀.val by omega,
      halfStepSeq_mod hn lam η₂ (t₀.val + k)]
  · have hshift_sum :
        (∑ t₀ : ZMod L₀,
          omegaPow (halfStepSeq e l lam (η₁ + 1) (t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val -
            halfStepSeq e l lam (η₂ + 1) ((t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val + k))) =
        ∑ u : ZMod L₀,
          omegaPow (halfStepSeq e l lam (η₁ + 1) u.val -
            halfStepSeq e l lam (η₂ + 1) (u.val + k)) :=
      Equiv.sum_comp (Equiv.addRight ((2 ^ (n - 1) : ℕ) : ZMod L₀))
        (fun u : ZMod L₀ ↦ omegaPow (halfStepSeq e l lam (η₁ + 1) u.val -
          halfStepSeq e l lam (η₂ + 1) (u.val + k)))
    have hvar_conj :
        starRingEnd ℂ
            (varsigma e l lam η₁ η₂ ((modTwo n (teichmullerGen n)) ^ k)) =
          varsigma e l lam (η₁ + 1) (η₂ + 1) ((modTwo n (teichmullerGen n)) ^ k) := by
      rw [varsigma_add_one_left, add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
    rw [hvar_conj, ← sum_zmod_halfStep_diff hn lam (η₁ + 1) (η₂ + 1) k, ← hshift_sum]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    have h1_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hadd_val :
        (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ).val = (2 * (t₀.val + k) + 1) % (2 * L₀) := by
      rw [ZMod.val_add, h1_val, hτ_val]; congr 1; ring
    have hnot_ev1 : ¬ Even (2 * t₀.val + 1) := Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩
    have hval_add : (t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val = (t₀.val + 2 ^ (n - 1)) % L₀ := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [familyWUSeq_def, familyWUSeq_def, h1_val, hadd_val]
    simp only [hnot_ev1, hodd_pair (t₀.val + k), ↓reduceIte]
    rw [show (2 * t₀.val + 1) / 2 = t₀.val by omega, hmod_odd, hval_add]
    dsimp only [n]
    rw [halfStepSeq_mod hn lam (η₁ + 1) (t₀.val + 2 ^ (e * (2 * l) - 1)),
      ← halfStepSeq_mod hn lam (η₂ + 1) ((t₀.val + k) % L₀ + 2 ^ (e * (2 * l) - 1)),
      ← halfStepSeq_mod hn lam (η₂ + 1) ((t₀.val + 2 ^ (e * (2 * l) - 1)) % L₀ + k)]
    congr 3; dsimp only [L₀, n]; simp only [Nat.mod_add_mod]; congr 1; ring

lemma corr_familyW_even_formulas {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (hn : 1 ≤ e * (2 * l)) (lam η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hev : Even τ.val) :
    let δ := (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ (τ.val / 2)
    let w := varsigma e l lam η₁ η₂ δ
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ =
        w + starRingEnd ℂ w - 2 ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ =
        w + starRingEnd ℂ w - 2 ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ =
        -w + starRingEnd ℂ w := by
  intro δ w
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hev
  have hk2 : 2 * k < 2 * L₀ := by have := ZMod.val_lt τ; dsimp only [L₀, n] at *; omega
  have hτ_eq : τ = ((2 * k : ℕ) : ZMod (2 * L₀)) := by
    apply ZMod.val_injective (2 * L₀); rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk2, hk]
  have hτ_div : τ.val / 2 = k := by omega
  obtain ⟨hu1, hu2⟩ := corr_even_part_u hn lam η₁ η₂ hk2
  have hu1' : (∑ t₀ : ZMod L₀, omegaPow (familyWUSeq e l lam η₁ ((2 * t₀.val : ℕ)) -
      familyWUSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ))) = w - 1 := by
    dsimp only [w, δ]; rw [hτ_div, hτ_eq]; exact hu1
  have hu2' : (∑ t₀ : ZMod L₀, omegaPow (familyWUSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) -
      familyWUSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ))) =
      starRingEnd ℂ w - 1 := by
    dsimp only [w, δ]; rw [hτ_div, hτ_eq]; exact hu2
  have hv_even1 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₁ ((2 * t₀.val : ℕ)) = familyWUSeq e l lam η₁ ((2 * t₀.val : ℕ)) + 2 :=
    fun t₀ ↦ by
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    rw [familyWVSeq_def, familyWUSeq_def, h1_val]
    simp only [even_two_mul, ↓reduceIte]
  have hv_even2 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ) =
        familyWUSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ) + 2 := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have h2_val : Even ((((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ).val) := by
      rw [ZMod.val_add, h1_val, hk, show 2 * t₀.val + 2 * k = 2 * (t₀.val + k) by ring]
      exact Even.mod_even (even_two_mul _) (even_two_mul _)
    rw [familyWVSeq_def, familyWUSeq_def]
    simp only [h2_val, ↓reduceIte]
  have hv_odd1 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) =
        familyWUSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) := fun t₀ ↦ by
    have h3_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hnot_ev : ¬ Even (2 * t₀.val + 1) := Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩
    rw [familyWVSeq_def, familyWUSeq_def, h3_val]
    simp only [hnot_ev, ↓reduceIte]
  have hv_odd2 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ) =
        familyWUSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ) := fun t₀ ↦ by
    have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    have h3_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hnot : ¬ Even ((((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ).val) := by
      rw [ZMod.val_add, h3_val, hk, Nat.not_even_iff_odd]
      have h1 : 2 * t₀.val + 1 + 2 * k = 2 * L₀ * ((t₀.val + k) / L₀) +
          (2 * ((t₀.val + k) % L₀) + 1) := by
        have := Nat.div_add_mod (t₀.val + k) L₀; linarith
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t₀.val + k) hL₀_pos; omega)]
      exact ⟨(t₀.val + k) % L₀, rfl⟩
    rw [familyWVSeq_def, familyWUSeq_def]
    simp only [hnot, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀), hu1', hu2']; ring
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀)]
    simp_rw [hv_even1, hv_even2, add_sub_add_right_eq_sub, hv_odd1, hv_odd2, hu1', hu2']; ring
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀)]
    simp_rw [hv_even2, hv_odd2, show ∀ a b : ZMod 4, a - (b + 2) = (a - b) + 2 from fun a b ↦ by
      rw [sub_eq_add_neg, neg_add, show -(2 : ZMod 4) = 2 by decide]; ring,
      omegaPow_add, omegaPow_two, mul_neg_one, Finset.sum_neg_distrib, hu1', hu2']; ring

lemma corr_familyW_odd_formulas {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (hn : 1 ≤ e * (2 * l)) (lam η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hodd_τ : ¬ Even τ.val) :
    let δ := (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^
      (τ.val / 2 + 2 ^ (e * (2 * l) - 1))
    let w := varsigma e l lam η₁ (η₂ + 1) δ
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ =
        w + starRingEnd ℂ w - 2 ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ =
        -(w + starRingEnd ℂ w) + 2 ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ =
        w - starRingEnd ℂ w := by
  intro δ w
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd_τ
  have hτ_div : τ.val / 2 = k := by omega
  let d := k + 2 ^ (n - 1)
  have heven_sum :
      (∑ t₀ : ZMod L₀,
        omegaPow (halfStepSeq e l lam η₁ t₀.val - halfStepSeq e l lam (η₂ + 1) (t₀.val + d))) =
        w - 1 := by
    rw [sum_zmod_halfStep_diff hn lam η₁ (η₂ + 1) d]; dsimp only [w, δ, d]; rw [hτ_div]
  have hpow_half_id : 2 ^ (n - 1) + 2 ^ (n - 1) = L₀ + 1 := by
    have h2 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hn]
    have hpos1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    dsimp only [L₀]; omega
  have hodd_sum :
      (∑ t₀ : ZMod L₀,
        omegaPow (halfStepSeq e l lam (η₁ + 1) (t₀.val + 2 ^ (n - 1)) -
          halfStepSeq e l lam η₂ (t₀.val + k + 1))) =
        starRingEnd ℂ w - 1 := by
    have hshift_sum :
        (∑ t₀ : ZMod L₀,
          omegaPow (halfStepSeq e l lam (η₁ + 1) (t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val -
            halfStepSeq e l lam η₂ ((t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val + d))) =
        ∑ u : ZMod L₀,
          omegaPow (halfStepSeq e l lam (η₁ + 1) u.val - halfStepSeq e l lam η₂ (u.val + d)) :=
      Equiv.sum_comp (Equiv.addRight ((2 ^ (n - 1) : ℕ) : ZMod L₀))
        (fun u : ZMod L₀ ↦ omegaPow (halfStepSeq e l lam (η₁ + 1) u.val -
          halfStepSeq e l lam η₂ (u.val + d)))
    rw [← show varsigma e l lam (η₁ + 1) η₂ ((modTwo n (teichmullerGen n)) ^ d) =
        starRingEnd ℂ w by rw [varsigma_add_one_left]; dsimp only [w, δ, d]; rw [hτ_div],
      ← sum_zmod_halfStep_diff hn lam (η₁ + 1) η₂ d, ← hshift_sum]
    refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
    have hval_add : (t₀ + ((2 ^ (n - 1) : ℕ) : ZMod L₀)).val = (t₀.val + 2 ^ (n - 1)) % L₀ := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [hval_add, halfStepSeq_mod hn lam (η₁ + 1) (t₀.val + 2 ^ (n - 1)),
      ← halfStepSeq_mod hn lam η₂ ((t₀.val + 2 ^ (n - 1)) % L₀ + d),
      ← halfStepSeq_mod hn lam η₂ (t₀.val + k + 1)]
    congr 3
    have hmod_step : ((t₀.val + 2 ^ (n - 1)) % L₀ + d) % L₀ = (t₀.val + k + 1 + L₀) % L₀ := by
      dsimp only [d]; rw [Nat.mod_add_mod]; congr 1; omega
    rw [hmod_step, Nat.add_mod_right]
  have hodd_pair : ∀ m : ℕ, ¬ Even ((2 * m + 1) % (2 * L₀)) := fun m ↦ by
    rw [Nat.not_even_iff_odd]
    have h1 : 2 * m + 1 = 2 * L₀ * (m / L₀) + (2 * (m % L₀) + 1) := by
      have := Nat.div_add_mod m L₀; linarith
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hL₀_pos; omega)]
    exact ⟨m % L₀, rfl⟩
  have hmod_odd : ∀ m : ℕ, ((2 * m + 1) % (2 * L₀)) / 2 = m % L₀ := fun m ↦ by
    have h1 : 2 * m + 1 = 2 * L₀ * (m / L₀) + (2 * (m % L₀) + 1) := by
      have := Nat.div_add_mod m L₀; linarith
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hL₀_pos; omega)]; omega
  have hu_even : ∀ t₀ : ZMod L₀,
      familyWUSeq e l lam η₁ ((2 * t₀.val : ℕ)) -
        familyWUSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ) =
      halfStepSeq e l lam η₁ t₀.val - halfStepSeq e l lam (η₂ + 1) (t₀.val + d) := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hadd_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ).val =
        (2 * (t₀.val + k) + 1) % (2 * L₀) := by rw [ZMod.val_add, h1_val, hk]; congr 1; ring
    have h2rew : halfStepSeq e l lam (η₂ + 1) (((2 * (t₀.val + k) + 1) % (2 * L₀)) / 2 +
        2 ^ (n - 1)) = halfStepSeq e l lam (η₂ + 1) (t₀.val + d) := by
      rw [hmod_odd, ← halfStepSeq_mod hn lam (η₂ + 1) ((t₀.val + k) % L₀ + 2 ^ (n - 1)),
        ← halfStepSeq_mod hn lam (η₂ + 1) (t₀.val + d)]
      dsimp only [d]; rw [Nat.mod_add_mod, add_assoc]
    rw [familyWUSeq_def, familyWUSeq_def, h1_val, hadd_val]
    simp only [even_two_mul, hodd_pair (t₀.val + k), ↓reduceIte,
      show (2 * t₀.val) / 2 = t₀.val by omega]
    dsimp only [n] at h2rew; rw [h2rew]
  have hu_odd : ∀ t₀ : ZMod L₀,
      familyWUSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) -
        familyWUSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ) =
      halfStepSeq e l lam (η₁ + 1) (t₀.val + 2 ^ (n - 1)) -
        halfStepSeq e l lam η₂ (t₀.val + k + 1) := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hadd_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ).val =
        (2 * (t₀.val + k + 1)) % (2 * L₀) := by rw [ZMod.val_add, h1_val, hk]; congr 1; ring
    have hnot_ev : ¬ Even (2 * t₀.val + 1) := Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩
    have hev_add : Even ((2 * (t₀.val + k + 1)) % (2 * L₀)) :=
      Even.mod_even (even_two_mul _) (even_two_mul _)
    have h2rew : halfStepSeq e l lam η₂ (((2 * (t₀.val + k + 1)) % (2 * L₀)) / 2) =
        halfStepSeq e l lam η₂ (t₀.val + k + 1) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide),
        halfStepSeq_mod hn lam η₂ (t₀.val + k + 1)]
    rw [familyWUSeq_def, familyWUSeq_def, h1_val, hadd_val]
    simp only [hnot_ev, hev_add, ↓reduceIte, show (2 * t₀.val + 1) / 2 = t₀.val by omega, h2rew]
    rfl
  have hv_even1 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₁ ((2 * t₀.val : ℕ)) = familyWUSeq e l lam η₁ ((2 * t₀.val : ℕ)) + 2 :=
    fun t₀ ↦ by
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    rw [familyWVSeq_def, familyWUSeq_def, h1_val]
    simp only [even_two_mul, ↓reduceIte]
  have hv_even2 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ) =
        familyWUSeq e l lam η₂ (((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ) := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hnot : ¬ Even ((((2 * t₀.val : ℕ) : ZMod (2 * L₀)) + τ).val) := by
      rw [ZMod.val_add, h1_val, hk, show 2 * t₀.val + (2 * k + 1) = 2 * (t₀.val + k) + 1 by ring]
      exact hodd_pair (t₀.val + k)
    rw [familyWVSeq_def, familyWUSeq_def]
    simp only [hnot, ↓reduceIte]
  have hv_odd1 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) =
        familyWUSeq e l lam η₁ ((2 * t₀.val + 1 : ℕ)) := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hnot : ¬ Even (2 * t₀.val + 1) := Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩
    rw [familyWVSeq_def, familyWUSeq_def, h1_val]
    simp only [hnot, ↓reduceIte]
  have hv_odd2 : ∀ t₀ : ZMod L₀,
      familyWVSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ) =
        familyWUSeq e l lam η₂ (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ) + 2 := fun t₀ ↦ by
    have h1_val : (((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀))).val = 2 * t₀.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt t₀; omega)]
    have hev2 : Even ((((2 * t₀.val + 1 : ℕ) : ZMod (2 * L₀)) + τ).val) := by
      rw [ZMod.val_add, h1_val, hk, show 2 * t₀.val + 1 + (2 * k + 1) =
        2 * (t₀.val + k + 1) by ring]
      exact Even.mod_even (even_two_mul _) (even_two_mul _)
    rw [familyWVSeq_def, familyWUSeq_def]
    simp only [hev2, ↓reduceIte]
  have hneg2l : ∀ a b : ZMod 4, (a + 2) - b = (a - b) + 2 := fun _ _ ↦ by ring
  have hneg2r : ∀ a b : ZMod 4, a - (b + 2) = (a - b) + 2 := fun a b ↦ by
    rw [sub_eq_add_neg, neg_add, show -(2 : ZMod 4) = 2 by decide]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀)]
    simp_rw [hu_even, hu_odd, heven_sum, hodd_sum]; ring
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀)]
    simp_rw [hv_even1, hv_even2, hv_odd1, hv_odd2, hneg2l, hneg2r, hu_even, hu_odd, omegaPow_add,
      omegaPow_two, mul_neg_one, Finset.sum_neg_distrib, heven_sum, hodd_sum]; ring
  · rw [quadriphaseCorr_def, sum_zmod_double_split (L₀ := L₀)]
    simp_rw [hv_even2, hv_odd2, hneg2r, hu_even, hu_odd, omegaPow_add, omegaPow_two, mul_neg_one,
      Finset.sum_neg_distrib, heven_sum, hodd_sum]; ring

private lemma varsigma_spectrum_w_add_star {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (γ₁ γ₂ : GF2 (e * (2 * l))) {δ : GF2 (e * (2 * l))} (hδ1 : δ ≠ 1) :
    let w := varsigma e l lam γ₁ γ₂ δ
    w + starRingEnd ℂ w ∈
      ({0, (2 : ℂ) ^ (e * l + 1), -(2 : ℂ) ^ (e * l + 1),
        (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
        -(2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ) ∧
    w - starRingEnd ℂ w ∈
      ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
        (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega,
        -(2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega} : Set ℂ) := by
  have hspec := varsigma_mem_spectrum he hl hlam hlam0 hlam1 γ₁ γ₂ hδ1
  dsimp only
  set w := varsigma e l lam γ₁ γ₂ δ
  have hre_div : (e * (2 * l) + e) / 2 = (e + e * l * 2) / 2 := by ring_nf
  have hstar_nat : ∀ k : ℕ, starRingEnd ℂ ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := fun k ↦ by
    simp only [map_pow, map_ofNat]
  split_ifs at hspec with heven_e <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hspec
  · rcases hspec with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp only [map_zero, map_neg, map_mul, hstar_nat, star_omega, add_zero, sub_self, pow_succ]
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl (by ring)), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by ring))), Or.inl rfl⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inl (by ring))⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inr (Or.inl (by ring)))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by ring)))), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
        (by rw [hre_div]; ring_nf))))), Or.inl rfl⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inr (Or.inr (Or.inl (by ring))))⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
        (by rw [hre_div]; ring_nf)))))⟩
  · rcases hspec with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp only [map_zero, map_neg, map_mul, map_add, map_sub, map_one, hstar_nat, star_omega,
        add_zero, sub_self, pow_succ]
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl (by ring)), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by ring))), Or.inl rfl⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inl (by ring))⟩
    · exact ⟨Or.inl (by ring), Or.inr (Or.inr (Or.inl (by ring)))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by ring)))),
        Or.inr (Or.inr (Or.inr (Or.inl (by ring))))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by ring)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (by rw [hre_div]; ring_nf)))))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
        (by rw [hre_div]; ring_nf))))),
        Or.inr (Or.inr (Or.inr (Or.inl (by ring))))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
        (by rw [hre_div]; ring_nf))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (by rw [hre_div]; ring_nf)))))⟩

end Helpers

/-- **Theorem 4 (1)**: at half-period shift `τ = 2 ^ n - 1`,
`R_{u_i, u_j}(2^n - 1) = -2`, `R_{v_i, v_j}(2^n - 1) = 2`, and `R_{u_i, v_j}(2^n - 1) = 0`. -/
theorem familyW_corr_halfPeriod {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 1 ≤ e) (hl : 1 ≤ l) (lam : GF2 (e * (2 * l)))
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G)
    {η₁ η₂ : GF2 (e * (2 * l))} (hη₁ : η₁ ∈ G) (hη₂ : η₂ ∈ G) :
    let τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1)) := ((2 ^ (e * (2 * l)) - 1 : ℕ) : _)
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ = -2 ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ = 2 ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ = 0 := by
  intro τ
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hτ_val : τ.val = L₀ := by
    dsimp only [τ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : L₀ < 2 * L₀)]
  have hodd_τ : ¬ Even τ.val := by
    rw [hτ_val]; exact Nat.not_even_iff_odd.mpr (odd_two_pow_sub_one hn)
  have hdiv : τ.val / 2 + 2 ^ (n - 1) = L₀ := by
    rw [hτ_val]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    dsimp only [L₀]; omega
  have hδ : (modTwo n (teichmullerGen n)) ^ (τ.val / 2 + 2 ^ (n - 1)) = 1 := by
    rw [hdiv]
    simpa only [map_pow, map_one] using congrArg (modTwo n) (teichmullerGen_pow_period hn)
  have hw0 :
      varsigma e l lam η₁ (η₂ + 1)
        ((modTwo n (teichmullerGen n)) ^ (τ.val / 2 + 2 ^ (n - 1))) = 0 := by
    rw [hδ]
    exact varsigma_one_eq_zero hn lam (hG.2 η₁ hη₁ η₂ hη₂)
  obtain ⟨hu, hv, huv⟩ := corr_familyW_odd_formulas hn lam η₁ η₂ hodd_τ
  rw [hw0, map_zero] at hu hv huv
  exact ⟨by rw [hu]; ring, by rw [hv]; ring, by rw [huv]; ring⟩

/-- **Theorem 4 (2)**: at shift `τ = 0`, `R_{u_i, v_j}(0) = 0`, and
`R_{u_i, u_j}(0) = R_{v_i, v_j}(0) = 2 * (2 ^ n - 1)` if `η_i = η_j` and `-2` if `η_i ≠ η_j`. -/
theorem familyW_corr_zero {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 1 ≤ e) (hl : 1 ≤ l) (lam : GF2 (e * (2 * l)))
    (η₁ η₂ : GF2 (e * (2 * l))) :
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) 0 =
        (if η₁ = η₂ then 2 * ((2 : ℂ) ^ (e * (2 * l)) - 1) else -2) ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) 0 =
        (if η₁ = η₂ then 2 * ((2 : ℂ) ^ (e * (2 * l)) - 1) else -2) ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) 0 = 0 := by
  have hn : 1 ≤ e * (2 * l) := by nlinarith
  have hev0 : Even ((0 : ZMod (2 * (2 ^ (e * (2 * l)) - 1))).val) := by simp
  obtain ⟨hu, hv, huv⟩ := corr_familyW_even_formulas hn lam η₁ η₂ hev0
  have hδ : (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^
      ((0 : ZMod (2 * (2 ^ (e * (2 * l)) - 1))).val / 2) = 1 := by
    simp
  rw [hδ] at hu hv huv
  by_cases hη : η₁ = η₂
  · subst hη
    have hw : varsigma e l lam η₁ η₁ 1 = (2 : ℂ) ^ (e * (2 * l)) := varsigma_one_self hn lam η₁
    rw [hw, map_pow, map_ofNat] at hu hv huv
    simp only [↓reduceIte]
    exact ⟨by rw [hu]; ring, by rw [hv]; ring, by rw [huv]; ring⟩
  · have hw : varsigma e l lam η₁ η₂ 1 = 0 := varsigma_one_eq_zero hn lam hη
    rw [hw, map_zero] at hu hv huv
    simp only [hη, ↓reduceIte]
    exact ⟨by rw [hu]; ring, by rw [hv]; ring, by rw [huv]; ring⟩

/-- **Theorem 4 (3)**: for odd shift `τ` (`¬ Even τ.val`) with `τ ≠ 2 ^ n - 1`:
- `R_{u_i, u_j}(τ) ∈ {-2, -2 ± 2^{n/2 + 1}, -2 ± 2^{(n+e)/2 + 1}}`,
- `R_{v_i, v_j}(τ) ∈ {2, 2 ± 2^{n/2 + 1}, 2 ± 2^{(n+e)/2 + 1}}`,
- `R_{u_i, v_j}(τ) ∈ {0, ± 2^{n/2 + 1} ω, ± 2^{(n+e)/2 + 1} ω}`. -/
theorem familyW_corr_oddShift_mem {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hodd_τ : ¬ Even τ.val)
    (hτ_ne : τ ≠ ((2 ^ (e * (2 * l)) - 1 : ℕ) : _)) :
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
          -2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ) ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({2, 2 + (2 : ℂ) ^ (e * l + 1), 2 - (2 : ℂ) ^ (e * l + 1),
          2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
          2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ) ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega,
          -(2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega} : Set ℂ) := by
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let d := τ.val / 2 + 2 ^ (n - 1)
  have hd_pos : 0 < d := by dsimp only [d]; have : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _; omega
  have hd_lt : d < 2 * L₀ := by
    have h1 : τ.val < 2 * L₀ := ZMod.val_lt τ
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    dsimp only [d, L₀]; omega
  have hd_ne : d ≠ L₀ := by
    intro hd_eq
    apply hτ_ne
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd_τ
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hval : τ.val = L₀ := by dsimp only [d, L₀] at hd_eq ⊢; omega
    apply ZMod.val_injective (2 * L₀)
    rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : L₀ < 2 * L₀)]
  let δ := (modTwo n (teichmullerGen n)) ^ d
  have hδ1 : δ ≠ 1 := by
    rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · exact modTwo_teichmullerGen_pow_ne_one hn hd_pos hlt
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow_eq : δ = (modTwo n (teichmullerGen n)) ^ (r + 1) := by
        dsimp only [δ]
        rw [hr, add_assoc, pow_add]
        have hper : (modTwo n (teichmullerGen n)) ^ L₀ = 1 := by
          simpa only [map_pow, map_one] using congrArg (modTwo n) (teichmullerGen_pow_period hn)
        rw [hper, one_mul]
      rw [hpow_eq]
      exact modTwo_teichmullerGen_pow_ne_one hn (by omega) (by omega)
  obtain ⟨hu, hv, huv⟩ := corr_familyW_odd_formulas hn lam η₁ η₂ hodd_τ
  obtain ⟨hsum, hdiff⟩ := varsigma_spectrum_w_add_star he hl hlam hlam0 hlam1 η₁ (η₂ + 1) hδ1
  dsimp only [d, δ] at hu hv huv hsum hdiff
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum ⊢
    rcases hsum with h | h | h | h | h <;> rw [h]
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; ring
  · rw [hv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum ⊢
    rcases hsum with h | h | h | h | h <;> rw [h]
    · left; ring
    · right; right; left; ring
    · right; left; ring
    · right; right; right; right; ring
    · right; right; right; left; ring
  · rw [huv]; exact hdiff

/-- **Theorem 4 (4)**: for even shift `τ` (`Even τ.val`) with `τ ≠ 0`:
- `R_{u_i, u_j}(τ) ∈ {-2, -2 ± 2^{n/2 + 1}, -2 ± 2^{(n+e)/2 + 1}}`,
- `R_{v_i, v_j}(τ) ∈ {-2, -2 ± 2^{n/2 + 1}, -2 ± 2^{(n+e)/2 + 1}}`,
- `R_{u_i, v_j}(τ) ∈ {0, ± 2^{n/2 + 1} ω, ± 2^{(n+e)/2 + 1} ω}`. -/
theorem familyW_corr_evenShift_mem {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hev_τ : Even τ.val) (hτ0 : τ ≠ 0) :
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
          -2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ) ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
          -2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ) ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
          (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega,
          -(2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega} : Set ℂ) := by
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hL₀_pos : 0 < L₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let d := τ.val / 2
  have hd_pos : 0 < d := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hev_τ
    have hval_ne : τ.val ≠ 0 := fun hz ↦ hτ0 ((ZMod.val_eq_zero τ).mp hz)
    dsimp only [d]; omega
  have hd_lt : d < L₀ := Nat.div_lt_of_lt_mul (ZMod.val_lt τ)
  let δ := (modTwo n (teichmullerGen n)) ^ d
  have hδ1 : δ ≠ 1 := modTwo_teichmullerGen_pow_ne_one hn hd_pos hd_lt
  obtain ⟨hu, hv, huv⟩ := corr_familyW_even_formulas hn lam η₁ η₂ hev_τ
  obtain ⟨hsum, hdiff⟩ := varsigma_spectrum_w_add_star he hl hlam hlam0 hlam1 η₁ η₂ hδ1
  dsimp only [d, δ] at hu hv huv hsum hdiff
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum ⊢
    rcases hsum with h | h | h | h | h <;> rw [h]
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; ring
  · rw [hv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum ⊢
    rcases hsum with h | h | h | h | h <;> rw [h]
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; ring
  · rw [huv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff ⊢
    rcases hdiff with h | h | h | h | h
    · left; linear_combination -h
    · right; right; left; linear_combination -h
    · right; left; linear_combination -h
    · right; right; right; right; linear_combination -h
    · right; right; right; left; linear_combination -h

private lemma two_rpow_half_add_one_eq_natPow {e l : ℕ} (heven : Even e) :
    (↑((2 : ℝ) ^ ((((e * (2 * l) : ℕ) : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ) =
      (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) * (2 * l) + (k + k) = 2 * ((k + k) * l + k) := by ring
  have hnat : ((k + k) * (2 * l) + (k + k)) / 2 + 1 = (k + k) * l + k + 1 := by
    rw [hdiv, Nat.mul_div_cancel_left _ (by decide)]
  have hexp : ((((k + k) * (2 * l) : ℕ) : ℝ) + ((k + k : ℕ) : ℝ)) / 2 + 1 =
      (((k + k) * l + k + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hnat, hexp, Real.rpow_natCast]
  push_cast
  rfl

/-- **Theorem 4 (3) (even `e`)**: specialization of `familyW_corr_oddShift_mem` under `Even e`,
using the exact real-exponent threshold `2 ^ ((n + e) / 2 + 1)` (`main.tex:524–529`). -/
theorem familyW_corr_oddShift_mem_of_even {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l) (heven : Even e)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hodd_τ : ¬ Even τ.val)
    (hτ_ne : τ ≠ ((2 ^ (e * (2 * l)) - 1 : ℕ) : _)) :
    let halfPow : ℂ := (↑((2 : ℝ) ^ ((((e * (2 * l) : ℕ) : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ)
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + halfPow, -2 - halfPow} : Set ℂ) ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({2, 2 + (2 : ℂ) ^ (e * l + 1), 2 - (2 : ℂ) ^ (e * l + 1),
          2 + halfPow, 2 - halfPow} : Set ℂ) ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
          halfPow * omega, -halfPow * omega} : Set ℂ) := by
  dsimp only
  rw [two_rpow_half_add_one_eq_natPow heven]
  exact familyW_corr_oddShift_mem he hl hlam hlam0 hlam1 η₁ η₂ hodd_τ hτ_ne

/-- **Theorem 4 (4) (even `e`)**: specialization of `familyW_corr_evenShift_mem` under `Even e`,
using the exact real-exponent threshold `2 ^ ((n + e) / 2 + 1)` (`main.tex:535–540`). -/
theorem familyW_corr_evenShift_mem_of_even {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l) (heven : Even e)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (η₁ η₂ : GF2 (e * (2 * l)))
    {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))} (hev_τ : Even τ.val) (hτ0 : τ ≠ 0) :
    let halfPow : ℂ := (↑((2 : ℝ) ^ ((((e * (2 * l) : ℕ) : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ)
    quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + halfPow, -2 - halfPow} : Set ℂ) ∧
      quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
          -2 + halfPow, -2 - halfPow} : Set ℂ) ∧
      quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂) τ ∈
        ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
          halfPow * omega, -halfPow * omega} : Set ℂ) := by
  dsimp only
  rw [two_rpow_half_add_one_eq_natPow heven]
  exact familyW_corr_evenShift_mem he hl hlam hlam0 hlam1 η₁ η₂ hev_τ hτ0

private lemma corr_eq_period_of_shift {L : ℕ} [NeZero L] {a b : QuadriphaseSeq L} {τ : ZMod L}
    (hshift : ∀ t, a t = b (t + τ)) : quadriphaseCorr a b τ = (L : ℂ) := by
  simp [quadriphaseCorr_def, hshift, ZMod.card]

private lemma familyW_corr_re_ne_period {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {z : ℂ} (hz : z ∈ ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
      -2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
      -2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
      2, 2 + (2 : ℂ) ^ (e * l + 1), 2 - (2 : ℂ) ^ (e * l + 1),
      2 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1),
      2 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1)} : Set ℂ)) :
    z.re ≠ ((2 * (2 ^ (e * (2 * l)) - 1) : ℕ) : ℝ) := by
  let n := e * (2 * l)
  have hn4 : 4 ≤ n := by dsimp only [n]; nlinarith
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn4
    exact_mod_cast (by norm_num at h; exact h : (16 : ℕ) ≤ 2 ^ n)
  have hk1 : e * l + 1 ≤ n := by dsimp only [n]; nlinarith
  have hk2 : (n + e) / 2 + 1 ≤ n := by
    have : n + e + 2 ≤ 2 * n := by dsimp only [n]; nlinarith
    omega
  have hpow1 : (2 : ℝ) ^ (e * l + 1) ≤ (2 : ℝ) ^ n := by
    have h : 2 ^ (e * l + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk1
    exact_mod_cast h
  have hpow2 : (2 : ℝ) ^ ((n + e) / 2 + 1) ≤ (2 : ℝ) ^ n := by
    have h : 2 ^ ((n + e) / 2 + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk2
    exact_mod_cast h
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (e * l + 1) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((n + e) / 2 + 1) := by positivity
  have hL : ((2 * (2 ^ n - 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n - 2 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast; ring
  have hre2 : ∀ k : ℕ, ((2 : ℂ) ^ k).re = (2 : ℝ) ^ k := fun k ↦ by norm_cast
  rw [hL]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re,
      show (2 : ℂ).re = 2 by norm_num, hre2] <;>
    linarith

private lemma familyW_imag_re_ne_period {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {z : ℂ} (hz : z ∈ ({0, (2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
      (2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega,
      -(2 : ℂ) ^ ((e * (2 * l) + e) / 2 + 1) * omega} : Set ℂ)) :
    z.re ≠ ((2 * (2 ^ (e * (2 * l)) - 1) : ℕ) : ℝ) := by
  have hn4 : 4 ≤ e * (2 * l) := by nlinarith
  have h16 : (16 : ℕ) ≤ 2 ^ (e * (2 * l)) := by
    have h : 2 ^ 4 ≤ 2 ^ (e * (2 * l)) := Nat.pow_le_pow_right (by decide : 0 < 2) hn4
    norm_num at h; exact h
  have hre0 : z.re = 0 := by
    have hpow : ∀ k : ℕ, ((2 : ℂ) ^ k * omega).re = 0 := fun k ↦ by
      have hc : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_im, omega_re]; ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h <;> rw [h] <;> simp [hpow]
  rw [hre0]
  have hpos : (0 : ℕ) < 2 * (2 ^ (e * (2 * l)) - 1) := by omega
  exact_mod_cast hpos.ne

/-- All `2 ^ n` sequences in Family `𝒲` are cyclically distinct (`main.tex:488-490, 510-520`). -/
theorem familyW_cyclically_distinct {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G)
    {i j : G × Bool} {τ : ZMod (2 * (2 ^ (e * (2 * l)) - 1))}
    (hshift : ∀ t, familyW e l lam G i t = familyW e l lam G j (t + τ)) :
    i = j ∧ τ = 0 := by
  let n := e * (2 * l)
  have hre : (quadriphaseCorr (familyW e l lam G i) (familyW e l lam G j) τ).re =
      ((2 * (2 ^ n - 1) : ℕ) : ℝ) := by
    rw [corr_eq_period_of_shift hshift]; norm_cast
  have hnot_uv : ∀ (a b : G) (σ : ZMod (2 * (2 ^ n - 1))),
      (quadriphaseCorr (familyWUSeq e l lam a.1) (familyWVSeq e l lam b.1) σ).re ≠
        ((2 * (2 ^ n - 1) : ℕ) : ℝ) := by
    intro a b σ
    by_cases hσ_half : σ = ((2 ^ n - 1 : ℕ) : _)
    · rw [hσ_half, (familyW_corr_halfPeriod (by omega) hl lam hG a.2 b.2).2.2]
      exact familyW_imag_re_ne_period he hl (Or.inl rfl)
    · by_cases hσ0 : σ = 0
      · rw [hσ0, (familyW_corr_zero (by omega) hl lam a.1 b.1).2.2]
        exact familyW_imag_re_ne_period he hl (Or.inl rfl)
      · by_cases hev : Even σ.val
        · exact familyW_imag_re_ne_period he hl
            (familyW_corr_evenShift_mem he hl hlam hlam0 hlam1 a.1 b.1 hev hσ0).2.2
        · exact familyW_imag_re_ne_period he hl
            (familyW_corr_oddShift_mem he hl hlam hlam0 hlam1 a.1 b.1 hev hσ_half).2.2
  have hmem_re : ∀ {z : ℂ}, z ∈ ({-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
      -2 + (2 : ℂ) ^ ((n + e) / 2 + 1), -2 - (2 : ℂ) ^ ((n + e) / 2 + 1)} : Set ℂ) ∨
      z ∈ ({2, 2 + (2 : ℂ) ^ (e * l + 1), 2 - (2 : ℂ) ^ (e * l + 1),
      2 + (2 : ℂ) ^ ((n + e) / 2 + 1), 2 - (2 : ℂ) ^ ((n + e) / 2 + 1)} : Set ℂ) →
      z.re ≠ ((2 * (2 ^ n - 1) : ℕ) : ℝ) := fun {z} hz ↦ by
    refine familyW_corr_re_ne_period he hl ?_
    rcases hz with h | h <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    · rcases h with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) |
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases h with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  rcases i with ⟨η₁, b₁⟩; rcases j with ⟨η₂, b₂⟩
  cases b₁ <;> cases b₂
  · simp only [familyW_false] at hre
    by_cases hτ0 : τ = 0
    · subst hτ0
      rw [(familyW_corr_zero (by omega) hl lam η₁.1 η₂.1).1] at hre
      split_ifs at hre with hη
      · exact ⟨congrArg (·, false) (Subtype.ext hη), rfl⟩
      · exact absurd hre (hmem_re (Or.inl (Or.inl rfl)))
    · exfalso
      by_cases hτ_half : τ = ((2 ^ n - 1 : ℕ) : _)
      · rw [hτ_half, (familyW_corr_halfPeriod (by omega) hl lam hG η₁.2 η₂.2).1] at hre
        exact hmem_re (Or.inl (Or.inl rfl)) hre
      · by_cases hev : Even τ.val
        · exact hmem_re (Or.inl
            (familyW_corr_evenShift_mem he hl hlam hlam0 hlam1 η₁.1 η₂.1 hev hτ0).1) hre
        · exact hmem_re (Or.inl
            (familyW_corr_oddShift_mem he hl hlam hlam0 hlam1 η₁.1 η₂.1 hev hτ_half).1) hre
  · simp only [familyW_false, familyW_true] at hre
    exact absurd hre (hnot_uv η₁ η₂ τ)
  · exfalso
    have hshift' : ∀ t, familyW e l lam G (η₂, false) t =
        familyW e l lam G (η₁, true) (t + (-τ)) := fun t ↦ by
      rw [← sub_eq_add_neg]
      have ht := (hshift (t - τ)).symm
      rwa [sub_add_cancel] at ht
    have hre' : (quadriphaseCorr (familyWUSeq e l lam η₂.1)
        (familyWVSeq e l lam η₁.1) (-τ)).re = ((2 * (2 ^ n - 1) : ℕ) : ℝ) := by
      rw [← familyW_false, ← familyW_true, corr_eq_period_of_shift hshift']; norm_cast
    exact hnot_uv η₂ η₁ (-τ) hre'
  · simp only [familyW_true] at hre
    by_cases hτ0 : τ = 0
    · subst hτ0
      rw [(familyW_corr_zero (by omega) hl lam η₁.1 η₂.1).2.1] at hre
      split_ifs at hre with hη
      · exact ⟨congrArg (·, true) (Subtype.ext hη), rfl⟩
      · exact absurd hre (hmem_re (Or.inl (Or.inl rfl)))
    · exfalso
      by_cases hτ_half : τ = ((2 ^ n - 1 : ℕ) : _)
      · rw [hτ_half, (familyW_corr_halfPeriod (by omega) hl lam hG η₁.2 η₂.2).2.1] at hre
        exact hmem_re (Or.inr (Or.inl rfl)) hre
      · by_cases hev : Even τ.val
        · exact hmem_re (Or.inl
            (familyW_corr_evenShift_mem he hl hlam hlam0 hlam1 η₁.1 η₂.1 hev hτ0).2.1) hre
        · exact hmem_re (Or.inr
            (familyW_corr_oddShift_mem he hl hlam hlam0 hlam1 η₁.1 η₂.1 hev hτ_half).2.1) hre

/-- Injectivity of the family map `familyW e l lam G` (immediate from cyclic distinctness at
shift `0`). -/
theorem familyW_injective {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G) :
    Function.Injective (familyW e l lam G) := by
  intro i j hij
  exact (familyW_cyclically_distinct he hl hlam hlam0 hlam1 hG (τ := 0)
    (fun t ↦ by simpa only [add_zero] using congrFun hij t)).1

/-- The image of `familyW e l lam G` has cardinality `2 ^ (e * (2 * l))` (`main.tex:490`). -/
theorem card_range_familyW {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G)
    [DecidableEq (QuadriphaseSeq (2 * (2 ^ (e * (2 * l)) - 1)))] :
    (Finset.univ.image (familyW e l lam G)).card = 2 ^ (e * (2 * l)) := by
  rw [Finset.card_image_of_injective _ (familyW_injective he hl hlam hlam0 hlam1 hG),
    Finset.card_univ, card_familyW_index (by omega) hl hG]

end

end Papers.arxiv_1101_3398
