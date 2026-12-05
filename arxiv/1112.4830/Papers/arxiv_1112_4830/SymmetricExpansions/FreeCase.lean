module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.SymmetricExpansions.Coefficients
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Tactic.FinCases

/-!
# Symmetric Expansions III: Elementary Symmetric Polynomials and the $q = 0$ Free Case

Elementary symmetric polynomials $\chi_j(a)$ in $k$ variables (with canonical bridges to
`Multiset.esymm` and `MvPolynomial.esymm`), closed-form $q = 0$ reduction of
$\sigma_n^{(4)}(a_1, a_2, a_3, a_4 \mid 0)$ into bivariate, trivariate, and four-variable
Chebyshev-type complete homogeneous polynomials $S_m^{(k)}(\dots \mid 0)$, and the five-variable
$q = 0$ generating series evaluation in terms of $\chi_1$, $\chi_4$, and $\chi_5$ for
`arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.elemSym`, `Papers.arxiv_1112_4830.elemSym_eq_multiset_esymm`,
  `Papers.arxiv_1112_4830.elemSym_eq_mvPolynomial_esymm`,
  `Papers.arxiv_1112_4830.elemSym_zero`,
  `Papers.arxiv_1112_4830.elemSym_one`, `Papers.arxiv_1112_4830.elemSym_eq_zero_of_lt`,
  `Papers.arxiv_1112_4830.elemSym_self`, `Papers.arxiv_1112_4830.elemSym_comp_perm`.
* `Papers.arxiv_1112_4830.sigma4_zero_left`.
* `Papers.arxiv_1112_4830.summable_pow_mul_sigma4_zero_left`,
  `Papers.arxiv_1112_4830.five_var_zero_sum_eq_elemSym`.

## Source correspondence

Corresponds to Section 3.1 and Section 4 of `main.tex` (`arXiv:1112.4830v3`):

* Remark 11, Eq. (3.4) (lines 931--941) and Theorem 2 (lines 947--983 and 1345--1373):
  `elemSym`, `elemSym_comp_perm`, `sigma4_zero_left`, `summable_pow_mul_sigma4_zero_left`,
  `five_var_zero_sum_eq_elemSym`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 4: Elementary symmetric polynomials $\chi_j$ and $q = 0$ evaluations -/

section ElemSymAndFreeCase

/-- Elementary symmetric polynomial $\chi_j(a) = \sum_{|s| = j} \prod_{i \in s} a_i$ of degree
`j` in `k` variables `a : Fin k → R` over a commutative ring `R`. -/
def elemSym {R : Type*} [CommRing R] {k : ℕ} (j : ℕ) (a : Fin k → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ s, a i

/-- Explicit subset-sum unfolding of `elemSym`. -/
theorem elemSym_def {R : Type*} [CommRing R] {k : ℕ} (j : ℕ) (a : Fin k → R) :
    elemSym j a = ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ s, a i :=
  rfl

/-- Agreement of `elemSym` with Mathlib's `Multiset.esymm` on `(Finset.univ.val.map a)`. -/
theorem elemSym_eq_multiset_esymm {R : Type*} [CommRing R] {k : ℕ} (j : ℕ) (a : Fin k → R) :
    elemSym j a = ((Finset.univ : Finset (Fin k)).val.map a).esymm j :=
  (Finset.esymm_map_val a Finset.univ j).symm

/-- Agreement of `elemSym` with evaluation of Mathlib's `MvPolynomial.esymm`. -/
theorem elemSym_eq_mvPolynomial_esymm {R : Type*} [CommRing R] {k : ℕ} (j : ℕ) (a : Fin k → R) :
    elemSym j a = MvPolynomial.eval a (MvPolynomial.esymm (Fin k) R j) := by
  rw [elemSym_eq_multiset_esymm,
    ← MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin k) (R := R) j a]
  rfl

/-- Degree-zero elementary symmetric polynomial $\chi_0(a) = 1$. -/
@[simp, grind =]
theorem elemSym_zero {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) : elemSym 0 a = 1 := by
  rw [elemSym_def, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

/-- Degree-one elementary symmetric polynomial $\chi_1(a) = \sum_{i = 0}^{k - 1} a_i$. -/
theorem elemSym_one {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) :
    elemSym 1 a = ∑ i : Fin k, a i := by
  rw [elemSym_def, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- Vanishing $\chi_j(a) = 0$ when $j > k$. -/
theorem elemSym_eq_zero_of_lt {R : Type*} [CommRing R] {k j : ℕ} (h : k < j) (a : Fin k → R) :
    elemSym j a = 0 := by
  rw [elemSym_def, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

/-- Top-degree elementary symmetric polynomial $\chi_k(a) = \prod_{i = 0}^{k - 1} a_i$. -/
theorem elemSym_self {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) :
    elemSym k a = ∏ i : Fin k, a i := by
  have hp : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
    simpa only [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin k))
  rw [elemSym_def, hp, Finset.sum_singleton]

/-- Full $\mathfrak{S}_k$-permutation invariance of `elemSym`. -/
theorem elemSym_comp_perm {R : Type*} [CommRing R] {k : ℕ} (j : ℕ) (a : Fin k → R)
    (π : Equiv.Perm (Fin k)) :
    elemSym j (a ∘ π) = elemSym j a := by
  rw [elemSym_def, elemSym_def]
  refine Finset.sum_bij (fun s _ ↦ s.map π.toEmbedding)
    (fun s hs ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hs).2⟩)
    (fun s₁ _ s₂ _ h ↦ Finset.map_injective π.toEmbedding h)
    (fun t ht ↦
      ⟨t.map π.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp ht).2⟩,
        by ext x; simp⟩)
    (fun s _ ↦ (Finset.prod_map s π.toEmbedding a).symm)

private lemma qPochhammer_zero_right_succ {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    TauCeti.qPochhammer z 0 (m + 1) = 1 - z := by
  induction m with
  | zero =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ih, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero, mul_one]

private lemma qBinom_zero_of_le {R : Type*} [CommRing R] {n k : ℕ} (h : k ≤ n) :
    QAnalogue.qBinom (0 : R) n k = 1 := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_of_le_zero h with rfl
    simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add,
        ih (Nat.le_of_succ_le_succ h)]

private lemma sigma4_zero_inner_one {R : Type*} [CommRing R] (a b c d : R) :
    (∑ k ∈ Finset.range 2,
      QAnalogue.qBinom (0 : R) 1 k * TauCeti.qPochhammer (c * b) 0 k * a ^ k *
        TauCeti.qPochhammer (a * d) 0 (1 - k) * c ^ (1 - k)) =
      (1 - a * d) * c + (1 - c * b) * a := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_zero,
    qPochhammer_zero_right_succ, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self]
  ring

private lemma sigma4_zero_inner_add_two {R : Type*} [CommRing R] (a b c d : R) (r : ℕ) :
    (∑ k ∈ Finset.range (r + 3),
      QAnalogue.qBinom (0 : R) (r + 2) k * TauCeti.qPochhammer (c * b) 0 k * a ^ k *
        TauCeti.qPochhammer (a * d) 0 (r + 2 - k) * c ^ (r + 2 - k)) =
      (1 - a * d) * c ^ (r + 2) + (1 - c * b) * a ^ (r + 2) +
        (1 - b * c) * (1 - a * d) * a * c * symQPoly 0 ![a, c] r := by
  rw [show r + 3 = (r + 2) + 1 by omega, Finset.sum_range_succ' _ (r + 2),
    show r + 2 = (r + 1) + 1 by omega, Finset.sum_range_succ _ (r + 1)]
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_zero,
    qPochhammer_zero_right_succ, pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
  have hmid :
      (∑ m ∈ Finset.range (r + 1),
        QAnalogue.qBinom (0 : R) (r + 2) (m + 1) * (1 - c * b) * a ^ (m + 1) *
          TauCeti.qPochhammer (a * d) 0 (r + 2 - (m + 1)) * c ^ (r + 2 - (m + 1))) =
      (1 - b * c) * (1 - a * d) * a * c * symQPoly 0 ![a, c] r := by
    rw [symQPoly_two_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hm2 : m + 1 ≤ r + 2 := by omega
    rw [qBinom_zero_of_le hm2, qBinom_zero_of_le hmr,
      show r + 2 - (m + 1) = (r - m) + 1 by omega, qPochhammer_zero_right_succ,
      pow_succ a m, pow_succ c (r - m), mul_comm c b]
    ring
  rw [hmid]
  ring

private lemma sum_symQPoly_two_mul_pow_zero {R : Type*} [CommRing R] (b d u : R) (M : ℕ) :
    (∑ s ∈ Finset.range (M + 1), symQPoly 0 ![b, d] (M - s) * u ^ (s + 1)) =
      u * symQPoly 0 ![b, d, u] M := by
  have hinit : Fin.init ![b, d, u] = ![b, d] := by funext i; fin_cases i <;> rfl
  have hlast : (![b, d, u] : Fin 3 → R) (Fin.last 2) = u := rfl
  rw [symQPoly_succ_vars 0 ![b, d, u] M, hinit, hlast, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (M + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsM : s ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  rw [show M + 1 - 1 - s = M - s by omega, qBinom_zero_of_le hsM,
    Nat.sub_sub_self hsM, pow_succ' u (M - s)]
  ring

private lemma symQPoly_zero_perm_243 {R : Type*} [CommRing R] (b c d : R) (M : ℕ) :
    symQPoly 0 ![b, d, c] M = symQPoly 0 ![b, c, d] M := by
  have heq : (![b, d, c] : Fin 3 → R) = ![b, c, d] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  rw [heq, symQPoly_comp_perm]

private lemma symQPoly_zero_perm_241 {R : Type*} [CommRing R] (a b d : R) (M : ℕ) :
    symQPoly 0 ![b, d, a] M = symQPoly 0 ![a, b, d] M := by
  have h1 : symQPoly 0 ![b, d, a] M = symQPoly 0 ![b, a, d] M :=
    symQPoly_zero_perm_243 b a d M
  have heq : (![b, a, d] : Fin 3 → R) = ![a, b, d] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [h1, heq, symQPoly_comp_perm]

private lemma sum_symQPoly_two_mul_symQPoly_two_zero {R : Type*} [CommRing R] (a b c d : R)
    (L : ℕ) :
    (∑ r ∈ Finset.range (L + 1), symQPoly 0 ![b, d] (L - r) * symQPoly 0 ![a, c] r) =
      symQPoly 0 ![a, b, c, d] L := by
  have happ := symQPoly_append (0 : R) ![a, c] ![b, d] L
  have hvec : Fin.append ![a, c] ![b, d] = (![a, b, c, d] : Fin 4 → R) ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  rw [hvec, symQPoly_comp_perm] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrL : r ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [qBinom_zero_of_le hrL, one_mul, mul_comm]

private lemma mul_clear_denom {K : Type*} [Field K] {D : K} (hD : D ≠ 0)
    (x u₁ w₁ v₁ u₂ w₂ v₂ u₃ v₃ : K) :
    D * (x + u₁ / D * w₁ * v₁ + u₂ / D * w₂ * v₂ + u₃ / D * v₃) =
      D * x + u₁ * w₁ * v₁ + u₂ * w₂ * v₂ + u₃ * v₃ := by
  have h1 : D * (u₁ / D * w₁ * v₁) = u₁ * w₁ * v₁ := by
    rw [← mul_assoc D, ← mul_assoc D, mul_div_cancel₀ _ hD]
  have h2 : D * (u₂ / D * w₂ * v₂) = u₂ * w₂ * v₂ := by
    rw [← mul_assoc D, ← mul_assoc D, mul_div_cancel₀ _ hD]
  have h3 : D * (u₃ / D * v₃) = u₃ * v₃ := by
    rw [← mul_assoc D, mul_div_cancel₀ _ hD]
  linear_combination h1 + h2 + h3

/-- Closed-form $q = 0$ evaluation of $\sigma_n^{(4)}(a_1, a_2, a_3, a_4 \mid 0)$ over any field
`K` when $1 - a_1 a_2 a_3 a_4 \ne 0$, with $S_{-1} = S_{-2} = 0$ handled uniformly via
`extendZero`. -/
theorem sigma4_zero_left {K : Type*} [Field K] {a₁ a₂ a₃ a₄ : K}
    (h : 1 - a₁ * a₂ * a₃ * a₄ ≠ 0) (n : ℕ) :
    sigma4 0 a₁ a₂ a₃ a₄ n =
      symQPoly 0 ![a₂, a₄] n +
      (1 - a₂ * a₄) * (1 - a₁ * a₄) / (1 - a₁ * a₂ * a₃ * a₄) * a₃ *
        extendZero (symQPoly 0 ![a₂, a₃, a₄]) ((n : ℤ) - 1) +
      (1 - a₂ * a₄) * (1 - a₃ * a₂) / (1 - a₁ * a₂ * a₃ * a₄) * a₁ *
        extendZero (symQPoly 0 ![a₁, a₂, a₄]) ((n : ℤ) - 1) +
      (1 - a₂ * a₄) * (1 - a₂ * a₃) * (1 - a₁ * a₄) * a₁ * a₃ / (1 - a₁ * a₂ * a₃ * a₄) *
        extendZero (symQPoly 0 ![a₁, a₂, a₃, a₄]) ((n : ℤ) - 2) := by
  refine mul_left_cancel₀ h ?_
  rw [mul_clear_denom h]
  rcases n with _ | _ | L
  · simp [sigma4_def]
  · rw [sigma4_def, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
      sigma4_zero_inner_one]
    have hext1 : extendZero (symQPoly 0 ![a₂, a₃, a₄]) (((1 : ℕ) : ℤ) - 1) = 1 := by simp
    have hext2 : extendZero (symQPoly 0 ![a₁, a₂, a₄]) (((1 : ℕ) : ℤ) - 1) = 1 := by simp
    have hext3 : extendZero (symQPoly 0 ![a₁, a₂, a₃, a₄]) (((1 : ℕ) : ℤ) - 2) = 0 := by simp
    rw [hext1, hext2, hext3, qPochhammer_zero_right_succ, qPochhammer_zero_right_succ]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_zero,
      Nat.sub_zero, Nat.sub_self, symQPoly_zero_deg, div_one, one_mul, mul_one, pow_zero, mul_zero,
      add_zero]
    rw [mul_add]
    have hcancel :
        (1 - a₁ * a₂ * a₃ * a₄) *
          ((1 - a₂ * a₄) / (1 - a₁ * a₂ * a₃ * a₄) *
            ((1 - a₁ * a₄) * a₃ + (1 - a₃ * a₂) * a₁)) =
          (1 - a₂ * a₄) * ((1 - a₁ * a₄) * a₃ + (1 - a₃ * a₂) * a₁) := by
      rw [← mul_assoc, mul_div_cancel₀ _ h]
    rw [hcancel]
    ring
  · have hext1 :
        extendZero (symQPoly 0 ![a₂, a₃, a₄]) (((L + 2 : ℕ) : ℤ) - 1) =
          symQPoly 0 ![a₂, a₃, a₄] (L + 1) := by
      rw [show ((L + 2 : ℕ) : ℤ) - 1 = ((L + 1 : ℕ) : ℤ) by omega, extendZero_natCast]
    have hext2 :
        extendZero (symQPoly 0 ![a₁, a₂, a₄]) (((L + 2 : ℕ) : ℤ) - 1) =
          symQPoly 0 ![a₁, a₂, a₄] (L + 1) := by
      rw [show ((L + 2 : ℕ) : ℤ) - 1 = ((L + 1 : ℕ) : ℤ) by omega, extendZero_natCast]
    have hext3 :
        extendZero (symQPoly 0 ![a₁, a₂, a₃, a₄]) (((L + 2 : ℕ) : ℤ) - 2) =
          symQPoly 0 ![a₁, a₂, a₃, a₄] L := by
      rw [show ((L + 2 : ℕ) : ℤ) - 2 = (L : ℤ) by omega, extendZero_natCast]
    rw [hext1, hext2, hext3, sigma4_def, Finset.sum_range_succ' _ (L + 2), Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, div_one, one_mul, mul_one,
      Nat.sub_zero, pow_zero]
    rw [mul_add, Finset.mul_sum]
    have htail :
        (∑ s ∈ Finset.range (L + 2),
          (1 - a₁ * a₂ * a₃ * a₄) *
            (QAnalogue.qBinom (0 : K) (L + 2) (s + 1) *
              (TauCeti.qPochhammer (a₂ * a₄) 0 (s + 1) /
                TauCeti.qPochhammer (a₁ * a₂ * a₃ * a₄) 0 (s + 1)) *
              symQPoly 0 ![a₂, a₄] (L + 2 - (s + 1)) *
              ∑ k ∈ Finset.range (s + 2),
                QAnalogue.qBinom (0 : K) (s + 1) k * TauCeti.qPochhammer (a₃ * a₂) 0 k * a₁ ^ k *
                  TauCeti.qPochhammer (a₁ * a₄) 0 (s + 1 - k) * a₃ ^ (s + 1 - k))) =
        (1 - a₂ * a₄) * (1 - a₁ * a₄) * a₃ * symQPoly 0 ![a₂, a₃, a₄] (L + 1) +
          (1 - a₂ * a₄) * (1 - a₃ * a₂) * a₁ * symQPoly 0 ![a₁, a₂, a₄] (L + 1) +
          (1 - a₂ * a₄) * (1 - a₂ * a₃) * (1 - a₁ * a₄) * a₁ * a₃ *
            symQPoly 0 ![a₁, a₂, a₃, a₄] L := by
      have hsimp : ∀ s ∈ Finset.range (L + 2),
          (1 - a₁ * a₂ * a₃ * a₄) *
            (QAnalogue.qBinom (0 : K) (L + 2) (s + 1) *
              (TauCeti.qPochhammer (a₂ * a₄) 0 (s + 1) /
                TauCeti.qPochhammer (a₁ * a₂ * a₃ * a₄) 0 (s + 1)) *
              symQPoly 0 ![a₂, a₄] (L + 2 - (s + 1)) *
              ∑ k ∈ Finset.range (s + 2),
                QAnalogue.qBinom (0 : K) (s + 1) k * TauCeti.qPochhammer (a₃ * a₂) 0 k * a₁ ^ k *
                  TauCeti.qPochhammer (a₁ * a₄) 0 (s + 1 - k) * a₃ ^ (s + 1 - k)) =
          (1 - a₂ * a₄) * symQPoly 0 ![a₂, a₄] (L + 1 - s) *
            ∑ k ∈ Finset.range (s + 2),
              QAnalogue.qBinom (0 : K) (s + 1) k * TauCeti.qPochhammer (a₃ * a₂) 0 k * a₁ ^ k *
                TauCeti.qPochhammer (a₁ * a₄) 0 (s + 1 - k) * a₃ ^ (s + 1 - k) := by
        intro s hs
        have hsL : s + 1 ≤ L + 2 := by have := Finset.mem_range.mp hs; omega
        rw [qBinom_zero_of_le hsL, one_mul, qPochhammer_zero_right_succ,
          qPochhammer_zero_right_succ, show L + 2 - (s + 1) = L + 1 - s by omega,
          ← mul_assoc (1 - a₁ * a₂ * a₃ * a₄), ← mul_assoc (1 - a₁ * a₂ * a₃ * a₄),
          mul_div_cancel₀ _ h]
      rw [Finset.sum_congr rfl hsimp, show L + 2 = (L + 1) + 1 by omega,
        Finset.sum_range_succ' _ (L + 1)]
      simp only [Nat.sub_zero, Nat.zero_add, sigma4_zero_inner_one]
      have hrest :
          (∑ r ∈ Finset.range (L + 1),
            (1 - a₂ * a₄) * symQPoly 0 ![a₂, a₄] (L + 1 - (r + 1)) *
              ∑ k ∈ Finset.range (r + 3),
                QAnalogue.qBinom (0 : K) (r + 2) k * TauCeti.qPochhammer (a₃ * a₂) 0 k * a₁ ^ k *
                  TauCeti.qPochhammer (a₁ * a₄) 0 (r + 2 - k) * a₃ ^ (r + 2 - k)) =
          (∑ r ∈ Finset.range (L + 1),
              (1 - a₂ * a₄) * (1 - a₁ * a₄) *
                (symQPoly 0 ![a₂, a₄] (L - r) * a₃ ^ (r + 2))) +
            (∑ r ∈ Finset.range (L + 1),
              (1 - a₂ * a₄) * (1 - a₃ * a₂) *
                (symQPoly 0 ![a₂, a₄] (L - r) * a₁ ^ (r + 2))) +
            (1 - a₂ * a₄) * (1 - a₂ * a₃) * (1 - a₁ * a₄) * a₁ * a₃ *
              ∑ r ∈ Finset.range (L + 1),
                symQPoly 0 ![a₂, a₄] (L - r) * symQPoly 0 ![a₁, a₃] r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show L + 1 - (r + 1) = L - r by omega, sigma4_zero_inner_add_two a₁ a₂ a₃ a₄ r]
        ring
      rw [hrest, sum_symQPoly_two_mul_symQPoly_two_zero a₁ a₂ a₃ a₄ L]
      have hc_conv :
          (1 - a₂ * a₄) * symQPoly 0 ![a₂, a₄] (L + 1) * ((1 - a₁ * a₄) * a₃) +
            (∑ r ∈ Finset.range (L + 1),
              (1 - a₂ * a₄) * (1 - a₁ * a₄) *
                (symQPoly 0 ![a₂, a₄] (L - r) * a₃ ^ (r + 2))) =
          (1 - a₂ * a₄) * (1 - a₁ * a₄) * a₃ * symQPoly 0 ![a₂, a₃, a₄] (L + 1) := by
        rw [← symQPoly_zero_perm_243 a₂ a₃ a₄ (L + 1),
          mul_assoc ((1 - a₂ * a₄) * (1 - a₁ * a₄)) a₃,
          ← sum_symQPoly_two_mul_pow_zero a₂ a₄ a₃ (L + 1),
          Finset.sum_range_succ' _ (L + 1), Nat.sub_zero, pow_one, mul_add, Finset.mul_sum,
          add_comm (∑ _ ∈ _, _)]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun r _ ↦ by
            rw [show L + 1 - (r + 1) = L - r by omega]
      have ha_conv :
          (1 - a₂ * a₄) * symQPoly 0 ![a₂, a₄] (L + 1) * ((1 - a₃ * a₂) * a₁) +
            (∑ r ∈ Finset.range (L + 1),
              (1 - a₂ * a₄) * (1 - a₃ * a₂) *
                (symQPoly 0 ![a₂, a₄] (L - r) * a₁ ^ (r + 2))) =
          (1 - a₂ * a₄) * (1 - a₃ * a₂) * a₁ * symQPoly 0 ![a₁, a₂, a₄] (L + 1) := by
        rw [← symQPoly_zero_perm_241 a₁ a₂ a₄ (L + 1),
          mul_assoc ((1 - a₂ * a₄) * (1 - a₃ * a₂)) a₁,
          ← sum_symQPoly_two_mul_pow_zero a₂ a₄ a₁ (L + 1),
          Finset.sum_range_succ' _ (L + 1), Nat.sub_zero, pow_one, mul_add, Finset.mul_sum,
          add_comm (∑ _ ∈ _, _)]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun r _ ↦ by
            rw [show L + 1 - (r + 1) = L - r by omega]
      linear_combination hc_conv + ha_conv
    rw [htail]
    ring

private lemma hasSum_pow_mul_symQPoly_zero {k : ℕ} {v : Fin k → ℝ} {t : ℝ}
    (hv : ∀ i : Fin k, |v i| < 1) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * symQPoly 0 v n) (1 / ∏ i : Fin k, (1 - v i * t)) := by
  have hq0 : ‖(0 : ℝ)‖ < 1 := by norm_num
  have hvt : ∀ i : Fin k, ‖v i * t‖ < 1 := fun i ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv i).le).trans_lt ht
  have hs := hasSum_symQPoly hq0 hvt
  have hinf : ∀ i : Fin k, TauCeti.qPochhammerInf (v i * t) (0 : ℝ) = 1 - v i * t := fun i ↦ by
    rw [TauCeti.qPochhammerInf_def]; simp
  simp only [TauCeti.qPochhammer_zero_left, div_one, hinf] at hs
  exact hs

private lemma hasSum_pow_mul_extendZero_sub_one {f : ℕ → ℝ} {t S : ℝ}
    (hf : HasSum (fun m : ℕ ↦ t ^ m * f m) S) :
    HasSum (fun n : ℕ ↦ t ^ n * extendZero f ((n : ℤ) - 1)) (t * S) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have h0 : extendZero f (((0 : ℕ) : ℤ) - 1) = 0 := extendZero_of_neg _ (by omega)
  rw [h0, mul_zero, sub_zero]
  refine (hf.mul_left t).congr_fun fun m ↦ ?_
  have hidx : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hidx, extendZero_natCast, pow_succ' t m, mul_assoc]

private lemma hasSum_pow_mul_extendZero_sub_two {f : ℕ → ℝ} {t S : ℝ}
    (hf : HasSum (fun m : ℕ ↦ t ^ m * f m) S) :
    HasSum (fun n : ℕ ↦ t ^ n * extendZero f ((n : ℤ) - 2)) (t ^ 2 * S) := by
  rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : extendZero f (((0 : ℕ) : ℤ) - 2) = 0 := extendZero_of_neg _ (by omega)
  have h1 : extendZero f (((1 : ℕ) : ℤ) - 2) = 0 := extendZero_of_neg _ (by omega)
  rw [h0, h1, mul_zero, mul_zero, add_zero, sub_zero]
  refine (hf.mul_left (t ^ 2)).congr_fun fun m ↦ ?_
  have hidx : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
  rw [hidx, extendZero_natCast, pow_add t m 2]
  ring

private lemma filter_lt_fin4 :
    Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide

private lemma filter_lt_fin5 :
    Finset.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) Finset.univ =
      {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
  decide

private lemma powersetCard_four_fin5 :
    (Finset.univ : Finset (Fin 5)).powersetCard 4 =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by
  decide

private lemma elemSym_four_five {R : Type*} [CommRing R] (a : Fin 5 → R) :
    elemSym 4 a =
      a 0 * a 1 * a 2 * a 3 + a 0 * a 1 * a 2 * a 4 + a 0 * a 1 * a 3 * a 4 +
        a 0 * a 2 * a 3 * a 4 + a 1 * a 2 * a 3 * a 4 := by
  rw [elemSym_def, powersetCard_four_fin5, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp
  ring

private lemma prod_filter_lt_fin4 (a : Fin 5 → ℝ) :
    (∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
        (1 - a p.1.castSucc * a p.2.castSucc)) =
      (1 - a 0 * a 1) * (1 - a 0 * a 2) * (1 - a 0 * a 3) *
        (1 - a 1 * a 2) * (1 - a 1 * a 3) * (1 - a 2 * a 3) := by
  rw [filter_lt_fin4]
  simp [Fin.castSucc]
  ring

private lemma prod_filter_lt_fin5 (a : Fin 5 → ℝ) :
    (∏ p ∈ Finset.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) Finset.univ,
        (1 - a p.1 * a p.2)) =
      (1 - a 0 * a 1) * (1 - a 0 * a 2) * (1 - a 0 * a 3) * (1 - a 0 * a 4) *
        (1 - a 1 * a 2) * (1 - a 1 * a 3) * (1 - a 1 * a 4) *
        (1 - a 2 * a 3) * (1 - a 2 * a 4) * (1 - a 3 * a 4) := by
  rw [filter_lt_fin5]
  simp
  ring

private lemma one_sub_four_mul_ne_zero {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    1 - a 0 * a 1 * a 2 * a 3 ≠ 0 := by
  have h01 : |a 0 * a 1| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha 0).le).trans_lt (ha 1)
  have h012 : |a 0 * a 1 * a 2| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h01.le).trans_lt (ha 2)
  have h0123 : |a 0 * a 1 * a 2 * a 3| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h012.le).trans_lt (ha 3)
  intro heq
  rw [← sub_eq_zero.mp heq, abs_one] at h0123
  exact lt_irrefl 1 h0123

private lemma hasSum_pow_mul_sigma4_zero_left_aux {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    HasSum (fun n : ℕ ↦ a 4 ^ n * sigma4 0 (a 0) (a 1) (a 2) (a 3) n)
      (1 / ((1 - a 1 * a 4) * (1 - a 3 * a 4)) +
        ((1 - a 1 * a 3) * (1 - a 0 * a 3) / (1 - a 0 * a 1 * a 2 * a 3) * a 2) *
          (a 4 / ((1 - a 1 * a 4) * (1 - a 2 * a 4) * (1 - a 3 * a 4))) +
        ((1 - a 1 * a 3) * (1 - a 2 * a 1) / (1 - a 0 * a 1 * a 2 * a 3) * a 0) *
          (a 4 / ((1 - a 0 * a 4) * (1 - a 1 * a 4) * (1 - a 3 * a 4))) +
        ((1 - a 1 * a 3) * (1 - a 1 * a 2) * (1 - a 0 * a 3) * a 0 * a 2 /
            (1 - a 0 * a 1 * a 2 * a 3)) *
          (a 4 ^ 2 /
            ((1 - a 0 * a 4) * (1 - a 1 * a 4) * (1 - a 2 * a 4) * (1 - a 3 * a 4)))) := by
  have hne := one_sub_four_mul_ne_zero ha
  have hv1 : ∀ i : Fin 2, |![a 1, a 3] i| < 1 := fun i ↦ by fin_cases i <;> exact ha _
  have hv2 : ∀ i : Fin 3, |![a 1, a 2, a 3] i| < 1 := fun i ↦ by fin_cases i <;> exact ha _
  have hv3 : ∀ i : Fin 3, |![a 0, a 1, a 3] i| < 1 := fun i ↦ by fin_cases i <;> exact ha _
  have hv4 : ∀ i : Fin 4, |![a 0, a 1, a 2, a 3] i| < 1 := fun i ↦ by fin_cases i <;> exact ha _
  have hs1 : HasSum (fun n : ℕ ↦ a 4 ^ n * symQPoly 0 ![a 1, a 3] n)
      (1 / ((1 - a 1 * a 4) * (1 - a 3 * a 4))) := by
    simpa [Fin.prod_univ_two] using hasSum_pow_mul_symQPoly_zero hv1 (ha 4)
  have hs2_base : HasSum (fun m : ℕ ↦ a 4 ^ m * symQPoly 0 ![a 1, a 2, a 3] m)
      (1 / ((1 - a 1 * a 4) * (1 - a 2 * a 4) * (1 - a 3 * a 4))) := by
    simpa [Fin.prod_univ_three, mul_assoc] using hasSum_pow_mul_symQPoly_zero hv2 (ha 4)
  have hs3_base : HasSum (fun m : ℕ ↦ a 4 ^ m * symQPoly 0 ![a 0, a 1, a 3] m)
      (1 / ((1 - a 0 * a 4) * (1 - a 1 * a 4) * (1 - a 3 * a 4))) := by
    simpa [Fin.prod_univ_three, mul_assoc] using hasSum_pow_mul_symQPoly_zero hv3 (ha 4)
  have hs4_base : HasSum (fun m : ℕ ↦ a 4 ^ m * symQPoly 0 ![a 0, a 1, a 2, a 3] m)
      (1 / ((1 - a 0 * a 4) * (1 - a 1 * a 4) * (1 - a 2 * a 4) * (1 - a 3 * a 4))) := by
    simpa [Fin.prod_univ_four, mul_assoc] using hasSum_pow_mul_symQPoly_zero hv4 (ha 4)
  have hs2 := (hasSum_pow_mul_extendZero_sub_one hs2_base).mul_left
    ((1 - a 1 * a 3) * (1 - a 0 * a 3) / (1 - a 0 * a 1 * a 2 * a 3) * a 2)
  have hs3 := (hasSum_pow_mul_extendZero_sub_one hs3_base).mul_left
    ((1 - a 1 * a 3) * (1 - a 2 * a 1) / (1 - a 0 * a 1 * a 2 * a 3) * a 0)
  have hs4 := (hasSum_pow_mul_extendZero_sub_two hs4_base).mul_left
    ((1 - a 1 * a 3) * (1 - a 1 * a 2) * (1 - a 0 * a 3) * a 0 * a 2 /
      (1 - a 0 * a 1 * a 2 * a 3))
  simp only [mul_one_div] at hs2 hs3 hs4
  refine (((hs1.add hs2).add hs3).add hs4).congr_fun fun n ↦ ?_
  rw [sigma4_zero_left hne n]
  ring

/-- Summability of $\sum_{n = 0}^\infty a_5^n \sigma_n^{(4)}(a_1, a_2, a_3, a_4 \mid 0)$ for
$a : \mathrm{Fin}\,5 \to \mathbb{R}$ satisfying $|a_i| < 1$. -/
theorem summable_pow_mul_sigma4_zero_left {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    Summable fun n : ℕ ↦ a 4 ^ n * sigma4 0 (a 0) (a 1) (a 2) (a 3) n :=
  (hasSum_pow_mul_sigma4_zero_left_aux ha).summable

/-- Five-variable $q = 0$ generating-series evaluation in terms of elementary symmetric polynomials
$\chi_1$, $\chi_4$, and $\chi_5$ when $|a_i| < 1$ for all $i \in \mathrm{Fin}\,5$. -/
theorem five_var_zero_sum_eq_elemSym {a : Fin 5 → ℝ} (ha : ∀ i : Fin 5, |a i| < 1) :
    ((1 - a 0 * a 1 * a 2 * a 3) /
        ∏ p ∈ Finset.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) Finset.univ,
          (1 - a p.1.castSucc * a p.2.castSucc)) *
      (∑' n : ℕ, a 4 ^ n * sigma4 0 (a 0) (a 1) (a 2) (a 3) n) =
    (1 - elemSym 4 a + elemSym 5 a * elemSym 1 a - elemSym 5 a ^ 2) /
      ∏ p ∈ Finset.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2) Finset.univ,
        (1 - a p.1 * a p.2) := by
  have hp_ne : ∀ i j : Fin 5, 1 - a i * a j ≠ 0 := fun i j ↦ by
    intro heq
    have hlt : |a i * a j| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha i).le).trans_lt (ha j)
    rw [← sub_eq_zero.mp heq, abs_one] at hlt
    exact lt_irrefl 1 hlt
  have habcd_ne := one_sub_four_mul_ne_zero ha
  rw [(hasSum_pow_mul_sigma4_zero_left_aux ha).tsum_eq, prod_filter_lt_fin4, prod_filter_lt_fin5,
    elemSym_four_five, elemSym_self, elemSym_one, Fin.prod_univ_five, Fin.sum_univ_five]
  have h01 := hp_ne 0 1
  have h02 := hp_ne 0 2
  have h03 := hp_ne 0 3
  have h04 := hp_ne 0 4
  have h12 := hp_ne 1 2
  have h13 := hp_ne 1 3
  have h14 := hp_ne 1 4
  have h23 := hp_ne 2 3
  have h24 := hp_ne 2 4
  have h34 := hp_ne 3 4
  field_simp [habcd_ne, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  ring

end ElemSymAndFreeCase

end Papers.arxiv_1112_4830
