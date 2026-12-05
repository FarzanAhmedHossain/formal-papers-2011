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

public import Papers.arxiv_1101_3398.LinearSpan
public import Papers.arxiv_1101_3398.CyclotomicDegrees

/-!
# Index Partition, Hensel Linear-Span Bridge, and Sequence Counts in Family `ℒ`

This module provides the index partition `Δ = {1, ..., ρ - 1} = A ⊔ B` (`indexSetA`, `indexSetB`),
the general Hensel-quotient linear span formula (`linearSpan_grAbsTrace_add_twoMulOfZ2`), the
subfield membership criterion for half-period terms (`mem_adjoin_pow_one_add_two_pow_half`), and
the exact sequence count formula of Theorem 2 `(1)` (`familyL_linearSpan_count`) in Wenping Ma
(`arXiv:1101.3398v1`, Section 3.2).

## Main declarations

- `Papers.arxiv_1101_3398.indexSetA`, `Papers.arxiv_1101_3398.indexSetB`,
  `Papers.arxiv_1101_3398.card_indexSetB`, `Papers.arxiv_1101_3398.card_indexSetA`.
- `Papers.arxiv_1101_3398.minpoly_pow_one_add_two_pow_ne_gen`,
  `Papers.arxiv_1101_3398.linearSpan_grAbsTrace_add_twoMulOfZ2`,
  `Papers.arxiv_1101_3398.isCharacteristicPolyGF2_prod_minpoly`,
  `Papers.arxiv_1101_3398.prod_minpoly_minimal_of_distinct`,
  `Papers.arxiv_1101_3398.linearSpan_grAbsTrace_add_sum_partialTrace`,
  `Papers.arxiv_1101_3398.mem_adjoin_pow_one_add_two_pow_half`.
- `Papers.arxiv_1101_3398.familyL_linearSpan_count`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.3 (`main.tex:169-179`): `linearSpan_grAbsTrace_add_sum_partialTrace`.
  - Section 3.2 (`Linear Spans of the Sequence`), `A` and `B`: `indexSetA`, `indexSetB`,
    `card_indexSetB`, `card_indexSetA`.
  - Section 3.2, Theorem 2 `(1)` (count): `familyL_linearSpan_count`.

## Formalization notes

- In `main.tex` (`Section 3.2`, line 343), the set-builder for `A` writes `1 ≤ k ≤ ⌊(ρ - 1)/e⌋`
  instead of `0 ≤ k ≤ ⌊(ρ - 1)/e⌋`, omitting `1 ≤ r < min(e, ρ)` while simultaneously asserting
  `Δ = A ∪ B` and `|A| = ρ - 1 - ⌊(ρ - 1)/e⌋`. `indexSetA` and `indexSetB` define the exact
  complement partition of `{1, ..., ρ - 1}`.
- In `main.tex` (`Section 3.2`, Theorem 2 `(1)`, line 352), the statement writes `λ_i = \bar{λ}`
  whereas the proof (line 370) uses the true cancellation condition `λ_i = \bar{λ}^{2^i + 1}`
  (`= \bar{λ}^2 ≠ \bar{λ}` for `i ∈ B`).
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section IndexPartition

/-- Index subset `A = {k ∈ {1, ..., ρ - 1} : ¬ e ∣ k}` of Section 3.2 (`Δ = A ⊔ B`). -/
def indexSetA (ρ e : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k)

/-- Index subset `B = {k ∈ {1, ..., ρ - 1} : e ∣ k}` of Section 3.2 (`Δ = A ⊔ B`). -/
def indexSetB (ρ e : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k)

@[simp]
lemma mem_indexSetA {ρ e k : ℕ} : k ∈ indexSetA ρ e ↔ k ∈ Finset.Ico 1 ρ ∧ ¬ e ∣ k :=
  Finset.mem_filter

@[simp]
lemma mem_indexSetB {ρ e k : ℕ} : k ∈ indexSetB ρ e ↔ k ∈ Finset.Ico 1 ρ ∧ e ∣ k :=
  Finset.mem_filter

lemma indexSetA_union_indexSetB (ρ e : ℕ) :
    indexSetA ρ e ∪ indexSetB ρ e = Finset.Ico 1 ρ := by
  ext k
  simp only [indexSetA, indexSetB, Finset.mem_union, Finset.mem_filter]
  tauto

lemma indexSetA_disjoint_indexSetB (ρ e : ℕ) :
    Disjoint (indexSetA ρ e) (indexSetB ρ e) :=
  Finset.disjoint_filter.mpr fun _ _ hna ha ↦ hna ha

/-- `|B| = ⌊(ρ - 1) / e⌋` for `1 ≤ e` and `1 ≤ ρ`. -/
theorem card_indexSetB {ρ e : ℕ} (he : 1 ≤ e) (hρ : 1 ≤ ρ) :
    (indexSetB ρ e).card = (ρ - 1) / e := by
  have hcard_icc : (Finset.Icc 1 ((ρ - 1) / e)).card = (ρ - 1) / e := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard_icc]
  refine Finset.card_bij (fun k _ ↦ k / e) ?_ ?_ ?_
  · intro k hk
    rw [indexSetB, Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨⟨hk1, hkρ⟩, q, rfl⟩ := hk
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hk1
      · exact hq
    rw [Nat.mul_div_cancel_left q (by omega : 0 < e), Finset.mem_Icc]
    refine ⟨hq1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega : 0 < e), mul_comm q e]
    omega
  · intro k₁ hk₁ k₂ hk₂ hdiv
    rw [indexSetB, Finset.mem_filter] at hk₁ hk₂
    obtain ⟨q₁, rfl⟩ := hk₁.2
    obtain ⟨q₂, rfl⟩ := hk₂.2
    rw [Nat.mul_div_cancel_left q₁ (by omega : 0 < e),
      Nat.mul_div_cancel_left q₂ (by omega : 0 < e)] at hdiv
    rw [hdiv]
  · intro q hq
    rw [Finset.mem_Icc] at hq
    refine ⟨e * q, ?_, Nat.mul_div_cancel_left q (by omega : 0 < e)⟩
    rw [indexSetB, Finset.mem_filter, Finset.mem_Ico]
    have hmul_le : q * e ≤ ρ - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < e)).mp hq.2
    rw [mul_comm q e] at hmul_le
    refine ⟨⟨by nlinarith, by omega⟩, dvd_mul_right e q⟩

/-- `|A| = ρ - 1 - ⌊(ρ - 1) / e⌋` for `1 ≤ e` and `1 ≤ ρ`. -/
theorem card_indexSetA {ρ e : ℕ} (he : 1 ≤ e) (hρ : 1 ≤ ρ) :
    (indexSetA ρ e).card = ρ - 1 - (ρ - 1) / e := by
  have hunion := congrArg Finset.card (indexSetA_union_indexSetB ρ e)
  rw [Finset.card_union_of_disjoint (indexSetA_disjoint_indexSetB ρ e), Nat.card_Ico,
    card_indexSetB he hρ] at hunion
  omega

end IndexPartition

section HenselLinearSpanBridge

private lemma zmod4_nontrivial' : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)

private lemma modTwo_teichmullerGen_ne_zero'' (n : ℕ) :
    modTwo n (teichmullerGen n) ≠ 0 := by
  rw [modTwo_teichmullerGen]; exact Units.ne_zero _

private lemma modTwo_teichmullerGen_pow_period'' {n : ℕ} (hn : 1 ≤ n) :
    (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
  have h1 : (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1 + 1) =
      (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) * modTwo n (teichmullerGen n) := pow_succ _ _
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, gf2_pow_two_pow (by omega : n ≠ 0)] at h1
  exact mul_right_cancel₀ (modTwo_teichmullerGen_ne_zero'' n) (h1.symm.trans (one_mul _).symm)

private lemma teichmullerGen_pow_period'' {n : ℕ} (hn : 1 ≤ n) :
    teichmullerGen n ^ (2 ^ n - 1) = 1 := by
  have hβ_pow : ∀ k : ℕ,
      teichmullerGen n ^ k = teichmullerTwo ((modTwo n (teichmullerGen n)) ^ k) := by
    intro k
    induction k with
    | zero => simp [teichmullerTwo_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]; rfl
  rw [hβ_pow, modTwo_teichmullerGen_pow_period'' hn, teichmullerTwo_one]

/-- For `1 ≤ k` and `2 * k ≤ n`, `α ^ (1 + 2 ^ k)` has minimal polynomial over `ZMod 2` distinct
from `minpoly (ZMod 2) α`. -/
theorem minpoly_pow_one_add_two_pow_ne_gen {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    minpoly (ZMod 2) ((modTwo n (teichmullerGen n)) ^ (1 + 2 ^ k)) ≠
      minpoly (ZMod 2) (modTwo n (teichmullerGen n)) := by
  intro heq_mp
  have hn2 : 2 ≤ n := by omega
  let α := modTwo n (teichmullerGen n)
  let γ := α ^ (1 + 2 ^ k)
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hk1 : k = 1 := by omega
    subst hk1
    have hγ1 : γ = 1 := by
      dsimp only [γ, α]
      exact modTwo_teichmullerGen_pow_period'' (by omega : 1 ≤ 2)
    have hα_root : Polynomial.aeval α (minpoly (ZMod 2) γ) = 0 := by
      rw [heq_mp]
      exact minpoly.aeval (ZMod 2) α
    rw [hγ1, minpoly.one, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at hα_root
    have hpow1 : α ^ 1 = 1 := by rw [pow_one]; exact hα_root
    have hdvd := (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 2) 1).mp hpow1
    omega
  · let Q : Polynomial (GF2 n) :=
      ∏ r ∈ Finset.range n, (Polynomial.X - Polynomial.C (α ^ (2 ^ r)))
    have hQ_frob : Q.map (frobenius (GF2 n) 2) = Q := by
      dsimp only [Q]
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, _root_.frobenius_def]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.prod_range_succ,
        Finset.prod_range_succ' (fun r ↦ Polynomial.X - Polynomial.C (α ^ (2 ^ r))) m,
        pow_zero, pow_one]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← pow_mul, ← pow_succ 2 r]
      · rw [← pow_mul, ← pow_succ 2 m, gf2_pow_two_pow (by omega : m + 1 ≠ 0) α]
    have hQ_coeff : ∀ j : ℕ, Q.coeff j = 0 ∨ Q.coeff j = 1 := by
      intro j
      apply eq_zero_or_one_of_sq_eq_self
      have hc := congrArg (fun p : Polynomial (GF2 n) ↦ p.coeff j) hQ_frob
      simpa [Polynomial.coeff_map, _root_.frobenius_def] using hc
    let Q₀ : Polynomial (ZMod 2) :=
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        Polynomial.C (if Q.coeff j = 1 then (1 : ZMod 2) else 0) * Polynomial.X ^ j
    have hQ₀_map : Q₀.map (algebraMap (ZMod 2) (GF2 n)) = Q := by
      ext j
      rw [Polynomial.coeff_map]
      dsimp only [Q₀]
      have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial (ZMod 2)),
          (∑ i ∈ S, g i).coeff j = ∑ i ∈ S, (g i).coeff j := by
        intro S g
        refine Finset.induction_on S ?_ ?_
        · simp
        · intro a S ha ih
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
      rw [hcoeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hj : j < Q.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          rcases hQ_coeff j with h0 | h1
          · simp [h0]
          · simp [h1]
        · intro i _ hij; simp [hij.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      · rw [Finset.sum_eq_zero]
        · simp only [map_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro i hi; rw [Finset.mem_range] at hi; simp [show j ≠ i by omega]
    have hQ_eval_α : Q.eval α = 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < n)) ?_
      simp
    have hQ₀_eval_α : Polynomial.aeval α Q₀ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ₀_map, hQ_eval_α]
    have hdvd_Q₀ : minpoly (ZMod 2) α ∣ Q₀ := minpoly.dvd (ZMod 2) α hQ₀_eval_α
    have hQ₀_eval_γ : Polynomial.aeval γ Q₀ = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_Q₀
        (heq_mp ▸ minpoly.aeval (ZMod 2) γ)
    have hQ_eval_γ : Q.eval γ = 0 := by
      rw [← hQ₀_map, Polynomial.eval_map, ← Polynomial.aeval_def, hQ₀_eval_γ]
    dsimp only [Q] at hQ_eval_γ
    rw [Polynomial.eval_prod] at hQ_eval_γ
    obtain ⟨r, hr, hr_eq⟩ := Finset.prod_eq_zero_iff.mp hQ_eval_γ
    rw [Finset.mem_range] at hr
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr_eq
    have hk_le : k ≤ n - 2 := by omega
    have hpow_k_le : 2 ^ k ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) hk_le
    have hpow_r_le : 2 ^ r ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn1 : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
      rw [← two_mul, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hsplit : 2 ^ n = 2 ^ (n - 2) + 2 ^ (n - 2) + 2 ^ (n - 1) := by
      have hn0 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        rw [← two_mul, ← pow_succ', show n - 1 + 1 = n by omega]
      omega
    have h2_pos : 2 ≤ 2 ^ (n - 2) := Nat.le_self_pow (by omega) 2
    have h2_pos1 : 2 ≤ 2 ^ (n - 1) := Nat.le_self_pow (by omega) 2
    have h2n_sub : 2 ^ n - 1 = 2 ^ (n - 2) + 2 ^ (n - 2) + 2 ^ (n - 1) - 1 :=
      congrArg (· - 1) hsplit
    have hlt1 : 1 + 2 ^ k < 2 ^ n - 1 := by rw [h2n_sub]; omega
    have hlt2 : 2 ^ r < 2 ^ n - 1 := by rw [h2n_sub]; omega
    have hγ_eq_r : α ^ (1 + 2 ^ k) = α ^ (2 ^ r) := hr_eq
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hexp_eq : 1 + 2 ^ k = 2 ^ r := by
      rcases le_total (1 + 2 ^ k) (2 ^ r) with hle | hle
      · have h1 : α ^ (2 ^ r - (1 + 2 ^ k)) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero (1 + 2 ^ k) (modTwo_teichmullerGen_ne_zero'' n))
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hγ_eq_r]
        have hdvd := (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ n) _).mp h1
        by_cases hzero : 2 ^ r - (1 + 2 ^ k) = 0
        · omega
        · have hsub_pos : 0 < 2 ^ r - (1 + 2 ^ k) := Nat.pos_of_ne_zero hzero
          have hsub_lt : 2 ^ r - (1 + 2 ^ k) < 2 ^ r := by omega
          have hle' := Nat.le_of_dvd hsub_pos hdvd
          rw [h2n_sub] at hle'
          omega
      · have h1 : α ^ (1 + 2 ^ k - 2 ^ r) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero (2 ^ r) (modTwo_teichmullerGen_ne_zero'' n))
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hγ_eq_r]
        have hdvd := (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ n) _).mp h1
        by_cases hzero : 1 + 2 ^ k - 2 ^ r = 0
        · omega
        · have hsub_pos : 0 < 1 + 2 ^ k - 2 ^ r := Nat.pos_of_ne_zero hzero
          have hsub_lt : 1 + 2 ^ k - 2 ^ r < 1 + 2 ^ k := by omega
          have hle' := Nat.le_of_dvd hsub_pos hdvd
          rw [h2n_sub] at hle'
          omega
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      simp only [pow_zero] at hexp_eq
      omega
    · have h2r : 2 ∣ 2 ^ r := dvd_pow_self 2 hr_pos.ne'
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega

/-- Hensel-quotient linear span formula: for `1 ≤ n`, `modTwo n c ≠ 0`, and a monic minimal
annihilator `M` of `u : ZMod (2 ^ n - 1) → ZMod 2` coprime to `minpoly (ZMod 2) α`,
`LS(t ↦ Tr_1^n(c * β^t) + 2 * u(t)) = n + deg M`. -/
theorem linearSpan_grAbsTrace_add_twoMulOfZ2 {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n)
    {c : GR4 n} (hc : modTwo n c ≠ 0)
    (u : ZMod (2 ^ n - 1) → ZMod 2)
    {M : Polynomial (ZMod 2)} (hM_monic : M.Monic)
    (hM_char : IsCharacteristicPolyGF2 u M)
    (hM_cop : IsCoprime (minpoly (ZMod 2) (modTwo n (teichmullerGen n))) M)
    (hM_min : ∀ g : Polynomial (ZMod 2), IsCharacteristicPolyGF2 u g → M ∣ g) :
    linearSpan
      (fun t : ZMod (2 ^ n - 1) ↦ grAbsTrace n (c * teichmullerGen n ^ t.val) + twoMulOfZ2 (u t)) =
        n + M.natDegree := by
  have : Nontrivial (ZMod 4) := zmod4_nontrivial'
  obtain ⟨P, hP_monic, hP_deg, hP_mod, hP_char⟩ := isCharacteristicPoly_grAbsTrace_hensel hn
  let s : QuadriphaseSeq (2 ^ n - 1) :=
    fun t ↦ grAbsTrace n (c * teichmullerGen n ^ t.val) + twoMulOfZ2 (u t)
  have hL_char : IsCharacteristicPoly s (polyLift2 M * P) := by
    have h1 : IsCharacteristicPoly (fun t ↦ grAbsTrace n (c * teichmullerGen n ^ t.val))
        (polyLift2 M * P) :=
      isCharacteristicPoly_mul_left (polyLift2 M) (hP_char c)
    have h2 : IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (u t)) (P * polyLift2 M) := by
      refine isCharacteristicPoly_mul_left P ?_
      rw [isCharacteristicPoly_twoMulOfZ2_iff, polyMod2_polyLift2]
      exact hM_char
    rw [mul_comm P (polyLift2 M)] at h2
    exact isCharacteristicPoly_add h1 h2
  have hLM_monic : (polyLift2 M * P).Monic := (polyLift2_monic hM_monic).mul hP_monic
  have hLM_deg : (polyLift2 M * P).natDegree = n + M.natDegree := by
    rw [(polyLift2_monic hM_monic).natDegree_mul hP_monic, natDegree_polyLift2 M,
      hP_deg, add_comm]
  have hne : {d : ℕ | ∃ f : Polynomial (ZMod 4),
      f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly s f}.Nonempty :=
    ⟨n + M.natDegree, polyLift2 M * P, hLM_monic, hLM_deg, hL_char⟩
  apply le_antisymm
  · exact (linearSpan_le_of_monic hLM_monic hL_char).trans_eq hLM_deg
  · refine le_linearSpan hne ?_
    rintro d ⟨f, hf_monic, rfl, hf_char⟩
    obtain ⟨_, q, hq_monic, hq_deg, hq_gf2⟩ := exists_monic_quot_isCharacteristicPolyGF2
      hn (teichmullerGen_pow_period'' hn)
      (fun _ ha ↦ exists_pow_modTwo_teichmullerGen hn ha) hc u hf_monic hf_char
    have hdvd_prod : M ∣ minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ^ 2 * polyMod2 q :=
      hM_min _ hq_gf2
    have hcop_sq : IsCoprime (minpoly (ZMod 2) (modTwo n (teichmullerGen n)) ^ 2) M :=
      hM_cop.pow_left
    have hdvd_q : M ∣ polyMod2 q := hcop_sq.symm.dvd_of_dvd_mul_left hdvd_prod
    have hle := Polynomial.natDegree_le_of_dvd hdvd_q (polyMod2_monic hq_monic).ne_zero
    rw [natDegree_polyMod2_of_monic hq_monic] at hle
    omega

/-- The product `∏ i ∈ S, minpoly (ZMod 2) (γ i)` annihilates any sum of partial-trace sequences
`t ↦ ∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (c i * (γ i) ^ t.val)` over `ZMod L`. -/
theorem isCharacteristicPolyGF2_prod_minpoly {n L : ℕ} [NeZero L]
    {ι : Type*} (S : Finset ι)
    (m_deg : ι → ℕ) (γ : ι → GF2 n) (c : ι → GF2 n)
    (hγL : ∀ i ∈ S, γ i ^ L = 1)
    (hfix : ∀ i ∈ S, ∀ k : ℕ, (c i * γ i ^ k) ^ (2 ^ m_deg i) = c i * γ i ^ k) :
    IsCharacteristicPolyGF2
      (fun t : ZMod L ↦ ∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (c i * (γ i) ^ t.val))
      (∏ i ∈ S, minpoly (ZMod 2) (γ i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, isCharacteristicPolyGF2_def]
    intro t
    simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_char : IsCharacteristicPolyGF2
        (fun t : ZMod L ↦ gfPartialTraceZ2 (m_deg a) n (c a * (γ a) ^ t.val))
        (minpoly (ZMod 2) (γ a)) := by
      rw [isCharacteristicPolyGF2_def]
      intro t
      rw [sum_coeff_gfPartialTraceZ2_pow (hγL a (Finset.mem_insert_self a S))
        (hfix a (Finset.mem_insert_self a S))]
      have heval : (minpoly (ZMod 2) (γ a)).eval₂ (algebraMap (ZMod 2) (GF2 n)) (γ a) = 0 :=
        minpoly.aeval (ZMod 2) (γ a)
      rw [heval, mul_zero, gfPartialTraceZ2_zero]
    have hS_char : IsCharacteristicPolyGF2
        (fun t : ZMod L ↦ ∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (c i * (γ i) ^ t.val))
        (∏ i ∈ S, minpoly (ZMod 2) (γ i)) :=
      ih (fun i hi ↦ hγL i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfix i (Finset.mem_insert_of_mem hi))
    have h1 := isCharacteristicPolyGF2_mul_left (∏ i ∈ S, minpoly (ZMod 2) (γ i)) ha_char
    have h2 := isCharacteristicPolyGF2_mul_left (minpoly (ZMod 2) (γ a)) hS_char
    rw [mul_comm] at h1
    have hsum := isCharacteristicPolyGF2_add h1 h2
    convert hsum using 2 with t
    rw [Finset.sum_insert ha]

/-- Specialization of `prod_minpoly_dvd_of_isCharacteristicPolyGF2` when every coefficient `c i`
is nonzero. -/
theorem prod_minpoly_minimal_of_distinct {n : ℕ} [NeZero (2 ^ n - 1)]
    {ι : Type*} (S : Finset ι)
    (m_deg : ι → ℕ) (γ : ι → GF2 n) (c : ι → GF2 n)
    (hm : ∀ i ∈ S, 1 ≤ m_deg i)
    (hγ_period : ∀ i ∈ S, γ i ^ (2 ^ n - 1) = 1)
    (hγ_sub : ∀ i ∈ S, γ i ^ (2 ^ m_deg i) = γ i)
    (hdeg : ∀ i ∈ S, (minpoly (ZMod 2) (γ i)).natDegree = m_deg i)
    (hc_ne : ∀ i ∈ S, c i ≠ 0)
    (hc_mem : ∀ i ∈ S, c i ∈ Algebra.adjoin (ZMod 2) ({γ i} : Set (GF2 n)))
    (hdistinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → minpoly (ZMod 2) (γ i) ≠ minpoly (ZMod 2) (γ j))
    {g : Polynomial (ZMod 2)}
    (hg : IsCharacteristicPolyGF2
      (fun t : ZMod (2 ^ n - 1) ↦ ∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (c i * (γ i) ^ t.val)) g) :
    (∏ i ∈ S, minpoly (ZMod 2) (γ i)) ∣ g := by
  have h1 := prod_minpoly_dvd_of_isCharacteristicPolyGF2 (S := S) m_deg γ c
    hm hγ_period hγ_sub hdeg hc_mem hdistinct hg
  have hfilt : S.filter (fun i ↦ c i ≠ 0) = S := Finset.filter_true_of_mem hc_ne
  rwa [hfilt] at h1

/-- Section 2.3 trace-sum linear span formula (`main.tex:169-179`): for `1 ≤ n`, `modTwo n c ≠ 0`,
and distinct `2`-cyclotomic coset generators `γ i` (`i ∈ S`) of degrees `m_deg i` coprime to
`minpoly (ZMod 2) α` with coefficients `A i ∈ GF(2)[γ i]`,
`LS(t ↦ Tr_1^n(c * β^t) + 2 * ∑ i ∈ S, tr_1^{m_i}(A_i * γ_i^t)) = n + ∑_{i ∈ S, A_i ≠ 0} m_i`. -/
theorem linearSpan_grAbsTrace_add_sum_partialTrace {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n)
    {c : GR4 n} (hc : modTwo n c ≠ 0) {ι : Type*} (S : Finset ι)
    (m_deg : ι → ℕ) (γ : ι → GF2 n) (A : ι → GF2 n)
    (hm : ∀ i ∈ S, 1 ≤ m_deg i)
    (hγ_period : ∀ i ∈ S, γ i ^ (2 ^ n - 1) = 1)
    (hγ_sub : ∀ i ∈ S, γ i ^ (2 ^ m_deg i) = γ i)
    (hdeg : ∀ i ∈ S, (minpoly (ZMod 2) (γ i)).natDegree = m_deg i)
    (hA_mem : ∀ i ∈ S, A i ∈ Algebra.adjoin (ZMod 2) ({γ i} : Set (GF2 n)))
    (hdistinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → minpoly (ZMod 2) (γ i) ≠ minpoly (ZMod 2) (γ j))
    (hcop_gen : ∀ i ∈ S,
      minpoly (ZMod 2) (γ i) ≠ minpoly (ZMod 2) (modTwo n (teichmullerGen n))) :
    linearSpan (fun t : ZMod (2 ^ n - 1) ↦
      grAbsTrace n (c * teichmullerGen n ^ t.val) +
        twoMulOfZ2 (∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (A i * (γ i) ^ t.val))) =
      n + ∑ i ∈ S with A i ≠ 0, m_deg i := by
  classical
  let S' : Finset ι := S.filter (fun i ↦ A i ≠ 0)
  let u : ZMod (2 ^ n - 1) → ZMod 2 :=
    fun t ↦ ∑ i ∈ S', gfPartialTraceZ2 (m_deg i) n (A i * (γ i) ^ t.val)
  have hu_eq : ∀ t : ZMod (2 ^ n - 1),
      (∑ i ∈ S, gfPartialTraceZ2 (m_deg i) n (A i * (γ i) ^ t.val)) = u t := by
    intro t
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun i hiS hi ↦ ?_
    rw [Finset.mem_filter, not_and, not_not] at hi
    rw [hi hiS, zero_mul, gfPartialTraceZ2_zero]
  let M : Polynomial (ZMod 2) := ∏ i ∈ S', minpoly (ZMod 2) (γ i)
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic S' _ fun i _ ↦ minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hM_char : IsCharacteristicPolyGF2 u M := by
    refine isCharacteristicPolyGF2_prod_minpoly S' m_deg γ A
      (fun i hi ↦ hγ_period i (Finset.mem_filter.mp hi).1) fun i hi k ↦ ?_
    have hiS := (Finset.mem_filter.mp hi).1
    exact gfPartialTrace_fixed_of_mem_adjoin (hγ_sub i hiS)
      (Subalgebra.mul_mem _ (hA_mem i hiS)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _))
  have hM_cop : IsCoprime (minpoly (ZMod 2) (modTwo n (teichmullerGen n))) M := by
    refine IsCoprime.prod_right fun i hi ↦ ?_
    have hiS := (Finset.mem_filter.mp hi).1
    refine (Irreducible.coprime_iff_not_dvd
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))).mpr fun hdvd ↦ ?_
    exact (hcop_gen i hiS).symm
      (Polynomial.eq_of_monic_of_associated
        (minpoly.monic (Algebra.IsIntegral.isIntegral _))
        (minpoly.monic (Algebra.IsIntegral.isIntegral _))
        (associated_of_dvd_dvd hdvd (Irreducible.dvd_symm
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)) hdvd)))
  have hM_min : ∀ g : Polynomial (ZMod 2), IsCharacteristicPolyGF2 u g → M ∣ g := by
    intro g hg
    exact prod_minpoly_minimal_of_distinct S' m_deg γ A
      (fun i hi ↦ hm i (Finset.mem_filter.mp hi).1)
      (fun i hi ↦ hγ_period i (Finset.mem_filter.mp hi).1)
      (fun i hi ↦ hγ_sub i (Finset.mem_filter.mp hi).1)
      (fun i hi ↦ hdeg i (Finset.mem_filter.mp hi).1)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ hA_mem i (Finset.mem_filter.mp hi).1)
      (fun i hi j hj ↦ hdistinct i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      hg
  have hM_deg : M.natDegree = ∑ i ∈ S with A i ≠ 0, m_deg i := by
    dsimp only [M]
    rw [Polynomial.natDegree_prod_of_monic S' _
      (fun i _ ↦ minpoly.monic (Algebra.IsIntegral.isIntegral _))]
    refine Finset.sum_congr rfl fun i hi ↦ hdeg i (Finset.mem_filter.mp hi).1
  simp_rw [hu_eq]
  rw [linearSpan_grAbsTrace_add_twoMulOfZ2 hn hc u hM_monic hM_char hM_cop hM_min, hM_deg]

/-- For `1 ≤ e`, `1 ≤ l`, and `lam : GF2 (e * (2 * l))` with `lam ^ (2 ^ e) = lam`,
`lam ^ 2` lies in `Algebra.adjoin (ZMod 2) {α ^ (1 + 2 ^ (e * l))}`. -/
theorem mem_adjoin_pow_one_add_two_pow_half {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) :
    lam ^ 2 ∈
      Algebra.adjoin (ZMod 2)
        ({(modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ (1 + 2 ^ (e * l))} :
          Set (GF2 (e * (2 * l)))) := by
  classical
  let n := e * (2 * l)
  let h := e * l
  have hh : 1 ≤ h := Nat.mul_pos he hl
  have hn2h : n = 2 * h := by dsimp only [n, h]; ring
  let α := modTwo n (teichmullerGen n)
  let γ := α ^ (1 + 2 ^ h)
  change lam ^ 2 ∈ Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n))
  have hdeg_γ : (minpoly (ZMod 2) γ).natDegree = h := by
    have htmp := natDegree_minpoly_pow_one_add_two_pow_half hh
    dsimp only [γ, α]
    rw [hn2h]
    exact htmp
  have hγ_fix : γ ^ (2 ^ h) = γ := by
    have h2 : γ ^ (2 ^ (minpoly (ZMod 2) γ).natDegree) = γ :=
      pow_two_pow_eq_self_of_natDegree_minpoly rfl
    rwa [hdeg_γ] at h2
  let evalMap : (Fin h → ZMod 2) → GF2 n :=
    fun v ↦ ∑ r : Fin h, algebraMap (ZMod 2) (GF2 n) (v r) * γ ^ r.1
  have heval_mem :
      ∀ v : Fin h → ZMod 2, evalMap v ∈ Algebra.adjoin (ZMod 2) ({γ} : Set (GF2 n)) := by
    intro v
    refine Subalgebra.sum_mem _ fun r _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  have heval_inj : Function.Injective evalMap := by
    intro v₁ v₂ hveq
    let P : Polynomial (ZMod 2) :=
      ∑ r : Fin h, Polynomial.C (v₁ r - v₂ r) * Polynomial.X ^ r.1
    have hP_eval : Polynomial.aeval γ P = 0 := by
      dsimp only [P]
      rw [map_sum]
      have hdiff : evalMap v₁ - evalMap v₂ = 0 := sub_eq_zero.mpr hveq
      rw [← hdiff]
      dsimp only [evalMap]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_sub]
      ring
    have hdvd : minpoly (ZMod 2) γ ∣ P := minpoly.dvd (ZMod 2) γ hP_eval
    have hP_zero : P = 0 := by
      by_contra hP_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
      have hP_lt : P.natDegree < h := by
        dsimp only [P]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hh, fun r _ ↦ ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le (v₁ r - v₂ r) r.1).trans_lt r.2
      omega
    ext r
    have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff r.1) hP_zero
    dsimp only [P] at hcoeff
    have hcoeff_sum : ∀ (S : Finset (Fin h)) (g : Fin h → Polynomial (ZMod 2)),
        (∑ i ∈ S, g i).coeff r.1 = ∑ i ∈ S, (g i).coeff r.1 := by
      intro S g
      refine Finset.induction_on S ?_ ?_
      · simp
      · intro a S ha ih
        rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact sub_eq_zero.mp hcoeff
    · intro i _ hir
      have hne : r.1 ≠ i.1 := fun heq ↦ hir (Fin.ext heq.symm)
      simp [hne]
    · intro hr_not
      exact absurd (Finset.mem_univ r) hr_not
  let S_img : Finset (GF2 n) := Finset.univ.image evalMap
  let S_roots : Finset (GF2 n) := Finset.univ.filter (fun x : GF2 n ↦ x ^ (2 ^ h) = x)
  have hsub : S_img ⊆ S_roots := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, _, rfl⟩ := hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfrob_pow : ∀ (k : ℕ) (a b : GF2 n), (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => intro a b; simp
      | succ k ih =>
        intro a b
        rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]
    have hfrob_sum : ∀ (S : Finset (Fin h)) (g : Fin h → GF2 n),
        (∑ i ∈ S, g i) ^ (2 ^ h) = ∑ i ∈ S, (g i) ^ (2 ^ h) := by
      intro S g
      refine Finset.induction_on S ?_ ?_
      · simp [zero_pow (Nat.ne_of_gt (Nat.one_le_two_pow (n := h)))]
      · intro a S ha ih
        rw [Finset.sum_insert ha, hfrob_pow, ih, Finset.sum_insert ha]
    dsimp only [evalMap]
    rw [hfrob_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow]
    congr 1
    · rcases eq_or_ne (v r) 0 with hv0 | hv1
      · rw [hv0, map_zero, zero_pow (Nat.ne_of_gt (Nat.one_le_two_pow (n := h)))]
      · have hv_eq1 : v r = 1 := by
          have hcases : v r = 0 ∨ v r = 1 := by generalize v r = x; revert x; decide
          rcases hcases with h0 | h1
          · exact absurd h0 hv1
          · exact h1
        rw [hv_eq1, map_one, one_pow]
    · rw [← pow_mul, mul_comm r.1 (2 ^ h), pow_mul, hγ_fix]
  have hcard_img : S_img.card = 2 ^ h := by
    rw [Finset.card_image_of_injective _ heval_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hcard_roots : S_roots.card ≤ 2 ^ h := by
    let Q : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ h) - Polynomial.X
    have hQ_deg : Q.natDegree = 2 ^ h := by
      have : Nontrivial (GF2 n) := inferInstance
      have h2h_gt : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (2 ^ h)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact h2h_gt
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hQ_deg
      have := Nat.one_le_two_pow (n := h)
      omega
    have hsub_roots : S_roots ⊆ Q.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, hx.2, sub_self]
    exact (Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans_eq hQ_deg))
  have heq_sets : S_img = S_roots :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hlam_pow_es : ∀ s : ℕ, lam ^ (2 ^ (e * s)) = lam := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hlam]
  have hlam2_root : lam ^ 2 ∈ S_roots := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [h]
    rw [← pow_mul, mul_comm 2 (2 ^ (e * l)), pow_mul, hlam_pow_es l]
  rw [← heq_sets, Finset.mem_image] at hlam2_root
  obtain ⟨v, _, hv⟩ := hlam2_root
  rw [← hv]
  exact heval_mem v

end HenselLinearSpanBridge

section TheoremTwoCount

private lemma card_fun_eq_target {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (target : α → β) (r : ℕ) :
    (Finset.univ.filter
      (fun f : α → β ↦ (Finset.univ.filter (fun i ↦ f i = target i)).card = r)).card =
      Nat.choose (Fintype.card α) r * (Fintype.card β - 1) ^ (Fintype.card α - r) := by
  classical
  let F := Finset.univ.filter
    (fun f : α → β ↦ (Finset.univ.filter (fun i ↦ f i = target i)).card = r)
  let phi : (α → β) → Finset α := fun f ↦ Finset.univ.filter (fun i ↦ f i = target i)
  have hmaps : Set.MapsTo phi (F : Set (α → β))
      ((Finset.univ.powersetCard r : Finset (Finset α)) : Set (Finset α)) := by
    intro f hf
    dsimp only [F] at hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hf.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ I ∈ Finset.univ.powersetCard r,
      (F.filter (fun f ↦ phi f = I)).card = (Fintype.card β - 1) ^ (Fintype.card α - r) := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    let G := ∀ x : {i : α // i ∉ I}, {b : β // b ≠ target x.1}
    have hcard_G : Fintype.card G = (Fintype.card β - 1) ^ (Fintype.card α - r) := by
      dsimp only [G]
      rw [Fintype.card_pi]
      have hfac : ∀ x : {i : α // i ∉ I},
          Fintype.card {b : β // b ≠ target x.1} = Fintype.card β - 1 := by
        intro x
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [Finset.prod_congr rfl fun x _ ↦ hfac x, Finset.prod_const, Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_coe I, hI.2]
    let toSub : G → {f : α → β // f ∈ F.filter (fun f ↦ phi f = I)} := fun g ↦
      ⟨fun i : α ↦ if hi : i ∈ I then target i else (g ⟨i, hi⟩).1, by
        dsimp only [F]
        rw [Finset.mem_filter, Finset.mem_filter]
        have hphi_eq : phi (fun i : α ↦ if hi : i ∈ I then target i else (g ⟨i, hi⟩).1) = I := by
          ext i
          simp only [phi, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · simp [hi]
          · exact iff_of_false (g ⟨i, hi⟩).2 hi
        refine ⟨⟨Finset.mem_univ _, ?_⟩, hphi_eq⟩
        change (phi (fun i : α ↦ if hi : i ∈ I then target i else (g ⟨i, hi⟩).1)).card = r
        rw [hphi_eq, hI.2]⟩
    rw [← hcard_G, ← Fintype.card_coe]
    refine (Fintype.card_of_bijective (f := toSub) ?_).symm
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ hgeq
      ext ⟨i, hi⟩
      have hval := congrFun (congrArg Subtype.val hgeq) i
      dsimp only [toSub] at hval
      simp only [hi, ↓reduceDIte] at hval
      exact hval
    · rintro ⟨f, hf⟩
      dsimp only [F] at hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      obtain ⟨⟨_, _⟩, hphi⟩ := hf
      refine ⟨fun x ↦ ⟨f x.1, ?_⟩, Subtype.ext ?_⟩
      · intro heq
        have hmem : x.1 ∈ phi f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hphi] at hmem
        exact x.2 hmem
      · ext i
        dsimp only [toSub]
        split_ifs with hi
        · rw [← hphi] at hi
          exact (Finset.mem_filter.mp hi).2.symm
        · rfl
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, smul_eq_mul]

/-- **Theorem 2 `(1)` (sequence count)**: for `1 ≤ e`, `1 ≤ m`, `1 ≤ ρ`, `j ≤ |A|`, and `l ≤ |B|`,
the number of parameter tuples `p : LParams e m ρ` having `j` zeros on `A` and `l` matches
`p.2 ⟨k - 1, _⟩ = lam ^ (1 + 2 ^ k)` on `B` is
`C(|A|, j) * C(|B|, l) * 2 ^ (e * m) * (2 ^ (e * m) - 1) ^ (ρ - 1 - j - l)`. -/
theorem familyL_linearSpan_count {e m ρ j l : ℕ}
    (he : 1 ≤ e) (hm : 1 ≤ m) (hρ : 1 ≤ ρ) [Fintype (GF2 (e * m))]
    (hj : j ≤ ρ - 1 - (ρ - 1) / e) (hl : l ≤ (ρ - 1) / e)
    (lam : GF2 (e * m)) :
    (Finset.univ.filter (fun p : LParams e m ρ ↦
      ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j ∧
      ((indexSetB ρ e).filter
        (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l)).card =
      Nat.choose (ρ - 1 - (ρ - 1) / e) j * Nat.choose ((ρ - 1) / e) l *
        2 ^ (e * m) * (2 ^ (e * m) - 1) ^ (ρ - 1 - j - l) := by
  classical
  let pred : (Fin (ρ - 1) → GF2 (e * m)) → Prop := fun f ↦
    ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, f ⟨k - 1, hk⟩ = 0)).card = j ∧
    ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, f ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l
  have hprod_card :
      (Finset.univ.filter (fun p : LParams e m ρ ↦ pred p.2)).card =
        2 ^ (e * m) * (Finset.univ.filter pred).card := by
    have hbij :
        (Finset.univ.filter (fun p : LParams e m ρ ↦ pred p.2)).card =
          ((Finset.univ : Finset (GF2 (e * m))) ×ˢ (Finset.univ.filter pred)).card := by
      congr 1
      ext p
      simp [pred]
    rw [hbij, Finset.card_product, Finset.card_univ, card_gf2 (by nlinarith)]
  let finA : Finset (Fin (ρ - 1)) := Finset.univ.filter (fun i : Fin (ρ - 1) ↦ ¬ e ∣ (i.1 + 1))
  have hfinA_card : finA.card = ρ - 1 - (ρ - 1) / e := by
    rw [← card_indexSetA he hρ]
    refine Finset.card_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_
    · intro i hi
      dsimp only [finA] at hi
      rw [Finset.mem_filter] at hi
      rw [indexSetA, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hi.2⟩
    · intro i₁ _ i₂ _ heq; ext; omega
    · intro k hk
      rw [indexSetA, Finset.mem_filter, Finset.mem_Ico] at hk
      obtain ⟨⟨hk1, hkρ⟩, hndiv⟩ := hk
      refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp only; omega⟩
      dsimp only [finA]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa only [Nat.sub_add_cancel hk1] using hndiv⟩
  have hfinA_compl_card : Fintype.card {i : Fin (ρ - 1) // i ∉ finA} = (ρ - 1) / e := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe finA, hfinA_card]
    have hdiv_le : (ρ - 1) / e ≤ ρ - 1 := Nat.div_le_self _ _
    omega
  let eqv := Equiv.piEquivPiSubtypeProd (fun i : Fin (ρ - 1) ↦ i ∈ finA) (fun _ ↦ GF2 (e * m))
  let targetA : {i : Fin (ρ - 1) // i ∈ finA} → GF2 (e * m) := fun _ ↦ 0
  let targetB : {i : Fin (ρ - 1) // i ∉ finA} → GF2 (e * m) := fun x ↦ lam ^ (1 + 2 ^ (x.1.1 + 1))
  have hpred_iff : ∀ f : Fin (ρ - 1) → GF2 (e * m),
      pred f ↔
        (Finset.univ.filter (fun x : {i : Fin (ρ - 1) // i ∈ finA} ↦
          (eqv f).1 x = targetA x)).card = j ∧
        (Finset.univ.filter (fun x : {i : Fin (ρ - 1) // i ∉ finA} ↦
          (eqv f).2 x = targetB x)).card = l := by
    intro f
    dsimp only [pred, targetA, targetB, eqv]
    have hcardA :
        ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, f ⟨k - 1, hk⟩ = 0)).card =
        (Finset.univ.filter (fun x : {i : Fin (ρ - 1) // i ∈ finA} ↦ f x.1 = 0)).card := by
      refine Finset.card_bij
        (fun k hk ↦ ⟨⟨k - 1, by
            rw [Finset.mem_filter, indexSetA, Finset.mem_filter, Finset.mem_Ico] at hk
            omega⟩, by
            rw [Finset.mem_filter, indexSetA, Finset.mem_filter, Finset.mem_Ico] at hk
            obtain ⟨⟨⟨hk1, _⟩, hndiv⟩, _, _⟩ := hk
            dsimp only [finA]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa only [Nat.sub_add_cancel hk1] using hndiv⟩) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        obtain ⟨_, _, hfk⟩ := hk
        exact ⟨Finset.mem_univ _, hfk⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_filter, indexSetA, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
        obtain ⟨⟨⟨hk₁_1, _⟩, _⟩, _, _⟩ := hk₁
        obtain ⟨⟨⟨hk₂_1, _⟩, _⟩, _, _⟩ := hk₂
        have h1 := congrArg (fun x : {i : Fin (ρ - 1) // i ∈ finA} ↦ x.1.1) heq
        dsimp only at h1
        omega
      · rintro ⟨⟨i, hi⟩, hmem⟩ hx
        rw [Finset.mem_filter] at hx
        dsimp only [finA] at hmem
        rw [Finset.mem_filter] at hmem
        have h1 : (i + 1) - 1 < ρ - 1 := by omega
        refine ⟨i + 1, ?_, by ext; simp⟩
        rw [Finset.mem_filter, indexSetA, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨⟨by omega, by omega⟩, hmem.2⟩, h1, hx.2⟩
    have hcardB :
        ((indexSetB ρ e).filter
          (fun k ↦ ∃ hk : k - 1 < ρ - 1, f ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card =
        (Finset.univ.filter (fun x : {i : Fin (ρ - 1) // i ∉ finA} ↦
          f x.1 = lam ^ (1 + 2 ^ (x.1.1 + 1)))).card := by
      refine Finset.card_bij
        (fun k hk ↦ ⟨⟨k - 1, by
            rw [Finset.mem_filter, indexSetB, Finset.mem_filter, Finset.mem_Ico] at hk
            omega⟩, by
            rw [Finset.mem_filter, indexSetB, Finset.mem_filter, Finset.mem_Ico] at hk
            obtain ⟨⟨⟨hk1, _⟩, hdiv⟩, _, _⟩ := hk
            dsimp only [finA]
            rw [Finset.mem_filter, not_and, not_not]
            intro _
            simpa only [Nat.sub_add_cancel hk1] using hdiv⟩) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        obtain ⟨hkB, _, hfk⟩ := hk
        rw [indexSetB, Finset.mem_filter, Finset.mem_Ico] at hkB
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [Nat.sub_add_cancel hkB.1.1]
        exact hfk
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_filter, indexSetB, Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
        obtain ⟨⟨⟨hk₁_1, _⟩, _⟩, _, _⟩ := hk₁
        obtain ⟨⟨⟨hk₂_1, _⟩, _⟩, _, _⟩ := hk₂
        have h1 := congrArg (fun x : {i : Fin (ρ - 1) // i ∉ finA} ↦ x.1.1) heq
        dsimp only at h1
        omega
      · rintro ⟨⟨i, hi⟩, hmem⟩ hx
        rw [Finset.mem_filter] at hx
        dsimp only [finA] at hmem
        rw [Finset.mem_filter, not_and, not_not] at hmem
        have h1 : (i + 1) - 1 < ρ - 1 := by omega
        refine ⟨i + 1, ?_, by ext; simp⟩
        rw [Finset.mem_filter, indexSetB, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨⟨by omega, by omega⟩, hmem (Finset.mem_univ _)⟩, h1, hx.2⟩
    rw [hcardA, hcardB]
    rfl
  have hfun_card :
      (Finset.univ.filter pred).card =
        (Nat.choose (ρ - 1 - (ρ - 1) / e) j * (2 ^ (e * m) - 1) ^ (ρ - 1 - (ρ - 1) / e - j)) *
        (Nat.choose ((ρ - 1) / e) l * (2 ^ (e * m) - 1) ^ ((ρ - 1) / e - l)) := by
    let FA := Finset.univ.filter (fun gA : {i : Fin (ρ - 1) // i ∈ finA} → GF2 (e * m) ↦
      (Finset.univ.filter (fun x ↦ gA x = targetA x)).card = j)
    let FB := Finset.univ.filter (fun gB : {i : Fin (ρ - 1) // i ∉ finA} → GF2 (e * m) ↦
      (Finset.univ.filter (fun x ↦ gB x = targetB x)).card = l)
    have hbij_prod : (Finset.univ.filter pred).card = (FA ×ˢ FB).card := by
      refine Finset.card_bij (fun f _ ↦ eqv f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, hpred_iff] at hf
        rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.2⟩⟩
      · intro f₁ _ f₂ _ heq; exact eqv.injective heq
      · intro g hg
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hg
        refine ⟨eqv.symm g, ?_, eqv.apply_symm_apply g⟩
        rw [Finset.mem_filter, hpred_iff, eqv.apply_symm_apply]
        exact ⟨Finset.mem_univ _, hg.1.2, hg.2.2⟩
    rw [hbij_prod, Finset.card_product]
    have hFA : FA.card =
        Nat.choose (ρ - 1 - (ρ - 1) / e) j * (2 ^ (e * m) - 1) ^ (ρ - 1 - (ρ - 1) / e - j) := by
      rw [card_fun_eq_target targetA j, Fintype.card_coe, hfinA_card, card_gf2 (by nlinarith)]
    have hFB : FB.card =
        Nat.choose ((ρ - 1) / e) l * (2 ^ (e * m) - 1) ^ ((ρ - 1) / e - l) := by
      rw [card_fun_eq_target targetB l, hfinA_compl_card, card_gf2 (by nlinarith)]
    rw [hFA, hFB]
  rw [hprod_card, hfun_card]
  have hexp_eq :
      (ρ - 1 - (ρ - 1) / e - j) + ((ρ - 1) / e - l) = ρ - 1 - j - l := by
    have hdiv_le : (ρ - 1) / e ≤ ρ - 1 := Nat.div_le_self _ _
    omega
  calc
    2 ^ (e * m) *
        ((ρ - 1 - (ρ - 1) / e).choose j * (2 ^ (e * m) - 1) ^ (ρ - 1 - (ρ - 1) / e - j) *
          (((ρ - 1) / e).choose l * (2 ^ (e * m) - 1) ^ ((ρ - 1) / e - l)))
      = (ρ - 1 - (ρ - 1) / e).choose j * ((ρ - 1) / e).choose l * 2 ^ (e * m) *
          ((2 ^ (e * m) - 1) ^ (ρ - 1 - (ρ - 1) / e - j) *
            (2 ^ (e * m) - 1) ^ ((ρ - 1) / e - l)) := by ring
    _ = (ρ - 1 - (ρ - 1) / e).choose j * ((ρ - 1) / e).choose l * 2 ^ (e * m) *
          (2 ^ (e * m) - 1) ^ (ρ - 1 - j - l) := by rw [← pow_add, hexp_eq]

end TheoremTwoCount

end

end Papers.arxiv_1101_3398
