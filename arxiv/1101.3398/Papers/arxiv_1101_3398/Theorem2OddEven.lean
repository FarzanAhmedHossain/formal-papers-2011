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

public import Papers.arxiv_1101_3398.Theorem2LinearSpan

/-!
# Linear Span Formula `LS_{j, l}(ρ)` for Odd and Even `m` (Theorem 2 `(1)`)

This module proves the linear span formulas of Theorem 2 `(1)` in Wenping Ma
(`arXiv:1101.3398v1`, Section 3.2) for Family `ℒ`:
- `familyL_linearSpan_of_odd`: for `n = e * m` with `m` odd,
  `LS(s(λ₀, Λ, t)) = n * ((m - 1) / 2 + ρ - ⌊(ρ - 1) / e⌋ - j - l)`.
- `familyL_linearSpan_of_even`: for `n = e * m` with `m` even, the half-period partial trace term
  in `P(x)` contributes `e * (m / 2)`, giving
  `LS(s(λ₀, Λ, t)) = n * (m / 2 + ρ - 1 - ⌊(ρ - 1) / e⌋ - j - l) + e * (m / 2)`.
- `familyL_linearSpan`: unified rational statement over `ℚ` proving
  `(LS(s(λ₀, Λ, t)) : ℚ) = n * ((m - 1) / 2 + ρ - 1 - ⌊(ρ - 1) / e⌋ + 1 - j - l)`
  for all `m ≥ 2` (both odd and even `m`).
- `card_familyL_seq_with_linearSpan_pattern`: combines `familyL_injective`,
  `familyL_linearSpan_count`, and `familyL_linearSpan` to give the exact sequence count and
  linear span of the matching subset of Family `ℒ`.

## Main declarations

- `Papers.arxiv_1101_3398.familyL_linearSpan_of_odd`.
- `Papers.arxiv_1101_3398.familyL_linearSpan_of_even`.
- `Papers.arxiv_1101_3398.familyL_linearSpan`.
- `Papers.arxiv_1101_3398.card_familyL_seq_with_linearSpan_pattern`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 3.2, Theorem 2 `(1)` (`LS_{j,l}(\rho)`): `familyL_linearSpan`,
    `familyL_linearSpan_of_odd`, `familyL_linearSpan_of_even`,
    `card_familyL_seq_with_linearSpan_pattern`.

## Formalization notes

- See `Theorem2LinearSpan.lean` and `Errata.lean` for the literal `A` set-builder index typo
  (`main.tex:343`) and the literal `B` cancellation condition `λ_i = \bar{λ}` (`main.tex:352`
  vs `\bar{λ}^{2^i + 1}` at `main.tex:370`).
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section TheoremTwoOddAndEven

private lemma modTwo_teichmullerGen_ne_zero_oe (n : ℕ) :
    modTwo n (teichmullerGen n) ≠ 0 := by
  rw [modTwo_teichmullerGen]; exact Units.ne_zero _

private lemma modTwo_teichmullerGen_pow_period_oe {n : ℕ} (hn : 1 ≤ n) :
    (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
  have h1 : (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1 + 1) =
      (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) * modTwo n (teichmullerGen n) := pow_succ _ _
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, gf2_pow_two_pow (by omega : n ≠ 0)] at h1
  exact mul_right_cancel₀ (modTwo_teichmullerGen_ne_zero_oe n) (h1.symm.trans (one_mul _).symm)

private lemma modTwo_one_add_two_mul_teichmullerTwo {n : ℕ} (a : GF2 n) :
    modTwo n (1 + 2 * teichmullerTwo a) ≠ 0 := by
  have h2 : modTwo n 2 = 0 := (map_ofNat (modTwo n) 2).trans CharTwo.two_eq_zero
  rw [map_add, map_one, map_mul, h2, zero_mul, add_zero]
  exact one_ne_zero

private lemma modTwo_teichmullerTwo_mul_pow_oe {n : ℕ} (a : GF2 n) (k : ℕ) :
    modTwo n (teichmullerTwo a * teichmullerGen n ^ k) =
      a * (modTwo n (teichmullerGen n)) ^ k := by
  rw [map_mul, map_pow, modTwo_teichmullerTwo]

private lemma gfAbsTraceZ2_add_oe (n : ℕ) (x y : GF2 n) :
    gfAbsTraceZ2 n (x + y) = gfAbsTraceZ2 n x + gfAbsTraceZ2 n y := by
  rw [gfAbsTraceZ2_def, gfAbsTraceZ2_def, gfAbsTraceZ2_def]
  exact gfPartialTraceZ2_add (gfAbsTrace_eq_zero_or_one n x) (gfAbsTrace_eq_zero_or_one n y)

private lemma index_filter_card_bounds {e m ρ j l : ℕ} (he : 1 ≤ e) (hρ1 : 1 ≤ ρ)
    (lam : GF2 (e * m)) (p : LParams e m ρ)
    (hj : ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j)
    (hl : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l) :
    j ≤ ρ - 1 - (ρ - 1) / e ∧ l ≤ (ρ - 1) / e := by
  refine ⟨?_, ?_⟩
  · rw [← hj, ← card_indexSetA he hρ1]; exact Finset.card_filter_le _ _
  · rw [← hl, ← card_indexSetB he hρ1]; exact Finset.card_filter_le _ _

/-- **Theorem 2 `(1)` (odd `m`)**: for `n = e * m` with `2 ≤ e`, `2 ≤ m`, `Odd m`, `1 ≤ ρ < n / 2`,
and `lam : GF2 n` with `lam ^ (2 ^ e) = lam`, `lam ≠ 0`, if `j` indices in `A` have
`p.2 ⟨k - 1, _⟩ = 0` and `l` indices in `B` have `p.2 ⟨k - 1, _⟩ = lam ^ (1 + 2 ^ k)`, then
`LS(s(λ₀, Λ, t)) = n * ((m - 1) / 2 + ρ - ⌊(ρ - 1) / e⌋ - j - l)`. -/
theorem familyL_linearSpan_of_odd {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (he : 2 ≤ e) (hm : 2 ≤ m) (hm_odd : Odd m) (hρ1 : 1 ≤ ρ) (hρ2 : ρ < (e * m) / 2)
    {lam : GF2 (e * m)} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (p : LParams e m ρ) {j l : ℕ}
    (hj : ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j)
    (hl : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l) :
    linearSpan (familyLSeq e m ρ lam p) =
      (e * m) * ((m - 1) / 2 + ρ - (ρ - 1) / e - j - l) := by
  classical
  let n := e * m
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  let α := modTwo n (teichmullerGen n)
  let r_half := (m - 1) / 2
  have hm_eq : m = 2 * r_half + 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    dsimp only [r_half]; omega
  let cB : ℕ → GF2 n := fun k ↦
    if hk : k - 1 < ρ - 1 then p.2 ⟨k - 1, hk⟩ + lam ^ (1 + 2 ^ k) else 0
  let cA : ℕ → GF2 n := fun k ↦
    if hk : k - 1 < ρ - 1 then p.2 ⟨k - 1, hk⟩ else 0
  let J_tail : Finset ℕ := (Finset.Icc 1 r_half).filter (fun s ↦ ρ ≤ e * s)
  let cTail : ℕ → GF2 n := fun s ↦ lam ^ (1 + 2 ^ (e * s))
  let γ_idx : ℕ ⊕ ℕ → GF2 n := fun x ↦
    match x with
    | Sum.inl k => α ^ (1 + 2 ^ k)
    | Sum.inr s => α ^ (1 + 2 ^ (e * s))
  let coeff_idx : ℕ ⊕ ℕ → GF2 n := fun x ↦
    match x with
    | Sum.inl k => if e ∣ k then cB k else cA k
    | Sum.inr s => cTail s
  let S_all : Finset (ℕ ⊕ ℕ) :=
    ((Finset.Ico 1 ρ).image Sum.inl) ∪ (J_tail.image Sum.inr)
  let u : ZMod (2 ^ n - 1) → ZMod 2 := fun t ↦
    ∑ x ∈ S_all, gfPartialTraceZ2 n n (coeff_idx x * (γ_idx x) ^ t.val)
  have hseq_eq : familyLSeq e m ρ lam p =
      fun t : ZMod (2 ^ n - 1) ↦
        grAbsTrace n ((1 + 2 * teichmullerTwo p.1) * teichmullerGen n ^ t.val) +
          twoMulOfZ2 (u t) := by
    ext t
    rw [familyLSeq_def, two_mul_quadFormP_eq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hm_odd))]
    have hsum_k :
        (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
          grAbsTrace n (teichmullerTwo (p.2 k) *
            (teichmullerGen n ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) =
        twoMulOfZ2 (∑ k ∈ Finset.Ico 1 ρ,
          gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val) +
          ∑ s ∈ (Finset.Icc 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) := by
      have hfin_eq :
          (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
            grAbsTrace n (teichmullerTwo (p.2 k) *
              (teichmullerGen n ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) =
          twoMulOfZ2 (∑ k ∈ Finset.Ico 1 ρ,
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)) := by
        rw [Finset.mul_sum, twoMulOfZ2_sum]
        refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
        · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.succ_pos _, Nat.add_lt_of_lt_sub k.2⟩
        · intro k₁ _ k₂ _ heq; ext; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩
        · intro k _
          have hk_lt : (k.1 + 1) - 1 < ρ - 1 := by omega
          rw [two_mul_grAbsTrace, map_mul, map_pow, map_pow, modTwo_teichmullerTwo,
            twoMulOfZ2_gfAbsTraceZ2]
          dsimp only [cA, α]
          simp only [hk_lt, ↓reduceDIte]
          have hfin : (⟨(k.1 + 1) - 1, hk_lt⟩ : Fin (ρ - 1)) = k := by ext; simp
          rw [hfin, ← pow_mul, mul_comm t.val _, pow_mul]
      rw [hfin_eq]
      congr 1
      have hsplit_ico := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ρ) (fun k ↦ e ∣ k)
        (fun k ↦ gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val))
      have hsplit_ico2 := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ρ) (fun k ↦ e ∣ k)
        (fun k ↦ gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val))
      have hB_bij :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cB k * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)) +
          ∑ s ∈ (Finset.Icc 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
        have hbij_sum :
            (∑ s ∈ (Finset.Icc 1 r_half).filter (fun s ↦ e * s < ρ),
              gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) =
            ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
              gfAbsTraceZ2 n (lam ^ (1 + 2 ^ k) * (α ^ (1 + 2 ^ k)) ^ t.val) := by
          refine Finset.sum_nbij' (fun s ↦ e * s) (fun k ↦ k / e) ?_ ?_ ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_filter, Finset.mem_Icc] at hs
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by nlinarith, hs.2⟩, dvd_mul_right e s⟩
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_Ico] at hk
            obtain ⟨⟨hk1, hkρ⟩, q, rfl⟩ := hk
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hq
              · simp at hk1
              · exact hq
            have hq_le : q ≤ r_half := by
              have h2eq : 2 * q < m := by
                have : 2 * (e * q) < e * m := by omega
                exact Nat.lt_of_mul_lt_mul_left (by linarith : e * (2 * q) < e * m)
              omega
            rw [Finset.mem_filter, Finset.mem_Icc, Nat.mul_div_cancel_left q (by omega : 0 < e)]
            exact ⟨⟨hq1, hq_le⟩, hkρ⟩
          · intro s _; exact Nat.mul_div_cancel_left s (by omega : 0 < e)
          · intro k hk
            rw [Finset.mem_filter] at hk
            obtain ⟨q, rfl⟩ := hk.2
            rw [Nat.mul_div_cancel_left q (by omega : 0 < e)]
          · intro s _; rfl
        rw [hbij_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        have hk_lt : k - 1 < ρ - 1 := by omega
        rw [← gfAbsTraceZ2_add_oe, ← add_mul]
        dsimp only [cB, cA]
        simp only [hk_lt, ↓reduceDIte]
      have h1_congr :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cB k * (α ^ (1 + 2 ^ k)) ^ t.val) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hk).2 h)]
      have h2_congr :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
            gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hk).2)]
      rw [← hsplit_ico2, h1_congr, h2_congr, hB_bij, ← hsplit_ico]
      rw [add_right_comm _ _ (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
          gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hsum_quad :
        twoMulOfGF2 (∑ s ∈ Finset.Icc 1 r_half,
          gfAbsTrace n ((modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^
            (2 ^ (e * s) + 1))) =
        twoMulOfZ2 ((∑ s ∈ (Finset.Icc 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) +
          ∑ s ∈ J_tail,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) := by
      have hsplit_icc :
          (∑ s ∈ (Finset.Icc 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) +
          ∑ s ∈ J_tail,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) =
          ∑ s ∈ Finset.Icc 1 r_half,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
        have hnot_eq : (Finset.Icc 1 r_half).filter (fun s ↦ ¬ e * s < ρ) = J_tail := by
          ext s; simp only [J_tail, Finset.mem_filter, not_lt]
        rw [← hnot_eq]
        exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 r_half)
          (fun s ↦ e * s < ρ)
          (fun s ↦ gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val))
      rw [hsplit_icc, twoMulOfGF2_sum_gfAbsTrace, twoMulOfZ2_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← twoMulOfZ2_gfAbsTraceZ2]
      congr 1
      rw [modTwo_teichmullerTwo_mul_pow_oe, mul_pow, ← pow_mul, mul_comm t.val _, pow_mul,
        add_comm _ 1, pow_mul]
    have hhalf_eq : m / 2 = (m - 1) / 2 := by
      obtain ⟨k, rfl⟩ := hm_odd
      omega
    dsimp only [r_half] at hsum_k hsum_quad
    dsimp only
    rw [hhalf_eq, add_assoc, hsum_k, hsum_quad, ← twoMulOfZ2_add]
    congr 1
    dsimp only [u, S_all]
    have hdisj_sum : Disjoint ((Finset.Ico 1 ρ).image Sum.inl) (J_tail.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨s, _, hcontra⟩ := Finset.mem_image.mp hx2
      cases hcontra
    rw [Finset.sum_union hdisj_sum,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have h1 :
        (∑ k ∈ Finset.Ico 1 ρ,
          gfPartialTraceZ2 n n (coeff_idx (Sum.inl k) * (γ_idx (Sum.inl k)) ^ t.val)) =
        ∑ k ∈ Finset.Ico 1 ρ,
          gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [coeff_idx, γ_idx]
      rw [← gfAbsTraceZ2_def]
    have h2 :
        (∑ s ∈ J_tail,
          gfPartialTraceZ2 n n (coeff_idx (Sum.inr s) * (γ_idx (Sum.inr s)) ^ t.val)) =
        ∑ s ∈ J_tail,
          gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [coeff_idx, γ_idx, cTail]
      rw [← gfAbsTraceZ2_def]
    rw [h1, h2]
    congr 1
    have hcancel : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := fun a b c ↦ by
      rw [add_assoc a b, ← add_assoc b b c, CharTwo.add_self_eq_zero, zero_add]
    exact hcancel _ _ _
  rw [hseq_eq]
  have hc0_ne : modTwo n (1 + 2 * teichmullerTwo p.1) ≠ 0 :=
    modTwo_one_add_two_mul_teichmullerTwo p.1
  let S_nz := S_all.filter (fun x ↦ coeff_idx x ≠ 0)
  let M : Polynomial (ZMod 2) := ∏ x ∈ S_nz, minpoly (ZMod 2) (γ_idx x)
  have hS_deg : ∀ x ∈ S_all, (minpoly (ZMod 2) (γ_idx x)).natDegree = n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx1
      rw [Finset.mem_Ico] at hk
      exact natDegree_minpoly_pow_one_add_two_pow_lt_half hk.1 (by omega)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
      dsimp only [J_tail] at hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      have h1 : 1 ≤ e * s := by nlinarith [hs.1.1]
      have h2 : 2 * (e * s) < n := by
        dsimp only [n]; rw [hm_eq]; nlinarith [hs.1.2]
      exact natDegree_minpoly_pow_one_add_two_pow_lt_half h1 h2
  have hS_distinct : ∀ x ∈ S_all, ∀ y ∈ S_all, x ≠ y →
      minpoly (ZMod 2) (γ_idx x) ≠ minpoly (ZMod 2) (γ_idx y) := by
    let expOf : ℕ ⊕ ℕ → ℕ := fun x ↦ match x with | Sum.inl k => k | Sum.inr s => e * s
    have hexp_props : ∀ x ∈ S_all, 1 ≤ expOf x ∧ 2 * expOf x ≤ n ∧
        γ_idx x = α ^ (1 + 2 ^ expOf x) := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx1
        rw [Finset.mem_Ico] at hk
        dsimp only [expOf]
        exact ⟨hk.1, by omega, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
        dsimp only [J_tail] at hs
        rw [Finset.mem_filter, Finset.mem_Icc] at hs
        refine ⟨by dsimp only [expOf]; nlinarith [hs.1.1], ?_, rfl⟩
        dsimp only [n, expOf]; rw [hm_eq]; nlinarith [hs.1.2]
    have hexp_inj : ∀ x ∈ S_all, ∀ y ∈ S_all, expOf x = expOf y → x = y := by
      intro x hx y hy heq
      rw [Finset.mem_union] at hx hy
      rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
      · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy1
        dsimp only [expOf] at heq; rw [heq]
      · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy2
        dsimp only [J_tail] at hs₂
        rw [Finset.mem_Ico] at hk₁; rw [Finset.mem_filter] at hs₂
        dsimp only [expOf] at heq; omega
      · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx2
        obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy1
        dsimp only [J_tail] at hs₁
        rw [Finset.mem_filter] at hs₁; rw [Finset.mem_Ico] at hk₂
        dsimp only [expOf] at heq; omega
      · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hx2
        obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hy2
        dsimp only [expOf] at heq
        have hs_eq : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
        rw [hs_eq]
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hx3⟩ := hexp_props x hx
    obtain ⟨hy1, hy2, hy3⟩ := hexp_props y hy
    rw [hx3, hy3]
    exact minpoly_pow_one_add_two_pow_ne hx1 hy1 hx2 hy2
      (fun heq ↦ hxy (hexp_inj x hx y hy heq))
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun x _ ↦ minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hγ_period : ∀ x ∈ S_all, (γ_idx x) ^ (2 ^ n - 1) = 1 := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
      dsimp only [γ_idx]
      rw [← pow_mul, mul_comm, pow_mul, modTwo_teichmullerGen_pow_period_oe hn, one_pow]
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx2
      dsimp only [γ_idx]
      rw [← pow_mul, mul_comm, pow_mul, modTwo_teichmullerGen_pow_period_oe hn, one_pow]
  have hM_char : IsCharacteristicPolyGF2 u M := by
    have hu_eq : u = fun t : ZMod (2 ^ n - 1) ↦
        ∑ x ∈ S_nz, gfPartialTraceZ2 n n (coeff_idx x * (γ_idx x) ^ t.val) := by
      ext t
      dsimp only [u, S_nz]
      rw [← Finset.sum_filter_add_sum_filter_not S_all (fun x ↦ coeff_idx x ≠ 0)]
      have hzero : (∑ x ∈ S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0),
          gfPartialTraceZ2 n n (coeff_idx x * (γ_idx x) ^ t.val)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hc0 : coeff_idx x = 0 := not_ne_iff.mp (Finset.mem_filter.mp hx).2
        rw [hc0, zero_mul, gfPartialTraceZ2_zero]
      rw [hzero, add_zero]
    rw [hu_eq]
    exact isCharacteristicPolyGF2_prod_minpoly S_nz (fun _ ↦ n) γ_idx coeff_idx
      (fun x hx ↦ hγ_period x (Finset.mem_filter.mp hx).1)
      (fun x _ k ↦ gf2_pow_two_pow (by omega : n ≠ 0) _)
  have hM_cop : IsCoprime (minpoly (ZMod 2) α) M := by
    refine IsCoprime.prod_right fun x hx ↦ ?_
    have hx' := (Finset.mem_filter.mp hx).1
    have hirr : Irreducible (minpoly (ZMod 2) α) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
    have hirr2 : Irreducible (minpoly (ZMod 2) (γ_idx x)) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (γ_idx x))
    refine hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have heq := Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral α))
      (minpoly.monic (Algebra.IsIntegral.isIntegral (γ_idx x)))
      ((hirr2.dvd_iff.mp hdvd).resolve_left hirr.not_isUnit).symm
    rw [Finset.mem_union] at hx'
    rcases hx' with hx1 | hx2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx1
      rw [Finset.mem_Ico] at hk
      exact minpoly_pow_one_add_two_pow_ne_gen hk.1 (by omega) heq.symm
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
      dsimp only [J_tail] at hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      refine minpoly_pow_one_add_two_pow_ne_gen (by nlinarith [hs.1.1]) ?_ heq.symm
      dsimp only [n]; rw [hm_eq]; nlinarith [hs.1.2]
  have hM_min : ∀ g : Polynomial (ZMod 2), IsCharacteristicPolyGF2 u g → M ∣ g := by
    intro g hg
    refine prod_minpoly_minimal_of_distinct S_nz (fun _ ↦ n) γ_idx coeff_idx
      (fun _ _ ↦ hn)
      (fun x hx ↦ hγ_period x (Finset.mem_filter.mp hx).1)
      (fun x _ ↦ gf2_pow_two_pow (by omega : n ≠ 0) _)
      (fun x hx ↦ hS_deg x (Finset.mem_filter.mp hx).1)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ mem_adjoin_of_natDegree_minpoly_eq hn (hS_deg x (Finset.mem_filter.mp hx).1) _)
      (fun x hx y hy hxy ↦
        hS_distinct x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
      ?_
    convert hg using 2 with t
    dsimp only [u, S_nz]
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun x ↦ coeff_idx x ≠ 0)]
    have hzero : (∑ x ∈ S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0),
        gfPartialTraceZ2 n n (coeff_idx x * (γ_idx x) ^ t.val)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hc0 : coeff_idx x = 0 := not_ne_iff.mp (Finset.mem_filter.mp hx).2
      rw [hc0, zero_mul, gfPartialTraceZ2_zero]
    rw [hzero, add_zero]
  rw [linearSpan_grAbsTrace_add_twoMulOfZ2 hn hc0_ne u hM_monic hM_char hM_cop hM_min]
  have hM_deg : M.natDegree = S_nz.card * n := by
    dsimp only [M]
    rw [Polynomial.natDegree_prod _ _ fun x _ ↦
      (minpoly.monic (Algebra.IsIntegral.isIntegral (γ_idx x))).ne_zero]
    rw [Finset.sum_congr rfl fun x hx ↦ hS_deg x (Finset.mem_filter.mp hx).1,
      Finset.sum_const, smul_eq_mul]
  have hSnz_card : S_nz.card = r_half + ρ - 1 - (ρ - 1) / e - j - l := by
    have hsplit1 : S_nz.card + (S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0)).card = S_all.card :=
      Finset.card_filter_add_card_filter_not (s := S_all) (p := fun x ↦ coeff_idx x ≠ 0)
    have hSall_card : S_all.card = (ρ - 1) + J_tail.card := by
      dsimp only [S_all]
      have hdisj : Disjoint ((Finset.Ico 1 ρ).image Sum.inl) (J_tail.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨s, _, hcontra⟩ := Finset.mem_image.mp hx2
        cases hcontra
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Nat.card_Ico]
    have hJtail_card : J_tail.card + (ρ - 1) / e = r_half := by
      have hpart :
          ((Finset.Icc 1 r_half).filter (fun s ↦ ρ ≤ e * s)).card +
            ((Finset.Icc 1 r_half).filter (fun s ↦ ¬ ρ ≤ e * s)).card =
          (Finset.Icc 1 r_half).card :=
        Finset.card_filter_add_card_filter_not
          (s := Finset.Icc 1 r_half) (p := fun s ↦ ρ ≤ e * s)
      have hIcc_card : (Finset.Icc 1 r_half).card = r_half := by rw [Nat.card_Icc]; omega
      have hhead_card :
          ((Finset.Icc 1 r_half).filter (fun s ↦ ¬ ρ ≤ e * s)).card = (ρ - 1) / e := by
        rw [← card_indexSetB (by omega : 1 ≤ e) hρ1]
        refine Finset.card_bij (fun s _ ↦ e * s) ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_Icc] at hs
          rw [mem_indexSetB, Finset.mem_Ico]
          exact ⟨⟨by nlinarith [hs.1.1], by omega⟩, dvd_mul_right e s⟩
        · intro s₁ _ s₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
        · intro k hk
          rw [mem_indexSetB, Finset.mem_Ico] at hk
          obtain ⟨⟨hk1, hkρ⟩, q, rfl⟩ := hk
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hq
            · simp at hk1
            · exact hq
          have hq_le : q ≤ r_half := by
            have h2eq : 2 * q < m := by
              have : 2 * (e * q) < e * m := by omega
              exact Nat.lt_of_mul_lt_mul_left (by linarith : e * (2 * q) < e * m)
            omega
          refine ⟨q, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hq1, hq_le⟩, by omega⟩
      dsimp only [J_tail]
      omega
    have hzero_card : (S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0)).card = j + l := by
      let Z_A := (indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)
      let Z_B := (indexSetB ρ e).filter
        (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))
      have hzero_eq : S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0) = (Z_A ∪ Z_B).image Sum.inl := by
        ext x
        simp only [S_all, Finset.mem_filter, not_ne_iff, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hx_mem, hc0⟩
          rcases hx_mem with ⟨k, hk, rfl⟩ | ⟨s, _, rfl⟩
          · rw [Finset.mem_Ico] at hk
            have hk_lt : k - 1 < ρ - 1 := by omega
            refine ⟨k, ?_, rfl⟩
            dsimp only [coeff_idx] at hc0
            split_ifs at hc0 with hdiv
            · right
              dsimp only [Z_B]
              rw [Finset.mem_filter, mem_indexSetB, Finset.mem_Ico]
              refine ⟨⟨⟨hk.1, hk.2⟩, hdiv⟩, hk_lt, ?_⟩
              dsimp only [cB] at hc0
              simp only [hk_lt, ↓reduceDIte] at hc0
              exact CharTwo.add_eq_zero.mp hc0
            · left
              dsimp only [Z_A]
              rw [Finset.mem_filter, mem_indexSetA, Finset.mem_Ico]
              refine ⟨⟨⟨hk.1, hk.2⟩, hdiv⟩, hk_lt, ?_⟩
              dsimp only [cA] at hc0
              simp only [hk_lt, ↓reduceDIte] at hc0
              exact hc0
          · dsimp only [coeff_idx, cTail] at hc0
            exact absurd hc0 (pow_ne_zero _ hlam0)
        · rintro ⟨k, hk, rfl⟩
          rcases hk with hkA | hkB
          · dsimp only [Z_A] at hkA
            rw [Finset.mem_filter, mem_indexSetA, Finset.mem_Ico] at hkA
            obtain ⟨⟨⟨hk1, hkρ⟩, hndiv⟩, hk_lt, hp0⟩ := hkA
            refine ⟨Or.inl ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkρ⟩, rfl⟩, ?_⟩
            dsimp only [coeff_idx, cA]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndiv)]
            simp only [hk_lt, ↓reduceDIte]
            exact hp0
          · dsimp only [Z_B] at hkB
            rw [Finset.mem_filter, mem_indexSetB, Finset.mem_Ico] at hkB
            obtain ⟨⟨⟨hk1, hkρ⟩, hdiv⟩, hk_lt, hplam⟩ := hkB
            refine ⟨Or.inl ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkρ⟩, rfl⟩, ?_⟩
            dsimp only [coeff_idx, cB]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h)]
            simp only [hk_lt, ↓reduceDIte]
            rw [hplam, CharTwo.add_self_eq_zero]
      have hdisj_Z : Disjoint Z_A Z_B := by
        refine Finset.disjoint_left.mpr fun k hkA hkB ↦ ?_
        dsimp only [Z_A, Z_B] at hkA hkB
        rw [Finset.mem_filter, mem_indexSetA] at hkA
        rw [Finset.mem_filter, mem_indexSetB] at hkB
        exact hkA.1.2 hkB.1.2
      rw [hzero_eq, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_union_of_disjoint hdisj_Z]
      exact congrArg₂ (· + ·) hj hl
    have hc1 : S_nz.card + (j + l) = (ρ - 1) + J_tail.card := by
      rw [← hzero_card, ← hSall_card, hsplit1]
    generalize S_nz.card = a at hc1 ⊢
    generalize J_tail.card = b at hc1 hJtail_card
    generalize (ρ - 1) / e = q at hJtail_card ⊢
    omega
  rw [hM_deg, hSnz_card]
  dsimp only [n, r_half]
  obtain ⟨hle_j, hle_l⟩ := index_filter_card_bounds (by omega : 1 ≤ e) hρ1 lam p hj hl
  have hdiv_le : (ρ - 1) / e ≤ ρ - 1 := Nat.div_le_self _ _
  have hr1 : 1 ≤ (m - 1) / 2 := by
    obtain ⟨k, rfl⟩ := hm_odd
    omega
  have hq_le_r : (ρ - 1) / e ≤ (m - 1) / 2 := by
    obtain ⟨k, rfl⟩ := hm_odd
    have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hdiv2]
    have hmul : e * (2 * k + 1) < 2 * ((k + 1) * e) := by nlinarith
    have hlt_mul : ρ - 1 < (k + 1) * e := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < e)).mpr hlt_mul)
  have hcard_eq : 1 + ((m - 1) / 2 + ρ - 1 - (ρ - 1) / e - j - l) =
      (m - 1) / 2 + ρ - (ρ - 1) / e - j - l := by
    have hnat : ∀ a b c d f : ℕ,
        1 ≤ a → 1 ≤ b → c ≤ a → d ≤ b - 1 - c → f ≤ c → c ≤ b - 1 →
        1 + (a + b - 1 - c - d - f) = a + b - c - d - f :=
      fun a b c d f _ _ _ _ _ _ ↦ by omega
    exact hnat _ _ _ _ _ hr1 hρ1 hq_le_r hle_j hle_l hdiv_le
  calc e * m + ((m - 1) / 2 + ρ - 1 - (ρ - 1) / e - j - l) * (e * m)
      = (e * m) * (1 + ((m - 1) / 2 + ρ - 1 - (ρ - 1) / e - j - l)) := by ring
    _ = (e * m) * ((m - 1) / 2 + ρ - (ρ - 1) / e - j - l) := by rw [hcard_eq]

/-- **Theorem 2 `(1)` (even `m`)**: for `n = e * m` with `2 ≤ e`, `2 ≤ m`, `Even m`,
`1 ≤ ρ < n / 2`, and `lam : GF2 n` with `lam ^ (2 ^ e) = lam`, `lam ≠ 0`, the middle half-period
trace term in `P(x)` contributes `e * (m / 2)`, giving
`LS(s(λ₀, Λ, t)) = n * (m / 2 + ρ - 1 - ⌊(ρ - 1) / e⌋ - j - l) + e * (m / 2)`. -/
theorem familyL_linearSpan_of_even {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (he : 2 ≤ e) (hm : 2 ≤ m) (hm_even : Even m) (hρ1 : 1 ≤ ρ) (hρ2 : ρ < (e * m) / 2)
    {lam : GF2 (e * m)} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (p : LParams e m ρ) {j l : ℕ}
    (hj : ((indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j)
    (hl : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l) :
    linearSpan (familyLSeq e m ρ lam p) =
      (e * m) * (m / 2 + ρ - 1 - (ρ - 1) / e - j - l) + e * (m / 2) := by
  classical
  obtain ⟨r_half, rfl⟩ := even_iff_two_dvd.mp hm_even
  have hm_even' : Even (2 * r_half) := even_two_mul r_half
  let n := e * (2 * r_half)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  let α := modTwo n (teichmullerGen n)
  have hr_half_pos : 1 ≤ r_half := by omega
  have hρ_lt_half : ρ < e * r_half := by
    have hdiv2 : (e * (2 * r_half)) / 2 = e * r_half := by
      rw [show e * (2 * r_half) = 2 * (e * r_half) by ring, Nat.mul_div_right _ (by decide)]
    omega
  have hlam_pow_ej : ∀ s : ℕ, lam ^ (2 ^ (e * s)) = lam := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hlam_sub]
  let cB : ℕ → GF2 n := fun k ↦
    if hk : k - 1 < ρ - 1 then p.2 ⟨k - 1, hk⟩ + lam ^ (1 + 2 ^ k) else 0
  let cA : ℕ → GF2 n := fun k ↦
    if hk : k - 1 < ρ - 1 then p.2 ⟨k - 1, hk⟩ else 0
  let J_tail : Finset ℕ := (Finset.Ico 1 r_half).filter (fun s ↦ ρ ≤ e * s)
  let cTail : ℕ → GF2 n := fun s ↦ lam ^ (1 + 2 ^ (e * s))
  let deg_idx : Option (ℕ ⊕ ℕ) → ℕ := fun x ↦
    match x with
    | none => e * r_half
    | some _ => n
  let γ_idx : Option (ℕ ⊕ ℕ) → GF2 n := fun x ↦
    match x with
    | none => α ^ (1 + 2 ^ (e * r_half))
    | some (Sum.inl k) => α ^ (1 + 2 ^ k)
    | some (Sum.inr s) => α ^ (1 + 2 ^ (e * s))
  let coeff_idx : Option (ℕ ⊕ ℕ) → GF2 n := fun x ↦
    match x with
    | none => lam ^ 2
    | some (Sum.inl k) => if e ∣ k then cB k else cA k
    | some (Sum.inr s) => cTail s
  let S_full : Finset (ℕ ⊕ ℕ) :=
    ((Finset.Ico 1 ρ).image Sum.inl) ∪ (J_tail.image Sum.inr)
  let S_all : Finset (Option (ℕ ⊕ ℕ)) := insert none (S_full.image some)
  let u : ZMod (2 ^ n - 1) → ZMod 2 := fun t ↦
    ∑ x ∈ S_all, gfPartialTraceZ2 (deg_idx x) n (coeff_idx x * (γ_idx x) ^ t.val)
  have hseq_eq : familyLSeq e (2 * r_half) ρ lam p =
      fun t : ZMod (2 ^ n - 1) ↦
        grAbsTrace n ((1 + 2 * teichmullerTwo p.1) * teichmullerGen n ^ t.val) +
          twoMulOfZ2 (u t) := by
    ext t
    rw [familyLSeq_def, two_mul_quadFormP_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hm_even' h)]
    have hsum_k :
        (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
          grAbsTrace n (teichmullerTwo (p.2 k) *
            (teichmullerGen n ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) =
        twoMulOfZ2 (∑ k ∈ Finset.Ico 1 ρ,
          gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val) +
          ∑ s ∈ (Finset.Ico 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) := by
      have hfin_eq :
          (2 : ZMod 4) * ∑ k : Fin (ρ - 1),
            grAbsTrace n (teichmullerTwo (p.2 k) *
              (teichmullerGen n ^ t.val) ^ (1 + 2 ^ (k.1 + 1))) =
          twoMulOfZ2 (∑ k ∈ Finset.Ico 1 ρ,
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)) := by
        rw [Finset.mul_sum, twoMulOfZ2_sum]
        refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
        · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.succ_pos _, Nat.add_lt_of_lt_sub k.2⟩
        · intro k₁ _ k₂ _ heq; ext; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩
        · intro k _
          have hk_lt : (k.1 + 1) - 1 < ρ - 1 := by omega
          rw [two_mul_grAbsTrace, map_mul, map_pow, map_pow, modTwo_teichmullerTwo,
            twoMulOfZ2_gfAbsTraceZ2]
          dsimp only [cA, α]
          simp only [hk_lt, ↓reduceDIte]
          have hfin : (⟨(k.1 + 1) - 1, hk_lt⟩ : Fin (ρ - 1)) = k := by ext; simp
          rw [hfin, ← pow_mul, mul_comm t.val _, pow_mul]
      rw [hfin_eq]
      congr 1
      have hsplit_ico := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ρ) (fun k ↦ e ∣ k)
        (fun k ↦ gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val))
      have hsplit_ico2 := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 ρ) (fun k ↦ e ∣ k)
        (fun k ↦ gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val))
      have hB_bij :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cB k * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)) +
          ∑ s ∈ (Finset.Ico 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
        have hbij_sum :
            (∑ s ∈ (Finset.Ico 1 r_half).filter (fun s ↦ e * s < ρ),
              gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) =
            ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
              gfAbsTraceZ2 n (lam ^ (1 + 2 ^ k) * (α ^ (1 + 2 ^ k)) ^ t.val) := by
          refine Finset.sum_nbij' (fun s ↦ e * s) (fun k ↦ k / e) ?_ ?_ ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_filter, Finset.mem_Ico] at hs
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by nlinarith, hs.2⟩, dvd_mul_right e s⟩
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_Ico] at hk
            obtain ⟨⟨hk1, hkρ⟩, q, rfl⟩ := hk
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hq
              · simp at hk1
              · exact hq
            have hq_lt : q < r_half := Nat.lt_of_mul_lt_mul_left (by omega : e * q < e * r_half)
            rw [Finset.mem_filter, Finset.mem_Ico, Nat.mul_div_cancel_left q (by omega : 0 < e)]
            exact ⟨⟨hq1, hq_lt⟩, hkρ⟩
          · intro s _; exact Nat.mul_div_cancel_left s (by omega : 0 < e)
          · intro k hk
            rw [Finset.mem_filter] at hk
            obtain ⟨q, rfl⟩ := hk.2
            rw [Nat.mul_div_cancel_left q (by omega : 0 < e)]
          · intro s _; rfl
        rw [hbij_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        have hk_lt : k - 1 < ρ - 1 := by omega
        rw [← gfAbsTraceZ2_add_oe, ← add_mul]
        dsimp only [cB, cA]
        simp only [hk_lt, ↓reduceDIte]
      have h1_congr :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ e ∣ k),
            gfAbsTraceZ2 n (cB k * (α ^ (1 + 2 ^ k)) ^ t.val) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hk).2 h)]
      have h2_congr :
          (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
            gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val)) =
          ∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
            gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hk).2)]
      rw [← hsplit_ico2, h1_congr, h2_congr, hB_bij, ← hsplit_ico]
      rw [add_right_comm _ _ (∑ k ∈ (Finset.Ico 1 ρ).filter (fun k ↦ ¬ e ∣ k),
          gfAbsTraceZ2 n (cA k * (α ^ (1 + 2 ^ k)) ^ t.val)),
        add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hdiv2_r : (2 * r_half) / 2 = r_half := Nat.mul_div_right r_half (by decide)
    have hsum_quad :
        twoMulOfGF2 ((∑ s ∈ Finset.Ico 1 r_half,
            gfAbsTrace n ((modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^
              (2 ^ (e * s) + 1))) +
          gfPartialTrace (e * r_half) n
            ((modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^
              (2 ^ (e * r_half) + 1))) =
        twoMulOfZ2 ((∑ s ∈ (Finset.Ico 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) +
          (∑ s ∈ J_tail,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) +
          gfPartialTraceZ2 (e * r_half) n
            (lam ^ 2 * (α ^ (1 + 2 ^ (e * r_half))) ^ t.val)) := by
      have hsplit_ico :
          (∑ s ∈ (Finset.Ico 1 r_half).filter (fun s ↦ e * s < ρ),
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val)) +
          ∑ s ∈ J_tail,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) =
          ∑ s ∈ Finset.Ico 1 r_half,
            gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
        have hnot_eq : (Finset.Ico 1 r_half).filter (fun s ↦ ¬ e * s < ρ) = J_tail := by
          ext s; simp only [J_tail, Finset.mem_filter, not_lt]
        rw [← hnot_eq]
        exact Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 r_half)
          (fun s ↦ e * s < ρ)
          (fun s ↦ gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val))
      rw [hsplit_ico]
      have h01_a := sum_gfAbsTrace_eq_zero_or_one (Finset.Ico 1 r_half)
        (fun s ↦ (modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^ (2 ^ (e * s) + 1))
      have h01_b : gfPartialTrace (e * r_half) n
          ((modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^
            (2 ^ (e * r_half) + 1)) = 0 ∨
          gfPartialTrace (e * r_half) n
          ((modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val)) ^
            (2 ^ (e * r_half) + 1)) = 1 := by
        have hfix := pow_half_fixed_of_even (e := e) hm_even'
          (modTwo n (teichmullerTwo lam * teichmullerGen n ^ t.val))
        rw [hdiv2_r] at hfix
        exact gfPartialTrace_eq_zero_or_one_of_fixed hfix
      rw [twoMulOfGF2_add h01_a h01_b, twoMulOfZ2_add, twoMulOfZ2_sum,
        ← twoMulOfZ2_gfPartialTraceZ2 h01_b, twoMulOfGF2_sum_gfAbsTrace]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← twoMulOfZ2_gfAbsTraceZ2]
        congr 1
        rw [modTwo_teichmullerTwo_mul_pow_oe, mul_pow, ← pow_mul, mul_comm t.val _, pow_mul,
          add_comm _ 1, pow_mul]
      · congr 2
        rw [modTwo_teichmullerTwo_mul_pow_oe, mul_pow, ← pow_mul, mul_comm t.val _, pow_mul,
          add_comm _ 1, pow_add, pow_one, ← pow_mul, hlam_pow_ej r_half, ← sq, pow_mul]
    simp only [hdiv2_r]
    rw [add_assoc, hsum_k, hsum_quad, ← twoMulOfZ2_add]
    congr 1
    dsimp only [u, S_all, S_full]
    rw [Finset.sum_insert (by simp)]
    have hdisj_sum : Disjoint ((Finset.Ico 1 ρ).image Sum.inl) (J_tail.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨s, _, hcontra⟩ := Finset.mem_image.mp hx2
      cases hcontra
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
      Finset.sum_union hdisj_sum,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have h0 : gfPartialTraceZ2 (deg_idx none) n (coeff_idx none * (γ_idx none) ^ t.val) =
        gfPartialTraceZ2 (e * r_half) n (lam ^ 2 * (α ^ (1 + 2 ^ (e * r_half))) ^ t.val) := rfl
    have h1 :
        (∑ k ∈ Finset.Ico 1 ρ,
          gfPartialTraceZ2 (deg_idx (some (Sum.inl k))) n
            (coeff_idx (some (Sum.inl k)) * (γ_idx (some (Sum.inl k))) ^ t.val)) =
        ∑ k ∈ Finset.Ico 1 ρ,
          gfAbsTraceZ2 n ((if e ∣ k then cB k else cA k) * (α ^ (1 + 2 ^ k)) ^ t.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [deg_idx, coeff_idx, γ_idx]
      rw [← gfAbsTraceZ2_def]
    have h2 :
        (∑ s ∈ J_tail,
          gfPartialTraceZ2 (deg_idx (some (Sum.inr s))) n
            (coeff_idx (some (Sum.inr s)) * (γ_idx (some (Sum.inr s))) ^ t.val)) =
        ∑ s ∈ J_tail,
          gfAbsTraceZ2 n (lam ^ (1 + 2 ^ (e * s)) * (α ^ (1 + 2 ^ (e * s))) ^ t.val) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [deg_idx, coeff_idx, γ_idx, cTail]
      rw [← gfAbsTraceZ2_def]
    rw [h0, h1, h2]
    congr 1
    have hcancel : ∀ a b c d : ZMod 2, (a + b) + ((b + c) + d) = d + (a + c) := by
      intro a b c d; revert a b c d; decide
    exact hcancel _ _ _ _
  rw [hseq_eq]
  have hc0_ne : modTwo n (1 + 2 * teichmullerTwo p.1) ≠ 0 :=
    modTwo_one_add_two_mul_teichmullerTwo p.1
  let S_nz := S_all.filter (fun x ↦ coeff_idx x ≠ 0)
  let M : Polynomial (ZMod 2) := ∏ x ∈ S_nz, minpoly (ZMod 2) (γ_idx x)
  have hS_deg : ∀ x ∈ S_all, (minpoly (ZMod 2) (γ_idx x)).natDegree = deg_idx x := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx_some
    · dsimp only [deg_idx, γ_idx, α]
      have htmp := natDegree_minpoly_pow_one_add_two_pow_half
        (by nlinarith : 1 ≤ e * r_half)
      have hn_eq : 2 * (e * r_half) = n := by dsimp only [n]; ring
      rwa [hn_eq] at htmp
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_some
      rw [Finset.mem_union] at hy
      rcases hy with hy1 | hy2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy1
        rw [Finset.mem_Ico] at hk
        exact natDegree_minpoly_pow_one_add_two_pow_lt_half hk.1 (by omega)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
        dsimp only [J_tail] at hs
        rw [Finset.mem_filter, Finset.mem_Ico] at hs
        have h1 : 1 ≤ e * s := by nlinarith [hs.1.1]
        have h2 : 2 * (e * s) < n := by
          dsimp only [n]; nlinarith [hs.1.2]
        exact natDegree_minpoly_pow_one_add_two_pow_lt_half h1 h2
  have hS_distinct : ∀ x ∈ S_all, ∀ y ∈ S_all, x ≠ y →
      minpoly (ZMod 2) (γ_idx x) ≠ minpoly (ZMod 2) (γ_idx y) := by
    let expOf : Option (ℕ ⊕ ℕ) → ℕ := fun x ↦
      match x with
      | none => e * r_half
      | some (Sum.inl k) => k
      | some (Sum.inr s) => e * s
    have hexp_props : ∀ x ∈ S_all, 1 ≤ expOf x ∧ 2 * expOf x ≤ n ∧
        γ_idx x = α ^ (1 + 2 ^ expOf x) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx_some
      · refine ⟨by dsimp only [expOf]; nlinarith, ?_, rfl⟩
        dsimp only [n, expOf]; ring_nf; exact le_rfl
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_some
        rw [Finset.mem_union] at hy
        rcases hy with hy1 | hy2
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy1
          rw [Finset.mem_Ico] at hk
          dsimp only [expOf]
          exact ⟨hk.1, by omega, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
          dsimp only [J_tail] at hs
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          refine ⟨by dsimp only [expOf]; nlinarith [hs.1.1], ?_, rfl⟩
          dsimp only [n, expOf]; nlinarith [hs.1.2]
    have hexp_inj : ∀ x ∈ S_all, ∀ y ∈ S_all, expOf x = expOf y → x = y := by
      intro x hx y hy heq
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx_s <;> rcases hy with rfl | hy_s
      · rfl
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy_s
        rw [Finset.mem_union] at hy'
        rcases hy' with hy1 | hy2
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy1
          rw [Finset.mem_Ico] at hk
          dsimp only [expOf] at heq
          omega
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
          dsimp only [J_tail] at hs
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          dsimp only [expOf] at heq
          have hs_eq : r_half = s := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
          omega
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx_s
        rw [Finset.mem_union] at hx'
        rcases hx' with hx1 | hx2
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx1
          rw [Finset.mem_Ico] at hk
          dsimp only [expOf] at heq
          omega
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
          dsimp only [J_tail] at hs
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          dsimp only [expOf] at heq
          have hs_eq : s = r_half := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
          omega
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx_s
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy_s
        congr 1
        rw [Finset.mem_union] at hx' hy'
        rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2
        · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy1
          dsimp only [expOf] at heq; rw [heq]
        · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy2
          dsimp only [J_tail] at hs₂
          rw [Finset.mem_Ico] at hk₁; rw [Finset.mem_filter] at hs₂
          dsimp only [expOf] at heq; omega
        · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx2
          obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy1
          dsimp only [J_tail] at hs₁
          rw [Finset.mem_filter] at hs₁; rw [Finset.mem_Ico] at hk₂
          dsimp only [expOf] at heq; omega
        · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hx2
          obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hy2
          dsimp only [expOf] at heq
          have hs_eq : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
          rw [hs_eq]
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hx3⟩ := hexp_props x hx
    obtain ⟨hy1, hy2, hy3⟩ := hexp_props y hy
    rw [hx3, hy3]
    exact minpoly_pow_one_add_two_pow_ne hx1 hy1 hx2 hy2
      (fun heq ↦ hxy (hexp_inj x hx y hy heq))
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun x _ ↦ minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hγ_period : ∀ x ∈ S_all, (γ_idx x) ^ (2 ^ n - 1) = 1 := by
    intro x _
    cases x with
    | none =>
      dsimp only [γ_idx]
      rw [← pow_mul, mul_comm, pow_mul, modTwo_teichmullerGen_pow_period_oe hn, one_pow]
    | some y =>
      cases y <;> dsimp only [γ_idx] <;>
        rw [← pow_mul, mul_comm, pow_mul, modTwo_teichmullerGen_pow_period_oe hn, one_pow]
  have hM_char : IsCharacteristicPolyGF2 u M := by
    have hu_eq : u = fun t : ZMod (2 ^ n - 1) ↦
        ∑ x ∈ S_nz, gfPartialTraceZ2 (deg_idx x) n (coeff_idx x * (γ_idx x) ^ t.val) := by
      ext t
      dsimp only [u, S_nz]
      rw [← Finset.sum_filter_add_sum_filter_not S_all (fun x ↦ coeff_idx x ≠ 0)]
      have hzero : (∑ x ∈ S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0),
          gfPartialTraceZ2 (deg_idx x) n (coeff_idx x * (γ_idx x) ^ t.val)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hc0 : coeff_idx x = 0 := not_ne_iff.mp (Finset.mem_filter.mp hx).2
        rw [hc0, zero_mul, gfPartialTraceZ2_zero]
      rw [hzero, add_zero]
    rw [hu_eq]
    exact isCharacteristicPolyGF2_prod_minpoly S_nz deg_idx γ_idx coeff_idx
      (fun x hx ↦ hγ_period x (Finset.mem_filter.mp hx).1)
      (fun x hx k ↦ by
        have hfix : (γ_idx x) ^ (2 ^ deg_idx x) = γ_idx x := by
          have h2 : (γ_idx x) ^ (2 ^ (minpoly (ZMod 2) (γ_idx x)).natDegree) = γ_idx x :=
            pow_two_pow_eq_self_of_natDegree_minpoly rfl
          rwa [hS_deg x (Finset.mem_filter.mp hx).1] at h2
        rw [mul_pow, ← pow_mul, mul_comm k _, pow_mul, hfix]
        congr 1
        have hx' := (Finset.mem_filter.mp hx).1
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx_s
        · dsimp only [coeff_idx, deg_idx]
          rw [← pow_mul, mul_comm 2 _, pow_mul, hlam_pow_ej r_half]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_s
          dsimp only [deg_idx]
          exact gf2_pow_two_pow (by omega : n ≠ 0) _)
  have hM_cop : IsCoprime (minpoly (ZMod 2) α) M := by
    refine IsCoprime.prod_right fun x hx ↦ ?_
    have hx' := (Finset.mem_filter.mp hx).1
    have hirr : Irreducible (minpoly (ZMod 2) α) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
    have hirr2 : Irreducible (minpoly (ZMod 2) (γ_idx x)) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (γ_idx x))
    refine hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have heq := Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral α))
      (minpoly.monic (Algebra.IsIntegral.isIntegral (γ_idx x)))
      ((hirr2.dvd_iff.mp hdvd).resolve_left hirr.not_isUnit).symm
    rw [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx_s
    · refine minpoly_pow_one_add_two_pow_ne_gen (by nlinarith) ?_ heq.symm
      dsimp only [n]; ring_nf; exact le_rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx_s
      rw [Finset.mem_union] at hy
      rcases hy with hy1 | hy2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy1
        rw [Finset.mem_Ico] at hk
        exact minpoly_pow_one_add_two_pow_ne_gen hk.1 (by omega) heq.symm
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy2
        dsimp only [J_tail] at hs
        rw [Finset.mem_filter, Finset.mem_Ico] at hs
        refine minpoly_pow_one_add_two_pow_ne_gen (by nlinarith [hs.1.1]) ?_ heq.symm
        dsimp only [n]; nlinarith [hs.1.2]
  have hM_min : ∀ g : Polynomial (ZMod 2), IsCharacteristicPolyGF2 u g → M ∣ g := by
    intro g hg
    refine prod_minpoly_minimal_of_distinct S_nz deg_idx γ_idx coeff_idx
      (fun x _ ↦ by
        cases x <;> dsimp only [deg_idx]
        · exact Nat.mul_pos (by omega : 0 < e) (by omega : 0 < r_half)
        · exact hn)
      (fun x hx ↦ hγ_period x (Finset.mem_filter.mp hx).1)
      (fun x hx ↦ by
        have hfix : (γ_idx x) ^ (2 ^ deg_idx x) = γ_idx x := by
          have h2 : (γ_idx x) ^ (2 ^ (minpoly (ZMod 2) (γ_idx x)).natDegree) = γ_idx x :=
            pow_two_pow_eq_self_of_natDegree_minpoly rfl
          rwa [hS_deg x (Finset.mem_filter.mp hx).1] at h2
        exact hfix)
      (fun x hx ↦ hS_deg x (Finset.mem_filter.mp hx).1)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx ↦ by
        cases x with
        | none =>
          dsimp only [coeff_idx, γ_idx, α]
          exact mem_adjoin_pow_one_add_two_pow_half (by omega : 1 ≤ e) hr_half_pos hlam_sub
        | some y =>
          exact mem_adjoin_of_natDegree_minpoly_eq hn
            (hS_deg (some y) (Finset.mem_filter.mp hx).1) _)
      (fun x hx y hy hxy ↦
        hS_distinct x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
      ?_
    convert hg using 2 with t
    dsimp only [u, S_nz]
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun x ↦ coeff_idx x ≠ 0)]
    have hzero : (∑ x ∈ S_all.filter (fun x ↦ ¬ coeff_idx x ≠ 0),
        gfPartialTraceZ2 (deg_idx x) n (coeff_idx x * (γ_idx x) ^ t.val)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hc0 : coeff_idx x = 0 := not_ne_iff.mp (Finset.mem_filter.mp hx).2
      rw [hc0, zero_mul, gfPartialTraceZ2_zero]
    rw [hzero, add_zero]
  rw [linearSpan_grAbsTrace_add_twoMulOfZ2 hn hc0_ne u hM_monic hM_char hM_cop hM_min]
  have hnone_mem : none ∈ S_nz := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_insert_self _ _, pow_ne_zero 2 hlam0⟩
  let S_nz_some := S_nz.erase none
  have hM_deg : M.natDegree = S_nz_some.card * n + e * r_half := by
    dsimp only [M]
    rw [← Finset.mul_prod_erase S_nz _ hnone_mem, Polynomial.natDegree_mul
      (minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero
      (Polynomial.monic_prod_of_monic _ _ fun x _ ↦
        minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero,
      hS_deg none (Finset.mem_insert_self _ _)]
    have hprod_deg : (∏ x ∈ S_nz_some, minpoly (ZMod 2) (γ_idx x)).natDegree =
        S_nz_some.card * n := by
      rw [Polynomial.natDegree_prod _ _ fun x _ ↦
        (minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero]
      have hcongr : ∀ x ∈ S_nz_some, (minpoly (ZMod 2) (γ_idx x)).natDegree = n := by
        intro x hx
        have hx' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx_s
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_s
          exact hS_deg (some y) (Finset.mem_insert_of_mem hx_s)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    rw [hprod_deg]
    dsimp only [deg_idx]
    ring
  have hSnz_some_card : S_nz_some.card = r_half + ρ - 2 - (ρ - 1) / e - j - l := by
    have hS_full_nz : S_nz_some = (S_full.filter (fun y ↦ coeff_idx (some y) ≠ 0)).image some := by
      ext x
      simp only [S_nz_some, S_nz, S_all, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨hx_ne, rfl | ⟨y, hy, rfl⟩, hc⟩
        · exact absurd rfl hx_ne
        · exact ⟨y, ⟨hy, hc⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
        exact ⟨Option.some_ne_none y, Or.inr ⟨y, hy, rfl⟩, hc⟩
    rw [hS_full_nz, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hsplit1 :
        (S_full.filter (fun y ↦ coeff_idx (some y) ≠ 0)).card +
          (S_full.filter (fun y ↦ ¬ coeff_idx (some y) ≠ 0)).card = S_full.card :=
      Finset.card_filter_add_card_filter_not
        (s := S_full) (p := fun y ↦ coeff_idx (some y) ≠ 0)
    have hSfull_card : S_full.card = (ρ - 1) + J_tail.card := by
      dsimp only [S_full]
      have hdisj : Disjoint ((Finset.Ico 1 ρ).image Sum.inl) (J_tail.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨s, _, hcontra⟩ := Finset.mem_image.mp hx2
        cases hcontra
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Nat.card_Ico]
    have hJtail_card : J_tail.card + (ρ - 1) / e = r_half - 1 := by
      have hpart :
          ((Finset.Ico 1 r_half).filter (fun s ↦ ρ ≤ e * s)).card +
            ((Finset.Ico 1 r_half).filter (fun s ↦ ¬ ρ ≤ e * s)).card =
          (Finset.Ico 1 r_half).card :=
        Finset.card_filter_add_card_filter_not
          (s := Finset.Ico 1 r_half) (p := fun s ↦ ρ ≤ e * s)
      have hIco_card : (Finset.Ico 1 r_half).card = r_half - 1 := Nat.card_Ico 1 r_half
      have hhead_card :
          ((Finset.Ico 1 r_half).filter (fun s ↦ ¬ ρ ≤ e * s)).card = (ρ - 1) / e := by
        rw [← card_indexSetB (by omega : 1 ≤ e) hρ1]
        refine Finset.card_bij (fun s _ ↦ e * s) ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          rw [mem_indexSetB, Finset.mem_Ico]
          exact ⟨⟨Nat.mul_pos (by omega : 0 < e) (by omega : 0 < s), Nat.lt_of_not_ge hs.2⟩,
            dvd_mul_right e s⟩
        · intro s₁ _ s₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq
        · intro k hk
          rw [mem_indexSetB, Finset.mem_Ico] at hk
          obtain ⟨⟨hk1, hkρ⟩, q, rfl⟩ := hk
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hq
            · simp at hk1
            · exact hq
          have hq_lt : q < r_half := Nat.lt_of_mul_lt_mul_left (by omega : e * q < e * r_half)
          refine ⟨q, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hq1, hq_lt⟩, by omega⟩
      dsimp only [J_tail]
      rw [hhead_card, hIco_card] at hpart
      exact hpart
    have hzero_card : (S_full.filter (fun y ↦ ¬ coeff_idx (some y) ≠ 0)).card = j + l := by
      let Z_A := (indexSetA ρ e).filter (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)
      let Z_B := (indexSetB ρ e).filter
        (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))
      have hzero_eq :
          S_full.filter (fun y ↦ ¬ coeff_idx (some y) ≠ 0) = (Z_A ∪ Z_B).image Sum.inl := by
        ext y
        rw [Finset.mem_filter, not_ne_iff]
        dsimp only [S_full]
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨hy_mem, hc0⟩
          rcases hy_mem with ⟨k, hk, rfl⟩ | ⟨s, _, rfl⟩
          · rw [Finset.mem_Ico] at hk
            have hk_lt : k - 1 < ρ - 1 := by omega
            refine ⟨k, ?_, rfl⟩
            rw [Finset.mem_union]
            dsimp only [coeff_idx] at hc0
            split_ifs at hc0 with hdiv
            · right
              dsimp only [Z_B]
              rw [Finset.mem_filter, mem_indexSetB, Finset.mem_Ico]
              refine ⟨⟨⟨hk.1, hk.2⟩, hdiv⟩, hk_lt, ?_⟩
              dsimp only [cB] at hc0
              split_ifs at hc0
              exact CharTwo.add_eq_zero.mp hc0
            · left
              dsimp only [Z_A]
              rw [Finset.mem_filter, mem_indexSetA, Finset.mem_Ico]
              refine ⟨⟨⟨hk.1, hk.2⟩, hdiv⟩, hk_lt, ?_⟩
              dsimp only [cA] at hc0
              split_ifs at hc0
              exact hc0
          · dsimp only [coeff_idx, cTail] at hc0
            exact absurd hc0 (pow_ne_zero _ hlam0)
        · rintro ⟨k, hk, rfl⟩
          rw [Finset.mem_union] at hk
          rcases hk with hkA | hkB
          · dsimp only [Z_A] at hkA
            rw [Finset.mem_filter, mem_indexSetA, Finset.mem_Ico] at hkA
            obtain ⟨⟨⟨hk1, hkρ⟩, hndiv⟩, hk_lt, hp0⟩ := hkA
            refine ⟨Or.inl ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkρ⟩, rfl⟩, ?_⟩
            dsimp only [coeff_idx, cA]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndiv)]
            split_ifs
            exact hp0
          · dsimp only [Z_B] at hkB
            rw [Finset.mem_filter, mem_indexSetB, Finset.mem_Ico] at hkB
            obtain ⟨⟨⟨hk1, hkρ⟩, hdiv⟩, hk_lt, hplam⟩ := hkB
            refine ⟨Or.inl ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkρ⟩, rfl⟩, ?_⟩
            dsimp only [coeff_idx, cB]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h)]
            split_ifs
            rw [hplam, CharTwo.add_self_eq_zero]
      have hdisj_Z : Disjoint Z_A Z_B := by
        refine Finset.disjoint_left.mpr fun k hkA hkB ↦ ?_
        dsimp only [Z_A, Z_B] at hkA hkB
        rw [Finset.mem_filter, mem_indexSetA] at hkA
        rw [Finset.mem_filter, mem_indexSetB] at hkB
        exact hkA.1.2 hkB.1.2
      rw [hzero_eq, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_union_of_disjoint hdisj_Z]
      exact congrArg₂ (· + ·) hj hl
    have hc1 :
        (S_full.filter (fun y ↦ coeff_idx (some y) ≠ 0)).card + (j + l) =
          (ρ - 1) + J_tail.card := by
      rw [← hzero_card, ← hSfull_card, hsplit1]
    generalize (S_full.filter (fun y ↦ coeff_idx (some y) ≠ 0)).card = a at hc1 ⊢
    generalize J_tail.card = b at hc1 hJtail_card
    generalize (ρ - 1) / e = q at hJtail_card ⊢
    have h_arith : a = r_half + ρ - 2 - q - j - l := by
      revert a b q j l r_half ρ
      intro _ _ _ _ _ _ _ hc1 hJtail_card
      omega
    exact h_arith
  rw [hM_deg, hSnz_some_card]
  dsimp only [n]
  have hdiv2_r : (2 * r_half) / 2 = r_half := Nat.mul_div_right r_half (by decide)
  rw [hdiv2_r]
  obtain ⟨hle_j, hle_l⟩ := index_filter_card_bounds (by omega : 1 ≤ e) hρ1 lam p hj hl
  have hdiv_le : (ρ - 1) / e ≤ ρ - 1 := Nat.div_le_self _ _
  have hq_lt_rhalf : (ρ - 1) / e < r_half :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < e)).mpr (by rw [mul_comm]; omega)
  have hcard_eq : 1 + (r_half + ρ - 2 - (ρ - 1) / e - j - l) =
      r_half + ρ - 1 - (ρ - 1) / e - j - l := by
    have hnat : ∀ a b c d f : ℕ,
        1 ≤ a → 1 ≤ b → c < a → d ≤ b - 1 - c → f ≤ c → c ≤ b - 1 →
        1 + (a + b - 2 - c - d - f) = a + b - 1 - c - d - f :=
      fun a b c d f _ _ _ _ _ _ ↦ by omega
    exact hnat _ _ _ _ _ hr_half_pos hρ1 hq_lt_rhalf hle_j hle_l hdiv_le
  calc e * (2 * r_half) + ((r_half + ρ - 2 - (ρ - 1) / e - j - l) * (e * (2 * r_half)) +
        e * r_half)
      = (e * (2 * r_half)) * (1 + (r_half + ρ - 2 - (ρ - 1) / e - j - l)) + e * r_half := by ring
    _ = (e * (2 * r_half)) * (r_half + ρ - 1 - (ρ - 1) / e - j - l) + e * r_half := by
          rw [hcard_eq]

/-- **Theorem 2 `(1)` (unified formula for all `m ≥ 2`)**: for `n = e * m` with `2 ≤ e`,
`2 ≤ m`, `1 ≤ ρ < n / 2`, and `lam : GF2 n` with `lam ^ (2 ^ e) = lam`, `lam ≠ 0`,
`LS_{j, l}(ρ) = n * ((m - 1) / 2 + ρ - 1 - ⌊(ρ - 1) / e⌋ + 1 - j - l)` in `ℚ` when `j`
coordinates on `A` equal `0` and `l` coordinates on `B` equal `lam ^ (1 + 2 ^ k)`. -/
theorem familyL_linearSpan {e m ρ : ℕ} [NeZero (2 ^ (e * m) - 1)]
    (he : 2 ≤ e) (hm : 2 ≤ m) (hρ1 : 1 ≤ ρ) (hρ2 : ρ < (e * m) / 2)
    {lam : GF2 (e * m)} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (p : LParams e m ρ) {j l : ℕ}
    (hj : ((indexSetA ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j)
    (hl : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l) :
    (linearSpan (familyLSeq e m ρ lam p) : ℚ) =
      ((e * m : ℕ) : ℚ) *
        (((m : ℚ) - 1) / 2 + ρ - 1 - (((ρ - 1) / e : ℕ) : ℚ) + 1 - j - l) := by
  obtain ⟨hle_j, hle_l⟩ := index_filter_card_bounds (by omega : 1 ≤ e) hρ1 lam p hj hl
  have hdiv_le : (ρ - 1) / e ≤ ρ - 1 := Nat.div_le_self _ _
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rw [familyL_linearSpan_of_even he hm hm_even hρ1 hρ2 hlam_sub hlam0 p hj hl]
    obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hm_even
    have hr1 : 1 ≤ r := by omega
    have hdiv2 : 2 * r / 2 = r := Nat.mul_div_right r (by decide)
    rw [hdiv2]
    have hq_lt_r : (ρ - 1) / e < r := by
      have hdiv2' : (e * (2 * r)) / 2 = e * r := by
        rw [show e * (2 * r) = 2 * (e * r) by ring, Nat.mul_div_right _ (by decide)]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < e)).mpr (by rw [mul_comm]; omega)
    have h1 : 1 ≤ r + ρ := by omega
    have h2 : (ρ - 1) / e ≤ r + ρ - 1 := by omega
    have h3 : j ≤ r + ρ - 1 - (ρ - 1) / e := by omega
    have h4 : l ≤ r + ρ - 1 - (ρ - 1) / e - j := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h4, Nat.cast_sub h3, Nat.cast_sub h2,
      Nat.cast_sub h1]
    push_cast
    ring
  · rw [familyL_linearSpan_of_odd he hm hm_odd hρ1 hρ2 hlam_sub hlam0 p hj hl]
    obtain ⟨r, rfl⟩ := hm_odd
    have hdiv2 : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hdiv2]
    have hq_le_r : (ρ - 1) / e ≤ r := by
      have hmul : e * (2 * r + 1) < 2 * ((r + 1) * e) := by nlinarith
      have hlt_mul : ρ - 1 < (r + 1) * e := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < e)).mpr hlt_mul)
    have h1 : (ρ - 1) / e ≤ r + ρ := by omega
    have h2 : j ≤ r + ρ - (ρ - 1) / e := by omega
    have h3 : l ≤ r + ρ - (ρ - 1) / e - j := by omega
    rw [Nat.cast_mul, Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring

/-- **Theorem 2 `(1)` (combined sequence count and linear span)**: for `n = e * m` with `2 ≤ e`,
`2 ≤ m`, `1 ≤ ρ < n / 2`, `lam : GF2 n` satisfying `lam ^ (2 ^ e) = lam` and `lam ≠ 0`,
`j ≤ |A|`, and `l ≤ |B|`, the subset of Family `ℒ` sequences whose parameters have `j` zeros
on `A` and `l` matches `lam ^ (1 + 2 ^ k)` on `B` has cardinality
`C(|A|, j) * C(|B|, l) * 2 ^ n * (2 ^ n - 1) ^ (ρ - 1 - j - l)`, and every sequence in it has
linear span `n * ((m - 1) / 2 + ρ - 1 - ⌊(ρ - 1) / e⌋ + 1 - j - l)` in `ℚ`. -/
theorem card_familyL_seq_with_linearSpan_pattern {e m ρ j l : ℕ}
    (he : 2 ≤ e) (hm : 2 ≤ m) (hρ1 : 1 ≤ ρ) (hρ2 : ρ < (e * m) / 2)
    [Fintype (GF2 (e * m))] [DecidableEq (QuadriphaseSeq (2 ^ (e * m) - 1))]
    {lam : GF2 (e * m)} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (hj : j ≤ ρ - 1 - (ρ - 1) / e) (hl : l ≤ (ρ - 1) / e) :
    let matching : Finset (LParams e m ρ) :=
      Finset.univ.filter (fun p : LParams e m ρ ↦
        ((indexSetA ρ e).filter
          (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = j ∧
        ((indexSetB ρ e).filter
          (fun k ↦ ∃ hk : k - 1 < ρ - 1,
            p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = l);
    (matching.image (familyLSeq e m ρ lam)).card =
        Nat.choose (ρ - 1 - (ρ - 1) / e) j * Nat.choose ((ρ - 1) / e) l *
          2 ^ (e * m) * (2 ^ (e * m) - 1) ^ (ρ - 1 - j - l) ∧
      ∀ s ∈ matching.image (familyLSeq e m ρ lam),
        (linearSpan s : ℚ) =
          ((e * m : ℕ) : ℚ) *
            (((m : ℚ) - 1) / 2 + ρ - 1 - (((ρ - 1) / e : ℕ) : ℚ) + 1 - j - l) := by
  intro matching
  have : NeZero (2 ^ (e * m) - 1) := by
    have h4 : 4 ≤ 2 ^ (e * m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by nlinarith : 2 ≤ e * m)
    exact ⟨by omega⟩
  have hinj : Function.Injective (familyLSeq e m ρ lam) := by
    intro p q hpq
    rw [← familyL_some e m ρ lam p, ← familyL_some e m ρ lam q] at hpq
    exact Option.some.inj (familyL_injective he hm hρ1 hρ2 lam hpq)
  refine ⟨?_, ?_⟩
  · dsimp only [matching]
    rw [Finset.card_image_of_injective _ hinj]
    exact familyL_linearSpan_count (by omega) (by omega) hρ1 hj hl lam
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    dsimp only [matching] at hp
    rw [Finset.mem_filter] at hp
    exact familyL_linearSpan he hm hρ1 hρ2 hlam_sub hlam0 p hp.2.1 hp.2.2

end TheoremTwoOddAndEven

end

end Papers.arxiv_1101_3398
