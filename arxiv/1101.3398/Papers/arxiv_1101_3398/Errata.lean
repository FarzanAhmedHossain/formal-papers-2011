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

public import Papers.arxiv_1101_3398.ErrataAnalysis

/-!
# Intended-Domain Non-Vacuity and Formalized Statement Discrepancies

This module establishes intended-domain non-vacuity for the standing hypotheses of Wenping Ma
(`arXiv:1101.3398v1`, `main.tex:165-167`) and formalizes the four statement discrepancies
between the compiled paper text and the underlying theorems:

1. **Non-vacuity**:
   - `exists_validHalfSet_nonzero`: constructs a valid half-set `G ⊆ GF(2^n)` with `0 ∉ G`.
   - `intendedDomain_nonvacuous_witness`: joint satisfiability witness at
     `(e, m, l, ρ) = (2, 2, 1, 1)` verifying `card_familyL_index = 17`, `IsValidHalfSet 4 G`,
     `0 ∉ G`, `card_familyW_index = 16`, `linearSpan (familyLSeq 2 2 1 lam p) = 6`, and
     `η ∈ G` with `linearSpan (familyWUSeq 2 1 lam η) = 6` and
     `linearSpan (familyWVSeq 2 1 lam η) = 8`.
2. **Theorem 2 `(1)` literal `A` and `B` discrepancies (`main.tex:343-354` vs `370`)**:
   - `erratum_theorem2_literal_A_empty`: at `e = 2, m = 3, ρ = 2`, the literal set-builder
     for `A` starting at `k = 1` evaluates to `∅`, omitting `1 ∈ indexSetA 2 2` and breaking
     `Δ = A ∪ B`.
   - `erratum_theorem2_literal_B_condition`: at `e = 2, m = 5, ρ = 3`, `n = 10`, `lam = α ^ 341`,
     requiring `λ_2 = lam` gives `30` under the literal formula, whereas actual trace
     cancellation requires `λ_2 = lam ^ 5 = lam ^ 2 ≠ lam` and `linearSpan = 40 ≠ 30`.
3. **Theorem 3 odd-`e` half-integer exponent (`main.tex:471-476`)**:
   - `erratum_theorem3_odd_e_half_exponent` and `erratum_theorem3_odd_e_witness`: for odd
     `e ≥ 3` (`e = 3, l = 1, n = 6, lam = α ^ 9`), Case `(2)` nontrivial correlations satisfy
     `(R + 1).re ≠ 0 ∧ (R + 1).im ≠ 0`, lying outside
     `{-1, -1 ± 2^{n/2}, -1 ± 2^{n/2} ω, -1 ± 2^{(n+e)/2}, -1 ± 2^{(n+e)/2} ω}`.
4. **Theorem 4 `(3)` & `(4)` missing `0` and odd-`e` half-integer exponent (`main.tex:524-541`)**:
   - `erratum_theorem4_cross_corr_zero_occurs` and `erratum_theorem4_cross_corr_zero_witness`:
     for every `2 ≤ e, 1 ≤ l`, valid `lam`, valid half-set `G`, and `η₂ ∈ G`, there exist
     `η₁ ∈ G`, odd `τ_odd ≠ 2^n - 1`, and even `τ_ev ≠ 0` with `R_{u_{η₁}, v_{η₂}}(τ) = 0`,
     disproving `{± 2^{n/2 + 1} ω, ± 2^{(n+e)/2 + 1} ω}`.
   - `erratum_theorem4_odd_e_half_exponent` and `erratum_theorem4_odd_e_witness`: for odd
     `e ≥ 3` (`e = 3, l = 1, n = 6, lam = α ^ 9`), Case `(2)` nonzero `ς` yields both odd
     `τ_odd ≠ 2^n - 1` and even `τ_ev ≠ 0` with `R_{u_{η₁}, u_{η₂}}(τ)` outside
     `{-2, -2 ± 2^{n/2 + 1}, -2 ± 2^{(n+e)/2 + 1}}`.

## Main declarations

- `Papers.arxiv_1101_3398.exists_validHalfSet_nonzero`,
  `Papers.arxiv_1101_3398.intendedDomain_nonvacuous_witness`.
- `Papers.arxiv_1101_3398.erratum_theorem2_literal_A_empty`,
  `Papers.arxiv_1101_3398.erratum_theorem2_literal_B_condition`.
- `Papers.arxiv_1101_3398.erratum_theorem3_odd_e_half_exponent`,
  `Papers.arxiv_1101_3398.erratum_theorem3_odd_e_witness`.
- `Papers.arxiv_1101_3398.erratum_theorem4_cross_corr_zero_occurs`,
  `Papers.arxiv_1101_3398.erratum_theorem4_cross_corr_zero_witness`,
  `Papers.arxiv_1101_3398.erratum_theorem4_odd_e_half_exponent`,
  `Papers.arxiv_1101_3398.erratum_theorem4_odd_e_witness`.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section NonVacuity

/-- For every `1 ≤ n`, there exists a valid half-set `G ⊆ GF(2^n)` with `0 ∉ G`, obtained as
`{x : GF2 n | tr_1^n(x₀ * x) = 1}` where `tr_1^n(x₀) = 1`. -/
theorem exists_validHalfSet_nonzero {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : Finset (GF2 n), IsValidHalfSet n G ∧ (0 : GF2 n) ∉ G := by
  obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
  exact ⟨_, isValidHalfSet_oneTrace hn hx₀⟩

/-- Joint satisfiability witness for all standing hypotheses (`main.tex:165-167, 482`) at
`(e, m, l, ρ) = (2, 2, 1, 1)` (`n = 4`), `lam = α ^ 5`, and `p = (0, Fin.elim0)`:
`lam ^ 4 = lam`, `lam ≠ 0, 1`, valid half-set `G` of `GF(2^4)` with `0 ∉ G`, `|ℒ| = 17`,
`|𝒲| = 16`, `LS(s_p) = 6`, and `η ∈ G` with `LS(u_η) = 6`, `LS(v_η) = 8`. -/
theorem intendedDomain_nonvacuous_witness :
    ∃ (lam : GF2 4) (p : LParams 2 2 1) (G : Finset (GF2 4)),
      lam ^ (2 ^ 2) = lam ∧ lam ≠ 0 ∧ lam ≠ 1 ∧ IsValidHalfSet 4 G ∧ (0 : GF2 4) ∉ G ∧
        Fintype.card (Option (LParams 2 2 1)) = 17 ∧
        Fintype.card (G × Bool) = 16 ∧
        linearSpan (familyLSeq 2 2 1 lam p) = 6 ∧
        (∃ η ∈ G, linearSpan (familyWUSeq 2 1 lam η) = 6 ∧
          linearSpan (familyWVSeq 2 1 lam η) = 8) := by
  classical
  have : NeZero (2 ^ (2 * 2) - 1) := ⟨by decide⟩
  have : NeZero (2 * (2 ^ (2 * (2 * 1)) - 1)) := ⟨by decide⟩
  let α := modTwo 4 (teichmullerGen 4)
  let lam : GF2 4 := α ^ 5
  let p : LParams 2 2 1 := (0, Fin.elim0)
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hα15 : α ^ 15 = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 4) 15).mpr (by decide)
  have hlam_sub : lam ^ (2 ^ 2) = lam := by
    dsimp only [lam]
    calc
      (α ^ 5) ^ (2 ^ 2) = α ^ 20 := by ring
      _ = α ^ 15 * α ^ 5 := by ring
      _ = α ^ 5 := by rw [hα15, one_mul]
  have hlam0 : lam ≠ 0 := pow_ne_zero 5 hα0
  have hlam1 : lam ≠ 1 := by
    intro h
    dsimp only [lam, α] at h
    rw [modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 4) 5] at h
    revert h; decide
  obtain ⟨G, hG, h0G⟩ := exists_validHalfSet_nonzero (n := 4) (by omega)
  refine ⟨lam, p, G, hlam_sub, hlam0, hlam1, hG, h0G, ?_, ?_, ?_, ?_⟩
  · rw [card_familyL_index 2 2 1 (by omega) (by omega) (by omega)]
    norm_num
  · rw [card_familyW_index (e := 2) (l := 1) (by omega) (by omega) hG]
    norm_num
  · have hj : ((indexSetA 1 2).filter
        (fun k ↦ ∃ hk : k - 1 < 1 - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = 0 := by
      have hA : indexSetA 1 2 = ∅ := by
        ext k; simp only [mem_indexSetA, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hA, Finset.filter_empty, Finset.card_empty]
    have hl : ((indexSetB 1 2).filter
        (fun k ↦ ∃ hk : k - 1 < 1 - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = 0 := by
      have hB : indexSetB 1 2 = ∅ := by
        ext k; simp only [mem_indexSetB, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hB, Finset.filter_empty, Finset.card_empty]
    have hls := familyL_linearSpan_of_even (e := 2) (m := 2) (ρ := 1) (by omega) (by omega)
      (by decide) (by omega) (by omega) hlam_sub hlam0 p hj hl
    simpa only [Nat.zero_sub] using hls
  · have hG_ne : G.Nonempty := Finset.card_pos.mp (by rw [hG.card]; decide)
    obtain ⟨η, hη⟩ := hG_ne
    refine ⟨η, hη, ?_, ?_⟩
    · rw [familyWUSeq_linearSpan (e := 2) (l := 1) (by omega) (by omega) hlam_sub hlam0 η]
    · rw [familyWVSeq_linearSpan (e := 2) (l := 1) (by omega) (by omega) hlam_sub hlam0 η]

end NonVacuity

section Theorem2Errata

/-- **Erratum 1a (`main.tex:343`, literal set-builder for `A`)**:
For `(e, m, ρ) = (2, 3, 2)` (`2 ≤ e`, `2 ≤ m`, `1 ≤ ρ < (e * m) / 2`), the paper defines
`A = {k * e + r : 1 ≤ k ≤ ⌊(ρ - 1) / e⌋, 0 < r < e}`, starting at `k = 1` instead of `k = 0`.
That makes literal `A_lit = ∅`, omitting `1 ∈ indexSetA 2 2` and falsifying `Δ = A ∪ B`. -/
theorem erratum_theorem2_literal_A_empty :
    let e := 2
    let m := 3
    let ρ := 2
    2 ≤ e ∧ 2 ≤ m ∧ 1 ≤ ρ ∧ ρ < (e * m) / 2 ∧
      let A_lit := (Finset.Icc 1 ((ρ - 1) / e)).biUnion fun k ↦
        (Finset.Ioo 0 e).image fun r ↦ k * e + r
      A_lit = ∅ ∧ 1 ∈ indexSetA ρ e ∧ A_lit ∪ indexSetB ρ e ≠ Finset.Ico 1 ρ := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simp
  · rw [mem_indexSetA, Finset.mem_Ico]; decide
  · intro heq
    have h1 : 1 ∈ Finset.Ico 1 2 := by decide
    rw [← heq] at h1
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, mem_indexSetB,
      Finset.mem_Ico] at h1
    rcases h1 with ⟨k, hk, _⟩ | ⟨_, h21⟩
    · omega
    · revert h21; decide

/-- **Erratum 1b (`main.tex:349-354` vs `370`, literal `B` cancellation condition)**:
At `(e, m, ρ) = (2, 5, 3)` (`n = 10`, `B = {2}`), `lam = α ^ 341` (`lam ^ 4 = lam`,
`lam ≠ 0, 1`), and `p = (0, ![1, lam])`, `p.2 ⟨1, _⟩ = lam` counts `l_lit = 1` under Theorem 2
`(1)`'s stated condition `λ_i = \bar{λ}` (`main.tex:352`), predicting linear span `30`. Actual
trace cancellation requires `λ_2 = lam ^ (1 + 2^2) = lam ^ 2 ≠ lam` (`main.tex:370`), giving
`linearSpan = 40 ≠ 30`. -/
theorem erratum_theorem2_literal_B_condition :
    let e := 2
    let m := 5
    let ρ := 3
    let α := modTwo (e * m) (teichmullerGen (e * m))
    let lam := α ^ 341
    let p : LParams e m ρ := (0, fun k ↦ if k.1 = 0 then 1 else lam)
    2 ≤ e ∧ 2 ≤ m ∧ 1 ≤ ρ ∧ ρ < (e * m) / 2 ∧
      lam ^ (2 ^ e) = lam ∧ lam ≠ 0 ∧ lam ≠ 1 ∧
      ((indexSetA ρ e).filter
        (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = 0 ∧
      ((indexSetB ρ e).filter
        (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam)).card = 1 ∧
      linearSpan (familyLSeq e m ρ lam p) = 40 ∧
      ((e * m : ℕ) : ℚ) * (((m : ℚ) - 1) / 2 + ρ - 1 - (((ρ - 1) / e : ℕ) : ℚ) + 1 - 0 - 1) =
        30 ∧
      (linearSpan (familyLSeq e m ρ lam p) : ℚ) ≠ 30 := by
  classical
  have : NeZero (2 ^ (2 * 5) - 1) := ⟨by decide⟩
  let e := 2
  let m := 5
  let ρ := 3
  let α := modTwo (e * m) (teichmullerGen (e * m))
  let lam := α ^ 341
  let p : LParams e m ρ := (0, fun k ↦ if k.1 = 0 then 1 else lam)
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hα1023 : α ^ 1023 = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 10) 1023).mpr (by decide)
  have hlam_sub : lam ^ (2 ^ e) = lam := by
    dsimp only [lam, e]
    calc
      (α ^ 341) ^ (2 ^ 2) = α ^ 1364 := by ring
      _ = α ^ 1023 * α ^ 341 := by ring
      _ = α ^ 341 := by rw [hα1023, one_mul]
  have hlam0 : lam ≠ 0 := pow_ne_zero 341 hα0
  have hlam1 : lam ≠ 1 := by
    intro h
    dsimp only [lam, α, e, m] at h
    rw [modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 10) 341] at h
    revert h; decide
  have hlam_sq_ne : lam ≠ lam ^ (1 + 2 ^ 2) := by
    have hpow : lam ^ (1 + 2 ^ 2) = lam ^ 2 := by
      calc
        lam ^ (1 + 2 ^ 2) = lam * lam ^ (2 ^ 2) := by rw [pow_add, pow_one]
        _ = lam * lam := by rw [hlam_sub]
        _ = lam ^ 2 := by ring
    intro heq
    rw [hpow, sq] at heq
    have h1 : lam * 1 = lam * lam := (mul_one lam).trans heq
    exact hlam1 (mul_left_cancel₀ hlam0 h1).symm
  have hA : indexSetA ρ e = {1} := by
    ext k
    simp only [mem_indexSetA, Finset.mem_Ico, Finset.mem_singleton, ρ, e]
    omega
  have hB : indexSetB ρ e = {2} := by
    ext k
    simp only [mem_indexSetB, Finset.mem_Ico, Finset.mem_singleton, ρ, e]
    omega
  have hj : ((indexSetA ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = 0)).card = 0 := by
    rw [hA, Finset.filter_singleton]
    split_ifs with hc
    · rcases hc with ⟨hk, h0⟩
      simp only [p, ↓reduceIte] at h0
      exact absurd h0 one_ne_zero
    · simp
  have hl_lit : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam)).card = 1 := by
    rw [hB, Finset.filter_singleton]
    split_ifs with hc
    · simp
    · exact absurd ⟨by decide, by simp [p]⟩ hc
  have hl_true : ((indexSetB ρ e).filter
      (fun k ↦ ∃ hk : k - 1 < ρ - 1, p.2 ⟨k - 1, hk⟩ = lam ^ (1 + 2 ^ k))).card = 0 := by
    rw [hB, Finset.filter_singleton]
    split_ifs with hc
    · rcases hc with ⟨hk, h⟩
      simp only [p, show (2 - 1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact absurd h hlam_sq_ne
    · simp
  have hls : linearSpan (familyLSeq e m ρ lam p) = 40 := by
    have h := familyL_linearSpan_of_odd (e := e) (m := m) (ρ := ρ) (by omega) (by omega)
      ⟨2, by omega⟩ (by omega) (by omega) hlam_sub hlam0 p hj hl_true
    simpa [e, m, ρ] using h
  refine ⟨by omega, by omega, by omega, by omega, hlam_sub, hlam0, hlam1, hj, hl_lit, hls,
    by norm_num [e, m, ρ], ?_⟩
  rw [hls]
  norm_num

end Theorem2Errata

section Theorem3Errata

/-- **Erratum 2 (`main.tex:471-476`, odd-`e` half-integer exponent in Theorem 3)**:
For every odd `e ≥ 3`, `l ≥ 1`, and valid `lam : GF2 (e * (2 * l))`, there exist sequences
`i, j` in Family `𝒱` and a shift `τ` (`i ≠ j ∨ τ ≠ 0`) such that
`quadriphaseCorr (familyV e l lam i) (familyV e l lam j) τ` lies outside the literal 9-element
set `{-1, -1 ± 2^{n/2}, -1 ± 2^{n/2} ω, -1 ± 2^{(n+e)/2}, -1 ± 2^{(n+e)/2} ω}` claimed in
Theorem 3, because `(R + 1).re ≠ 0 ∧ (R + 1).im ≠ 0` while every literal value has
`(z + 1).re = 0 ∨ (z + 1).im = 0`. -/
theorem erratum_theorem3_odd_e_half_exponent {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (he : 2 ≤ e) (he_odd : Odd e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    let n : ℕ := e * (2 * l)
    let halfPow : ℂ := (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2)) : ℂ)
    ∃ (i j : Option (GF2 n)) (τ : ZMod (2 ^ n - 1)), (i ≠ j ∨ τ ≠ 0) ∧
      quadriphaseCorr (familyV e l lam i) (familyV e l lam j) τ ∉
        ({-1, -1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
          -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega,
          -1 + halfPow, -1 - halfPow,
          -1 + halfPow * omega, -1 - halfPow * omega} : Set ℂ) := by
  classical
  let n : ℕ := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  have : NeZero (2 * (2 ^ n - 1)) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩
  obtain ⟨δ, hδ0, hδ1, htrace⟩ := exists_case2_delta (by omega) hl hlam hlam0 hlam1
  let α := modTwo n (teichmullerGen n)
  obtain ⟨kδ, hkδ⟩ := exists_pow_modTwo_teichmullerGen hn hδ0
  let τ : ZMod (2 ^ n - 1) := (kδ.1 : ZMod (2 ^ n - 1))
  have hτ_val : τ.val = kδ.1 := ZMod.val_natCast_of_lt kδ.2
  have hτ0 : τ ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [hτ_val, ZMod.val_zero] at hv
    rw [hv, pow_zero] at hkδ
    exact hδ1 hkδ.symm
  have hα_τ : α ^ τ.val = δ := by dsimp only [α]; rw [hτ_val, hkδ]
  have hsum := varsigma_normSq_sum_eq (by omega) hl lam 0 δ
  have hne_all : ∃ γ₁ : GF2 n, varsigma e l lam γ₁ 0 δ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ γ₁ : GF2 n, Complex.normSq (varsigma e l lam γ₁ 0 δ)) = 0 :=
      Finset.sum_eq_zero fun γ₁ _ ↦ by rw [hnone γ₁, Complex.normSq_zero]
    rw [h0] at hsum
    exact (pow_ne_zero (2 * n) (by norm_num : (2 : ℝ) ≠ 0)) hsum.symm
  obtain ⟨γ₁, hγ₁_ne⟩ := hne_all
  refine ⟨some γ₁, some 0, τ, Or.inr hτ0, ?_⟩
  have hcorr :
      quadriphaseCorr (familyV e l lam (some γ₁)) (familyV e l lam (some 0)) τ =
        varsigma e l lam γ₁ 0 δ - 1 := by
    rw [quadriphaseCorr_def, familyV_some, familyV_some]
    simp_rw [familyVSeq_def]
    let β := teichmullerGen n
    have hval_add : ∀ t : ZMod (2 ^ n - 1),
        β ^ (t + τ).val = β ^ t.val * teichmullerTwo δ := by
      intro t
      have hβ_pow : ∀ m : ℕ, β ^ m = teichmullerTwo (α ^ m) := fun m ↦ by
        dsimp only [β, α]
        induction m with
        | zero => simp [teichmullerTwo_one]
        | succ m ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]; rfl
      have hper : α ^ (2 ^ n - 1) = 1 :=
        (modTwo_teichmullerGen_pow_eq_one_iff hn (2 ^ n - 1)).mpr dvd_rfl
      rw [hβ_pow, hβ_pow, ZMod.val_add, ← teichmullerTwo_mul]
      congr 1
      set s := t.val + τ.val
      have hrem : α ^ s = α ^ (s % (2 ^ n - 1)) := by
        conv_lhs => rw [← Nat.div_add_mod s (2 ^ n - 1), pow_add, pow_mul, hper, one_pow, one_mul]
      rw [← hrem, pow_add, hα_τ]
    have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
      have : (4 : ZMod 4) = 0 := by decide
      rw [this, zero_mul]
    have hterm : ∀ t : ZMod (2 ^ n - 1),
        omegaPow
            ((grAbsTrace n ((1 + 2 * teichmullerTwo γ₁) * β ^ t.val) +
                2 * quadFormP e (2 * l) (teichmullerTwo lam * β ^ t.val)) -
              (grAbsTrace n ((1 + 2 * teichmullerTwo (0 : GF2 n)) * β ^ (t + τ).val) +
                2 * quadFormP e (2 * l) (teichmullerTwo lam * β ^ (t + τ).val))) =
          omegaPow
            (grAbsTrace n
                ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo 0) * teichmullerTwo δ) *
                  β ^ t.val) +
              2 * (quadFormP e (2 * l) (teichmullerTwo lam * β ^ t.val) +
                quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * β ^ t.val))) := by
      intro t
      congr 1
      rw [hval_add t]
      have hlin :
          (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo (0 : GF2 n)) * teichmullerTwo δ) *
              β ^ t.val =
            (1 + 2 * teichmullerTwo γ₁) * β ^ t.val -
              (1 + 2 * teichmullerTwo (0 : GF2 n)) * (β ^ t.val * teichmullerTwo δ) := by
        ring
      rw [hlin, grAbsTrace_sub]
      have hassoc : teichmullerTwo lam * (β ^ t.val * teichmullerTwo δ) =
          teichmullerTwo lam * teichmullerTwo δ * β ^ t.val := by ring
      rw [hassoc]
      calc
        grAbsTrace n ((1 + 2 * teichmullerTwo γ₁) * β ^ t.val) +
            2 * quadFormP e (2 * l) (teichmullerTwo lam * β ^ t.val) -
          (grAbsTrace n ((1 + 2 * teichmullerTwo 0) * (β ^ t.val * teichmullerTwo δ)) +
            2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * β ^ t.val))
          = (grAbsTrace n ((1 + 2 * teichmullerTwo γ₁) * β ^ t.val) -
              grAbsTrace n ((1 + 2 * teichmullerTwo 0) * (β ^ t.val * teichmullerTwo δ))) +
            2 * (quadFormP e (2 * l) (teichmullerTwo lam * β ^ t.val) +
              quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * β ^ t.val)) -
            4 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * β ^ t.val) := by
            ring
        _ = _ := by rw [hfour, sub_zero]
    change (∑ t : ZMod (2 ^ n - 1), _) = _
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
    let g : GR4 n → ℂ := fun X ↦ omegaPow
      (grAbsTrace n
          ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo 0) * teichmullerTwo δ) * X) +
        2 * (quadFormP e (2 * l) (teichmullerTwo lam * X) +
          quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * X)))
    have hg0 : g 0 = 1 := by simp [g, grAbsTrace_zero, quadFormP_def]
    have hbij :
        (∑ t : ZMod (2 ^ n - 1), g (β ^ t.val)) =
          ∑ x ∈ Finset.univ.erase (0 : GF2 n), g (teichmullerTwo x) := by
      let inv : GF2 n → ZMod (2 ^ n - 1) := fun x ↦
        if hx : x = 0 then 0 else ((Classical.choose (exists_pow_modTwo_teichmullerGen hn hx)).1 :
          ZMod (2 ^ n - 1))
      have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
      have hβ_pow : ∀ t : ZMod (2 ^ n - 1), β ^ t.val = teichmullerTwo (α ^ t.val) := fun t ↦ by
        dsimp only [β, α]
        induction t.val with
        | zero => simp [teichmullerTwo_one]
        | succ m ih => rw [pow_succ, pow_succ, ih, teichmullerTwo_mul]; rfl
      simp_rw [hβ_pow]
      refine Finset.sum_nbij' (fun t : ZMod (2 ^ n - 1) ↦ α ^ t.val) inv
        (fun t _ ↦ Finset.mem_erase.mpr ⟨pow_ne_zero _ hα0, Finset.mem_univ _⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro t _
        have ht0 : α ^ t.val ≠ 0 := pow_ne_zero _ hα0
        dsimp only [inv]; split_ifs with h
        · exact absurd h ht0
        set r := Classical.choose (exists_pow_modTwo_teichmullerGen hn ht0)
        have hr : α ^ r.1 = α ^ t.val :=
          Classical.choose_spec (exists_pow_modTwo_teichmullerGen hn ht0)
        have hval_eq : r.1 = t.val := by
          by_contra hne_val
          have hpow1 : ∃ d, 0 < d ∧ d < 2 ^ n - 1 ∧ α ^ d = 1 := by
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
              refine ⟨d + 1, by omega, by have := ZMod.val_lt t; omega, ?_⟩
              exact mul_left_cancel₀ (pow_ne_zero _ hα0)
                (by rw [← pow_add, ← add_assoc, ← hd, hr, mul_one])
            · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
              refine ⟨d + 1, by omega, by have := r.2; omega, ?_⟩
              exact mul_left_cancel₀ (pow_ne_zero _ hα0)
                (by rw [← pow_add, ← add_assoc, ← hd, hr, mul_one])
          obtain ⟨d, hd0, hdlt, hd1⟩ := hpow1
          have hdvd := (modTwo_teichmullerGen_pow_eq_one_iff hn d).mp hd1
          exact absurd (Nat.le_of_dvd hd0 hdvd) (not_le_of_gt hdlt)
        exact ZMod.val_injective (2 ^ n - 1)
          (by rw [ZMod.val_natCast_of_lt r.2, hval_eq])
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        dsimp only [inv]; split_ifs with h
        · exact absurd h hx0
        set r := Classical.choose (exists_pow_modTwo_teichmullerGen hn hx0)
        have hr : α ^ r.1 = x := Classical.choose_spec (exists_pow_modTwo_teichmullerGen hn hx0)
        rw [ZMod.val_natCast_of_lt r.2, hr]
    rw [hbij]
    have hadd := Finset.add_sum_erase Finset.univ (fun x : GF2 n ↦ g (teichmullerTwo x))
      (Finset.mem_univ 0)
    rw [teichmullerTwo_zero, hg0] at hadd
    have hsum_v : (∑ x : GF2 n, g (teichmullerTwo x)) = varsigma e l lam γ₁ 0 δ := by
      dsimp only [g]; rw [varsigma_def]
    rw [hsum_v] at hadd
    calc
      ∑ x ∈ Finset.univ.erase (0 : GF2 n), g (teichmullerTwo x)
        = (1 + ∑ x ∈ Finset.univ.erase (0 : GF2 n), g (teichmullerTwo x)) - 1 := by ring
      _ = varsigma e l lam γ₁ 0 δ - 1 := by rw [hadd]
  have hnorm := (varsigma_case2_normSq (by omega) hl hlam hlam0 hlam1 γ₁ 0 hδ1 htrace).resolve_right
    hγ₁_ne
  have hodd_ne : Odd (n + e) := by
    obtain ⟨m, rfl⟩ := he_odd
    exact ⟨(2 * m + 1) * l + m, by dsimp only [n]; ring⟩
  obtain ⟨k, hk_eq⟩ := hodd_ne
  have hre_im : (varsigma e l lam γ₁ 0 δ).re ≠ 0 ∧ (varsigma e l lam γ₁ 0 δ).im ≠ 0 := by
    have hsum_varsigma : ∃ u v : ℤ, varsigma e l lam γ₁ 0 δ = (u : ℂ) + (v : ℂ) * omega := by
      rw [varsigma_def]
      exact exists_gaussianInt_sum_omegaPow Finset.univ _
    obtain ⟨u, v, hw_eq⟩ := hsum_varsigma
    have hnorm_uv : Complex.normSq ((u : ℂ) + (v : ℂ) * omega) = (2 : ℝ) ^ (2 * k + 1) := by
      rw [← hw_eq, ← hk_eq]; exact hnorm
    have hmem := gaussianInt_mem_of_normSq_eq_two_pow_odd hnorm_uv
    have heq_w : varsigma e l lam γ₁ 0 δ ∈
        ({(2 : ℂ) ^ k * (1 + omega), (2 : ℂ) ^ k * (1 - omega),
          (2 : ℂ) ^ k * (-1 + omega), (2 : ℂ) ^ k * (-1 - omega)} : Set ℂ) := by
      rw [hw_eq]; exact hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heq_w
    have hpow2_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hpow2c : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
    rcases heq_w with h | h | h | h <;> rw [h, hpow2c] <;>
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.sub_re, Complex.neg_re, Complex.one_re, omega_re, Complex.add_im, Complex.sub_im,
        Complex.neg_im, Complex.one_im, omega_im, Complex.mul_im, add_zero, sub_zero, zero_mul,
        mul_one, zero_add, zero_sub, mul_neg_one] <;>
      simp [hpow2_ne]
  intro hmem
  have haxis : ∀ z ∈
      ({-1, -1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
        -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega,
        -1 + (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2)) : ℂ),
        -1 - (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2)) : ℂ),
        -1 + (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2)) : ℂ) * omega,
        -1 - (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2)) : ℂ) * omega} : Set ℂ),
      (z + 1).re = 0 ∨ (z + 1).im = 0 := by
    intro z hz
    have h2im : ((2 : ℂ) ^ (e * l)).im = 0 := by
      have hc : (2 : ℂ) ^ (e * l) = ((2 ^ (e * l) : ℕ) : ℂ) := by norm_cast
      rw [hc, Complex.natCast_im]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h | h | h | h | h <;> rw [h]
    · left; norm_num
    · right; simp [h2im]
    · right; simp [h2im]
    · left; simp [h2im]
    · left; simp [h2im]
    · right; simp
    · right; simp
    · left; simp
    · left; simp
  have hax := haxis _ hmem
  rw [hcorr, sub_add_cancel] at hax
  rcases hax with hre | him
  · exact hre_im.1 hre
  · exact hre_im.2 him

/-- Concrete 0-hypothesis witness for `erratum_theorem3_odd_e_half_exponent` at
`e = 3, l = 1, n = 6, lam = α ^ 9`. -/
theorem erratum_theorem3_odd_e_witness :
    ∃ (lam : GF2 (3 * (2 * 1))) (i j : Option (GF2 6)) (τ : ZMod (2 ^ 6 - 1)),
      lam ^ (2 ^ 3) = lam ∧ lam ≠ 0 ∧ lam ≠ 1 ∧ (i ≠ j ∨ τ ≠ 0) ∧
        quadriphaseCorr (L := 63) (familyV 3 1 lam i) (familyV 3 1 lam j) τ ∉
          ({-1, -1 + (2 : ℂ) ^ 3, -1 - (2 : ℂ) ^ 3,
            -1 + (2 : ℂ) ^ 3 * omega, -1 - (2 : ℂ) ^ 3 * omega,
            -1 + (↑((2 : ℝ) ^ ((9 : ℝ) / 2)) : ℂ), -1 - (↑((2 : ℝ) ^ ((9 : ℝ) / 2)) : ℂ),
            -1 + (↑((2 : ℝ) ^ ((9 : ℝ) / 2)) : ℂ) * omega,
            -1 - (↑((2 : ℝ) ^ ((9 : ℝ) / 2)) : ℂ) * omega} : Set ℂ) := by
  have : NeZero (2 ^ (3 * (2 * 1)) - 1) := ⟨by decide⟩
  let α := modTwo 6 (teichmullerGen 6)
  let lam : GF2 6 := α ^ 9
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hα63 : α ^ 63 = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 6) 63).mpr (by decide)
  have hlam_sub : lam ^ (2 ^ 3) = lam := by
    dsimp only [lam]
    calc
      (α ^ 9) ^ (2 ^ 3) = α ^ 72 := by ring
      _ = α ^ 63 * α ^ 9 := by ring
      _ = α ^ 9 := by rw [hα63, one_mul]
  have hlam0 : lam ≠ 0 := pow_ne_zero 9 hα0
  have hlam1 : lam ≠ 1 := by
    intro h
    dsimp only [lam, α] at h
    rw [modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 6) 9] at h
    revert h; decide
  obtain ⟨i, j, τ, hne, hnot⟩ :=
    erratum_theorem3_odd_e_half_exponent (e := 3) (l := 1) (by omega) ⟨1, rfl⟩ (by omega)
      hlam_sub hlam0 hlam1
  have h9 : (((3 * (2 * 1) : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) = (9 : ℝ) := by norm_num
  refine ⟨lam, i, j, τ, hlam_sub, hlam0, hlam1, hne, ?_⟩
  rwa [h9] at hnot

end Theorem3Errata

section Theorem4Errata

/-- **Erratum 3 (`main.tex:528-541`, omitted `0` in Theorem 4 `(3)(c)` and `(4)(c)`)**:
For EVERY `2 ≤ e`, `1 ≤ l`, valid `lam`, ANY valid half-set `G` (`IsValidHalfSet n G`), and ANY
`η₂ ∈ G`, there exist `η₁ ∈ G` together with both an odd shift `τ_odd ≠ 2^n - 1` and an even shift
`τ_ev ≠ 0` such that `R_{u_{η₁}, v_{η₂}}(τ) = 0`, contradicting
`{± 2^{n/2 + 1} ω, ± 2^{(n+e)/2 + 1} ω}`. -/
theorem erratum_theorem4_cross_corr_zero_occurs {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {G : Finset (GF2 (e * (2 * l)))} (hG : IsValidHalfSet (e * (2 * l)) G)
    (η₂ : G) :
    let n : ℕ := e * (2 * l)
    let halfPow : ℂ := (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ)
    let targetSet : Set ℂ :=
      {(2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
        halfPow * omega, -halfPow * omega}
    (∃ η₁ ∈ G, ∃ τ_odd : ZMod (2 * (2 ^ n - 1)),
      ¬ Even τ_odd.val ∧ τ_odd ≠ ((2 ^ n - 1 : ℕ) : _) ∧
        quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂.1) τ_odd = 0 ∧
        quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂.1) τ_odd ∉ targetSet) ∧
    (∃ η₁ ∈ G, ∃ τ_ev : ZMod (2 * (2 ^ n - 1)),
      Even τ_ev.val ∧ τ_ev ≠ 0 ∧
        quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂.1) τ_ev = 0 ∧
        quadriphaseCorr (familyWUSeq e l lam η₁) (familyWVSeq e l lam η₂.1) τ_ev ∉ targetSet) := by
  let n : ℕ := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  obtain ⟨δ, hδ0, hδ1, htrace⟩ := exists_case2_delta (by omega) hl hlam hlam0 hlam1
  obtain ⟨⟨τ_ev, hev, hτ_ev_ne0, hδ_ev⟩, ⟨τ_odd, hodd, hτ_odd_ne, hδ_odd⟩⟩ :=
    exists_modTwo_teichmullerGen_pow_even_odd hn2 hδ0 hδ1
  have hzero_not_mem :
      (0 : ℂ) ∉
        ({(2 : ℂ) ^ (e * l + 1) * omega, -(2 : ℂ) ^ (e * l + 1) * omega,
          (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ) * omega,
          -(↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ) * omega} : Set ℂ) := by
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hpow2c : (2 : ℂ) ^ (e * l + 1) = (((2 : ℝ) ^ (e * l + 1) : ℝ) : ℂ) := by norm_cast
    rcases hmem with h | h | h | h
    · rw [hpow2c] at h
      have him := congrArg Complex.im h
      simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        omega_im, mul_one, omega_re, mul_zero, add_zero] at him
      exact pow_ne_zero (e * l + 1) (by norm_num : (2 : ℝ) ≠ 0) him.symm
    · rw [hpow2c] at h
      have him := congrArg Complex.im h
      simp only [Complex.zero_im, Complex.neg_im, Complex.mul_im, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, omega_im, mul_one, omega_re, mul_zero,
        add_zero, zero_eq_neg] at him
      exact pow_ne_zero (e * l + 1) (by norm_num : (2 : ℝ) ≠ 0) him
    · have him := congrArg Complex.im h
      simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, omega_im,
        mul_one, omega_re, mul_zero, add_zero] at him
      exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' him.symm
    · have him := congrArg Complex.im h
      simp only [Complex.zero_im, Complex.neg_im, Complex.mul_im, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, omega_im, mul_one, omega_re, mul_zero,
        add_zero, zero_eq_neg] at him
      exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' him
  refine ⟨?_, ?_⟩
  · obtain ⟨η₁, hη₁, hw0⟩ := exists_varsigma_eq_zero_in_halfSet he hl hlam hlam0 hlam1 hG
      (η₂.1 + 1) hδ1 htrace
    obtain ⟨_, _, huv⟩ := corr_familyW_odd_formulas hn lam η₁ η₂.1 hodd
    rw [hδ_odd, hw0, map_zero, sub_zero] at huv
    exact ⟨η₁, hη₁, τ_odd, hodd, hτ_odd_ne, huv, huv ▸ hzero_not_mem⟩
  · obtain ⟨η₁, hη₁, hw0⟩ := exists_varsigma_eq_zero_in_halfSet he hl hlam hlam0 hlam1 hG
      η₂.1 hδ1 htrace
    obtain ⟨_, _, huv⟩ := corr_familyW_even_formulas hn lam η₁ η₂.1 hev
    rw [hδ_ev, hw0, map_zero, neg_zero, add_zero] at huv
    exact ⟨η₁, hη₁, τ_ev, hev, hτ_ev_ne0, huv, huv ▸ hzero_not_mem⟩

/-- Concrete 0-hypothesis witness for `erratum_theorem4_cross_corr_zero_occurs` at
`e = 2, l = 1, n = 4, lam = α ^ 5`. -/
theorem erratum_theorem4_cross_corr_zero_witness :
    ∃ (lam : GF2 (2 * (2 * 1))) (G : Finset (GF2 4)) (η₁_odd η₁_ev η₂ : GF2 4)
      (τ_odd τ_ev : ZMod (2 * (2 ^ 4 - 1))),
      lam ^ (2 ^ 2) = lam ∧ lam ≠ 0 ∧ lam ≠ 1 ∧ IsValidHalfSet 4 G ∧ (0 : GF2 4) ∉ G ∧
        η₁_odd ∈ G ∧ η₁_ev ∈ G ∧ η₂ ∈ G ∧
        ¬ Even τ_odd.val ∧ τ_odd ≠ ((2 ^ 4 - 1 : ℕ) : _) ∧
        Even τ_ev.val ∧ τ_ev ≠ 0 ∧
        quadriphaseCorr (familyWUSeq 2 1 lam η₁_odd) (familyWVSeq 2 1 lam η₂) τ_odd = 0 ∧
        quadriphaseCorr (familyWUSeq 2 1 lam η₁_ev) (familyWVSeq 2 1 lam η₂) τ_ev = 0 := by
  have : NeZero (2 ^ (2 * (2 * 1)) - 1) := ⟨by decide⟩
  have : NeZero (2 * (2 ^ (2 * (2 * 1)) - 1)) := ⟨by decide⟩
  let α := modTwo 4 (teichmullerGen 4)
  let lam : GF2 4 := α ^ 5
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hα15 : α ^ 15 = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 4) 15).mpr (by decide)
  have hlam_sub : lam ^ (2 ^ 2) = lam := by
    dsimp only [lam]
    calc
      (α ^ 5) ^ (2 ^ 2) = α ^ 20 := by ring
      _ = α ^ 15 * α ^ 5 := by ring
      _ = α ^ 5 := by rw [hα15, one_mul]
  have hlam0 : lam ≠ 0 := pow_ne_zero 5 hα0
  have hlam1 : lam ≠ 1 := by
    intro h
    dsimp only [lam, α] at h
    rw [modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 4) 5] at h
    revert h; decide
  obtain ⟨G, hG, h0G⟩ := exists_validHalfSet_nonzero (n := 4) (by omega)
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by rw [hG.card]; decide)
  obtain ⟨η₂, hη₂⟩ := hG_ne
  obtain ⟨⟨η₁_odd, hη₁_odd, τ_odd, hodd, hτ_odd_ne, h0_odd, _⟩,
      ⟨η₁_ev, hη₁_ev, τ_ev, hev, hτ_ev_ne0, h0_ev, _⟩⟩ :=
    erratum_theorem4_cross_corr_zero_occurs (e := 2) (l := 1) (by omega) (by omega)
      hlam_sub hlam0 hlam1 hG ⟨η₂, hη₂⟩
  exact ⟨lam, G, η₁_odd, η₁_ev, η₂, τ_odd, τ_ev, hlam_sub, hlam0, hlam1, hG, h0G,
    hη₁_odd, hη₁_ev, hη₂, hodd, hτ_odd_ne, hev, hτ_ev_ne0, h0_odd, h0_ev⟩

/-- **Erratum 4 (`main.tex:524-541`, odd-`e` half-integer exponent in Theorem 4 `(3)` & `(4)`)**:
For EVERY odd `e ≥ 3`, `l ≥ 1`, and valid `lam : GF2 (e * (2 * l))`, there exists a valid
half-set `G` (`0 ∉ G`) together with sequences `η₁, η₂ ∈ G` and BOTH an odd shift
`τ_odd ≠ 2^n - 1` and an even shift `τ_ev ≠ 0` such that `R_{u_{η₁}, u_{η₂}}(τ)` and
`R_{v_{η₁}, v_{η₂}}(τ)` lie outside the literal sets `{-2, -2 ± 2^{n/2+1}, -2 ± 2^{(n+e)/2+1}}`
and `{2, 2 ± 2^{n/2+1}, 2 ± 2^{(n+e)/2+1}}`. -/
theorem erratum_theorem4_odd_e_half_exponent {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (he_odd : Odd e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    let n : ℕ := e * (2 * l)
    let halfPow : ℂ := (↑((2 : ℝ) ^ (((n : ℝ) + (e : ℝ)) / 2 + 1)) : ℂ)
    let uSet : Set ℂ :=
      {-2, -2 + (2 : ℂ) ^ (e * l + 1), -2 - (2 : ℂ) ^ (e * l + 1),
        -2 + halfPow, -2 - halfPow}
    let vOddSet : Set ℂ :=
      {2, 2 + (2 : ℂ) ^ (e * l + 1), 2 - (2 : ℂ) ^ (e * l + 1),
        2 + halfPow, 2 - halfPow}
    ∃ G : Finset (GF2 n), IsValidHalfSet n G ∧ (0 : GF2 n) ∉ G ∧
      (∃ η₁ ∈ G, ∃ η₂ ∈ G, ∃ τ_odd : ZMod (2 * (2 ^ n - 1)),
        ¬ Even τ_odd.val ∧ τ_odd ≠ ((2 ^ n - 1 : ℕ) : _) ∧
          quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ_odd ∉ uSet ∧
          quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ_odd ∉ vOddSet) ∧
      (∃ η₁ ∈ G, ∃ η₂ ∈ G, ∃ τ_ev : ZMod (2 * (2 ^ n - 1)),
        Even τ_ev.val ∧ τ_ev ≠ 0 ∧
          quadriphaseCorr (familyWUSeq e l lam η₁) (familyWUSeq e l lam η₂) τ_ev ∉ uSet ∧
          quadriphaseCorr (familyWVSeq e l lam η₁) (familyWVSeq e l lam η₂) τ_ev ∉ uSet) := by
  let n : ℕ := e * (2 * l)
  have hn : 1 ≤ n := by dsimp only [n]; nlinarith
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one hn
  let G : Finset (GF2 n) := Finset.univ.filter fun x : GF2 n ↦ gfAbsTrace n (x₀ * x) = 1
  obtain ⟨hG, h0G⟩ := isValidHalfSet_oneTrace hn hx₀
  obtain ⟨δ, hδ0, hδ1, htrace⟩ := exists_case2_delta (by omega) hl hlam hlam0 hlam1
  obtain ⟨⟨τ_ev, hev, hτ_ev0, hδ_ev⟩, ⟨τ_odd, hodd, hτ_odd_ne, hδ_odd⟩⟩ :=
    exists_modTwo_teichmullerGen_pow_even_odd hn2 hδ0 hδ1
  have hodd_ne : Odd (n + e) := by
    obtain ⟨m, rfl⟩ := he_odd
    exact ⟨(2 * m + 1) * l + m, by dsimp only [n]; ring⟩
  have ⟨k, hk⟩ := hodd_ne
  have hk_div : (n + e) / 2 = k := by omega
  refine ⟨G, hG, h0G, ?_, ?_⟩
  · obtain ⟨η₁, hη₁, η₂, hη₂, hw_ne⟩ :=
      exists_halfSet_varsigma_ne_zero (by omega) hl lam (1 : GF2 n) hx₀ hδ0 hδ1
    have hnorm :=
      (varsigma_case2_normSq (by omega) hl hlam hlam0 hlam1 η₁ (η₂ + 1) hδ1 htrace).resolve_right
        hw_ne
    have hsum := varsigma_add_star_case2_odd hodd_ne hnorm
    dsimp only at hsum
    rw [hk_div] at hsum
    have hnot := two_pow_k_add_one_ne_diffSet (l := l) he hk.symm _ hsum
    obtain ⟨hu, hv, _⟩ := corr_familyW_odd_formulas hn lam η₁ η₂ hodd
    rw [hδ_odd] at hu hv
    refine ⟨η₁, hη₁, η₂, hη₂, τ_odd, hodd, hτ_odd_ne, ?_, ?_⟩
    · intro hmem
      apply hnot
      rw [hu] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_mul,
        Nat.cast_ofNat] at hmem ⊢
      rcases hmem with h | h | h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; left; linear_combination h
      · right; right; right; right; linear_combination h
    · intro hmem
      apply hnot
      rw [hv] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_mul,
        Nat.cast_ofNat] at hmem ⊢
      rcases hmem with h | h | h | h | h
      · left; linear_combination -h
      · right; right; left; linear_combination -h
      · right; left; linear_combination -h
      · right; right; right; right; linear_combination -h
      · right; right; right; left; linear_combination -h
  · obtain ⟨η₁, hη₁, η₂, hη₂, hw_ne⟩ :=
      exists_halfSet_varsigma_ne_zero (by omega) hl lam (0 : GF2 n) hx₀ hδ0 hδ1
    rw [add_zero] at hw_ne
    have hnorm :=
      (varsigma_case2_normSq (by omega) hl hlam hlam0 hlam1 η₁ η₂ hδ1 htrace).resolve_right hw_ne
    have hsum := varsigma_add_star_case2_odd hodd_ne hnorm
    dsimp only at hsum
    rw [hk_div] at hsum
    have hnot := two_pow_k_add_one_ne_diffSet (l := l) he hk.symm _ hsum
    obtain ⟨hu, hv, _⟩ := corr_familyW_even_formulas hn lam η₁ η₂ hev
    rw [hδ_ev] at hu hv
    refine ⟨η₁, hη₁, η₂, hη₂, τ_ev, hev, hτ_ev0, ?_, ?_⟩
    · intro hmem
      apply hnot
      rw [hu] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_mul,
        Nat.cast_ofNat] at hmem ⊢
      rcases hmem with h | h | h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; left; linear_combination h
      · right; right; right; right; linear_combination h
    · intro hmem
      apply hnot
      rw [hv] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.cast_mul,
        Nat.cast_ofNat] at hmem ⊢
      rcases hmem with h | h | h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; left; linear_combination h
      · right; right; right; right; linear_combination h

/-- Concrete 0-hypothesis witness for `erratum_theorem4_odd_e_half_exponent` at
`e = 3, l = 1, n = 6, lam = α ^ 9`. -/
theorem erratum_theorem4_odd_e_witness :
    ∃ (lam : GF2 (3 * (2 * 1))) (G : Finset (GF2 6)),
      lam ^ (2 ^ 3) = lam ∧ lam ≠ 0 ∧ lam ≠ 1 ∧ IsValidHalfSet 6 G ∧ (0 : GF2 6) ∉ G ∧
        (∃ η₁ ∈ G, ∃ η₂ ∈ G, ∃ τ_odd : ZMod (2 * (2 ^ 6 - 1)),
          ¬ Even τ_odd.val ∧ τ_odd ≠ ((2 ^ 6 - 1 : ℕ) : _) ∧
          quadriphaseCorr (familyWUSeq 3 1 lam η₁) (familyWUSeq 3 1 lam η₂) τ_odd ∉
            ({-2, -2 + (2 : ℂ) ^ 4, -2 - (2 : ℂ) ^ 4,
              -2 + (↑((2 : ℝ) ^ ((9 : ℝ) / 2 + 1)) : ℂ),
              -2 - (↑((2 : ℝ) ^ ((9 : ℝ) / 2 + 1)) : ℂ)} : Set ℂ)) ∧
        (∃ η₁ ∈ G, ∃ η₂ ∈ G, ∃ τ_ev : ZMod (2 * (2 ^ 6 - 1)),
          Even τ_ev.val ∧ τ_ev ≠ 0 ∧
          quadriphaseCorr (familyWUSeq 3 1 lam η₁) (familyWUSeq 3 1 lam η₂) τ_ev ∉
            ({-2, -2 + (2 : ℂ) ^ 4, -2 - (2 : ℂ) ^ 4,
              -2 + (↑((2 : ℝ) ^ ((9 : ℝ) / 2 + 1)) : ℂ),
              -2 - (↑((2 : ℝ) ^ ((9 : ℝ) / 2 + 1)) : ℂ)} : Set ℂ)) := by
  have : NeZero (2 ^ (3 * (2 * 1)) - 1) := ⟨by decide⟩
  have : NeZero (2 * (2 ^ (3 * (2 * 1)) - 1)) := ⟨by decide⟩
  let α := modTwo 6 (teichmullerGen 6)
  let lam : GF2 6 := α ^ 9
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hα63 : α ^ 63 = 1 :=
    (modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 6) 63).mpr (by decide)
  have hlam_sub : lam ^ (2 ^ 3) = lam := by
    dsimp only [lam]
    calc
      (α ^ 9) ^ (2 ^ 3) = α ^ 72 := by ring
      _ = α ^ 63 * α ^ 9 := by ring
      _ = α ^ 9 := by rw [hα63, one_mul]
  have hlam0 : lam ≠ 0 := pow_ne_zero 9 hα0
  have hlam1 : lam ≠ 1 := by
    intro h
    dsimp only [lam, α] at h
    rw [modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ 6) 9] at h
    revert h; decide
  obtain ⟨G, hG, h0G, ⟨η₁_odd, hη₁_odd, η₂_odd, hη₂_odd, τ_odd, hodd, hτ_odd_ne, hnot_odd, _⟩,
      ⟨η₁_ev, hη₁_ev, η₂_ev, hη₂_ev, τ_ev, hev, hτ_ev0, hnot_ev, _⟩⟩ :=
    erratum_theorem4_odd_e_half_exponent (e := 3) (l := 1) (by omega) ⟨1, rfl⟩ (by omega)
      hlam_sub hlam0 hlam1
  have h9 : (((3 * (2 * 1) : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) = (9 : ℝ) := by norm_num
  refine ⟨lam, G, hlam_sub, hlam0, hlam1, hG, h0G,
    ⟨η₁_odd, hη₁_odd, η₂_odd, hη₂_odd, τ_odd, hodd, hτ_odd_ne, ?_⟩,
    ⟨η₁_ev, hη₁_ev, η₂_ev, hη₂_ev, τ_ev, hev, hτ_ev0, ?_⟩⟩
  · rwa [h9] at hnot_odd
  · rwa [h9] at hnot_ev

end Theorem4Errata

end

end Papers.arxiv_1101_3398
