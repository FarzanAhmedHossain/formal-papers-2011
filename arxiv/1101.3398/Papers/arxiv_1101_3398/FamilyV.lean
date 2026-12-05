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

public import Papers.arxiv_1101_3398.FamilyL
public import Papers.arxiv_1101_3398.Varsigma

/-!
# Sequence Family `𝒱` (`m = 2 * l`, `ρ = 1`) and Correlation Spectrum (Theorem 3)

This module formalizes Section 3.3 and Theorem 3 of Wenping Ma (`arXiv:1101.3398v1`):

- `familyVSeq e l lam γ₀`, `familyV e l lam`, and `familyVSeq_eq_familyLSeq`: the quadriphase
  sequence family `𝒱` of period `2 ^ (e * (2 * l)) - 1` and size `2 ^ (e * (2 * l)) + 1`
  (specialization of Definition 1 to even `m = 2 * l` and `ρ = 1`).
- `card_familyV_index`, `familyV_cyclically_distinct`, `familyV_injective`, and
  `card_range_familyV`: index cardinality, cyclic distinctness, injectivity, and family size
  `2 ^ (e * (2 * l)) + 1`.
- `familyV_nontrivial_corr_mem` and `familyV_nontrivial_corr_mem_of_even` (Theorem 3): exact
  nontrivial cross-correlation spectrum of family `𝒱`.

## Main declarations

- `Papers.arxiv_1101_3398.familyVSeq`, `Papers.arxiv_1101_3398.familyV`,
  `Papers.arxiv_1101_3398.familyVSeq_eq_familyLSeq`,
  `Papers.arxiv_1101_3398.familyV_eq_familyL`,
  `Papers.arxiv_1101_3398.card_familyV_index`.
- `Papers.arxiv_1101_3398.familyV_cyclically_distinct`,
  `Papers.arxiv_1101_3398.familyV_injective`, `Papers.arxiv_1101_3398.card_range_familyV`.
- `Papers.arxiv_1101_3398.familyV_nontrivial_corr_mem`,
  `Papers.arxiv_1101_3398.familyV_nontrivial_corr_mem_of_even`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 3.3 (`Correlation Function of the Sequence family for even m and \rho = 1`),
    Theorem 3.

## Formalization notes

- In Theorem 3, the paper writes the Case `(2)` values as `-1 ± 2^{(n+e)/2}` and
  `-1 ± 2^{(n+e)/2} ω`. When `e` is even (`n + e = 2k`), `2^{(n+e)/2} = 2^k` is an integer and
  those 4 Gaussian integers are exact; when `e` is odd (`n + e = 2k + 1`),
  `√(2^{n+e}) = 2^k √2` is not an integer and the Gaussian integers of norm `2^{2k+1}` are
  `2^k (± 1 ± ω)` (`k = (n + e) / 2`). Both parities are proved unconditionally in
  `familyV_nontrivial_corr_mem`, with the exact 9-element set specialized under `Even e` in
  `familyV_nontrivial_corr_mem_of_even`.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

/-- Sequence `s_{γ₀}(t)` in family `𝒱` indexed by `γ₀ : GF2 (e * (2 * l))` (`ρ = 1`, `m = 2 * l`).
-/
noncomputable def familyVSeq (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (γ₀ : GF2 (e * (2 * l))) (t : ZMod (2 ^ (e * (2 * l)) - 1)) : ZMod 4 :=
  grAbsTrace (e * (2 * l)) ((1 + 2 * teichmullerTwo γ₀) * teichmullerGen (e * (2 * l)) ^ t.val) +
    2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerGen (e * (2 * l)) ^ t.val)

lemma familyVSeq_def (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (γ₀ : GF2 (e * (2 * l))) (t : ZMod (2 ^ (e * (2 * l)) - 1)) :
    familyVSeq e l lam γ₀ t =
      grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo γ₀) * teichmullerGen (e * (2 * l)) ^ t.val) +
        2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerGen (e * (2 * l)) ^ t.val) := by
  dsimp only [familyVSeq]

/-- Quadriphase sequence family `𝒱` of period `2 ^ (e * (2 * l)) - 1` and size
`2 ^ (e * (2 * l)) + 1` (Section 3.3, specialization of Definition 1 to even `m = 2 * l` and
`ρ = 1`). -/
noncomputable def familyV (e l : ℕ) (lam : GF2 (e * (2 * l))) :
    Option (GF2 (e * (2 * l))) → QuadriphaseSeq (2 ^ (e * (2 * l)) - 1)
  | some γ₀ => familyVSeq e l lam γ₀
  | none => fun t ↦ 2 * grAbsTrace (e * (2 * l)) (teichmullerGen (e * (2 * l)) ^ t.val)

@[simp]
lemma familyV_some (e l : ℕ) (lam γ₀ : GF2 (e * (2 * l))) :
    familyV e l lam (some γ₀) = familyVSeq e l lam γ₀ := by
  dsimp only [familyV]

@[simp]
lemma familyV_none (e l : ℕ) (lam : GF2 (e * (2 * l))) :
    familyV e l lam none =
      fun t ↦ 2 * grAbsTrace (e * (2 * l)) (teichmullerGen (e * (2 * l)) ^ t.val) := by
  dsimp only [familyV]

/-- Specialization bridge (Section 3.3): `familyVSeq e l lam γ₀` equals Definition 1's
`familyLSeq` specialized at `m = 2 * l`, `ρ = 1`, and parameter `(γ₀, Fin.elim0)`. -/
theorem familyVSeq_eq_familyLSeq (e l : ℕ) (lam γ₀ : GF2 (e * (2 * l))) :
    familyVSeq e l lam γ₀ = familyLSeq e (2 * l) 1 lam (γ₀, Fin.elim0) := by
  ext t
  simp [familyVSeq_def, familyLSeq_def]

/-- Specialization bridge (Section 3.3): `familyV e l lam i` equals Definition 1's `familyL`
specialized at `m = 2 * l` and `ρ = 1`. -/
theorem familyV_eq_familyL (e l : ℕ) (lam : GF2 (e * (2 * l)))
    (i : Option (GF2 (e * (2 * l)))) :
    familyV e l lam i = familyL e (2 * l) 1 lam (i.map fun γ₀ ↦ (γ₀, Fin.elim0)) := by
  cases i with
  | none =>
    ext t
    simp [familyV_none, familyL_none, familyLTopSeq_def]
  | some γ₀ =>
    simp [familyV_some, familyL_some, familyVSeq_eq_familyLSeq]

/-- The index set `Option (GF2 (e * (2 * l)))` of Family `𝒱` has cardinality `2 ^ n + 1`. -/
theorem card_familyV_index (e l : ℕ) [Fintype (GF2 (e * (2 * l)))]
    (he : 1 ≤ e) (hl : 1 ≤ l) :
    Fintype.card (Option (GF2 (e * (2 * l)))) = 2 ^ (e * (2 * l)) + 1 := by
  have hn : e * (2 * l) ≠ 0 := by nlinarith
  rw [Fintype.card_option, card_gf2 hn]

section Helpers

private lemma gfTrace_one_of_even (e l : ℕ) :
    gfTrace e (2 * l) 1 = 0 := by
  simp only [gfTrace_def, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [two_mul (l : GF2 (e * (2 * l))), CharTwo.add_self_eq_zero]

private lemma gfTrace_eq_zero_of_fixed_of_even {e l : ℕ} {a : GF2 (e * (2 * l))}
    (ha : a ^ (2 ^ e) = a) : gfTrace e (2 * l) a = 0 := by
  have h1 := gfTrace_mul_left (m := 2 * l) ha 1
  rw [mul_one, gfTrace_one_of_even, mul_zero] at h1
  exact h1

private lemma fixed_sq {n e : ℕ} {a : GF2 n} (ha : a ^ (2 ^ e) = a) :
    (a ^ 2) ^ (2 ^ e) = a ^ 2 := by
  rw [← pow_mul, mul_comm 2 (2 ^ e), pow_mul, ha]

private lemma fixed_add {n e : ℕ} {a b : GF2 n} (ha : a ^ (2 ^ e) = a) (hb : b ^ (2 ^ e) = b) :
    (a + b) ^ (2 ^ e) = a + b := by
  rw [add_pow_char_pow a b 2 e, ha, hb]

private lemma teichmullerGen_pow_val_add {n : ℕ} (hn : 1 ≤ n)
    (t τ : ZMod (2 ^ n - 1)) :
    teichmullerGen n ^ (t + τ).val = teichmullerGen n ^ t.val * teichmullerGen n ^ τ.val := by
  have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have : NeZero (2 ^ n - 1) := ⟨hpos.ne'⟩
  have hord : (teichmullerGen n) ^ (2 ^ n - 1) = 1 := by
    have hα : (modTwo n (teichmullerGen n)) ≠ 0 := by
      rw [modTwo_teichmullerGen]; exact Units.ne_zero _
    have hpow_gf : (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
      have h1 : (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1 + 1) =
          (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) * modTwo n (teichmullerGen n) := pow_succ _ _
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, gf2_pow_two_pow (by omega)] at h1
      exact mul_right_cancel₀ hα (h1.symm.trans (one_mul _).symm)
    rw [teichmullerGen_pow, hpow_gf, teichmullerTwo_one]
  have hval : (t + τ).val + (2 ^ n - 1) * ((t.val + τ.val) / (2 ^ n - 1)) = t.val + τ.val := by
    rw [ZMod.val_add, add_comm, Nat.div_add_mod]
  calc
    teichmullerGen n ^ (t + τ).val
      = teichmullerGen n ^ (t + τ).val *
          (teichmullerGen n ^ (2 ^ n - 1)) ^ ((t.val + τ.val) / (2 ^ n - 1)) := by
          rw [hord, one_pow, mul_one]
    _ = teichmullerGen n ^ ((t + τ).val + (2 ^ n - 1) * ((t.val + τ.val) / (2 ^ n - 1))) := by
          rw [← pow_mul, ← pow_add]
    _ = teichmullerGen n ^ (t.val + τ.val) := by rw [hval]
    _ = teichmullerGen n ^ t.val * teichmullerGen n ^ τ.val := pow_add _ _ _

private lemma sum_zmod_teichmullerGen_eq {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n)
    (g : GR4 n → ℂ) (hg0 : g 0 = 1) :
    (∑ t : ZMod (2 ^ n - 1), g (teichmullerGen n ^ t.val)) =
      (∑ x : GF2 n, g (teichmullerTwo x)) - 1 := by
  classical
  let α := modTwo n (teichmullerGen n)
  have hα0 : α ≠ 0 := by
    dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  let S : Finset (GF2 n) := Finset.univ.erase 0
  let inv : GF2 n → ZMod (2 ^ n - 1) := fun x ↦
    if hx : x = 0 then 0 else ((Classical.choose (exists_pow_modTwo_teichmullerGen hn hx)).1 :
      ZMod (2 ^ n - 1))
  have hsum_S : (∑ t : ZMod (2 ^ n - 1), g (teichmullerGen n ^ t.val)) =
      ∑ x ∈ S, g (teichmullerTwo x) := by
    simp_rw [teichmullerGen_pow n]
    refine Finset.sum_nbij' (fun t : ZMod (2 ^ n - 1) ↦ α ^ t.val) inv
      (fun t _ ↦ Finset.mem_erase.mpr ⟨pow_ne_zero _ hα0, Finset.mem_univ _⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro t _
      have ht0 : α ^ t.val ≠ 0 := pow_ne_zero _ hα0
      dsimp only [inv]
      split_ifs with h
      · exact absurd h ht0
      set r := Classical.choose (exists_pow_modTwo_teichmullerGen hn ht0)
      have hr : α ^ r.1 = α ^ t.val :=
        Classical.choose_spec (exists_pow_modTwo_teichmullerGen hn ht0)
      have hval_eq : r.1 = t.val := by
        by_contra hne_val
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
          have hd_pos : 0 < d + 1 := by omega
          have hd_lt : d + 1 < 2 ^ n - 1 := by have := ZMod.val_lt t; omega
          have hpow1 : α ^ (d + 1) = 1 := by
            have hm : α ^ r.1 * α ^ (d + 1) = α ^ r.1 * 1 := by
              rw [← pow_add, ← add_assoc, ← hd, hr, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ hα0) hm
          exact modTwo_teichmullerGen_pow_ne_one hn hd_pos hd_lt hpow1
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
          have hd_pos : 0 < d + 1 := by omega
          have hd_lt : d + 1 < 2 ^ n - 1 := by have := r.2; omega
          have hpow1 : α ^ (d + 1) = 1 := by
            have hm : α ^ t.val * α ^ (d + 1) = α ^ t.val * 1 := by
              rw [← pow_add, ← add_assoc, ← hd, hr, mul_one]
            exact mul_left_cancel₀ (pow_ne_zero _ hα0) hm
          exact modTwo_teichmullerGen_pow_ne_one hn hd_pos hd_lt hpow1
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
  rw [hsum_S, ← Finset.add_sum_erase Finset.univ (fun x : GF2 n ↦ g (teichmullerTwo x))
    (Finset.mem_univ 0), teichmullerTwo_zero, hg0]
  ring

private noncomputable def varsigmaPhase (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l)))
    (X : GR4 (e * (2 * l))) : ZMod 4 :=
  grAbsTrace (e * (2 * l))
      ((1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) * X) +
    2 * (quadFormP e (2 * l) (teichmullerTwo lam * X) +
      quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo δ * X))

private lemma varsigmaPhase_zero (e l : ℕ) (lam γ₁ γ₂ δ : GF2 (e * (2 * l))) :
    varsigmaPhase e l lam γ₁ γ₂ δ 0 = 0 := by
  simp [varsigmaPhase, grAbsTrace_zero, quadFormP_def]

private lemma crossCorr_some_none_mem {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam1 : lam ≠ 1)
    (γ₁ : GF2 (e * (2 * l))) (τ : ZMod (2 ^ (e * (2 * l)) - 1)) :
    quadriphaseCorr (familyV e l lam (some γ₁)) (familyV e l lam none) τ ∈
      ({-1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
        -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega} : Set ℂ) := by
  classical
  have hn1 : 1 ≤ e * (2 * l) := by nlinarith
  let δ := (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ τ.val
  let F : GR4 (e * (2 * l)) → ZMod 4 := fun X ↦
    grAbsTrace (e * (2 * l)) ((1 + 2 * teichmullerTwo γ₁ - 2 * teichmullerTwo δ) * X) +
      2 * quadFormP e (2 * l) (teichmullerTwo lam * X)
  have hF0 : F 0 = 0 := by simp [F, grAbsTrace_zero, quadFormP_def]
  have hcorr_eq :
      quadriphaseCorr (familyV e l lam (some γ₁)) (familyV e l lam none) τ =
        (∑ x : GF2 (e * (2 * l)), omegaPow (F (teichmullerTwo x))) - 1 := by
    rw [← sum_zmod_teichmullerGen_eq hn1 (fun X ↦ omegaPow (F X)) (by rw [hF0, omegaPow_zero]),
      quadriphaseCorr_def]
    rw [familyV_some, familyV_none]
    dsimp only [familyVSeq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [teichmullerGen_pow_val_add hn1]
    rw [teichmullerGen_pow (e * (2 * l)) τ.val]
    have hmul :
        (1 + 2 * teichmullerTwo γ₁ - 2 * teichmullerTwo δ) *
            (teichmullerGen (e * (2 * l)) ^ t.val) =
          (1 + 2 * teichmullerTwo γ₁) * (teichmullerGen (e * (2 * l)) ^ t.val) -
            2 * (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ) := by
      ring
    dsimp only [F]
    rw [hmul, grAbsTrace_sub]
    have h2tr :
        grAbsTrace (e * (2 * l))
            (2 * (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ)) =
          2 * grAbsTrace (e * (2 * l))
            (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ) := by
      rw [two_mul (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ), grAbsTrace_add,
        two_mul (grAbsTrace _ _)]
    rw [h2tr]
    ring
  let Ψ : GF2 (e * (2 * l)) → GF2 (e * (2 * l)) :=
    fun z ↦ (lam ^ 2 + 1) * z + lam ^ 2 * gfTrace e (2 * l) z
  have hF_diff : ∀ y z : GF2 (e * (2 * l)),
      F (teichmullerTwo (y + z)) - F (teichmullerTwo y) =
        F (teichmullerTwo z) + twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * Ψ z)) := by
    intro y z
    let Δ := 1 + 2 * teichmullerTwo γ₁ - 2 * teichmullerTwo δ
    have hlin :
        grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) -
            grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y) =
          grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo z) +
            twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * z)) := by
      rw [← grAbsTrace_sub, ← mul_sub, teichmullerTwo_add_sub_teichmullerTwo, mul_add,
        grAbsTrace_add, grAbsTrace_mul_galoisRingTwoMul]
      congr 2
      have hmodΔ : modTwo (e * (2 * l)) Δ = 1 := by
        dsimp only [Δ]
        rw [map_sub, map_add, map_one, modTwo_two_mul, add_zero, modTwo_two_mul, sub_zero]
      rw [hmodΔ, one_pow, one_mul]
    have hq := two_mul_quadFormP_teichmullerTwo_add (e := e) (m := 2 * l) lam y z
    dsimp only [F]
    calc
      (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) +
          2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo (y + z))) -
        (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y) +
          2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo y))
        = (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo (y + z)) -
            grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo y)) +
          ((2 : ZMod 4) * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo (y + z)) -
            (2 : ZMod 4) * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo y)) := by
          ring
      _ = (grAbsTrace (e * (2 * l)) (Δ * teichmullerTwo z) +
            2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerTwo z)) +
          (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) (y * z)) +
            twoMulOfGF2
              (gfAbsTrace (e * (2 * l))
                (y * (lam * (lam * z + gfTrace e (2 * l) (lam * z)))))) := by
          rw [hlin, hq]; ring
      _ = _ := by
          rw [← twoMulOfGF2_add, ← gfAbsTrace_add]
          · congr 3
            rw [gfTrace_mul_left hlam z]
            dsimp only [Ψ]; ring
          · exact gfAbsTrace_eq_zero_or_one _ _
          · exact gfAbsTrace_eq_zero_or_one _ _
  have hΨ_ker :
      (Finset.univ.filter fun z : GF2 (e * (2 * l)) ↦ Ψ z = 0) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [Ψ, hz]⟩
    have hlam_add1 : lam + 1 ≠ 0 := by
      intro h0
      apply hlam1
      calc
        lam = lam + 1 + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero 1, add_zero]
        _ = 1 := by rw [h0, zero_add]
    have hlam2_add1 : lam ^ 2 + 1 ≠ 0 := by
      rw [← one_pow (n := 2), ← add_pow_char lam 1 2]
      exact pow_ne_zero 2 hlam_add1
    have hz_eq : (lam ^ 2 + 1) * z = lam ^ 2 * gfTrace e (2 * l) z := by
      calc
        (lam ^ 2 + 1) * z = Ψ z + lam ^ 2 * gfTrace e (2 * l) z := by
              dsimp only [Ψ]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = lam ^ 2 * gfTrace e (2 * l) z := by rw [hz, zero_add]
    have htr0 : gfTrace e (2 * l) z = 0 := by
      have htr_both := congrArg (gfTrace e (2 * l)) hz_eq
      rw [gfTrace_mul_left (fixed_add (fixed_sq hlam) (one_pow _)),
        gfTrace_mul_left (fixed_sq hlam),
        gfTrace_eq_zero_of_fixed_of_even (gfTrace_pow_two_pow (by omega) (2 * l) z),
        mul_zero] at htr_both
      exact (mul_eq_zero.mp htr_both).resolve_left hlam2_add1
    rw [htr0, mul_zero] at hz_eq
    exact (mul_eq_zero.mp hz_eq).resolve_left hlam2_add1
  have hsq := normSq_teichmullerSum_eq hn1 F Ψ hF_diff
  rw [hΨ_ker, Finset.sum_singleton, teichmullerTwo_zero, hF0, omegaPow_zero, mul_one] at hsq
  have hexp : (2 : ℂ) ^ (e * (2 * l)) = (2 : ℂ) ^ (2 * (e * l)) := by ring
  rw [hexp] at hsq
  have hnorm_real : Complex.normSq (∑ x : GF2 (e * (2 * l)), omegaPow (F (teichmullerTwo x))) =
      (2 : ℝ) ^ (2 * (e * l)) := by
    exact_mod_cast hsq
  obtain ⟨u, v, huv⟩ := exists_gaussianInt_sum_omegaPow Finset.univ
    (fun x : GF2 (e * (2 * l)) ↦ F (teichmullerTwo x))
  rw [huv] at hnorm_real
  have hmem := gaussianInt_mem_of_normSq_eq_four_pow hnorm_real
  rw [hcorr_eq, huv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h | h <;> rw [h]
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; ring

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

private lemma val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one {n : ℕ} (hn : 2 ≤ n)
    {τ : ZMod (2 ^ n - 1)} (h : (modTwo n (teichmullerGen n)) ^ τ.val = 1) :
    τ = 0 := by
  have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have : NeZero (2 ^ n - 1) := ⟨hpos.ne'⟩
  by_contra hτ
  have hτ_pos : 0 < τ.val := Nat.pos_of_ne_zero fun hz ↦ hτ ((ZMod.val_eq_zero τ).mp hz)
  exact modTwo_teichmullerGen_pow_ne_one (by omega) hτ_pos (ZMod.val_lt τ) h

private lemma tau_eq_zero_of_twoMul_trace_shift {n : ℕ} (hn : 2 ≤ n) {τ : ZMod (2 ^ n - 1)}
    (h : ∀ t : ZMod (2 ^ n - 1),
      twoMulOfGF2 (gfAbsTrace n ((modTwo n (teichmullerGen n)) ^ t.val)) =
        twoMulOfGF2 (gfAbsTrace n ((modTwo n (teichmullerGen n)) ^ (t + τ).val))) :
    τ = 0 := by
  let α : GF2 n := modTwo n (teichmullerGen n)
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have h2self : ∀ u : GF2 n, twoMulOfGF2 u + twoMulOfGF2 u = 0 := fun u ↦ by
    rw [twoMulOfGF2_def]; split_ifs <;> decide
  refine val_eq_zero_of_modTwo_teichmullerGen_pow_eq_one hn
    (eq_one_of_gfAbsTrace_mul_eq_zero (by omega) fun x hx ↦ ?_)
  obtain ⟨r, hr⟩ := exists_pow_modTwo_teichmullerGen (by omega : 1 ≤ n) hx
  let t : ZMod (2 ^ n - 1) := (r.1 : ZMod (2 ^ n - 1))
  have ht' : α ^ t.val = x := by
    dsimp only [t, α]
    rw [ZMod.val_natCast_of_lt r.2, hr]
  have hadd := congrArg (fun z : ZMod 4 ↦
    z + twoMulOfGF2 (gfAbsTrace n (α ^ (t + τ).val))) (h t)
  rw [h2self, ← twoMulOfGF2_add
    (gfAbsTrace_eq_zero_or_one _ _) (gfAbsTrace_eq_zero_or_one _ _),
    ← gfAbsTrace_add, twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _)] at hadd
  have hpow : α ^ (t + τ).val = α ^ t.val * α ^ τ.val := by
    simpa only [α, map_pow, map_mul] using
      congrArg (modTwo n) (teichmullerGen_pow_val_add (by omega : 1 ≤ n) t τ)
  rw [hpow] at hadd
  have hfac : α ^ t.val + α ^ t.val * α ^ τ.val = (1 + α ^ τ.val) * x := by
    rw [← ht']; ring
  rw [hfac] at hadd
  exact hadd

private lemma two_mul_familyVSeq {e l : ℕ} (lam γ₀ : GF2 (e * (2 * l)))
    (t : ZMod (2 ^ (e * (2 * l)) - 1)) :
    (2 : ZMod 4) * familyVSeq e l lam γ₀ t =
      twoMulOfGF2
        (gfAbsTrace (e * (2 * l))
          ((modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ t.val)) := by
  have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
    have : (4 : ZMod 4) = 0 := by decide
    rw [this, zero_mul]
  have h22 :
      (2 : ZMod 4) *
          (2 * quadFormP e (2 * l) (teichmullerTwo lam * teichmullerGen (e * (2 * l)) ^ t.val)) =
        0 := by
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 4 by decide, hfour]
  dsimp only [familyVSeq]
  rw [mul_add, h22, add_zero, two_mul_grAbsTrace]
  congr 1
  rw [map_mul, map_add, map_one, modTwo_two_mul, add_zero, one_mul, map_pow]

private lemma not_familyV_none_eq_shift_some {e l : ℕ} (hn : 2 ≤ e * (2 * l))
    (lam γ₀ : GF2 (e * (2 * l))) (τ : ZMod (2 ^ (e * (2 * l)) - 1)) :
    ¬(∀ t : ZMod (2 ^ (e * (2 * l)) - 1),
      familyV e l lam none t = familyV e l lam (some γ₀) (t + τ)) := by
  intro hshift
  obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one (by omega : 1 ≤ e * (2 * l))
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  obtain ⟨r, hr⟩ := exists_pow_modTwo_teichmullerGen (by omega : 1 ≤ e * (2 * l)) hx₀_ne
  let t' : ZMod (2 ^ (e * (2 * l)) - 1) := (r.1 : ZMod (2 ^ (e * (2 * l)) - 1))
  have ht'' : (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ t'.val = x₀ := by
    dsimp only [t']
    rw [ZMod.val_natCast_of_lt r.2, hr]
  have hs := congrArg ((2 : ZMod 4) * ·) (hshift (t' - τ))
  rw [familyV_none, familyV_some, two_mul_familyVSeq, sub_add_cancel] at hs
  have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
    have : (4 : ZMod 4) = 0 := by decide
    rw [this, zero_mul]
  have h0_left :
      (2 : ZMod 4) *
          (2 * grAbsTrace (e * (2 * l)) (teichmullerGen (e * (2 * l)) ^ (t' - τ).val)) =
        0 := by
    rw [← mul_assoc, show (2 : ZMod 4) * 2 = 4 by decide, hfour]
  rw [h0_left] at hs
  have h0 := (twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _)).mp hs.symm
  rw [ht'', hx₀] at h0
  exact one_ne_zero h0

end Helpers

/-- All `2 ^ (e * (2 * l)) + 1` sequences in Family `𝒱` are cyclically distinct. -/
theorem familyV_cyclically_distinct {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    (lam : GF2 (e * (2 * l)))
    {i j : Option (GF2 (e * (2 * l)))} {τ : ZMod (2 ^ (e * (2 * l)) - 1)}
    (hshift : ∀ t : ZMod (2 ^ (e * (2 * l)) - 1),
      familyV e l lam i t = familyV e l lam j (t + τ)) :
    i = j ∧ τ = 0 := by
  have hn : 4 ≤ e * (2 * l) := by nlinarith
  have hn2 : 2 ≤ e * (2 * l) := by omega
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨rfl, tau_eq_zero_of_twoMul_trace_shift hn2 fun t ↦ ?_⟩
      have ht := hshift t
      rw [familyV_none] at ht
      simpa only [two_mul_grAbsTrace, map_pow] using ht
    | some γ₂ =>
      exact (not_familyV_none_eq_shift_some hn2 lam γ₂ τ hshift).elim
  | some γ₁ =>
    cases j with
    | none =>
      refine (not_familyV_none_eq_shift_some hn2 lam γ₁ (-τ) fun t ↦ ?_).elim
      have ht := (hshift (t - τ)).symm
      rw [sub_add_cancel] at ht
      rw [← sub_eq_add_neg]
      exact ht
    | some γ₂ =>
      have hτ : τ = 0 := tau_eq_zero_of_twoMul_trace_shift hn2 fun t ↦ by
        have hs := congrArg ((2 : ZMod 4) * ·) (hshift t)
        rw [familyV_some, familyV_some, two_mul_familyVSeq, two_mul_familyVSeq] at hs
        exact hs
      subst hτ
      refine ⟨?_, rfl⟩
      have hdiff0 : ∀ t : ZMod (2 ^ (e * (2 * l)) - 1),
          twoMulOfGF2
            (gfAbsTrace (e * (2 * l))
              ((γ₁ + γ₂) *
                (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ t.val)) = 0 := by
        intro t
        have hs := hshift t
        rw [familyV_some, familyV_some, add_zero, familyVSeq_def, familyVSeq_def] at hs
        have hcancel := add_right_cancel hs
        have hsub :
            grAbsTrace (e * (2 * l))
                ((1 + 2 * teichmullerTwo γ₁) * teichmullerGen (e * (2 * l)) ^ t.val) -
              grAbsTrace (e * (2 * l))
                ((1 + 2 * teichmullerTwo γ₂) * teichmullerGen (e * (2 * l)) ^ t.val) = 0 :=
          sub_eq_zero.mpr hcancel
        have h2eq :
            (2 : GR4 (e * (2 * l))) * (teichmullerTwo γ₁ - teichmullerTwo γ₂) =
              (2 : GR4 (e * (2 * l))) * teichmullerTwo (γ₁ + γ₂) :=
          (two_mul_eq_two_mul_iff _ _).mpr (by simp [CharTwo.sub_eq_add])
        rw [← grAbsTrace_sub, ← sub_mul, add_sub_add_left_eq_sub, ← mul_sub, h2eq, mul_assoc,
          two_mul (teichmullerTwo (γ₁ + γ₂) * teichmullerGen (e * (2 * l)) ^ t.val),
          grAbsTrace_add, ← two_mul, two_mul_grAbsTrace, map_mul, map_pow,
          modTwo_teichmullerTwo] at hsub
        exact hsub
      have hγ_sum : γ₁ + γ₂ = 0 := by
        by_contra hne
        obtain ⟨x₀, hx₀⟩ := exists_gfAbsTrace_eq_one (by omega : 1 ≤ e * (2 * l))
        let x := (γ₁ + γ₂)⁻¹ * x₀
        have hmul : (γ₁ + γ₂) * x = x₀ := mul_inv_cancel_left₀ hne x₀
        have hx_ne : x ≠ 0 := by
          intro hx0
          rw [hx0, mul_zero] at hmul
          rw [← hmul, gfAbsTrace_zero] at hx₀
          exact zero_ne_one hx₀
        obtain ⟨r, hr⟩ := exists_pow_modTwo_teichmullerGen (by omega : 1 ≤ e * (2 * l)) hx_ne
        let t : ZMod (2 ^ (e * (2 * l)) - 1) := (r.1 : ZMod (2 ^ (e * (2 * l)) - 1))
        have ht : (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ t.val = x := by
          dsimp only [t]
          rw [ZMod.val_natCast_of_lt r.2, hr]
        have h0 := (twoMulOfGF2_eq_zero_iff (gfAbsTrace_eq_zero_or_one _ _)).mp (hdiff0 t)
        rw [ht, hmul, hx₀] at h0
        exact one_ne_zero h0
      exact congrArg some (CharTwo.add_eq_zero.mp hγ_sum)

/-- Injectivity of the family map `familyV e l lam` (immediate from cyclic distinctness at shift
`0`). -/
theorem familyV_injective {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    (lam : GF2 (e * (2 * l))) :
    Function.Injective (familyV e l lam) := by
  intro i j hij
  exact (familyV_cyclically_distinct he hl lam (τ := 0)
    (fun t ↦ by simpa only [add_zero] using congrFun hij t)).1

/-- The image of `familyV e l lam` has cardinality `2 ^ (e * (2 * l)) + 1`. -/
theorem card_range_familyV {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    [Fintype (GF2 (e * (2 * l)))]
    [DecidableEq (QuadriphaseSeq (2 ^ (e * (2 * l)) - 1))]
    (lam : GF2 (e * (2 * l))) :
    (Finset.univ.image (familyV e l lam)).card = 2 ^ (e * (2 * l)) + 1 := by
  rw [Finset.card_image_of_injective _ (familyV_injective he hl lam),
    Finset.card_univ, card_familyV_index e l (by omega) hl]

/-- **Theorem 3 (Unconditional correlation spectrum of Family `𝒱`)**:
for `2 ≤ e`, `1 ≤ l`, `lam ^ (2 ^ e) = lam` with `lam ≠ 0, 1`, any two sequences `i, j` in
`familyV e l lam`, and any shift `τ` with `i ≠ j ∨ τ ≠ 0`,
`quadriphaseCorr (familyV e l lam i) (familyV e l lam j) τ` lies in `-1 + S`,
where `S` is the `ς`-spectrum from `varsigma_mem_spectrum`. -/
theorem familyV_nontrivial_corr_mem {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (i j : Option (GF2 (e * (2 * l)))) (τ : ZMod (2 ^ (e * (2 * l)) - 1))
    (hne : i ≠ j ∨ τ ≠ 0) :
    quadriphaseCorr (familyV e l lam i) (familyV e l lam j) τ ∈
      (if Even e then
        ({-1, -1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
          -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega,
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2), -1 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2),
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega,
          -1 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega} : Set ℂ)
      else
        ({-1, -1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
          -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega,
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (1 + omega),
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (1 - omega),
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (-1 + omega),
          -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * (-1 - omega)} : Set ℂ)) := by
  classical
  have hn1 : 1 ≤ e * (2 * l) := by nlinarith
  let α := modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))
  have hα0 : α ≠ 0 := by dsimp only [α]; rw [modTwo_teichmullerGen]; exact Units.ne_zero _
  have hδ_ne_one : ∀ σ : ZMod (2 ^ (e * (2 * l)) - 1), σ ≠ 0 → α ^ σ.val ≠ 1 := fun σ hσ ↦
    modTwo_teichmullerGen_pow_ne_one hn1
      (Nat.pos_of_ne_zero fun hz ↦ hσ ((ZMod.val_eq_zero σ).mp hz)) (ZMod.val_lt σ)
  rcases i with _ | γ₁ <;> rcases j with _ | γ₂
  · have hτ0 : τ ≠ 0 := hne.resolve_left (fun h ↦ h rfl)
    let δ := α ^ τ.val
    have hδ0 : δ ≠ 0 := pow_ne_zero _ hα0
    have hδ1 : δ ≠ 1 := hδ_ne_one τ hτ0
    have h1δ : 1 + δ ≠ 0 := by
      intro h0
      apply hδ1
      calc
        δ = 1 + (1 + δ) := by rw [← add_assoc, CharTwo.add_self_eq_zero 1, zero_add]
        _ = 1 := by rw [h0, add_zero]
    let g : GR4 (e * (2 * l)) → ℂ :=
      fun X ↦ omegaPow (2 * grAbsTrace (e * (2 * l)) ((1 - teichmullerTwo δ) * X))
    have hg0 : g 0 = 1 := by simp [g, grAbsTrace_zero]
    have hcorr :
        quadriphaseCorr (familyV e l lam none) (familyV e l lam none) τ =
          (∑ x : GF2 (e * (2 * l)),
            omegaPow (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) ((1 + δ) * x)))) - 1 := by
      calc
        quadriphaseCorr (familyV e l lam none) (familyV e l lam none) τ
          = ∑ t : ZMod (2 ^ (e * (2 * l)) - 1), g (teichmullerGen (e * (2 * l)) ^ t.val) := by
              rw [quadriphaseCorr_def, familyV_none]
              dsimp only [g]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1
              rw [teichmullerGen_pow_val_add hn1]
              rw [teichmullerGen_pow (e * (2 * l)) τ.val,
                sub_mul, one_mul, grAbsTrace_sub, mul_sub]
              dsimp only [δ]
              rw [mul_comm (teichmullerGen (e * (2 * l)) ^ t.val)]
        _ = (∑ x : GF2 (e * (2 * l)), g (teichmullerTwo x)) - 1 :=
              sum_zmod_teichmullerGen_eq hn1 g hg0
        _ = (∑ x : GF2 (e * (2 * l)),
              omegaPow (twoMulOfGF2 (gfAbsTrace (e * (2 * l)) ((1 + δ) * x)))) - 1 := by
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [g]
              rw [two_mul_grAbsTrace, map_mul, map_sub, map_one, modTwo_teichmullerTwo,
                modTwo_teichmullerTwo, CharTwo.sub_eq_add]
    rw [hcorr, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn1 (1 + δ),
      ite_eq_right_iff.mpr fun h ↦ absurd h h1δ, zero_sub]
    split_ifs <;> simp
  · have hmem := crossCorr_some_none_mem he hl hlam hlam1 γ₂ (-τ)
    rw [quadriphaseCorr_symm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hstar :
        starRingEnd ℂ (quadriphaseCorr (familyV e l lam (some γ₂)) (familyV e l lam none) (-τ)) ∈
          ({-1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
            -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega} : Set ℂ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hmem with h | h | h | h <;> rw [h]
      · left; simp only [map_add, map_neg, map_one, map_pow, map_ofNat]
      · right; left; simp only [map_sub, map_neg, map_one, map_pow, map_ofNat]
      · right; right; right
        simp only [map_add, map_neg, map_one, map_mul, map_pow, map_ofNat, star_omega]; ring
      · right; right; left
        simp only [map_sub, map_neg, map_one, map_mul, map_pow, map_ofNat, star_omega]; ring
    split_ifs <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstar ⊢
        rcases hstar with h | h | h | h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
        · right; right; right; right; left; exact h
  · have hmem := crossCorr_some_none_mem he hl hlam hlam1 γ₁ τ
    split_ifs <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with h | h | h | h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
        · right; right; right; right; left; exact h
  · let δ := α ^ τ.val
    have hcorr :
        quadriphaseCorr (familyV e l lam (some γ₁)) (familyV e l lam (some γ₂)) τ =
          varsigma e l lam γ₁ γ₂ δ - 1 := by
      calc
        quadriphaseCorr (familyV e l lam (some γ₁)) (familyV e l lam (some γ₂)) τ
          = ∑ t : ZMod (2 ^ (e * (2 * l)) - 1),
              omegaPow (varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerGen (e * (2 * l)) ^ t.val)) := by
              rw [quadriphaseCorr_def, familyV_some, familyV_some]
              dsimp only [familyVSeq, varsigmaPhase]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1
              rw [teichmullerGen_pow_val_add hn1]
              rw [teichmullerGen_pow (e * (2 * l)) τ.val]
              have hlin :
                  (1 + 2 * teichmullerTwo γ₁ - (1 + 2 * teichmullerTwo γ₂) * teichmullerTwo δ) *
                      (teichmullerGen (e * (2 * l)) ^ t.val) =
                    (1 + 2 * teichmullerTwo γ₁) * (teichmullerGen (e * (2 * l)) ^ t.val) -
                      (1 + 2 * teichmullerTwo γ₂) *
                        (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ) := by
                ring
              have hfour : ∀ w : ZMod 4, (4 : ZMod 4) * w = 0 := fun w ↦ by
                have : (4 : ZMod 4) = 0 := by decide
                rw [this, zero_mul]
              rw [hlin, grAbsTrace_sub]
              calc
                grAbsTrace (e * (2 * l))
                      ((1 + 2 * teichmullerTwo γ₁) * (teichmullerGen (e * (2 * l)) ^ t.val)) +
                    2 * quadFormP e (2 * l)
                      (teichmullerTwo lam * (teichmullerGen (e * (2 * l)) ^ t.val)) -
                  (grAbsTrace (e * (2 * l))
                      ((1 + 2 * teichmullerTwo γ₂) *
                        (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ)) +
                    2 * quadFormP e (2 * l)
                      (teichmullerTwo lam *
                        (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ)))
                  = (grAbsTrace (e * (2 * l))
                        ((1 + 2 * teichmullerTwo γ₁) * (teichmullerGen (e * (2 * l)) ^ t.val)) -
                      grAbsTrace (e * (2 * l))
                        ((1 + 2 * teichmullerTwo γ₂) *
                          (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ))) +
                    2 * (quadFormP e (2 * l)
                        (teichmullerTwo lam * (teichmullerGen (e * (2 * l)) ^ t.val)) +
                      quadFormP e (2 * l)
                        (teichmullerTwo lam * teichmullerTwo δ *
                          (teichmullerGen (e * (2 * l)) ^ t.val))) -
                    4 * quadFormP e (2 * l)
                      (teichmullerTwo lam *
                        (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ)) := by
                    have hassoc :
                        teichmullerTwo lam *
                            (teichmullerGen (e * (2 * l)) ^ t.val * teichmullerTwo δ) =
                          teichmullerTwo lam * teichmullerTwo δ *
                            (teichmullerGen (e * (2 * l)) ^ t.val) := by
                      ring
                    rw [hassoc]; ring
                _ = _ := by rw [hfour, sub_zero]
        _ = (∑ x : GF2 (e * (2 * l)),
              omegaPow (varsigmaPhase e l lam γ₁ γ₂ δ (teichmullerTwo x))) - 1 :=
              sum_zmod_teichmullerGen_eq hn1
                (fun X ↦ omegaPow (varsigmaPhase e l lam γ₁ γ₂ δ X))
                (by rw [varsigmaPhase_zero, omegaPow_zero])
        _ = varsigma e l lam γ₁ γ₂ δ - 1 := by
              rw [varsigma_def e l lam γ₁ γ₂ δ]
              dsimp only [varsigmaPhase]
    by_cases hτ0 : τ = 0
    · have hγ_ne : γ₁ ≠ γ₂ := fun h ↦ (hne.resolve_right (not_not.mpr hτ0)) (congrArg some h)
      have hδ1 : δ = 1 := by dsimp only [δ]; rw [hτ0, ZMod.val_zero, pow_zero]
      have hγ_sum : γ₁ + γ₂ ≠ 0 := by
        intro h0
        apply hγ_ne
        calc
          γ₁ = (γ₁ + γ₂) + γ₂ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = γ₂ := by rw [h0, zero_add]
      have hvarsig0 : varsigma e l lam γ₁ γ₂ δ = 0 := by
        rw [varsigma_def, hδ1, teichmullerTwo_one]
        have hsum :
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
                2 * (teichmullerTwo γ₁ * teichmullerTwo x -
                  teichmullerTwo γ₂ * teichmullerTwo x) := by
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
          rw [two_mul D, grAbsTrace_add, ← two_mul (grAbsTrace (e * (2 * l)) D),
            two_mul_grAbsTrace]
          congr 2
          dsimp only [D]
          simp only [map_sub, map_mul, modTwo_teichmullerTwo, CharTwo.sub_eq_add]
          ring
        rw [hsum, sum_omegaPow_twoMulOfGF2_gfAbsTrace hn1 (γ₁ + γ₂),
          ite_eq_right_iff.mpr fun h ↦ absurd h hγ_sum]
      rw [hcorr, hvarsig0, zero_sub]
      split_ifs <;> simp
    · have hδ1 : δ ≠ 1 := hδ_ne_one τ hτ0
      have hmem := varsigma_mem_spectrum he hl hlam hlam0 hlam1 γ₁ γ₂ hδ1
      rw [hcorr]
      split_ifs at hmem ⊢ <;>
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
          rcases hmem with h | h | h | h | h | h | h | h | h <;> rw [h]
          · left; ring
          · right; left; ring
          · right; right; left; ring
          · right; right; right; left; ring
          · right; right; right; right; left; ring
          · right; right; right; right; right; left; ring
          · right; right; right; right; right; right; left; ring
          · right; right; right; right; right; right; right; left; ring
          · right; right; right; right; right; right; right; right; ring

/-- **Theorem 3 (9-element correlation spectrum for even `e`)**:
under `heven : Even e`, every nontrivial correlation `quadriphaseCorr (familyV e l lam i)
(familyV e l lam j) τ` (`i ≠ j ∨ τ ≠ 0`) lies in
`{-1, -1 ± 2^(e*l), -1 ± 2^(e*l) * ω, -1 ± 2^((n+e)/2), -1 ± 2^((n+e)/2) * ω}`. -/
theorem familyV_nontrivial_corr_mem_of_even {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (he : 2 ≤ e) (hl : 1 ≤ l) (heven : Even e)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (i j : Option (GF2 (e * (2 * l)))) (τ : ZMod (2 ^ (e * (2 * l)) - 1))
    (hne : i ≠ j ∨ τ ≠ 0) :
    quadriphaseCorr (familyV e l lam i) (familyV e l lam j) τ ∈
      ({-1, -1 + (2 : ℂ) ^ (e * l), -1 - (2 : ℂ) ^ (e * l),
        -1 + (2 : ℂ) ^ (e * l) * omega, -1 - (2 : ℂ) ^ (e * l) * omega,
        -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2), -1 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2),
        -1 + (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega,
        -1 - (2 : ℂ) ^ ((e * (2 * l) + e) / 2) * omega} : Set ℂ) := by
  have h := familyV_nontrivial_corr_mem he hl hlam hlam0 hlam1 i j τ hne
  simpa [heven] using h

end

end Papers.arxiv_1101_3398
