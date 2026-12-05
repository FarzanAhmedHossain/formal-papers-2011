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

/-!
# Cyclotomic Minimal Polynomial Degrees, Distinctness, and Hensel-Quotient Reduction

This module establishes the finite-field minimal-polynomial degree and distinctness results for
`2`-cyclotomic leaders `1 + 2 ^ k` over `ZMod 2` (Section 2.3 and Section 3.2 of Wenping Ma,
`arXiv:1101.3398v1`), together with the Hensel-quotient characteristic-polynomial reduction:

- `modTwo_teichmullerGen_pow_eq_one_iff`: `(modTwo n (teichmullerGen n)) ^ k = 1 ↔ (2 ^ n - 1) ∣ k`.
- `natDegree_minpoly_pow_one_add_two_pow_lt_half`: for `1 ≤ k` and `2 * k < n`,
  `(minpoly (ZMod 2) ((modTwo n (teichmullerGen n)) ^ (1 + 2 ^ k))).natDegree = n`.
- `natDegree_minpoly_pow_one_add_two_pow_half`: for `1 ≤ h` and `n = 2 * h`,
  `(minpoly (ZMod 2) ((modTwo (2 * h) (teichmullerGen (2 * h))) ^ (1 + 2 ^ h))).natDegree = h`.
- `minpoly_pow_one_add_two_pow_ne`: pairwise distinctness of minimal polynomials over `ZMod 2`
  for distinct `k` in `1 ≤ k ≤ n / 2`.
- `exists_monic_quot_isCharacteristicPolyGF2`: if `f : Polynomial (ZMod 4)` is monic and
  annihilates `t ↦ grAbsTrace n (c * β ^ t.val) + twoMulOfZ2 (u t)` (`modTwo n c ≠ 0`), then
  `n ≤ f.natDegree` and there exists monic `q` with `q.natDegree + n = f.natDegree` such that
  `minpoly (ZMod 2) (modTwo n β) * polyMod2 q` annihilates `u` over `ZMod 2`.

## Main declarations

- `Papers.arxiv_1101_3398.modTwo_teichmullerGen_pow_eq_one_iff`.
- `Papers.arxiv_1101_3398.natDegree_minpoly_pow_one_add_two_pow_lt_half`,
  `Papers.arxiv_1101_3398.natDegree_minpoly_pow_one_add_two_pow_half`,
  `Papers.arxiv_1101_3398.minpoly_pow_one_add_two_pow_ne`.
- `Papers.arxiv_1101_3398.exists_monic_quot_isCharacteristicPolyGF2`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 2.3 (`Linear Span`): cyclotomic coset sizes `n_i | n` for exponents `1 + 2^k`.
  - Section 3.2 (proof of Theorem 2) and Section 4 (proof of Theorem 5): Hensel-quotient
    decomposition of monic characteristic polynomials over `ZMod 4`.

## Formalization notes

None.
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section CyclotomicMinpoly

private lemma modTwo_teichmullerGen_ne_zero' (n : ℕ) :
    modTwo n (teichmullerGen n) ≠ 0 := by
  rw [modTwo_teichmullerGen]; exact Units.ne_zero _

private lemma modTwo_teichmullerGen_pow_period' {n : ℕ} (hn : 1 ≤ n) :
    (modTwo n (teichmullerGen n)) ^ (2 ^ n - 1) = 1 := by
  let g := Classical.choose (IsCyclic.exists_generator (α := (GF2 n)ˣ))
  have hg : ∀ u : (GF2 n)ˣ, u ∈ Subgroup.zpowers g :=
    Classical.choose_spec (IsCyclic.exists_generator (α := (GF2 n)ˣ))
  have hord : orderOf g = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, natCard_gf2 (by omega)]
  have h1 : g ^ (2 ^ n - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  simpa only [modTwo_teichmullerGen, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val h1

/-- A power of the primitive root `α = modTwo n (teichmullerGen n)` equals `1` if and only if
`2 ^ n - 1` divides the exponent. -/
lemma modTwo_teichmullerGen_pow_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (modTwo n (teichmullerGen n)) ^ k = 1 ↔ (2 ^ n - 1) ∣ k := by
  constructor
  · intro hk
    rcases eq_or_ne n 1 with rfl | hn2
    · norm_num
    · have hn_ge2 : 2 ≤ n := by omega
      have hL_gt1 : 1 < 2 ^ n - 1 := by
        have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn_ge2
        omega
      have : NeZero (2 ^ n - 1) := ⟨by omega⟩
      let r : ZMod (2 ^ n - 1) := ((k % (2 ^ n - 1) : ℕ) : ZMod (2 ^ n - 1))
      have hr_val : r.val = k % (2 ^ n - 1) :=
        ZMod.val_natCast_of_lt (Nat.mod_lt k (by omega))
      have hpow_r : (modTwo n (teichmullerGen n)) ^ r.val = 1 := by
        rw [hr_val]
        have hdiv : (modTwo n (teichmullerGen n)) ^ k =
            ((modTwo n (teichmullerGen n)) ^ (2 ^ n - 1)) ^ (k / (2 ^ n - 1)) *
              (modTwo n (teichmullerGen n)) ^ (k % (2 ^ n - 1)) := by
          conv_lhs => rw [← Nat.div_add_mod k (2 ^ n - 1), pow_add, pow_mul]
        rw [hk, modTwo_teichmullerGen_pow_period' hn, one_pow, one_mul] at hdiv
        exact hdiv.symm
      have hr0 : r = 0 := by
        by_contra hr_ne
        let f : ZMod (2 ^ n - 1) → {x : GF2 n // x ≠ 0} := fun t ↦
          ⟨(modTwo n (teichmullerGen n)) ^ t.val,
            pow_ne_zero _ (modTwo_teichmullerGen_ne_zero' n)⟩
        have hsurj : Function.Surjective f := by
          rintro ⟨x, hx⟩
          obtain ⟨t, ht⟩ := exists_pow_modTwo_teichmullerGen hn hx
          refine ⟨(t.1 : ZMod (2 ^ n - 1)), Subtype.ext ?_⟩
          dsimp only [f]
          rw [ZMod.val_natCast_of_lt t.2, ht]
        have hcard : Fintype.card (ZMod (2 ^ n - 1)) = Fintype.card {x : GF2 n // x ≠ 0} := by
          rw [ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : GF2 n),
            card_gf2 (by omega)]
        have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
        have heq : f r = f 0 :=
          Subtype.ext (by dsimp only [f]; rw [hpow_r, ZMod.val_zero, pow_zero])
        exact hr_ne (hinj heq)
      have hmod0 : k % (2 ^ n - 1) = 0 := by
        rw [← hr_val, hr0, ZMod.val_zero]
      exact Nat.dvd_of_mod_eq_zero hmod0
  · rintro ⟨q, rfl⟩
    rw [pow_mul, modTwo_teichmullerGen_pow_period' hn, one_pow]

private lemma inv_mem_adjoin_of_ne_zero' {n : ℕ} {y w : GF2 n}
    (hw : w ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))) (hw0 : w ≠ 0) :
    w⁻¹ ∈ Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n)) := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card K + 1) ↦ (⟨w ^ (k.1 + 1),
      Subalgebra.pow_mem K hw _⟩ : K)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  have hab_val : w ^ (a.1 + 1) = w ^ (b.1 + 1) := congrArg Subtype.val hab
  have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  have hexists_pow : ∃ m : ℕ, w ^ (m + 1) = 1 := by
    rcases hlt_or with hlt | hgt
    · refine ⟨b.1 - a.1 - 1, ?_⟩
      have hsub : a.1 + 1 + (b.1 - a.1 - 1 + 1) = b.1 + 1 := by omega
      have hmul : w ^ (a.1 + 1) * w ^ (b.1 - a.1 - 1 + 1) = w ^ (a.1 + 1) * 1 := by
        rw [← pow_add, hsub, mul_one, hab_val]
      exact mul_left_cancel₀ (pow_ne_zero _ hw0) hmul
    · refine ⟨a.1 - b.1 - 1, ?_⟩
      have hsub : b.1 + 1 + (a.1 - b.1 - 1 + 1) = a.1 + 1 := by omega
      have hmul : w ^ (b.1 + 1) * w ^ (a.1 - b.1 - 1 + 1) = w ^ (b.1 + 1) * 1 := by
        rw [← pow_add, hsub, mul_one, hab_val]
      exact mul_left_cancel₀ (pow_ne_zero _ hw0) hmul
  obtain ⟨m, hm⟩ := hexists_pow
  have hinv_eq : w⁻¹ = w ^ m := by
    apply mul_left_cancel₀ hw0
    rw [mul_inv_cancel₀ hw0, ← pow_succ', hm]
  rw [hinv_eq]
  exact Subalgebra.pow_mem K hw m

private lemma card_adjoin_eq_two_pow_natDegree {n : ℕ} {y : GF2 n} :
    @Fintype.card (Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))) (Fintype.ofFinite _) =
      2 ^ (minpoly (ZMod 2) y).natDegree := by
  classical
  let instFinK : Fintype (Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))) := Fintype.ofFinite _
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  let d := (minpoly (ZMod 2) y).natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y)
  let basisMap : (Fin d → ZMod 2) → K := fun v ↦
    ⟨∑ i : Fin d, algebraMap (ZMod 2) (GF2 n) (v i) * y ^ i.1,
      Subalgebra.sum_mem K fun i _ ↦ Subalgebra.mul_mem K (Subalgebra.algebraMap_mem K _)
        (Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)⟩
  have hbij : Function.Bijective basisMap := by
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ hv
      have hval : (∑ i : Fin d, algebraMap (ZMod 2) (GF2 n) (v₁ i - v₂ i) * y ^ i.1) = 0 := by
        have hsub := sub_eq_zero.mpr (congrArg Subtype.val hv)
        rw [← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with i
        rw [map_sub, sub_mul]
      let p : Polynomial (ZMod 2) :=
        ∑ i : Fin d, Polynomial.C (v₁ i - v₂ i) * Polynomial.X ^ i.1
      have hp_eval : p.eval₂ (algebraMap (ZMod 2) (GF2 n)) y = 0 := by
        dsimp only [p]
        rw [← Polynomial.coe_eval₂RingHom, map_sum]
        convert hval using 2 with i
        simp
      have hp_deg : p.natDegree < d := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hd_pos, fun i _ ↦ ?_⟩
        dsimp only [Function.comp_apply]
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) i.2)
      have hp0 : p = 0 := by
        by_contra hp_ne
        have hdvd := minpoly.dvd (ZMod 2) y (by rwa [Polynomial.aeval_def])
        exact not_le_of_gt hp_deg (Polynomial.natDegree_le_of_dvd hdvd hp_ne)
      ext i
      have hcoeff : p.coeff i.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
      dsimp only [p] at hcoeff
      have hcoeff_sum : (∑ j : Fin d,
          (Polynomial.C (v₁ j - v₂ j) * Polynomial.X ^ j.1).coeff i.1) = 0 := by
        have h1 : ∀ (S : Finset (Fin d)) (g : Fin d → Polynomial (ZMod 2)),
            (∑ j ∈ S, g j).coeff i.1 = ∑ j ∈ S, (g j).coeff i.1 := by
          intro S g
          refine Finset.induction_on S ?_ ?_
          · simp
          · intro a S ha ih
            rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
        rw [← h1]
        exact hcoeff
      rw [Finset.sum_eq_single i] at hcoeff_sum
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte,
          mul_one] at hcoeff_sum
        exact sub_eq_zero.mp hcoeff_sum
      · intro j _ hj
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hj.symm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · rintro ⟨w, hw⟩
      dsimp only [K] at hw
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
      obtain ⟨q, rfl⟩ := hw
      let r := q %ₘ minpoly (ZMod 2) y
      have hr_deg : r.natDegree < d :=
        Polynomial.natDegree_modByMonic_lt q (minpoly.monic (Algebra.IsIntegral.isIntegral y))
          (fun h1 ↦ by
            have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod 2) y)
            rw [h1, Polynomial.natDegree_one] at hpos
            omega)
      have hr_eval : r.eval₂ (algebraMap (ZMod 2) (GF2 n)) y = Polynomial.aeval y q := by
        have hdiv := Polynomial.modByMonic_add_div q (minpoly (ZMod 2) y)
        have h1 := congrArg (Polynomial.aeval y) hdiv
        rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
        exact h1
      refine ⟨fun i ↦ r.coeff i.1, Subtype.ext ?_⟩
      dsimp only [basisMap]
      change _ = Polynomial.aeval y q
      rw [← hr_eval, Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) (GF2 n)) hr_deg y,
        Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [hk]
  have hcard := @Fintype.card_of_bijective (Fin d → ZMod 2) K _ instFinK basisMap hbij
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hcard.symm

/-- If `(minpoly (ZMod 2) y).natDegree = d` with `1 ≤ d`, then `y ^ (2 ^ d) = y`. -/
lemma pow_two_pow_eq_self_of_natDegree_minpoly {n d : ℕ} {y : GF2 n}
    (hy_deg : (minpoly (ZMod 2) y).natDegree = d) :
    y ^ (2 ^ d) = y := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  have hcard_eq : Fintype.card K = 2 ^ d := by
    rw [← hy_deg]
    convert card_adjoin_eq_two_pow_natDegree
  by_cases hy0 : y = 0
  · subst hy0; simp [zero_pow (pow_ne_zero d (by decide : (2 : ℕ) ≠ 0))]
  · have hyK : y ∈ K := Algebra.self_mem_adjoin_singleton _ _
    have hyinvK : y⁻¹ ∈ K := inv_mem_adjoin_of_ne_zero' hyK hy0
    let yu : Kˣ := ⟨⟨y, hyK⟩, ⟨y⁻¹, hyinvK⟩,
      Subtype.ext (mul_inv_cancel₀ hy0), Subtype.ext (inv_mul_cancel₀ hy0)⟩
    have hord_dvd : orderOf yu ∣ Fintype.card Kˣ := orderOf_dvd_card
    have hcard_u : Fintype.card Kˣ = 2 ^ d - 1 := by
      have hbij : Fintype.card Kˣ = Fintype.card {x : K // x ≠ 0} :=
        Fintype.card_of_bijective
          (f := fun u : Kˣ ↦ (⟨u.1, Units.ne_zero u⟩ : {x : K // x ≠ 0}))
          ⟨fun a b hab ↦ Units.ext (congrArg Subtype.val hab),
           fun ⟨⟨x, hxK⟩, hx0⟩ ↦
             have hxne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
             ⟨⟨⟨x, hxK⟩, ⟨x⁻¹, inv_mem_adjoin_of_ne_zero' hxK hxne⟩,
               Subtype.ext (mul_inv_cancel₀ hxne),
               Subtype.ext (inv_mul_cancel₀ hxne)⟩, rfl⟩⟩
      rw [hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : K), hcard_eq]
    rw [hcard_u] at hord_dvd
    have hpow_u : yu ^ (2 ^ d - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hpow_y1 : y ^ (2 ^ d - 1) = 1 := congrArg (fun u : Kˣ ↦ (u.1 : GF2 n)) hpow_u
    have hsub1 : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [← hsub1, pow_succ, hpow_y1, one_mul]

/-- If `y ^ (2 ^ r) = y` with `1 ≤ r`, then `(minpoly (ZMod 2) y).natDegree ≤ r`. -/
lemma natDegree_minpoly_le_of_pow_two_pow_eq_self {n r : ℕ} (hr : 1 ≤ r) {y : GF2 n}
    (hyr : y ^ (2 ^ r) = y) :
    (minpoly (ZMod 2) y).natDegree ≤ r := by
  classical
  let K := Algebra.adjoin (ZMod 2) ({y} : Set (GF2 n))
  have : Fintype K := Fintype.ofFinite K
  let P : Polynomial (GF2 n) := Polynomial.X ^ (2 ^ r) - Polynomial.X
  have h2r_gt1 : 1 < 2 ^ r := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hP_deg : P.natDegree = 2 ^ r := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (2 ^ r)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact h2r_gt1
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hfix : ∀ z ∈ K, z ^ (2 ^ r) = z := by
    intro z hz
    dsimp only [K] at hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨q, rfl⟩ := hz
    change (Polynomial.aeval y q) ^ (2 ^ r) = Polynomial.aeval y q
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, sum_pow_char_pow (R := GF2 n) 2 r]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm k (2 ^ r), pow_mul, hyr]
    have h01 : q.coeff k = 0 ∨ q.coeff k = 1 := by generalize q.coeff k = a; revert a; decide
    rcases h01 with h0 | h1
    · simp [h0, zero_pow (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0))]
    · simp [h1]
  have hsub : Finset.univ.image (fun z : K ↦ z.1) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨z, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp only [P]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hfix z.1 z.2, sub_self]
  have hcard_img : (Finset.univ.image (fun z : K ↦ z.1)).card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  have hle_roots : Fintype.card K ≤ P.roots.card := by
    rw [← hcard_img]
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
  have hcardK : Fintype.card K = 2 ^ (minpoly (ZMod 2) y).natDegree := by
    convert card_adjoin_eq_two_pow_natDegree
  rw [hcardK] at hle_roots
  have hle_pow : 2 ^ (minpoly (ZMod 2) y).natDegree ≤ 2 ^ r :=
    hle_roots.trans ((Polynomial.card_roots' P).trans_eq hP_deg)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_pow

private lemma prod_one_add_two_pow_lt_two_pow_sub_one {n k d : ℕ}
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdk : d + k + 1 ≤ n) :
    0 < (1 + 2 ^ k) * (2 ^ d - 1) ∧ (1 + 2 ^ k) * (2 ^ d - 1) < 2 ^ n - 1 := by
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2d_gt1 : 1 < 2 ^ d := Nat.one_lt_two_pow_iff.mpr (by omega)
  refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
  have h1k : 1 + 2 ^ k ≤ 2 ^ (k + 1) := by
    rw [pow_succ]; omega
  have hmul_le : (1 + 2 ^ k) * 2 ^ d ≤ 2 ^ n := by
    calc
      (1 + 2 ^ k) * 2 ^ d ≤ 2 ^ (k + 1) * 2 ^ d := Nat.mul_le_mul_right _ h1k
      _ = 2 ^ (k + 1 + d) := (pow_add 2 (k + 1) d).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h1k_ge3 : 3 ≤ 1 + 2 ^ k := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    omega
  have hexpand : (1 + 2 ^ k) * (2 ^ d - 1) + (1 + 2 ^ k) = (1 + 2 ^ k) * 2 ^ d := by
    zify [h2d_pos]; ring
  omega

/-- For `1 ≤ k` and `2 * k < n`, `α ^ (1 + 2 ^ k)` (`α = modTwo n (teichmullerGen n)`) has
minimal polynomial over `ZMod 2` of full degree `n`. -/
theorem natDegree_minpoly_pow_one_add_two_pow_lt_half {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (minpoly (ZMod 2) ((modTwo n (teichmullerGen n)) ^ (1 + 2 ^ k))).natDegree = n := by
  let α := modTwo n (teichmullerGen n)
  let γ := α ^ (1 + 2 ^ k)
  have hn : 1 ≤ n := by omega
  apply le_antisymm
  · exact natDegree_minpoly_le_of_pow_two_pow_eq_self hn (gf2_pow_two_pow (by omega) γ)
  · let d := (minpoly (ZMod 2) γ).natDegree
    have hd1 : 1 ≤ d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral γ)
    have hγd : γ ^ (2 ^ d) = γ := pow_two_pow_eq_self_of_natDegree_minpoly rfl
    have hγ0 : γ ≠ 0 := pow_ne_zero _ (modTwo_teichmullerGen_ne_zero' n)
    have hpow1 : α ^ ((1 + 2 ^ k) * (2 ^ d - 1)) = 1 := by
      have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hsub : 1 + (2 ^ d - 1) = 2 ^ d := Nat.add_sub_of_le h2d_pos
      apply mul_left_cancel₀ hγ0
      calc
        γ * α ^ ((1 + 2 ^ k) * (2 ^ d - 1))
          = (α ^ (1 + 2 ^ k)) ^ 1 * (α ^ (1 + 2 ^ k)) ^ (2 ^ d - 1) := by
              rw [pow_one, pow_mul]
        _ = (α ^ (1 + 2 ^ k)) ^ (1 + (2 ^ d - 1)) := (pow_add _ _ _).symm
        _ = γ ^ (2 ^ d) := by rw [hsub]
        _ = γ * 1 := by rw [hγd, mul_one]
    have hdvd : (2 ^ n - 1) ∣ (1 + 2 ^ k) * (2 ^ d - 1) :=
      (modTwo_teichmullerGen_pow_eq_one_iff hn _).mp hpow1
    by_contra hlt
    push Not at hlt
    change d < n at hlt
    by_cases hlow : d + k + 1 ≤ n
    · obtain ⟨hpos, hlt_bound⟩ := prod_one_add_two_pow_lt_two_pow_sub_one hk hd1 hlow
      exact not_le_of_gt hlt_bound (Nat.le_of_dvd hpos hdvd)
    · have hid :
          (1 + 2 ^ k) * (2 ^ (n - d) - 1) * 2 ^ d + (1 + 2 ^ k) * (2 ^ d - 1) =
            (1 + 2 ^ k) * (2 ^ n - 1) := by
        have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have h2nd_pos : 1 ≤ 2 ^ (n - d) := Nat.one_le_two_pow
        have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        zify [h2d_pos, h2nd_pos, h2n_pos]
        have hpow_n : ((2 : ℤ) ^ (n - d)) * ((2 : ℤ) ^ d) = (2 : ℤ) ^ n := by
          norm_cast; rw [← pow_add, Nat.sub_add_cancel (by omega)]
        linear_combination (1 + (2 : ℤ) ^ k) * hpow_n
      have hdvd_mul : (2 ^ n - 1) ∣ (1 + 2 ^ k) * (2 ^ (n - d) - 1) * 2 ^ d := by
        have hdvd_rhs : (2 ^ n - 1) ∣ (1 + 2 ^ k) * (2 ^ n - 1) := dvd_mul_left _ _
        exact (Nat.dvd_add_left hdvd).mp (hid ▸ hdvd_rhs)
      have hcop : Nat.Coprime (2 ^ n - 1) (2 ^ d) := by
        refine Nat.Coprime.pow_right d ?_
        refine Nat.coprime_two_right.mpr ?_
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        exact ⟨2 ^ (n - 1) - 1, by omega⟩
      have hdvd_compl : (2 ^ n - 1) ∣ (1 + 2 ^ k) * (2 ^ (n - d) - 1) :=
        hcop.dvd_of_dvd_mul_right hdvd_mul
      have hnd1 : 1 ≤ n - d := by omega
      have hndk : n - d + k + 1 ≤ n := by omega
      obtain ⟨hpos, hlt_bound⟩ := prod_one_add_two_pow_lt_two_pow_sub_one hk hnd1 hndk
      exact not_le_of_gt hlt_bound (Nat.le_of_dvd hpos hdvd_compl)

/-- For `1 ≤ h` and `n = 2 * h`, `α ^ (1 + 2 ^ h)` (`α = modTwo (2 * h) (teichmullerGen (2 * h))`)
has minimal polynomial over `ZMod 2` of degree `h`. -/
theorem natDegree_minpoly_pow_one_add_two_pow_half {h : ℕ} (hh : 1 ≤ h) :
    (minpoly (ZMod 2) ((modTwo (2 * h) (teichmullerGen (2 * h))) ^ (1 + 2 ^ h))).natDegree = h := by
  let α := modTwo (2 * h) (teichmullerGen (2 * h))
  let γ := α ^ (1 + 2 ^ h)
  have hn : 1 ≤ 2 * h := by omega
  apply le_antisymm
  · refine natDegree_minpoly_le_of_pow_two_pow_eq_self hh ?_
    have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2n_pos : 1 ≤ 2 ^ (2 * h) := Nat.one_le_two_pow
    have hid : (1 + 2 ^ h) * (2 ^ h - 1) = 2 ^ (2 * h) - 1 := by
      zify [h2h_pos, h2n_pos]
      have hsq : ((2 : ℤ) ^ h) * ((2 : ℤ) ^ h) = (2 : ℤ) ^ (2 * h) := by
        norm_cast; rw [← pow_add, two_mul]
      linear_combination hsq
    have hpow1 : α ^ ((1 + 2 ^ h) * (2 ^ h - 1)) = 1 := by
      rw [hid]; exact modTwo_teichmullerGen_pow_period' hn
    have hsub : 1 + (2 ^ h - 1) = 2 ^ h := Nat.add_sub_of_le h2h_pos
    calc
      γ ^ (2 ^ h) = (α ^ (1 + 2 ^ h)) ^ (1 + (2 ^ h - 1)) := by rw [hsub]
      _ = α ^ (1 + 2 ^ h) * (α ^ (1 + 2 ^ h)) ^ (2 ^ h - 1) := by rw [pow_add, pow_one]
      _ = γ * α ^ ((1 + 2 ^ h) * (2 ^ h - 1)) := by rw [← pow_mul]
      _ = γ := by rw [hpow1, mul_one]
  · let d := (minpoly (ZMod 2) γ).natDegree
    have hd1 : 1 ≤ d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral γ)
    have hγd : γ ^ (2 ^ d) = γ := pow_two_pow_eq_self_of_natDegree_minpoly rfl
    have hγ0 : γ ≠ 0 := pow_ne_zero _ (modTwo_teichmullerGen_ne_zero' (2 * h))
    have hpow1 : α ^ ((1 + 2 ^ h) * (2 ^ d - 1)) = 1 := by
      have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hsub : 1 + (2 ^ d - 1) = 2 ^ d := Nat.add_sub_of_le h2d_pos
      apply mul_left_cancel₀ hγ0
      calc
        γ * α ^ ((1 + 2 ^ h) * (2 ^ d - 1))
          = (α ^ (1 + 2 ^ h)) ^ 1 * (α ^ (1 + 2 ^ h)) ^ (2 ^ d - 1) := by
              rw [pow_one, pow_mul]
        _ = (α ^ (1 + 2 ^ h)) ^ (1 + (2 ^ d - 1)) := (pow_add _ _ _).symm
        _ = γ ^ (2 ^ d) := by rw [hsub]
        _ = γ * 1 := by rw [hγd, mul_one]
    have hdvd : (2 ^ (2 * h) - 1) ∣ (1 + 2 ^ h) * (2 ^ d - 1) :=
      (modTwo_teichmullerGen_pow_eq_one_iff hn _).mp hpow1
    by_contra hlt
    push Not at hlt
    change d < h at hlt
    obtain ⟨hpos, hlt_bound⟩ :=
      prod_one_add_two_pow_lt_two_pow_sub_one hh hd1 (by omega : d + h + 1 ≤ 2 * h)
    exact not_le_of_gt hlt_bound (Nat.le_of_dvd hpos hdvd)

private lemma gf2_pow_two_pow_mod' {n : ℕ} (hn : 1 ≤ n) (x : GF2 n) (m : ℕ) :
    x ^ (2 ^ m) = x ^ (2 ^ (m % n)) := by
  have hcard : x ^ (2 ^ n) = x := gf2_pow_two_pow (by omega) x
  have hpow_n : ∀ q : ℕ, x ^ (2 ^ (n * q)) = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hcard]
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hpow_n]

private lemma two_pow_add_two_pow_lt_two_pow_sub_one {n a b : ℕ}
    (hn4 : 4 ≤ n) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    2 ^ a + 2 ^ b < 2 ^ n - 1 := by
  have hmax_le : max a b ≤ n - 1 := by omega
  have hmin_le : min a b ≤ n - 2 := by omega
  have hsum : 2 ^ a + 2 ^ b = 2 ^ min a b + 2 ^ max a b := by
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, add_comm]
  have h1 : 2 ^ min a b ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) hmin_le
  have h2 : 2 ^ max a b ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hmax_le
  have h3 : 2 ^ (n - 2) + 2 ^ (n - 1) < 2 ^ n - 1 := by
    have hsplit : 2 ^ n = 2 ^ (n - 2) + 2 ^ (n - 2) + 2 ^ (n - 1) := by
      have hn1 : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
        rw [← two_mul, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have hn0 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        rw [← two_mul, ← pow_succ', show n - 1 + 1 = n by omega]
      omega
    have hpos : 2 ≤ 2 ^ (n - 2) := Nat.le_self_pow (by omega) 2
    omega
  omega

private lemma two_pow_add_two_pow_eq_iff' {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (heq : 2 ^ a₁ + 2 ^ b₁ = 2 ^ a₂ + 2 ^ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  have hbounds : ∀ {u v : ℕ}, u ≠ v →
      2 ^ max u v < 2 ^ u + 2 ^ v ∧ 2 ^ u + 2 ^ v < 2 ^ (max u v + 1) := by
    intro u v huv
    have hmin_lt : min u v < max u v := by omega
    have hmin_pos : 1 ≤ 2 ^ min u v := Nat.one_le_two_pow
    have hmin_lt_pow : 2 ^ min u v < 2 ^ max u v := Nat.pow_lt_pow_right (by decide) hmin_lt
    have hsum : 2 ^ u + 2 ^ v = 2 ^ min u v + 2 ^ max u v := by
      rcases le_total u v with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
    rw [hsum, pow_succ]
    omega
  obtain ⟨hlt1a, hlt1b⟩ := hbounds h₁
  obtain ⟨hlt2a, hlt2b⟩ := hbounds h₂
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
  have hmin : min a₁ b₁ = min a₂ b₂ := (Nat.pow_right_injective (by decide : 1 < 2)) hmin_pow
  omega

/-- For distinct `k₁, k₂` with `1 ≤ k₁, k₂` and `2 * k₁, 2 * k₂ ≤ n`, the elements
`α ^ (1 + 2 ^ k₁)` and `α ^ (1 + 2 ^ k₂)` have distinct minimal polynomials over `ZMod 2`. -/
theorem minpoly_pow_one_add_two_pow_ne {n k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₁_half : 2 * k₁ ≤ n) (hk₂_half : 2 * k₂ ≤ n)
    (hne : k₁ ≠ k₂) :
    minpoly (ZMod 2) ((modTwo n (teichmullerGen n)) ^ (1 + 2 ^ k₁)) ≠
      minpoly (ZMod 2) ((modTwo n (teichmullerGen n)) ^ (1 + 2 ^ k₂)) := by
  intro heq_mp
  have hn4 : 4 ≤ n := by omega
  let α := modTwo n (teichmullerGen n)
  let γ₁ := α ^ (1 + 2 ^ k₁)
  let γ₂ := α ^ (1 + 2 ^ k₂)
  let Q : Polynomial (GF2 n) :=
    ∏ r ∈ Finset.range n, (Polynomial.X - Polynomial.C (γ₂ ^ (2 ^ r)))
  have hQ_frob : Q.map (frobenius (GF2 n) 2) = Q := by
    dsimp only [Q]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, _root_.frobenius_def]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.prod_range_succ,
      Finset.prod_range_succ' (fun r ↦ Polynomial.X - Polynomial.C (γ₂ ^ (2 ^ r))) m,
      pow_zero, pow_one]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, ← pow_succ 2 r]
    · rw [← pow_mul, ← pow_succ 2 m, gf2_pow_two_pow (by omega : m + 1 ≠ 0) γ₂]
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
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.symm.trans h) zero_ne_one), map_zero, h0]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), map_one, h1]
      · intro i _ hi
        exact ite_eq_right_iff.mpr (by omega)
      · intro hnot
        exact absurd (Finset.mem_range.mpr hj) hnot
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ite_eq_right_iff.mpr (by omega)
  have hQ₀_eval2 : Q₀.eval₂ (algebraMap (ZMod 2) (GF2 n)) γ₂ = 0 := by
    rw [← Polynomial.eval_map, hQ₀_map]
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < n)) (by simp)
  have hdvd : minpoly (ZMod 2) γ₂ ∣ Q₀ := minpoly.dvd (ZMod 2) γ₂ hQ₀_eval2
  rw [← heq_mp] at hdvd
  obtain ⟨R, hR⟩ := hdvd
  have hQ_eval1 : Q.eval γ₁ = 0 := by
    rw [← hQ₀_map, Polynomial.eval_map, hR, Polynomial.eval₂_mul, ← Polynomial.aeval_def,
      minpoly.aeval, zero_mul]
  dsimp only [Q] at hQ_eval1
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQ_eval1
  obtain ⟨r, hr, hroot⟩ := hQ_eval1
  rw [Finset.mem_range] at hr
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  have hpow_eq : α ^ (1 + 2 ^ k₁) = α ^ (2 ^ r + 2 ^ ((k₂ + r) % n)) := by
    calc
      α ^ (1 + 2 ^ k₁) = γ₂ ^ (2 ^ r) := hroot
      _ = α ^ ((1 + 2 ^ k₂) * 2 ^ r) := (pow_mul _ _ _).symm
      _ = α ^ (2 ^ r + 2 ^ k₂ * 2 ^ r) := by rw [add_mul, one_mul]
      _ = α ^ (2 ^ r) * α ^ (2 ^ (k₂ + r)) := by rw [pow_add α, ← pow_add 2 k₂ r]
      _ = α ^ (2 ^ r) * α ^ (2 ^ ((k₂ + r) % n)) := by
            rw [gf2_pow_two_pow_mod' (by omega) α (k₂ + r)]
      _ = α ^ (2 ^ r + 2 ^ ((k₂ + r) % n)) := (pow_add _ _ _).symm
  set b := (k₂ + r) % n with hb_def
  have hb_lt : b < n := Nat.mod_lt _ (by omega)
  have hrb_ne : r ≠ b := by
    intro hrb
    have hmod_eq : (k₂ + r) % n = r % n := hrb.symm.trans (Nat.mod_eq_of_lt hr).symm
    have hdvd_k₂ : n ∣ k₂ := by
      have hdiv1 := Nat.div_add_mod (k₂ + r) n
      have hdiv2 := Nat.div_add_mod r n
      have hq_le : r / n ≤ (k₂ + r) / n := Nat.div_le_div_right (by omega)
      refine ⟨(k₂ + r) / n - r / n, ?_⟩
      zify [hq_le]
      linarith
    exact not_le_of_gt (by omega : k₂ < n) (Nat.le_of_dvd (by omega) hdvd_k₂)
  have h0_lt : 0 < n := by omega
  have hk1_lt : k₁ < n := by omega
  have h0_ne : (0 : ℕ) ≠ k₁ := by omega
  have hsum1_lt : 1 + 2 ^ k₁ < 2 ^ n - 1 := by
    simpa only [pow_zero] using two_pow_add_two_pow_lt_two_pow_sub_one hn4 h0_lt hk1_lt h0_ne
  have hsum2_lt : 2 ^ r + 2 ^ b < 2 ^ n - 1 :=
    two_pow_add_two_pow_lt_two_pow_sub_one hn4 hr hb_lt hrb_ne
  have hdvd_diff : (2 ^ n - 1) ∣ (max (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) -
      min (1 + 2 ^ k₁) (2 ^ r + 2 ^ b)) := by
    rw [← modTwo_teichmullerGen_pow_eq_one_iff (by omega : 1 ≤ n)]
    have hα0 : α ≠ 0 := modTwo_teichmullerGen_ne_zero' n
    rcases le_total (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      apply mul_left_cancel₀ (pow_ne_zero (1 + 2 ^ k₁) hα0)
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one]
      exact hpow_eq.symm
    · rw [max_eq_left hle, min_eq_right hle]
      apply mul_left_cancel₀ (pow_ne_zero (2 ^ r + 2 ^ b) hα0)
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one]
      exact hpow_eq
  have h2n_ge4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ n)
  have hsums_eq : 1 + 2 ^ k₁ = 2 ^ r + 2 ^ b := by
    have hdiff_lt : max (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) -
        min (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) < 2 ^ n - 1 := by
      rcases le_total (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; exact lt_of_le_of_lt (Nat.sub_le _ _) hsum2_lt
      · rw [max_eq_left hle, min_eq_right hle]; exact lt_of_le_of_lt (Nat.sub_le _ _) hsum1_lt
    by_contra hne_sum
    have hdiff_pos : 0 < max (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) -
        min (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) := by
      rcases le_total (1 + 2 ^ k₁) (2 ^ r + 2 ^ b) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; omega
      · rw [max_eq_left hle, min_eq_right hle]; omega
    exact not_le_of_gt hdiff_lt (Nat.le_of_dvd hdiff_pos hdvd_diff)
  have hsums_eq' : 2 ^ 0 + 2 ^ k₁ = 2 ^ r + 2 ^ b := by
    simpa only [pow_zero] using hsums_eq
  rcases two_pow_add_two_pow_eq_iff' h0_ne hrb_ne hsums_eq' with
    ⟨hr0, hk1b⟩ | ⟨hb0, hk1r⟩
  · subst hr0
    have hb_eq : b = k₂ := by rw [hb_def]; exact Nat.mod_eq_of_lt (by omega)
    exact hne (hk1b.trans hb_eq)
  · have hdvd_kr : n ∣ k₂ + r := Nat.dvd_of_mod_eq_zero (hb_def ▸ hb0.symm)
    obtain ⟨q, hq⟩ := hdvd_kr
    have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; omega
      · omega
    have hq_lt2 : q < 2 := by
      by_contra hge2
      push Not at hge2
      have h2n_le : 2 * n ≤ n * q := by
        calc
          2 * n = n * 2 := Nat.mul_comm 2 n
          _ ≤ n * q := Nat.mul_le_mul_left n hge2
      omega
    have hq1 : q = 1 := by omega
    subst hq1
    omega

end CyclotomicMinpoly

section HenselQuotientReduction

private lemma two_mul_grAbsTrace_mul_pow {n : ℕ} (c : GR4 n) (β : GR4 n) (k : ℕ) :
    (2 : ZMod 4) * grAbsTrace n (c * β ^ k) =
      twoMulOfZ2 (gfAbsTraceZ2 n (modTwo n c * (modTwo n β) ^ k)) := by
  rw [two_mul_grAbsTrace, twoMulOfZ2_gfAbsTraceZ2, map_mul, map_pow]

private lemma isCharacteristicPoly_poly_add_eval {L : ℕ} (s : QuadriphaseSeq L)
    (p q : Polynomial (ZMod 4)) (t : ZMod L) :
    (∑ k ∈ Finset.range ((p + q).natDegree + 1), (p + q).coeff k * s (t + (k : ZMod L))) =
    (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * s (t + (k : ZMod L))) +
    ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * s (t + (k : ZMod L)) := by
  have hdeg : (p + q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_add_le p q
  have hsum_eq : ∀ (h : Polynomial (ZMod 4)) (M : ℕ), h.natDegree ≤ M →
      (∑ k ∈ Finset.range (h.natDegree + 1), h.coeff k * s (t + (k : ZMod L))) =
      ∑ k ∈ Finset.range (M + 1), h.coeff k * s (t + (k : ZMod L)) := by
    intro h M hM
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
    rw [Finset.mem_range] at hk_not
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsum_eq (p + q) (max p.natDegree q.natDegree) hdeg]
  simp_rw [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  rw [← hsum_eq p (max p.natDegree q.natDegree) (le_max_left _ _),
    ← hsum_eq q (max p.natDegree q.natDegree) (le_max_right _ _)]

/-- Hensel-quotient characteristic polynomial reduction: if `f : Polynomial (ZMod 4)` is monic and
annihilates `t ↦ grAbsTrace n (c * β ^ t.val) + twoMulOfZ2 (u t)` where `β` generates `(GF2 n)ˣ`
and `modTwo n c ≠ 0`, then `n ≤ f.natDegree` and there exists monic `q : Polynomial (ZMod 4)`
with `q.natDegree + n = f.natDegree` such that `minpoly (ZMod 2) (modTwo n β) ^ 2 * polyMod2 q`
annihilates `u` over `ZMod 2`. -/
theorem exists_monic_quot_isCharacteristicPolyGF2 {n : ℕ} [NeZero (2 ^ n - 1)] (hn : 1 ≤ n)
    {β : GR4 n} (hβL : β ^ (2 ^ n - 1) = 1)
    (hgen : ∀ a : GF2 n, a ≠ 0 → ∃ t : Fin (2 ^ n - 1), (modTwo n β) ^ (t : ℕ) = a)
    {c : GR4 n} (hc : modTwo n c ≠ 0)
    (u : ZMod (2 ^ n - 1) → ZMod 2)
    {f : Polynomial (ZMod 4)} (hf_monic : f.Monic)
    (hf_char : IsCharacteristicPoly
      (fun t : ZMod (2 ^ n - 1) ↦ grAbsTrace n (c * β ^ t.val) + twoMulOfZ2 (u t)) f) :
    n ≤ f.natDegree ∧
      ∃ q : Polynomial (ZMod 4),
        q.Monic ∧ q.natDegree + n = f.natDegree ∧
        IsCharacteristicPolyGF2 u (minpoly (ZMod 2) (modTwo n β) ^ 2 * polyMod2 q) := by
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
  obtain ⟨P, hP_monic, hP_deg, hP_mod, hP_char⟩ :=
    isCharacteristicPoly_grAbsTrace_hensel_of_gen hn hβL hgen
  let s : QuadriphaseSeq (2 ^ n - 1) :=
    fun t ↦ grAbsTrace n (c * β ^ t.val) + twoMulOfZ2 (u t)
  have h2s : ∀ t : ZMod (2 ^ n - 1),
      (2 : ZMod 4) * s t =
        twoMulOfZ2 (gfAbsTraceZ2 n (modTwo n c * (modTwo n β) ^ t.val)) := by
    intro t
    dsimp only [s]
    rw [mul_add, two_mul_grAbsTrace_mul_pow]
    have hmod2 : modTwoZ4 2 = 0 := (map_ofNat modTwoZ4 2).trans (by decide)
    have h2u : (2 : ZMod 4) * twoMulOfZ2 (u t) = 0 := by
      rw [mul_twoMulOfZ2, hmod2, zero_mul, twoMulOfZ2_zero]
    rw [h2u, add_zero]
  have hf_mod_char : IsCharacteristicPolyGF2
      (fun t : ZMod (2 ^ n - 1) ↦ gfAbsTraceZ2 n (modTwo n c * (modTwo n β) ^ t.val))
      (polyMod2 f) := by
    rw [← isCharacteristicPoly_twoMulOfZ2_iff, isCharacteristicPoly_def]
    intro t
    have h2 := isCharacteristicPoly_two_mul hf_char
    rw [isCharacteristicPoly_def] at h2
    rw [← h2 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2s]
  have hp_dvd_f : minpoly (ZMod 2) (modTwo n β) ∣ polyMod2 f := by
    have h1 := prod_minpoly_dvd_of_isCharacteristicPolyGF2 (S := ({()} : Finset Unit))
      (fun _ ↦ n) (fun _ ↦ modTwo n β) (fun _ ↦ modTwo n c)
      (fun _ _ ↦ hn)
      (fun _ _ ↦ by
        simpa only [map_pow, map_one] using congrArg (modTwo n) hβL)
      (fun _ _ ↦ gf2_pow_two_pow (by omega : n ≠ 0) _)
      (fun _ _ ↦ by
        rw [← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg])
      (fun _ _ ↦ by
        classical
        let K := Algebra.adjoin (ZMod 2) ({modTwo n β} : Set (GF2 n))
        change modTwo n c ∈ K
        obtain ⟨t, ht⟩ := hgen (modTwo n c) hc
        rw [← ht]
        exact Subalgebra.pow_mem K (Algebra.self_mem_adjoin_singleton _ _) _)
      (fun _ _ _ _ hne ↦ absurd (Subsingleton.elim _ _) hne)
      (by
        rw [isCharacteristicPolyGF2_def] at hf_mod_char ⊢
        intro t
        have ht := hf_mod_char t
        simp only [gfAbsTraceZ2_def] at ht ⊢
        simpa only [Finset.sum_singleton] using ht)
    simpa only [Finset.filter_true_of_mem (fun _ _ ↦ hc), Finset.prod_singleton] using h1
  have hn_le_f : n ≤ f.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hp_dvd_f (polyMod2_monic hf_monic).ne_zero
    rw [natDegree_polyMod2_of_monic hf_monic, ← hP_mod, natDegree_polyMod2_of_monic hP_monic,
      hP_deg] at hle
    exact hle
  let q := f /ₘ P
  let r := f %ₘ P
  have hdiv : r + P * q = f := Polynomial.modByMonic_add_div f P
  have hP_ne1 : P ≠ 1 := fun h1 ↦ by
    rw [h1, Polynomial.natDegree_one] at hP_deg; omega
  have hr_deg : r.natDegree < n := by
    rw [← hP_deg]; exact Polynomial.natDegree_modByMonic_lt f hP_monic hP_ne1
  have hr_mod_zero : polyMod2 r = 0 := by
    have hm := congrArg polyMod2 hdiv
    rw [map_add, map_mul, hP_mod] at hm
    have hdvd_r : minpoly (ZMod 2) (modTwo n β) ∣ polyMod2 r := by
      have hdvd_sum : minpoly (ZMod 2) (modTwo n β) ∣
          polyMod2 r + minpoly (ZMod 2) (modTwo n β) * polyMod2 q := hm ▸ hp_dvd_f
      exact (dvd_add_left (dvd_mul_right _ _)).mp hdvd_sum
    by_contra hr_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne
    rw [← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg] at hle
    have hr_le : (polyMod2 r).natDegree ≤ r.natDegree := natDegree_polyMod2_le r
    omega
  have hr_two : ∃ R : Polynomial (ZMod 2), r = 2 * polyLift2 R := by
    let R : Polynomial (ZMod 2) :=
      ∑ k ∈ Finset.range (r.natDegree + 1),
        Polynomial.C (if (r.coeff k).val = 2 then (1 : ZMod 2) else 0) * Polynomial.X ^ k
    refine ⟨R, ?_⟩
    ext k
    have hk_mod : modTwoZ4 (r.coeff k) = 0 := by
      have hc0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff k) hr_mod_zero
      rwa [coeff_polyMod2, Polynomial.coeff_zero] at hc0
    have hR_coeff : R.coeff k =
        if k < r.natDegree + 1 then (if (r.coeff k).val = 2 then (1 : ZMod 2) else 0) else 0 := by
      dsimp only [R]
      have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial (ZMod 2)),
          (∑ i ∈ S, g i).coeff k = ∑ i ∈ S, (g i).coeff k := by
        intro S g
        refine Finset.induction_on S ?_ ?_
        · simp
        · intro a S ha ih
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
      rw [hcoeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < r.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro j _ hj; simp [hj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hk]
        · intro j hj; rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]
    rw [Polynomial.coeff_ofNat_mul, coeff_polyLift2, hR_coeff]
    by_cases hk : k < r.natDegree + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      exact eq_two_mul_liftZ2_of_modTwoZ4_eq_zero hk_mod
    · rw [ite_eq_right_iff.mpr (by omega)]
      have ha0 : r.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ha0, liftZ2_zero, mul_zero]
  obtain ⟨R, hr_eq⟩ := hr_two
  have hPq_monic : (P * q).Monic := by
    have hq_ne0 : q ≠ 0 := by
      intro hq0
      have hfr : r = f := by simpa [hq0] using hdiv
      have hdeg_fr : r.natDegree = f.natDegree := congrArg Polynomial.natDegree hfr
      omega
    have hPq_deg : (P * q).natDegree = P.natDegree + q.natDegree :=
      hP_monic.natDegree_mul' hq_ne0
    have hr_deg_lt : r.degree < (P * q).degree :=
      Polynomial.degree_lt_degree (by omega)
    have hlc : (P * q).leadingCoeff = 1 := by
      have h1 : (r + P * q).leadingCoeff = (P * q).leadingCoeff :=
        Polynomial.leadingCoeff_add_of_degree_lt hr_deg_lt
      rw [hdiv, hf_monic.leadingCoeff] at h1
      exact h1.symm
    exact hlc
  have hq_monic : q.Monic := hP_monic.of_mul_monic_left hPq_monic
  have hq_deg : q.natDegree + n = f.natDegree := by
    have hf_deg_eq : f.natDegree = (P * q).natDegree := by
      rw [← hdiv, add_comm]
      exact Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [hP_monic.natDegree_mul hq_monic, hP_deg]; omega)
    rw [hf_deg_eq, hP_monic.natDegree_mul hq_monic, hP_deg, add_comm]
  have hP_ann_2s : IsCharacteristicPoly (fun t ↦ (2 : ZMod 4) * s t) P := by
    rw [isCharacteristicPoly_def]
    intro t
    have h2 := isCharacteristicPoly_two_mul (hP_char c)
    rw [isCharacteristicPoly_def] at h2
    rw [← h2 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2s, two_mul_grAbsTrace_mul_pow]
  have hPf_char : IsCharacteristicPoly s (P * f) := isCharacteristicPoly_mul_left P hf_char
  have hPf_eq : P * f = (P * q) * P + (polyLift2 R * P) * 2 := by
    rw [← hdiv, hr_eq]
    ring
  have hPqP_s : IsCharacteristicPoly s ((P * q) * P) := by
    rw [isCharacteristicPoly_def]
    intro t
    have h1 := hPf_char
    rw [isCharacteristicPoly_def] at h1
    specialize h1 t
    rw [hPf_eq] at h1
    have hsplit := isCharacteristicPoly_poly_add_eval s ((P * q) * P) ((polyLift2 R * P) * 2) t
    have h2_zero : IsCharacteristicPoly s ((polyLift2 R * P) * 2) := by
      rw [isCharacteristicPoly_def]
      intro t₀
      have h2 := isCharacteristicPoly_mul_left (polyLift2 R) hP_ann_2s
      rw [isCharacteristicPoly_def] at h2
      have hdeg_le : ((polyLift2 R * P) * 2).natDegree ≤ (polyLift2 R * P).natDegree := by
        simpa using (Polynomial.natDegree_mul_le (p := polyLift2 R * P) (q := 2))
      have hsum_eq :
          (∑ k ∈ Finset.range (((polyLift2 R * P) * 2).natDegree + 1),
            ((polyLift2 R * P) * 2).coeff k * s (t₀ + (k : ZMod (2 ^ n - 1)))) =
          ∑ k ∈ Finset.range ((polyLift2 R * P).natDegree + 1),
            (polyLift2 R * P).coeff k * ((2 : ZMod 4) * s (t₀ + (k : ZMod (2 ^ n - 1)))) := by
        have hsub :
            (∑ k ∈ Finset.range (((polyLift2 R * P) * 2).natDegree + 1),
              ((polyLift2 R * P) * 2).coeff k * s (t₀ + (k : ZMod (2 ^ n - 1)))) =
            ∑ k ∈ Finset.range ((polyLift2 R * P).natDegree + 1),
              ((polyLift2 R * P) * 2).coeff k * s (t₀ + (k : ZMod (2 ^ n - 1))) := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) ?_
          intro k _ hk_not
          rw [Finset.mem_range] at hk_not
          have hc0 : ((polyLift2 R * P) * 2).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hc0, zero_mul]
        rw [hsub]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_mul_ofNat]
        ring
      rw [hsum_eq, h2 t₀]
    rw [isCharacteristicPoly_def] at h2_zero
    rw [hsplit, h2_zero t, add_zero] at h1
    exact h1
  have hPqP_u : IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (u t)) ((P * q) * P) := by
    rw [isCharacteristicPoly_def]
    intro t
    have h1 := hPqP_s
    rw [isCharacteristicPoly_def] at h1
    specialize h1 t
    have hlead : IsCharacteristicPoly (fun t ↦ grAbsTrace n (c * β ^ t.val)) ((P * q) * P) :=
      isCharacteristicPoly_mul_left (P * q) (hP_char c)
    rw [isCharacteristicPoly_def] at hlead
    have hsum :
        (∑ k ∈ Finset.range (((P * q) * P).natDegree + 1),
          ((P * q) * P).coeff k * s (t + (k : ZMod (2 ^ n - 1)))) =
        (∑ k ∈ Finset.range (((P * q) * P).natDegree + 1),
          ((P * q) * P).coeff k * grAbsTrace n (c * β ^ (t + (k : ZMod (2 ^ n - 1))).val)) +
        ∑ k ∈ Finset.range (((P * q) * P).natDegree + 1),
          ((P * q) * P).coeff k * twoMulOfZ2 (u (t + (k : ZMod (2 ^ n - 1)))) := by
      simp_rw [s, mul_add, Finset.sum_add_distrib]
    rw [hsum, hlead t, zero_add] at h1
    exact h1
  have hPqP_gf2 :
      IsCharacteristicPolyGF2 u (minpoly (ZMod 2) (modTwo n β) ^ 2 * polyMod2 q) := by
    rw [isCharacteristicPoly_twoMulOfZ2_iff, map_mul, map_mul, hP_mod] at hPqP_u
    have heq_poly : minpoly (ZMod 2) (modTwo n β) * polyMod2 q * minpoly (ZMod 2) (modTwo n β) =
        minpoly (ZMod 2) (modTwo n β) ^ 2 * polyMod2 q := by ring
    rwa [heq_poly] at hPqP_u
  exact ⟨hn_le_f, q, hq_monic, hq_deg, hPqP_gf2⟩

end HenselQuotientReduction

end

end Papers.arxiv_1101_3398
