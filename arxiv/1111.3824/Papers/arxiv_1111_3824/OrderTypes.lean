module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v2), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3824.Defs
public import Papers.arxiv_1111_3824.OrderTypeDefs

import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1111_3824.DividedDiff
import Papers.arxiv_1111_3824.LowerBound
import Papers.arxiv_1111_3824.UpperBound

/-!
# Order-Type Ramsey Bounds, One-Sided Hyperplanes, and Ham-Sandwich Cuts

Completes Section 1 (lines 526–601) and Section 5 (lines 1231–1342) of
Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v2`),
under standard Lean axioms:

- **Proposition 1.6** (lines 536–539, 1253–1304):
  `erdosSzekeresNumber_le_seqOrderTypeNumber`, `seqOrderTypeNumber_three_lower`,
  `seqOrderTypeNumber_three_lower_all`.
- **Planar order-type bounds** $\mathrm{OT}_2(n) = 2^{\Theta(n)}$ (lines 528, 1240–1251):
  `erdosSzekeresNumber_two_le_seqOrderTypeNumber_two`,
  `erdosSzekeresNumber_two_half_le_seqOrderTypeNumber_two`, `seqOrderTypeNumber_two_lower`,
  `seqOrderTypeNumber_two_le_sq_erdosSzekeresNumber`, `seqOrderTypeNumber_two_upper`,
  `seqOrderTypeNumber_two_asymptotic`.
- **Proposition 1.7** (lines 574–581, 1306–1342):
  `erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber`, `oneSidedHyperplaneNumber_three_lower`,
  `oneSidedHyperplaneNumber_four_lower`, `oneSidedHyperplaneNumber_four_lower_all`.
- **Dujmović–Langerman ham-sandwich remark** (lines 584–601):
  `HasHamSandwichCut`, `oneSidedHyperplaneNumber_le_of_hasHamSandwichCut`,
  `hasHamSandwichCut_three_lower`, `hasHamSandwichCut_four_lower`,
  `hasHamSandwichCut_four_lower_all`.
- **Non-vacuity**: `exists_orderType_and_hyperplane_witness`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial PaperLib

/-! ### 1. Lower Bound $\mathrm{ES}_d(n) \le \mathrm{OT}_d(n)$ -/

section OrderTypeLowerBound

/-- For every dimension $d \ge 1$ and target size $n$, the higher-order Erdős–Szekeres number
is bounded above by the ordered-sequence order-type Ramsey number:
$\mathrm{ES}_d(n) \le \mathrm{OT}_d(n)$. -/
theorem erdosSzekeresNumber_le_seqOrderTypeNumber {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    erdosSzekeresNumber d n ≤ seqOrderTypeNumber d n := by
  refine erdosSzekeresNumber_le_iff.mpr (hasKthOrderMonotone_iff.mpr fun p hx hgp ↦ ?_)
  obtain ⟨g, hg⟩ :=
    hasOrderTypeHomogeneousSubseq_iff.mp (hasOrderTypeHomogeneousSubseq_seqOrderTypeNumber d n)
      (tildePoint d ∘ p) (inGeneralPosition_tildePoint hd hx.injective hgp)
  refine ⟨g, (isKthOrderMonotone_iff_pointDividedDiff (hx.comp g.strictMono)).mpr ?_⟩
  rcases EuclideanSpace.isOrderTypeHomogeneous_iff.mp hg with hpos | hneg
  · exact Or.inl fun f ↦ (realSign_eq_one_iff.mp <|
      (realSign_orientationDet_tildePoint (p := (p ∘ g) ∘ f) hd
        (hx.comp (g.strictMono.comp f.strictMono))).symm.trans
        (realSign_of_pos (EuclideanSpace.isPositivelyOriented_iff.mp hpos f))).le
  · exact Or.inr fun f ↦ (realSign_eq_neg_one_iff.mp <|
      (realSign_orientationDet_tildePoint (p := (p ∘ g) ∘ f) hd
        (hx.comp (g.strictMono.comp f.strictMono))).symm.trans
        (realSign_of_neg (EuclideanSpace.isNegativelyOriented_iff.mp hneg f))).le

/-- Doubly exponential lower bound for 3-dimensional order-type homogeneity on odd lengths:
$2^{2^{n - 1}} + 1 \le \mathrm{OT}_3(2n + 1)$ for all $n \ge 2$. -/
theorem seqOrderTypeNumber_three_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ (n - 1)) + 1 ≤ seqOrderTypeNumber 3 (2 * n + 1) :=
  (erdosSzekeresNumber_three_lower hn).trans
    (erdosSzekeresNumber_le_seqOrderTypeNumber (by decide) (2 * n + 1))

/-- Doubly exponential lower bound for 3-dimensional order-type homogeneity for all $n \ge 5$:
$2^{2^{\lfloor (n - 3) / 2 \rfloor}} + 1 \le \mathrm{OT}_3(n)$. -/
theorem seqOrderTypeNumber_three_lower_all {n : ℕ} (hn : 5 ≤ n) :
    2 ^ (2 ^ ((n - 3) / 2)) + 1 ≤ seqOrderTypeNumber 3 n :=
  (erdosSzekeresNumber_three_asymptotic.1 n hn).trans
    (erdosSzekeresNumber_le_seqOrderTypeNumber (by decide) n)

end OrderTypeLowerBound

/-! ### 2. Two-Dimensional Order-Type Ramsey Bounds $\mathrm{OT}_2(n) = 2^{\Theta(n)}$ -/

section PlanarOrderType

private lemma inGeneralPosition_comp_affineEquiv {d N : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : Fin N → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p) :
    EuclideanSpace.InGeneralPosition (T ∘ p) :=
  EuclideanSpace.inGeneralPosition_iff.mpr fun _ hs ↦
    T.affineIndependent_iff.mpr (hp.affineIndependent hs)

private noncomputable def shear2D (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then v 0 + t * v 1 else v 1
     invFun := fun v ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then v 0 - t * v 1 else v 1
     map_add' := fun _ _ ↦ by
       ext j; fin_cases j
       · simp; ring
       · simp
     map_smul' := fun _ _ ↦ by
       ext j; fin_cases j
       · simp; ring
       · simp
     left_inv := fun _ ↦ by ext j; fin_cases j <;> simp
     right_inv := fun _ ↦ by ext j; fin_cases j <;> simp } :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineEquiv

private lemma shear2D_apply_zero (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    shear2D t v 0 = v 0 + t * v 1 := rfl

private noncomputable def reflectCoordZeroAffineEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ({ toFun := EuclideanSpace.reflectCoordZero
     invFun := EuclideanSpace.reflectCoordZero
     map_add' := fun _ _ ↦ by
       ext j
       simp only [PiLp.add_apply, EuclideanSpace.reflectCoordZero_apply]
       split_ifs <;> ring
     map_smul' := fun _ _ ↦ by
       ext j
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
         EuclideanSpace.reflectCoordZero_apply]
       split_ifs <;> ring
     left_inv := fun _ ↦ by
       ext j; simp only [EuclideanSpace.reflectCoordZero_apply]; split_ifs <;> simp
     right_inv := fun _ ↦ by
       ext j; simp only [EuclideanSpace.reflectCoordZero_apply]; split_ifs <;> simp } :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toAffineEquiv

private lemma reflectCoordZeroAffineEquiv_apply {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    reflectCoordZeroAffineEquiv d v j = if j.val = 0 then -v j else v j :=
  EuclideanSpace.reflectCoordZero_apply v j

private lemma exists_shear_fst_injective {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) :
    ∃ t : ℝ, Function.Injective (fun i : Fin N ↦ shear2D t (p i) 0) := by
  let bad : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun ij : Fin N × Fin N ↦
      (p ij.2 0 - p ij.1 0) / (p ij.1 1 - p ij.2 1)
  refine ⟨1 + ∑ x ∈ bad, |x|, fun i j hij ↦ ?_⟩
  simp only [shear2D_apply_zero] at hij
  by_cases hy : p i 1 = p j 1
  · refine hp ?_; ext k; fin_cases k
    · change p i 0 = p j 0; rw [hy] at hij; linarith
    · exact hy
  · exfalso
    have ht_eq : 1 + ∑ x ∈ bad, |x| = (p j 0 - p i 0) / (p i 1 - p j 1) := by
      rw [eq_div_iff (sub_ne_zero.mpr hy)]; linarith
    have hmem : (p j 0 - p i 0) / (p i 1 - p j 1) ∈ bad :=
      Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    have hle := Finset.single_le_sum (f := fun x ↦ |x|) (fun _ _ ↦ abs_nonneg _) hmem
    linarith [le_abs_self ((p j 0 - p i 0) / (p i 1 - p j 1))]

private lemma choose_le_two_pow (m k : ℕ) : Nat.choose m k ≤ 2 ^ m := by
  by_cases hkm : k ≤ m
  · calc Nat.choose m k
        ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Two-dimensional comparison $\mathrm{ES}_2(n) \le \mathrm{OT}_2(n)$. -/
theorem erdosSzekeresNumber_two_le_seqOrderTypeNumber_two (n : ℕ) :
    erdosSzekeresNumber 2 n ≤ seqOrderTypeNumber 2 n :=
  erdosSzekeresNumber_le_seqOrderTypeNumber (by decide) n

/-- Half-length planar comparison
$\mathrm{ES}_2(\lfloor (n + 1) / 2 \rfloor) \le \mathrm{OT}_2(n)$. -/
theorem erdosSzekeresNumber_two_half_le_seqOrderTypeNumber_two (n : ℕ) :
    erdosSzekeresNumber 2 ((n + 1) / 2) ≤ seqOrderTypeNumber 2 n :=
  (erdosSzekeresNumber_mono (by omega)).trans
    (erdosSzekeresNumber_two_le_seqOrderTypeNumber_two n)

/-- Exponential lower bound for planar order-type homogeneity:
$2^{n - 2} + 1 \le \mathrm{OT}_2(n)$ for all $n \ge 2$. -/
theorem seqOrderTypeNumber_two_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ seqOrderTypeNumber 2 n :=
  (two_pow_le_erdosSzekeresNumber_two hn).trans
    (erdosSzekeresNumber_two_le_seqOrderTypeNumber_two n)

/-- Quadratic Erdős–Szekeres upper bound for planar order-type homogeneity:
$\mathrm{OT}_2(n) \le (\mathrm{ES}_2(n) - 1)^2 + 1$. -/
theorem seqOrderTypeNumber_two_le_sq_erdosSzekeresNumber (n : ℕ) :
    seqOrderTypeNumber 2 n ≤ (erdosSzekeresNumber 2 n - 1) ^ 2 + 1 := by
  let M := erdosSzekeresNumber 2 n
  refine seqOrderTypeNumber_le_iff.mpr (hasOrderTypeHomogeneousSubseq_iff.mpr fun p hp ↦ ?_)
  obtain ⟨t, ht_inj⟩ := exists_shear_fst_injective (hp.injective (by decide : 0 < 2))
  have hstep : ∃ (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : Fin M ↪o Fin ((M - 1) ^ 2 + 1)),
      StrictMono (fun i : Fin M ↦ ((T ∘ p) ∘ h) i 0) := by
    rcases exists_strictMono_or_strictAnti_sq_of_injective M ht_inj with ⟨h, hmono⟩ | ⟨h, hanti⟩
    · exact ⟨shear2D t, h, hmono⟩
    · refine ⟨(shear2D t).trans (reflectCoordZeroAffineEquiv 2), h, fun _ _ hij ↦ ?_⟩
      simp only [Function.comp_apply, AffineEquiv.trans_apply, reflectCoordZeroAffineEquiv_apply,
        Fin.val_zero, ↓reduceIte]
      exact neg_lt_neg (hanti hij)
  obtain ⟨T, h, hmono⟩ := hstep
  let q : Fin M → EuclideanSpace ℝ (Fin 2) := (T ∘ p) ∘ h
  have hq_gp : EuclideanSpace.InGeneralPosition q :=
    (inGeneralPosition_comp_affineEquiv T hp).comp_injective h.injective
  let r : Fin M → ℝ × ℝ := fun i ↦ (q i 0, q i 1)
  have htilde : tildePoint 2 ∘ r = q := by
    ext i j; fin_cases j
    · simp [r]
    · simpa [r] using tildePoint_apply_last (d := 2) (by decide) (r i)
  have hgpr : IsKGeneralPosition 2 r := by
    rw [isKGeneralPosition_iff_pointDividedDiff_ne_zero hmono.injective]
    intro f
    have hdet : EuclideanSpace.orientationDet (tildePoint 2 ∘ (r ∘ f)) ≠ 0 := by
      rw [← Function.comp_assoc, htilde]; exact hq_gp.orientationDet_ne_zero f
    rw [orientationDet_tildePoint (p := r ∘ f) (by decide) (hmono.injective.comp f.injective)]
      at hdet
    exact right_ne_zero_of_mul hdet
  obtain ⟨g, hg⟩ :=
    hasKthOrderMonotone_iff.mp (hasKthOrderMonotone_erdosSzekeresNumber 2 n) r hmono hgpr
  have hq_hom : EuclideanSpace.IsOrderTypeHomogeneous (q ∘ g) := by
    refine EuclideanSpace.isOrderTypeHomogeneous_iff.mpr ?_
    have hdd_ne : ∀ f : Fin 3 ↪o Fin n, pointDividedDiff ((r ∘ g) ∘ f) ≠ 0 := fun f ↦
      (isKGeneralPosition_iff_pointDividedDiff_ne_zero hmono.injective).mp hgpr (f.trans g)
    have hcomp : ∀ f : Fin 3 ↪o Fin n, (q ∘ g) ∘ f = tildePoint 2 ∘ ((r ∘ g) ∘ f) := fun f ↦ by
      rw [← Function.comp_assoc, ← Function.comp_assoc, htilde]
    rcases (isKthOrderMonotone_iff_pointDividedDiff (hmono.comp g.strictMono)).mp hg with
      hpos | hneg
    · exact Or.inl (EuclideanSpace.isPositivelyOriented_iff.mpr fun f ↦ by
        rw [hcomp f]; exact realSign_eq_one_iff.mp <|
          (realSign_orientationDet_tildePoint (p := (r ∘ g) ∘ f) (by decide)
            (hmono.comp (g.strictMono.comp f.strictMono))).trans
            (realSign_of_pos (lt_of_le_of_ne (hpos f) (hdd_ne f).symm)))
    · exact Or.inr (EuclideanSpace.isNegativelyOriented_iff.mpr fun f ↦ by
        rw [hcomp f]; exact realSign_eq_neg_one_iff.mp <|
          (realSign_orientationDet_tildePoint (p := (r ∘ g) ∘ f) (by decide)
            (hmono.comp (g.strictMono.comp f.strictMono))).trans
            (realSign_of_neg (lt_of_le_of_ne (hneg f) (hdd_ne f))))
  exact ⟨g.trans h,
    (EuclideanSpace.isOrderTypeHomogeneous_comp_affineEquiv_iff T (p ∘ g.trans h)).mp hq_hom⟩

/-- Single-exponential upper bound for planar order-type homogeneity:
$\mathrm{OT}_2(n) \le 16^n$ for all $n \in \mathbb{N}$. -/
theorem seqOrderTypeNumber_two_upper (n : ℕ) : seqOrderTypeNumber 2 n ≤ 16 ^ n := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hch : Nat.choose (2 * (m + 2) - 4) ((m + 2) - 2) ≤ 2 ^ (2 * m) := by
      rw [show 2 * (m + 2) - 4 = 2 * m by omega, show (m + 2) - 2 = m by omega]
      exact choose_le_two_pow (2 * m) m
    have hpow : (2 ^ (2 * m)) ^ 2 = 16 ^ m := by
      calc (2 ^ (2 * m)) ^ 2 = 2 ^ (4 * m) := by rw [← pow_mul]; ring_nf
        _ = (2 ^ 4) ^ m := pow_mul 2 4 m
        _ = 16 ^ m := by norm_num
    have h16pos : 1 ≤ 16 ^ m := Nat.one_le_pow m 16 (by decide)
    calc seqOrderTypeNumber 2 (m + 2)
        ≤ (erdosSzekeresNumber 2 (m + 2) - 1) ^ 2 + 1 :=
          seqOrderTypeNumber_two_le_sq_erdosSzekeresNumber (m + 2)
      _ = (Nat.choose (2 * (m + 2) - 4) ((m + 2) - 2)) ^ 2 + 1 := by
          rw [erdosSzekeresNumber_two_eq hn, Nat.add_sub_cancel]
      _ ≤ (2 ^ (2 * m)) ^ 2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left hch 2) 1
      _ = 16 ^ m + 1 := by rw [hpow]
      _ ≤ 16 ^ m * 16 ^ 2 := by omega
      _ = 16 ^ (m + 2) := (pow_add 16 m 2).symm
  · have hle : seqOrderTypeNumber 2 n ≤ n :=
      seqOrderTypeNumber_le_iff.mpr (hasOrderTypeHomogeneousSubseq_iff.mpr fun _ _ ↦
        ⟨RelEmbedding.refl _, EuclideanSpace.isOrderTypeHomogeneous_of_le (by omega) _⟩)
    rcases n with _ | _ | _
    · exact hle.trans (Nat.zero_le _)
    · exact hle.trans (by norm_num)
    · omega

/-- Asymptotic characterization $\mathrm{OT}_2(n) = 2^{\Theta(n)}$:
$2^{n - 2} + 1 \le \mathrm{OT}_2(n)$ for all $n \ge 2$, and $\mathrm{OT}_2(n) \le 16^n$ for all
$n \in \mathbb{N}$. -/
theorem seqOrderTypeNumber_two_asymptotic :
    (∀ n : ℕ, 2 ≤ n → 2 ^ (n - 2) + 1 ≤ seqOrderTypeNumber 2 n) ∧
      (∀ n : ℕ, seqOrderTypeNumber 2 n ≤ 16 ^ n) :=
  ⟨fun _ hn ↦ seqOrderTypeNumber_two_lower hn, seqOrderTypeNumber_two_upper⟩

end PlanarOrderType

/-! ### 3. One-Sided Hyperplane Arrangements: $\mathrm{ES}_{d-1}(n) \le \mathrm{OSH}_d(n)$ -/

section OneSidedLowerBound

private lemma exists_preimage_map {α β : Type*} (emb : α ↪ β) {U : Finset α} {T : Finset β}
    (hTU : T ⊆ U.map emb) : ∃ s : Finset α, s ⊆ U ∧ s.card = T.card ∧ s.map emb = T := by
  classical
  let s : Finset α := U.filter (fun a ↦ emb a ∈ T)
  have hsmap : s.map emb = T := by
    ext b; simp only [s, Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hb⟩, heq⟩ ↦ heq ▸ hb, fun hb ↦ ?_⟩
    obtain ⟨a, haU, rfl⟩ := Finset.mem_map.mp (hTU hb)
    exact ⟨a, ⟨haU, hb⟩, rfl⟩
  exact ⟨s, Finset.filter_subset _ U, by rw [← Finset.card_map emb, hsmap], hsmap⟩

private lemma mem_vandermondeHyperplane_one_iff (r : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ξ ∈ vandermondeHyperplane (le_rfl : 1 ≤ 1) (0, r) ↔ ξ 0 = r := by
  rw [mem_vandermondeHyperplane_iff, Fin.sum_univ_one]; simp

private lemma vandermondeHyperplane_one_inj :
    Function.Injective (fun r : ℝ ↦ vandermondeHyperplane (le_rfl : 1 ≤ 1) (0, r)) := by
  intro r₁ r₂ h; dsimp only at h
  let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r₁
  have h1 : ξ ∈ vandermondeHyperplane (le_rfl : 1 ≤ 1) (0, r₁) :=
    (mem_vandermondeHyperplane_one_iff r₁ ξ).mpr rfl
  rw [h] at h1; exact (mem_vandermondeHyperplane_one_iff r₂ ξ).mp h1

private lemma erdosSzekeresNumber_zero_le_oneSidedHyperplaneNumber_one
    (hd : 1 ≤ 1) (n : ℕ) :
    erdosSzekeresNumber 0 n ≤ oneSidedHyperplaneNumber 1 hd n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [erdosSzekeresNumber_zero_eq_zero]; exact Nat.zero_le _
  · rw [erdosSzekeresNumber_zero hn]
    by_contra! hlt
    have hhas : HasOneSidedSubarrangement 1 hd n (2 * n - 2) :=
      oneSidedHyperplaneNumber_le_iff.mp (by omega)
    let c : Fin (2 * n - 2) → ℝ := fun i ↦
      if i.val < n - 1 then -((i.val : ℝ) + 1) else ((i.val - (n - 1) : ℕ) : ℝ) + 1
    have hc_inj : Function.Injective c := fun i j hij ↦ by
      dsimp only [c] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = (j.val : ℝ)))
      · linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) (j.val - (n - 1))]
      · linarith [Nat.cast_nonneg (α := ℝ) (i.val - (n - 1)), Nat.cast_nonneg (α := ℝ) j.val]
      · have hnat : i.val - (n - 1) = j.val - (n - 1) := by
          exact_mod_cast (by linarith : ((i.val - (n - 1) : ℕ) : ℝ) = ((j.val - (n - 1) : ℕ) : ℝ))
        exact Fin.ext (by omega)
    let emb : Fin (2 * n - 2) ↪
        HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ⟨fun i ↦ vandermondeHyperplane (le_rfl : 1 ≤ 1) (0, c i),
        vandermondeHyperplane_one_inj.comp hc_inj⟩
    have huniq : ∀ i : Fin (2 * n - 2),
        (∀ h ∈ ({emb i} : Finset _), (WithLp.toLp 2 fun _ : Fin 1 ↦ c i) ∈ h) ∧
        (∀ η : EuclideanSpace ℝ (Fin 1), (∀ h ∈ ({emb i} : Finset _), η ∈ h) →
          η = WithLp.toLp 2 fun _ ↦ c i) := fun i ↦
      ⟨fun h hh ↦ by
        rw [Finset.mem_singleton.mp hh]
        exact (mem_vandermondeHyperplane_one_iff (c i) _).mpr rfl,
       fun η hη ↦ by
        ext j; rw [Fin.eq_zero j]
        exact (mem_vandermondeHyperplane_one_iff (c i) η).mp
          (hη (emb i) (Finset.mem_singleton_self _))⟩
    have hgp : HyperplanesInGeneralPosition 1 (Finset.univ.map emb) := by
      refine hyperplanesInGeneralPosition_iff.mpr fun S hS hScard ↦ ?_
      obtain ⟨h₀, rfl⟩ := Finset.card_eq_one.mp hScard
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (hS (Finset.mem_singleton_self h₀))
      exact ⟨WithLp.toLp 2 fun _ ↦ c i, (huniq i).1, (huniq i).2⟩
    obtain ⟨A, hAH, hAcard, hAone⟩ :=
      hasOneSidedSubarrangement_iff.mp hhas (Finset.univ.map emb) (by simp) hgp
    obtain ⟨I, -, hIcard, hImap⟩ := exists_preimage_map emb hAH
    have hv_mem : ∀ i ∈ I,
        (WithLp.toLp 2 fun _ : Fin 1 ↦ c i) ∈ arrangementVertices 1 A := fun i hi ↦
      mem_arrangementVertices_iff.mpr
        ⟨{emb i}, Finset.singleton_subset_iff.mpr (hImap ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩),
          Finset.card_singleton _, (huniq i).1, (huniq i).2⟩
    rcases isOneSidedArrangement_iff.mp hAone with hpos | hneg
    · have hge : ∀ i ∈ I, n - 1 ≤ i.val := fun i hi ↦ by
        have h0 : 0 ≤ c i := hpos _ (hv_mem i hi)
        by_contra! hlt'
        have hnegc : c i = -((i.val : ℝ) + 1) := by simp [c, hlt']
        linarith [Nat.cast_nonneg (α := ℝ) i.val]
      let φ : I → Fin (n - 1) := fun i ↦ ⟨i.1.val - (n - 1), by have := i.1.isLt; omega⟩
      have hle := Fintype.card_le_of_injective φ fun a b hab ↦ by
        have hval : a.1.val - (n - 1) = b.1.val - (n - 1) := congrArg Fin.val hab
        have ha := hge a.1 a.2; have hb := hge b.1 b.2
        exact Subtype.ext (Fin.ext (by omega))
      simp only [Fintype.card_coe, Fintype.card_fin] at hle; omega
    · have hlt_n : ∀ i ∈ I, i.val < n - 1 := fun i hi ↦ by
        have h0 : c i ≤ 0 := hneg _ (hv_mem i hi)
        by_contra! hge'
        have hposc : c i = ((i.val - (n - 1) : ℕ) : ℝ) + 1 := by simp [c, not_lt.mpr hge']
        linarith [Nat.cast_nonneg (α := ℝ) (i.val - (n - 1))]
      let φ : I → Fin (n - 1) := fun i ↦ ⟨i.1.val, hlt_n i.1 i.2⟩
      have hle := Fintype.card_le_of_injective φ fun a b hab ↦
        Subtype.ext (Fin.ext (by simpa [φ] using congrArg Fin.val hab))
      simp only [Fintype.card_coe, Fintype.card_fin] at hle; omega

/-- For every dimension $d \ge 1$ and target size $n$, the $(d - 1)$st-order Erdős–Szekeres
number bounds the one-sided hyperplane Ramsey number from below:
$\mathrm{ES}_{d - 1}(n) \le \mathrm{OSH}_d(n)$. -/
theorem erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    erdosSzekeresNumber (d - 1) n ≤ oneSidedHyperplaneNumber d hd n := by
  rcases d with _ | k
  · omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact erdosSzekeresNumber_zero_le_oneSidedHyperplaneNumber_one hd n
    · rw [Nat.add_sub_cancel]
      refine erdosSzekeresNumber_le_iff.mpr (hasKthOrderMonotone_iff.mpr fun p hx _ ↦ ?_)
      let N := oneSidedHyperplaneNumber (k + 1) hd n
      let emb : Fin N ↪
          HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
        ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ p,
          vandermondeHyperplane_comp_injective (by omega) hx.injective⟩
      obtain ⟨A, hAH, hAcard, hAone⟩ :=
        hasOneSidedSubarrangement_iff.mp (hasOneSidedSubarrangement_oneSidedHyperplaneNumber hd n)
          (Finset.univ.map emb) (by simp [N])
          (hyperplanesInGeneralPosition_vandermonde hk hx.injective)
      obtain ⟨I, -, hIcard, hImap⟩ := exists_preimage_map emb hAH
      let g : Fin n ↪o Fin N := I.orderEmbOfFin (hIcard.trans hAcard)
      have hAg : Finset.univ.map
          ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ (p ∘ g),
            vandermondeHyperplane_comp_injective (by omega)
              (hx.injective.comp g.injective)⟩ = A := by
        rw [← hImap]; ext h
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨g j, Finset.orderEmbOfFin_mem I _ j, hj⟩, fun ⟨i, hiI, hi⟩ ↦ ?_⟩
        obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin I (hIcard.trans hAcard)).symm.subset hiI
        exact ⟨j, hi⟩
      have hver : ∀ f : Fin (k + 1) ↪o Fin n,
          ∃ v ∈ arrangementVertices (k + 1) A,
            v ⟨(k + 1) - 1, by omega⟩ = pointDividedDiff ((p ∘ g) ∘ f) := fun f ↦ by
        obtain ⟨v, hv, hlast⟩ := mem_arrangementVertices_vandermonde_last (p := p ∘ g) hk
          (hx.injective.comp g.injective) f
        exact ⟨v, hAg ▸ hv, hlast⟩
      refine ⟨g, (isKthOrderMonotone_iff_pointDividedDiff (hx.comp g.strictMono)).mpr ?_⟩
      rcases isOneSidedArrangement_iff.mp hAone with hpos | hneg
      · exact Or.inl fun f ↦ by obtain ⟨v, hv, hlast⟩ := hver f; exact hlast ▸ hpos v hv
      · exact Or.inr fun f ↦ by obtain ⟨v, hv, hlast⟩ := hver f; exact hlast ▸ hneg v hv

/-- Exponential lower bound for 3-dimensional one-sided hyperplane arrangements:
$2^{n - 2} + 1 \le \mathrm{OSH}_3(n)$ for all $n \ge 2$. -/
theorem oneSidedHyperplaneNumber_three_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ oneSidedHyperplaneNumber 3 (by decide) n :=
  (two_pow_le_erdosSzekeresNumber_two hn).trans
    (erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber (d := 3) (by decide) n)

/-- Doubly exponential lower bound for 4-dimensional one-sided hyperplane arrangements on odd
sizes: $2^{2^{n - 1}} + 1 \le \mathrm{OSH}_4(2n + 1)$ for all $n \ge 2$. -/
theorem oneSidedHyperplaneNumber_four_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ (n - 1)) + 1 ≤ oneSidedHyperplaneNumber 4 (by decide) (2 * n + 1) :=
  (erdosSzekeresNumber_three_lower hn).trans
    (erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber (d := 4) (by decide) (2 * n + 1))

/-- Doubly exponential lower bound for 4-dimensional one-sided hyperplane arrangements for all
$n \ge 5$: $2^{2^{\lfloor (n - 3) / 2 \rfloor}} + 1 \le \mathrm{OSH}_4(n)$. -/
theorem oneSidedHyperplaneNumber_four_lower_all {n : ℕ} (hn : 5 ≤ n) :
    2 ^ (2 ^ ((n - 3) / 2)) + 1 ≤ oneSidedHyperplaneNumber 4 (by decide) n :=
  (erdosSzekeresNumber_three_asymptotic.1 n hn).trans
    (erdosSzekeresNumber_pred_le_oneSidedHyperplaneNumber (d := 4) (by decide) n)

end OneSidedLowerBound

/-! ### 4. Dujmović–Langerman Ham-Sandwich Lower Bound -/

section HamSandwichLowerBound

/-- The hyperplane ham-sandwich cut property in $\mathbb{R}^d$: for every $d$-tuple of
arrangements of $N$ hyperplanes in general position, there exists an affine hyperplane
$\{x \mid \varphi(x) = c\}$ ($\varphi \ne 0$) separating the vertices of disjoint $n$-element
subarrangements $A_i, B_i \subseteq H_i$ in every arrangement $H_i$. -/
def HasHamSandwichCut (d n N : ℕ) : Prop :=
  ∀ H : Fin d →
      Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
    (∀ i, (H i).card = N) →
    (∀ i, HyperplanesInGeneralPosition d (H i)) →
    ∃ (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ),
      φ ≠ 0 ∧ ∀ i : Fin d,
        ∃ A B : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
          A ⊆ H i ∧ B ⊆ H i ∧ Disjoint A B ∧ A.card = n ∧ B.card = n ∧
          (∀ v ∈ arrangementVertices d A, c ≤ φ v) ∧
          (∀ w ∈ arrangementVertices d B, φ w ≤ c)

/-- Definitional characterization of `HasHamSandwichCut`. -/
lemma hasHamSandwichCut_def (d n N : ℕ) :
    HasHamSandwichCut d n N =
      (∀ H : Fin d →
          Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, (H i).card = N) →
        (∀ i, HyperplanesInGeneralPosition d (H i)) →
        ∃ (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ),
          φ ≠ 0 ∧ ∀ i : Fin d,
            ∃ A B :
                Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
              A ⊆ H i ∧ B ⊆ H i ∧ Disjoint A B ∧ A.card = n ∧ B.card = n ∧
              (∀ v ∈ arrangementVertices d A, c ≤ φ v) ∧
              (∀ w ∈ arrangementVertices d B, φ w ≤ c)) := by rfl

/-- Characterization of `HasHamSandwichCut`. -/
@[simp]
lemma hasHamSandwichCut_iff {d n N : ℕ} :
    HasHamSandwichCut d n N ↔
      ∀ H : Fin d →
          Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, (H i).card = N) →
        (∀ i, HyperplanesInGeneralPosition d (H i)) →
        ∃ (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ),
          φ ≠ 0 ∧ ∀ i : Fin d,
            ∃ A B :
                Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
              A ⊆ H i ∧ B ⊆ H i ∧ Disjoint A B ∧ A.card = n ∧ B.card = n ∧
              (∀ v ∈ arrangementVertices d A, c ≤ φ v) ∧
              (∀ w ∈ arrangementVertices d B, φ w ≤ c) := by rfl

private noncomputable def scaleTranslateAffineEquiv {d : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ({ toFun := (ε • ·)
     invFun := (ε⁻¹ • ·)
     map_add' := smul_add ε
     map_smul' := fun c x ↦ smul_comm ε c x
     left_inv := fun _ ↦ by simp [smul_smul, inv_mul_cancel₀ hε]
     right_inv := fun _ ↦ by simp [smul_smul, mul_inv_cancel₀ hε] } :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) p₀)

private lemma scaleTranslateAffineEquiv_apply {d : ℕ}
    (p₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaleTranslateAffineEquiv p₀ hε x = p₀ + ε • x := rfl

private lemma hyperplanesInGeneralPosition_map_affineEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    (hgp : HyperplanesInGeneralPosition d H) :
    HyperplanesInGeneralPosition d (HyperplaneArrangement.mapAffine T H) := by
  refine hyperplanesInGeneralPosition_iff.mpr fun S' hS' hS'card ↦ ?_
  rw [HyperplaneArrangement.mapAffine_def] at hS'
  obtain ⟨S, hSH, hScard, hSmap⟩ :=
    exists_preimage_map (HyperplaneArrangement.AffineHyperplane.map T).toEmbedding hS'
  obtain ⟨x, hx, hx_uniq⟩ :=
    (hyperplanesInGeneralPosition_iff.mp hgp) S hSH (hScard.trans hS'card)
  refine ⟨T x, fun h' hh' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← hSmap] at hh'; obtain ⟨h, hhS, rfl⟩ := Finset.mem_map.mp hh'
    change T x ∈ h.map T
    rw [HyperplaneArrangement.AffineHyperplane.mem_map_iff, T.symm_apply_apply]
    exact hx h hhS
  · have hsymm : T.symm y = x := hx_uniq (T.symm y) fun h hhS ↦
      (HyperplaneArrangement.AffineHyperplane.mem_map_iff T).mp
        (hy (h.map T) (hSmap ▸ Finset.mem_map.mpr ⟨h, hhS, rfl⟩))
    rw [← hsymm, T.apply_symm_apply]

private lemma mem_arrangementVertices_map_affineEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {A : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ arrangementVertices d A) :
    T v ∈ arrangementVertices d (HyperplaneArrangement.mapAffine T A) := by
  obtain ⟨S, hSA, hScard, hvS, hv_uniq⟩ := mem_arrangementVertices_iff.mp hv
  refine mem_arrangementVertices_iff.mpr
    ⟨HyperplaneArrangement.mapAffine T S, ?_, by simp [hScard], fun h' hh' ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [HyperplaneArrangement.mapAffine_def]
    exact Finset.map_subset_map.mpr hSA
  · rw [HyperplaneArrangement.mapAffine_def] at hh'
    obtain ⟨h, hhS, rfl⟩ := Finset.mem_map.mp hh'
    change T v ∈ h.map T
    rw [HyperplaneArrangement.AffineHyperplane.mem_map_iff, T.symm_apply_apply]
    exact hvS h hhS
  · have hsymm : T.symm y = v := hv_uniq (T.symm y) fun h hhS ↦
      (HyperplaneArrangement.AffineHyperplane.mem_map_iff T).mp (hy (h.map T)
        ((HyperplaneArrangement.mapAffine_def T S).symm ▸ Finset.mem_map.mpr ⟨h, hhS, rfl⟩))
    rw [← hsymm, T.apply_symm_apply]

private lemma arrangementVertices_mono {d : ℕ}
    {A H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    (hAH : A ⊆ H) :
    arrangementVertices d A ⊆ arrangementVertices d H := fun _ hv ↦ by
  obtain ⟨S, hSA, hScard, hvS, hv_uniq⟩ := mem_arrangementVertices_iff.mp hv
  exact mem_arrangementVertices_iff.mpr ⟨S, hSA.trans hAH, hScard, hvS, hv_uniq⟩

private lemma arrangementVertices_nonempty_of_card_ge {d : ℕ}
    {A : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    (hgp : HyperplanesInGeneralPosition d A) (hcard : d ≤ A.card) :
    (arrangementVertices d A).Nonempty := by
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨v, hv, hv_uniq⟩ := (hyperplanesInGeneralPosition_iff.mp hgp) S hSA hScard
  exact ⟨v, mem_arrangementVertices_iff.mpr ⟨S, hSA, hScard, hv, hv_uniq⟩⟩

/-- Reduction from one-sided hyperplane arrangements to hyperplane ham-sandwich cuts:
for $d \ge 2$ and $n \ge d$, any cardinality $N$ admitting a ham-sandwich cut for $n$-element
subarrangements satisfies $\mathrm{OSH}_d(n) \le N$. -/
theorem oneSidedHyperplaneNumber_le_of_hasHamSandwichCut {d : ℕ} (hd : 2 ≤ d) {n N : ℕ}
    (hn : d ≤ n) (h : HasHamSandwichCut d n N) :
    oneSidedHyperplaneNumber d (by omega) n ≤ N := by
  classical
  refine oneSidedHyperplaneNumber_le_iff.mpr
    (hasOneSidedSubarrangement_iff.mpr fun H hcard hgp ↦ ?_)
  by_contra hno
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have hgp2 := hyperplanesInGeneralPosition_iff.mp hgp
  let V : Finset (EuclideanSpace ℝ (Fin d)) :=
    (H.powersetCard d).attach.image fun S ↦
      (hgp2 S.1 (Finset.mem_powersetCard.mp S.2).1 (Finset.mem_powersetCard.mp S.2).2).choose
  have hV_mem : ∀ v ∈ arrangementVertices d H, v ∈ V := fun v hv ↦ by
    obtain ⟨S, hSH, hScard, -, hv_uniq⟩ := mem_arrangementVertices_iff.mp hv
    exact Finset.mem_image.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSH, hScard⟩⟩,
      Finset.mem_attach _ _, hv_uniq _ (hgp2 S hSH hScard).choose_spec.1⟩
  let R : ℝ := 1 + ∑ v ∈ V, ∑ j : Fin d, |v j|
  have hR_ge_one : 1 ≤ R := by
    have hnn : 0 ≤ ∑ v ∈ V, ∑ j : Fin d, |v j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hv_bound : ∀ v ∈ V, ∀ j : Fin d, |v j| ≤ R := fun v hv j ↦ by
    have h1 := Finset.single_le_sum (f := fun k : Fin d ↦ |v k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun u ↦ ∑ k : Fin d, |u k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hv
    dsimp only [R]; linarith
  obtain ⟨η, hη_pos, hη_le⟩ :
      ∃ η : ℝ, 0 < η ∧ ∀ v ∈ V, v lastIdx ≠ 0 → η ≤ |v lastIdx| := by
    let Vnz : Finset (EuclideanSpace ℝ (Fin d)) := V.filter fun v ↦ v lastIdx ≠ 0
    by_cases hne : Vnz.Nonempty
    · refine ⟨Vnz.inf' hne (fun v ↦ |v lastIdx|), ?_, fun v hv hvnz ↦
        Finset.inf'_le (s := Vnz) (fun u ↦ |u lastIdx|) (Finset.mem_filter.mpr ⟨hv, hvnz⟩)⟩
      rw [Finset.lt_inf'_iff]; exact fun v hv ↦ abs_pos.mpr (Finset.mem_filter.mp hv).2
    · exact ⟨1, zero_lt_one, fun v hv hvnz ↦ absurd ⟨v, Finset.mem_filter.mpr ⟨hv, hvnz⟩⟩ hne⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  let ε : ℝ := min 1 η / (4 * (d : ℝ) ^ 2 * R ^ 2)
  have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη_pos
  have hε_pos : 0 < ε := div_pos hmin_pos (by positivity)
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hε_eq : 2 * ε * (d : ℝ) ^ 2 * R ^ 2 = min 1 η / 2 := by dsimp only [ε]; field_simp; ring
  have hε_eta : 2 * ε * (d : ℝ) ^ 2 * R ^ 2 < η := by linarith [min_le_right 1 η]
  have hε_one : 2 * ε * (d : ℝ) * R < 1 := by
    have hdr_ge := one_le_mul_of_one_le_of_one_le hd_ge_one hR_ge_one
    have hmul : (d : ℝ) * R ≤ (d : ℝ) ^ 2 * R ^ 2 := by nlinarith
    have hle1 : 2 * ε * (d : ℝ) * R ≤ 2 * ε * (d : ℝ) ^ 2 * R ^ 2 := by nlinarith
    linarith [min_le_left 1 η]
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let p : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : i.val = 0 then 0 else B ⟨i.val - 1, by omega⟩
  let T : Fin d → (EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ scaleTranslateAffineEquiv (p i) hε_ne
  obtain ⟨φ, c, hφ_ne, hcut⟩ := hasHamSandwichCut_iff.mp h
    (fun i ↦ HyperplaneArrangement.mapAffine (T i) H) (fun i ↦ by simp [hcard])
    (fun i ↦ hyperplanesInGeneralPosition_map_affineEquiv (T i) hgp)
  have hφ_expand : ∀ x : EuclideanSpace ℝ (Fin d), φ x = ∑ j : Fin d, φ (B j) * x j := fun x ↦ by
    have hx : x = ∑ j : Fin d, x j • B j := by simpa [B] using (B.sum_repr x).symm
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let M : ℝ := (Finset.univ : Finset (Fin d)).sup' huniv_ne fun j ↦ |φ (B j)|
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' huniv_ne fun j ↦ |φ (B j)|
  have hM_pos : 0 < M := by
    have hne : ∃ j : Fin d, φ (B j) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hφ_ne (LinearMap.ext fun x ↦ by rw [hφ_expand x]; simp [hall])
    obtain ⟨j, hj⟩ := hne
    exact lt_of_lt_of_le (abs_pos.mpr hj)
      (Finset.le_sup' (f := fun k : Fin d ↦ |φ (B k)|) (Finset.mem_univ j))
  let a : Fin d → ℝ := fun j ↦ φ (B j) / M
  let c' : ℝ := c / M
  have ha_le : ∀ j : Fin d, |a j| ≤ 1 := fun j ↦ by
    dsimp only [a]; rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact Finset.le_sup' (f := fun k : Fin d ↦ |φ (B k)|) (Finset.mem_univ j)
  have ha_j₀ : |a j₀| = 1 := by
    dsimp only [a]; rw [abs_div, abs_of_pos hM_pos, ← hj₀, div_self hM_pos.ne']
  let φ' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := M⁻¹ • φ
  have hφ'_apply : ∀ x : EuclideanSpace ℝ (Fin d), φ' x = ∑ j : Fin d, a j * x j := fun x ↦ by
    simp only [φ', LinearMap.smul_apply, smul_eq_mul, hφ_expand x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; ring
  have hφ'_bound : ∀ v ∈ V, |φ' v| ≤ (d : ℝ) * R := fun v hv ↦ by
    rw [hφ'_apply]
    calc |∑ j : Fin d, a j * v j|
        ≤ ∑ j : Fin d, |a j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, R := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; simpa using
            mul_le_mul (ha_le j) (hv_bound v hv j) (abs_nonneg _) zero_le_one
      _ = (d : ℝ) * R := by simp
  have hAB : ∀ i : Fin d, ∃ A B :
        Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
      A ⊆ H ∧ B ⊆ H ∧ A.card = n ∧ B.card = n ∧
      (∀ v ∈ arrangementVertices d A, c' ≤ φ' (p i) + ε * φ' v) ∧
      (∀ w ∈ arrangementVertices d B, φ' (p i) + ε * φ' w ≤ c') := fun i ↦ by
    obtain ⟨A', B', hA'H, hB'H, -, hA'card, hB'card, hA'side, hB'side⟩ := hcut i
    rw [HyperplaneArrangement.mapAffine_def] at hA'H hB'H
    obtain ⟨A, hAH, hAcard, hAmap⟩ :=
      exists_preimage_map (HyperplaneArrangement.AffineHyperplane.map (T i)).toEmbedding hA'H
    obtain ⟨B, hBH, hBcard, hBmap⟩ :=
      exists_preimage_map (HyperplaneArrangement.AffineHyperplane.map (T i)).toEmbedding hB'H
    have hsc : ∀ {x y : ℝ}, x ≤ y → M⁻¹ * x ≤ M⁻¹ * y :=
      fun hxy ↦ mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hM_pos.le)
    refine ⟨A, B, hAH, hBH, hAcard.trans hA'card, hBcard.trans hB'card, fun v hv ↦ ?_,
      fun w hw ↦ ?_⟩
    · have hs : c' ≤ φ' (T i v) := by
        simpa only [c', φ', LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using
          hsc (hA'side (T i v) ((HyperplaneArrangement.mapAffine_def (T i) A ▸ hAmap) ▸
            mem_arrangementVertices_map_affineEquiv (T i) hv))
      simpa only [T, scaleTranslateAffineEquiv_apply, map_add, map_smul, smul_eq_mul] using hs
    · have hs : φ' (T i w) ≤ c' := by
        simpa only [c', φ', LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using
          hsc (hB'side (T i w) ((HyperplaneArrangement.mapAffine_def (T i) B ▸ hBmap) ▸
            mem_arrangementVertices_map_affineEquiv (T i) hw))
      simpa only [T, scaleTranslateAffineEquiv_apply, map_add, map_smul, smul_eq_mul] using hs
  have hpi_close : ∀ i : Fin d, |φ' (p i) - c'| ≤ ε * (d : ℝ) * R := fun i ↦ by
    obtain ⟨A, B, hAH, hBH, hAcard, hBcard, hAside, hBside⟩ := hAB i
    obtain ⟨v, hvA⟩ := arrangementVertices_nonempty_of_card_ge (hgp.subset hAH) (hAcard ▸ hn)
    obtain ⟨w, hwB⟩ := arrangementVertices_nonempty_of_card_ge (hgp.subset hBH) (hBcard ▸ hn)
    have h1 := hAside v hvA; have h2 := hBside w hwB
    have hbv : φ' v ≤ (d : ℝ) * R :=
      (le_abs_self _).trans (hφ'_bound v (hV_mem v (arrangementVertices_mono hAH hvA)))
    have hbw : -((d : ℝ) * R) ≤ φ' w := by
      linarith [neg_abs_le (φ' w), hφ'_bound w (hV_mem w (arrangementVertices_mono hBH hwB))]
    rw [abs_le]; constructor <;> nlinarith
  have ha_small : ∀ k : Fin d, k ≠ lastIdx → |a k| ≤ 2 * ε * (d : ℝ) * R := fun k hk ↦ by
    have hk_lt : k.val + 1 < d := by
      have hk1 := k.isLt; have hk2 : k.val ≠ d - 1 := fun heq ↦ hk (Fin.ext heq); omega
    let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨k.val + 1, hk_lt⟩
    have hp0 : p i₀ = 0 := by dsimp only [p, i₀]; simp
    have hp1 : p i₁ = B k := by dsimp only [p, i₁]; simp
    have hak : a k = φ' (p i₁) - φ' (p i₀) := by
      rw [hp0, hp1, map_zero, sub_zero]
      dsimp only [a, φ', LinearMap.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul]
    rw [hak, show φ' (p i₁) - φ' (p i₀) = (φ' (p i₁) - c') - (φ' (p i₀) - c') by ring]
    linarith [abs_sub (φ' (p i₁) - c') (φ' (p i₀) - c'), hpi_close i₁, hpi_close i₀]
  have ha_last : |a lastIdx| = 1 :=
    (by by_contra hne; linarith [ha_small j₀ hne, ha_j₀, hε_one] : j₀ = lastIdx) ▸ ha_j₀
  have herr : ∀ v ∈ V, |∑ k ∈ Finset.univ.erase lastIdx, a k * v k| < η := fun v hv ↦ by
    have hcard_le : ((Finset.univ.erase lastIdx).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show (Finset.univ.erase lastIdx).card ≤ d by simp)
    refine lt_of_le_of_lt ?_ hε_eta
    calc |∑ k ∈ Finset.univ.erase lastIdx, a k * v k|
        ≤ ∑ k ∈ Finset.univ.erase lastIdx, |a k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase lastIdx, (2 * ε * (d : ℝ) * R) * R :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [abs_mul]
            exact mul_le_mul (ha_small k (Finset.ne_of_mem_erase hk)) (hv_bound v hv k)
              (abs_nonneg _) (by positivity)
      _ = ((Finset.univ.erase lastIdx).card : ℝ) * ((2 * ε * (d : ℝ) * R) * R) := by simp
      _ ≤ (d : ℝ) * ((2 * ε * (d : ℝ) * R) * R) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * ε * (d : ℝ) ^ 2 * R ^ 2 := by ring
  have hcontra :
      ∀ (C : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))))
        (s : ℝ), C ⊆ H → C.card = n → (s = 1 ∨ s = -1) →
      (∀ v ∈ arrangementVertices d C, 0 ≤ s * φ' v) → False := fun C s hCH hCcard hs hside ↦ by
    have hmul : s * a lastIdx = 1 ∨ s * a lastIdx = -1 := by
      rcases hs with rfl | rfl <;> rcases (abs_eq zero_le_one).mp ha_last with h1 | h1 <;>
        simp [h1]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hrem : ∀ v ∈ arrangementVertices d C,
        0 ≤ (s * a lastIdx) * v lastIdx + s * ∑ k ∈ Finset.univ.erase lastIdx, a k * v k ∧
        |s * ∑ k ∈ Finset.univ.erase lastIdx, a k * v k| < η := fun v hv ↦ by
      have hvV := hV_mem v (arrangementVertices_mono hCH hv)
      refine ⟨?_, by rw [abs_mul, habs_s, one_mul]; exact herr v hvV⟩
      have hge := hside v hv
      rw [hφ'_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx), mul_add, ← mul_assoc]
        at hge
      exact hge
    rcases hmul with ht1 | htm1
    · refine hno ⟨C, hCH, hCcard, isOneSidedArrangement_iff.mpr (Or.inl fun v hv ↦ ?_)⟩
      have ⟨hge, hS⟩ := hrem v hv; rw [ht1, one_mul] at hge
      by_contra! hlt
      have hle := hη_le v (hV_mem v (arrangementVertices_mono hCH hv)) hlt.ne
      rw [abs_of_neg hlt] at hle; linarith [(abs_lt.mp hS).2]
    · refine hno ⟨C, hCH, hCcard, isOneSidedArrangement_iff.mpr (Or.inr fun v hv ↦ ?_)⟩
      have ⟨hge, hS⟩ := hrem v hv; rw [htm1] at hge
      by_contra! hgt
      have hle := hη_le v (hV_mem v (arrangementVertices_mono hCH hv)) hgt.ne'
      rw [abs_of_pos hgt] at hle; linarith [(abs_lt.mp hS).2]
  let i₀ : Fin d := ⟨0, by omega⟩
  have hp0 : p i₀ = 0 := by dsimp only [p, i₀]; simp
  obtain ⟨A₀, B₀, hA₀H, hB₀H, hA₀card, hB₀card, hA₀side, hB₀side⟩ := hAB i₀
  rcases le_total 0 c' with hc_nn | hc_np
  · refine hcontra A₀ 1 hA₀H hA₀card (Or.inl rfl) fun v hv ↦ ?_
    have hge : 0 ≤ ε * φ' v := by
      have := hA₀side v hv; rw [hp0, map_zero, zero_add] at this; linarith
    simpa using nonneg_of_mul_nonneg_right hge hε_pos
  · refine hcontra B₀ (-1) hB₀H hB₀card (Or.inr rfl) fun w hw ↦ ?_
    have hle : ε * φ' w ≤ 0 := by
      have := hB₀side w hw; rw [hp0, map_zero, zero_add] at this; linarith
    linarith [nonpos_of_mul_nonpos_right hle hε_pos]

/-- Exponential lower bound for 3-dimensional hyperplane ham-sandwich cuts:
if `HasHamSandwichCut 3 n N` holds with `3 ≤ n`, then `2 ^ (n - 2) + 1 ≤ N`. -/
theorem hasHamSandwichCut_three_lower {n N : ℕ} (hn : 3 ≤ n) (h : HasHamSandwichCut 3 n N) :
    2 ^ (n - 2) + 1 ≤ N :=
  (oneSidedHyperplaneNumber_three_lower (by omega)).trans
    (oneSidedHyperplaneNumber_le_of_hasHamSandwichCut (by decide) hn h)

/-- Doubly exponential lower bound for 4-dimensional hyperplane ham-sandwich cuts on odd sizes:
if `HasHamSandwichCut 4 (2 * n + 1) N` holds with `2 ≤ n`, then `2 ^ (2 ^ (n - 1)) + 1 ≤ N`. -/
theorem hasHamSandwichCut_four_lower {n N : ℕ} (hn : 2 ≤ n)
    (h : HasHamSandwichCut 4 (2 * n + 1) N) :
    2 ^ (2 ^ (n - 1)) + 1 ≤ N :=
  (oneSidedHyperplaneNumber_four_lower hn).trans
    (oneSidedHyperplaneNumber_le_of_hasHamSandwichCut (by decide) (by omega) h)

/-- Doubly exponential lower bound for 4-dimensional hyperplane ham-sandwich cuts for all
`n ≥ 5`: if `HasHamSandwichCut 4 n N` holds, then `2 ^ (2 ^ ((n - 3) / 2)) + 1 ≤ N`. -/
theorem hasHamSandwichCut_four_lower_all {n N : ℕ} (hn : 5 ≤ n) (h : HasHamSandwichCut 4 n N) :
    2 ^ (2 ^ ((n - 3) / 2)) + 1 ≤ N :=
  (oneSidedHyperplaneNumber_four_lower_all hn).trans
    (oneSidedHyperplaneNumber_le_of_hasHamSandwichCut (by decide) (by omega) h)

end HamSandwichLowerBound

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

private lemma pointDividedDiff_cubic {n : ℕ} (f : Fin 4 ↪o Fin n) :
    pointDividedDiff ((fun i : Fin n ↦ ((i.val : ℝ), (i.val : ℝ) ^ 3)) ∘ f) = 1 := by
  let p : Fin n → ℝ × ℝ := fun i ↦ ((i.val : ℝ), (i.val : ℝ) ^ 3)
  have hx : Function.Injective (fun j : Fin 4 ↦ ((p ∘ f) j).1) := fun a b hab ↦ by
    dsimp only [Function.comp_apply, p] at hab
    exact f.injective (Fin.ext (by exact_mod_cast hab : (f a).val = (f b).val))
  have hnp : newtonPoly (p ∘ f) = (X : Polynomial ℝ) ^ 3 :=
    (newtonPoly_unique hx (by rw [Polynomial.degree_X_pow]) (fun j ↦ by simp [p])).symm
  rw [← newtonPoly_coeff_top (p ∘ f), hnp, Polynomial.coeff_X_pow_self]

/-- Non-vacuity witness on a genuine 5-point planar cubic configuration: jointly exhibits
strictly increasing $x$-coordinates, $3$-general position, $3$rd-order monotonicity, affine
general position and order-type homogeneity of the 3D Vandermonde lift, and a 5-hyperplane
general-position one-sided arrangement in $\mathbb{R}^4$ with nonempty vertex set. -/
theorem exists_orderType_and_hyperplane_witness :
    ∃ p : Fin 5 → ℝ × ℝ,
      StrictMono (fun i ↦ (p i).1) ∧
      IsKGeneralPosition 3 p ∧
      IsKthOrderMonotone 3 p ∧
      EuclideanSpace.InGeneralPosition (tildePoint 3 ∘ p) ∧
      EuclideanSpace.IsOrderTypeHomogeneous (tildePoint 3 ∘ p) ∧
      ∃ H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 4))),
        H.card = 5 ∧
        HyperplanesInGeneralPosition 4 H ∧
        IsOneSidedArrangement (by decide : 1 ≤ 4) H ∧
        (arrangementVertices 4 H).Nonempty := by
  let p : Fin 5 → ℝ × ℝ := fun i ↦ ((i.val : ℝ), (i.val : ℝ) ^ 3)
  have hx : StrictMono (fun i ↦ (p i).1) := fun _ _ hab ↦ Nat.cast_lt.mpr (Fin.lt_def.mp hab)
  have hgp : IsKGeneralPosition 3 p :=
    (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mpr fun f ↦ by
      rw [pointDividedDiff_cubic f]; exact one_ne_zero
  have hmon : IsKthOrderMonotone 3 p :=
    (isKthOrderMonotone_iff_pointDividedDiff hx).mpr
      (Or.inl fun f ↦ by rw [pointDividedDiff_cubic f]; exact zero_le_one)
  have hlift_gp : EuclideanSpace.InGeneralPosition (tildePoint 3 ∘ p) :=
    inGeneralPosition_tildePoint (by decide) hx.injective hgp
  have hlift_hom : EuclideanSpace.IsOrderTypeHomogeneous (tildePoint 3 ∘ p) :=
    EuclideanSpace.isOrderTypeHomogeneous_iff.mpr
      (Or.inl (EuclideanSpace.isPositivelyOriented_iff.mpr fun f ↦ realSign_eq_one_iff.mp <|
        (realSign_orientationDet_tildePoint (p := p ∘ f) (by decide) (hx.comp f.strictMono)).trans
          (by rw [pointDividedDiff_cubic f]; exact realSign_of_pos zero_lt_one)))
  let emb : Fin 5 ↪ HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 4)) :=
    ⟨vandermondeHyperplane (Nat.succ_pos 3) ∘ p,
      vandermondeHyperplane_comp_injective (by decide) hx.injective⟩
  let H := Finset.univ.map emb
  have hHcard : H.card = 5 := by simp [H]
  have hHgp : HyperplanesInGeneralPosition 4 H :=
    hyperplanesInGeneralPosition_vandermonde (k := 3) (by decide) hx.injective
  have hHone : IsOneSidedArrangement (by decide : 1 ≤ 4) H := by
    refine isOneSidedArrangement_iff.mpr (Or.inl fun v hv ↦ ?_)
    obtain ⟨S, hSH, hScard, hvS, -⟩ := mem_arrangementVertices_iff.mp hv
    obtain ⟨I, -, hIcard, hImap⟩ := exists_preimage_map emb hSH
    let f : Fin 4 ↪o Fin 5 := I.orderEmbOfFin (hIcard.trans hScard)
    obtain ⟨ξ, -, hξ_uniq, hξ_last⟩ :=
      vandermondeHyperplane_unique_inter (hx.injective.comp f.injective)
    have hveq : v = ξ := hξ_uniq v fun j ↦
      hvS (emb (f j)) (hImap ▸ Finset.mem_map.mpr ⟨f j, Finset.orderEmbOfFin_mem I _ j, rfl⟩)
    rw [show v ⟨4 - 1, by decide⟩ = pointDividedDiff (p ∘ f) from hveq ▸ hξ_last,
      pointDividedDiff_cubic f]
    exact zero_le_one
  exact ⟨p, hx, hgp, hmon, hlift_gp, hlift_hom, H, hHcard, hHgp, hHone,
    arrangementVertices_nonempty_of_card_ge hHgp (by rw [hHcard]; decide)⟩

end NonVacuity

end Papers.arxiv_1111_3824
