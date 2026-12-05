module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqin Zhou, Jun Liu, Wanquan Liu,
   "Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear
   complexity", arXiv:1112.6047, https://arxiv.org/abs/1112.6047. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1112_6047.Defs
public import Papers.arxiv_1112_6047.QuotientFramework
public import Papers.arxiv_1112_6047.DyadicMaps
public import Papers.arxiv_1112_6047.DyadicCounting
public import Papers.arxiv_1112_6047.FourErrorLemma39Algebra
import Papers.arxiv_1112_6047.Preliminaries
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.9: Weight-4 Fiber Evaluation

This module evaluates `goodCosetCard (halfFiber k 4 w)` at $d = 2^{t_1} + 2^{t_2}$ for every
weight-$4$ sequence `w` by classifying its support under `classOf k t₁` into the five partition
shapes `(1,1,1,1)`, `(2,1,1)`, `(2,2)`, `(3,1)`, `(4)` and summing across `weightShell k 4`
(`sum_goodCosetCard_lem39_four`).
-/

namespace Papers.arxiv_1112_6047

public section

/-! ### Subgroup helpers for weight-4 fibers at `d = 2 ^ t₁ + 2 ^ t₂` -/

private lemma seqSupport_zero_eq {N : ℕ} : seqSupport (0 : Fin N → ZMod 2) = ∅ := by
  ext i; simp [mem_seqSupport]

private lemma card_even_subsets_of_card_three {α : Type*} {S : Finset α} (hS : S.card = 3) :
    (S.powerset.filter fun B ↦ Even B.card).card = 4 := by
  classical
  have heq : S.powerset.filter (fun B ↦ Even B.card) = insert ∅ (S.powersetCard 2) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hev⟩
      have hle : B.card ≤ 3 := (Finset.card_le_card hsub).trans hS.le
      rcases hev with ⟨m, hm⟩
      rcases (by omega : B.card = 0 ∨ B.card = 2) with h0 | h2
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr ⟨hsub, h2⟩
    · rintro (rfl | ⟨hsub, h2⟩)
      · exact ⟨Finset.empty_subset _, ⟨0, rfl⟩⟩
      · exact ⟨hsub, ⟨1, h2⟩⟩
  have hnot : (∅ : Finset α) ∉ S.powersetCard 2 := by simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_powersetCard, hS]; decide

private lemma card_even_subsets_of_card_four {α : Type*} {S : Finset α} (hS : S.card = 4) :
    (S.powerset.filter fun B ↦ Even B.card).card = 8 := by
  classical
  have heq : S.powerset.filter (fun B ↦ Even B.card) =
      insert ∅ (insert S (S.powersetCard 2)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hev⟩
      have hle : B.card ≤ 4 := (Finset.card_le_card hsub).trans hS.le
      rcases hev with ⟨m, hm⟩
      rcases (by omega : B.card = 0 ∨ B.card = 2 ∨ B.card = 4) with h0 | h2 | h4
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr (Or.inr ⟨hsub, h2⟩)
      · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hsub (by omega)))
    · rintro (rfl | rfl | ⟨hsub, h2⟩)
      · exact ⟨Finset.empty_subset _, ⟨0, rfl⟩⟩
      · exact ⟨Finset.Subset.refl _, ⟨2, hS⟩⟩
      · exact ⟨hsub, ⟨1, h2⟩⟩
  have hnot1 : S ∉ S.powersetCard 2 := by
    intro h; have := (Finset.mem_powersetCard.mp h).2; omega
  have hnot0 : (∅ : Finset α) ∉ insert S (S.powersetCard 2) := by
    simp only [Finset.mem_insert, Finset.mem_powersetCard, not_or]
    exact ⟨fun h ↦ by rw [← h] at hS; simp at hS, fun h ↦ by have := h.2; simp at this⟩
  rw [heq, Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
    Finset.card_powersetCard, hS]
  decide

private lemma lem39Alpha_indicatorSeq_eq_zero_iff {k t₁ : ℕ} (ht₁ : t₁ ≤ k)
    (B : Finset (Fin (2 ^ k))) :
    lem39Alpha k t₁ ht₁ (indicatorSeq B) = 0 ↔
      ∀ r : Fin (2 ^ t₁), Even (B.filter fun i ↦ classOf k t₁ i = r).card := by
  rw [funext_iff]
  refine forall_congr' fun r ↦ ?_
  rw [indicatorSeq_eq_sum_unitSeq, map_sum, Finset.sum_apply, Pi.zero_apply]
  have hterm : ∑ i ∈ B, lem39Alpha k t₁ ht₁ (unitSeq i) r =
      ((B.filter fun i ↦ classOf k t₁ i = r).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lem39Alpha_unitSeq, unitSeq_apply]
    by_cases h : classOf k t₁ i = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hterm, ZMod.natCast_eq_zero_iff_even]

private lemma lem39Beta_gamma_single_class {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {r : Fin (2 ^ t₁)} {B : Finset (Fin (2 ^ k))}
    (hB : ∀ i ∈ B, classOf k t₁ i = r) :
    lem39Beta k t₁ t₂ ht₂ ht₁ (indicatorSeq B) =
      (if Odd (B.filter fun i ↦ halfOf t₁ i = true).card then
        unitSeq (classOf t₁ t₂ r) else 0) ∧
    lem39Gamma k t₁ t₂ ht₂ ht₁ (indicatorSeq B) =
      (if Odd (B.filter fun i ↦ halfOf t₁ i = true).card && halfOf t₂ r then 1 else 0) := by
  have hβ : lem39Beta k t₁ t₂ ht₂ ht₁ (indicatorSeq B) =
      ((B.filter fun i ↦ halfOf t₁ i = true).card : ZMod 2) • unitSeq (classOf t₁ t₂ r) := by
    rw [indicatorSeq_eq_sum_unitSeq, map_sum]
    have hsum : ∑ i ∈ B, lem39Beta k t₁ t₂ ht₂ ht₁ (unitSeq i) =
        ∑ i ∈ B.filter (fun i ↦ halfOf t₁ i = true), unitSeq (classOf t₁ t₂ r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [lem39Beta_unitSeq, hB i hi]
    rw [hsum, Finset.sum_const]
    ext x; simp [Pi.smul_apply, smul_eq_mul]
  have hγ : lem39Gamma k t₁ t₂ ht₂ ht₁ (indicatorSeq B) =
      ((B.filter fun i ↦ halfOf t₁ i = true).card : ZMod 2) *
        (if halfOf t₂ r then 1 else 0) := by
    rw [indicatorSeq_eq_sum_unitSeq, map_sum]
    have hsum : ∑ i ∈ B, lem39Gamma k t₁ t₂ ht₂ ht₁ (unitSeq i) =
        ∑ i ∈ B.filter (fun i ↦ halfOf t₁ i = true), (if halfOf t₂ r then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [lem39Gamma_unitSeq, hB i hi]
      cases halfOf t₁ i <;> simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
  rw [hβ, hγ]
  rcases Nat.even_or_odd (B.filter fun i ↦ halfOf t₁ i = true).card with hev | hodd
  · have hz : ((B.filter fun i ↦ halfOf t₁ i = true).card : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr hev
    have hnot : ¬ Odd (B.filter fun i ↦ halfOf t₁ i = true).card := Nat.not_odd_iff_even.mpr hev
    simp [hz, hnot]
  · have ho : ((B.filter fun i ↦ halfOf t₁ i = true).card : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr hodd
    simp [ho, hodd]

private lemma halfFiber_four_subgroup {k : ℕ} {A : Finset (Fin (2 ^ k))} (hA : A.card = 4) :
    let G := halfFiber k 4 (indicatorSeq A)
    (∀ x ∈ G, ∀ y ∈ G, x + y ∈ G) ∧ G.card = 16 ∧
      G = A.powerset.image (indicatorSeq (N := 2 ^ k)) := by
  classical
  dsimp only
  have hwm : hammingNorm (indicatorSeq A) = 4 := by rw [hammingNorm_indicatorSeq, hA]
  have hEq : halfFiber k 4 (indicatorSeq A) = A.powerset.image (indicatorSeq (N := 2 ^ k)) := by
    ext v
    simp only [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq,
      Finset.mem_image, Finset.mem_powerset]
    exact ⟨fun hsub ↦ ⟨seqSupport v, hsub, indicatorSeq_seqSupport v⟩,
      fun ⟨B, hBA, hv⟩ ↦ by rw [← hv, seqSupport_indicatorSeq]; exact hBA⟩
  have hGadd : ∀ x ∈ halfFiber k 4 (indicatorSeq A), ∀ y ∈ halfFiber k 4 (indicatorSeq A),
      x + y ∈ halfFiber k 4 (indicatorSeq A) := by
    intro x hx y hy
    rw [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq] at hx hy ⊢
    intro i hi
    simp only [mem_seqSupport, Pi.add_apply] at hi
    by_cases hxi : x i = 0
    · rw [hxi, zero_add] at hi; exact hy (mem_seqSupport.mpr hi)
    · exact hx (mem_seqSupport.mpr hxi)
  have hGcard : (halfFiber k 4 (indicatorSeq A)).card = 16 := by
    rw [hEq, Finset.card_image_of_injective _ (fun B₁ B₂ h ↦ by
      rw [← seqSupport_indicatorSeq B₁, ← seqSupport_indicatorSeq B₂, h]),
      Finset.card_powerset, hA]
    norm_num
  exact ⟨hGadd, hGcard, hEq⟩

/-- Unified evaluation for any weight-4 set `A` whose `ker(α)` is supported inside a single
mod-$2^{t_1}$ class `r`: `goodCosetCard * |ker α| = 16` if `β` vanishes on `ker α`, and `32`
otherwise. -/
private lemma goodCosetCard_lem39_single_class_ker {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {A : Finset (Fin (2 ^ k))} (hA : A.card = 4) (r : Fin (2 ^ t₁))
    (hker_sub : ∀ v ∈ (halfFiber k 4 (indicatorSeq A)).filter (fun v ↦ lem39Alpha k t₁ ht₁ v = 0),
      ∀ i ∈ seqSupport v, classOf k t₁ i = r) :
    goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) *
        ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁ v = 0).card =
      if ∀ v ∈ (halfFiber k 4 (indicatorSeq A)).filter (fun v ↦ lem39Alpha k t₁ ht₁ v = 0),
          lem39Beta k t₁ t₂ ht₂ ht₁ v = 0 then 16 else 32 := by
  classical
  rcases halfFiber_four_subgroup hA with ⟨hGadd, hGcard, _⟩
  set G := halfFiber k 4 (indicatorSeq A)
  set α := lem39Alpha k t₁ ht₁
  set β := lem39Beta k t₁ t₂ ht₂ ht₁
  set F := lem39F k t₁ t₂ ht₂ ht₁
  set γ := lem39Gamma k t₁ t₂ ht₂ ht₁
  set K := G.filter fun v ↦ α v = 0
  have hunit_ne0 : (unitSeq (classOf t₁ t₂ r) : Fin (2 ^ t₂) → ZMod 2) ≠ 0 := by
    intro h; have := congr_fun h (classOf t₁ t₂ r); simp [unitSeq_apply] at this
  have hβ_γ : ∀ v ∈ K, (β v = 0 ∨ β v = unitSeq (classOf t₁ t₂ r)) ∧ (β v = 0 → γ v = 0) := by
    intro v hv
    have hv_eq : v = indicatorSeq (seqSupport v) := (indicatorSeq_seqSupport v).symm
    rcases lem39Beta_gamma_single_class ht₂ ht₁ (hker_sub v hv) with ⟨hβv, hγv⟩
    rw [← hv_eq] at hβv hγv
    by_cases hodd : Odd ((seqSupport v).filter fun i ↦ halfOf t₁ i = true).card
    · simp only [hodd, ↓reduceIte] at hβv hγv
      exact ⟨Or.inr hβv, fun h0 ↦ absurd (hβv.symm.trans h0) hunit_ne0⟩
    · simp only [hodd, ↓reduceIte] at hβv hγv
      exact ⟨Or.inl hβv, fun _ ↦ hγv⟩
  have hno_bad : ¬ ∃ v ∈ G, F v = 0 ∧ γ v = 1 := by
    rintro ⟨v, hvG, hFv, hγv⟩
    rw [lem39F_apply, Prod.mk_eq_zero] at hFv
    have h0 : γ v = 0 := (hβ_γ v (Finset.mem_filter.mpr ⟨hvG, hFv.1⟩)).2 hFv.2
    rw [h0] at hγv; exact zero_ne_one hγv
  rw [goodCosetCard_congr_lem39 ht₂ ht₁,
    goodCosetCard_subgroup G hGadd add_self_zmod2 F γ, ite_eq_right hno_bad]
  have hkerF_eq : (G.filter fun v ↦ F v = 0) = (K.filter fun v ↦ β v = 0) := by
    ext v
    simp only [K, Finset.mem_filter, F, lem39F_apply, Prod.mk_eq_zero]
    tauto
  have hG_lag := card_image_mul_card_ker_subgroup G hGadd add_self_zmod2 F
  rw [hkerF_eq, hGcard] at hG_lag
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxG, hx0⟩
    rcases Finset.mem_filter.mp hy with ⟨hyG, hy0⟩
    exact Finset.mem_filter.mpr ⟨hGadd x hxG y hyG, by rw [map_add, hx0, hy0, add_zero]⟩
  have hK_lag := card_image_mul_card_ker_subgroup K hKadd add_self_zmod2 β
  have h0K : (0 : Fin (2 ^ k) → ZMod 2) ∈ K := by
    refine Finset.mem_filter.mpr ⟨?_, map_zero _⟩
    have hwm : hammingNorm (indicatorSeq A) = 4 := by rw [hammingNorm_indicatorSeq, hA]
    rw [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq, seqSupport_zero_eq]
    exact Finset.empty_subset _
  by_cases hall : ∀ v ∈ K, β v = 0
  · have hfilt_eq : (K.filter fun v ↦ β v = 0) = K := Finset.filter_true_of_mem hall
    rw [ite_eq_left hall, ← hfilt_eq, hG_lag]
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨v₀, hv₀K, hβv₀⟩
    have hv₀_eq : β v₀ = unitSeq (classOf t₁ t₂ r) := (hβ_γ v₀ hv₀K).1.resolve_left hβv₀
    have himβ : K.image β = {0, unitSeq (classOf t₁ t₂ r)} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨v, hvK, rfl⟩; exact (hβ_γ v hvK).1
      · rintro (rfl | rfl)
        · exact ⟨0, h0K, map_zero _⟩
        · exact ⟨v₀, hv₀K, hv₀_eq⟩
    have himβ_card : (K.image β).card = 2 := by
      rw [himβ, Finset.card_pair hunit_ne0.symm]
    rw [himβ_card] at hK_lag
    calc
      (G.image F).card * K.card = (G.image F).card * (2 * (K.filter fun v ↦ β v = 0).card) := by
        rw [hK_lag]
      _ = 2 * ((G.image F).card * (K.filter fun v ↦ β v = 0).card) := by ring
      _ = 32 := by rw [hG_lag]

/-- Shared evaluation when `ker(α)` is the set of even-cardinality subsets of a single-class
subset `S ⊆ A` (`S.card ≥ 2`). -/
private lemma goodCosetCard_lem39_even_powerset {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {A S : Finset (Fin (2 ^ k))} (hA : A.card = 4) (hS2 : 2 ≤ S.card) (r : Fin (2 ^ t₁))
    (hSr : ∀ i ∈ S, classOf k t₁ i = r)
    (hK_eq : ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁ v = 0) =
      (S.powerset.filter fun B ↦ Even B.card).image indicatorSeq) :
    goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) *
        (S.powerset.filter fun B ↦ Even B.card).card =
      if (S.image (halfOf t₁)).card = 1 then 16 else 32 := by
  classical
  have hunit_ne0 : ∀ q : Fin (2 ^ t₂), (unitSeq q : Fin (2 ^ t₂) → ZMod 2) ≠ 0 := fun q h ↦ by
    have := congr_fun h q; simp [unitSeq_apply] at this
  have hK_card : ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁ v = 0).card =
      (S.powerset.filter fun B ↦ Even B.card).card := by
    rw [hK_eq, Finset.card_image_of_injective _ (fun B₁ B₂ h ↦ by
      rw [← seqSupport_indicatorSeq B₁, ← seqSupport_indicatorSeq B₂, h])]
  have hmul := goodCosetCard_lem39_single_class_ker ht₂ ht₁ hA r
    (fun v hv i hi ↦ by
      rw [hK_eq] at hv
      rcases Finset.mem_image.mp hv with ⟨B, hB, rfl⟩
      rw [seqSupport_indicatorSeq] at hi
      exact hSr i ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) hi))
  rw [hK_card] at hmul
  by_cases hh1 : (S.image (halfOf t₁)).card = 1
  · have hall0 : ∀ v ∈ (halfFiber k 4 (indicatorSeq A)).filter (fun v ↦ lem39Alpha k t₁ ht₁ v = 0),
        lem39Beta k t₁ t₂ ht₂ ht₁ v = 0 := fun v hv ↦ by
      rw [hK_eq] at hv
      rcases Finset.mem_image.mp hv with ⟨B, hB, rfl⟩
      rcases Finset.mem_filter.mp hB with ⟨hBS, hevB⟩
      rw [Finset.mem_powerset] at hBS
      rw [(lem39Beta_gamma_single_class ht₂ ht₁ (fun i hi ↦ hSr i (hBS hi))).1]
      rcases Finset.card_eq_one.mp hh1 with ⟨b₀, hb₀⟩
      have hconst : ∀ i ∈ B, halfOf t₁ i = b₀ := fun i hi ↦
        Finset.mem_singleton.mp (hb₀ ▸ Finset.mem_image_of_mem _ (hBS hi))
      cases b₀
      · rw [Finset.filter_false_of_mem (fun i hi ↦ by simp [hconst i hi])]; simp
      · rw [Finset.filter_true_of_mem (fun i hi ↦ hconst i hi)]
        simp [Nat.not_odd_iff_even.mpr hevB]
    rw [ite_eq_left hall0] at hmul; rw [ite_eq_left hh1]; exact hmul
  · have hh2 : (S.image (halfOf t₁)).card = 2 := by
      have h1 : 1 ≤ (S.image (halfOf t₁)).card := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact Finset.card_pos.mpr ⟨halfOf t₁ x, Finset.mem_image_of_mem _ hx⟩
      have h2 : (S.image (halfOf t₁)).card ≤ 2 :=
        (Finset.card_le_univ _).trans (by simp [Fintype.card_bool])
      omega
    rcases Finset.card_eq_two.mp hh2 with ⟨b₁, b₂, hb12, hEq⟩
    rcases Finset.mem_image.mp (hEq ▸ Finset.mem_insert_self b₁ {b₂}) with ⟨x, hxS, hbx⟩
    rcases Finset.mem_image.mp
      (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)) with ⟨y, hyS, hby⟩
    have hxy_hf : halfOf t₁ x ≠ halfOf t₁ y := fun h ↦ hb12 (hbx.symm.trans (h.trans hby))
    have hne_xy : x ≠ y := fun h ↦ hxy_hf (h ▸ rfl)
    have hnot_all : ¬ ∀ v ∈ (halfFiber k 4 (indicatorSeq A)).filter
        (fun v ↦ lem39Alpha k t₁ ht₁ v = 0), lem39Beta k t₁ t₂ ht₂ ht₁ v = 0 := fun hall ↦ by
      have hmemK : indicatorSeq {x, y} ∈ (halfFiber k 4 (indicatorSeq A)).filter
          (fun v ↦ lem39Alpha k t₁ ht₁ v = 0) := by
        rw [hK_eq]
        refine Finset.mem_image.mpr ⟨{x, y}, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ?_, by rw [Finset.card_pair hne_xy]; exact ⟨1, rfl⟩⟩, rfl⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h0 := hall _ hmemK
      rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hne_xy, map_add, lem39Beta_unitSeq,
        lem39Beta_unitSeq, hSr x hxS, hSr y hyS] at h0
      cases hx' : halfOf t₁ x <;> cases hy' : halfOf t₁ y
      · exact absurd (hx'.trans hy'.symm) hxy_hf
      · simp only [hx', hy', Bool.false_eq_true, ↓reduceIte, zero_add] at h0; exact hunit_ne0 _ h0
      · simp only [hx', hy', Bool.false_eq_true, ↓reduceIte, add_zero] at h0; exact hunit_ne0 _ h0
      · exact absurd (hx'.trans hy'.symm) hxy_hf
    rw [ite_eq_right hnot_all] at hmul; rw [ite_eq_right hh1]; exact hmul

/-- Shape-`(3, 1)` subgroup evaluation (handles both `(3, 1)` and `(1, 3)` symmetrically). -/
private lemma goodCosetCard_lem39_shape31 {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {A : Finset (Fin (2 ^ k))} (hA : A.card = 4)
    {r_h r_s : Fin (2 ^ t₁)}
    (him2 : A.image (classOf k t₁) = {r_h, r_s})
    (hfh : (A.filter fun a ↦ classOf k t₁ a = r_h).card = 3)
    (hfs : (A.filter fun a ↦ classOf k t₁ a = r_s).card = 1) :
    goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      if ((A.filter fun a ↦ classOf k t₁ a = r_h).image (halfOf t₁)).card = 1 then 4 else 8 := by
  classical
  rcases halfFiber_four_subgroup hA with ⟨_, _, hGeq⟩
  set Fh := A.filter fun a ↦ classOf k t₁ a = r_h
  have hK_eq : ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁ v = 0) =
      (Fh.powerset.filter fun B ↦ Even B.card).image indicatorSeq := by
    ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hvK
      rcases hvK with ⟨hvG, hα0⟩
      rw [hGeq] at hvG
      rcases Finset.mem_image.mp hvG with ⟨B, hBA, rfl⟩
      rw [Finset.mem_powerset] at hBA
      have hev := (lem39Alpha_indicatorSeq_eq_zero_iff ht₁ B).mp hα0
      have hsubFh : B ⊆ Fh := by
        intro i hi; refine Finset.mem_filter.mpr ⟨hBA hi, ?_⟩
        have hcl : classOf k t₁ i ∈ ({r_h, r_s} : Finset _) :=
          him2 ▸ Finset.mem_image_of_mem _ (hBA hi)
        rcases Finset.mem_insert.mp hcl with h1 | h2
        · exact h1
        · exfalso
          have h2' := Finset.mem_singleton.mp h2
          have hle1 : (B.filter fun j ↦ classOf k t₁ j = r_s).card ≤ 1 :=
            (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
              ⟨hBA (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩).trans hfs.le
          have hge1 : 1 ≤ (B.filter fun j ↦ classOf k t₁ j = r_s).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h2'⟩⟩
          rcases hev r_s with ⟨m, hm⟩; omega
      have hevB : Even B.card := by
        have hfilt : B.filter (fun i ↦ classOf k t₁ i = r_h) = B :=
          Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_filter.mp (hsubFh hi)).2
        rw [← hfilt]; exact hev r_h
      exact ⟨B, ⟨hsubFh, hevB⟩, rfl⟩
    · rintro ⟨B, ⟨hBFh, hevB⟩, rfl⟩
      refine ⟨hGeq ▸ Finset.mem_image.mpr
        ⟨B, Finset.mem_powerset.mpr (hBFh.trans (Finset.filter_subset _ _)), rfl⟩, ?_⟩
      rw [lem39Alpha_indicatorSeq_eq_zero_iff]
      intro r
      by_cases hrr : r = r_h
      · subst hrr
        rwa [Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_filter.mp (hBFh hi)).2]
      · rw [Finset.filter_false_of_mem fun i hi heq ↦ hrr
          (heq.symm.trans (Finset.mem_filter.mp (hBFh hi)).2)]
        exact ⟨0, rfl⟩
  have hmul := goodCosetCard_lem39_even_powerset (S := Fh) ht₂ ht₁ hA (by omega) r_h
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hK_eq
  rw [card_even_subsets_of_card_three hfh] at hmul
  by_cases hh1 : (Fh.image (halfOf t₁)).card = 1
  · rw [ite_eq_left hh1] at hmul ⊢; omega
  · rw [ite_eq_right hh1] at hmul ⊢; omega

/-- Shape-`(2, 2)` subgroup evaluation: when `A` splits into two 2-element fibers `{a₁, b₁}` in
`r₁` and `{a₂, b₂}` in `r₂` (`r₁ ≠ r₂`). -/
private lemma goodCosetCard_lem39_shape22 {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {A : Finset (Fin (2 ^ k))} (hA : A.card = 4)
    {r₁ r₂ : Fin (2 ^ t₁)} (hr12 : r₁ ≠ r₂)
    (him2 : A.image (classOf k t₁) = {r₁, r₂})
    (hf1 : (A.filter fun a ↦ classOf k t₁ a = r₁).card = 2)
    (hf2 : (A.filter fun a ↦ classOf k t₁ a = r₂).card = 2) :
    goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      if ((A.filter fun a ↦ classOf k t₁ a = r₁).image (halfOf t₁)).card = 1 ∧
         ((A.filter fun a ↦ classOf k t₁ a = r₂).image (halfOf t₁)).card = 1 then 4
      else if ((A.filter fun a ↦ classOf k t₁ a = r₁).image (halfOf t₁)).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r₂).image (halfOf t₁)).card = 2 then
        if classOf t₁ t₂ r₁ ≠ classOf t₁ t₂ r₂ then 16
        else if halfOf t₂ r₁ = halfOf t₂ r₂ then 8 else 0
      else 8 := by
  classical
  rcases halfFiber_four_subgroup hA with ⟨hGadd, hGcard, hGeq⟩
  set G := halfFiber k 4 (indicatorSeq A)
  set α := lem39Alpha k t₁ ht₁
  set β := lem39Beta k t₁ t₂ ht₂ ht₁
  set F := lem39F k t₁ t₂ ht₂ ht₁
  set γ := lem39Gamma k t₁ t₂ ht₂ ht₁
  rcases Finset.card_eq_two.mp hf1 with ⟨a₁, b₁, hab₁, hF1⟩
  rcases Finset.card_eq_two.mp hf2 with ⟨a₂, b₂, hab₂, hF2⟩
  have hmem_F1 : ∀ x ∈ ({a₁, b₁} : Finset _), x ∈ A ∧ classOf k t₁ x = r₁ := fun x hx ↦
    Finset.mem_filter.mp (hF1 ▸ hx)
  have hmem_F2 : ∀ x ∈ ({a₂, b₂} : Finset _), x ∈ A ∧ classOf k t₁ x = r₂ := fun x hx ↦
    Finset.mem_filter.mp (hF2 ▸ hx)
  have ha1 : a₁ ∈ A ∧ classOf k t₁ a₁ = r₁ := hmem_F1 a₁ (Finset.mem_insert_self _ _)
  have hb1 : b₁ ∈ A ∧ classOf k t₁ b₁ = r₁ :=
    hmem_F1 b₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha2 : a₂ ∈ A ∧ classOf k t₁ a₂ = r₂ := hmem_F2 a₂ (Finset.mem_insert_self _ _)
  have hb2 : b₂ ∈ A ∧ classOf k t₁ b₂ = r₂ :=
    hmem_F2 b₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  set v₁ : Fin (2 ^ k) → ZMod 2 := indicatorSeq {a₁, b₁}
  set v₂ : Fin (2 ^ k) → ZMod 2 := indicatorSeq {a₂, b₂}
  have hdisj12 : Disjoint ({a₁, b₁} : Finset _) {a₂, b₂} := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hr12 ((hmem_F1 x hx1).2.symm.trans (hmem_F2 x hx2).2)
  have hA_eq : A = {a₁, b₁} ∪ {a₂, b₂} := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hxA
      have hcl : classOf k t₁ x ∈ ({r₁, r₂} : Finset _) := him2 ▸ Finset.mem_image_of_mem _ hxA
      rcases Finset.mem_insert.mp hcl with h1 | h2
      · exact Or.inl (hF1 ▸ Finset.mem_filter.mpr ⟨hxA, h1⟩)
      · exact Or.inr (hF2 ▸ Finset.mem_filter.mpr ⟨hxA, Finset.mem_singleton.mp h2⟩)
    · rintro (hx1 | hx2)
      · exact (hmem_F1 x hx1).1
      · exact (hmem_F2 x hx2).1
  have hv12_eq : v₁ + v₂ = indicatorSeq A := by
    rw [hA_eq, indicatorSeq_eq_sum_unitSeq, Finset.sum_union hdisj12, ← indicatorSeq_eq_sum_unitSeq,
      ← indicatorSeq_eq_sum_unitSeq]
  have hαv1 : α v₁ = 0 := by
    dsimp only [α, v₁]
    rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₁, map_add, lem39Alpha_unitSeq,
      lem39Alpha_unitSeq, ha1.2, hb1.2, add_self_zmod2]
  have hαv2 : α v₂ = 0 := by
    dsimp only [α, v₂]
    rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₂, map_add, lem39Alpha_unitSeq,
      lem39Alpha_unitSeq, ha2.2, hb2.2, add_self_zmod2]
  have hK_eq : (G.filter fun v ↦ α v = 0) = {0, v₁, v₂, v₁ + v₂} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvG, hα0⟩
      rw [hGeq] at hvG
      rcases Finset.mem_image.mp hvG with ⟨B, hBA, rfl⟩
      rw [Finset.mem_powerset] at hBA
      have hev := (lem39Alpha_indicatorSeq_eq_zero_iff ht₁ B).mp hα0
      have hB1_sub : B.filter (fun i ↦ classOf k t₁ i = r₁) ⊆ {a₁, b₁} := fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hiB, hci⟩
        exact hF1 ▸ Finset.mem_filter.mpr ⟨hBA hiB, hci⟩
      have hB2_sub : B.filter (fun i ↦ classOf k t₁ i = r₂) ⊆ {a₂, b₂} := fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hiB, hci⟩
        exact hF2 ▸ Finset.mem_filter.mpr ⟨hBA hiB, hci⟩
      have hB1_cases : B.filter (fun i ↦ classOf k t₁ i = r₁) = ∅ ∨
          B.filter (fun i ↦ classOf k t₁ i = r₁) = {a₁, b₁} := by
        have hle := (Finset.card_le_card hB1_sub).trans (Finset.card_pair hab₁).le
        rcases hev r₁ with ⟨m, hm⟩
        rcases (by omega : (B.filter fun i ↦ classOf k t₁ i = r₁).card = 0 ∨
            (B.filter fun i ↦ classOf k t₁ i = r₁).card = 2) with h0 | h2
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr (Finset.eq_of_subset_of_card_le hB1_sub (by rw [Finset.card_pair hab₁, h2]))
      have hB2_cases : B.filter (fun i ↦ classOf k t₁ i = r₂) = ∅ ∨
          B.filter (fun i ↦ classOf k t₁ i = r₂) = {a₂, b₂} := by
        have hle := (Finset.card_le_card hB2_sub).trans (Finset.card_pair hab₂).le
        rcases hev r₂ with ⟨m, hm⟩
        rcases (by omega : (B.filter fun i ↦ classOf k t₁ i = r₂).card = 0 ∨
            (B.filter fun i ↦ classOf k t₁ i = r₂).card = 2) with h0 | h2
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr (Finset.eq_of_subset_of_card_le hB2_sub (by rw [Finset.card_pair hab₂, h2]))
      have hB_union : B = (B.filter fun i ↦ classOf k t₁ i = r₁) ∪
          (B.filter fun i ↦ classOf k t₁ i = r₂) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hiB
          have hcl : classOf k t₁ i ∈ ({r₁, r₂} : Finset _) :=
            him2 ▸ Finset.mem_image_of_mem _ (hBA hiB)
          rcases Finset.mem_insert.mp hcl with h1 | h2
          · exact Or.inl ⟨hiB, h1⟩
          · exact Or.inr ⟨hiB, Finset.mem_singleton.mp h2⟩
        · rintro (⟨hiB, _⟩ | ⟨hiB, _⟩) <;> exact hiB
      rcases hB1_cases with h1 | h1 <;> rcases hB2_cases with h2 | h2
      · left; rw [hB_union, h1, h2, Finset.union_empty, indicatorSeq_eq_sum_unitSeq,
          Finset.sum_empty]
      · right; right; left; rw [hB_union, h1, h2, Finset.empty_union]
      · right; left; rw [hB_union, h1, h2, Finset.union_empty]
      · right; right; right; rw [hB_union, h1, h2, ← hA_eq, hv12_eq]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hGeq ▸ Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
          by rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_empty]⟩, map_zero _⟩
      · exact ⟨hGeq ▸ Finset.mem_image.mpr ⟨{a₁, b₁},
          Finset.mem_powerset.mpr (fun x hx ↦ (hmem_F1 x hx).1), rfl⟩, hαv1⟩
      · exact ⟨hGeq ▸ Finset.mem_image.mpr ⟨{a₂, b₂},
          Finset.mem_powerset.mpr (fun x hx ↦ (hmem_F2 x hx).1), rfl⟩, hαv2⟩
      · exact ⟨hGeq ▸ Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr (Finset.Subset.refl _),
          hv12_eq.symm⟩, by rw [map_add, hαv1, hαv2, add_zero]⟩
  have hv1_ne0 : v₁ ≠ 0 := fun h ↦ by
    have := congr_arg hammingNorm h
    rw [hammingNorm_indicatorSeq, Finset.card_pair hab₁, hammingNorm_zero] at this; omega
  have hv2_ne0 : v₂ ≠ 0 := fun h ↦ by
    have := congr_arg hammingNorm h
    rw [hammingNorm_indicatorSeq, Finset.card_pair hab₂, hammingNorm_zero] at this; omega
  have hv12_ne0 : v₁ + v₂ ≠ 0 := fun h ↦ by
    have := congr_arg hammingNorm h
    rw [hv12_eq, hammingNorm_indicatorSeq, hA, hammingNorm_zero] at this; omega
  have hv1_ne_v2 : v₁ ≠ v₂ := fun h ↦ hv12_ne0 (by rw [h, add_self_zmod2])
  have hv1_ne_v12 : v₁ ≠ v₁ + v₂ := fun h ↦ hv2_ne0 (by
    have := congr_arg (v₁ + ·) h
    rw [add_self_zmod2, ← add_assoc, add_self_zmod2, zero_add] at this
    exact this.symm)
  have hv2_ne_v12 : v₂ ≠ v₁ + v₂ := fun h ↦ hv1_ne0 (by
    have := congr_arg (· + v₂) h
    rw [add_self_zmod2, add_assoc, add_self_zmod2, add_zero] at this
    exact this.symm)
  have hunit_ne0 : ∀ q : Fin (2 ^ t₂), (unitSeq q : Fin (2 ^ t₂) → ZMod 2) ≠ 0 := fun q h ↦ by
    have := congr_fun h q; simp [unitSeq_apply] at this
  have hβ1_eval :
      (halfOf t₁ a₁ = halfOf t₁ b₁ → β v₁ = 0 ∧ γ v₁ = 0) ∧
      (halfOf t₁ a₁ ≠ halfOf t₁ b₁ →
        β v₁ = unitSeq (classOf t₁ t₂ r₁) ∧ γ v₁ = if halfOf t₂ r₁ then 1 else 0) := by
    have hβ1 : β v₁ = (if halfOf t₁ a₁ then unitSeq (classOf t₁ t₂ r₁) else 0) +
        (if halfOf t₁ b₁ then unitSeq (classOf t₁ t₂ r₁) else 0) := by
      dsimp only [β, v₁]
      rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₁, map_add, lem39Beta_unitSeq,
        lem39Beta_unitSeq, ha1.2, hb1.2]
    have hγ1 : γ v₁ = (if halfOf t₁ a₁ && halfOf t₂ r₁ then 1 else 0) +
        (if halfOf t₁ b₁ && halfOf t₂ r₁ then 1 else 0) := by
      dsimp only [γ, v₁]
      rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₁, map_add, lem39Gamma_unitSeq,
        lem39Gamma_unitSeq, ha1.2, hb1.2]
    constructor
    · intro heq; rw [hβ1, hγ1, heq, add_self_zmod2, CharTwo.add_self_eq_zero]; exact ⟨rfl, rfl⟩
    · intro hne
      rw [hβ1, hγ1]
      cases ha' : halfOf t₁ a₁ <;> cases hb' : halfOf t₁ b₁
      · exact absurd (ha'.trans hb'.symm) hne
      · simp
      · simp
      · exact absurd (ha'.trans hb'.symm) hne
  have hβ2_eval :
      (halfOf t₁ a₂ = halfOf t₁ b₂ → β v₂ = 0 ∧ γ v₂ = 0) ∧
      (halfOf t₁ a₂ ≠ halfOf t₁ b₂ →
        β v₂ = unitSeq (classOf t₁ t₂ r₂) ∧ γ v₂ = if halfOf t₂ r₂ then 1 else 0) := by
    have hβ2 : β v₂ = (if halfOf t₁ a₂ then unitSeq (classOf t₁ t₂ r₂) else 0) +
        (if halfOf t₁ b₂ then unitSeq (classOf t₁ t₂ r₂) else 0) := by
      dsimp only [β, v₂]
      rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₂, map_add, lem39Beta_unitSeq,
        lem39Beta_unitSeq, ha2.2, hb2.2]
    have hγ2 : γ v₂ = (if halfOf t₁ a₂ && halfOf t₂ r₂ then 1 else 0) +
        (if halfOf t₁ b₂ && halfOf t₂ r₂ then 1 else 0) := by
      dsimp only [γ, v₂]
      rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab₂, map_add, lem39Gamma_unitSeq,
        lem39Gamma_unitSeq, ha2.2, hb2.2]
    constructor
    · intro heq; rw [hβ2, hγ2, heq, add_self_zmod2, CharTwo.add_self_eq_zero]; exact ⟨rfl, rfl⟩
    · intro hne
      rw [hβ2, hγ2]
      cases ha' : halfOf t₁ a₂ <;> cases hb' : halfOf t₁ b₂
      · exact absurd (ha'.trans hb'.symm) hne
      · simp
      · simp
      · exact absurd (ha'.trans hb'.symm) hne
  rw [goodCosetCard_congr_lem39 ht₂ ht₁, goodCosetCard_subgroup G hGadd add_self_zmod2 F γ]
  have hkerF_eq : (G.filter fun v ↦ F v = 0) =
      ({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0 := by
    rw [← hK_eq]; ext v; simp only [Finset.mem_filter, F, lem39F_apply, Prod.mk_eq_zero]; tauto
  have hbad_iff : (∃ v ∈ G, F v = 0 ∧ γ v = 1) ↔
      ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
    constructor
    · rintro ⟨v, hvG, hFv, hγv⟩
      rw [lem39F_apply, Prod.mk_eq_zero] at hFv
      have hvK : v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _) :=
        hK_eq ▸ Finset.mem_filter.mpr ⟨hvG, hFv.1⟩
      exact ⟨v, hvK, hFv.2, hγv⟩
    · rintro ⟨v, hvK, hβv, hγv⟩
      rcases Finset.mem_filter.mp (hK_eq.symm ▸ hvK) with ⟨hvG, hαv⟩
      exact ⟨v, hvG, by rw [lem39F_apply, Prod.mk_eq_zero]; exact ⟨hαv, hβv⟩, hγv⟩
  have hG_lag := card_image_mul_card_ker_subgroup G hGadd add_self_zmod2 F
  rw [hkerF_eq, hGcard] at hG_lag
  rw [hF1, hF2]
  by_cases h1 : halfOf t₁ a₁ = halfOf t₁ b₁ <;> by_cases h2 : halfOf t₁ a₂ = halfOf t₁ b₂
  · -- Both same half → 4.
    have him_h1 : (({a₁, b₁} : Finset _).image (halfOf t₁)).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton, h1,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    have him_h2 : (({a₂, b₂} : Finset _).image (halfOf t₁)).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton, h2,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    rcases hβ1_eval.1 h1 with ⟨hβ1, hγ1⟩
    rcases hβ2_eval.1 h2 with ⟨hβ2, hγ2⟩
    have hno : ¬ ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
      rintro ⟨v, hv, _, hγv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [map_zero, map_add, hγ1, hγ2] at hγv
    have hker4 : (({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0).card = 4 := by
      rw [Finset.filter_true_of_mem (fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [map_zero, map_add, hβ1, hβ2])]
      rw [Finset.card_insert_of_notMem (by simp [hv1_ne0.symm, hv2_ne0.symm, hv12_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [hv1_ne_v2, hv1_ne_v12]),
        Finset.card_pair hv2_ne_v12]
    rw [ite_eq_right (fun h ↦ hno (hbad_iff.mp h)), him_h1, him_h2]
    simp only [and_self, ↓reduceIte]
    rw [hker4] at hG_lag; omega
  · -- First same, second opp → 8.
    have him_h1 : (({a₁, b₁} : Finset _).image (halfOf t₁)).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton, h1,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    have him_h2 : (({a₂, b₂} : Finset _).image (halfOf t₁)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h2]
    rcases hβ1_eval.1 h1 with ⟨hβ1, hγ1⟩
    rcases hβ2_eval.2 h2 with ⟨hβ2, _⟩
    have hno : ¬ ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
      rintro ⟨v, hv, hβv, hγv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp [map_zero] at hγv
      · simp [hγ1] at hγv
      · rw [hβ2] at hβv; exact hunit_ne0 _ hβv
      · rw [map_add, hβ1, hβ2, zero_add] at hβv; exact hunit_ne0 _ hβv
    have hker2 : (({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0) = {0, v₁} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hβv⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (hβ2 ▸ hβv) (hunit_ne0 _)
        · rw [map_add, hβ1, hβ2, zero_add] at hβv; exact absurd hβv (hunit_ne0 _)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, map_zero _⟩
        · exact ⟨Or.inr (Or.inl rfl), hβ1⟩
    rw [ite_eq_right (fun h ↦ hno (hbad_iff.mp h)), him_h1, him_h2]
    simp only [show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide, and_false, false_and,
      ↓reduceIte]
    rw [hker2, Finset.card_pair hv1_ne0.symm] at hG_lag; omega
  · -- First opp, second same → 8.
    have him_h1 : (({a₁, b₁} : Finset _).image (halfOf t₁)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h1]
    have him_h2 : (({a₂, b₂} : Finset _).image (halfOf t₁)).card = 1 := by
      rw [Finset.image_insert, Finset.image_singleton, h2,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    rcases hβ1_eval.2 h1 with ⟨hβ1, _⟩
    rcases hβ2_eval.1 h2 with ⟨hβ2, hγ2⟩
    have hno : ¬ ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
      rintro ⟨v, hv, hβv, hγv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp [map_zero] at hγv
      · rw [hβ1] at hβv; exact hunit_ne0 _ hβv
      · simp [hγ2] at hγv
      · rw [map_add, hβ1, hβ2, add_zero] at hβv; exact hunit_ne0 _ hβv
    have hker2 : (({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0) = {0, v₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hβv⟩
        · exact Or.inl rfl
        · exact absurd (hβ1 ▸ hβv) (hunit_ne0 _)
        · exact Or.inr rfl
        · rw [map_add, hβ1, hβ2, add_zero] at hβv; exact absurd hβv (hunit_ne0 _)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, map_zero _⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ2⟩
    rw [ite_eq_right (fun h ↦ hno (hbad_iff.mp h)), him_h1, him_h2]
    simp only [show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide, and_false, false_and,
      ↓reduceIte]
    rw [hker2, Finset.card_pair hv2_ne0.symm] at hG_lag; omega
  · -- Both opp → 16 / 8 / 0 depending on `(q₁, q₂, b₁, b₂)`.
    have him_h1 : (({a₁, b₁} : Finset _).image (halfOf t₁)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h1]
    have him_h2 : (({a₂, b₂} : Finset _).image (halfOf t₁)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h2]
    rcases hβ1_eval.2 h1 with ⟨hβ1, hγ1⟩
    rcases hβ2_eval.2 h2 with ⟨hβ2, hγ2⟩
    rw [him_h1, him_h2]
    simp only [show (2 : ℕ) ≠ 1 by decide, and_self, ↓reduceIte]
    by_cases hq : classOf t₁ t₂ r₁ = classOf t₁ t₂ r₂
    · rw [ite_eq_right (not_not.mpr hq)]
      by_cases hb : halfOf t₂ r₁ = halfOf t₂ r₂
      · have hno : ¬ ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
          rintro ⟨v, hv, hβv, hγv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · simp [map_zero] at hγv
          · rw [hβ1] at hβv; exact hunit_ne0 _ hβv
          · rw [hβ2] at hβv; exact hunit_ne0 _ hβv
          · rw [map_add, hγ1, hγ2, hb, CharTwo.add_self_eq_zero] at hγv; exact zero_ne_one hγv
        have hker2 : (({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0) =
            {0, v₁ + v₂} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hβv⟩
            · exact Or.inl rfl
            · exact absurd (hβ1 ▸ hβv) (hunit_ne0 _)
            · exact absurd (hβ2 ▸ hβv) (hunit_ne0 _)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, map_zero _⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [map_add, hβ1, hβ2, hq, add_self_zmod2]⟩
        rw [ite_eq_right (fun h ↦ hno (hbad_iff.mp h)), ite_eq_left hb]
        rw [hker2, Finset.card_pair hv12_ne0.symm] at hG_lag; omega
      · have hex : ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
          refine ⟨v₁ + v₂, by simp, by rw [map_add, hβ1, hβ2, hq, add_self_zmod2], ?_⟩
          rw [map_add, hγ1, hγ2]
          cases hb1' : halfOf t₂ r₁ <;> cases hb2' : halfOf t₂ r₂
          · exact absurd (hb1'.trans hb2'.symm) hb
          · simp
          · simp
          · exact absurd (hb1'.trans hb2'.symm) hb
        rw [ite_eq_left (hbad_iff.mpr hex), ite_eq_right hb]
    · have hβ12_ne0 : β (v₁ + v₂) ≠ 0 := by
        rw [map_add, hβ1, hβ2]; intro h
        have := congr_fun h (classOf t₁ t₂ r₁)
        simp [Pi.add_apply, unitSeq_apply, hq] at this
      have hno : ¬ ∃ v ∈ ({0, v₁, v₂, v₁ + v₂} : Finset _), β v = 0 ∧ γ v = 1 := by
        rintro ⟨v, hv, hβv, hγv⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · simp [map_zero] at hγv
        · rw [hβ1] at hβv; exact hunit_ne0 _ hβv
        · rw [hβ2] at hβv; exact hunit_ne0 _ hβv
        · exact hβ12_ne0 hβv
      have hker1 : (({0, v₁, v₂, v₁ + v₂} : Finset _).filter fun v ↦ β v = 0) = {0} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hβv⟩
          · rfl
          · exact absurd (hβ1 ▸ hβv) (hunit_ne0 _)
          · exact absurd (hβ2 ▸ hβv) (hunit_ne0 _)
          · exact absurd hβv hβ12_ne0
        · rintro rfl; exact ⟨Or.inl rfl, map_zero _⟩
      rw [ite_eq_right (fun h ↦ hno (hbad_iff.mp h)), ite_eq_left hq]
      rw [hker1, Finset.card_singleton] at hG_lag; omega

/-! ### Exact evaluation of the `W(w) = 4` fiber sum -/

private lemma card_classFiber_powersetCard_same_half_39 {k t m : ℕ} (ht : t + 1 ≤ k) (hm : 1 ≤ m)
    (r : Fin (2 ^ t)) :
    (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1).card =
      2 * (2 ^ (k - t - 1)).choose m := by
  classical
  have hbi : (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1) =
      (halfClassFiber k t r false).powersetCard m ∪ (halfClassFiber k t r true).powersetCard m := by
    ext B; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hBm⟩, h1⟩
      rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
      cases b
      · left; exact ⟨fun a ha ↦ mem_halfClassFiber.mpr
          ⟨mem_classFiber.mp (hsub ha),
            Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hBm⟩
      · right; exact ⟨fun a ha ↦ mem_halfClassFiber.mpr
          ⟨mem_classFiber.mp (hsub ha),
            Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hBm⟩
    · rintro (⟨hsub, hBm⟩ | ⟨hsub, hBm⟩)
      · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hBm⟩,
          Finset.card_eq_one.mpr ⟨false, ?_⟩⟩
        ext b; simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, hb⟩ ↦ hb ▸ (mem_halfClassFiber.mp (hsub ha)).2,
          fun hb ↦ by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, hb ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
      · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hBm⟩,
          Finset.card_eq_one.mpr ⟨true, ?_⟩⟩
        ext b; simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, hb⟩ ↦ hb ▸ (mem_halfClassFiber.mp (hsub ha)).2,
          fun hb ↦ by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, hb ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
  have hdisj : Disjoint ((halfClassFiber k t r false).powersetCard m)
      ((halfClassFiber k t r true).powersetCard m) := by
    rw [Finset.disjoint_left]; intro B h1 h2
    rcases Finset.mem_powersetCard.mp h1 with ⟨hs1, hBm⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hs2, _⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact Bool.false_ne_true
      ((mem_halfClassFiber.mp (hs1 ha)).2.symm.trans (mem_halfClassFiber.mp (hs2 ha)).2)
  rw [hbi, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
    card_halfClassFiber ht, card_halfClassFiber ht]
  ring

private lemma card_classFiber_powersetCard_split_half_39 {k t m : ℕ} (ht : t + 1 ≤ k) (hm : 2 ≤ m)
    (r : Fin (2 ^ t)) :
    (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 2).card =
      (2 ^ (k - t)).choose m - 2 * (2 ^ (k - t - 1)).choose m := by
  classical
  have ht' : t ≤ k := by omega
  have hpart : (classFiber k t r).powersetCard m =
      (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1) ∪
      (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 2) := by
    ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · intro hB
      have hpos : 1 ≤ (B.image (halfOf t)).card := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact Finset.card_pos.mpr ⟨halfOf t a, Finset.mem_image_of_mem _ ha⟩
      have hle2 : (B.image (halfOf t)).card ≤ 2 :=
        (Finset.card_le_univ _).trans (by simp [Fintype.card_bool])
      rcases (by omega : (B.image (halfOf t)).card = 1 ∨ (B.image (halfOf t)).card = 2) with
        h | h
      · exact Or.inl ⟨hB, h⟩
      · exact Or.inr ⟨hB, h⟩
    · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
  have hdisj : Disjoint
      (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1)
      (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 2) := by
    rw [Finset.disjoint_left]; intro B h1 h2
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; omega
  have htot : ((classFiber k t r).powersetCard m).card = (2 ^ (k - t)).choose m := by
    rw [Finset.card_powersetCard, card_classFiber ht']
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    card_classFiber_powersetCard_same_half_39 ht (by omega) r] at htot
  omega

private def lem39G22 (t₁ t₂ : ℕ) (P : Finset (Fin (2 ^ t₁))) : ℕ :=
  if (P.image (classOf t₁ t₂)).card = 2 then 16
  else if (P.image (halfOf t₂)).card = 1 then 8 else 0

/-- Sum of `goodCosetCard` over the entire `weightShell k 4` fiber at `d = 2^t₁ + 2^t₂`. -/
theorem sum_goodCosetCard_lem39_four {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ + 2 ≤ k) :
    let K₁ : ℕ := 2 ^ t₁
    let K₂ : ℕ := 2 ^ t₂
    let Q : ℕ := 2 ^ (t₁ - t₂)
    let Qh : ℕ := 2 ^ (t₁ - t₂ - 1)
    let S : ℕ := 2 ^ (k - t₁)
    let H : ℕ := 2 ^ (k - t₁ - 1)
    ∑ w ∈ weightShell k 4,
        goodCosetCard (halfFiber k 4 w) (polyMod (2 ^ t₁ + 2 ^ t₂))
          (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      16 * K₁.choose 4 * S ^ 4 +
      (8 * (2 * K₁ * H.choose 2) + 16 * (K₁ * H ^ 2)) * (K₁ - 1).choose 2 * S ^ 2 +
      (4 * K₁.choose 2 * (2 * H.choose 2) ^ 2 +
        8 * K₁.choose 2 * (2 * (2 * H.choose 2) * H ^ 2) +
        16 * K₂.choose 2 * Q ^ 2 * H ^ 4 +
        8 * (2 * K₂ * Qh.choose 2) * H ^ 4) +
      (4 * (2 * K₁ * H.choose 3) + 8 * (2 * K₁ * H.choose 2 * H)) * (K₁ - 1) * S +
      (2 * (2 * K₁ * H.choose 4) + 4 * K₁ * (S.choose 4 - 2 * H.choose 4)) := by
  classical
  dsimp only
  have ht₁' : t₁ ≤ k := by omega
  have ht₁1 : t₁ + 1 ≤ k := by omega
  have ht₂1 : t₂ + 1 ≤ t₁ := by omega
  set H : ℕ := 2 ^ (k - t₁ - 1)
  have hS_eq : 2 ^ (k - t₁) = 2 * H := by
    conv_lhs => rw [show k - t₁ = (k - t₁ - 1) + 1 by omega, pow_succ']
  rw [sum_weightShell_eq_sum_powersetCard]
  have hpt : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4,
      goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
          (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
        (if (A.image (classOf k t₁)).card = 4 then 16 else 0) +
        (if (A.image (classOf k t₁)).card = 3 ∧ ∃ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 then 8 else 0) +
        (if (A.image (classOf k t₁)).card = 3 ∧ ∃ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 then 16 else 0) +
        (if (A.image (classOf k t₁)).card = 2 ∧ ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 then 4 else 0) +
        (if (A.image (classOf k t₁)).card = 2 ∧
            (∀ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card = 2) ∧
            (∃ r₁ ∈ A.image (classOf k t₁), ∃ r₂ ∈ A.image (classOf k t₁), r₁ ≠ r₂ ∧
              ((A.filter fun a ↦ classOf k t₁ a = r₁).image (halfOf t₁)).card = 1 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r₂).image (halfOf t₁)).card = 2) then 8 else 0) +
        (if (A.image (classOf k t₁)).card = 2 ∧ ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 then
            lem39G22 t₁ t₂ (A.image (classOf k t₁)) else 0) +
        (if (A.image (classOf k t₁)).card = 2 ∧ ∃ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 then 4 else 0) +
        (if (A.image (classOf k t₁)).card = 2 ∧ ∃ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 then 8 else 0) +
        (if (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 1 then 2 else 0) +
        (if (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 2 then 4 else 0) := by
    intro A hA
    have hA4 : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
    have hpos : 1 ≤ (A.image (classOf k t₁)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t₁ a, Finset.mem_image_of_mem _ ha⟩
    have hle4 : (A.image (classOf k t₁)).card ≤ 4 :=
      (Finset.card_image_le (f := classOf k t₁)).trans hA4.le
    have hsum_fib : ∑ r ∈ A.image (classOf k t₁),
        (A.filter fun a ↦ classOf k t₁ a = r).card = 4 := by
      rw [← hA4]; conv_rhs => rw [show A = (A.image (classOf k t₁)).biUnion
        (fun r ↦ A.filter fun a ↦ classOf k t₁ a = r) by
          ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ha ↦ ⟨classOf k t₁ a, Finset.mem_image_of_mem _ ha, ha, rfl⟩,
            fun ⟨_, _, ha, _⟩ ↦ ha⟩]
      rw [Finset.card_biUnion]
      intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib_pos : ∀ r ∈ A.image (classOf k t₁), 1 ≤ (A.filter fun a ↦ classOf k t₁ a = r).card :=
      fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    rcases halfFiber_four_subgroup hA4 with ⟨_, _, hGeq⟩
    set G := halfFiber k 4 (indicatorSeq A)
    set K := G.filter fun v ↦ lem39Alpha k t₁ ht₁' v = 0
    have hK_mem_even : ∀ v ∈ K, seqSupport v ⊆ A ∧
        ∀ r : Fin (2 ^ t₁), Even ((seqSupport v).filter fun i ↦ classOf k t₁ i = r).card := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvG, hα0⟩
      rw [hGeq] at hvG
      rcases Finset.mem_image.mp hvG with ⟨B, hBA, rfl⟩
      rw [Finset.mem_powerset] at hBA
      rw [seqSupport_indicatorSeq]
      exact ⟨hBA, (lem39Alpha_indicatorSeq_eq_zero_iff ht₁' B).mp hα0⟩
    have hhalf_12 : ∀ S : Finset (Fin (2 ^ k)), 1 ≤ S.card →
        (S.image (halfOf t₁)).card = 1 ∨ (S.image (halfOf t₁)).card = 2 := fun S hS ↦ by
      have h1 : 1 ≤ (S.image (halfOf t₁)).card := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hS
        exact Finset.card_pos.mpr ⟨halfOf t₁ x, Finset.mem_image_of_mem _ hx⟩
      have h2 : (S.image (halfOf t₁)).card ≤ 2 :=
        (Finset.card_le_univ _).trans (by simp [Fintype.card_bool])
      omega
    rcases (by omega : (A.image (classOf k t₁)).card = 4 ∨ (A.image (classOf k t₁)).card = 3 ∨
        (A.image (classOf k t₁)).card = 2 ∨ (A.image (classOf k t₁)).card = 1) with
      hc4 | hc3 | hc2 | hc1
    · -- Shape `(1, 1, 1, 1)` → 16.
      have hfib1 : ∀ r ∈ A.image (classOf k t₁),
          (A.filter fun a ↦ classOf k t₁ a = r).card = 1 := by
        have hsum1 : ∑ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card =
            ∑ _r ∈ A.image (classOf k t₁), 1 := by rw [hsum_fib, Finset.sum_const, hc4]; rfl
        intro r hr; by_contra hne
        have hgt : 1 < (A.filter fun a ↦ classOf k t₁ a = r).card := by
          have := hfib_pos r hr; omega
        have := Finset.sum_lt_sum hfib_pos ⟨r, hr, hgt⟩; omega
      have hK_eq : K = {0} := by
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hvK
          rcases hK_mem_even v hvK with ⟨hsubA, hev⟩
          by_contra hnz
          have hpos_v : 0 < (seqSupport v).card := by
            rw [card_seqSupport_eq_hammingNorm]
            exact Nat.pos_of_ne_zero (fun h0 ↦ hnz (hammingNorm_eq_zero.mp h0))
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_v
          have hle1 : ((seqSupport v).filter fun j ↦ classOf k t₁ j = classOf k t₁ i).card ≤ 1 :=
            (Finset.card_le_card (fun j hj ↦ Finset.mem_filter.mpr
              ⟨hsubA (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)).trans
              (hfib1 _ (Finset.mem_image_of_mem _ (hsubA hi))).le
          have hge1 : 1 ≤ ((seqSupport v).filter fun j ↦ classOf k t₁ j = classOf k t₁ i).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
          rcases hev (classOf k t₁ i) with ⟨m, hm⟩; omega
        · rintro rfl
          exact Finset.mem_filter.mpr ⟨hGeq ▸ Finset.mem_image.mpr
            ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _),
              by rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_empty]⟩, map_zero _⟩
      have hmul := goodCosetCard_lem39_single_class_ker ht₂ ht₁' hA4 ⟨0, by positivity⟩
        (fun v hv i hi ↦ by
          change v ∈ K at hv; rw [hK_eq] at hv
          have hv0 : v = 0 := Finset.mem_singleton.mp hv
          rw [hv0, seqSupport_zero_eq] at hi; exact absurd hi (Finset.notMem_empty _))
      have hall0 : ∀ v ∈ K, lem39Beta k t₁ t₂ ht₂ ht₁' v = 0 := fun v hv ↦ by
        rw [hK_eq] at hv; rw [Finset.mem_singleton.mp hv, map_zero]
      change goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂)) (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) * K.card =
        if ∀ v ∈ K, lem39Beta k t₁ t₂ ht₂ ht₁' v = 0 then 16 else 32 at hmul
      rw [ite_eq_left hall0, hK_eq, Finset.card_singleton, mul_one] at hmul
      rw [hmul, hc4]; simp
    · -- Shape `(2, 1, 1)` → 8 (same half) or 16 (opp half).
      have hex2 : ∃ r₀ ∈ A.image (classOf k t₁),
          (A.filter fun a ↦ classOf k t₁ a = r₀).card = 2 := by
        by_contra hno; push Not at hno
        have hle1 : ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 1 := by
          intro r hr
          have hge1 := hfib_pos r hr
          have hle2 : (A.filter fun a ↦ classOf k t₁ a = r).card ≤ 2 := by
            have hrest : ∑ r' ∈ (A.image (classOf k t₁)).erase r,
                (A.filter fun a ↦ classOf k t₁ a = r').card ≥ 2 := by
              have hcard_er : ((A.image (classOf k t₁)).erase r).card = 2 := by
                rw [Finset.card_erase_of_mem hr, hc3]
              calc
                2 = ∑ _r' ∈ (A.image (classOf k t₁)).erase r, 1 := by
                  rw [Finset.sum_const, hcard_er]; rfl
                _ ≤ _ := Finset.sum_le_sum fun r' hr' ↦ hfib_pos r' (Finset.mem_of_mem_erase hr')
            have := Finset.add_sum_erase (A.image (classOf k t₁))
              (fun r' ↦ (A.filter fun a ↦ classOf k t₁ a = r').card) hr
            omega
          have hne2 := hno r hr; omega
        have hsum3 : ∑ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 3 := by
          rw [Finset.sum_congr rfl hle1, Finset.sum_const, hc3]; rfl
        omega
      rcases hex2 with ⟨r₀, hr₀, hF₀_card⟩
      have huniq : ∀ r ∈ A.image (classOf k t₁), r ≠ r₀ →
          (A.filter fun a ↦ classOf k t₁ a = r).card = 1 := by
        have hsum_er : ∑ r ∈ (A.image (classOf k t₁)).erase r₀,
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 := by
          have := Finset.add_sum_erase (A.image (classOf k t₁))
            (fun r ↦ (A.filter fun a ↦ classOf k t₁ a = r).card) hr₀
          omega
        have hcard_er : ((A.image (classOf k t₁)).erase r₀).card = 2 := by
          rw [Finset.card_erase_of_mem hr₀, hc3]
        intro r hr hne
        have hr_er : r ∈ (A.image (classOf k t₁)).erase r₀ := Finset.mem_erase.mpr ⟨hne, hr⟩
        by_contra hne1
        have hgt : 1 < (A.filter fun a ↦ classOf k t₁ a = r).card := by
          have := hfib_pos r hr; omega
        have hst := Finset.sum_lt_sum (fun r' hr' ↦ hfib_pos r' (Finset.mem_of_mem_erase hr'))
          ⟨r, hr_er, hgt⟩
        rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_one] at hst; omega
      set F₀ := A.filter fun a ↦ classOf k t₁ a = r₀
      have hK_eq : ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁' v = 0) =
          (F₀.powerset.filter fun B ↦ Even B.card).image indicatorSeq := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hvK
          rcases hK_mem_even v (Finset.mem_filter.mpr hvK) with ⟨hsubA, hev⟩
          have hsubF₀ : seqSupport v ⊆ F₀ := by
            intro i hi
            refine Finset.mem_filter.mpr ⟨hsubA hi, ?_⟩
            by_contra hne
            have hle1 : ((seqSupport v).filter fun j ↦ classOf k t₁ j = classOf k t₁ i).card ≤
                1 :=
              (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
                ⟨hsubA (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩).trans
                (huniq _ (Finset.mem_image_of_mem _ (hsubA hi)) hne).le
            have hge1 : 1 ≤ ((seqSupport v).filter fun j ↦ classOf k t₁ j = classOf k t₁ i).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
            rcases hev (classOf k t₁ i) with ⟨m, hm⟩; omega
          have hev_all : Even (seqSupport v).card := by
            have hfilt : (seqSupport v).filter (fun i ↦ classOf k t₁ i = r₀) = seqSupport v :=
              Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_filter.mp (hsubF₀ hi)).2
            rw [← hfilt]; exact hev r₀
          exact ⟨seqSupport v, ⟨hsubF₀, hev_all⟩, indicatorSeq_seqSupport v⟩
        · rintro ⟨B, ⟨hBF₀, hevB⟩, rfl⟩
          refine ⟨(by
            change indicatorSeq B ∈ G; rw [hGeq]
            exact Finset.mem_image.mpr
              ⟨B, Finset.mem_powerset.mpr (hBF₀.trans (Finset.filter_subset _ _)), rfl⟩), ?_⟩
          rw [lem39Alpha_indicatorSeq_eq_zero_iff]
          intro r
          by_cases hrr₀ : r = r₀
          · subst hrr₀
            rwa [Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_filter.mp (hBF₀ hi)).2]
          · rw [Finset.filter_false_of_mem fun i hi heq ↦ hrr₀
              (heq.symm.trans (Finset.mem_filter.mp (hBF₀ hi)).2)]
            exact ⟨0, rfl⟩
      have hcard_ev2 : (F₀.powerset.filter fun B ↦ Even B.card).card = 2 := by
        have hEq : F₀.powerset.filter (fun B ↦ Even B.card) = {∅, F₀} := by
          ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hsub, hev⟩
            have hle : B.card ≤ 2 := (Finset.card_le_card hsub).trans hF₀_card.le
            rcases hev with ⟨m, hm⟩
            rcases (by omega : B.card = 0 ∨ B.card = 2) with h0 | h2
            · exact Or.inl (Finset.card_eq_zero.mp h0)
            · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by omega))
          · rintro (rfl | rfl)
            · exact ⟨Finset.empty_subset _, ⟨0, rfl⟩⟩
            · exact ⟨Finset.Subset.refl _, ⟨1, hF₀_card⟩⟩
        rw [hEq, Finset.card_pair (fun h ↦ by rw [← h] at hF₀_card; simp at hF₀_card)]
      have hmul := goodCosetCard_lem39_even_powerset (S := F₀) ht₂ ht₁' hA4 (by omega) r₀
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) hK_eq
      rw [hcard_ev2] at hmul
      change goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) * 2 = _ at hmul
      rcases hhalf_12 F₀ (by omega) with hh1 | hh2
      · rw [ite_eq_left hh1] at hmul
        have hgood8 : goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
            (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) = 8 := by omega
        have hex1 : ∃ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 :=
          ⟨r₀, hr₀, hF₀_card, hh1⟩
        have hno2 : ¬ ∃ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := by
          rintro ⟨r, hr, hc2', hh2'⟩
          by_cases hrr₀ : r = r₀
          · subst hrr₀; exact absurd (hh1.symm.trans hh2') (by decide)
          · have := huniq r hr hrr₀; omega
        rw [hgood8, hc3]
        simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (3 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_left hex1, ite_eq_right hno2]
      · rw [ite_eq_right (show (F₀.image (halfOf t₁)).card ≠ 1 by omega)] at hmul
        have hgood16 : goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
            (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) = 16 := by omega
        have hex2' : ∃ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 :=
          ⟨r₀, hr₀, hF₀_card, hh2⟩
        have hno1 : ¬ ∃ r ∈ A.image (classOf k t₁), (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := by
          rintro ⟨r, hr, hc2', hh1'⟩
          by_cases hrr₀ : r = r₀
          · subst hrr₀; exact absurd (hh2.symm.trans hh1') (by decide)
          · have := huniq r hr hrr₀; omega
        rw [hgood16, hc3]
        simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (3 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_right hno1, ite_eq_left hex2']
    · -- Two classes `{r₁, r₂}`: either Shape `(2, 2)` or Shape `(3, 1)` / `(1, 3)`.
      rcases Finset.card_eq_two.mp hc2 with ⟨r₁, r₂, hr12, him2⟩
      have hsum2 : (A.filter fun a ↦ classOf k t₁ a = r₁).card +
          (A.filter fun a ↦ classOf k t₁ a = r₂).card = 4 := by
        rw [him2, Finset.sum_pair hr12] at hsum_fib; exact hsum_fib
      have hp1 := hfib_pos r₁ (him2 ▸ Finset.mem_insert_self _ _)
      have hp2 := hfib_pos r₂ (him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hf1 : (A.filter fun a ↦ classOf k t₁ a = r₁).card = 2
      · -- Shape `(2, 2)`.
        have hf2 : (A.filter fun a ↦ classOf k t₁ a = r₂).card = 2 := by omega
        rw [goodCosetCard_lem39_shape22 ht₂ ht₁' hA4 hr12 him2 hf1 hf2, hc2]
        simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
          show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        have hno3 : ∀ c : ℕ, ¬ ∃ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
            ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = c := fun c h ↦ by
          rcases h with ⟨r, hr, hc3', _⟩
          rw [him2] at hr
          rcases Finset.mem_insert.mp hr with rfl | h2
          · omega
          · rw [Finset.mem_singleton.mp h2] at hc3'; omega
        rw [ite_eq_right (hno3 1), ite_eq_right (hno3 2), add_zero, add_zero]
        have hall2 : ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 := fun r hr ↦ by
          rw [him2] at hr
          rcases Finset.mem_insert.mp hr with rfl | h2
          · exact hf1
          · rw [Finset.mem_singleton.mp h2]; exact hf2
        rcases hhalf_12 _ (by omega : 1 ≤ (A.filter fun a ↦ classOf k t₁ a = r₁).card) with
          hh1_1 | hh1_2 <;>
        rcases hhalf_12 _ (by omega : 1 ≤ (A.filter fun a ↦ classOf k t₁ a = r₂).card) with
          hh2_1 | hh2_2
        · have hss : ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := fun r hr ↦ by
            rw [him2] at hr; rcases Finset.mem_insert.mp hr with rfl | h2
            · exact ⟨hf1, hh1_1⟩
            · rw [Finset.mem_singleton.mp h2]; exact ⟨hf2, hh2_1⟩
          have hno_so : ¬ ((∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2) ∧
              ∃ r₁' ∈ A.image (classOf k t₁), ∃ r₂' ∈ A.image (classOf k t₁), r₁' ≠ r₂' ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₁').image (halfOf t₁)).card = 1 ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₂').image (halfOf t₁)).card = 2) := by
            rintro ⟨_, _, _, r₂', hr₂', _, _, h2'⟩; have := (hss r₂' hr₂').2; omega
          have hno_oo : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := fun h ↦ by
            have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).2; omega
          rw [hh1_1, hh2_1]; simp only [and_self, ↓reduceIte]
          rw [ite_eq_left hss, ite_eq_right hno_so, ite_eq_right hno_oo]
        · have hno_ss : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := fun h ↦ by
            have := (h r₂ (him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2; omega
          have hso : (∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2) ∧
              ∃ r₁' ∈ A.image (classOf k t₁), ∃ r₂' ∈ A.image (classOf k t₁), r₁' ≠ r₂' ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₁').image (halfOf t₁)).card = 1 ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₂').image (halfOf t₁)).card = 2 :=
            ⟨hall2, r₁, him2 ▸ Finset.mem_insert_self _ _,
              r₂, him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hr12, hh1_1, hh2_2⟩
          have hno_oo : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := fun h ↦ by
            have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).2; omega
          rw [hh1_1, hh2_2]
          simp only [show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide, and_false, false_and,
            ↓reduceIte]
          rw [ite_eq_right hno_ss, ite_eq_left hso, ite_eq_right hno_oo]
        · have hno_ss : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := fun h ↦ by
            have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).2; omega
          have hso : (∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2) ∧
              ∃ r₁' ∈ A.image (classOf k t₁), ∃ r₂' ∈ A.image (classOf k t₁), r₁' ≠ r₂' ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₁').image (halfOf t₁)).card = 1 ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₂').image (halfOf t₁)).card = 2 :=
            ⟨hall2, r₂, him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              r₁, him2 ▸ Finset.mem_insert_self _ _, hr12.symm, hh2_1, hh1_2⟩
          have hno_oo : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := fun h ↦ by
            have := (h r₂ (him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2; omega
          rw [hh1_2, hh2_1]
          simp only [show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide, and_false, false_and,
            ↓reduceIte]
          rw [ite_eq_right hno_ss, ite_eq_left hso, ite_eq_right hno_oo]
        · have hoo : ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := fun r hr ↦ by
            rw [him2] at hr; rcases Finset.mem_insert.mp hr with rfl | h2
            · exact ⟨hf1, hh1_2⟩
            · rw [Finset.mem_singleton.mp h2]; exact ⟨hf2, hh2_2⟩
          have hno_ss : ¬ ∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := fun h ↦ by
            have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).2; omega
          have hno_so : ¬ ((∀ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 2) ∧
              ∃ r₁' ∈ A.image (classOf k t₁), ∃ r₂' ∈ A.image (classOf k t₁), r₁' ≠ r₂' ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₁').image (halfOf t₁)).card = 1 ∧
                ((A.filter fun a ↦ classOf k t₁ a = r₂').image (halfOf t₁)).card = 2) := by
            rintro ⟨_, r₁', hr₁', _, _, _, h1', _⟩; have := (hoo r₁' hr₁').2; omega
          rw [hh1_2, hh2_2]
          simp only [show (2 : ℕ) ≠ 1 by decide, and_self, ↓reduceIte]
          rw [ite_eq_right hno_ss, ite_eq_right hno_so, ite_eq_left hoo, zero_add, zero_add, him2]
          unfold lem39G22
          by_cases hq : classOf t₁ t₂ r₁ = classOf t₁ t₂ r₂
          · have him_q : (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 1 := by
              rw [Finset.image_insert, Finset.image_singleton, hq,
                Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
            rw [ite_eq_right (not_not.mpr hq), him_q]
            simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
            by_cases hb : halfOf t₂ r₁ = halfOf t₂ r₂
            · have him_b : (({r₁, r₂} : Finset _).image (halfOf t₂)).card = 1 := by
                rw [Finset.image_insert, Finset.image_singleton, hb,
                  Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
              rw [ite_eq_left hb, him_b]; simp
            · have him_b : (({r₁, r₂} : Finset _).image (halfOf t₂)).card = 2 := by
                rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hb]
              rw [ite_eq_right hb, him_b]; simp
          · have him_q : (({r₁, r₂} : Finset _).image (classOf t₁ t₂)).card = 2 := by
              rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hq]
            rw [ite_eq_left hq, him_q]; simp
      · -- Shape `(3, 1)` or `(1, 3)` with heavy class `r_h` and singleton `r_s`.
        obtain ⟨r_h, r_s, him31, hfh, hfs⟩ : ∃ r_h r_s, A.image (classOf k t₁) = {r_h, r_s} ∧
            (A.filter fun a ↦ classOf k t₁ a = r_h).card = 3 ∧
            (A.filter fun a ↦ classOf k t₁ a = r_s).card = 1 := by
          rcases (by omega :
              ((A.filter fun a ↦ classOf k t₁ a = r₁).card = 3 ∧
                (A.filter fun a ↦ classOf k t₁ a = r₂).card = 1) ∨
              ((A.filter fun a ↦ classOf k t₁ a = r₁).card = 1 ∧
                (A.filter fun a ↦ classOf k t₁ a = r₂).card = 3)) with ⟨h3, h1⟩ | ⟨h1, h3⟩
          · exact ⟨r₁, r₂, him2, h3, h1⟩
          · exact ⟨r₂, r₁, by rw [him2, Finset.pair_comm], h3, h1⟩
        rw [goodCosetCard_lem39_shape31 ht₂ ht₁' hA4 him31 hfh hfs, hc2]
        simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
          show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        have hno22 : ∀ P : Fin (2 ^ t₁) → Prop, ¬ ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 ∧ P r := fun P h ↦ by
          have := (h r_h (him31 ▸ Finset.mem_insert_self _ _)).1; omega
        have hno_all2 : ¬ ∀ r ∈ A.image (classOf k t₁),
            (A.filter fun a ↦ classOf k t₁ a = r).card = 2 := fun h ↦ by
          have := h r_h (him31 ▸ Finset.mem_insert_self _ _); omega
        rcases hhalf_12 _ (by omega : 1 ≤ (A.filter fun a ↦ classOf k t₁ a = r_h).card) with
          hh1 | hh2
        · have hex31 : ∃ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 :=
            ⟨r_h, him31 ▸ Finset.mem_insert_self _ _, hfh, hh1⟩
          have hno32 : ¬ ∃ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 := by
            rintro ⟨r, hr, hc3', hh2'⟩; rw [him31] at hr
            rcases Finset.mem_insert.mp hr with rfl | h2
            · omega
            · rw [Finset.mem_singleton.mp h2] at hc3'; omega
          rw [ite_eq_left hh1, ite_eq_right (hno22 _), ite_eq_right (fun h ↦ hno_all2 h.1),
            ite_eq_right (hno22 _), ite_eq_left hex31, ite_eq_right hno32]
        · have hex32 : ∃ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 2 :=
            ⟨r_h, him31 ▸ Finset.mem_insert_self _ _, hfh, hh2⟩
          have hno31 : ¬ ∃ r ∈ A.image (classOf k t₁),
              (A.filter fun a ↦ classOf k t₁ a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t₁ a = r).image (halfOf t₁)).card = 1 := by
            rintro ⟨r, hr, hc3', hh1'⟩; rw [him31] at hr
            rcases Finset.mem_insert.mp hr with rfl | h2
            · omega
            · rw [Finset.mem_singleton.mp h2] at hc3'; omega
          rw [ite_eq_right (by omega), ite_eq_right (hno22 _), ite_eq_right (fun h ↦ hno_all2 h.1),
            ite_eq_right (hno22 _), ite_eq_right hno31, ite_eq_left hex32]
    · -- Shape `(4)` → 2 (same half) or 4 (split).
      rcases Finset.card_eq_one.mp hc1 with ⟨r₀, hr₀⟩
      have hall_r₀ : ∀ a ∈ A, classOf k t₁ a = r₀ := fun a ha ↦
        Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_image_of_mem _ ha)
      have hK_eq : ((halfFiber k 4 (indicatorSeq A)).filter fun v ↦ lem39Alpha k t₁ ht₁' v = 0) =
          (A.powerset.filter fun B ↦ Even B.card).image indicatorSeq := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hvK
          rcases hK_mem_even v (Finset.mem_filter.mpr hvK) with ⟨hsubA, hev⟩
          have hev_v : Even (seqSupport v).card := by
            have hfilt : (seqSupport v).filter (fun i ↦ classOf k t₁ i = r₀) = seqSupport v :=
              Finset.filter_true_of_mem fun i hi ↦ hall_r₀ i (hsubA hi)
            rw [← hfilt]; exact hev r₀
          exact ⟨seqSupport v, ⟨hsubA, hev_v⟩, indicatorSeq_seqSupport v⟩
        · rintro ⟨B, ⟨hBA, hevB⟩, rfl⟩
          refine ⟨(by
            change indicatorSeq B ∈ G; rw [hGeq]
            exact Finset.mem_image.mpr ⟨B, Finset.mem_powerset.mpr hBA, rfl⟩), ?_⟩
          rw [lem39Alpha_indicatorSeq_eq_zero_iff]
          intro r
          by_cases hrr₀ : r = r₀
          · subst hrr₀; rwa [Finset.filter_true_of_mem fun i hi ↦ hall_r₀ i (hBA hi)]
          · rw [Finset.filter_false_of_mem fun i hi heq ↦
                hrr₀ (heq.symm.trans (hall_r₀ i (hBA hi)))]
            exact ⟨0, rfl⟩
      have hmul := goodCosetCard_lem39_even_powerset ht₂ ht₁' hA4 (by omega) r₀ hall_r₀ hK_eq
      rw [card_even_subsets_of_card_four hA4] at hmul
      change goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
        (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) * 8 = _ at hmul
      rcases hhalf_12 A (by omega) with hh1 | hh2
      · rw [ite_eq_left hh1] at hmul
        have hgood2 : goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
            (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) = 2 := by omega
        rw [hgood2, hc1, hh1]; simp
      · rw [ite_eq_right (show (A.image (halfOf t₁)).card ≠ 1 by omega)] at hmul
        have hgood4 : goodCosetCard G (polyMod (2 ^ t₁ + 2 ^ t₂))
            (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) = 4 := by omega
        rw [hgood4, hc1, hh2]; simp
  rw [Finset.sum_congr rfl hpt]
  repeat rw [Finset.sum_add_distrib]
  repeat rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hchoose2_split : (2 * H).choose 2 - 2 * H.choose 2 = H ^ 2 := by
    have hc2 : ∀ N : ℕ, 2 * N.choose 2 = N * (N - 1) := fun N ↦ by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
    have h1 := hc2 (2 * H); have h2 := hc2 H
    have hH1 : 1 ≤ H := Nat.one_le_two_pow
    zify [hH1, (by omega : 1 ≤ 2 * H)] at h1 h2
    have hEq : (2 * H).choose 2 = 2 * H.choose 2 + H ^ 2 := by
      have hZ : 2 * ((2 * H).choose 2 : ℤ) = 2 * (2 * (H.choose 2 : ℤ) + (H : ℤ) ^ 2) := by
        linarith [show (2 * (H : ℤ)) * (2 * H - 1) = 2 * (H * (H - 1)) + 2 * H ^ 2 by ring]
      zify; linarith
    omega
  have h1 := card_powersetCard_distinct_classes (n := k) (t := t₁) (k := 4) ht₁'
  have h2a := card_powersetCard_main_and_singletons (n := k) (t := t₁) (m := 2) (l := 2) ht₁'
    (by omega) (fun _ B ↦ (B.image (halfOf t₁)).card = 1) (2 * H.choose 2)
    (fun r ↦ card_classFiber_powersetCard_same_half_39 ht₁1 (by omega) r)
  have h2b := card_powersetCard_main_and_singletons (n := k) (t := t₁) (m := 2) (l := 2) ht₁'
    (by omega) (fun _ B ↦ (B.image (halfOf t₁)).card = 2) (H ^ 2)
    (fun r ↦ by
      rw [card_classFiber_powersetCard_split_half_39 ht₁1 (by omega) r, hS_eq, hchoose2_split])
  have h3a := sum_quads_22_by_classes (n := k) (t := t₁)
    (fun _ B ↦ (B.image (halfOf t₁)).card = 1) (2 * H.choose 2)
    (fun r ↦ card_classFiber_powersetCard_same_half_39 ht₁1 (by omega) r) (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h3a
  have h3b := card_quads_22_one_same_one_opp (n := k) (t := t₁) ht₁1
  have h3c := sum_quads_22_by_classes (n := k) (t := t₁)
    (fun _ B ↦ (B.image (halfOf t₁)).card = 2) (H ^ 2)
    (fun r ↦ by
      rw [card_classFiber_powersetCard_split_half_39 ht₁1 (by omega) r, hS_eq, hchoose2_split])
    (lem39G22 t₁ t₂)
  have hsum_g22 : ∑ P ∈ (Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2, lem39G22 t₁ t₂ P =
      16 * ((2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2) +
      8 * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2) := by
    have hpt2 : ∀ P ∈ (Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2,
        lem39G22 t₁ t₂ P =
          (if (P.image (classOf t₁ t₂)).card = 2 then 16 else 0) +
          (if (P.image (classOf t₁ t₂)).card = 1 ∧ (P.image (halfOf t₂)).card = 1 then
            8 else 0) := by
      intro P hP
      have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
      have hpos : 1 ≤ (P.image (classOf t₁ t₂)).card := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        exact Finset.card_pos.mpr ⟨classOf t₁ t₂ x, Finset.mem_image_of_mem _ hx⟩
      have hle2 : (P.image (classOf t₁ t₂)).card ≤ 2 :=
        (Finset.card_image_le (f := classOf t₁ t₂)).trans hP2.le
      unfold lem39G22
      rcases (by omega : (P.image (classOf t₁ t₂)).card = 2 ∨
          (P.image (classOf t₁ t₂)).card = 1) with h2 | h1
      · simp [h2]
      · by_cases hb : (P.image (halfOf t₂)).card = 1 <;> simp [h1, hb]
    rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [card_powersetCard_distinct_classes ht₂.le, card_powersetCard_single_half ht₂1 (by omega)]
    ring
  rw [hsum_g22] at h3c
  have h4a := card_powersetCard_main_and_singletons (n := k) (t := t₁) (m := 3) (l := 1) ht₁'
    (by omega) (fun _ B ↦ (B.image (halfOf t₁)).card = 1) (2 * H.choose 3)
    (fun r ↦ card_classFiber_powersetCard_same_half_39 ht₁1 (by omega) r)
  simp only [Nat.choose_one_right, pow_one] at h4a
  have hchoose3_split : (2 * H).choose 3 - 2 * H.choose 3 = 2 * H.choose 2 * H := by
    have h6 : 6 * (2 * H).choose 3 = 6 * (2 * H.choose 3 + 2 * H.choose 2 * H) := by
      have hc3 : ∀ N : ℕ, 6 * N.choose 3 = N * (N - 1) * (N - 2) := fun N ↦ by
        have := Nat.descFactorial_eq_factorial_mul_choose N 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
          Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
        linarith [show (N - 2) * ((N - 1) * N) = N * (N - 1) * (N - 2) by ring]
      have hc2 : 2 * H.choose 2 = H * (H - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self H).two_dvd
      have hH2 : 2 ≤ H := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k - t₁ - 1)
      have h1 := hc3 (2 * H)
      have h2 := hc3 H
      zify [hH2, (by omega : 1 ≤ H), (by omega : 1 ≤ 2 * H), (by omega : 2 ≤ 2 * H)]
        at h1 h2 hc2 ⊢
      have hc2' : 6 * (2 * (H.choose 2 : ℤ) * H) = 6 * ((H : ℤ) * (H - 1)) * H := by
        rw [show 6 * (2 * (H.choose 2 : ℤ) * H) = 6 * (2 * (H.choose 2 : ℤ)) * H by ring, hc2]
      linarith [show (2 * (H : ℤ)) * (2 * H - 1) * (2 * H - 2) =
          2 * (H * (H - 1) * (H - 2)) + 6 * (H * (H - 1)) * H by ring]
    omega
  have h4b := card_powersetCard_main_and_singletons (n := k) (t := t₁) (m := 3) (l := 1) ht₁'
    (by omega) (fun _ B ↦ (B.image (halfOf t₁)).card = 2) (2 * H.choose 2 * H)
    (fun r ↦ by
      rw [card_classFiber_powersetCard_split_half_39 ht₁1 (by omega) r, hS_eq, hchoose3_split])
  simp only [Nat.choose_one_right, pow_one] at h4b
  have h5a := card_powersetCard_single_half (n := k) (t := t₁) (k := 4) ht₁1 (by omega)
  have h5b : (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
      (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 2).card =
      2 ^ t₁ * ((2 ^ (k - t₁)).choose 4 - 2 * H.choose 4) := by
    have htot := card_powersetCard_single_class (n := k) (t := t₁) (k := 4) ht₁' (by omega)
    have hpart : (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
          (A.image (classOf k t₁)).card = 1) =
        (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
          (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 1) ∪
        (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
          (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 2) := by
      ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hA4, hc1⟩
        have hpos : 1 ≤ (A.image (halfOf t₁)).card := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          exact Finset.card_pos.mpr ⟨halfOf t₁ a, Finset.mem_image_of_mem _ ha⟩
        have hle2 : (A.image (halfOf t₁)).card ≤ 2 :=
          (Finset.card_le_univ _).trans (by simp [Fintype.card_bool])
        rcases (by omega : (A.image (halfOf t₁)).card = 1 ∨ (A.image (halfOf t₁)).card = 2) with
          h | h
        · exact Or.inl ⟨hA4, hc1, h⟩
        · exact Or.inr ⟨hA4, hc1, h⟩
      · rintro (⟨hA4, hc1, _⟩ | ⟨hA4, hc1, _⟩) <;> exact ⟨hA4, hc1⟩
    have hdisj : Disjoint
        (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
          (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 1)
        (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4).filter fun A ↦
          (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 2) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have := (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2; omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, h5a] at htot
    rw [Nat.mul_sub_left_distrib, show 2 ^ t₁ * (2 * H.choose 4) = 2 * 2 ^ t₁ * H.choose 4 by ring]
    exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact htot)
  rw [h1, h2a, h2b, h3a, h3b, h3c, h4a, h4b, h5a, h5b]
  ring

end

end Papers.arxiv_1112_6047
