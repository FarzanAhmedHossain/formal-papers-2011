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
import Papers.arxiv_1112_6047.Preliminaries
import Papers.arxiv_1112_6047.FourErrorLemma39Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.9: Weight-2 Fiber Evaluation

This module evaluates `goodCosetCard (halfFiber k 4 (unitSeq a + unitSeq b))` at
$d = 2^{t_1} + 2^{t_2}$ across all five class/half configurations (`goodCosetCard_lem39_pair`)
and sums over the weight-$2$ shell (`sum_goodCosetCard_lem39_two`).
-/

namespace Papers.arxiv_1112_6047

public section

/-- For a pair `{a, b}` (`a ≠ b`), `halfFiber k 4 (e_a + e_b)` splits into `S_odd ∪ (w + S_odd)`
and its translate `e_a + (S_odd ∪ (w + S_odd))`. -/
private lemma goodCosetCard_lem39_pair_eq_two_mul {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ ≤ k)
    {a b : Fin (2 ^ k)} (hab : a ≠ b) :
    let w : Fin (2 ^ k) → ZMod 2 := unitSeq a + unitSeq b
    let S₁ : Finset (Fin (2 ^ k) → ZMod 2) := Finset.univ.image (unitSeq (n := k))
    goodCosetCard (halfFiber k 4 w) (lem39F k t₁ t₂ ht₂ ht₁) (lem39Gamma k t₁ t₂ ht₂ ht₁) =
      2 * goodCosetCard (S₁ ∪ S₁.image (w + ·)) (lem39F k t₁ t₂ ht₂ ht₁)
        (lem39Gamma k t₁ t₂ ht₂ ht₁) := by
  classical
  dsimp only
  set w : Fin (2 ^ k) → ZMod 2 := unitSeq a + unitSeq b
  set S₁ : Finset (Fin (2 ^ k) → ZMod 2) := Finset.univ.image (unitSeq (n := k))
  set U := S₁ ∪ S₁.image (w + ·)
  set F := lem39F k t₁ t₂ ht₂ ht₁
  set γ := lem39Gamma k t₁ t₂ ht₂ ht₁
  have hsupp_w : seqSupport w = {a, b} := by
    ext x; simp only [w, mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h1 : x = a
    · subst h1; simp [hab]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hw2 : hammingNorm w = 2 := by
    rw [← card_seqSupport_eq_hammingNorm, hsupp_w, Finset.card_pair hab]
  -- Elements of `U` have odd weight; elements of `e_a + U` have even weight.
  have hU_odd : ∀ u ∈ U, Odd (hammingNorm u) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      rw [hammingNorm_unitSeq]; exact ⟨0, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨_, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
      have hp := eval_one_seqPoly (w + unitSeq x)
      rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly, hw2,
        hammingNorm_unitSeq] at hp
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h20, zero_add] at hp
      exact ZMod.natCast_eq_one_iff_odd.mp hp.symm
  have hhf_eq : halfFiber k 4 w = U ∪ U.image (unitSeq a + ·) := by
    ext B
    simp only [mem_halfFiber, hammingNorm_add_add_hammingNorm, hw2, hsupp_w, Finset.mem_union]
    constructor
    · intro hle
      have hsd : (seqSupport B \ {a, b}).card ≤ 1 := by omega
      have hB_form : (∃ x : Fin (2 ^ k), B = unitSeq x ∨ B = w + unitSeq x) ∨
          (∃ x : Fin (2 ^ k), B = unitSeq a + unitSeq x ∨ B = unitSeq b + unitSeq x) := by
        rcases (by omega : (seqSupport B \ {a, b}).card = 0 ∨
            (seqSupport B \ {a, b}).card = 1) with h0 | h1
        · have hsub : seqSupport B ⊆ {a, b} := by
            intro x hx; by_contra hnot
            have : x ∈ seqSupport B \ {a, b} := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
            rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this
          by_cases ha : a ∈ seqSupport B <;> by_cases hb : b ∈ seqSupport B
          · right; refine ⟨b, Or.inl ?_⟩
            have hS : seqSupport B = {a, b} := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hx ↦ Finset.mem_insert.mp (hsub hx) |>.imp id Finset.mem_singleton.mp,
                fun hx ↦ hx.elim (· ▸ ha) (· ▸ hb)⟩
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab]
          · left; refine ⟨a, Or.inl ?_⟩
            have hS : seqSupport B = {a} := by
              ext x; simp only [Finset.mem_singleton]
              exact ⟨fun hx ↦ by
                rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb
                · rfl
                · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb, fun h ↦ h ▸ ha⟩
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
          · left; refine ⟨b, Or.inl ?_⟩
            have hS : seqSupport B = {b} := by
              ext x; simp only [Finset.mem_singleton]
              exact ⟨fun hx ↦ by
                rcases Finset.mem_insert.mp (hsub hx) with hxa | hxb
                · exact absurd (hxa ▸ hx) ha
                · exact Finset.mem_singleton.mp hxb, fun h ↦ h ▸ hb⟩
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
          · right; refine ⟨a, Or.inl ?_⟩
            rw [add_self_zmod2]
            have hS : seqSupport B = ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb
              · exact ha hx
              · exact hb (Finset.mem_singleton.mp hxb ▸ hx)
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_empty]
        · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
          have hx_sd : x ∈ seqSupport B \ {a, b} := hx ▸ Finset.mem_singleton_self x
          rcases Finset.mem_sdiff.mp hx_sd with ⟨hxB, hxnot⟩
          have hxa : x ≠ a := fun h ↦ hxnot (h ▸ Finset.mem_insert_self _ _)
          have hxb : x ≠ b := fun h ↦
            hxnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hsub : seqSupport B ⊆ {a, b, x} := by
            intro y hy
            by_cases hyab : y ∈ ({a, b} : Finset _)
            · rcases Finset.mem_insert.mp hyab with rfl | hyb
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_singleton.mp hyb ▸ Finset.mem_insert_self _ _)
            · have : y ∈ seqSupport B \ {a, b} := Finset.mem_sdiff.mpr ⟨hy, hyab⟩
              have hyx : y = x := Finset.mem_singleton.mp (hx ▸ this)
              exact hyx ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          by_cases ha : a ∈ seqSupport B <;> by_cases hb : b ∈ seqSupport B
          · left; refine ⟨x, Or.inr ?_⟩
            have hS : seqSupport B = {a, b, x} := by
              ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hy ↦ by
                have := hsub hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                exact this,
                by rintro (rfl | rfl | rfl) <;> assumption⟩
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq,
              Finset.sum_insert (by simp [hab, hxa.symm]), Finset.sum_pair hxb.symm, add_assoc]
          · right; refine ⟨x, Or.inl ?_⟩
            have hS : seqSupport B = {a, x} := by
              ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hy
                have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd hy hb
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> assumption
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq,
              Finset.sum_pair hxa.symm]
          · right; refine ⟨x, Or.inr ?_⟩
            have hS : seqSupport B = {b, x} := by
              ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hy
                have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl
                · exact absurd hy ha
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> assumption
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq,
              Finset.sum_pair hxb.symm]
          · left; refine ⟨x, Or.inl ?_⟩
            have hS : seqSupport B = {x} := by
              ext y; simp only [Finset.mem_singleton]
              constructor
              · intro hy
                have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl
                · exact absurd hy ha
                · exact absurd hy hb
                · rfl
              · rintro rfl; exact hxB
            rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq,
              Finset.sum_singleton]
      rcases hB_form with ⟨x, rfl | rfl⟩ | ⟨x, rfl | rfl⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
      · exact Or.inr (Finset.mem_image_of_mem _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
      · refine Or.inr (Finset.mem_image.mpr ⟨w + unitSeq x,
          Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))), ?_⟩)
        ext z; simp only [w, Pi.add_apply]
        have h2 : unitSeq a z + unitSeq a z = 0 := CharTwo.add_self_eq_zero _
        calc
          unitSeq a z + (unitSeq a z + unitSeq b z + unitSeq x z)
              = (unitSeq a z + unitSeq a z) + (unitSeq b z + unitSeq x z) := by ring
          _ = unitSeq b z + unitSeq x z := by rw [h2, zero_add]
    · intro hmem
      have hsd_sub : ∀ (g : Fin (2 ^ k) → ZMod 2) (x : Fin (2 ^ k)),
          seqSupport g ⊆ {a, b} → (seqSupport (g + unitSeq x) \ {a, b}).card ≤ 1 := by
        intro g x hgsub
        have hsub : seqSupport (g + unitSeq x) \ {a, b} ⊆ {x} := by
          intro y hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyg, hyab⟩
          rw [Finset.mem_singleton]
          by_contra hyx
          have hgy : g y = 0 := by
            by_contra hnz; exact hyab (hgsub (mem_seqSupport.mpr hnz))
          have : (g + unitSeq x) y = 0 := by simp [Pi.add_apply, hgy, unitSeq_apply, hyx]
          exact mem_seqSupport.mp hyg this
        exact (Finset.card_le_card hsub).trans (by simp)
      have h0sub : seqSupport (0 : Fin (2 ^ k) → ZMod 2) ⊆ {a, b} := by
        intro y hy; simp [mem_seqSupport] at hy
      have hasub : seqSupport (unitSeq a) ⊆ {a, b} := by
        intro y hy; simp only [mem_seqSupport, unitSeq_apply] at hy
        have : y = a := by by_contra h; simp [h] at hy
        exact this ▸ Finset.mem_insert_self _ _
      have hbsub : seqSupport (unitSeq b) ⊆ {a, b} := by
        intro y hy; simp only [mem_seqSupport, unitSeq_apply] at hy
        have : y = b := by by_contra h; simp [h] at hy
        exact this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hwsub : seqSupport w ⊆ {a, b} := hsupp_w.subset
      rcases hmem with hU | hUa
      · rcases Finset.mem_union.mp hU with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          have := hsd_sub 0 x h0sub; rw [zero_add] at this; omega
        · rcases Finset.mem_image.mp h2 with ⟨_, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
          have := hsd_sub w x hwsub; omega
      · rcases Finset.mem_image.mp hUa with ⟨u, hu, rfl⟩
        rcases Finset.mem_union.mp hu with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          have := hsd_sub (unitSeq a) x hasub; omega
        · rcases Finset.mem_image.mp h2 with ⟨_, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩
          have hrew : unitSeq a + (w + unitSeq x) = unitSeq b + unitSeq x := by
            ext z; simp only [w, Pi.add_apply]
            have h2 : unitSeq a z + unitSeq a z = 0 := CharTwo.add_self_eq_zero _
            calc
              unitSeq a z + (unitSeq a z + unitSeq b z + unitSeq x z)
                  = (unitSeq a z + unitSeq a z) + (unitSeq b z + unitSeq x z) := by ring
              _ = unitSeq b z + unitSeq x z := by rw [h2, zero_add]
          rw [hrew]; have := hsd_sub (unitSeq b) x hbsub; omega
  have hdisj : Disjoint (U.image F) ((U.image (unitSeq a + ·)).image F) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨v, hv, hveq⟩
    rcases Finset.mem_image.mp hv with ⟨u', hu', rfl⟩
    have hα : dyadicPhi k t₁ ht₁ (unitSeq a + u') = dyadicPhi k t₁ ht₁ u := by
      have hfst := congr_arg Prod.fst hveq
      simpa only [F, lem39F_apply, lem39Alpha_eq_dyadicPhi] using hfst
    have hodd : ¬ Even (hammingNorm (dyadicPhi k t₁ ht₁ u)) := by
      rw [(dyadicPhi_weight_and_parity ht₁ u).2]
      exact Nat.not_even_iff_odd.mpr (hU_odd u hu)
    have hev : Even (hammingNorm (dyadicPhi k t₁ ht₁ (unitSeq a + u'))) := by
      rw [(dyadicPhi_weight_and_parity ht₁ _).2]
      have hp := eval_one_seqPoly (unitSeq a + u')
      rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly,
        hammingNorm_unitSeq, ZMod.natCast_eq_one_iff_odd.mpr (hU_odd u' hu')] at hp
      have h11 : ((1 : ℕ) : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
      rw [h11] at hp
      exact ZMod.natCast_eq_zero_iff_even.mp hp.symm
    exact hodd (hα ▸ hev)
  rw [hhf_eq, goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj,
    goodCosetCard_translate U (unitSeq a) F γ, two_mul]

private lemma bool_zmod2_case4 (ha hb h h' b : Bool)
    (hxor : (if ha then (1 : ZMod 2) else 0) + (if hb then 1 else 0) + (if h' then 1 else 0) =
      if h then 1 else 0) :
    (if ha && b then (1 : ZMod 2) else 0) + (if hb && b then 1 else 0) +
        (if h' && b then 1 else 0) = if h && b then 1 else 0 := by
  cases ha <;> cases hb <;> cases h <;> cases h' <;> cases b <;> revert hxor <;> decide

private lemma bool_zmod2_case5 (ha hb h h' ba bb : Bool) (hne : ba ≠ bb)
    (hxor : (if ha then (1 : ZMod 2) else 0) + (if hb then 1 else 0) + (if h' then 1 else 0) =
      if h then 1 else 0) :
    ((if ha && ba then (1 : ZMod 2) else 0) + (if hb && bb then 1 else 0) +
        (if h' && bb then 1 else 0) ≠ if h && ba then 1 else 0) ↔ h = !ha := by
  cases ha <;> cases hb <;> cases h <;> cases h' <;> cases ba <;> cases bb <;>
    revert hne hxor <;> decide

private lemma bool_zmod2_case5_b (ha hb h h' ba bb : Bool) (hne : ba ≠ bb)
    (hxor : (if ha then (1 : ZMod 2) else 0) + (if hb then 1 else 0) + (if h' then 1 else 0) =
      if h then 1 else 0) :
    ((if ha && ba then (1 : ZMod 2) else 0) + (if hb && bb then 1 else 0) +
        (if h' && ba then 1 else 0) ≠ if h && bb then 1 else 0) ↔ h = !hb := by
  cases ha <;> cases hb <;> cases h <;> cases h' <;> cases ba <;> cases bb <;>
    revert hne hxor <;> decide

private lemma bool_zmod2_case3 (ha hb h h' : Bool)
    (h1 : (if ha then (1 : ZMod 2) else 0) = if h then 1 else 0)
    (h2 : (if hb then (1 : ZMod 2) else 0) + (if h' then 1 else 0) = 0) :
    h = ha ∧ h' = hb := by
  cases ha <;> cases hb <;> cases h <;> cases h' <;> revert h1 h2 <;> decide

/-- Exact evaluation of `goodCosetCard (halfFiber k 4 (e_a + e_b))` for every pair `{a, b}` in
`Fin (2 ^ k)`, matching the 5-case table of Lemma 3.9. -/
theorem goodCosetCard_lem39_pair {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ + 2 ≤ k)
    {a b : Fin (2 ^ k)} (hab : a ≠ b) :
    goodCosetCard (halfFiber k 4 (unitSeq a + unitSeq b))
        (polyMod (2 ^ t₁ + 2 ^ t₂)) (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      if classOf k t₁ a = classOf k t₁ b then
        if halfOf t₁ a = halfOf t₁ b then 4 * 2 ^ t₁ else 8 * 2 ^ t₁ - 6 * 2 ^ (t₁ - t₂)
      else if classOf t₁ t₂ (classOf k t₁ a) ≠ classOf t₁ t₂ (classOf k t₁ b) then
        8 * 2 ^ t₁ - 4
      else if halfOf t₂ (classOf k t₁ a) = halfOf t₂ (classOf k t₁ b) then
        8 * 2 ^ t₁ - 8
      else 8 * 2 ^ t₁ - 12 := by
  classical
  have ht₁' : t₁ ≤ k := by omega
  have ht₁1 : t₁ + 1 ≤ k := by omega
  have ht₂1 : t₂ + 1 ≤ t₁ := by omega
  rw [goodCosetCard_congr_lem39 ht₂ ht₁', goodCosetCard_lem39_pair_eq_two_mul ht₂ ht₁' hab]
  set w : Fin (2 ^ k) → ZMod 2 := unitSeq a + unitSeq b
  set S₁ : Finset (Fin (2 ^ k) → ZMod 2) := Finset.univ.image (unitSeq (n := k))
  set F := lem39F k t₁ t₂ ht₂ ht₁'
  set α := lem39Alpha k t₁ ht₁'
  set β := lem39Beta k t₁ t₂ ht₂ ht₁'
  set γ := lem39Gamma k t₁ t₂ ht₂ ht₁'
  have hunit_inj : ∀ {m : ℕ}, Function.Injective (unitSeq (n := m)) := by
    intro m r₁ r₂ h; by_contra hne
    have := congr_fun h r₁; simp [unitSeq_apply, hne] at this
  have hunit_ne0 : ∀ {m : ℕ} (r : Fin (2 ^ m)), (unitSeq r : Fin (2 ^ m) → ZMod 2) ≠ 0 := by
    intro m r h; have := congr_fun h r; simp [unitSeq_apply] at this
  let f₀ : Fin (2 ^ t₁) × Bool → (Fin (2 ^ t₁) → ZMod 2) × (Fin (2 ^ t₂) → ZMod 2) := fun p ↦
    (unitSeq p.1, if p.2 then unitSeq (classOf t₁ t₂ p.1) else 0)
  let g₀ : Fin (2 ^ t₁) × Bool → ZMod 2 := fun p ↦
    if p.2 && halfOf t₂ p.1 then 1 else 0
  have hf₀_inj : Function.Injective f₀ := by
    rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ heq
    rcases Prod.mk.inj heq with ⟨hα, hβ⟩
    have hr : r₁ = r₂ := hunit_inj hα
    subst hr
    cases h₁ <;> cases h₂ <;> simp_all [Ne.symm]
  have him_S₁ : S₁.image (fun e ↦ (F e, γ e)) =
      (Finset.univ : Finset (Fin (2 ^ t₁) × Bool)).image (fun p ↦ (f₀ p, g₀ p)) := by
    ext x
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(classOf k t₁ i, halfOf t₁ i), ?_⟩
      simp [f₀, g₀, F, lem39F_apply, γ, lem39Alpha_unitSeq, lem39Beta_unitSeq,
        lem39Gamma_unitSeq]
    · rintro ⟨⟨r, h⟩, rfl⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
        rw [card_halfClassFiber ht₁1]; positivity : 0 < (halfClassFiber k t₁ r h).card)
      rcases mem_halfClassFiber.mp hi with ⟨hcl, hhf⟩
      refine ⟨unitSeq i, ⟨i, rfl⟩, ?_⟩
      simp [f₀, g₀, F, lem39F_apply, γ, lem39Alpha_unitSeq, lem39Beta_unitSeq,
        lem39Gamma_unitSeq, hcl, hhf]
  set fw := F w
  set gw := γ w
  let I₁ := (Finset.univ : Finset (Fin (2 ^ t₁) × Bool)).image (fun p ↦ (f₀ p, g₀ p))
  let I₂ := (Finset.univ : Finset (Fin (2 ^ t₁) × Bool)).image (fun p ↦ (fw + f₀ p, gw + g₀ p))
  have him_union : (S₁ ∪ S₁.image (w + ·)).image (fun e ↦ (F e, γ e)) = I₁ ∪ I₂ := by
    rw [Finset.image_union, him_S₁]
    congr 1
    ext x
    simp only [I₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hmem : (F u, γ u) ∈ I₁ := by
        dsimp only [I₁]; rw [← him_S₁]; exact Finset.mem_image_of_mem _ hu
      rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
      rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
      exact ⟨p, Prod.ext (by dsimp only [fw]; rw [hp1, ← map_add])
        (by dsimp only [gw]; rw [hp2, ← map_add])⟩
    · rintro ⟨p, rfl⟩
      have hmem : (f₀ p, g₀ p) ∈ S₁.image (fun e ↦ (F e, γ e)) := by
        rw [him_S₁]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
      rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
      rcases Prod.mk.inj hu_eq with ⟨h1, h2⟩
      exact ⟨w + u, ⟨u, hu, rfl⟩, Prod.ext (by dsimp only [fw]; rw [map_add, h1])
        (by dsimp only [gw]; rw [map_add, h2])⟩
  have htrans : goodCosetCard (S₁ ∪ S₁.image (w + ·)) F γ =
      goodCosetCard (I₁ ∪ I₂) Prod.fst Prod.snd := by
    have hfac : goodCosetCard (S₁ ∪ S₁.image (w + ·)) F γ =
        goodCosetCard ((S₁ ∪ S₁.image (w + ·)).image fun e ↦ (F e, γ e)) Prod.fst Prod.snd :=
      goodCosetCard_image_factor (S₁ ∪ S₁.image (w + ·)) (fun e ↦ (F e, γ e)) Prod.fst Prod.snd
    rw [hfac, him_union]
  rw [htrans]
  set A_hit : Finset (Fin (2 ^ t₁) × Bool) :=
    Finset.univ.filter fun p ↦ ∃ q : Fin (2 ^ t₁) × Bool, fw + f₀ q = f₀ p
  set A_bad : Finset (Fin (2 ^ t₁) × Bool) :=
    Finset.univ.filter fun p ↦ ∃ q : Fin (2 ^ t₁) × Bool, fw + f₀ q = f₀ p ∧ gw + g₀ q ≠ g₀ p
  have hmaster : goodCosetCard (I₁ ∪ I₂) Prod.fst Prod.snd + A_hit.card + A_bad.card =
      4 * 2 ^ t₁ := by
    have hle2 : ∀ y ∈ (I₁ ∪ I₂).image Prod.fst,
        (((I₁ ∪ I₂).filter fun e ↦ e.1 = y).image Prod.snd).card ≤ 2 := fun y _ ↦
      (Finset.card_le_univ _).trans (by simp [ZMod.card])
    have h2mul := two_mul_card_image_eq_add_goodCosetCard (I₁ ∪ I₂) Prod.fst Prod.snd hle2
    have hpair_id : (I₁ ∪ I₂).image (fun e ↦ (e.1, e.2)) = I₁ ∪ I₂ := by
      ext ⟨x, y⟩; simp
    rw [hpair_id] at h2mul
    have hI1_fst : I₁.image Prod.fst = Finset.univ.image f₀ := by
      dsimp only [I₁]; rw [Finset.image_image]; rfl
    have hI2_fst : I₂.image Prod.fst = Finset.univ.image (fun q ↦ fw + f₀ q) := by
      dsimp only [I₂]; rw [Finset.image_image]; rfl
    have hI1_fst_card : (I₁.image Prod.fst).card = 2 * 2 ^ t₁ := by
      rw [hI1_fst, Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hI2_fst_card : (I₂.image Prod.fst).card = 2 * 2 ^ t₁ := by
      rw [hI2_fst, Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ hf₀_inj (add_left_cancel h)),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hinter_fst : (I₁.image Prod.fst ∩ I₂.image Prod.fst).card = A_hit.card := by
      rw [hI1_fst, hI2_fst]
      have heq : (Finset.univ.image f₀ ∩ Finset.univ.image (fun q ↦ fw + f₀ q)) =
          A_hit.image f₀ := by
        ext y
        simp only [A_hit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩; exact ⟨p, ⟨q, hq⟩, rfl⟩
        · rintro ⟨p, ⟨q, hq⟩, rfl⟩; exact ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      rw [heq, Finset.card_image_of_injective _ hf₀_inj]
    have hfst_union : ((I₁ ∪ I₂).image Prod.fst).card + A_hit.card = 4 * 2 ^ t₁ := by
      rw [Finset.image_union, ← hinter_fst, Finset.card_union_add_card_inter, hI1_fst_card,
        hI2_fst_card]; ring
    have hI1_card : I₁.card = 2 * 2 ^ t₁ := by
      rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ hf₀_inj (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hI2_card : I₂.card = 2 * 2 ^ t₁ := by
      rw [Finset.card_image_of_injective _
          (fun p₁ p₂ h ↦ hf₀_inj (add_left_cancel (Prod.mk.inj h).1)),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    set A_good := Finset.univ.filter fun p ↦
      ∃ q : Fin (2 ^ t₁) × Bool, fw + f₀ q = f₀ p ∧ gw + g₀ q = g₀ p
    have hinter_pair : (I₁ ∩ I₂).card = A_good.card := by
      have heq : I₁ ∩ I₂ = A_good.image (fun p ↦ (f₀ p, g₀ p)) := by
        ext ⟨y, z⟩
        simp only [I₁, I₂, A_good, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨p, rfl, rfl⟩, ⟨q, h1, h2⟩⟩; exact ⟨p, ⟨q, h1, h2⟩, rfl, rfl⟩
        · rintro ⟨p, ⟨q, h1, h2⟩, rfl, rfl⟩; exact ⟨⟨p, rfl, rfl⟩, ⟨q, h1, h2⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ hf₀_inj (Prod.mk.inj h).1)]
    have hhit_split : A_good.card + A_bad.card = A_hit.card := by
      have hu : A_hit = A_good ∪ A_bad := by
        ext p
        simp only [A_hit, A_good, A_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨q, hq⟩
          by_cases hg : gw + g₀ q = g₀ p
          · exact Or.inl ⟨q, hq, hg⟩
          · exact Or.inr ⟨q, hq, hg⟩
        · rintro (⟨q, hq, _⟩ | ⟨q, hq, _⟩) <;> exact ⟨q, hq⟩
      have hd : Disjoint A_good A_bad := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨q₁, hq₁, hg₁⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨q₂, hq₂, hg₂⟩
        have hqeq : q₁ = q₂ := hf₀_inj (add_left_cancel (hq₁.trans hq₂.symm))
        exact hg₂ (hqeq ▸ hg₁)
      rw [hu, Finset.card_union_of_disjoint hd]
    have hpair_union : (I₁ ∪ I₂).card + A_good.card = 4 * 2 ^ t₁ := by
      rw [← hinter_pair, Finset.card_union_add_card_inter, hI1_card, hI2_card]; ring
    omega
  have hfw_eq : fw = (unitSeq (classOf k t₁ a) + unitSeq (classOf k t₁ b),
      (if halfOf t₁ a then unitSeq (classOf t₁ t₂ (classOf k t₁ a)) else 0) +
      (if halfOf t₁ b then unitSeq (classOf t₁ t₂ (classOf k t₁ b)) else 0)) := by
    simp only [fw, F, w, map_add, lem39F_apply, lem39Alpha_unitSeq, lem39Beta_unitSeq]; rfl
  have hgw_eq : gw = (if halfOf t₁ a && halfOf t₂ (classOf k t₁ a) then 1 else 0) +
      (if halfOf t₁ b && halfOf t₂ (classOf k t₁ b) then 1 else 0) := by
    simp only [gw, γ, w, map_add, lem39Gamma_unitSeq]
  by_cases hcl : classOf k t₁ a = classOf k t₁ b
  · by_cases hhf : halfOf t₁ a = halfOf t₁ b
    · -- Case 1: `fw = 0`, `gw = 0`.
      have hfw0 : fw = 0 := by
        rw [hfw_eq, hcl, hhf, add_self_zmod2, add_self_zmod2]; rfl
      have hgw0 : gw = 0 := by
        rw [hgw_eq, hcl, hhf, CharTwo.add_self_eq_zero]
      have hhit_card : A_hit.card = 2 * 2 ^ t₁ := by
        have hEq : A_hit = Finset.univ := by ext p; simp [A_hit, hfw0]
        rw [hEq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      have hbad_card : A_bad.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro p _ ⟨q, hq, hg⟩
        rw [hfw0, zero_add] at hq
        rw [hf₀_inj hq, hgw0, zero_add] at hg
        exact hg rfl
      simp only [hcl, hhf, ↓reduceIte]; omega
    · -- Case 2: `r_a = r_b`, `h_a ≠ h_b`.
      have hfw2 : fw = (0, unitSeq (classOf t₁ t₂ (classOf k t₁ a))) := by
        rw [hfw_eq, ← hcl, add_self_zmod2]
        cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b
        · exact absurd (ha'.trans hb'.symm) hhf
        · simp
        · simp
        · exact absurd (ha'.trans hb'.symm) hhf
      have hgw2 : gw = if halfOf t₂ (classOf k t₁ a) then 1 else 0 := by
        rw [hgw_eq, ← hcl]
        cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b
        · exact absurd (ha'.trans hb'.symm) hhf
        · simp
        · simp
        · exact absurd (ha'.trans hb'.symm) hhf
      set r₀ := classOf k t₁ a
      have hhit_eq : A_hit = (classFiber t₁ t₂ (classOf t₁ t₂ r₀)) ×ˢ Finset.univ := by
        ext ⟨r, h⟩
        simp only [A_hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          mem_classFiber, and_true]
        constructor
        · rintro ⟨⟨r', h'⟩, hq⟩
          rw [hfw2] at hq
          rcases Prod.mk.inj hq with ⟨hα, hβ⟩
          dsimp only [f₀] at hα hβ
          rw [zero_add] at hα
          have hr_eq : r' = r := hunit_inj hα
          subst hr_eq
          cases h <;> cases h'
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hβ
            exact absurd hβ (hunit_ne0 _)
          · simp only [Bool.false_eq_true, ↓reduceIte] at hβ
            have h' := congr_arg (· + unitSeq (classOf t₁ t₂ r')) hβ
            rw [add_assoc, add_self_zmod2, add_zero, zero_add] at h'
            exact (hunit_inj h').symm
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hβ
            exact (hunit_inj hβ).symm
          · simp only [↓reduceIte] at hβ
            have h' := congr_arg (· + unitSeq (classOf t₁ t₂ r')) hβ
            rw [add_assoc, add_self_zmod2, add_zero] at h'
            exact absurd h' (hunit_ne0 _)
        · intro hqr
          refine ⟨(r, !h), ?_⟩
          rw [hfw2]; apply Prod.ext
          · simp [f₀]
          · dsimp only [f₀]; rw [hqr]; cases h <;> simp [add_self_zmod2]
      have hbad_eq : A_bad =
          (halfClassFiber t₁ t₂ (classOf t₁ t₂ r₀) (!halfOf t₂ r₀)) ×ˢ Finset.univ := by
        ext ⟨r, h⟩
        simp only [A_bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          mem_halfClassFiber, and_true]
        constructor
        · rintro ⟨⟨r', h'⟩, hq, hne⟩
          rw [hfw2] at hq
          rcases Prod.mk.inj hq with ⟨hα, hβ⟩
          dsimp only [f₀] at hα hβ
          rw [zero_add] at hα
          have hr_eq : r' = r := hunit_inj hα
          subst hr_eq
          have hhne : h' ≠ h := by
            intro heq; subst heq
            cases h'
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hβ
              exact hunit_ne0 _ hβ
            · simp only [↓reduceIte] at hβ
              have h' := congr_arg (· + unitSeq (classOf t₁ t₂ r')) hβ
              rw [add_assoc, add_self_zmod2, add_zero] at h'
              exact hunit_ne0 _ h'
          have hqr : classOf t₁ t₂ r' = classOf t₁ t₂ r₀ := by
            cases h <;> cases h'
            · exact absurd rfl hhne
            · simp only [Bool.false_eq_true, ↓reduceIte] at hβ
              have h' := congr_arg (· + unitSeq (classOf t₁ t₂ r')) hβ
              rw [add_assoc, add_self_zmod2, add_zero, zero_add] at h'
              exact (hunit_inj h').symm
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hβ
              exact (hunit_inj hβ).symm
            · exact absurd rfl hhne
          refine ⟨hqr, ?_⟩
          rw [hgw2] at hne
          dsimp only [g₀] at hne
          cases h <;> cases h' <;> cases hb0 : halfOf t₂ r₀ <;> cases hbr : halfOf t₂ r'
          all_goals simp only [hb0, hbr, Bool.false_and, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, add_zero, zero_add, CharTwo.add_self_eq_zero, ne_eq, not_true_eq_false]
            at hhne hne ⊢
          all_goals rfl
        · rintro ⟨hqr, hbr⟩
          refine ⟨(r, !h), ?_, ?_⟩
          · rw [hfw2]; apply Prod.ext
            · simp [f₀]
            · dsimp only [f₀]; rw [hqr]; cases h <;> simp [add_self_zmod2]
          · rw [hgw2]; dsimp only [g₀]; rw [hbr]
            cases h <;> cases halfOf t₂ r₀ <;> simp
      have hhit_card : A_hit.card = 2 * 2 ^ (t₁ - t₂) := by
        rw [hhit_eq, Finset.card_product, card_classFiber ht₂.le, Finset.card_univ,
          Fintype.card_bool, mul_comm]
      have hbad_card : A_bad.card = 2 ^ (t₁ - t₂) := by
        rw [hbad_eq, Finset.card_product, card_halfClassFiber ht₂1, Finset.card_univ,
          Fintype.card_bool, mul_comm, ← pow_succ', show t₁ - t₂ - 1 + 1 = t₁ - t₂ by omega]
      simp only [hcl, hhf, ↓reduceIte]; omega
  · -- Cases 3, 4, 5: `r_a ≠ r_b`.
    set r_a := classOf k t₁ a
    set r_b := classOf k t₁ b
    have h_α_eq : ∀ p q : Fin (2 ^ t₁) × Bool,
        (unitSeq r_a + unitSeq r_b) + unitSeq q.1 = unitSeq p.1 ↔
          (p.1 = r_a ∧ q.1 = r_b) ∨ (p.1 = r_b ∧ q.1 = r_a) := by
      intro ⟨r₁, _⟩ ⟨r₂, _⟩
      constructor
      · intro heq
        have hv_a := congr_fun heq r_a
        have hv_b := congr_fun heq r_b
        by_cases h1a : r₁ = r_a
        · subst h1a; left; refine ⟨rfl, ?_⟩
          by_contra hne
          simp only [Pi.add_apply, unitSeq_apply, Ne.symm hcl, Ne.symm hne,
            ↓reduceIte, zero_add, add_zero] at hv_b
          exact one_ne_zero hv_b
        · by_cases h1b : r₁ = r_b
          · subst h1b; right; refine ⟨rfl, ?_⟩
            by_contra hne
            simp only [Pi.add_apply, unitSeq_apply, hcl, Ne.symm hne,
              ↓reduceIte, add_zero] at hv_a
            exact one_ne_zero hv_a
          · exfalso
            have h2a : r₂ = r_a := by
              by_contra hne
              simp only [Pi.add_apply, unitSeq_apply, hcl, Ne.symm hne, Ne.symm h1a,
                ↓reduceIte, add_zero] at hv_a
              exact one_ne_zero hv_a
            subst h2a
            simp only [Pi.add_apply, unitSeq_apply, Ne.symm hcl, Ne.symm h1b,
              ↓reduceIte, zero_add, add_zero] at hv_b
            exact one_ne_zero hv_b
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [add_assoc, add_self_zmod2, add_zero]
        · rw [add_comm (unitSeq r_a), add_assoc, add_self_zmod2, add_zero]
    by_cases hq : classOf t₁ t₂ r_a = classOf t₁ t₂ r_b
    · -- Cases 4 & 5: `A_hit = {r_a, r_b} ×ˢ univ`.
      have hhit_eq : A_hit = ({r_a, r_b} : Finset (Fin (2 ^ t₁))) ×ˢ Finset.univ := by
        ext ⟨r, h⟩
        simp only [A_hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, and_true]
        constructor
        · rintro ⟨q, hqq⟩
          rw [hfw_eq] at hqq
          rcases (h_α_eq (r, h) q).mp (Prod.mk.inj hqq).1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨(r_b, xor h (xor (halfOf t₁ a) (halfOf t₁ b))), ?_⟩
            rw [hfw_eq]; apply Prod.ext
            · exact (h_α_eq _ _).mpr (Or.inl ⟨rfl, rfl⟩)
            · dsimp only [f₀]
              rw [← hq]
              cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b <;> cases h <;>
                simp [add_self_zmod2, add_assoc]
          · refine ⟨(r_a, xor h (xor (halfOf t₁ a) (halfOf t₁ b))), ?_⟩
            rw [hfw_eq]; apply Prod.ext
            · exact (h_α_eq _ _).mpr (Or.inr ⟨rfl, rfl⟩)
            · dsimp only [f₀]
              rw [← hq]
              cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b <;> cases h <;>
                simp [add_self_zmod2, add_assoc]
      have hhit_card : A_hit.card = 4 := by
        rw [hhit_eq, Finset.card_product, Finset.card_pair hcl, Finset.card_univ,
          Fintype.card_bool]
      have hite_unit_eq : ∀ (b : Bool) (x : Fin (2 ^ t₂)),
          (if b then unitSeq x else (0 : Fin (2 ^ t₂) → ZMod 2)) x = if b then 1 else 0 := by
        intro b x; cases b <;> simp [unitSeq_apply]
      have hβ_eval : ∀ (h h' : Bool),
          ((if halfOf t₁ a then unitSeq (classOf t₁ t₂ r_a) else 0) +
            (if halfOf t₁ b then unitSeq (classOf t₁ t₂ r_a) else 0)) +
            (if h' then unitSeq (classOf t₁ t₂ r_a) else 0) =
            (if h then unitSeq (classOf t₁ t₂ r_a) else 0) →
          (if halfOf t₁ a then (1 : ZMod 2) else 0) + (if halfOf t₁ b then 1 else 0) +
            (if h' then 1 else 0) = if h then 1 else 0 := by
        intro h h' heq
        have h0 := congr_fun heq (classOf t₁ t₂ r_a)
        simpa only [Pi.add_apply, hite_unit_eq] using h0
      by_cases hb : halfOf t₂ r_a = halfOf t₂ r_b
      · -- Case 4: `A_bad = ∅`.
        have hbad_card : A_bad.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨r, h⟩ _ ⟨⟨r', h'⟩, hqq, hne⟩
          rw [hfw_eq] at hqq
          rcases Prod.mk.inj hqq with ⟨hα, hβ⟩
          dsimp only [f₀] at hα hβ
          rw [hgw_eq] at hne
          dsimp only [g₀] at hne
          rcases (h_α_eq (r, h) (r', h')).mp hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [← hq] at hβ; rw [← hb] at hne
            exact hne (bool_zmod2_case4 _ _ _ _ _ (hβ_eval h h' hβ))
          · rw [← hq] at hβ; rw [← hb] at hne
            exact hne (bool_zmod2_case4 _ _ _ _ _ (hβ_eval h h' hβ))
        rw [ite_eq_right hcl, ite_eq_right (not_not.mpr hq), ite_eq_left hb]; omega
      · -- Case 5: `A_bad = {(r_a, !halfOf t₁ a), (r_b, !halfOf t₁ b)}`.
        have hbad_eq : A_bad = {(r_a, !halfOf t₁ a), (r_b, !halfOf t₁ b)} := by
          ext ⟨r, h⟩
          simp only [A_bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨r', h'⟩, hqq, hne⟩
            rw [hfw_eq] at hqq
            rcases Prod.mk.inj hqq with ⟨hα, hβ⟩
            dsimp only [f₀] at hα hβ
            rw [hgw_eq] at hne
            dsimp only [g₀] at hne
            rcases (h_α_eq (r, h) (r', h')).mp hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; rw [← hq] at hβ
              exact ⟨rfl, (bool_zmod2_case5 _ _ _ _ _ _ hb (hβ_eval h h' hβ)).mp hne⟩
            · right; rw [← hq] at hβ
              exact ⟨rfl, (bool_zmod2_case5_b _ _ _ _ _ _ hb (hβ_eval h h' hβ)).mp hne⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · refine ⟨(r_b, !halfOf t₁ b), ?_, ?_⟩
              · rw [hfw_eq]; apply Prod.ext
                · exact (h_α_eq _ _).mpr (Or.inl ⟨rfl, rfl⟩)
                · dsimp only [f₀]; rw [← hq]
                  cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b <;>
                    simp [add_self_zmod2, add_assoc]
              · rw [hgw_eq]; dsimp only [g₀]
                have hxor : (if halfOf t₁ a then (1 : ZMod 2) else 0) +
                    (if halfOf t₁ b then 1 else 0) + (if !halfOf t₁ b then 1 else 0) =
                    if !halfOf t₁ a then 1 else 0 := by
                  cases halfOf t₁ a <;> cases halfOf t₁ b <;> decide
                exact (bool_zmod2_case5 _ _ _ _ _ _ hb hxor).mpr rfl
            · refine ⟨(r_a, !halfOf t₁ a), ?_, ?_⟩
              · rw [hfw_eq]; apply Prod.ext
                · exact (h_α_eq _ _).mpr (Or.inr ⟨rfl, rfl⟩)
                · dsimp only [f₀]; rw [← hq]
                  cases ha' : halfOf t₁ a <;> cases hb' : halfOf t₁ b <;>
                    simp [add_self_zmod2, add_assoc]
              · rw [hgw_eq]; dsimp only [g₀]
                have hxor : (if halfOf t₁ a then (1 : ZMod 2) else 0) +
                    (if halfOf t₁ b then 1 else 0) + (if !halfOf t₁ a then 1 else 0) =
                    if !halfOf t₁ b then 1 else 0 := by
                  cases halfOf t₁ a <;> cases halfOf t₁ b <;> decide
                exact (bool_zmod2_case5_b _ _ _ _ _ _ hb hxor).mpr rfl
        have hbad_card : A_bad.card = 2 := by
          rw [hbad_eq, Finset.card_pair]
          intro h; exact hcl (Prod.mk.inj h).1
        rw [ite_eq_right hcl, ite_eq_right (not_not.mpr hq), ite_eq_right hb]; omega
    · -- Case 3: `q_a ≠ q_b`.
      have hite_unit_eq : ∀ (b : Bool) (x : Fin (2 ^ t₂)),
          (if b then unitSeq x else (0 : Fin (2 ^ t₂) → ZMod 2)) x = if b then 1 else 0 := by
        intro b x; cases b <;> simp [unitSeq_apply]
      have hite_unit_ne : ∀ (b : Bool) {x y : Fin (2 ^ t₂)}, x ≠ y →
          (if b then unitSeq x else (0 : Fin (2 ^ t₂) → ZMod 2)) y = 0 := by
        intro b x y hne; cases b <;> simp [unitSeq_apply, Ne.symm hne]
      have hhit_eq : A_hit = {(r_a, halfOf t₁ a), (r_b, halfOf t₁ b)} := by
        ext ⟨r, h⟩
        simp only [A_hit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨r', h'⟩, hqq⟩
          rw [hfw_eq] at hqq
          rcases Prod.mk.inj hqq with ⟨hα, hβ⟩
          dsimp only [f₀] at hα hβ
          rcases (h_α_eq (r, h) (r', h')).mp hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left
            have h1 := congr_fun hβ (classOf t₁ t₂ r_a)
            have h2 := congr_fun hβ (classOf t₁ t₂ r_b)
            simp only [Pi.add_apply, hite_unit_eq, hite_unit_ne _ hq, hite_unit_ne _ (Ne.symm hq),
              add_zero, zero_add] at h1 h2
            exact ⟨rfl, (bool_zmod2_case3 _ _ _ _ h1 h2).1⟩
          · right
            have h1 := congr_fun hβ (classOf t₁ t₂ r_b)
            have h2 := congr_fun hβ (classOf t₁ t₂ r_a)
            simp only [Pi.add_apply, hite_unit_eq, hite_unit_ne _ hq, hite_unit_ne _ (Ne.symm hq),
              add_zero, zero_add] at h1 h2
            exact ⟨rfl, (bool_zmod2_case3 _ _ _ _ h1 h2).1⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨(r_b, halfOf t₁ b), ?_⟩
            rw [hfw_eq]; apply Prod.ext
            · exact (h_α_eq _ _).mpr (Or.inl ⟨rfl, rfl⟩)
            · dsimp only [f₀, Prod.snd_add]; rw [add_assoc, add_self_zmod2, add_zero]
          · refine ⟨(r_a, halfOf t₁ a), ?_⟩
            rw [hfw_eq]; apply Prod.ext
            · exact (h_α_eq _ _).mpr (Or.inr ⟨rfl, rfl⟩)
            · dsimp only [f₀, Prod.snd_add]; rw [add_comm (if halfOf t₁ a then _ else 0),
                add_assoc, add_self_zmod2, add_zero]
      have hbad_card : A_bad.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨r, h⟩ _ ⟨⟨r', h'⟩, hqq, hne⟩
        rw [hfw_eq] at hqq
        rcases Prod.mk.inj hqq with ⟨hα, hβ⟩
        dsimp only [f₀] at hα hβ
        rw [hgw_eq] at hne
        dsimp only [g₀] at hne
        rcases (h_α_eq (r, h) (r', h')).mp hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := congr_fun hβ (classOf t₁ t₂ r_a)
          have h2 := congr_fun hβ (classOf t₁ t₂ r_b)
          simp only [Pi.add_apply, hite_unit_eq, hite_unit_ne _ hq, hite_unit_ne _ (Ne.symm hq),
            add_zero, zero_add] at h1 h2
          rcases bool_zmod2_case3 _ _ _ _ h1 h2 with ⟨rfl, rfl⟩
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hne
          exact hne rfl
        · have h1 := congr_fun hβ (classOf t₁ t₂ r_b)
          have h2 := congr_fun hβ (classOf t₁ t₂ r_a)
          simp only [Pi.add_apply, hite_unit_eq, hite_unit_ne _ hq, hite_unit_ne _ (Ne.symm hq),
            add_zero, zero_add] at h1 h2
          rcases bool_zmod2_case3 _ _ _ _ h1 h2 with ⟨rfl, rfl⟩
          rw [add_comm (if halfOf t₁ a && _ then _ else 0), add_assoc, CharTwo.add_self_eq_zero,
            add_zero] at hne
          exact hne rfl
      have hhit_card : A_hit.card = 2 := by
        rw [hhit_eq, Finset.card_pair]
        intro h; exact hcl (Prod.mk.inj h).1
      rw [ite_eq_right hcl, ite_eq_left hq]; omega

/-- Sum of `goodCosetCard` over the entire `weightShell k 2` fiber at `d = 2^t₁ + 2^t₂`. -/
theorem sum_goodCosetCard_lem39_two {k t₁ t₂ : ℕ} (ht₂ : t₂ < t₁) (ht₁ : t₁ + 2 ≤ k) :
    ∑ w ∈ weightShell k 2,
        goodCosetCard (halfFiber k 4 w) (polyMod (2 ^ t₁ + 2 ^ t₂))
          (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
      4 * 2 ^ t₁ * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 2) +
      (8 * 2 ^ t₁ - 6 * 2 ^ (t₁ - t₂)) * (2 ^ t₁ * (2 ^ (k - t₁ - 1)) ^ 2) +
      (8 * 2 ^ t₁ - 4) * ((2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 * (2 ^ (k - t₁)) ^ 2) +
      (8 * 2 ^ t₁ - 8) * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2 * (2 ^ (k - t₁)) ^ 2) +
      (8 * 2 ^ t₁ - 12) * (2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)) ^ 2 * (2 ^ (k - t₁)) ^ 2) := by
  classical
  have ht₁' : t₁ ≤ k := by omega
  have ht₁1 : t₁ + 1 ≤ k := by omega
  have ht₂1 : t₂ + 1 ≤ t₁ := by omega
  rw [sum_weightShell_eq_sum_powersetCard]
  let g_diff : Finset (Fin (2 ^ t₁)) → ℕ := fun P ↦
    if (P.image (classOf t₁ t₂)).card = 2 then 8 * 2 ^ t₁ - 4
    else if (P.image (halfOf t₂)).card = 1 then 8 * 2 ^ t₁ - 8
    else 8 * 2 ^ t₁ - 12
  have hpt : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 2,
      goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t₁ + 2 ^ t₂))
          (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
        (if (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 1 then
            4 * 2 ^ t₁ else 0) +
        (if (A.image (classOf k t₁)).card = 1 ∧ (A.image (halfOf t₁)).card = 2 then
            8 * 2 ^ t₁ - 6 * 2 ^ (t₁ - t₂) else 0) +
        (if (A.image (classOf k t₁)).card = 2 then g_diff (A.image (classOf k t₁)) else 0) := by
    intro A hA
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    rcases Finset.card_eq_two.mp hA2 with ⟨a, b, hab, rfl⟩
    rw [indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab, goodCosetCard_lem39_pair ht₂ ht₁ hab]
    by_cases hcl : classOf k t₁ a = classOf k t₁ b
    · have him_cl : (({a, b} : Finset _).image (classOf k t₁)).card = 1 := by
        rw [Finset.image_insert, Finset.image_singleton, hcl,
          Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
      by_cases hhf : halfOf t₁ a = halfOf t₁ b
      · have him_hf : (({a, b} : Finset _).image (halfOf t₁)).card = 1 := by
          rw [Finset.image_insert, Finset.image_singleton, hhf,
            Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
        rw [ite_eq_left hcl, ite_eq_left hhf, him_cl, him_hf]; simp
      · have him_hf : (({a, b} : Finset _).image (halfOf t₁)).card = 2 := by
          rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hhf]
        rw [ite_eq_left hcl, ite_eq_right hhf, him_cl, him_hf]; simp
    · have him_cl : (({a, b} : Finset _).image (classOf k t₁)).card = 2 := by
        rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hcl]
      have him_eq : ({a, b} : Finset _).image (classOf k t₁) =
          {classOf k t₁ a, classOf k t₁ b} := by
        rw [Finset.image_insert, Finset.image_singleton]
      rw [ite_eq_right hcl, him_cl]
      simp only [show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, him_eq]
      dsimp only [g_diff]
      by_cases hq : classOf t₁ t₂ (classOf k t₁ a) = classOf t₁ t₂ (classOf k t₁ b)
      · have him_q : (({classOf k t₁ a, classOf k t₁ b} : Finset _).image (classOf t₁ t₂)).card =
            1 := by
          rw [Finset.image_insert, Finset.image_singleton, hq,
            Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
        by_cases hb : halfOf t₂ (classOf k t₁ a) = halfOf t₂ (classOf k t₁ b)
        · have him_b : (({classOf k t₁ a, classOf k t₁ b} : Finset _).image (halfOf t₂)).card =
              1 := by
            rw [Finset.image_insert, Finset.image_singleton, hb,
              Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
          rw [ite_eq_right (not_not.mpr hq), ite_eq_left hb, him_q, him_b]; simp
        · have him_b : (({classOf k t₁ a, classOf k t₁ b} : Finset _).image (halfOf t₂)).card =
              2 := by
            rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hb]
          rw [ite_eq_right (not_not.mpr hq), ite_eq_right hb, him_q, him_b]; simp
      · have him_q : (({classOf k t₁ a, classOf k t₁ b} : Finset _).image (classOf t₁ t₂)).card =
            2 := by
          rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hq]
        rw [ite_eq_left hq, him_q]; simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [card_powersetCard_single_half ht₁1 (by omega), card_pairs_same_class_opp_half ht₁1,
    sum_pairs_diff_class ht₁' g_diff]
  have hsum_g : ∑ P ∈ (Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2, g_diff P =
      (8 * 2 ^ t₁ - 4) * ((2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2) +
      (8 * 2 ^ t₁ - 8) * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2) +
      (8 * 2 ^ t₁ - 12) * (2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)) ^ 2) := by
    have hpt2 : ∀ P ∈ (Finset.univ : Finset (Fin (2 ^ t₁))).powersetCard 2,
        g_diff P =
          (if (P.image (classOf t₁ t₂)).card = 2 then 8 * 2 ^ t₁ - 4 else 0) +
          (if (P.image (classOf t₁ t₂)).card = 1 ∧ (P.image (halfOf t₂)).card = 1 then
              8 * 2 ^ t₁ - 8 else 0) +
          (if (P.image (classOf t₁ t₂)).card = 1 ∧ (P.image (halfOf t₂)).card = 2 then
              8 * 2 ^ t₁ - 12 else 0) := by
      intro P hP
      have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
      have hpos : 1 ≤ (P.image (classOf t₁ t₂)).card := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        exact Finset.card_pos.mpr ⟨classOf t₁ t₂ x, Finset.mem_image_of_mem _ hx⟩
      have hle2 : (P.image (classOf t₁ t₂)).card ≤ 2 :=
        (Finset.card_image_le (f := classOf t₁ t₂)).trans hP2.le
      have hbpos : 1 ≤ (P.image (halfOf t₂)).card := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        exact Finset.card_pos.mpr ⟨halfOf t₂ x, Finset.mem_image_of_mem _ hx⟩
      have hble2 : (P.image (halfOf t₂)).card ≤ 2 :=
        (Finset.card_image_le (f := halfOf t₂)).trans hP2.le
      dsimp only [g_diff]
      rcases (by omega : (P.image (classOf t₁ t₂)).card = 2 ∨
          (P.image (classOf t₁ t₂)).card = 1) with h2 | h1
      · simp [h2]
      · rcases (by omega : (P.image (halfOf t₂)).card = 1 ∨
            (P.image (halfOf t₂)).card = 2) with hb1 | hb2
        · simp [h1, hb1]
        · simp [h1, hb2]
    rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [card_powersetCard_distinct_classes ht₂.le, card_powersetCard_single_half ht₂1 (by omega),
      card_pairs_same_class_opp_half ht₂1]
    ring
  rw [hsum_g]; ring

end

end Papers.arxiv_1112_6047
