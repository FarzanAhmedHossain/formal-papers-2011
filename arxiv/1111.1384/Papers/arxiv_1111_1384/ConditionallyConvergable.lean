module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_1384.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conditionally Convergable Series, Riemann's Rearrangement Theorem, and the Splitting Lemma

Formalization under standard Lean axioms of the foundational results on conditional convergence,
conditional convergability, one-dimensional rearrangements, and countable index partitions from
Grahl and Nevo, *On Riemann's Theorem About Conditionally Convergent Series* (`arXiv:1111.1384v1`).

## Main declarations

* `isConditionallyConvergent_iff_of_isSeqSummable`: a sequentially summable real series is
  conditionally convergent if and only if its positive terms diverge to `⊤` and its negative terms
  diverge to `⊥`.
* `IsConditionallyConvergable.of_isRearrangement`,
  `isConditionallyConvergable_iff_of_isRearrangement`: conditional convergability is invariant
  under arbitrary index rearrangements `ℕ ≃ ℕ`.
* `IsConditionallyConvergable.exists_rearrangement_hasSeqSum`,
  `IsConditionallyConvergable.exists_rearrangement_hasExtendedSeqSum`,
  `IsConditionallyConvergent.exists_rearrangement_hasSeqSum`,
  `IsConditionallyConvergent.exists_rearrangement_hasExtendedSeqSum`: Riemann's rearrangement
  theorem for conditionally convergable and conditionally convergent real series to any prescribed
  real or extended real target `s : EReal`.
* `exists_isConditionallyConvergent_and_rearrangement_not_isSeqSummable`,
  `exists_isConditionallyConvergable_and_not_isSeqSummable`: conditional convergence is not
  invariant under rearrangements, and conditional convergability holds for non-convergent series.
* `isConditionallyConvergable_iff_exists_rearrangement_isConditionallyConvergent`: a real series is
  conditionally convergable if and only if some rearrangement is conditionally convergent.
* `exists_partition_infinite_isConditionallyConvergable`,
  `IsConditionallyConvergable.exists_prod_equiv_isConditionallyConvergable`: the splitting lemma
  partitioning `ℕ` into countably many pairwise disjoint infinite subsets along each of which the
  restricted subseries remains conditionally convergable.

## Source correspondence

* Section 1 (`main.tex`, lines 211–215, 285): Riemann's theorem for conditionally convergent real
  series (`IsConditionallyConvergent.exists_rearrangement_hasExtendedSeqSum`,
  `IsConditionallyConvergent.exists_rearrangement_hasSeqSum`, and `rearrangementSumSet`
  corollaries).
* Section 2 (`main.tex`, lines 386–407, Equation (2.1)): characterization of conditional
  convergence for convergent series (`isConditionallyConvergent_iff_of_isSeqSummable`), existence
  of non-convergent conditionally convergable series
  (`exists_isConditionallyConvergable_and_not_isSeqSummable`), rearrangement characterization of
  conditional convergability
  (`isConditionallyConvergable_iff_exists_rearrangement_isConditionallyConvergent`), and invariance
  of conditional convergability versus non-invariance of conditional convergence.
* Section 2 (`main.tex`, lines 409–470, Lemma 4): countable splitting of
  conditionally convergable series (`exists_partition_infinite_isConditionallyConvergable` and
  `IsConditionallyConvergable.exists_prod_equiv_isConditionallyConvergable`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open scoped Function

namespace Papers.arxiv_1111_1384

/-! ### 1. Positive/negative divergence helpers and characterization of conditional convergence -/

private theorem hasExtendedSeqSum_top_iff_not_summable {u : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) :
    HasExtendedSeqSum u ⊤ ↔ ¬ Summable u := by
  have hfn : (fun n : ℕ ↦ ∑ i ∈ Finset.range n, u i) = seqPartialSum u :=
    funext fun n ↦ (seqPartialSum_def u n).symm
  rw [hasExtendedSeqSum_top_iff, not_summable_iff_tendsto_nat_atTop_of_nonneg hu, hfn]

private theorem hasExtendedSeqSum_posTerms_top_iff_not_summable (a : ℕ → ℝ) :
    HasExtendedSeqSum (posTerms a) ⊤ ↔ ¬ Summable (posTerms a) :=
  hasExtendedSeqSum_top_iff_not_summable (posTerms_nonneg a)

private theorem hasExtendedSeqSum_negTerms_bot_iff_not_summable (a : ℕ → ℝ) :
    HasExtendedSeqSum (negTerms a) ⊥ ↔ ¬ Summable (negTerms a) := by
  have hneg_iff : HasExtendedSeqSum (negTerms a) ⊥ ↔
      HasExtendedSeqSum (fun m ↦ -negTerms a m) ⊤ := by
    refine ⟨fun h ↦ by simpa only [EReal.neg_bot] using h.neg, fun h ↦ ?_⟩
    simpa only [neg_neg, EReal.neg_top] using h.neg
  rw [hneg_iff,
    hasExtendedSeqSum_top_iff_not_summable (fun m ↦ neg_nonneg.mpr (negTerms_nonpos a m)),
    summable_neg_iff]

/-- A sequentially summable real series is conditionally convergent if and only if its positive
terms diverge to `⊤` and its negative terms diverge to `⊥`. -/
theorem isConditionallyConvergent_iff_of_isSeqSummable {a : ℕ → ℝ} (ha : IsSeqSummable a) :
    IsConditionallyConvergent a ↔
      HasExtendedSeqSum (posTerms a) ⊤ ∧ HasExtendedSeqSum (negTerms a) ⊥ := by
  refine ⟨fun h ↦ ⟨h.isConditionallyConvergable.2.1, h.isConditionallyConvergable.2.2⟩, ?_⟩
  rintro ⟨hpos, _⟩
  rw [isConditionallyConvergent_iff]
  refine ⟨ha, fun habs ↦ (hasExtendedSeqSum_posTerms_top_iff_not_summable a).mp hpos ?_⟩
  refine Summable.of_nonneg_of_le (posTerms_nonneg a) (fun m ↦ ?_)
    (isSeqAbsSummable_iff_summable_norm.mp habs)
  rw [Real.norm_eq_abs, ← posTerms_sub_negTerms]
  linarith [negTerms_nonpos a m]

/-! ### 2. Rearrangement invariance of conditional convergability -/

/-- Conditional convergability of a real series is preserved under any rearrangement `ℕ ≃ ℕ`. -/
theorem IsConditionallyConvergable.of_isRearrangement {a b : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) (h : IsRearrangement a b) :
    IsConditionallyConvergable b := by
  obtain ⟨τ, hτ⟩ := isRearrangement_iff.mp h
  rcases isConditionallyConvergable_iff.mp ha with ⟨htend, hpos, hneg⟩
  rw [isConditionallyConvergable_iff]
  have hb_eq : b = a ∘ τ := funext hτ
  have hτ_top : Filter.Tendsto τ Filter.atTop Filter.atTop := by
    simpa only [Nat.cofinite_eq_atTop] using τ.injective.tendsto_cofinite
  have hpos_eq : posTerms b = posTerms a ∘ τ :=
    funext fun j ↦ by rw [Function.comp_apply, posTerms_def, posTerms_def, hτ j]
  have hneg_eq : negTerms b = negTerms a ∘ τ :=
    funext fun j ↦ by rw [Function.comp_apply, negTerms_def, negTerms_def, hτ j]
  refine ⟨hb_eq ▸ htend.comp hτ_top, ?_, ?_⟩
  · rw [hasExtendedSeqSum_posTerms_top_iff_not_summable, hpos_eq, τ.summable_iff]
    exact (hasExtendedSeqSum_posTerms_top_iff_not_summable a).mp hpos
  · rw [hasExtendedSeqSum_negTerms_bot_iff_not_summable, hneg_eq, τ.summable_iff]
    exact (hasExtendedSeqSum_negTerms_bot_iff_not_summable a).mp hneg

/-- Two real series related by a rearrangement are conditionally convergable simultaneously. -/
theorem isConditionallyConvergable_iff_of_isRearrangement {a b : ℕ → ℝ}
    (h : IsRearrangement a b) :
    IsConditionallyConvergable a ↔ IsConditionallyConvergable b :=
  ⟨fun ha ↦ ha.of_isRearrangement h, fun hb ↦ hb.of_isRearrangement h.symm⟩

/-! ### 3. Alternating block merges and Riemann's rearrangement theorem -/

private noncomputable def nthNonneg (a : ℕ → ℝ) (k : ℕ) : ℕ := Nat.nth (fun m ↦ 0 ≤ a m) k
private noncomputable def nthNeg (a : ℕ → ℝ) (k : ℕ) : ℕ := Nat.nth (fun m ↦ a m < 0) k
private noncomputable def nonnegSubseq (a : ℕ → ℝ) (k : ℕ) : ℝ := a (nthNonneg a k)
private noncomputable def negSubseq (a : ℕ → ℝ) (k : ℕ) : ℝ := a (nthNeg a k)

private theorem nonnegSet_infinite {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) :
    {m : ℕ | 0 ≤ a m}.Infinite := by
  refine (((hasExtendedSeqSum_posTerms_top_iff a).mp ha.2.1).1).mono fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm ⊢
  exact le_of_lt hm

private theorem negSet_infinite {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) :
    {m : ℕ | a m < 0}.Infinite :=
  ((hasExtendedSeqSum_negTerms_bot_iff a).mp ha.2.2).1

private theorem nonnegSubseq_nonneg {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) (k : ℕ) :
    0 ≤ nonnegSubseq a k :=
  Nat.nth_mem_of_infinite (nonnegSet_infinite ha) k

private theorem negSubseq_neg {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) (k : ℕ) :
    negSubseq a k < 0 :=
  Nat.nth_mem_of_infinite (negSet_infinite ha) k

private theorem tendsto_nonnegSubseq_zero {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) :
    Filter.Tendsto (nonnegSubseq a) Filter.atTop (nhds 0) :=
  ha.1.comp (Nat.nth_strictMono (nonnegSet_infinite ha)).tendsto_atTop

private theorem tendsto_negSubseq_zero {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) :
    Filter.Tendsto (negSubseq a) Filter.atTop (nhds 0) :=
  ha.1.comp (Nat.nth_strictMono (negSet_infinite ha)).tendsto_atTop

private theorem seqPartialSum_posTerms_eq_nonnegSubseq_count (a : ℕ → ℝ)
    [DecidablePred (fun m ↦ 0 ≤ a m)] (M : ℕ) :
    seqPartialSum (posTerms a) M =
      seqPartialSum (nonnegSubseq a) (Nat.count (fun m ↦ 0 ≤ a m) M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [seqPartialSum_succ, ih, Nat.count_succ, posTerms_eq_max]
    split_ifs with hM
    · rw [seqPartialSum_succ, max_eq_left hM]
      change _ + _ = _ + a (Nat.nth (fun m ↦ 0 ≤ a m) (Nat.count (fun m ↦ 0 ≤ a m) M))
      rw [Nat.nth_count hM]
    · rw [max_eq_right (le_of_not_ge hM), add_zero, Nat.add_zero]

private theorem tendsto_seqPartialSum_nonnegSubseq_atTop {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    Filter.Tendsto (seqPartialSum (nonnegSubseq a)) Filter.atTop Filter.atTop := by
  classical
  have hinf := nonnegSet_infinite ha
  have htop := hasExtendedSeqSum_top_iff.mp ha.2.1
  refine (htop.comp (Nat.nth_strictMono hinf).tendsto_atTop).congr fun k ↦ ?_
  rw [Function.comp_apply, seqPartialSum_posTerms_eq_nonnegSubseq_count,
    Nat.count_nth_of_infinite hinf k]

private theorem tendsto_seqPartialSum_negSubseq_atBot {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    Filter.Tendsto (seqPartialSum (negSubseq a)) Filter.atTop Filter.atBot :=
  hasExtendedSeqSum_bot_iff.mp ((hasExtendedSeqSum_negTerms_bot_iff a).mp ha.2.2).2

private theorem antitone_seqPartialSum_negSubseq {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    Antitone (seqPartialSum (negSubseq a)) :=
  antitone_nat_of_succ_le fun k ↦ by rw [seqPartialSum_succ]; linarith [negSubseq_neg ha k]

private noncomputable def mergeStage (ip iq : ℕ → ℕ) (j : ℕ) : ℕ := by
  classical exact if h : ∃ t : ℕ, j < ip (t + 1) + iq (t + 1) then Nat.find h else 0

private noncomputable def mergeIndex (a : ℕ → ℝ) (ip iq : ℕ → ℕ) (j : ℕ) : ℕ :=
  let t := mergeStage ip iq j
  if Even t then nthNonneg a (j - iq t) else nthNeg a (j - ip t)

section AlternatingSchedule

variable {a : ℕ → ℝ} {ip iq : ℕ → ℕ}

private theorem monotone_of_alternating_ip
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1)) :
    Monotone ip :=
  monotone_nat_of_le_succ fun t ↦ by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact (heven_p s).le
    · exact (hodd_p s).ge

private theorem monotone_of_alternating_iq
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) :
    Monotone iq :=
  monotone_nat_of_le_succ fun t ↦ by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact (heven_q s).ge
    · exact (hodd_q s).le

private theorem le_ip_two_mul
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1)) (s : ℕ) :
    s ≤ ip (2 * s) := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have h1 := heven_p s; have h2 := hodd_p s
    rw [(by omega : 2 * (s + 1) = 2 * s + 1 + 1), h2]; omega

private theorem le_iq_two_mul
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) (s : ℕ) :
    s ≤ iq (2 * s) := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have h1 := heven_q s; have h2 := hodd_q s
    rw [(by omega : 2 * (s + 1) = 2 * s + 1 + 1)]; omega

private theorem strictMono_ip_add_iq
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) :
    StrictMono (fun t ↦ ip t + iq t) :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hp := heven_p s; have hq := heven_q s; omega
    · have hp := hodd_p s; have hq := hodd_q s; omega

private theorem mergeStage_spec
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) (j : ℕ) :
    ip (mergeStage ip iq j) + iq (mergeStage ip iq j) ≤ j ∧
      j < ip (mergeStage ip iq j + 1) + iq (mergeStage ip iq j + 1) := by
  classical
  have hsm := strictMono_ip_add_iq heven_p heven_q hodd_p hodd_q
  have hex : ∃ t : ℕ, j < ip (t + 1) + iq (t + 1) := ⟨j, hsm.id_le (j + 1)⟩
  rw [show mergeStage ip iq j = Nat.find hex from dite_eq_left hex]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, hip0, hiq0]; omega
  · obtain ⟨t', ht'⟩ := Nat.exists_eq_add_one.mpr hpos
    have hmin := Nat.find_min hex (by omega : t' < Nat.find hex)
    rw [ht']; omega

private theorem mergeStage_eq_iff
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) {j t : ℕ} :
    mergeStage ip iq j = t ↔ ip t + iq t ≤ j ∧ j < ip (t + 1) + iq (t + 1) := by
  have hspec := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j
  have hsm := strictMono_ip_add_iq heven_p heven_q hodd_p hodd_q
  refine ⟨fun h ↦ h ▸ hspec, fun ⟨hle, hlt⟩ ↦ ?_⟩
  rcases lt_trichotomy (mergeStage ip iq j) t with h1 | h1 | h1
  · have := hsm.monotone (by omega : mergeStage ip iq j + 1 ≤ t); omega
  · exact h1
  · have := hsm.monotone (by omega : t + 1 ≤ mergeStage ip iq j); omega

private theorem bijective_mergeIndex
    (ha : IsConditionallyConvergable a)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) :
    Function.Bijective (mergeIndex a ip iq) := by
  have hP := nonnegSet_infinite ha
  have hN := negSet_infinite ha
  have hmono_p := monotone_of_alternating_ip heven_p hodd_p
  have hmono_q := monotone_of_alternating_iq heven_q hodd_q
  refine ⟨fun j₁ j₂ heq ↦ ?_, fun m ↦ ?_⟩
  · have hsp₁ := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j₁
    have hsp₂ := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j₂
    set t₁ := mergeStage ip iq j₁
    set t₂ := mergeStage ip iq j₂
    change (if Even t₁ then nthNonneg a (j₁ - iq t₁) else nthNeg a (j₁ - ip t₁)) =
        (if Even t₂ then nthNonneg a (j₂ - iq t₂) else nthNeg a (j₂ - ip t₂)) at heq
    rcases Nat.even_or_odd' t₁ with ⟨s₁, ht₁ | ht₁⟩ <;>
      rcases Nat.even_or_odd' t₂ with ⟨s₂, ht₂ | ht₂⟩
    · rw [ht₁, ht₂, ite_eq_left (even_two_mul s₁), ite_eq_left (even_two_mul s₂)] at heq
      have hkeq : j₁ - iq (2 * s₁) = j₂ - iq (2 * s₂) := Nat.nth_injective hP heq
      rw [ht₁, heven_q s₁] at hsp₁; rw [ht₂, heven_q s₂] at hsp₂
      have hs_eq : s₁ = s₂ := by
        rcases lt_trichotomy s₁ s₂ with hlt | rfl | hlt
        · have : ip (2 * s₁ + 1) ≤ ip (2 * s₂) := hmono_p (by omega)
          omega
        · rfl
        · have : ip (2 * s₂ + 1) ≤ ip (2 * s₁) := hmono_p (by omega)
          omega
      subst hs_eq; omega
    · rw [ht₁, ht₂, ite_eq_left (even_two_mul s₁),
        ite_eq_right (Nat.not_even_two_mul_add_one s₂)] at heq
      have hge : 0 ≤ a (nthNonneg a (j₁ - iq (2 * s₁))) := nonnegSubseq_nonneg ha _
      have hlt : a (nthNeg a (j₂ - ip (2 * s₂ + 1))) < 0 := negSubseq_neg ha _
      rw [heq] at hge; linarith
    · rw [ht₁, ht₂, ite_eq_right (Nat.not_even_two_mul_add_one s₁),
        ite_eq_left (even_two_mul s₂)] at heq
      have hlt : a (nthNeg a (j₁ - ip (2 * s₁ + 1))) < 0 := negSubseq_neg ha _
      have hge : 0 ≤ a (nthNonneg a (j₂ - iq (2 * s₂))) := nonnegSubseq_nonneg ha _
      rw [heq] at hlt; linarith
    · rw [ht₁, ht₂, ite_eq_right (Nat.not_even_two_mul_add_one s₁),
        ite_eq_right (Nat.not_even_two_mul_add_one s₂)] at heq
      have hkeq : j₁ - ip (2 * s₁ + 1) = j₂ - ip (2 * s₂ + 1) := Nat.nth_injective hN heq
      rw [ht₁, hodd_p s₁] at hsp₁; rw [ht₂, hodd_p s₂] at hsp₂
      have hs_eq : s₁ = s₂ := by
        rcases lt_trichotomy s₁ s₂ with hlt | rfl | hlt
        · have : iq (2 * s₁ + 1 + 1) ≤ iq (2 * s₂ + 1) := hmono_q (by omega)
          omega
        · rfl
        · have : iq (2 * s₂ + 1 + 1) ≤ iq (2 * s₁ + 1) := hmono_q (by omega)
          omega
      subst hs_eq; omega
  · classical
    by_cases hm : 0 ≤ a m
    · let k := Nat.count (fun n ↦ 0 ≤ a n) m
      have hex : ∃ s : ℕ, k < ip (2 * s + 1) :=
        ⟨k, (le_ip_two_mul heven_p hodd_p k).trans_lt (heven_p k)⟩
      let s := Nat.find hex
      have hk_lt : k < ip (2 * s + 1) := Nat.find_spec hex
      have hk_ge : ip (2 * s) ≤ k := by
        rcases Nat.eq_zero_or_pos s with hs0 | hspos
        · rw [hs0, Nat.mul_zero, hip0]; exact Nat.zero_le k
        · obtain ⟨s', hs'⟩ := Nat.exists_eq_add_one.mpr hspos
          have hmin := Nat.find_min hex (by omega : s' < s)
          rw [(by omega : 2 * s = 2 * s' + 1 + 1), hodd_p s']; omega
      refine ⟨k + iq (2 * s), ?_⟩
      have hst : mergeStage ip iq (k + iq (2 * s)) = 2 * s := by
        rw [mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q, heven_q s]; omega
      dsimp only [mergeIndex]
      rw [hst, ite_eq_left (even_two_mul s), Nat.add_sub_cancel]
      exact Nat.nth_count hm
    · have hmN : a m < 0 := lt_of_not_ge hm
      let k := Nat.count (fun n ↦ a n < 0) m
      have hex : ∃ s : ℕ, k < iq (2 * s + 1 + 1) :=
        ⟨k, by have := le_iq_two_mul heven_q hodd_q k; have := heven_q k; have := hodd_q k; omega⟩
      let s := Nat.find hex
      have hk_lt : k < iq (2 * s + 1 + 1) := Nat.find_spec hex
      have hk_ge : iq (2 * s + 1) ≤ k := by
        rcases Nat.eq_zero_or_pos s with hs0 | hspos
        · rw [hs0, Nat.mul_zero, Nat.zero_add, heven_q 0, hiq0]; exact Nat.zero_le k
        · obtain ⟨s', hs'⟩ := Nat.exists_eq_add_one.mpr hspos
          have hmin := Nat.find_min hex (by omega : s' < s)
          rw [(by omega : 2 * s + 1 = 2 * (s' + 1) + 1), heven_q (s' + 1),
            (by omega : 2 * (s' + 1) = 2 * s' + 1 + 1)]; omega
      refine ⟨ip (2 * s + 1) + k, ?_⟩
      have hst : mergeStage ip iq (ip (2 * s + 1) + k) = 2 * s + 1 := by
        rw [mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q, hodd_p s]; omega
      dsimp only [mergeIndex]
      rw [hst, ite_eq_right (Nat.not_even_two_mul_add_one s), Nat.add_sub_cancel_left]
      exact Nat.nth_count hmN

private theorem seqPartialSum_merge_even_step (a : ℕ → ℝ)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1))
    (s : ℕ)
    (hbase : seqPartialSum (a ∘ mergeIndex a ip iq) (ip (2 * s) + iq (2 * s)) =
      seqPartialSum (nonnegSubseq a) (ip (2 * s)) + seqPartialSum (negSubseq a) (iq (2 * s)))
    {m : ℕ} (hm : m ≤ ip (2 * s + 1) - ip (2 * s)) :
    seqPartialSum (a ∘ mergeIndex a ip iq) (ip (2 * s) + iq (2 * s) + m) =
      seqPartialSum (nonnegSubseq a) (ip (2 * s) + m) +
        seqPartialSum (negSubseq a) (iq (2 * s)) := by
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hlt := heven_p s
    have hst : mergeStage ip iq (ip (2 * s) + iq (2 * s) + m) = 2 * s := by
      rw [mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q, heven_q s]; omega
    have hterm : (a ∘ mergeIndex a ip iq) (ip (2 * s) + iq (2 * s) + m) =
        nonnegSubseq a (ip (2 * s) + m) := by
      dsimp only [Function.comp_apply, mergeIndex]
      rw [hst, ite_eq_left (even_two_mul s),
        (by omega : ip (2 * s) + iq (2 * s) + m - iq (2 * s) = ip (2 * s) + m)]; rfl
    rw [← Nat.add_assoc, seqPartialSum_succ, ih (Nat.le_of_succ_le hm), hterm,
      (by omega : ip (2 * s) + (m + 1) = (ip (2 * s) + m) + 1), seqPartialSum_succ]
    ring

private theorem seqPartialSum_merge_odd_step (a : ℕ → ℝ)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1))
    (s : ℕ)
    (hbase : seqPartialSum (a ∘ mergeIndex a ip iq) (ip (2 * s + 1) + iq (2 * s + 1)) =
      seqPartialSum (nonnegSubseq a) (ip (2 * s + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * s + 1)))
    {m : ℕ} (hm : m ≤ iq (2 * s + 1 + 1) - iq (2 * s + 1)) :
    seqPartialSum (a ∘ mergeIndex a ip iq) (ip (2 * s + 1) + iq (2 * s + 1) + m) =
      seqPartialSum (nonnegSubseq a) (ip (2 * s + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * s + 1) + m) := by
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hlt := hodd_q s
    have hst : mergeStage ip iq (ip (2 * s + 1) + iq (2 * s + 1) + m) = 2 * s + 1 := by
      rw [mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q, hodd_p s]; omega
    have hterm : (a ∘ mergeIndex a ip iq) (ip (2 * s + 1) + iq (2 * s + 1) + m) =
        negSubseq a (iq (2 * s + 1) + m) := by
      dsimp only [Function.comp_apply, mergeIndex]
      rw [hst, ite_eq_right (Nat.not_even_two_mul_add_one s),
        (by omega : ip (2 * s + 1) + iq (2 * s + 1) + m - ip (2 * s + 1) = iq (2 * s + 1) + m)]; rfl
    rw [← Nat.add_assoc, seqPartialSum_succ, ih (Nat.le_of_succ_le hm), hterm,
      (by omega : iq (2 * s + 1) + (m + 1) = (iq (2 * s + 1) + m) + 1), seqPartialSum_succ]
    ring

private theorem seqPartialSum_merge_boundary (a : ℕ → ℝ)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) (t : ℕ) :
    seqPartialSum (a ∘ mergeIndex a ip iq) (ip t + iq t) =
      seqPartialSum (nonnegSubseq a) (ip t) + seqPartialSum (negSubseq a) (iq t) := by
  induction t with
  | zero => rw [hip0, hiq0]; simp
  | succ t ih =>
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have hlt := heven_p s
      have hstep := seqPartialSum_merge_even_step a hip0 hiq0 heven_p heven_q hodd_p hodd_q s ih
        (le_refl (ip (2 * s + 1) - ip (2 * s)))
      rw [(by omega : ip (2 * s) + iq (2 * s) + (ip (2 * s + 1) - ip (2 * s)) =
          ip (2 * s + 1) + iq (2 * s)),
        (by omega : ip (2 * s) + (ip (2 * s + 1) - ip (2 * s)) = ip (2 * s + 1))] at hstep
      rw [heven_q s]; exact hstep
    · have hlt := hodd_q s
      have hstep := seqPartialSum_merge_odd_step a hip0 hiq0 heven_p heven_q hodd_p hodd_q s ih
        (le_refl (iq (2 * s + 1 + 1) - iq (2 * s + 1)))
      rw [(by omega : ip (2 * s + 1) + iq (2 * s + 1) + (iq (2 * s + 1 + 1) - iq (2 * s + 1)) =
          ip (2 * s + 1) + iq (2 * s + 1 + 1)),
        (by omega : iq (2 * s + 1) + (iq (2 * s + 1 + 1) - iq (2 * s + 1)) =
          iq (2 * s + 1 + 1))] at hstep
      rw [hodd_p s]; exact hstep

private theorem seqPartialSum_merge_of_even (a : ℕ → ℝ)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1))
    {j s : ℕ} (hst : mergeStage ip iq j = 2 * s) :
    seqPartialSum (a ∘ mergeIndex a ip iq) j =
      seqPartialSum (nonnegSubseq a) (j - iq (2 * s)) +
        seqPartialSum (negSubseq a) (iq (2 * s)) := by
  have hsp := (mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q).mp hst
  rw [heven_q s] at hsp
  have hbase := seqPartialSum_merge_boundary a hip0 hiq0 heven_p heven_q hodd_p hodd_q (2 * s)
  have hstep := seqPartialSum_merge_even_step a hip0 hiq0 heven_p heven_q hodd_p hodd_q s hbase
    (by omega : j - (ip (2 * s) + iq (2 * s)) ≤ ip (2 * s + 1) - ip (2 * s))
  rw [(by omega : ip (2 * s) + iq (2 * s) + (j - (ip (2 * s) + iq (2 * s))) = j),
    (by omega : ip (2 * s) + (j - (ip (2 * s) + iq (2 * s))) = j - iq (2 * s))] at hstep
  exact hstep

private theorem seqPartialSum_merge_of_odd (a : ℕ → ℝ)
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1))
    {j s : ℕ} (hst : mergeStage ip iq j = 2 * s + 1) :
    seqPartialSum (a ∘ mergeIndex a ip iq) j =
      seqPartialSum (nonnegSubseq a) (ip (2 * s + 1)) +
        seqPartialSum (negSubseq a) (j - ip (2 * s + 1)) := by
  have hsp := (mergeStage_eq_iff hip0 hiq0 heven_p heven_q hodd_p hodd_q).mp hst
  rw [hodd_p s] at hsp
  have hbase := seqPartialSum_merge_boundary a hip0 hiq0 heven_p heven_q hodd_p hodd_q (2 * s + 1)
  have hstep := seqPartialSum_merge_odd_step a hip0 hiq0 heven_p heven_q hodd_p hodd_q s hbase
    (by omega : j - (ip (2 * s + 1) + iq (2 * s + 1)) ≤ iq (2 * s + 1 + 1) - iq (2 * s + 1))
  rw [(by omega : ip (2 * s + 1) + iq (2 * s + 1) +
        (j - (ip (2 * s + 1) + iq (2 * s + 1))) = j),
    (by omega : iq (2 * s + 1) + (j - (ip (2 * s + 1) + iq (2 * s + 1))) =
        j - ip (2 * s + 1))] at hstep
  exact hstep

private theorem tendsto_mergeStage_atTop
    (hip0 : ip 0 = 0) (hiq0 : iq 0 = 0)
    (heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1))
    (heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s))
    (hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1))
    (hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1)) :
    Filter.Tendsto (mergeStage ip iq) Filter.atTop Filter.atTop := by
  have hsm := strictMono_ip_add_iq heven_p heven_q hodd_p hodd_q
  refine Filter.tendsto_atTop_atTop.mpr fun T ↦ ⟨ip T + iq T, fun j hj ↦ ?_⟩
  by_contra hlt
  have hle := hsm.monotone (by omega : mergeStage ip iq j + 1 ≤ T)
  have hsp := (mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j).2
  omega

end AlternatingSchedule

/-! #### 3a. Finite real targets -/

private noncomputable def greedyPairStep (a : ℕ → ℝ) (r : ℝ) (t : ℕ) (cur : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if Even t then
    (if h : ∃ k : ℕ, cur.1 < k ∧
        r < seqPartialSum (nonnegSubseq a) k + seqPartialSum (negSubseq a) cur.2
      then Nat.find h else cur.1 + 1, cur.2)
  else
    (cur.1, if h : ∃ k : ℕ, cur.2 < k ∧
        seqPartialSum (nonnegSubseq a) cur.1 + seqPartialSum (negSubseq a) k ≤ r
      then Nat.find h else cur.2 + 1)

private noncomputable def greedyPair (a : ℕ → ℝ) (r : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => greedyPairStep a r t (greedyPair a r t)

private theorem exists_greedy_even {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    (r : ℝ) (kp kq : ℕ) :
    ∃ k : ℕ, kp < k ∧ r < seqPartialSum (nonnegSubseq a) k + seqPartialSum (negSubseq a) kq := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    (tendsto_seqPartialSum_nonnegSubseq_atTop ha) (r - seqPartialSum (negSubseq a) kq + 1))
  exact ⟨max k₀ (kp + 1), by omega, by linarith [hk₀ (max k₀ (kp + 1)) (le_max_left _ _)]⟩

private theorem exists_greedy_odd {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    (r : ℝ) (kp kq : ℕ) :
    ∃ k : ℕ, kq < k ∧ seqPartialSum (nonnegSubseq a) kp + seqPartialSum (negSubseq a) k ≤ r := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atBot.mp
    (tendsto_seqPartialSum_negSubseq_atBot ha) (r - seqPartialSum (nonnegSubseq a) kp))
  exact ⟨max k₀ (kq + 1), by omega, by linarith [hk₀ (max k₀ (kq + 1)) (le_max_left _ _)]⟩

/-- Riemann's rearrangement theorem for finite real targets: every conditionally convergable real
series admits a rearrangement converging sequentially to `r`. -/
theorem IsConditionallyConvergable.exists_rearrangement_hasSeqSum {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) (r : ℝ) :
    ∃ b : ℕ → ℝ, IsRearrangement a b ∧ HasSeqSum b r := by
  classical
  let ip : ℕ → ℕ := fun t ↦ (greedyPair a r t).1
  let iq : ℕ → ℕ := fun t ↦ (greedyPair a r t).2
  have hip0 : ip 0 = 0 := rfl
  have hiq0 : iq 0 = 0 := rfl
  have heven_def : ∀ s : ℕ,
      ip (2 * s + 1) = Nat.find (exists_greedy_even ha r (ip (2 * s)) (iq (2 * s))) ∧
        iq (2 * s + 1) = iq (2 * s) := fun s ↦ by
    change (greedyPairStep a r (2 * s) (greedyPair a r (2 * s))).1 = _ ∧
      (greedyPairStep a r (2 * s) (greedyPair a r (2 * s))).2 = _
    dsimp only [greedyPairStep]
    rw [ite_eq_left (even_two_mul s),
      dite_eq_left (exists_greedy_even ha r (ip (2 * s)) (iq (2 * s)))]
    exact ⟨rfl, rfl⟩
  have hodd_def : ∀ s : ℕ,
      ip (2 * s + 1 + 1) = ip (2 * s + 1) ∧
        iq (2 * s + 1 + 1) =
          Nat.find (exists_greedy_odd ha r (ip (2 * s + 1)) (iq (2 * s + 1))) := fun s ↦ by
    change (greedyPairStep a r (2 * s + 1) (greedyPair a r (2 * s + 1))).1 = _ ∧
      (greedyPairStep a r (2 * s + 1) (greedyPair a r (2 * s + 1))).2 = _
    dsimp only [greedyPairStep]
    rw [ite_eq_right (Nat.not_even_two_mul_add_one s),
      dite_eq_left (exists_greedy_odd ha r (ip (2 * s + 1)) (iq (2 * s + 1)))]
    exact ⟨rfl, rfl⟩
  have heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1) := fun s ↦ by
    rw [(heven_def s).1]; exact (Nat.find_spec (exists_greedy_even ha r _ _)).1
  have heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s) := fun s ↦ (heven_def s).2
  have hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1) := fun s ↦ (hodd_def s).1
  have hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1) := fun s ↦ by
    rw [(hodd_def s).2]; exact (Nat.find_spec (exists_greedy_odd ha r _ _)).1
  have heven_gt : ∀ s : ℕ,
      r < seqPartialSum (nonnegSubseq a) (ip (2 * s + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * s + 1)) := fun s ↦ by
    rw [(heven_def s).1, (heven_def s).2]
    exact (Nat.find_spec (exists_greedy_even ha r (ip (2 * s)) (iq (2 * s)))).2
  have hodd_le : ∀ s : ℕ,
      seqPartialSum (nonnegSubseq a) (ip (2 * s + 1 + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * s + 1 + 1)) ≤ r := fun s ↦ by
    rw [(hodd_def s).1, (hodd_def s).2]
    exact (Nat.find_spec (exists_greedy_odd ha r (ip (2 * s + 1)) (iq (2 * s + 1)))).2
  have hodd_lower : ∀ s : ℕ,
      r + negSubseq a (iq (2 * s + 1 + 1) - 1) <
        seqPartialSum (nonnegSubseq a) (ip (2 * s + 1 + 1)) +
          seqPartialSum (negSubseq a) (iq (2 * s + 1 + 1)) := fun s ↦ by
    have hlt := hodd_q s
    have hprev : r < seqPartialSum (nonnegSubseq a) (ip (2 * s + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * s + 1 + 1) - 1) := by
      rcases eq_or_lt_of_le (by omega : iq (2 * s + 1) ≤ iq (2 * s + 1 + 1) - 1) with heq | hgt
      · rw [← heq]; exact heven_gt s
      · have hmin := Nat.find_min (exists_greedy_odd ha r (ip (2 * s + 1)) (iq (2 * s + 1)))
          (by rw [← (hodd_def s).2]; omega : iq (2 * s + 1 + 1) - 1 < _)
        push Not at hmin; exact hmin hgt
    rw [hodd_p s]; nth_rw 2 [(by omega : iq (2 * s + 1 + 1) = (iq (2 * s + 1 + 1) - 1) + 1)]
    rw [seqPartialSum_succ]; linarith
  have heven_upper : ∀ u : ℕ,
      seqPartialSum (nonnegSubseq a) (ip (2 * (u + 1) + 1)) +
        seqPartialSum (negSubseq a) (iq (2 * (u + 1) + 1)) ≤
          r + nonnegSubseq a (ip (2 * (u + 1) + 1) - 1) := fun u ↦ by
    have hlt := heven_p (u + 1)
    have hprev : seqPartialSum (nonnegSubseq a) (ip (2 * (u + 1) + 1) - 1) +
        seqPartialSum (negSubseq a) (iq (2 * (u + 1))) ≤ r := by
      rcases eq_or_lt_of_le
          (by omega : ip (2 * (u + 1)) ≤ ip (2 * (u + 1) + 1) - 1) with heq | hgt
      · rw [← heq, (by omega : 2 * (u + 1) = 2 * u + 1 + 1)]; exact hodd_le u
      · have hmin := Nat.find_min (exists_greedy_even ha r (ip (2 * (u + 1))) (iq (2 * (u + 1))))
          (by rw [← (heven_def (u + 1)).1]; omega : ip (2 * (u + 1) + 1) - 1 < _)
        push Not at hmin; exact hmin hgt
    rw [heven_q (u + 1)]
    nth_rw 1 [(by omega : ip (2 * (u + 1) + 1) = (ip (2 * (u + 1) + 1) - 1) + 1)]
    rw [seqPartialSum_succ]; linarith
  let τ : ℕ ≃ ℕ := Equiv.ofBijective (mergeIndex a ip iq)
    (bijective_mergeIndex ha hip0 hiq0 heven_p heven_q hodd_p hodd_q)
  refine ⟨a ∘ τ, isRearrangement_comp_equiv a τ, ?_⟩
  rw [hasSeqSum_iff, show (a ∘ τ) = (a ∘ mergeIndex a ip iq) from rfl]
  have hmono_psum := monotone_seqPartialSum_of_nonneg (nonnegSubseq_nonneg ha)
  have hanti_qsum := antitone_seqPartialSum_negSubseq ha
  have hmono_ip := monotone_of_alternating_ip heven_p hodd_p
  have hmono_iq := monotone_of_alternating_iq heven_q hodd_q
  have hst_top := tendsto_mergeStage_atTop hip0 hiq0 heven_p heven_q hodd_p hodd_q
  have hip_top : Filter.Tendsto (fun j ↦ ip (mergeStage ip iq j + 1) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (hst_top.eventually (Filter.Ici_mem_atTop (2 * (B + 1))))
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : 2 * (B + 1) ≤ mergeStage ip iq j + 1 := by have := hJ j hj; omega
    have h2 := le_ip_two_mul heven_p hodd_p (B + 1)
    have h3 := hmono_ip h1; omega
  have hiq_top : Filter.Tendsto (fun j ↦ iq (mergeStage ip iq j + 1) - 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (hst_top.eventually (Filter.Ici_mem_atTop (2 * (B + 1))))
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : 2 * (B + 1) ≤ mergeStage ip iq j + 1 := by have := hJ j hj; omega
    have h2 := le_iq_two_mul heven_q hodd_q (B + 1)
    have h3 := hmono_iq h1; omega
  have hlow_lim : Filter.Tendsto
      (fun j ↦ r + negSubseq a (iq (mergeStage ip iq j + 1) - 1)) Filter.atTop (nhds r) := by
    have h0 : Filter.Tendsto (fun j ↦ negSubseq a (iq (mergeStage ip iq j + 1) - 1))
        Filter.atTop (nhds 0) := (tendsto_negSubseq_zero ha).comp hiq_top
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hhigh_lim : Filter.Tendsto
      (fun j ↦ r + nonnegSubseq a (ip (mergeStage ip iq j + 1) - 1)) Filter.atTop (nhds r) := by
    have h0 : Filter.Tendsto (fun j ↦ nonnegSubseq a (ip (mergeStage ip iq j + 1) - 1))
        Filter.atTop (nhds 0) := (tendsto_nonnegSubseq_zero ha).comp hip_top
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hst_top.eventually (Filter.Ici_mem_atTop 2)] with j hj
    set t := mergeStage ip iq j with ht_def
    have hsp := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j
    rw [← ht_def] at hsp
    rcases Nat.even_or_odd' t with ⟨s, ht | ht⟩
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [seqPartialSum_merge_of_even a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
      rw [ht, heven_q (u + 1)] at hsp ⊢
      have h2u : 2 * (u + 1) = 2 * u + 1 + 1 := by omega
      have hmin_p := hmono_psum (by rw [← h2u]; omega : ip (2 * u + 1 + 1) ≤ j - iq (2 * (u + 1)))
      have hlow := (hodd_lower u).le
      rw [← h2u] at hlow hmin_p; linarith
    · rw [seqPartialSum_merge_of_odd a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
      rw [ht, hodd_p s] at hsp
      have hmin_q := hanti_qsum (by omega : j - ip (2 * s + 1) ≤ iq (2 * s + 1 + 1))
      rw [ht]; have hlow := (hodd_lower s).le; rw [hodd_p s] at hlow; linarith
  · filter_upwards [hst_top.eventually (Filter.Ici_mem_atTop 2)] with j hj
    set t := mergeStage ip iq j with ht_def
    have hsp := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j
    rw [← ht_def] at hsp
    rcases Nat.even_or_odd' t with ⟨s, ht | ht⟩
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [seqPartialSum_merge_of_even a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
      rw [ht] at hsp ⊢; rw [heven_q (u + 1)] at hsp
      have hmax_p := hmono_psum (by omega : j - iq (2 * (u + 1)) ≤ ip (2 * (u + 1) + 1))
      have hup := heven_upper u; rw [heven_q (u + 1)] at hup; linarith
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [seqPartialSum_merge_of_odd a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
      rw [ht, hodd_p (u + 1)] at hsp
      have hmax_q := hanti_qsum (by omega : iq (2 * (u + 1) + 1) ≤ j - ip (2 * (u + 1) + 1))
      rw [ht, hodd_p (u + 1)]; linarith [heven_upper u]

/-! #### 3b. Extended real targets (`⊤`, `⊥`, and general `s : EReal`) -/

private noncomputable def topStepIp (a : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => by
      classical
      let prev := topStepIp a s
      exact if h : ∃ k : ℕ, prev < k ∧
          (s : ℝ) ≤ seqPartialSum (nonnegSubseq a) k + seqPartialSum (negSubseq a) (s + 1)
        then Nat.find h else prev + 1

private theorem exists_top_step {a : ℕ → ℝ} (ha : IsConditionallyConvergable a) (prev s : ℕ) :
    ∃ k : ℕ, prev < k ∧
      (s : ℝ) ≤ seqPartialSum (nonnegSubseq a) k + seqPartialSum (negSubseq a) (s + 1) := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    (tendsto_seqPartialSum_nonnegSubseq_atTop ha) ((s : ℝ) - seqPartialSum (negSubseq a) (s + 1)))
  exact ⟨max k₀ (prev + 1), by omega, by linarith [hk₀ (max k₀ (prev + 1)) (le_max_left _ _)]⟩

private theorem exists_rearrangement_hasExtendedSeqSum_top {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    ∃ b : ℕ → ℝ, IsRearrangement a b ∧ HasExtendedSeqSum b ⊤ := by
  classical
  let ip : ℕ → ℕ := fun t ↦ topStepIp a ((t + 1) / 2)
  let iq : ℕ → ℕ := fun t ↦ t / 2
  have hip0 : ip 0 = 0 := rfl
  have hiq0 : iq 0 = 0 := rfl
  have hstep_spec : ∀ s : ℕ, topStepIp a s < topStepIp a (s + 1) ∧
      (s : ℝ) ≤ seqPartialSum (nonnegSubseq a) (topStepIp a (s + 1)) +
        seqPartialSum (negSubseq a) (s + 1) := fun s ↦ by
    rw [show topStepIp a (s + 1) = Nat.find (exists_top_step ha (topStepIp a s) s) by
      dsimp only [topStepIp]; exact dite_eq_left _]
    exact Nat.find_spec (exists_top_step ha (topStepIp a s) s)
  have heven_p : ∀ s, ip (2 * s) < ip (2 * s + 1) := fun s ↦ by
    dsimp only [ip]
    rw [(by omega : (2 * s + 1) / 2 = s), (by omega : (2 * s + 1 + 1) / 2 = s + 1)]
    exact (hstep_spec s).1
  have heven_q : ∀ s, iq (2 * s + 1) = iq (2 * s) := fun s ↦ by dsimp only [iq]; omega
  have hodd_p : ∀ s, ip (2 * s + 1 + 1) = ip (2 * s + 1) := fun s ↦ by
    dsimp only [ip]
    rw [(by omega : (2 * s + 1 + 1 + 1) / 2 = s + 1), (by omega : (2 * s + 1 + 1) / 2 = s + 1)]
  have hodd_q : ∀ s, iq (2 * s + 1) < iq (2 * s + 1 + 1) := fun s ↦ by dsimp only [iq]; omega
  let τ : ℕ ≃ ℕ := Equiv.ofBijective (mergeIndex a ip iq)
    (bijective_mergeIndex ha hip0 hiq0 heven_p heven_q hodd_p hodd_q)
  refine ⟨a ∘ τ, isRearrangement_comp_equiv a τ, ?_⟩
  rw [hasExtendedSeqSum_top_iff, show (a ∘ τ) = (a ∘ mergeIndex a ip iq) from rfl]
  have hmono_psum := monotone_seqPartialSum_of_nonneg (nonnegSubseq_nonneg ha)
  have hanti_qsum := antitone_seqPartialSum_negSubseq ha
  have hst_top := tendsto_mergeStage_atTop hip0 hiq0 heven_p heven_q hodd_p hodd_q
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨S, hS⟩ := exists_nat_ge B
  filter_upwards [hst_top.eventually (Filter.Ici_mem_atTop (2 * S + 2))] with j hj
  set t := mergeStage ip iq j with ht_def
  have hsp := mergeStage_spec hip0 hiq0 heven_p heven_q hodd_p hodd_q j
  rw [← ht_def] at hsp
  rcases Nat.even_or_odd' t with ⟨s, ht | ht⟩
  · obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have huS : S ≤ u := by omega
    rw [seqPartialSum_merge_of_even a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
    rw [ht, heven_q (u + 1)] at hsp
    have hip_eq : ip (2 * (u + 1)) = topStepIp a (u + 1) := by
      dsimp only [ip]; rw [(by omega : (2 * (u + 1) + 1) / 2 = u + 1)]
    have hiq_eq : iq (2 * (u + 1)) = u + 1 := by dsimp only [iq]; omega
    rw [hip_eq, hiq_eq] at hsp; rw [hiq_eq]
    have hp_ge := hmono_psum (by omega : topStepIp a (u + 1) ≤ j - (u + 1))
    linarith [(hstep_spec u).2, (Nat.cast_le.mpr huS : (S : ℝ) ≤ (u : ℝ))]
  · have hsS : S ≤ s := by omega
    rw [seqPartialSum_merge_of_odd a hip0 hiq0 heven_p heven_q hodd_p hodd_q (ht_def.trans ht)]
    rw [ht, hodd_p s] at hsp
    have hip_eq : ip (2 * s + 1) = topStepIp a (s + 1) := by
      dsimp only [ip]; rw [(by omega : (2 * s + 1 + 1) / 2 = s + 1)]
    have hiq_eq1 : iq (2 * s + 1) = s := by dsimp only [iq]; omega
    have hiq_eq2 : iq (2 * s + 1 + 1) = s + 1 := by dsimp only [iq]; omega
    rw [hip_eq, hiq_eq1, hiq_eq2] at hsp; rw [hip_eq]
    have hq_ge := hanti_qsum (by omega : j - topStepIp a (s + 1) ≤ s + 1)
    linarith [(hstep_spec s).2, (Nat.cast_le.mpr hsS : (S : ℝ) ≤ (s : ℝ))]

/-- Riemann's rearrangement theorem in `EReal`: every conditionally convergable real series admits
a rearrangement whose ordered partial sums converge in `EReal` to any prescribed `s : EReal`
(finite real, `⊤`, or `⊥`). -/
theorem IsConditionallyConvergable.exists_rearrangement_hasExtendedSeqSum {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) (s : EReal) :
    ∃ b : ℕ → ℝ, IsRearrangement a b ∧ HasExtendedSeqSum b s := by
  induction s using EReal.rec with
  | bot =>
    obtain ⟨b', hrear, htop⟩ := exists_rearrangement_hasExtendedSeqSum_top ha.neg
    obtain ⟨τ, hτ⟩ := isRearrangement_iff.mp hrear
    refine ⟨fun m ↦ -b' m, isRearrangement_iff.mpr ⟨τ, fun m ↦ ?_⟩, ?_⟩
    · rw [hτ m, neg_neg]
    · simpa only [EReal.neg_top] using htop.neg
  | coe r =>
    obtain ⟨b, hrear, hr⟩ := ha.exists_rearrangement_hasSeqSum r
    exact ⟨b, hrear, hasExtendedSeqSum_coe_iff.mpr hr⟩
  | top =>
    exact exists_rearrangement_hasExtendedSeqSum_top ha

/-- Riemann's rearrangement theorem in `EReal` for conditionally convergent real series. -/
theorem IsConditionallyConvergent.exists_rearrangement_hasExtendedSeqSum {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) (s : EReal) :
    ∃ b : ℕ → ℝ, IsRearrangement a b ∧ HasExtendedSeqSum b s :=
  ha.isConditionallyConvergable.exists_rearrangement_hasExtendedSeqSum s

/-- Riemann's rearrangement theorem for finite real targets for conditionally convergent real
series. -/
theorem IsConditionallyConvergent.exists_rearrangement_hasSeqSum {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) (r : ℝ) :
    ∃ b : ℕ → ℝ, IsRearrangement a b ∧ HasSeqSum b r :=
  ha.isConditionallyConvergable.exists_rearrangement_hasSeqSum r

/-- The set of real sequential sums achieved by rearrangements of a conditionally convergable real
series is all of `ℝ`. -/
theorem IsConditionallyConvergable.rearrangementSumSet_eq_univ {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    rearrangementSumSet a = Set.univ :=
  Set.eq_univ_of_forall fun r ↦ by
    rw [rearrangementSumSet_def, Set.mem_ofPred_eq]
    exact ha.exists_rearrangement_hasSeqSum r

/-- The set of real sequential sums achieved by rearrangements of a conditionally convergent real
series is all of `ℝ`. -/
theorem IsConditionallyConvergent.rearrangementSumSet_eq_univ {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    rearrangementSumSet a = Set.univ :=
  ha.isConditionallyConvergable.rearrangementSumSet_eq_univ

/-- Conditional convergence is not invariant under rearrangements: there exists a conditionally
convergent real series with a rearrangement whose partial sums fail to converge to a finite real
limit. -/
theorem exists_isConditionallyConvergent_and_rearrangement_not_isSeqSummable :
    ∃ a b : ℕ → ℝ, IsConditionallyConvergent a ∧ IsRearrangement a b ∧ ¬ IsSeqSummable b := by
  obtain ⟨b, hrear, htop⟩ :=
    isConditionallyConvergent_pairedAltHarmonic.exists_rearrangement_hasExtendedSeqSum ⊤
  refine ⟨pairedAltHarmonic, b, isConditionallyConvergent_pairedAltHarmonic, hrear, ?_⟩
  rintro ⟨r, hr⟩
  exact EReal.coe_ne_top r ((hasExtendedSeqSum_coe_iff.mpr hr).unique htop)

/-- Conditional convergability strictly generalizes conditional convergence: there exists a
conditionally convergable real series whose partial sums do not converge to a finite real limit. -/
theorem exists_isConditionallyConvergable_and_not_isSeqSummable :
    ∃ a : ℕ → ℝ, IsConditionallyConvergable a ∧ ¬ IsSeqSummable a := by
  obtain ⟨a, b, ha, hrear, hnb⟩ :=
    exists_isConditionallyConvergent_and_rearrangement_not_isSeqSummable
  exact ⟨b, ha.isConditionallyConvergable.of_isRearrangement hrear, hnb⟩

/-! ### 4. Rearrangement characterization of conditional convergability -/

/-- A real series is conditionally convergable if and only if some rearrangement of it is
conditionally convergent. -/
theorem isConditionallyConvergable_iff_exists_rearrangement_isConditionallyConvergent
    {a : ℕ → ℝ} :
    IsConditionallyConvergable a ↔
      ∃ b : ℕ → ℝ, IsRearrangement a b ∧ IsConditionallyConvergent b := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hrear, hb⟩ ↦ hb.isConditionallyConvergable.of_isRearrangement
    hrear.symm⟩
  obtain ⟨b, hrear, hb0⟩ := ha.exists_rearrangement_hasSeqSum 0
  have hb_cc := ha.of_isRearrangement hrear
  exact ⟨b, hrear,
    (isConditionallyConvergent_iff_of_isSeqSummable hb0.isSeqSummable).mpr ⟨hb_cc.2.1, hb_cc.2.2⟩⟩

/-! ### 5. Splitting lemma for conditionally convergable series -/

private theorem exists_cutoff_step_of_not_summable {β : ℕ → ℝ}
    (hβ : ∀ m, 0 ≤ β m) (hnsum : ¬ Summable β) (N : ℕ) :
    ∃ M : ℕ, N < M ∧ 1 ≤ ∑ m ∈ Finset.Ico N M, β m := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hβ).mp hnsum)
    ((∑ m ∈ Finset.range N, β m) + 1))
  let M := max M₀ (N + 1)
  have hNM : N < M := by omega
  have hbound := hM₀ M (le_max_left _ _)
  rw [← Finset.sum_range_add_sum_Ico β hNM.le] at hbound
  exact ⟨M, hNM, by linarith⟩

private noncomputable def splitCutoff (β : ℕ → ℝ) (hβ : ∀ m, 0 ≤ β m)
    (hnsum : ¬ Summable β) : ℕ → ℕ
  | 0 => 0
  | u + 1 => Classical.choose
      (exists_cutoff_step_of_not_summable hβ hnsum (splitCutoff β hβ hnsum u))

private theorem exists_partition_infinite_not_summable_of_nonneg {β : ℕ → ℝ}
    (hβ : ∀ m, 0 ≤ β m) (hnsum : ¬ Summable β) :
    ∃ J : ℕ → Set ℕ, Pairwise (Disjoint on J) ∧ (⋃ t : ℕ, J t) = Set.univ ∧
      (∀ t : ℕ, (J t).Infinite) ∧
      ∀ t : ℕ, ¬ Summable (fun k ↦ β (Nat.nth (· ∈ J t) k)) := by
  let cut := splitCutoff β hβ hnsum
  have hcut_spec : ∀ u : ℕ,
      cut u < cut (u + 1) ∧ 1 ≤ ∑ m ∈ Finset.Ico (cut u) (cut (u + 1)), β m := fun u ↦
    Classical.choose_spec (exists_cutoff_step_of_not_summable hβ hnsum (cut u))
  have hcut_sm : StrictMono cut := strictMono_nat_of_lt_succ fun u ↦ (hcut_spec u).1
  let J : ℕ → Set ℕ := fun t ↦ ⋃ s : ℕ, Set.Ico (cut (Nat.pair t s)) (cut (Nat.pair t s + 1))
  have hblock_disj : ∀ {u₁ u₂ m : ℕ},
      m ∈ Set.Ico (cut u₁) (cut (u₁ + 1)) → m ∈ Set.Ico (cut u₂) (cut (u₂ + 1)) → u₁ = u₂ := by
    intro u₁ u₂ m hm₁ hm₂
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hlt
    · exact absurd (hm₁.2.trans_le ((hcut_sm.monotone hlt).trans hm₂.1)) (lt_irrefl m)
    · rfl
    · exact absurd (hm₂.2.trans_le ((hcut_sm.monotone hlt).trans hm₁.1)) (lt_irrefl m)
  have hdisj : Pairwise (Disjoint on J) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hm₁ hm₂ ↦ by
    obtain ⟨_, hs₁⟩ := Set.mem_iUnion.mp hm₁; obtain ⟨_, hs₂⟩ := Set.mem_iUnion.mp hm₂
    exact hne (Nat.pair_eq_pair.mp (hblock_disj hs₁ hs₂)).1
  have hunion : (⋃ t : ℕ, J t) = Set.univ := Set.eq_univ_of_forall fun m ↦ by
    classical
    have hex : ∃ u : ℕ, m < cut (u + 1) := ⟨m, hcut_sm.id_le (m + 1)⟩
    let u := Nat.find hex
    have hu_ge : cut u ≤ m := by
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · rw [hu0]; exact Nat.zero_le m
      · obtain ⟨u', hu'⟩ := Nat.exists_eq_add_one.mpr hupos
        have hmin := Nat.find_min hex (by omega : u' < u)
        rw [hu']; omega
    have hm_u : m ∈ Set.Ico (cut u) (cut (u + 1)) := ⟨hu_ge, Nat.find_spec hex⟩
    rw [← Nat.pair_unpair u] at hm_u
    exact Set.mem_iUnion.mpr ⟨(Nat.unpair u).1, Set.mem_iUnion.mpr ⟨(Nat.unpair u).2, hm_u⟩⟩
  have hinf : ∀ t : ℕ, (J t).Infinite := fun t ↦ Set.infinite_of_injective_forall_mem
    (f := fun s ↦ cut (Nat.pair t s))
    (fun _ _ heq ↦ (Nat.pair_eq_pair.mp (hcut_sm.injective heq)).2)
    (fun s ↦ Set.mem_iUnion.mpr ⟨s, le_rfl, (hcut_spec (Nat.pair t s)).1⟩)
  refine ⟨J, hdisj, hunion, hinf, fun t hsum ↦ ?_⟩
  classical
  obtain ⟨F, hF⟩ := (summable_iff_vanishing_norm.mp hsum) 1 zero_lt_one
  let s := F.sup (Nat.nth (· ∈ J t)) + 1
  let A := Finset.Ico (cut (Nat.pair t s)) (cut (Nat.pair t s + 1))
  let T := A.image (Nat.count (· ∈ J t))
  have hsub_J : ∀ m ∈ A, m ∈ J t := fun m hm ↦ Set.mem_iUnion.mpr ⟨s, Finset.mem_Ico.mp hm⟩
  have hdisj_TF : Disjoint T F := Finset.disjoint_left.mpr fun k hkT hkF ↦ by
    obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp hkT
    have hle_sup : m ≤ F.sup (Nat.nth (· ∈ J t)) := by
      simpa only [Nat.nth_count (hsub_J m hmA)] using Finset.le_sup (f := Nat.nth (· ∈ J t)) hkF
    have hs_le := (Nat.right_le_pair t s).trans (hcut_sm.id_le (Nat.pair t s))
    have hcut_le := (Finset.mem_Ico.mp hmA).1
    omega
  have hinj_A : Set.InjOn (Nat.count (· ∈ J t)) (A : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    calc m₁ = Nat.nth (· ∈ J t) (Nat.count (· ∈ J t) m₁) := (Nat.nth_count (hsub_J m₁ hm₁)).symm
      _ = Nat.nth (· ∈ J t) (Nat.count (· ∈ J t) m₂) := by rw [heq]
      _ = m₂ := Nat.nth_count (hsub_J m₂ hm₂)
  have hsum_T : ∑ k ∈ T, β (Nat.nth (· ∈ J t) k) = ∑ m ∈ A, β m := by
    rw [Finset.sum_image hinj_A]
    exact Finset.sum_congr rfl fun m hmA ↦ by rw [Nat.nth_count (hsub_J m hmA)]
  have hlt1 : ‖∑ k ∈ T, β (Nat.nth (· ∈ J t) k)‖ < 1 := hF T hdisj_TF
  rw [Real.norm_eq_abs, hsum_T] at hlt1
  linarith [(hcut_spec (Nat.pair t s)).2, le_abs_self (∑ m ∈ A, β m)]

/-- Splitting lemma: for every conditionally convergable real series `a`, `ℕ` decomposes into
countably many pairwise disjoint infinite subsets `I t` (`t : ℕ`) such that along each `I t` the
subseries enumerated in increasing order via `Nat.nth` remains conditionally convergable. -/
theorem exists_partition_infinite_isConditionallyConvergable {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    ∃ I : ℕ → Set ℕ, Pairwise (Disjoint on I) ∧ (⋃ t : ℕ, I t) = Set.univ ∧
      (∀ t : ℕ, (I t).Infinite) ∧
      ∀ t : ℕ, IsConditionallyConvergable (fun k ↦ a (Nat.nth (· ∈ I t) k)) := by
  have hP_inf := nonnegSet_infinite ha
  have hN_inf := negSet_infinite ha
  have hβP_nonneg : ∀ k, 0 ≤ posTerms a (nthNonneg a k) := fun _ ↦ posTerms_nonneg a _
  have hβP_eq : (fun k ↦ posTerms a (nthNonneg a k)) = nonnegSubseq a := funext fun k ↦ by
    have hk : 0 ≤ a (nthNonneg a k) := nonnegSubseq_nonneg ha k
    rw [posTerms_eq_max, max_eq_left hk]; rfl
  have hβP_nsum : ¬ Summable (fun k ↦ posTerms a (nthNonneg a k)) := by
    rw [hβP_eq, ← hasExtendedSeqSum_top_iff_not_summable (nonnegSubseq_nonneg ha),
      hasExtendedSeqSum_top_iff]
    exact tendsto_seqPartialSum_nonnegSubseq_atTop ha
  have hβN_nonneg : ∀ k, 0 ≤ -negTerms a (nthNeg a k) :=
    fun _ ↦ neg_nonneg.mpr (negTerms_nonpos a _)
  have hβN_eq : (fun k ↦ -negTerms a (nthNeg a k)) = fun k ↦ -negSubseq a k := funext fun k ↦ by
    have hk : a (nthNeg a k) < 0 := negSubseq_neg ha k
    rw [negTerms_eq_min, min_eq_left hk.le]; rfl
  have hβN_nsum : ¬ Summable (fun k ↦ -negTerms a (nthNeg a k)) := by
    rw [hβN_eq, ← hasExtendedSeqSum_top_iff_not_summable
      (fun k ↦ neg_nonneg.mpr (negSubseq_neg ha k).le), hasExtendedSeqSum_top_iff]
    exact (Filter.tendsto_neg_atBot_atTop.comp (tendsto_seqPartialSum_negSubseq_atBot ha)).congr
      fun n ↦ by rw [Function.comp_apply, ← seqPartialSum_neg]
  obtain ⟨JP, hJP_disj, hJP_union, hJP_inf, hJP_nsum⟩ :=
    exists_partition_infinite_not_summable_of_nonneg hβP_nonneg hβP_nsum
  obtain ⟨JN, hJN_disj, hJN_union, hJN_inf, hJN_nsum⟩ :=
    exists_partition_infinite_not_summable_of_nonneg hβN_nonneg hβN_nsum
  let Pt : ℕ → Set ℕ := fun t ↦ nthNonneg a '' JP t
  let Nt : ℕ → Set ℕ := fun t ↦ nthNeg a '' JN t
  let I : ℕ → Set ℕ := fun t ↦ Pt t ∪ Nt t
  have hPt_sub : ∀ t m, m ∈ Pt t → 0 ≤ a m := by
    intro t m ⟨k, _, hk⟩; rw [← hk]; exact nonnegSubseq_nonneg ha k
  have hNt_sub : ∀ t m, m ∈ Nt t → a m < 0 := by
    intro t m ⟨k, _, hk⟩; rw [← hk]; exact negSubseq_neg ha k
  have hPt_inf : ∀ t, (Pt t).Infinite :=
    fun t ↦ (hJP_inf t).image (Nat.nth_injective hP_inf).injOn
  have hNt_inf : ∀ t, (Nt t).Infinite :=
    fun t ↦ (hJN_inf t).image (Nat.nth_injective hN_inf).injOn
  have hIt_inf : ∀ t, (I t).Infinite := fun t ↦ (hPt_inf t).mono Set.subset_union_left
  refine ⟨I, ?_, ?_, hIt_inf, fun t ↦ ?_⟩
  · intro t₁ t₂ hne
    refine Set.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    rcases hm₁ with ⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩ <;>
      rcases hm₂ with ⟨k₂, hk₂, heq⟩ | ⟨k₂, hk₂, heq⟩
    · exact Set.disjoint_left.mp (hJP_disj hne) hk₁ (Nat.nth_injective hP_inf heq ▸ hk₂)
    · have hge : 0 ≤ a (nthNonneg a k₁) := nonnegSubseq_nonneg ha k₁
      have hlt : a (nthNeg a k₂) < 0 := negSubseq_neg ha k₂
      rw [heq] at hlt; linarith
    · have hlt : a (nthNeg a k₁) < 0 := negSubseq_neg ha k₁
      have hge : 0 ≤ a (nthNonneg a k₂) := nonnegSubseq_nonneg ha k₂
      rw [heq] at hge; linarith
    · exact Set.disjoint_left.mp (hJN_disj hne) hk₁ (Nat.nth_injective hN_inf heq ▸ hk₂)
  · refine Set.eq_univ_of_forall fun m ↦ ?_
    by_cases hm : 0 ≤ a m
    · have hm_range : m ∈ Set.range (Nat.nth (fun n ↦ 0 ≤ a n)) := by
        rw [Nat.range_nth_of_infinite hP_inf]; exact hm
      obtain ⟨k, hk⟩ := hm_range
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hJP_union.symm ▸ Set.mem_univ k)
      exact Set.mem_iUnion.mpr ⟨t, Or.inl ⟨k, ht, hk⟩⟩
    · have hm_range : m ∈ Set.range (Nat.nth (fun n ↦ a n < 0)) := by
        rw [Nat.range_nth_of_infinite hN_inf]; exact lt_of_not_ge hm
      obtain ⟨k, hk⟩ := hm_range
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hJN_union.symm ▸ Set.mem_univ k)
      exact Set.mem_iUnion.mpr ⟨t, Or.inr ⟨k, ht, hk⟩⟩
  · rw [isConditionallyConvergable_iff]
    have hrange_I : Set.range (Nat.nth (· ∈ I t)) = I t := Nat.range_nth_of_infinite (hIt_inf t)
    refine ⟨ha.1.comp (Nat.nth_strictMono (hIt_inf t)).tendsto_atTop, ?_, ?_⟩
    · rw [hasExtendedSeqSum_posTerms_top_iff_not_summable]
      intro hsum_pos
      have hpred_P : (fun i ↦ Nat.nth (fun n ↦ 0 ≤ a n) i ∈ Pt t) = (· ∈ JP t) :=
        funext fun i ↦ propext ⟨fun ⟨j, hj, hij⟩ ↦ Nat.nth_injective hP_inf hij ▸ hj,
          fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hnth_Pt : ∀ j, Nat.nth (· ∈ Pt t) j = nthNonneg a (Nat.nth (· ∈ JP t) j) := fun j ↦ by
        have hc := Nat.nth_comp_of_strictMono (n := j) (p := (· ∈ Pt t))
          (Nat.nth_strictMono hP_inf)
          (fun m hm ↦ by rw [Nat.range_nth_of_infinite hP_inf]; exact hPt_sub t m hm)
          (fun hf ↦ absurd hf (hPt_inf t))
        rw [hpred_P] at hc; exact hc.symm
      let gP : ℕ → ℕ := Nat.nth (fun k ↦ Nat.nth (· ∈ I t) k ∈ Pt t)
      have himg_P : Nat.nth (· ∈ I t) '' {k : ℕ | Nat.nth (· ∈ I t) k ∈ Pt t} = Pt t := by
        ext m; refine ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ?_⟩
        have hm_range : m ∈ Set.range (Nat.nth (· ∈ I t)) := by
          rw [hrange_I]; exact Set.subset_union_left hm
        obtain ⟨k, rfl⟩ := hm_range; exact ⟨k, hm, rfl⟩
      have hsub_P_inf : {k : ℕ | Nat.nth (· ∈ I t) k ∈ Pt t}.Infinite := by
        have h1 : (Nat.nth (· ∈ I t) '' {k : ℕ | Nat.nth (· ∈ I t) k ∈ Pt t}).Infinite := by
          rw [himg_P]; exact hPt_inf t
        exact h1.of_image _
      have hgP_eq : ∀ j, Nat.nth (· ∈ I t) (gP j) = Nat.nth (· ∈ Pt t) j := fun j ↦
        Nat.nth_comp_of_strictMono (n := j) (p := (· ∈ Pt t))
          (Nat.nth_strictMono (hIt_inf t))
          (fun m hm ↦ by rw [hrange_I]; exact Set.subset_union_left hm)
          (fun hf ↦ absurd hf (hPt_inf t))
      have hcomp : (posTerms (fun k ↦ a (Nat.nth (· ∈ I t) k)) ∘ gP) =
          fun j ↦ posTerms a (nthNonneg a (Nat.nth (· ∈ JP t) j)) := by
        ext j; rw [Function.comp_apply, posTerms_def, posTerms_def, hgP_eq j, hnth_Pt j]
      exact hJP_nsum t (hcomp ▸ hsum_pos.comp_injective (Nat.nth_strictMono hsub_P_inf).injective)
    · rw [hasExtendedSeqSum_negTerms_bot_iff_not_summable]
      intro hsum_neg
      have hpred_N : (fun i ↦ Nat.nth (fun n ↦ a n < 0) i ∈ Nt t) = (· ∈ JN t) :=
        funext fun i ↦ propext ⟨fun ⟨j, hj, hij⟩ ↦ Nat.nth_injective hN_inf hij ▸ hj,
          fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hnth_Nt : ∀ j, Nat.nth (· ∈ Nt t) j = nthNeg a (Nat.nth (· ∈ JN t) j) := fun j ↦ by
        have hc := Nat.nth_comp_of_strictMono (n := j) (p := (· ∈ Nt t))
          (Nat.nth_strictMono hN_inf)
          (fun m hm ↦ by rw [Nat.range_nth_of_infinite hN_inf]; exact hNt_sub t m hm)
          (fun hf ↦ absurd hf (hNt_inf t))
        rw [hpred_N] at hc; exact hc.symm
      let gN : ℕ → ℕ := Nat.nth (fun k ↦ Nat.nth (· ∈ I t) k ∈ Nt t)
      have himg_N : Nat.nth (· ∈ I t) '' {k : ℕ | Nat.nth (· ∈ I t) k ∈ Nt t} = Nt t := by
        ext m; refine ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ?_⟩
        have hm_range : m ∈ Set.range (Nat.nth (· ∈ I t)) := by
          rw [hrange_I]; exact Set.subset_union_right hm
        obtain ⟨k, rfl⟩ := hm_range; exact ⟨k, hm, rfl⟩
      have hsub_N_inf : {k : ℕ | Nat.nth (· ∈ I t) k ∈ Nt t}.Infinite := by
        have h1 : (Nat.nth (· ∈ I t) '' {k : ℕ | Nat.nth (· ∈ I t) k ∈ Nt t}).Infinite := by
          rw [himg_N]; exact hNt_inf t
        exact h1.of_image _
      have hgN_eq : ∀ j, Nat.nth (· ∈ I t) (gN j) = Nat.nth (· ∈ Nt t) j := fun j ↦
        Nat.nth_comp_of_strictMono (n := j) (p := (· ∈ Nt t))
          (Nat.nth_strictMono (hIt_inf t))
          (fun m hm ↦ by rw [hrange_I]; exact Set.subset_union_right hm)
          (fun hf ↦ absurd hf (hNt_inf t))
      have hcomp : ((fun k ↦ -negTerms (fun l ↦ a (Nat.nth (· ∈ I t) l)) k) ∘ gN) =
          fun j ↦ -negTerms a (nthNeg a (Nat.nth (· ∈ JN t) j)) := by
        ext j; rw [Function.comp_apply, negTerms_def, negTerms_def, hgN_eq j, hnth_Nt j]
      exact hJN_nsum t
        (hcomp ▸ hsum_neg.neg.comp_injective (Nat.nth_strictMono hsub_N_inf).injective)

/-- Countable grid reindexing form of the splitting lemma: every conditionally convergable real
series `a` admits a bijection `e : ℕ × ℕ ≃ ℕ` such that each row `k ↦ a (e (t, k))` is
conditionally convergable. -/
theorem IsConditionallyConvergable.exists_prod_equiv_isConditionallyConvergable {a : ℕ → ℝ}
    (ha : IsConditionallyConvergable a) :
    ∃ e : ℕ × ℕ ≃ ℕ, ∀ t : ℕ, IsConditionallyConvergable (fun k ↦ a (e (t, k))) := by
  obtain ⟨I, hdisj, hunion, hinf, hcc⟩ := exists_partition_infinite_isConditionallyConvergable ha
  let f : ℕ × ℕ → ℕ := fun p ↦ Nat.nth (· ∈ I p.1) p.2
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [f] at heq
      have hm₁ : Nat.nth (· ∈ I t₁) k₁ ∈ I t₁ := Nat.nth_mem_of_infinite (hinf t₁) k₁
      have hm₂ : Nat.nth (· ∈ I t₂) k₂ ∈ I t₂ := Nat.nth_mem_of_infinite (hinf t₂) k₂
      rw [heq] at hm₁
      have ht : t₁ = t₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hm₁ hm₂
      subst ht
      exact Prod.ext rfl (Nat.nth_injective (hinf t₁) heq)
    · classical
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ m)
      exact ⟨(t, Nat.count (· ∈ I t) m), Nat.nth_count ht⟩
  exact ⟨Equiv.ofBijective f hbij, fun t ↦ hcc t⟩

end Papers.arxiv_1111_1384

end
