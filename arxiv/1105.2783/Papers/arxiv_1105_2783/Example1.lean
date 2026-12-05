module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhua Sun, Hui Li, Zilong Wang, Tongjiang
   Yan, "$p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho
   type", arXiv:1105.2783 (v1), https://arxiv.org/abs/1105.2783. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1105_2783.Example1ChunksA
public import Papers.arxiv_1105_2783.Example1ChunksB

/-!
# Example 1 Cross-Correlation Distribution and Remark 2 Sharpness

This module completes the formalization of Example 1 (`main.tex:347-359`) and Remark 2
(`main.tex:343-346`) on the field $\mathrm{GF}(3^6)$ constructed in `Example1Field`:

- Across the $728$ shifts $0 \le \tau \le 727$, the cross-correlation $C_{339}(\tau)$ takes all
  six values of Theorem 2 with exact multiplicities (`example1_six_valued_distribution`):
  $-28$ ($246$ times), $-1$ ($284$ times), $26$ ($144$ times), $53$ ($42$ times),
  $80$ ($3$ times), and $107$ ($9$ times).
- Consequently, the upper bound of six cross-correlation values in Theorem 2 is sharp
  (`exists_six_distinct_crossCorrelation_values`).

## Source correspondence

- `main.tex`, Remark 2 (`lines 343–346`) and Example 1
  (`lines 347–359`).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1105_2783

attribute [local irreducible] lookupTrace corrCounts corrDiffNat

private lemma trace_zmod3_self (u : ZMod 3) :
    @Algebra.trace (ZMod 3) (ZMod 3) _ _ (ZMod.algebra (ZMod 3) 3) u = u := by
  have hcard := @Module.card_eq_pow_finrank (ZMod 3) (ZMod 3) _ _
    (ZMod.algebra (ZMod 3) 3).toModule _ _
  rw [ZMod.card] at hcard
  have hfr : @Module.finrank (ZMod 3) (ZMod 3) _ _
      (ZMod.algebra (ZMod 3) 3).toModule = 1 :=
    Nat.pow_right_injective (by decide : 2 ≤ 3) (hcard.symm.trans (pow_one 3).symm)
  have h := FiniteField.algebraMap_trace_zmod_eq_sum_pow 3 u
  rw [hfr, Finset.sum_range_one, pow_zero, pow_one] at h
  set y := @Algebra.trace (ZMod 3) (ZMod 3) _ _ (ZMod.algebra (ZMod 3) 3) u
  have hy : @algebraMap (ZMod 3) (ZMod 3) _ _ (ZMod.algebra (ZMod 3) 3) y = y := by
    rw [← ZMod.natCast_zmod_val y, map_natCast]
  exact hy.symm.trans h

private lemma checkOrbitList_append (xs ys : List (ℕ × ℕ)) :
    checkOrbitList (xs ++ ys) =
      ((checkOrbitList xs).1 && (checkOrbitList ys).1,
       addHist6 (checkOrbitList xs).2 (checkOrbitList ys).2) := by
  induction xs with
  | nil => simp [addHist6_def]
  | cons p rest ih =>
    rcases p with ⟨r, sz⟩
    rw [List.cons_append, checkOrbitList_cons, checkOrbitList_cons, ih]
    dsimp only
    refine Prod.ext ?_ ?_
    · cases (checkOrbitList rest).1 <;>
        cases (corrCounts r).2.1 == (corrCounts r).2.2 <;>
        cases (checkOrbitList ys).1 <;> rfl
    · simp only [addHist6_def]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
        · split_ifs <;> simp <;> omega

private lemma checkOrbitList_ok :
    checkOrbitList orbitList = (true, (246, 284, 144, 42, 3, 9)) := by
  rw [orbitList_def]
  simp only [List.append_assoc]
  rw [checkOrbitList_append, checkOrbitList_append, checkOrbitList_append,
    checkOrbitList_append, checkOrbitList_append, checkOrbitList_append,
    checkOrbitList_append,
    checkOrbitChunk0_ok, checkOrbitChunk1_ok, checkOrbitChunk2_ok, checkOrbitChunk3_ok,
    checkOrbitChunk4_ok, checkOrbitChunk5_ok, checkOrbitChunk6_ok, checkOrbitChunk7_ok]
  rfl

private lemma checkOrbitList_spec (xs : List (ℕ × ℕ)) :
    ((checkOrbitList xs).1 = true → ∀ p ∈ xs, (corrCounts p.1).2.1 = (corrCounts p.1).2.2) ∧
    (checkOrbitList xs).2 =
      (((xs.filter (fun p ↦ decide (corrDiffInt p.1 = -28))).map Prod.snd).sum,
       ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = -1))).map Prod.snd).sum,
       ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = 26))).map Prod.snd).sum,
       ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = 53))).map Prod.snd).sum,
       ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = 80))).map Prod.snd).sum,
       ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = 107))).map Prod.snd).sum) := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨r, sz⟩
    obtain ⟨ih_ok, ih_cnt⟩ := ih
    rw [checkOrbitList_cons]
    have hv : (corrCounts r).1 - ((corrCounts r).2.1 : ℤ) = corrDiffInt r :=
      (corrDiffInt_def r).symm
    dsimp only
    rw [hv, ih_cnt]
    refine ⟨?_, ?_⟩
    · intro hok q hq
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rw [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact hok.2
      · exact ih_ok hok.1 q hmem
    · simp only [List.filter_cons, decide_eq_true_eq]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
        · split_ifs <;> simp [Nat.add_comm]

private lemma orbitRep_counts_ok {p : ℕ × ℕ} (hp : p ∈ orbitList) :
    (corrCounts p.1).2.1 = (corrCounts p.1).2.2 := by
  have hok : (checkOrbitList orbitList).1 = true := congrArg Prod.fst checkOrbitList_ok
  exact (checkOrbitList_spec orbitList).1 hok p hp

private lemma traceAddChar_three_sum_eq_zero :
    FiniteField.traceAddChar 3 (ZMod 3) 0 +
    FiniteField.traceAddChar 3 (ZMod 3) 1 +
    FiniteField.traceAddChar 3 (ZMod 3) 2 = 0 := by
  set ω : ℂ := FiniteField.traceAddChar 3 (ZMod 3) 1
  have h0 : FiniteField.traceAddChar 3 (ZMod 3) 0 = 1 :=
    AddChar.map_zero_eq_one (FiniteField.traceAddChar 3 (ZMod 3))
  have h2 : FiniteField.traceAddChar 3 (ZMod 3) 2 = ω ^ 2 := by
    have h11 : (2 : ZMod 3) = 1 + 1 := rfl
    rw [h11, AddChar.map_add_eq_mul]
    ring
  have h3 : ω ^ 3 = 1 := by
    have h111 : (1 + 1 + 1 : ZMod 3) = 0 := rfl
    have hm := congrArg (FiniteField.traceAddChar 3 (ZMod 3)) h111
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h0] at hm
    calc
      ω ^ 3 = ω * ω * ω := by ring
      _ = 1 := hm
  have hne1 : ω ≠ 1 := by
    change FiniteField.traceAddChar 3 (ZMod 3) 1 ≠ 1
    rw [ne_eq, FiniteField.traceAddChar_eq_one_iff, trace_zmod3_self]
    exact one_ne_zero
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    calc
      (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h3
  rw [h0, h2]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private lemma sum_range_ite_eq_card_mul (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (z : ℂ) :
    (∑ t ∈ Finset.range n, if P t then z else 0) = (((Finset.range n).filter P).card : ℂ) * z := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma crossCorrelation_orbitRep_eq_corrDiffInt {p : ℕ × ℕ} (hp : p ∈ orbitList) :
    crossCorrelation 3 example1Alpha 339 p.1 = (corrDiffInt p.1 : ℂ) := by
  rw [crossCorrelation_apply, PaperLib.FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar,
    card_example1Field]
  have hper : 3 ^ (2 * 3) - 1 = 728 := by decide
  rw [hper]
  have hcounts_raw := corrCounts_spec p.1
  generalize hN : (728 : ℕ) = N at hcounts_raw ⊢
  set S0 := (Finset.range N).filter (fun t ↦ corrDiffNat p.1 t = 0)
  set S1 := (Finset.range N).filter (fun t ↦ corrDiffNat p.1 t = 1)
  set S2 := (Finset.range N).filter (fun t ↦ corrDiffNat p.1 t = 2)
  have hcounts : corrCounts p.1 = (S0.card, S1.card, S2.card) := hcounts_raw
  have hS12 : S1.card = S2.card := by
    have h := orbitRep_counts_ok hp
    rw [hcounts] at h
    exact h
  have hdiff_eq : (corrDiffInt p.1 : ℂ) = (S0.card : ℂ) - (S1.card : ℂ) := by
    rw [corrDiffInt_def, hcounts]
    push_cast
    ring
  have hsum_eq :
      ∑ t ∈ Finset.range N,
        FiniteField.traceAddChar 3 Example1Field
          (example1Alpha ^ (t + p.1) - example1Alpha ^ (339 * t)) =
      ∑ t ∈ Finset.range N,
        FiniteField.traceAddChar 3 (ZMod 3)
          (mSequence 3 example1Alpha (t + p.1) - mSequence 3 example1Alpha (339 * t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply, map_sub,
      ← mSequence_apply, ← mSequence_apply, trace_zmod3_self]
  rw [hsum_eq]
  have hpart : ∑ t ∈ Finset.range N,
      FiniteField.traceAddChar 3 (ZMod 3)
        (mSequence 3 example1Alpha (t + p.1) - mSequence 3 example1Alpha (339 * t)) =
      (S0.card : ℂ) * FiniteField.traceAddChar 3 (ZMod 3) 0 +
      (S1.card : ℂ) * FiniteField.traceAddChar 3 (ZMod 3) 1 +
      (S2.card : ℂ) * FiniteField.traceAddChar 3 (ZMod 3) 2 := by
    have hrew : ∀ t ∈ Finset.range N,
        FiniteField.traceAddChar 3 (ZMod 3)
          (mSequence 3 example1Alpha (t + p.1) - mSequence 3 example1Alpha (339 * t)) =
        (if corrDiffNat p.1 t = 0 then FiniteField.traceAddChar 3 (ZMod 3) 0 else 0) +
        (if corrDiffNat p.1 t = 1 then FiniteField.traceAddChar 3 (ZMod 3) 1 else 0) +
        (if corrDiffNat p.1 t = 2 then FiniteField.traceAddChar 3 (ZMod 3) 2 else 0) := by
      intro t _
      rw [mSequence_example1_eq_lookupTrace, mSequence_example1_eq_lookupTrace,
        ← corrDiffNat_cast p.1 t]
      have hlt1 : lookupTrace ((t + p.1) % 728) < 3 := lookupTrace_mod_lt_three (t + p.1)
      have hlt2 : lookupTrace ((339 * t) % 728) < 3 := lookupTrace_mod_lt_three (339 * t)
      have hv : corrDiffNat p.1 t < 3 := by
        rw [corrDiffNat_def, fastMod3_eq_mod (by omega)]
        exact Nat.mod_lt _ (by decide)
      interval_cases h : corrDiffNat p.1 t <;> simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_range_ite_eq_card_mul, sum_range_ite_eq_card_mul, sum_range_ite_eq_card_mul]
  have htr0 : FiniteField.traceAddChar 3 (ZMod 3) 0 = 1 :=
    AddChar.map_zero_eq_one (FiniteField.traceAddChar 3 (ZMod 3))
  have htr12 :
      FiniteField.traceAddChar 3 (ZMod 3) 1 + FiniteField.traceAddChar 3 (ZMod 3) 2 = -1 := by
    linear_combination traceAddChar_three_sum_eq_zero - htr0
  rw [hpart, htr0, hS12, hdiff_eq]
  calc
    (S0.card : ℂ) * 1 + (S2.card : ℂ) * FiniteField.traceAddChar 3 (ZMod 3) 1 +
        (S2.card : ℂ) * FiniteField.traceAddChar 3 (ZMod 3) 2 =
      (S0.card : ℂ) + (S2.card : ℂ) *
        (FiniteField.traceAddChar 3 (ZMod 3) 1 + FiniteField.traceAddChar 3 (ZMod 3) 2) := by ring
    _ = (S0.card : ℂ) - (S2.card : ℂ) := by rw [htr12]; ring
    _ = (S0.card : ℂ) - (S1.card : ℂ) := by rw [hS12]

private lemma sub_pow_three_example1 (a b : Example1Field) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  have h3 : (3 : Example1Field) = 0 := CharP.cast_eq_zero Example1Field 3
  calc
    (a - b) ^ 3 = a ^ 3 - b ^ 3 - 3 * a ^ 2 * b + 3 * a * b ^ 2 := by ring
    _ = a ^ 3 - b ^ 3 := by rw [h3]; ring

private lemma crossCorrelation_mod_728 (τ : ℕ) :
    crossCorrelation 3 example1Alpha 339 (τ % 728) =
      crossCorrelation 3 example1Alpha 339 τ := by
  rw [crossCorrelation_apply, crossCorrelation_apply,
    PaperLib.FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar,
    PaperLib.FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar, card_example1Field]
  have hper : 3 ^ (2 * 3) - 1 = 728 := by decide
  rw [hper]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpow : example1Alpha ^ (t + τ % 728) = example1Alpha ^ (t + τ) := by
    rw [pow_add, pow_add, example1Alpha_pow_mod_728]
  rw [hpow]

private lemma crossCorrelation_three_mul (τ : ℕ) :
    crossCorrelation 3 example1Alpha 339 (3 * τ) =
      crossCorrelation 3 example1Alpha 339 τ := by
  rw [crossCorrelation_apply, crossCorrelation_apply,
    PaperLib.FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar,
    PaperLib.FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar, card_example1Field]
  have hper : 3 ^ (2 * 3) - 1 = 728 := by decide
  rw [hper]
  symm
  refine Finset.sum_bij (fun t _ ↦ (3 * t) % 728) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    have hinv : ∀ u < 728, (243 * ((3 * u) % 728)) % 728 = u := by
      intro u hu
      calc
        (243 * ((3 * u) % 728)) % 728 = (243 * (3 * u)) % 728 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((243 * 3) * u) % 728 := by ring_nf
        _ = ((243 * 3) % 728 * (u % 728)) % 728 := Nat.mul_mod _ _ _
        _ = u % 728 := by simp [show (243 * 3) % 728 = 1 from rfl]
        _ = u := Nat.mod_eq_of_lt hu
    rw [← hinv t₁ ht₁, ← hinv t₂ ht₂, heq]
  · intro s hs
    rw [Finset.mem_range] at hs
    refine ⟨(243 * s) % 728, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    calc
      (3 * ((243 * s) % 728)) % 728 = (3 * (243 * s)) % 728 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((243 * 3) * s) % 728 := by ring_nf
      _ = ((243 * 3) % 728 * (s % 728)) % 728 := Nat.mul_mod _ _ _
      _ = s % 728 := by simp [show (243 * 3) % 728 = 1 from rfl]
      _ = s := Nat.mod_eq_of_lt hs
  · intro t _
    have hp1 : example1Alpha ^ ((3 * t) % 728 + 3 * τ) = (example1Alpha ^ (t + τ)) ^ 3 := by
      rw [pow_add, example1Alpha_pow_mod_728, ← pow_add, ← Nat.mul_add, mul_comm 3, pow_mul]
    have hp2 : example1Alpha ^ (339 * ((3 * t) % 728)) = (example1Alpha ^ (339 * t)) ^ 3 := by
      calc
        example1Alpha ^ (339 * ((3 * t) % 728)) =
            (example1Alpha ^ ((3 * t) % 728)) ^ 339 := by rw [mul_comm, pow_mul]
        _ = (example1Alpha ^ (3 * t)) ^ 339 := by rw [example1Alpha_pow_mod_728]
        _ = (example1Alpha ^ (339 * t)) ^ 3 := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
    rw [hp1, hp2, ← sub_pow_three_example1, FiniteField.traceAddChar_pow_char]

private lemma crossCorrelation_iterate_orbitStep (k r : ℕ) :
    crossCorrelation 3 example1Alpha 339 (Nat.iterate orbitStep k r) =
      crossCorrelation 3 example1Alpha 339 r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', orbitStep_def, crossCorrelation_mod_728,
      crossCorrelation_three_mul, ih]

private lemma orbitExpandedList_filter_length (xs : List (ℕ × ℕ))
    (hxs : ∀ p ∈ xs, p ∈ orbitList) (k : ℤ) (z : ℂ) (hkz : (k : ℂ) = z) :
    ((xs.flatMap (fun p ↦ orbitPowers p.2 p.1)).filter
      (fun τ ↦ decide (crossCorrelation 3 example1Alpha 339 τ = z))).length =
    ((xs.filter (fun p ↦ decide (corrDiffInt p.1 = k))).map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
    rw [ih (fun q hq ↦ hxs q (List.mem_cons_of_mem p hq)), orbitPowers_eq_map]
    have hp_mem : p ∈ orbitList := hxs p List.mem_cons_self
    have hall : ∀ m ∈ List.range p.2,
        decide (crossCorrelation 3 example1Alpha 339 (Nat.iterate orbitStep m p.1) = z) =
          decide (corrDiffInt p.1 = k) := by
      intro m _
      rw [decide_eq_decide, crossCorrelation_iterate_orbitStep,
        crossCorrelation_orbitRep_eq_corrDiffInt hp_mem, ← hkz, Int.cast_inj]
    have hflen :
        (((List.range p.2).map (fun m ↦ Nat.iterate orbitStep m p.1)).filter
          (fun τ ↦ decide (crossCorrelation 3 example1Alpha 339 τ = z))).length =
        if decide (corrDiffInt p.1 = k) = true then p.2 else 0 := by
      rw [List.filter_map, List.length_map]
      by_cases hpk : decide (corrDiffInt p.1 = k) = true
      · have hfilt : (List.range p.2).filter
            ((fun τ ↦ decide (crossCorrelation 3 example1Alpha 339 τ = z)) ∘
              fun m ↦ Nat.iterate orbitStep m p.1) = List.range p.2 :=
          List.filter_eq_self.mpr fun m hm ↦ (hall m hm).trans hpk
        rw [hfilt, List.length_range]
        simp [hpk]
      · have hfilt : (List.range p.2).filter
            ((fun τ ↦ decide (crossCorrelation 3 example1Alpha 339 τ = z)) ∘
              fun m ↦ Nat.iterate orbitStep m p.1) = [] :=
          List.filter_eq_nil_iff.mpr fun m hm ↦ by
            dsimp only [Function.comp_apply]
            rw [hall m hm]
            exact hpk
        rw [hfilt, List.length_nil]
        simp [hpk]
    rw [hflen]
    split_ifs <;> simp

private lemma list_sum_ite_one_eq_filter_length (l : List ℕ) (z : ℂ) :
    (l.map (fun τ ↦ if crossCorrelation 3 example1Alpha 339 τ = z then 1 else 0)).sum =
      (l.filter (fun τ ↦ decide (crossCorrelation 3 example1Alpha 339 τ = z))).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : crossCorrelation 3 example1Alpha 339 x = z
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, Nat.add_comm]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]

private lemma card_filter_range_eq_orbitSum (k : ℤ) (z : ℂ) (hkz : (k : ℂ) = z) :
    ((Finset.range 728).filter (fun τ ↦ crossCorrelation 3 example1Alpha 339 τ = z)).card =
      ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = k))).map Prod.snd).sum := by
  have hcard_list :
      ((Finset.range 728).filter (fun τ ↦ crossCorrelation 3 example1Alpha 339 τ = z)).card =
      ((List.range 728).filter (fun τ ↦
        decide (crossCorrelation 3 example1Alpha 339 τ = z))).length := by
    rw [Finset.card_filter]
    exact list_sum_ite_one_eq_filter_length (List.range 728) z
  rw [hcard_list, (range_perm_orbitExpanded.filter _).length_eq]
  exact orbitExpandedList_filter_length orbitList (fun _ h ↦ h) k z hkz

/-- **Example 1 (`main.tex:347-359`)**: For $p = 3$, $n = 6$, $m = 3$, $d = 339$, and $\alpha$ a
root of $f(x) = x^6 + x^5 + 2$ over $\mathrm{GF}(3)$, the cross-correlation function $C_{339}(\tau)$
across $0 \le \tau \le 727$ attains all six values $-1 - 3^3, -1, -1 + 3^3, -1 + 2\cdot 3^3,
-1 + 3\cdot 3^3, -1 + 4\cdot 3^3$ with exact multiplicities $246, 284, 144, 42, 3, 9$. -/
theorem example1_six_valued_distribution :
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1 - (3 : ℂ) ^ 3)).card = 246 ∧
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1)).card = 284 ∧
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1 + (3 : ℂ) ^ 3)).card = 144 ∧
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1 + 2 * (3 : ℂ) ^ 3)).card = 42 ∧
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1 + 3 * (3 : ℂ) ^ 3)).card = 3 ∧
    ((Finset.range 728).filter (fun τ ↦
      crossCorrelation 3 example1Alpha 339 τ = -1 + 4 * (3 : ℂ) ^ 3)).card = 9 := by
  have hcnt := ((checkOrbitList_spec orbitList).2).symm.trans (congrArg Prod.snd checkOrbitList_ok)
  have c0 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = -28))).map Prod.snd).sum = 246 :=
    congrArg Prod.fst hcnt
  have c1 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = -1))).map Prod.snd).sum = 284 :=
    congrArg (fun t ↦ t.2.1) hcnt
  have c2 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = 26))).map Prod.snd).sum = 144 :=
    congrArg (fun t ↦ t.2.2.1) hcnt
  have c3 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = 53))).map Prod.snd).sum = 42 :=
    congrArg (fun t ↦ t.2.2.2.1) hcnt
  have c4 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = 80))).map Prod.snd).sum = 3 :=
    congrArg (fun t ↦ t.2.2.2.2.1) hcnt
  have c5 : ((orbitList.filter (fun p ↦ decide (corrDiffInt p.1 = 107))).map Prod.snd).sum = 9 :=
    congrArg (fun t ↦ t.2.2.2.2.2) hcnt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_range_eq_orbitSum (-28) (-1 - (3 : ℂ) ^ 3) (by norm_num), c0]
  · rw [card_filter_range_eq_orbitSum (-1) (-1) (by norm_num), c1]
  · rw [card_filter_range_eq_orbitSum 26 (-1 + (3 : ℂ) ^ 3) (by norm_num), c2]
  · rw [card_filter_range_eq_orbitSum 53 (-1 + 2 * (3 : ℂ) ^ 3) (by norm_num), c3]
  · rw [card_filter_range_eq_orbitSum 80 (-1 + 3 * (3 : ℂ) ^ 3) (by norm_num), c4]
  · rw [card_filter_range_eq_orbitSum 107 (-1 + 4 * (3 : ℂ) ^ 3) (by norm_num), c5]

/-- **Remark 2 (`main.tex:343-346`)**: The upper bound of six cross-correlation values in
Theorem 2 is sharp: there exist an odd prime $p$, an integer $m \ge 1$, a finite field $F$ of
cardinality $p^{2m}$, and a primitive element $\alpha \in F$ such that the cross-correlation
function of the decimation $d = (p^m - 1)^2 / 2 + 1$ attains six distinct values. -/
theorem exists_six_distinct_crossCorrelation_values :
    ∃ (p m : ℕ) (_ : Fact p.Prime) (_ : Odd p) (_ : 1 ≤ m)
      (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p)
      (_ : Fintype.card F = p ^ (2 * m)) (α : F)
      (_ : IsPrimitiveRoot α (p ^ (2 * m) - 1)),
      ((Finset.range (p ^ (2 * m) - 1)).image
        (fun τ ↦ crossCorrelation p α ((p ^ m - 1) ^ 2 / 2 + 1) τ)).card = 6 := by
  refine ⟨3, 3, ⟨by decide⟩, ⟨1, rfl⟩, by decide,
    Example1Field, inferInstance, inferInstance, inferInstance, card_example1Field,
    example1Alpha, example1Alpha_isPrimitiveRoot, ?_⟩
  have hper : 3 ^ (2 * 3) - 1 = 728 := by decide
  have hdec : (3 ^ 3 - 1) ^ 2 / 2 + 1 = 339 := by decide
  rw [hper, hdec]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := example1_six_valued_distribution
  set S := (Finset.range 728).image (fun τ ↦ crossCorrelation 3 example1Alpha 339 τ)
  have hmem : ∀ {z : ℂ},
      0 < ((Finset.range 728).filter (fun τ ↦ crossCorrelation 3 example1Alpha 339 τ = z)).card →
      z ∈ S := by
    intro z hz
    obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hz
    rw [Finset.mem_filter] at hτ
    exact Finset.mem_image.mpr ⟨τ, hτ.1, hτ.2⟩
  set V : Finset ℂ := {-1 - (3 : ℂ) ^ 3, -1, -1 + (3 : ℂ) ^ 3,
    -1 + 2 * (3 : ℂ) ^ 3, -1 + 3 * (3 : ℂ) ^ 3, -1 + 4 * (3 : ℂ) ^ 3}
  have hsub : V ⊆ S := by
    intro z hz
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem (by omega)
    · exact hmem (by omega)
    · exact hmem (by omega)
    · exact hmem (by omega)
    · exact hmem (by omega)
    · exact hmem (by omega)
  have hsup : S ⊆ V := by
    intro z hz
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hz
    have h6 := sixValuedNiho_crossCorrelation_mem (p := 3) (m := 3) ⟨1, rfl⟩ (by decide)
      (F := Example1Field) card_example1Field (α := example1Alpha) example1Alpha_isPrimitiveRoot τ
    rw [hdec] at h6
    rcases h6 with ⟨j, hj6, hjval⟩
    rw [Finset.mem_range] at hj6
    rw [hjval]
    interval_cases j <;> norm_num [V]
  have heq : S = V := Finset.Subset.antisymm hsup hsub
  rw [heq]
  simp only [V]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    norm_num

end Papers.arxiv_1105_2783
