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
import Papers.arxiv_1112_6047.Preliminaries
import Papers.arxiv_1112_6047.QuotientFramework
import Papers.arxiv_1112_6047.DyadicMaps
import Papers.arxiv_1112_6047.DyadicCounting
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Error Linear Complexity Counting Functions (Lemmas 3.3–3.7 and Theorem 3.1)

This module proves Lemmas 3.3–3.7 and Theorem 3.1 of Zhou–Liu–Liu (`arXiv:1112.6047`),
completely characterizing the counting function $N_2(L)$ (and hence $N_3(L)$) for $2^n$-periodic
binary sequences with linear complexity less than $2^n$, together with the concrete $n = 4$
distribution worked out after Theorem 3.1.

## Main results

- `Papers.arxiv_1112_6047.lemma_3_3_part1`, `lemma_3_3_part2`: Lemma 3.3.
- `Papers.arxiv_1112_6047.lemma_3_4`: Lemma 3.4.
- `Papers.arxiv_1112_6047.lemma_3_5`: Lemma 3.5 ($c = 2^{n-1} - 2^{n-m}$).
- `Papers.arxiv_1112_6047.lemma_3_6`: Lemma 3.6 ($c = 2^{n-1} - 2^{n-m} + x$).
- `Papers.arxiv_1112_6047.lemma_3_7_zero`, `lemma_3_7`: Lemma 3.7 ($L = 0$ and
  $1 \le c \le 2^{r-2} - 1$).
- `Papers.arxiv_1112_6047.theorem_3_1_zero`, `theorem_3_1_branch2`, `theorem_3_1_branch3`,
  `theorem_3_1_branch4`, `theorem_3_1_others`, `theorem_3_1_three_error`: Theorem 3.1 and its
  3-error even-weight consequence.
- `Papers.arxiv_1112_6047.example_theorem_3_1_n4`: The $n = 4$ numerical example and total
  count $2^{15}$.
-/

namespace Papers.arxiv_1112_6047

public section

/-! ### Auxiliary dyadic bit-flip and weight-2 characterizations -/

private lemma rat_choose_two_aux (N : ℕ) : (N.choose 2 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have h : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hq : (2 : ℚ) * ((m + 1).choose 2 : ℚ) = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢
    linarith

/-- Flipping bit `j` of an index `b : Fin (2 ^ n)` produces another index at distance `2 ^ j`. -/
private lemma exists_flip_bit {n j : ℕ} (hj : j < n) (b : Fin (2 ^ n)) :
    ∃ b' : Fin (2 ^ n), (b.1 < b'.1 ∧ b'.1 - b.1 = 2 ^ j) ∨ (b'.1 < b.1 ∧ b.1 - b'.1 = 2 ^ j) := by
  have hpow : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj.le]
  have h2pos : 0 < 2 ^ j := by positivity
  have hdiv : b.1 / 2 ^ j < 2 ^ (n - j) := by
    rw [Nat.div_lt_iff_lt_mul h2pos]
    linarith [b.2]
  have heven_pow : Even (2 ^ (n - j)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n - j by omega)
    rw [hk, Nat.add_comm, pow_succ']
    exact ⟨2 ^ k, by ring⟩
  by_cases hq : Even (b.1 / 2 ^ j)
  · have hq1 : b.1 / 2 ^ j + 1 < 2 ^ (n - j) := by
      rcases hq with ⟨u, hu⟩
      rcases heven_pow with ⟨v, hv⟩
      omega
    have hlt : b.1 + 2 ^ j < 2 ^ n := by
      have hdecomp := Nat.div_add_mod b.1 (2 ^ j)
      have hmod := Nat.mod_lt b.1 h2pos
      have hmul : (b.1 / 2 ^ j + 2) * 2 ^ j ≤ 2 ^ (n - j) * 2 ^ j :=
        Nat.mul_le_mul_right (2 ^ j) (by omega)
      nlinarith
    exact ⟨⟨b.1 + 2 ^ j, hlt⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · have hqpos : 1 ≤ b.1 / 2 ^ j := by
      by_contra h0
      exact hq ⟨0, Nat.lt_one_iff.mp (Nat.not_le.mp h0)⟩
    have hge : 2 ^ j ≤ b.1 := by
      have hdecomp := Nat.div_add_mod b.1 (2 ^ j)
      have hmul : 2 ^ j * 1 ≤ 2 ^ j * (b.1 / 2 ^ j) := Nat.mul_le_mul_left _ hqpos
      omega
    exact ⟨⟨b.1 - 2 ^ j, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩

/-- For any even-weight sequence `e` of weight `≤ 2` and any `j < n`, there exists `e'` of
weight `≤ 2` such that `linearComplexity (e + e') = 2 ^ n - 2 ^ j`. -/
private lemma exists_err_linearComplexity_sub_two_pow {n j : ℕ} (hj : j < n)
    {e : Fin (2 ^ n) → ZMod 2} (hw : hammingNorm e = 0 ∨ hammingNorm e = 2) :
    ∃ e' : Fin (2 ^ n) → ZMod 2,
      hammingNorm e' ≤ 2 ∧ linearComplexity (e + e') = 2 ^ n - 2 ^ j := by
  rcases hw with hw0 | hw2
  · have he0 : e = 0 := hammingNorm_eq_zero.mp hw0
    let a : Fin (2 ^ n) := ⟨0, by positivity⟩
    let b : Fin (2 ^ n) := ⟨2 ^ j, Nat.pow_lt_pow_right (by norm_num) hj⟩
    refine ⟨unitSeq a + unitSeq b, ?_, ?_⟩
    · calc
        hammingNorm (unitSeq a + unitSeq b) ≤
            hammingNorm (unitSeq a) + hammingNorm (unitSeq b) := hammingNorm_add_le_add _ _
        _ = 2 := by rw [hammingNorm_unitSeq, hammingNorm_unitSeq]
    · rw [he0, zero_add]
      exact lemma_2_3 (r := j) (a := 0) (i := a) (j := b) (by dsimp [a, b]; positivity)
        (by dsimp [a, b]; ring)
  · have hcard : (seqSupport e).card = 2 := by rw [card_seqSupport_eq_hammingNorm, hw2]
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hsupp⟩
    have he : e = unitSeq a + unitSeq b := by
      rw [← indicatorSeq_seqSupport e, hsupp, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hab]
    obtain ⟨b', hb'⟩ := exists_flip_bit hj b
    refine ⟨unitSeq a + unitSeq b', ?_, ?_⟩
    · calc
        hammingNorm (unitSeq a + unitSeq b') ≤
            hammingNorm (unitSeq a) + hammingNorm (unitSeq b') := hammingNorm_add_le_add _ _
        _ = 2 := by rw [hammingNorm_unitSeq, hammingNorm_unitSeq]
    · have hsum : e + (unitSeq a + unitSeq b') = unitSeq b + unitSeq b' := by
        rw [he]
        ext x
        simp only [Pi.add_apply]
        have ha2 : unitSeq a x + unitSeq a x = 0 := CharTwo.add_self_eq_zero _
        calc
          unitSeq a x + unitSeq b x + (unitSeq a x + unitSeq b' x)
              = (unitSeq a x + unitSeq a x) + (unitSeq b x + unitSeq b' x) := by ring
          _ = unitSeq b x + unitSeq b' x := by rw [ha2, zero_add]
      rw [hsum]
      rcases hb' with ⟨hlt, hdiff⟩ | ⟨hlt, hdiff⟩
      · exact lemma_2_3 (r := j) (a := 0) hlt (by simpa using hdiff)
      · rw [add_comm]
        exact lemma_2_3 (r := j) (a := 0) hlt (by simpa using hdiff)

/-- No $2^n$-periodic binary sequence with linear complexity $< 2^n$ can have 2-error linear
complexity equal to $2^n - 2^j$ ($0 \le j < n$). -/
theorem countKErrorLinearComplexityLt_two_sub_two_pow {n j : ℕ} (hj : j < n) :
    countKErrorLinearComplexityLt n 2 (2 ^ n - 2 ^ j) = 0 := by
  rw [countKErrorLinearComplexityLt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ ⟨hslt, hkeq⟩
  rcases kErrorLinearComplexity_le_iff.mp hkeq.le with ⟨e, hew, hLle⟩
  have hLeq : linearComplexity (s + e) = 2 ^ n - 2 ^ j := by
    have hge : 2 ^ n - 2 ^ j ≤ linearComplexity (s + e) :=
      hkeq ▸ le_kErrorLinearComplexity_iff.mp le_rfl e hew
    omega
  have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hpos : 0 < 2 ^ n - 2 ^ j := by
    have : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hj
    omega
  have hs_even : Even (hammingNorm s) := (linearComplexity_lt_two_pow_iff_even s).mp hslt
  have hse_even : Even (hammingNorm (s + e)) :=
    (linearComplexity_lt_two_pow_iff_even (s + e)).mp (by omega)
  have he_even : Even (hammingNorm e) := by
    have hpar := eval_one_seqPoly (s + e)
    rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly] at hpar
    have h1 : (hammingNorm s : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hs_even
    have h2 : (hammingNorm (s + e) : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hse_even
    rw [h1, zero_add] at hpar
    exact ZMod.natCast_eq_zero_iff_even.mp (hpar.trans h2)
  have he_cases : hammingNorm e = 0 ∨ hammingNorm e = 2 := by
    rcases he_even with ⟨k, hk⟩; omega
  obtain ⟨e', he'w, hL_ee'⟩ := exists_err_linearComplexity_sub_two_pow hj he_cases
  have hlt : linearComplexity (s + e') < 2 ^ n - 2 ^ j := by
    have heq_add : s + e' = (s + e) + (e + e') := by
      ext x
      simp only [Pi.add_apply]
      have h2 : e x + e x = 0 := CharTwo.add_self_eq_zero _
      calc
        s x + e' x = s x + (e x + e x) + e' x := by rw [h2, add_zero]
        _ = (s x + e x) + (e x + e' x) := by ring
    rw [heq_add]
    have := lemma_2_2_eq (hLeq.trans hL_ee'.symm) (by omega)
    omega
  have hge' : 2 ^ n - 2 ^ j ≤ linearComplexity (s + e') :=
    hkeq ▸ le_kErrorLinearComplexity_iff.mp le_rfl e' he'w
  omega

/-- Every nonzero sequence of weight `≤ 4` with linear complexity `< 2 ^ (n - 1)` has linear
complexity of the form `2 ^ (n - 1) - 2 ^ m` for some `m < n - 1`. -/
private lemma linearComplexity_eq_sub_two_pow_of_weight_le_four {n : ℕ} (hn : 2 ≤ n)
    {w : Fin (2 ^ n) → ZMod 2} (hw0 : w ≠ 0) (hw4 : hammingNorm w ≤ 4)
    (hLlt : linearComplexity w < 2 ^ (n - 1)) :
    ∃ m < n - 1, linearComplexity w = 2 ^ (n - 1) - 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hLlt ⊢
  have hlr : leftHalf w = rightHalf w := by
    by_contra hne
    have := linearComplexity_of_leftHalf_ne_rightHalf hne
    omega
  have hLw : linearComplexity w = linearComplexity (leftHalf w) :=
    linearComplexity_of_leftHalf_eq_rightHalf hlr
  have hW : hammingNorm w = 2 * hammingNorm (leftHalf w) := by
    rw [hammingNorm_eq_leftHalf_add_rightHalf, ← hlr, two_mul]
  have hWpos : 0 < hammingNorm w := by
    by_contra h0
    exact hw0 (hammingNorm_eq_zero.mp (by omega))
  rcases (by omega : hammingNorm (leftHalf w) = 1 ∨ hammingNorm (leftHalf w) = 2) with h1 | h2
  · have hLmax : linearComplexity (leftHalf w) = 2 ^ k := (lemma_2_1 _).mpr ⟨0, by omega⟩
    omega
  · have hcard : (seqSupport (leftHalf w)).card = 2 := by
      rw [card_seqSupport_eq_hammingNorm, h2]
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hsupp⟩
    have hl : leftHalf w = unitSeq a + unitSeq b := by
      rw [← indicatorSeq_seqSupport (leftHalf w), hsupp, indicatorSeq_eq_sum_unitSeq,
        Finset.sum_pair hab]
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have extract_2adic : ∀ d : ℕ, 0 < d → d < 2 ^ k →
        ∃ m < k, ∃ q : ℕ, d = 2 ^ m * (1 + 2 * q) := by
      have aux : ∀ d : ℕ, 0 < d → ∃ m q : ℕ, d = 2 ^ m * (1 + 2 * q) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro hd0
          by_cases he : Even d
          · rcases he with ⟨u, hu⟩
            obtain ⟨m, q, hmq⟩ := ih u (by omega) (by omega)
            exact ⟨m + 1, q, by rw [hu, hmq, pow_succ']; ring⟩
          · rcases Nat.not_even_iff_odd.mp he with ⟨q, hq⟩
            exact ⟨0, q, by rw [hq]; ring⟩
      intro d hd0 hdlt
      obtain ⟨m, q, hmq⟩ := aux d hd0
      have hm_lt : m < k := by
        by_contra hge
        have hpow_ge : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ m ≤ d := by rw [hmq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact ⟨m, hm_lt, q, hmq⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨m, hm, q, hdiff⟩ := extract_2adic (b.1 - a.1) (by omega) (by omega)
      exact ⟨m, hm, by rw [hLw, hl]; exact lemma_2_3 hlt hdiff⟩
    · obtain ⟨m, hm, q, hdiff⟩ := extract_2adic (a.1 - b.1) (by omega) (by omega)
      exact ⟨m, hm, by rw [hLw, hl, add_comm]; exact lemma_2_3 hlt hdiff⟩

/-! ### Lemma 3.3 and Lemma 3.4 -/

/-- **Lemma 3.3(1)** (`main.tex:322-325`): If `s` has linear complexity `c` with
`1 ≤ c ≤ 2 ^ (n - 1) - 3` and `c ≠ 2 ^ (n - 1) - 2 ^ m` for all `2 ≤ m < n - 1`, and `u` has
weight `0` or `2`, then `kErrorLinearComplexity 2 (s + u) = c`. -/
theorem lemma_3_3_part1 {n c : ℕ} {s u : Fin (2 ^ n) → ZMod 2}
    (hs : linearComplexity s = c)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (n - 1) - 3)
    (hnot : ∀ m : ℕ, 2 ≤ m → m < n - 1 → c ≠ 2 ^ (n - 1) - 2 ^ m)
    (hu : hammingNorm u = 0 ∨ hammingNorm u = 2) :
    kErrorLinearComplexity 2 (s + u) = c := by
  have hn3 : 3 ≤ n := by
    by_contra h
    have : 2 ^ (n - 1) ≤ 2 := by
      calc
        2 ^ (n - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    omega
  have hle : kErrorLinearComplexity 2 (s + u) ≤ c := by
    refine kErrorLinearComplexity_le_iff.mpr ⟨u, by omega, ?_⟩
    rw [add_assoc, add_self_zmod2, add_zero, hs]
  have hge : c ≤ kErrorLinearComplexity 2 (s + u) := by
    refine le_kErrorLinearComplexity_iff.mpr fun v hv ↦ ?_
    by_cases hveq : v = u
    · rw [hveq, add_assoc, add_self_zmod2, add_zero, hs]
    · by_cases hveven : Even (hammingNorm v)
      · have hw_uv : hammingNorm (u + v) ≤ 4 :=
          (hammingNorm_add_le_add u v).trans (by omega)
        have huv_ne : u + v ≠ 0 := by
          intro h0
          apply hveq
          have : u + v + u = 0 + u := congr_arg (· + u) h0
          rw [add_comm u v, add_assoc, add_self_zmod2, add_zero, zero_add] at this
          exact this
        by_cases hLlt : linearComplexity (u + v) < 2 ^ (n - 1)
        · obtain ⟨m, hm_lt, hLuv⟩ :=
            linearComplexity_eq_sub_two_pow_of_weight_le_four (by omega) huv_ne hw_uv hLlt
          have hne_L : linearComplexity s ≠ linearComplexity (u + v) := by
            rw [hs, hLuv]
            by_cases hm2 : 2 ≤ m
            · exact hnot m hm2 hm_lt
            · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> omega
          rw [add_assoc, lemma_2_2_ne hne_L, hs]
          exact le_max_left _ _
        · have hne_L : linearComplexity s ≠ linearComplexity (u + v) := by omega
          rw [add_assoc, lemma_2_2_ne hne_L, hs]
          exact le_max_left _ _
      · have hv_odd : Odd (hammingNorm v) := Nat.not_even_iff_odd.mp hveven
        have hpow_le : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hs_even : Even (hammingNorm s) :=
          (linearComplexity_lt_two_pow_iff_even s).mp (by omega)
        have hu_even : Even (hammingNorm u) := by
          rcases hu with h0 | h2
          · exact ⟨0, by omega⟩
          · exact ⟨1, by omega⟩
        have hodd_sum : Odd (hammingNorm (s + u + v)) := by
          have hpar := eval_one_seqPoly (s + u + v)
          rw [seqPoly_add, seqPoly_add, Polynomial.eval_add, Polynomial.eval_add,
            eval_one_seqPoly, eval_one_seqPoly, eval_one_seqPoly] at hpar
          rw [ZMod.natCast_eq_zero_iff_even.mpr hs_even,
            ZMod.natCast_eq_zero_iff_even.mpr hu_even,
            ZMod.natCast_eq_one_iff_odd.mpr hv_odd, zero_add, zero_add] at hpar
          exact ZMod.natCast_eq_one_iff_odd.mp hpar.symm
        have hmax : linearComplexity (s + u + v) = 2 ^ n := (lemma_2_1 _).mpr hodd_sum
        omega
  omega

/-- **Lemma 3.3(2)** (`main.tex:327-330`): If `s` has linear complexity `c = 2 ^ (n - 1) - 2 ^ m`
with `0 ≤ m < n - 1`, then there exists `u` of weight `2` such that
`kErrorLinearComplexity 2 (s + u) < c`. -/
theorem lemma_3_3_part2 {n m : ℕ} {s : Fin (2 ^ n) → ZMod 2}
    (hm : m < n - 1) (hs : linearComplexity s = 2 ^ (n - 1) - 2 ^ m) :
    ∃ u : Fin (2 ^ n) → ZMod 2,
      hammingNorm u = 2 ∧ kErrorLinearComplexity 2 (s + u) < 2 ^ (n - 1) - 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm hs ⊢
  have hmlt : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hm
  let i0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  let im : Fin (2 ^ k) := ⟨2 ^ m, hmlt⟩
  have hne : i0 ≠ im := fun h ↦ by
    have := congr_arg Fin.val h
    dsimp [i0, im] at this
    exact (Nat.pos_of_ne_zero (by positivity)).ne this
  let w : Fin (2 ^ k) → ZMod 2 := unitSeq i0 + unitSeq im
  have hWw : hammingNorm w = 2 := by
    have hsupp : seqSupport w = {i0, im} := by
      ext x
      simp only [w, mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hx0 : x = i0
      · subst hx0; simp [hne]
      · by_cases hxm : x = im
        · subst hxm; simp [hne.symm]
        · simp [hx0, hxm]
    rw [← card_seqSupport_eq_hammingNorm, hsupp, Finset.card_pair hne]
  have hLw : linearComplexity w = 2 ^ k - 2 ^ m :=
    lemma_2_3 (r := m) (a := 0) (i := i0) (j := im) (by dsimp [i0, im]; positivity)
      (by dsimp [i0, im]; ring)
  let u : Fin (2 ^ (k + 1)) → ZMod 2 := joinHalves w 0
  let v : Fin (2 ^ (k + 1)) → ZMod 2 := joinHalves 0 w
  have hWu : hammingNorm u = 2 := by
    rw [hammingNorm_joinHalves, hWw, hammingNorm_zero, add_zero]
  have hWv : hammingNorm v = 2 := by
    rw [hammingNorm_joinHalves, hammingNorm_zero, zero_add, hWw]
  have hLuv : linearComplexity (u + v) = 2 ^ k - 2 ^ m := by
    have huv : u + v = joinHalves w w := by rw [joinHalves_add, add_zero, zero_add]
    rw [huv, linearComplexity_of_leftHalf_eq_rightHalf (by
      rw [leftHalf_joinHalves, rightHalf_joinHalves]), leftHalf_joinHalves, hLw]
  refine ⟨u, hWu, ?_⟩
  have hlt : linearComplexity (s + u + v) < 2 ^ k - 2 ^ m := by
    rw [add_assoc]
    have := lemma_2_2_eq (hs.trans hLuv.symm) (by omega)
    omega
  exact lt_of_le_of_lt (kErrorLinearComplexity_le_iff.mpr ⟨v, by omega, le_rfl⟩) hlt

/-- **Lemma 3.4** (`main.tex:352-357`): Distinct sequences `s, t` with the same linear complexity
`c` (`1 ≤ c ≤ 2 ^ (n - 2)`) cannot collide after adding distinct weight-`0` or weight-`2` error
vectors `u, v`. -/
theorem lemma_3_4 {n c : ℕ} {s t u v : Fin (2 ^ n) → ZMod 2}
    (hst : s ≠ t) (hs : linearComplexity s = c) (ht : linearComplexity t = c)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (n - 2))
    (huv : u ≠ v)
    (hu : hammingNorm u = 0 ∨ hammingNorm u = 2)
    (hv : hammingNorm v = 0 ∨ hammingNorm v = 2) :
    s + u ≠ t + v := by
  intro heq
  have hst_eq_uv : s + t = u + v := by
    ext x
    have hx := congr_fun heq x
    simp only [Pi.add_apply] at hx ⊢
    have ht2 : t x + t x = 0 := CharTwo.add_self_eq_zero _
    have hu2 : u x + u x = 0 := CharTwo.add_self_eq_zero _
    calc
      s x + t x = (s x + u x) + t x + u x := by
        calc
          s x + t x = s x + t x + (u x + u x) := by rw [hu2, add_zero]
          _ = s x + u x + t x + u x := by ring
      _ = (t x + v x) + t x + u x := by rw [hx]
      _ = u x + v x + (t x + t x) := by ring
      _ = u x + v x := by rw [ht2, add_zero]
  have hLst_lt : linearComplexity (s + t) < c := by
    have := lemma_2_2_eq (hs.trans ht.symm) (by omega)
    omega
  have hLuv_lt : linearComplexity (u + v) < 2 ^ (n - 2) := by
    rw [← hst_eq_uv]; omega
  have huv_ne : u + v ≠ 0 := by
    intro h0
    apply huv
    have := congr_arg (· + v) h0
    rw [add_assoc, add_self_zmod2, add_zero, zero_add] at this
    exact this
  by_cases hn2 : n < 2
  · have hpow : 2 ^ (n - 2) = 1 := by
      rw [show n - 2 = 0 by omega]; norm_num
    exact huv_ne ((linearComplexity_eq_zero_iff _).mp (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at hLuv_lt
    have hpow_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlr1 : leftHalf (u + v) = rightHalf (u + v) := by
      by_contra hne
      have := linearComplexity_of_leftHalf_ne_rightHalf hne
      omega
    have hL1 : linearComplexity (leftHalf (u + v)) < 2 ^ k := by
      rwa [← linearComplexity_of_leftHalf_eq_rightHalf hlr1]
    have hlr2 : leftHalf (leftHalf (u + v)) = rightHalf (leftHalf (u + v)) := by
      by_contra hne
      have := linearComplexity_of_leftHalf_ne_rightHalf hne
      omega
    have hL2 : linearComplexity (leftHalf (leftHalf (u + v))) < 2 ^ k := by
      rwa [← linearComplexity_of_leftHalf_eq_rightHalf hlr2]
    have hW4 : hammingNorm (u + v) = 4 * hammingNorm (leftHalf (leftHalf (u + v))) := by
      rw [hammingNorm_eq_leftHalf_add_rightHalf, ← hlr1,
        hammingNorm_eq_leftHalf_add_rightHalf (leftHalf (u + v)), ← hlr2]
      ring
    have hWle : hammingNorm (u + v) ≤ 4 := (hammingNorm_add_le_add u v).trans (by omega)
    have hWpos : 0 < hammingNorm (u + v) := by
      by_contra h0
      exact huv_ne (hammingNorm_eq_zero.mp (by omega))
    have hLmax : linearComplexity (leftHalf (leftHalf (u + v))) = 2 ^ k :=
      (lemma_2_1 _).mpr ⟨0, by omega⟩
    omega

/-! ### Core `goodCosetCard` evaluations for 2-error fibers -/

private lemma halfFiber_two_zero (k : ℕ) :
    halfFiber k 2 0 =
      {(0 : Fin (2 ^ k) → ZMod 2)} ∪ Finset.univ.image (unitSeq (n := k)) := by
  ext B
  simp only [mem_halfFiber_zero, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · intro hle
    rcases (by omega : hammingNorm B = 0 ∨ hammingNorm B = 1) with h0 | h1
    · exact Or.inl (hammingNorm_eq_zero.mp h0)
    · right
      have hcard : (seqSupport B).card = 1 := by rw [card_seqSupport_eq_hammingNorm, h1]
      rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
      exact ⟨i, by rw [← indicatorSeq_seqSupport B, hi, indicatorSeq_eq_sum_unitSeq,
        Finset.sum_singleton]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · rw [hammingNorm_unitSeq]

private lemma ballEven_two_eq (k : ℕ) :
    ballEven k 2 = insert (0 : Fin (2 ^ k) → ZMod 2) (weightShell k 2) := by
  ext e
  simp only [mem_ballEven, Finset.mem_insert, mem_weightShell]
  constructor
  · rintro ⟨hle, ⟨q, hq⟩⟩
    rcases (by omega : hammingNorm e = 0 ∨ hammingNorm e = 2) with h0 | h2
    · exact Or.inl (hammingNorm_eq_zero.mp h0)
    · exact Or.inr h2
  · rintro (rfl | h2)
    · exact ⟨by simp, ⟨0, by simp⟩⟩
    · exact ⟨by omega, ⟨1, by omega⟩⟩

/-- Exact fiber sum for 2-error even-weight ball at `d = 2 ^ t` ($t + 1 \le k$). -/
private lemma sum_goodCosetCard_ballEven_two_pow {k t : ℕ} (ht : t + 1 ≤ k) :
    ∑ w ∈ ballEven k 2,
        goodCosetCard (halfFiber k 2 w) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
      1 + (2 ^ (k + 1)).choose 2 - 3 * 2 ^ (2 * k - t - 1) := by
  classical
  have ht' : t ≤ k := by omega
  have h0not : (0 : Fin (2 ^ k) → ZMod 2) ∉ weightShell k 2 := by simp [mem_weightShell]
  rw [ballEven_two_eq k, Finset.sum_insert h0not]
  -- Fiber `w = 0`: `{0} ∪ {unitSeq i}` contributes `1 + 0 = 1`.
  have hfib0 :
      goodCosetCard (halfFiber k 2 0) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) = 1 := by
    rw [goodCosetCard_congr_dyadicPhi_sigma ht', halfFiber_two_zero k]
    have hdisj : Disjoint
        (({(0 : Fin (2 ^ k) → ZMod 2)} : Finset _).image (dyadicPhiHom k t ht'))
        ((Finset.univ.image (unitSeq (n := k))).image (dyadicPhiHom k t ht')) := by
      rw [Finset.image_singleton, map_zero, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨e, he, h0⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [dyadicPhiHom_apply, dyadicPhi_unitSeq ht' i] at h0
      have := congr_fun h0 ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩
      simp [unitSeq_apply] at this
    rw [goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj, goodCosetCard_singleton]
    have hS1 : goodCosetCard (Finset.univ.image (unitSeq (n := k)))
        (dyadicPhiHom k t ht') (dyadicSigmaHom k t ht') = 0 := by
      refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
        rw [card_halfClassFiber ht]; positivity :
          0 < (halfClassFiber k t (classOf k t i) (!halfOf t i)).card)
      rcases mem_halfClassFiber.mp hj with ⟨hcl, hhf⟩
      refine ⟨unitSeq j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_, ?_⟩
      · rw [dyadicPhiHom_apply, dyadicPhiHom_apply, dyadicPhi_unitSeq ht' j,
          dyadicPhi_unitSeq ht' i]
        congr 1; apply Fin.ext; dsimp only
        rw [← classOf_val, ← classOf_val, hcl]
      · rw [dyadicSigmaHom_apply, dyadicSigmaHom_apply, dyadicSigma_unitSeq ht' j,
          dyadicSigma_unitSeq ht' i]
        cases hi : halfOf t i
        · rw [hi] at hhf
          have h1 : Odd (j.1 / 2 ^ t) := (halfOf_eq_true_iff j).mp hhf
          have h2 : ¬ Odd (i.1 / 2 ^ t) :=
            Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hi)
          simp [h1, h2]
        · rw [hi] at hhf
          have h1 : ¬ Odd (j.1 / 2 ^ t) :=
            Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff j).mp hhf)
          have h2 : Odd (i.1 / 2 ^ t) := (halfOf_eq_true_iff i).mp hi
          simp [h1, h2]
    omega
  -- Fiber `W(w) = 2`: direct application of `goodCosetCard_halfFiber_dyadicPhi_sigma`!
  have hfib2 : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 2,
      goodCosetCard (halfFiber k 2 (indicatorSeq A)) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
        (if (A.image (classOf k t)).card = 2 then 4 else 0) +
        (if (A.image (classOf k t)).card = 1 ∧ (A.image (halfOf t)).card = 1 then 2 else 0) := by
    intro A hA
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    rw [goodCosetCard_halfFiber_dyadicPhi_sigma ht' hA2]
    have him_pos : 1 ≤ (A.image (classOf k t)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t a, Finset.mem_image_of_mem _ ha⟩
    have him_le : (A.image (classOf k t)).card ≤ 2 :=
      (Finset.card_image_le (f := classOf k t)).trans hA2.le
    rcases (by omega : (A.image (classOf k t)).card = 2 ∨
        (A.image (classOf k t)).card = 1) with hc2 | hc1
    · have hinj : Set.InjOn (classOf k t) A :=
        Finset.injOn_of_card_image_eq (by rw [hc2, hA2])
      have hall : ∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a₀, ha₀, rfl⟩
        have hf : A.filter (fun a ↦ classOf k t a = classOf k t a₀) = {a₀} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨ha, hcl⟩ ↦ hinj ha ha₀ hcl, fun h ↦ h.symm ▸ ⟨ha₀, rfl⟩⟩
        rw [hf, Finset.image_singleton, Finset.card_singleton]
      rw [ite_eq_left hall, hc2]; simp
    · rcases Finset.card_eq_one.mp hc1 with ⟨r₀, hr₀⟩
      have hall_iff : (∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) ↔
          (A.image (halfOf t)).card = 1 := by
        have hf : A.filter (fun a ↦ classOf k t a = r₀) = A :=
          Finset.filter_true_of_mem fun a ha ↦
            Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_image_of_mem _ ha)
        simp [hr₀, hf]
      by_cases hh1 : (A.image (halfOf t)).card = 1
      · rw [ite_eq_left (hall_iff.mpr hh1), hc1]; simp [hh1]
      · have hnot : ¬ ∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
          fun h ↦ hh1 (hall_iff.mp h)
        rw [ite_eq_right hnot, hc1]; simp [hh1]
  rw [hfib0, sum_weightShell_eq_sum_powersetCard, Finset.sum_congr rfl hfib2,
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [card_powersetCard_distinct_classes ht', card_powersetCard_single_half ht (by omega)]
  -- Verify the algebraic identity in `ℚ`!
  set K : ℕ := 2 ^ t
  set H : ℕ := 2 ^ (k - t - 1)
  have hS_nat : 2 ^ (k - t) = 2 * H := by
    conv_lhs => rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
  have h2k1_nat : 2 ^ (k + 1) = 4 * K * H := by
    have : k + 1 = 2 + t + (k - t - 1) := by omega
    rw [this, pow_add, pow_add]; ring
  have hexp_nat : 2 ^ (2 * k - t - 1) = 2 * K * H ^ 2 := by
    have : 2 * k - t - 1 = 1 + t + 2 * (k - t - 1) := by omega
    rw [this, pow_add, pow_add, pow_one, mul_comm 2 (k - t - 1), pow_mul]
  have hle_sub : 3 * 2 ^ (2 * k - t - 1) ≤ 1 + (2 ^ (k + 1)).choose 2 := by
    rw [hexp_nat, h2k1_nat]
    have hq : (3 * (2 * K * H ^ 2) : ℚ) ≤ (1 + (4 * K * H).choose 2 : ℚ) := by
      rw [rat_choose_two_aux]
      push_cast
      have hK1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast Nat.one_le_pow t 2 (by norm_num)
      have hH1 : (1 : ℚ) ≤ (H : ℚ) := by
        exact_mod_cast Nat.one_le_pow (k - t - 1) 2 (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hK1) (sub_nonneg.mpr hH1)]
    exact_mod_cast hq
  have hq : ((1 + ((2 ^ t).choose 2 * (2 ^ (k - t)) ^ 2 * 4 +
      2 * 2 ^ t * (2 ^ (k - t - 1)).choose 2 * 2) : ℕ) : ℚ) =
      ((1 + (2 ^ (k + 1)).choose 2 - 3 * 2 ^ (2 * k - t - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle_sub, hS_nat, h2k1_nat, hexp_nat]
    push_cast
    rw [rat_choose_two_aux, rat_choose_two_aux, rat_choose_two_aux]
    dsimp only [K, H]
    push_cast
    ring
  exact_mod_cast hq

/-- Exact fiber sum for 2-error even-weight ball when `2 ^ (t - 1) < d < 2 ^ t`
($1 \le t \le k$). -/
private lemma sum_goodCosetCard_ballEven_two_between {k t d : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ k)
    (hd1 : 2 ^ (t - 1) < d) (hd2 : d < 2 ^ t) :
    ∑ w ∈ ballEven k 2,
        goodCosetCard (halfFiber k 2 w) (polyMod d) (polyMod (d + 1)) =
      1 + (2 ^ (k + 1)).choose 2 + 2 ^ t - 2 ^ (2 * k - t) := by
  classical
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h0not : (0 : Fin (2 ^ k) → ZMod 2) ∉ weightShell k 2 := by simp [mem_weightShell]
  rw [ballEven_two_eq k, Finset.sum_insert h0not]
  have hndvd_unit : ∀ {m : ℕ} (_hm : 1 ≤ m) (i : Fin (2 ^ k)),
      ¬ (1 + Polynomial.X : Polynomial (ZMod 2)) ^ m ∣ seqPoly (unitSeq i) := by
    intro m hm i hdvd
    rcases (dvd_pow_self _ (by omega : m ≠ 0)).trans hdvd with ⟨q, hq⟩
    have hev := congr_arg (Polynomial.eval (1 : ZMod 2)) hq
    rw [eval_one_seqPoly, hammingNorm_unitSeq, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, CharTwo.add_self_eq_zero, zero_mul] at hev
    simp at hev
  have hphi_u : ∀ i : Fin (2 ^ k), dyadicPhiHom k t ht2 (unitSeq i) = unitSeq (classOf k t i) := by
    intro i
    rw [dyadicPhiHom_apply, dyadicPhi_unitSeq ht2 i]
    congr 1; apply Fin.ext; rw [classOf_val]
  have hunit_inj : Function.Injective (unitSeq (n := t)) := by
    intro r₁ r₂ h
    by_contra hne
    have := congr_fun h r₁; simp [unitSeq_apply, hne] at this
  have hd_iff : ∀ {m : ℕ}, 2 ^ (t - 1) < m → m ≤ 2 ^ t → ∀ i j : Fin (2 ^ k),
      polyMod m (unitSeq i) = polyMod m (unitSeq j) ↔
        dyadicPhiHom k t ht2 (unitSeq i) = dyadicPhiHom k t ht2 (unitSeq j) := by
    intro m hm1 hm2 i j
    rw [polyMod_eq_iff_dvd, dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2 hm1 hm2, hphi_u, hphi_u,
      hunit_inj.eq_iff, ← classOf_val, ← classOf_val, Fin.ext_iff]
  -- Fiber `w = 0`: `{0} ∪ S_1` has disjoint `polyMod d` images, giving `1 + 2 ^ t`.
  have hfib0 :
      goodCosetCard (halfFiber k 2 0) (polyMod d) (polyMod (d + 1)) = 1 + 2 ^ t := by
    rw [halfFiber_two_zero k]
    have hdisj : Disjoint
        (({(0 : Fin (2 ^ k) → ZMod 2)} : Finset _).image (polyMod d))
        ((Finset.univ.image (unitSeq (n := k))).image (polyMod d)) := by
      rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨e, he, h0⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [polyMod_eq_iff_dvd, add_zero] at h0
      exact hndvd_unit hd_pos i h0
    rw [goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj, goodCosetCard_singleton]
    congr 1
    have hcongr1 : goodCosetCard (Finset.univ.image (unitSeq (n := k))) (polyMod d)
        (polyMod (d + 1)) =
        goodCosetCard (Finset.univ.image (unitSeq (n := k)))
          (dyadicPhiHom k t ht2) (dyadicPhiHom k t ht2) := by
      refine goodCosetCard_congr _ _ _ _ _ ?_ ?_
      · intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact hd_iff hd1 hd2.le i j
      · intro a ha b hb _
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact hd_iff (by omega) (by omega) i j
    rw [hcongr1, goodCosetCard_self]
    have him : (Finset.univ.image (unitSeq (n := k))).image (dyadicPhiHom k t ht2) =
        Finset.univ.image (unitSeq (n := t)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨classOf k t i, (hphi_u i).symm⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (by rw [card_classFiber ht2]; positivity : 0 < (classFiber k t r).card)
        exact ⟨unitSeq i, ⟨i, rfl⟩, by rw [hphi_u, mem_classFiber.mp hi]⟩
    rw [him, Finset.card_image_of_injective _ hunit_inj, Finset.card_univ, Fintype.card_fin]
  -- Fiber `W(w) = 2`: `polyMod d` and `polyMod (d+1)` both coincide with `dyadicPhiHom k t ht2`.
  have hfib2 : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 2,
      goodCosetCard (halfFiber k 2 (indicatorSeq A)) (polyMod d) (polyMod (d + 1)) =
        (if (A.image (classOf k t)).card = 2 then 4 else 0) +
        (if (A.image (classOf k t)).card = 1 then 2 else 0) := by
    intro A hA
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    set G := halfFiber k 2 (indicatorSeq A)
    have hw2 : hammingNorm (indicatorSeq A) = 2 := by rw [hammingNorm_indicatorSeq, hA2]
    have hGadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
      intro x hx y hy
      rw [mem_halfFiber_iff_subset_of_weight_eq hw2, seqSupport_indicatorSeq] at hx hy ⊢
      intro i hi
      simp only [mem_seqSupport, Pi.add_apply] at hi
      by_cases hxi : x i = 0
      · rw [hxi, zero_add] at hi; exact hy (mem_seqSupport.mpr hi)
      · exact hx (mem_seqSupport.mpr hxi)
    have hiff_m : ∀ {m : ℕ}, 2 ^ (t - 1) < m → m ≤ 2 ^ t → ∀ z ∈ G,
        ((1 + Polynomial.X) ^ m ∣ seqPoly z) ↔ ((1 + Polynomial.X) ^ (2 ^ t) ∣ seqPoly z) := by
      intro m hm1 hm2 z hz
      have hmpos : 1 ≤ m := by
        have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num); omega
      have hsubA : seqSupport z ⊆ A := by
        have := (mem_halfFiber_iff_subset_of_weight_eq hw2).mp hz
        rwa [seqSupport_indicatorSeq] at this
      have hle2 : hammingNorm z ≤ 2 := by
        rw [← card_seqSupport_eq_hammingNorm]; exact (Finset.card_le_card hsubA).trans hA2.le
      rcases (by omega : hammingNorm z = 0 ∨ hammingNorm z = 1 ∨ hammingNorm z = 2) with
        h0 | h1 | h2
      · rw [hammingNorm_eq_zero.mp h0, seqPoly_zero]; simp
      · have hcard1 : (seqSupport z).card = 1 := by rw [card_seqSupport_eq_hammingNorm, h1]
        rcases Finset.card_eq_one.mp hcard1 with ⟨i, hi⟩
        have hz_eq : z = unitSeq i := by
          rw [← indicatorSeq_seqSupport z, hi, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
        rw [hz_eq]
        exact iff_of_false (hndvd_unit hmpos i) (hndvd_unit (Nat.one_le_pow t 2 (by norm_num)) i)
      · have hcard2 : (seqSupport z).card = 2 := by rw [card_seqSupport_eq_hammingNorm, h2]
        rcases Finset.card_eq_two.mp hcard2 with ⟨i, j, hij, hS⟩
        have hz_eq : z = unitSeq i + unitSeq j := by
          rw [← indicatorSeq_seqSupport z, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hij]
        rw [hz_eq, dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2 hm1 hm2,
          dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2
            (Nat.pow_lt_pow_right (by norm_num) (by omega)) le_rfl]
    have hcongrG : goodCosetCard G (polyMod d) (polyMod (d + 1)) =
        goodCosetCard G (dyadicPhiHom k t ht2) (dyadicPhiHom k t ht2) := by
      have hphi_eq : ∀ x ∈ G, ∀ y ∈ G,
          dyadicPhiHom k t ht2 x = dyadicPhiHom k t ht2 y ↔
            (1 + Polynomial.X) ^ (2 ^ t) ∣ seqPoly (x + y) := by
        intro x _ y _
        rw [dvd_one_add_X_pow_two_pow_iff ht2, dyadicPhi_add, dyadicPhiHom_apply,
          dyadicPhiHom_apply]
        constructor
        · intro h; rw [h, add_self_zmod2]
        · intro h
          have := congr_arg (· + dyadicPhi k t ht2 y) h
          rwa [add_assoc, add_self_zmod2, add_zero, zero_add] at this
      refine goodCosetCard_congr G _ _ _ _ ?_ ?_
      · intro x hx y hy
        rw [polyMod_eq_iff_dvd, hiff_m hd1 hd2.le (x + y) (hGadd x hx y hy), ← hphi_eq x hx y hy]
      · intro x hx y hy _
        rw [polyMod_eq_iff_dvd, hiff_m (by omega) (by omega) (x + y) (hGadd x hx y hy),
          ← hphi_eq x hx y hy]
    rw [hcongrG, goodCosetCard_self, card_image_dyadicPhi_halfFiber ht2 hA2]
    have him_pos : 1 ≤ (A.image (classOf k t)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t a, Finset.mem_image_of_mem _ ha⟩
    have him_le : (A.image (classOf k t)).card ≤ 2 :=
      (Finset.card_image_le (f := classOf k t)).trans hA2.le
    rcases (by omega : (A.image (classOf k t)).card = 2 ∨
        (A.image (classOf k t)).card = 1) with hc2 | hc1
    · simp [hc2]
    · simp [hc1]
  rw [hfib0, sum_weightShell_eq_sum_powersetCard, Finset.sum_congr rfl hfib2,
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [card_powersetCard_distinct_classes ht2, card_powersetCard_single_class ht2 (by omega)]
  set K : ℕ := 2 ^ t
  set S : ℕ := 2 ^ (k - t)
  have h2k1_nat : 2 ^ (k + 1) = 2 * K * S := by
    have : k + 1 = 1 + t + (k - t) := by omega
    rw [this, pow_add, pow_add, pow_one]
  have hexp_nat : 2 ^ (2 * k - t) = K * S ^ 2 := by
    have : 2 * k - t = t + 2 * (k - t) := by omega
    rw [this, pow_add, mul_comm 2 (k - t), pow_mul]
  have hle_sub : 2 ^ (2 * k - t) ≤ 1 + (2 ^ (k + 1)).choose 2 + 2 ^ t := by
    rw [hexp_nat, h2k1_nat]
    have hq : (K * S ^ 2 : ℚ) ≤ (1 + (2 * K * S).choose 2 + K : ℚ) := by
      rw [rat_choose_two_aux]
      push_cast
      have hK2 : (2 : ℚ) ≤ (K : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) ht1
      have hS1 : (1 : ℚ) ≤ (S : ℚ) := by
        exact_mod_cast Nat.one_le_pow (k - t) 2 (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (sub_nonneg.mpr hS1)]
    exact_mod_cast hq
  have hq : ((1 + 2 ^ t + ((2 ^ t).choose 2 * (2 ^ (k - t)) ^ 2 * 4 +
      2 ^ t * (2 ^ (k - t)).choose 2 * 2) : ℕ) : ℚ) =
      ((1 + (2 ^ (k + 1)).choose 2 + 2 ^ t - 2 ^ (2 * k - t) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle_sub, h2k1_nat, hexp_nat]
    push_cast
    rw [rat_choose_two_aux, rat_choose_two_aux, rat_choose_two_aux]
    dsimp only [K, S]
    push_cast
    ring
  exact_mod_cast hq

/-! ### Lemmas 3.5, 3.6, and 3.7 -/

/-- **Lemma 3.5** (`main.tex:383-388`): For `n ≥ 2` and `1 < m ≤ n`, the number of
$2^n$-periodic binary sequences with linear complexity $< 2^n$ and 2-error linear complexity
$2^{n-1} - 2^{n-m}$ is $(1 + \binom{2^n}{2} - 3 \cdot 2^{n+m-3}) \cdot 2^{2^{n-1}-2^{n-m}-1}$. -/
theorem lemma_3_5 {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 < m) (hm2 : m ≤ n) :
    countKErrorLinearComplexityLt n 2 (2 ^ (n - 1) - 2 ^ (n - m)) =
      (1 + (2 ^ n).choose 2 - 3 * 2 ^ (n + m - 3)) * 2 ^ (2 ^ (n - 1) - 2 ^ (n - m) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t : ℕ := k + 1 - m
  have ht : t + 1 ≤ k := by omega
  have hpow_lt : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : 1 ≤ 2 ^ k - 2 ^ t := by omega
  have hc2 : 2 ^ k - 2 ^ t < 2 ^ k := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num); omega
  rw [countKErrorLinearComplexityLt_fiber_split hc1 hc2]
  have hd : 2 ^ k - (2 ^ k - 2 ^ t) = 2 ^ t := by omega
  rw [hd, sum_goodCosetCard_ballEven_two_pow ht]
  have hexp : 2 * k - t - 1 = k + 1 + m - 3 := by omega
  rw [hexp, mul_comm]

/-- **Lemma 3.6** (`main.tex:455-460`): For `n > 3`, `1 < m < n - 1`, and `0 < x < 2 ^ (n - m - 1)`,
the number of $2^n$-periodic binary sequences with linear complexity $< 2^n$ and 2-error linear
complexity $2^{n-1} - 2^{n-m} + x$ is
$(1 + \binom{2^n}{2} + 2^{n-m} - 2^{n+m-2}) \cdot 2^{2^{n-1}-2^{n-m}+x-1}$. -/
theorem lemma_3_6 {n m x : ℕ} (hn : 3 < n) (hm1 : 1 < m) (hm2 : m < n - 1)
    (hx1 : 0 < x) (hx2 : x < 2 ^ (n - m - 1)) :
    countKErrorLinearComplexityLt n 2 (2 ^ (n - 1) - 2 ^ (n - m) + x) =
      (1 + (2 ^ n).choose 2 + 2 ^ (n - m) - 2 ^ (n + m - 2)) *
        2 ^ (2 ^ (n - 1) - 2 ^ (n - m) + x - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t : ℕ := k + 1 - m
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ k := by omega
  have hpow_lt : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow_half : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hx2' : x < 2 ^ (t - 1) := by
    have : k + 1 - m - 1 = t - 1 := by omega
    rwa [← this]
  have hc1 : 1 ≤ 2 ^ k - 2 ^ t + x := by omega
  have hc2 : 2 ^ k - 2 ^ t + x < 2 ^ k := by omega
  rw [countKErrorLinearComplexityLt_fiber_split hc1 hc2]
  have hd1 : 2 ^ (t - 1) < 2 ^ k - (2 ^ k - 2 ^ t + x) := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hd2 : 2 ^ k - (2 ^ k - 2 ^ t + x) < 2 ^ t := by omega
  rw [sum_goodCosetCard_ballEven_two_between ht1 ht2 hd1 hd2]
  have hexp : 2 * k - t = k + 1 + m - 2 := by omega
  rw [hexp, mul_comm]

/-- **Lemma 3.7 (zero case)** (`main.tex:522`): $N_2(0) = 1 + \binom{2^n}{2}$. -/
theorem lemma_3_7_zero (n : ℕ) :
    countKErrorLinearComplexityLt n 2 0 = 1 + (2 ^ n).choose 2 := by
  rw [countKErrorLinearComplexityLt_zero, card_ballEven_two]

/-- **Lemma 3.7** (`main.tex:517-525`): For `3 ≤ r ≤ n` and `1 ≤ c ≤ 2 ^ (r - 2) - 1`,
$N_2(L(r, c)) = 2^{L(r, c) - 1} (1 + \binom{2^r}{2})$. -/
theorem lemma_3_7 {n r c : ℕ} (hr1 : 3 ≤ r) (hr2 : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (r - 2) - 1) :
    countKErrorLinearComplexityLt n 2 (LParam n r c) =
      2 ^ (LParam n r c - 1) * (1 + (2 ^ r).choose 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hsub1 : k + 1 - 2 = k - 1 := by omega
  rw [hsub1] at hc2
  have h2k_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2k_lt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc_lt_k : c < 2 ^ k := by omega
  have hc_lt_r : c < 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [countKErrorLinearComplexityLt_reduction hr2 hc1 hc_lt_r,
    countKErrorLinearComplexityLt_fiber_split hc1 hc_lt_k]
  have hd1 : 2 ^ (k - 1) < 2 ^ k - c := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have hd2 : 2 ^ k - c < 2 ^ k := by omega
  rw [sum_goodCosetCard_ballEven_two_between (by omega : 1 ≤ k) le_rfl hd1 hd2]
  have hcancel : 2 * k - k = k := by omega
  rw [hcancel, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  have hle_pow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  omega

/-! ### Theorem 3.1 and its 3-error consequence -/

/-- **Theorem 3.1 (Branch 1, $L = 0$)** (`main.tex:591`). -/
theorem theorem_3_1_zero (n : ℕ) :
    countKErrorLinearComplexityLt n 2 0 = (2 ^ n).choose 2 + 1 := by
  rw [lemma_3_7_zero, add_comm]

/-- **Theorem 3.1 (Branch 2, $1 \le c \le 2^{r-2} - 1, r > 2$)** (`main.tex:592`). -/
theorem theorem_3_1_branch2 {n r c : ℕ} (hr1 : 2 < r) (hr2 : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (r - 2) - 1) :
    countKErrorLinearComplexityLt n 2 (LParam n r c) =
      2 ^ (LParam n r c - 1) * ((2 ^ r).choose 2 + 1) := by
  rw [lemma_3_7 (by omega) hr2 hc1 hc2, add_comm 1]

/-- **Theorem 3.1 (Branch 3, $c = 2^{r-1} - 2^{r-m}, 1 < m \le r, r \ge 2$)**
(`main.tex:593-594`). -/
theorem theorem_3_1_branch3 {n r m : ℕ} (hr1 : 2 ≤ r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m ≤ r) :
    countKErrorLinearComplexityLt n 2 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m))) =
      2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m)) - 1) *
        ((2 ^ r).choose 2 + 1 - 3 * 2 ^ (r + m - 3)) := by
  have hlt1 : 2 ^ (r - m) < 2 ^ (r - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos_m : 1 ≤ 2 ^ (r - m) := Nat.one_le_pow _ _ (by norm_num)
  have hc1 : 1 ≤ 2 ^ (r - 1) - 2 ^ (r - m) := by omega
  have hc2 : 2 ^ (r - 1) - 2 ^ (r - m) < 2 ^ r := by omega
  rw [countKErrorLinearComplexityLt_reduction hr2 hc1 hc2, lemma_3_5 hr1 hm1 hm2]
  have hle_pow : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  have hexp : 2 ^ n - 2 ^ r + (2 ^ (r - 1) - 2 ^ (r - m) - 1) =
      LParam n r (2 ^ (r - 1) - 2 ^ (r - m)) - 1 := by
    rw [LParam_eq]; omega
  rw [mul_comm (_ - _), ← mul_assoc, ← pow_add, hexp, add_comm 1]

/-- **Theorem 3.1 (Branch 4, $c = 2^{r-1} - 2^{r-m} + x, 1 < m < r - 1, 0 < x < 2^{r-m-1},
r > 3$)** (`main.tex:595-597`). -/
theorem theorem_3_1_branch4 {n r m x : ℕ} (hr1 : 3 < r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m < r - 1) (hx1 : 0 < x) (hx2 : x < 2 ^ (r - m - 1)) :
    countKErrorLinearComplexityLt n 2 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) =
      2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x) - 1) *
        ((2 ^ r).choose 2 + 1 + 2 ^ (r - m) - 2 ^ (r + m - 2)) := by
  have hlt1 : 2 ^ (r - m) < 2 ^ (r - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 2 ^ (r - m - 1) < 2 ^ (r - m) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt3 : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : 1 ≤ 2 ^ (r - 1) - 2 ^ (r - m) + x := by omega
  have hc2 : 2 ^ (r - 1) - 2 ^ (r - m) + x < 2 ^ r := by omega
  rw [countKErrorLinearComplexityLt_reduction hr2 hc1 hc2, lemma_3_6 hr1 hm1 hm2 hx1 hx2]
  have hle_pow : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  have hexp : 2 ^ n - 2 ^ r + (2 ^ (r - 1) - 2 ^ (r - m) + x - 1) =
      LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x) - 1 := by
    rw [LParam_eq]; omega
  rw [mul_comm (_ - _), ← mul_assoc, ← pow_add, hexp, add_comm 1]

/-- Any `L` with `0 < L < 2 ^ n` is either of the form `2 ^ n - 2 ^ j` (`j < n`) or equals
`LParam n r c` with `2 ≤ r ≤ n` and `1 ≤ c ≤ 2 ^ (r - 1) - 1`. -/
theorem exists_LParam_or_sub_two_pow {n L : ℕ} (hL0 : 0 < L) (hLlt : L < 2 ^ n) :
    (∃ j < n, L = 2 ^ n - 2 ^ j) ∨
      (∃ r c : ℕ, 2 ≤ r ∧ r ≤ n ∧ 1 ≤ c ∧ c ≤ 2 ^ (r - 1) - 1 ∧ L = LParam n r c) := by
  set d : ℕ := 2 ^ n - L
  have hd0 : 0 < d := by omega
  set j : ℕ := Nat.log 2 d
  have hj_le : 2 ^ j ≤ d := Nat.pow_log_le_self 2 hd0.ne'
  have hj_lt : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hj_n : j < n := by
    by_contra hge
    have : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases hpow : d = 2 ^ j
  · exact Or.inl ⟨j, hj_n, by omega⟩
  · right
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0] at hj_le hj_lt hpow
      norm_num at hj_le hj_lt hpow; omega
    refine ⟨j + 1, 2 ^ (j + 1) - d, by omega, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, pow_succ']; omega
    · rw [LParam_eq]
      have hpow_le : 2 ^ (j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-- Any `c` with `2 ^ (r - 2) ≤ c ≤ 2 ^ (r - 1) - 1` (`2 ≤ r`) falls into either Branch 3 or
Branch 4. -/
theorem upper_half_branch3_or_branch4 {r c : ℕ} (hr : 2 ≤ r)
    (hc1 : 2 ^ (r - 2) ≤ c) (hc2 : c ≤ 2 ^ (r - 1) - 1) :
    (∃ m : ℕ, 1 < m ∧ m ≤ r ∧ c = 2 ^ (r - 1) - 2 ^ (r - m)) ∨
      (3 < r ∧ ∃ m x : ℕ, 1 < m ∧ m < r - 1 ∧ 0 < x ∧ x < 2 ^ (r - m - 1) ∧
        c = 2 ^ (r - 1) - 2 ^ (r - m) + x) := by
  set d : ℕ := 2 ^ (r - 1) - c
  have hpow_pos : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ _ (by norm_num)
  have hpow_eq : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
  have hd0 : 0 < d := by omega
  have hd_le : d ≤ 2 ^ (r - 2) := by omega
  set t : ℕ := Nat.log 2 d
  have ht_le : 2 ^ t ≤ d := Nat.pow_log_le_self 2 hd0.ne'
  have ht_lt : d < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have ht_r : t ≤ r - 2 := by
    by_contra hgt
    have : 2 ^ (r - 2) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  by_cases hpow : d = 2 ^ t
  · left
    refine ⟨r - t, by omega, by omega, ?_⟩
    rw [show r - (r - t) = t by omega]; omega
  · right
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht_le ht_lt hpow
      norm_num at ht_le ht_lt hpow; omega
    have ht_lt_r2 : t < r - 2 := by
      by_contra hge
      have hteq : t = r - 2 := by omega
      rw [hteq] at ht_le hpow; omega
    refine ⟨by omega, r - (t + 1), 2 ^ (t + 1) - d, by omega, by omega, by omega, ?_, ?_⟩
    · rw [show r - (r - (t + 1)) - 1 = t by omega, pow_succ']; omega
    · have h2 : 2 ^ (t + 1) ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show r - (r - (t + 1)) = t + 1 by omega]; omega

/-- **Theorem 3.1 (Others branch)** (`main.tex:598-599`): For every `L` not falling into any of
the four explicit nonzero branches of Theorem 3.1, `countKErrorLinearComplexityLt n 2 L = 0`. -/
theorem theorem_3_1_others {n L : ℕ}
    (h0 : L ≠ 0)
    (h2 : ∀ r c : ℕ, 2 < r → r ≤ n → 1 ≤ c → c ≤ 2 ^ (r - 2) - 1 → L ≠ LParam n r c)
    (h3 : ∀ r m : ℕ, 2 ≤ r → r ≤ n → 1 < m → m ≤ r →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m)))
    (h4 : ∀ r m x : ℕ, 3 < r → r ≤ n → 1 < m → m < r - 1 → 0 < x → x < 2 ^ (r - m - 1) →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) :
    countKErrorLinearComplexityLt n 2 L = 0 := by
  by_cases hLlt : L < 2 ^ n
  · rcases exists_LParam_or_sub_two_pow (by omega) hLlt with
      ⟨j, hj, rfl⟩ | ⟨r, c, hr1, hr2, hc1, hc2, rfl⟩
    · exact countKErrorLinearComplexityLt_two_sub_two_pow hj
    · exfalso
      by_cases hlow : c ≤ 2 ^ (r - 2) - 1
      · by_cases hr3 : 2 < r
        · exact h2 r c hr3 hr2 hc1 hlow rfl
        · have hr_eq : r = 2 := by omega
          subst hr_eq; norm_num at hlow; omega
      · have hpos2 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ _ (by norm_num)
        rcases upper_half_branch3_or_branch4 hr1 (by omega) hc2 with
          ⟨m, hm1, hm2, rfl⟩ | ⟨hr4, m, x, hm1, hm2, hx1, hx2, rfl⟩
        · exact h3 r m hr1 hr2 hm1 hm2 rfl
        · exact h4 r m x hr4 hr2 hm1 hm2 hx1 hx2 rfl
  · rw [countKErrorLinearComplexityLt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ ⟨hslt, hkeq⟩
    have := kErrorLinearComplexity_le_linearComplexity (k := 2) s
    omega

/-- **Theorem 3.1 (3-error even-weight corollary)** (`main.tex:652-656`): Because changing 3 bits
of an even-weight sequence produces an odd-weight sequence (linear complexity $2^n$), the
3-error linear complexity counting function for sequences with linear complexity $< 2^n$ is
identical to the 2-error counting function of Theorem 3.1. -/
theorem theorem_3_1_three_error (n L : ℕ) :
    countKErrorLinearComplexityLt n 3 L = countKErrorLinearComplexityLt n 2 L :=
  countKErrorLinearComplexityLt_succ_of_even n 2 L ⟨1, rfl⟩

/-! ### Concrete $n = 4$ example from `main.tex:621-648` -/

/-- Exact verification of every value in the $n = 4$ illustrative example (`main.tex:621-648`),
together with the total count $2^{15}$ of all $16$-periodic binary sequences with linear
complexity $< 16$. -/
theorem example_theorem_3_1_n4 :
    countKErrorLinearComplexityLt 4 2 (LParam 4 2 1) = 2 ^ 12 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 3 1) = 2 ^ 8 * ((2 ^ 3).choose 2 + 1) ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 3 2) = 17 * 2 ^ 9 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 3 3) = 5 * 2 ^ 10 ∧
    countKErrorLinearComplexityLt 4 2 0 = 121 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 1) = 121 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 2) = 242 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 3) = 484 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 4) = 776 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 5) = 1744 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 6) = 2336 ∧
    countKErrorLinearComplexityLt 4 2 (LParam 4 4 7) = 1600 ∧
    (∑ L ∈ Finset.range 16, countKErrorLinearComplexityLt 4 2 L) = 2 ^ 15 := by
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hc8 : (8 : ℕ).choose 2 = 28 := by decide
  have hc16 : (16 : ℕ).choose 2 = 120 := by decide
  have h21 : countKErrorLinearComplexityLt 4 2 13 = 2 ^ 12 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 2) (m := 2) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc4] at h; exact h
  have h31 : countKErrorLinearComplexityLt 4 2 9 = 2 ^ 8 * ((2 ^ 3).choose 2 + 1) := by
    have h := theorem_3_1_branch2 (n := 4) (r := 3) (c := 1) (by omega) (by omega) (by omega)
      (by norm_num)
    rw [LParam_eq] at h; rw [show 2 ^ 4 - 2 ^ 3 + 1 = 9 by norm_num] at h
    exact h
  have h32 : countKErrorLinearComplexityLt 4 2 10 = 17 * 2 ^ 9 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 3) (m := 2) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc8] at h; exact h
  have h33 : countKErrorLinearComplexityLt 4 2 11 = 5 * 2 ^ 10 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 3) (m := 3) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc8] at h; exact h
  have h0 : countKErrorLinearComplexityLt 4 2 0 = 121 := by
    rw [theorem_3_1_zero]; norm_num [hc16]
  have h41 : countKErrorLinearComplexityLt 4 2 1 = 121 := by
    have h := theorem_3_1_branch2 (n := 4) (r := 4) (c := 1) (by omega) (by omega) (by omega)
      (by norm_num)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h42 : countKErrorLinearComplexityLt 4 2 2 = 242 := by
    have h := theorem_3_1_branch2 (n := 4) (r := 4) (c := 2) (by omega) (by omega) (by omega)
      (by norm_num)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h43 : countKErrorLinearComplexityLt 4 2 3 = 484 := by
    have h := theorem_3_1_branch2 (n := 4) (r := 4) (c := 3) (by omega) (by omega) (by omega)
      (by norm_num)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h44 : countKErrorLinearComplexityLt 4 2 4 = 776 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 4) (m := 2) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h45 : countKErrorLinearComplexityLt 4 2 5 = 1744 := by
    have h := theorem_3_1_branch4 (n := 4) (r := 4) (m := 2) (x := 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by norm_num)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h46 : countKErrorLinearComplexityLt 4 2 6 = 2336 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 4) (m := 3) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h47 : countKErrorLinearComplexityLt 4 2 7 = 1600 := by
    have h := theorem_3_1_branch3 (n := 4) (r := 4) (m := 4) (by omega) (by omega) (by omega)
      (by omega)
    rw [LParam_eq] at h; norm_num [hc16] at h; exact h
  have h8 : countKErrorLinearComplexityLt 4 2 8 = 0 :=
    countKErrorLinearComplexityLt_two_sub_two_pow (n := 4) (j := 3) (by omega)
  have h12 : countKErrorLinearComplexityLt 4 2 12 = 0 :=
    countKErrorLinearComplexityLt_two_sub_two_pow (n := 4) (j := 2) (by omega)
  have h14 : countKErrorLinearComplexityLt 4 2 14 = 0 :=
    countKErrorLinearComplexityLt_two_sub_two_pow (n := 4) (j := 1) (by omega)
  have h15 : countKErrorLinearComplexityLt 4 2 15 = 0 :=
    countKErrorLinearComplexityLt_two_sub_two_pow (n := 4) (j := 0) (by omega)
  refine ⟨h21, h31, h32, h33, h0, h41, h42, h43, h44, h45, h46, h47, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, h0, h41, h42, h43, h44, h45, h46, h47, h8, h31, h32, h33, h12, h21,
    h14, h15]
  norm_num [hc8]

end

end Papers.arxiv_1112_6047
