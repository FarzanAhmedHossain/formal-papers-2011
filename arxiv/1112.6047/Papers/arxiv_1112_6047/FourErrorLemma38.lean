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
public import Mathlib.Data.Rat.Defs
import Papers.arxiv_1112_6047.Preliminaries
import Papers.arxiv_1112_6047.QuotientFramework
import Papers.arxiv_1112_6047.DyadicMaps
import Papers.arxiv_1112_6047.DyadicCounting
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4-Error Linear Complexity Counting Function: Lemma 3.8

This module formalizes Lemma 3.8 of Zhou–Liu–Liu (`arXiv:1112.6047`, `main.tex:746-785`), giving
the exact counting function $N_4(2^{n-1} - 2^{n-m})$ ($2 \le m \le n$) for $2^n$-periodic binary
sequences with linear complexity $< 2^n$, together with the concrete numerical check
$N_4(15) = 4587520$ at $n = 5, m = 5$.

## Main definitions and results

- `lem38E1`–`lem38E8`, `lem38Coeff`: verbatim rational-valued definitions of $E1,\dots,E8$ and
  the bracketed coefficient of Lemma 3.8 (`main.tex:750-782`).
- `lemma_3_8`: Lemma 3.8 ($2 \le m \le n$).
- `lemma_3_8_example_n5_m5`: $N_4(15) = 4587520$ at $n = 5, m = 5$ (`main.tex:784-785`).
-/

namespace Papers.arxiv_1112_6047

public section

/-! ### Verbatim rational definitions of `E1`–`E8` and the Lemma 3.8 coefficient -/

/-- Term $E1$ from Lemma 3.8 (`main.tex:753-754`). -/
def lem38E1 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ m).choose 2 : ℚ) * ((2 ^ m).choose 2 : ℚ)

/-- Term $E2$ from Lemma 3.8 (`main.tex:756-760`). -/
def lem38E2 (n m : ℕ) : ℚ :=
  4 * ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ (m - 1)).choose 2 : ℚ) *
      ((2 ^ (m - 1)).choose 2 : ℚ)
    - ((2 ^ (n - m)).choose 2 : ℚ) *
        ((2 ^ (2 * m - 2) : ℚ) +
          (2 ^ (m + 1) : ℚ) * (((2 ^ (m - 1)).choose 2 : ℚ) - (2 ^ (m - 2) : ℚ)))

/-- Term $E3$ from Lemma 3.8 (`main.tex:762`). -/
def lem38E3 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m)).choose 3 : ℚ) * ((3 : ℕ).choose 1 : ℚ) * ((2 ^ m).choose 2 : ℚ) *
    (2 ^ m : ℚ) * (2 ^ m : ℚ)

/-- Term $E4$ from Lemma 3.8 (`main.tex:764-767`). -/
def lem38E4 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m)).choose 3 : ℚ) * ((3 : ℕ).choose 1 : ℚ) * ((2 ^ (m - 1)).choose 2 : ℚ) *
      (2 ^ (2 * m + 1) : ℚ)
    - ((2 ^ (n - m)).choose 3 : ℚ) * ((3 : ℕ).choose 1 : ℚ) * (2 ^ (3 * m - 1) : ℚ)

/-- Term $E5$ from Lemma 3.8 (`main.tex:769`). -/
def lem38E5 (n m : ℕ) : ℚ :=
  ((2 ^ (n - m)).choose 2 : ℚ) * ((2 : ℕ).choose 1 : ℚ) * ((2 ^ m).choose 3 : ℚ) * (2 ^ m : ℚ)

/-- Term $E6$ from Lemma 3.8 (`main.tex:771-774`). -/
def lem38E6 (n m : ℕ) : ℚ :=
  (2 ^ (m + 2) : ℚ) * ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ (m - 1)).choose 3 : ℚ)
    - ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ (m - 1) : ℚ) - 2) * (2 ^ (2 * m) : ℚ)

/-- Term $E7$ from Lemma 3.8 (`main.tex:776`). -/
def lem38E7 (n m : ℕ) : ℚ :=
  (2 ^ (n - m) : ℚ) * ((2 ^ m).choose 4 : ℚ)

/-- Term $E8$ from Lemma 3.8 (`main.tex:778-782`). -/
def lem38E8 (n m : ℕ) : ℚ :=
  (2 ^ (n - m + 1) : ℚ) * ((2 ^ (m - 1)).choose 4 : ℚ)
    - ((2 ^ (n - m + 1) : ℚ) * (2 ^ (m - 2) : ℚ) * ((2 ^ (m - 1) - 2).choose 2 : ℚ)
        - (2 ^ (n - m + 1) : ℚ) * ((2 ^ (m - 2)).choose 2 : ℚ))

/-- Bracketed coefficient $\binom{2^n}{4} - E1 + E2/4 - E3 + E4/2 - E5 + E6/4 - E7 + E8/8$
of Lemma 3.8 (`main.tex:751`). -/
def lem38Coeff (n m : ℕ) : ℚ :=
  ((2 ^ n).choose 4 : ℚ) - lem38E1 n m + lem38E2 n m / 4 - lem38E3 n m + lem38E4 n m / 2 -
    lem38E5 n m + lem38E6 n m / 4 - lem38E7 n m + lem38E8 n m / 8

/-! ### Rational binomial identities -/

private lemma rat_choose_two_38 (N : ℕ) :
    (N.choose 2 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have h : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hq : (2 : ℚ) * ((m + 1).choose 2 : ℚ) = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢; linarith

private lemma rat_choose_three_38 (N : ℕ) :
    (N.choose 3 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) / 6 := by
  have h : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
    have := Nat.descFactorial_eq_factorial_mul_choose N 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
    linarith [show (N - 2) * ((N - 1) * N) = N * (N - 1) * (N - 2) by ring]
  rcases Nat.lt_or_ge N 2 with hlt | hge
  · interval_cases N <;> norm_num [Nat.choose_eq_zero_of_lt]
  · have hq : (6 : ℚ) * (N.choose 3 : ℚ) = (N : ℚ) * ((N - 1 : ℕ) : ℚ) * ((N - 2 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hge] at hq
    push_cast at hq; linarith

private lemma rat_choose_four_38 (N : ℕ) :
    (N.choose 4 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N : ℚ) - 3) / 24 := by
  have h : 24 * N.choose 4 = N * (N - 1) * (N - 2) * (N - 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose N 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.sub_zero] at this
    linarith [show (N - 3) * ((N - 2) * ((N - 1) * N)) = N * (N - 1) * (N - 2) * (N - 3) by ring]
  rcases Nat.lt_or_ge N 3 with hlt | hge
  · interval_cases N <;> norm_num [Nat.choose_eq_zero_of_lt]
  · have hq : (24 : ℚ) * (N.choose 4 : ℚ) =
        (N : ℚ) * ((N - 1 : ℕ) : ℚ) * ((N - 2 : ℕ) : ℚ) * ((N - 3 : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_sub hge] at hq
    push_cast at hq; linarith

/-- Algebraic identity equating the 5-shape dyadic fiber sum to `lem38Coeff (k + 1) (k + 1 - t)`. -/
private lemma lem38Coeff_eq_dyadic {k t : ℕ} (ht : t + 1 ≤ k) :
    let K : ℕ := 2 ^ t
    let S : ℕ := 2 ^ (k - t)
    let H : ℕ := 2 ^ (k - t - 1)
    ((16 * (K.choose 4 * S ^ 4) +
        8 * (K * (K - 1).choose 2 * (2 * H.choose 2) * S ^ 2) +
        4 * (K.choose 2 * (2 * H.choose 2) ^ 2 +
          K * (K - 1) * (2 * H.choose 3) * S) +
        2 * (2 * K * H.choose 4) : ℕ) : ℚ) =
      lem38Coeff (k + 1) (k + 1 - t) := by
  dsimp only
  set m : ℕ := k + 1 - t
  have hnm : k + 1 - m = t := by omega
  have hm1 : m - 1 = k - t := by omega
  have hm2 : m - 2 = k - t - 1 := by omega
  have h2m2 : 2 * m - 2 = 2 * (k - t - 1) + 2 := by omega
  have h3m1 : 3 * m - 1 = 3 * (k - t - 1) + 5 := by omega
  set K : ℚ := (2 ^ t : ℚ)
  set H : ℚ := (2 ^ (k - t - 1) : ℚ)
  have hS_nat : 2 ^ (k - t) = 2 * 2 ^ (k - t - 1) := by
    conv_lhs => rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
  have h2m_nat : 2 ^ m = 4 * 2 ^ (k - t - 1) := by
    rw [show m = (k - t - 1) + 2 by omega, pow_add]; ring
  have h2k1_nat : 2 ^ (k + 1) = 4 * 2 ^ t * 2 ^ (k - t - 1) := by
    rw [show k + 1 = 2 + t + (k - t - 1) by omega, pow_add, pow_add]; ring
  have hK1_pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have hS_ge2 : 2 ≤ 2 ^ (k - t) := by
    rw [hS_nat]; have : 1 ≤ 2 ^ (k - t - 1) := Nat.one_le_pow _ _ (by norm_num); omega
  have hS_q : (2 : ℚ) ^ (k - t) = 2 * H := by
    rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
  have h2m_q : (2 : ℚ) ^ m = 4 * H := by
    rw [show m = (k - t - 1) + 2 by omega, pow_add]; dsimp only [H]; ring
  have h2m1_q : (2 : ℚ) ^ (m + 1) = 8 * H := by rw [pow_succ, h2m_q]; ring
  have h2m2_q : (2 : ℚ) ^ (m + 2) = 16 * H := by rw [pow_succ, h2m1_q]; ring
  have h22m_q : (2 : ℚ) ^ (2 * m) = 16 * H ^ 2 := by
    rw [mul_comm 2 m, pow_mul, h2m_q]; ring
  have h22m1_q : (2 : ℚ) ^ (2 * m + 1) = 32 * H ^ 2 := by rw [pow_succ, h22m_q]; ring
  have h22m_2_q : (2 : ℚ) ^ (2 * m - 2) = 4 * H ^ 2 := by
    rw [h2m2, pow_add, mul_comm 2 (k - t - 1), pow_mul]; dsimp only [H]; ring
  have h23m1_q : (2 : ℚ) ^ (3 * m - 1) = 32 * H ^ 3 := by
    rw [h3m1, pow_add, mul_comm 3 (k - t - 1), pow_mul]; dsimp only [H]; ring
  have ht1_q : (2 : ℚ) ^ (t + 1) = 2 * K := by rw [pow_succ]; dsimp only [K]; ring
  have h3c1 : ((3 : ℕ).choose 1 : ℚ) = 3 := by norm_num
  have h2c1 : ((2 : ℕ).choose 1 : ℚ) = 2 := by norm_num
  unfold lem38Coeff lem38E1 lem38E2 lem38E3 lem38E4 lem38E5 lem38E6 lem38E7 lem38E8
  rw [hnm, hm1, hm2]
  push_cast
  simp only [rat_choose_two_38, rat_choose_three_38, rat_choose_four_38, h3c1, h2c1]
  rw [Nat.cast_sub hK1_pos, Nat.cast_sub hS_ge2, h2k1_nat, h2m_nat, hS_nat]
  push_cast
  rw [hS_q, h2m_q, h2m1_q, h2m2_q, h22m_q, h22m1_q, h22m_2_q, h23m1_q, ht1_q]
  dsimp only [K, H]
  ring

/-! ### Fiber decomposition for 4-error ball at `d = 2 ^ t` -/

private lemma ballEven_four_eq (k : ℕ) :
    ballEven k 4 = insert (0 : Fin (2 ^ k) → ZMod 2) (weightShell k 2 ∪ weightShell k 4) := by
  ext e
  simp only [mem_ballEven, Finset.mem_insert, Finset.mem_union, mem_weightShell]
  constructor
  · rintro ⟨hle, ⟨q, hq⟩⟩
    rcases (by omega : hammingNorm e = 0 ∨ hammingNorm e = 2 ∨ hammingNorm e = 4) with
      h0 | h2 | h4
    · exact Or.inl (hammingNorm_eq_zero.mp h0)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h4)
  · rintro (rfl | h2 | h4)
    · exact ⟨by simp, ⟨0, by simp⟩⟩
    · exact ⟨by omega, ⟨1, by omega⟩⟩
    · exact ⟨by omega, ⟨2, by omega⟩⟩

/-- Helper: given any `i : Fin (2 ^ k)` and `t + 1 ≤ k`, pick `i'` in the same mod-$2^t$ class
and opposite mod-$2^{t+1}$ half. -/
private lemma exists_opp_half {k t : ℕ} (ht : t + 1 ≤ k) (i : Fin (2 ^ k)) :
    ∃ i' : Fin (2 ^ k),
      dyadicPhiHom k t (by omega) (unitSeq i + unitSeq i') = 0 ∧
      dyadicSigmaHom k t (by omega) (unitSeq i + unitSeq i') = 1 := by
  have ht' : t ≤ k := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
    rw [card_halfClassFiber ht]; positivity :
      0 < (halfClassFiber k t (classOf k t i) (!halfOf t i)).card)
  rcases mem_halfClassFiber.mp hj with ⟨hcl, hhf⟩
  refine ⟨j, ?_, ?_⟩
  · rw [map_add, dyadicPhiHom_apply, dyadicPhiHom_apply, dyadicPhi_unitSeq ht' i,
      dyadicPhi_unitSeq ht' j]
    have hidx : (⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ t)) =
        ⟨j.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext; dsimp only; rw [← classOf_val, ← classOf_val, hcl]
    rw [hidx, add_self_zmod2]
  · rw [map_add, dyadicSigmaHom_apply, dyadicSigmaHom_apply, dyadicSigma_unitSeq ht' i,
      dyadicSigma_unitSeq ht' j]
    cases hi : halfOf t i
    · rw [hi] at hhf
      simp [Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hi),
        (halfOf_eq_true_iff j).mp hhf]
    · rw [hi] at hhf
      simp [(halfOf_eq_true_iff i).mp hi,
        Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff j).mp hhf)]

/-- Fiber `W(w) = 0` contributes `0` good cosets at `d = 2 ^ t` (`t + 1 ≤ k`). -/
private lemma goodCosetCard_halfFiber_four_zero {k t : ℕ} (ht : t + 1 ≤ k) :
    goodCosetCard (halfFiber k 4 0) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) = 0 := by
  have ht' : t ≤ k := by omega
  rw [goodCosetCard_congr_dyadicPhi_sigma ht']
  refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun B hB ↦ ?_
  have hB2 : hammingNorm B ≤ 2 := by
    have := mem_halfFiber_zero.mp hB; omega
  rcases (by omega : hammingNorm B = 0 ∨ 1 ≤ hammingNorm B) with h0 | hpos
  · have hB0 : B = 0 := hammingNorm_eq_zero.mp h0
    let i0 : Fin (2 ^ k) := ⟨0, by positivity⟩
    obtain ⟨j, hphi, hsig⟩ := exists_opp_half ht i0
    refine ⟨unitSeq i0 + unitSeq j, ?_, ?_, ?_⟩
    · rw [mem_halfFiber_zero]
      have hle : hammingNorm (unitSeq i0 + unitSeq j) ≤ 2 :=
        (hammingNorm_add_le_add _ _).trans (by rw [hammingNorm_unitSeq, hammingNorm_unitSeq])
      omega
    · rw [hB0, map_zero, hphi]
    · rw [hB0, map_zero, hsig]; exact one_ne_zero
  · have hcard_pos : 0 < (seqSupport B).card := by rw [card_seqSupport_eq_hammingNorm]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨j, hphi, hsig⟩ := exists_opp_half ht i
    let B' : Fin (2 ^ k) → ZMod 2 := B + (unitSeq i + unitSeq j)
    refine ⟨B', ?_, ?_, ?_⟩
    · rw [mem_halfFiber_zero]
      have hrm : hammingNorm (B + unitSeq i) = hammingNorm B - 1 := by
        have hsupp : seqSupport (B + unitSeq i) = (seqSupport B).erase i := by
          ext x
          simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_erase]
          by_cases hxi : x = i
          · subst hxi
            have hBi : B x = 1 := (zmod2_ne_zero_iff_eq_one _).mp (mem_seqSupport.mp hi)
            simp [hBi, CharTwo.add_self_eq_zero]
          · simp [hxi]
        rw [← card_seqSupport_eq_hammingNorm, hsupp, Finset.card_erase_of_mem hi,
          card_seqSupport_eq_hammingNorm]
      have hB'_eq : B' = (B + unitSeq i) + unitSeq j := by dsimp [B']; rw [add_assoc]
      have hle : hammingNorm B' ≤ 2 := by
        rw [hB'_eq]
        calc
          hammingNorm ((B + unitSeq i) + unitSeq j) ≤
              hammingNorm (B + unitSeq i) + hammingNorm (unitSeq j) := hammingNorm_add_le_add _ _
          _ = hammingNorm B - 1 + 1 := by rw [hrm, hammingNorm_unitSeq]
          _ ≤ 2 := by omega
      omega
    · dsimp [B']; rw [map_add, hphi, add_zero]
    · dsimp [B']; rw [map_add, hsig]
      intro heq
      have h1 : (1 : ZMod 2) = 0 := by
        have := congr_arg (dyadicSigmaHom k t ht' B + ·) heq
        simp [← add_assoc, CharTwo.add_self_eq_zero] at this
      exact one_ne_zero h1

/-- Fiber `W(w) = 2` contributes `0` good cosets at `d = 2 ^ t` (`t + 1 ≤ k`). -/
private lemma goodCosetCard_halfFiber_four_two {k t : ℕ} (ht : t + 1 ≤ k)
    {w : Fin (2 ^ k) → ZMod 2} (hw : hammingNorm w = 2) :
    goodCosetCard (halfFiber k 4 w) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) = 0 := by
  have ht' : t ≤ k := by omega
  rw [goodCosetCard_congr_dyadicPhi_sigma ht']
  refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun B hB ↦ ?_
  have hsd_le : (seqSupport B \ seqSupport w).card ≤ 1 := by
    have := mem_halfFiber.mp hB
    rw [hammingNorm_add_add_hammingNorm, hw] at this
    omega
  -- Pick `i`: if `seqSupport B \ seqSupport w` is nonempty pick its unique element `c`;
  -- otherwise pick an element `a ∈ seqSupport w`.
  by_cases hemp : (seqSupport B \ seqSupport w).Nonempty
  · obtain ⟨c, hc⟩ := hemp
    obtain ⟨c', hphi, hsig⟩ := exists_opp_half ht c
    let B' : Fin (2 ^ k) → ZMod 2 := B + (unitSeq c + unitSeq c')
    refine ⟨B', ?_, ?_, ?_⟩
    · rw [mem_halfFiber, hammingNorm_add_add_hammingNorm, hw]
      have hsd_sub : seqSupport B' \ seqSupport w ⊆ {c'} := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB', hxw⟩
        rw [Finset.mem_singleton]
        by_contra hxc'
        have hxc : x ≠ c := by
          intro rfl
          have hcB : B x = 1 :=
            (zmod2_ne_zero_iff_eq_one _).mp (mem_seqSupport.mp (Finset.mem_sdiff.mp hc).1)
          have : B' x = 0 := by
            simp [B', Pi.add_apply, unitSeq_apply, hcB, hxc', CharTwo.add_self_eq_zero]
          exact mem_seqSupport.mp hxB' this
        have hxB : x ∈ seqSupport B := by
          rw [mem_seqSupport] at hxB' ⊢
          simpa [B', Pi.add_apply, unitSeq_apply, hxc, hxc'] using hxB'
        have hmem_sd : x ∈ seqSupport B \ seqSupport w := Finset.mem_sdiff.mpr ⟨hxB, hxw⟩
        have hcard1 : (seqSupport B \ seqSupport w).card = 1 := by
          have : 1 ≤ (seqSupport B \ seqSupport w).card := Finset.card_pos.mpr ⟨c, hc⟩
          omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu⟩
        have hcu : c = u := Finset.mem_singleton.mp (hu ▸ hc)
        have hxu : x = u := Finset.mem_singleton.mp (hu ▸ hmem_sd)
        exact hxc (hxu.trans hcu.symm)
      have hcard_le : (seqSupport B' \ seqSupport w).card ≤ 1 :=
        (Finset.card_le_card hsd_sub).trans (by simp)
      omega
    · dsimp [B']; rw [map_add, hphi, add_zero]
    · dsimp [B']; rw [map_add, hsig]
      intro heq
      have h1 : (1 : ZMod 2) = 0 := by
        have := congr_arg (dyadicSigmaHom k t ht' B + ·) heq
        simp [← add_assoc, CharTwo.add_self_eq_zero] at this
      exact one_ne_zero h1
  · have hsubw : seqSupport B ⊆ seqSupport w := by
      intro x hx
      by_contra hxw
      exact hemp ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxw⟩⟩
    have hwpos : 0 < (seqSupport w).card := by rw [card_seqSupport_eq_hammingNorm, hw]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hwpos
    obtain ⟨a', hphi, hsig⟩ := exists_opp_half ht a
    let B' : Fin (2 ^ k) → ZMod 2 := B + (unitSeq a + unitSeq a')
    refine ⟨B', ?_, ?_, ?_⟩
    · rw [mem_halfFiber, hammingNorm_add_add_hammingNorm, hw]
      have hsd_sub : seqSupport B' \ seqSupport w ⊆ {a'} := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB', hxw⟩
        rw [Finset.mem_singleton]
        by_contra hxa'
        have hxa : x ≠ a := fun h ↦ hxw (h ▸ ha)
        have hxB : x ∈ seqSupport B := by
          rw [mem_seqSupport] at hxB' ⊢
          simpa [B', Pi.add_apply, unitSeq_apply, hxa, hxa'] using hxB'
        exact hxw (hsubw hxB)
      have hcard_le : (seqSupport B' \ seqSupport w).card ≤ 1 :=
        (Finset.card_le_card hsd_sub).trans (by simp)
      omega
    · dsimp [B']; rw [map_add, hphi, add_zero]
    · dsimp [B']; rw [map_add, hsig]
      intro heq
      have h1 : (1 : ZMod 2) = 0 := by
        have := congr_arg (dyadicSigmaHom k t ht' B + ·) heq
        simp [← add_assoc, CharTwo.add_self_eq_zero] at this
      exact one_ne_zero h1

/-- Helper: counting `m`-element subsets of a single `classFiber k t r` with constant `halfOf t`. -/
private lemma card_classFiber_powersetCard_same_half {k t m : ℕ} (ht : t + 1 ≤ k) (hm : 1 ≤ m)
    (r : Fin (2 ^ t)) :
    (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1).card =
      2 * (2 ^ (k - t - 1)).choose m := by
  have hbiU :
      (((classFiber k t r).powersetCard m).filter fun B ↦ (B.image (halfOf t)).card = 1) =
        (halfClassFiber k t r false).powersetCard m ∪
        (halfClassFiber k t r true).powersetCard m := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hBm⟩, h1⟩
      rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
      cases b
      · left
        exact ⟨fun a ha ↦ mem_halfClassFiber.mpr ⟨mem_classFiber.mp (hsub ha),
          Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hBm⟩
      · right
        exact ⟨fun a ha ↦ mem_halfClassFiber.mpr ⟨mem_classFiber.mp (hsub ha),
          Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hBm⟩
    · rintro (⟨hsub, hBm⟩ | ⟨hsub, hBm⟩)
      · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hBm⟩,
          Finset.card_eq_one.mpr ⟨false, ?_⟩⟩
        ext b; simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_halfClassFiber.mp (hsub ha)).2, fun h ↦ by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact ⟨a, ha, h ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
      · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hBm⟩,
          Finset.card_eq_one.mpr ⟨true, ?_⟩⟩
        ext b; simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_halfClassFiber.mp (hsub ha)).2, fun h ↦ by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact ⟨a, ha, h ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
  have hdisj : Disjoint ((halfClassFiber k t r false).powersetCard m)
      ((halfClassFiber k t r true).powersetCard m) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rcases Finset.mem_powersetCard.mp h1 with ⟨hs1, hBm⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hs2, _⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact Bool.false_ne_true
      ((mem_halfClassFiber.mp (hs1 ha)).2.symm.trans (mem_halfClassFiber.mp (hs2 ha)).2)
  rw [hbiU, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
    Finset.card_powersetCard, card_halfClassFiber ht, card_halfClassFiber ht]
  ring

/-- Exact fiber sum for 4-error even-weight ball at `d = 2 ^ t` ($t + 1 \le k$). -/
private lemma sum_goodCosetCard_ballEven_four_pow {k t : ℕ} (ht : t + 1 ≤ k) :
    ((∑ w ∈ ballEven k 4,
        goodCosetCard (halfFiber k 4 w) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) : ℕ) : ℚ) =
      lem38Coeff (k + 1) (k + 1 - t) := by
  classical
  have ht' : t ≤ k := by omega
  have h0not : (0 : Fin (2 ^ k) → ZMod 2) ∉ weightShell k 2 ∪ weightShell k 4 := by
    simp [mem_weightShell]
  have hdisj24 : Disjoint (weightShell k 2) (weightShell k 4) := by
    rw [Finset.disjoint_left]; intro e h2 h4; rw [mem_weightShell] at h2 h4; omega
  rw [ballEven_four_eq k, Finset.sum_insert h0not, Finset.sum_union hdisj24,
    goodCosetCard_halfFiber_four_zero ht,
    Finset.sum_eq_zero (fun w hw ↦ goodCosetCard_halfFiber_four_two ht (mem_weightShell.mp hw)),
    zero_add, zero_add, sum_weightShell_eq_sum_powersetCard]
  -- Evaluate each quadruple `A` via `goodCosetCard_halfFiber_dyadicPhi_sigma`!
  have hfib4 : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 4,
      goodCosetCard (halfFiber k 4 (indicatorSeq A)) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
        (if (A.image (classOf k t)).card = 4 then 16 else 0) +
        (if (A.image (classOf k t)).card = 3 ∧
            ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 then 8 else 0) +
        (if (A.image (classOf k t)).card = 2 ∧
            ∀ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 then 4 else 0) +
        (if (A.image (classOf k t)).card = 2 ∧
            ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 then 4 else 0) +
        (if (A.image (classOf k t)).card = 1 ∧ (A.image (halfOf t)).card = 1 then 2 else 0) := by
    intro A hA
    have hA4 : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
    rw [goodCosetCard_halfFiber_dyadicPhi_sigma ht' hA4]
    have him_pos : 1 ≤ (A.image (classOf k t)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t a, Finset.mem_image_of_mem _ ha⟩
    have him_le : (A.image (classOf k t)).card ≤ 4 :=
      (Finset.card_image_le (f := classOf k t)).trans hA4.le
    rcases (by omega : (A.image (classOf k t)).card = 4 ∨
        (A.image (classOf k t)).card = 3 ∨
        (A.image (classOf k t)).card = 2 ∨
        (A.image (classOf k t)).card = 1) with hc4 | hc3 | hc2 | hc1
    · -- Shape (1, 1, 1, 1)
      have hinj : Set.InjOn (classOf k t) A := Finset.injOn_of_card_image_eq (by rw [hc4, hA4])
      have hall : ∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a₀, ha₀, rfl⟩
        have hf : A.filter (fun a ↦ classOf k t a = classOf k t a₀) = {a₀} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨ha, hcl⟩ ↦ hinj ha ha₀ hcl, fun h ↦ h.symm ▸ ⟨ha₀, rfl⟩⟩
        rw [hf, Finset.image_singleton, Finset.card_singleton]
      rw [ite_eq_left hall, hc4]; simp
    · -- Shape (2, 1, 1): unique fiber of size 2, two singletons.
      have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := classOf k t) (s := A)
        (t := A.image (classOf k t)) (fun a ha ↦ Finset.mem_image_of_mem _ ha)
      have hpos : ∀ r ∈ A.image (classOf k t), 1 ≤ (A.filter fun a ↦ classOf k t a = r).card := by
        intro r hr; rcases Finset.mem_image.mp hr with ⟨a, ha, hfa⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
      obtain ⟨r, hr, hr2, hrest1⟩ :
          ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
            ∀ r' ∈ A.image (classOf k t), r' ≠ r →
              (A.filter fun a ↦ classOf k t a = r').card = 1 := by
        have hex2 : ∃ r ∈ A.image (classOf k t), 2 ≤ (A.filter fun a ↦ classOf k t a = r).card := by
          by_contra hall1; push Not at hall1
          have hle : ∑ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card ≤
              ∑ _r ∈ A.image (classOf k t), 1 :=
            Finset.sum_le_sum fun r hr ↦ Nat.le_of_lt_succ (hall1 r hr)
          rw [Finset.sum_const, smul_eq_mul, mul_one, hc3] at hle; omega
        rcases hex2 with ⟨r, hr, hrge2⟩
        have hsum_split : (A.filter fun a ↦ classOf k t a = r).card +
            ∑ r' ∈ (A.image (classOf k t)).erase r,
              (A.filter fun a ↦ classOf k t a = r').card = 4 := by
          have := Finset.add_sum_erase (A.image (classOf k t))
            (fun b ↦ (A.filter fun a ↦ classOf k t a = b).card) hr
          omega
        have hsum_rest_ge : 2 ≤ ∑ r' ∈ (A.image (classOf k t)).erase r,
            (A.filter fun a ↦ classOf k t a = r').card := by
          calc
            2 = ∑ _r' ∈ (A.image (classOf k t)).erase r, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr, hc3]
            _ ≤ _ := Finset.sum_le_sum fun r' hr' ↦ hpos r' (Finset.mem_of_mem_erase hr')
        have hr_eq2 : (A.filter fun a ↦ classOf k t a = r).card = 2 := by omega
        refine ⟨r, hr, hr_eq2, fun r' hr' hne ↦ ?_⟩
        have hr'_er : r' ∈ (A.image (classOf k t)).erase r := Finset.mem_erase.mpr ⟨hne, hr'⟩
        have hsum2 : ∑ x ∈ (A.image (classOf k t)).erase r,
            (A.filter fun a ↦ classOf k t a = x).card = 2 := by omega
        have h1 : (A.filter fun a ↦ classOf k t a = r').card +
            ∑ x ∈ ((A.image (classOf k t)).erase r).erase r',
              (A.filter fun a ↦ classOf k t a = x).card = 2 := by
          have := Finset.add_sum_erase ((A.image (classOf k t)).erase r)
            (fun b ↦ (A.filter fun a ↦ classOf k t a = b).card) hr'_er
          omega
        have hother_ge : 1 ≤ ∑ x ∈ ((A.image (classOf k t)).erase r).erase r',
            (A.filter fun a ↦ classOf k t a = x).card := by
          calc
            1 = ∑ _x ∈ ((A.image (classOf k t)).erase r).erase r', 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hr'_er,
                Finset.card_erase_of_mem hr, hc3]
            _ ≤ _ := Finset.sum_le_sum fun x hx ↦
              hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have := hpos r' hr'; omega
      have hiff3 : (∀ r₀ ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1) ↔
          (∃ r₀ ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r₀).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1) := by
        constructor
        · intro hall; exact ⟨r, hr, hr2, hall r hr⟩
        · rintro ⟨r₀, hr₀, hc2₀, hh1₀⟩ r' hr'
          have hr₀_eq : r₀ = r := by
            by_contra hne; have := hrest1 r₀ hr₀ hne; omega
          subst hr₀_eq
          by_cases hrr' : r' = r₀
          · subst hrr'; exact hh1₀
          · rcases Finset.card_eq_one.mp (hrest1 r' hr' hrr') with ⟨x, hx⟩
            rw [hx, Finset.image_singleton, Finset.card_singleton]
      by_cases hcond : ∀ r₀ ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1
      · have hex := hiff3.mp hcond
        rw [ite_eq_left hcond, hc3]
        simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (3 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_left hex]; norm_num
      · have hnot : ¬ ∃ r₀ ∈ A.image (classOf k t),
            (A.filter fun a ↦ classOf k t a = r₀).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1 :=
          fun h ↦ hcond (hiff3.mpr h)
        rw [ite_eq_right hcond, hc3]
        simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (3 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_right hnot]
    · -- Shape (2, 2) or (3, 1)!
      have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := classOf k t) (s := A)
        (t := A.image (classOf k t)) (fun a ha ↦ Finset.mem_image_of_mem _ ha)
      rcases Finset.card_eq_two.mp hc2 with ⟨r₁, r₂, hr12, him2⟩
      rw [him2, Finset.sum_pair hr12] at hsum_fib
      have hpos1 : 1 ≤ (A.filter fun a ↦ classOf k t a = r₁).card := by
        rcases Finset.mem_image.mp (him2 ▸ Finset.mem_insert_self _ _) with ⟨a, ha, hfa⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
      have hpos2 : 1 ≤ (A.filter fun a ↦ classOf k t a = r₂).card := by
        rcases Finset.mem_image.mp
          (him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with ⟨a, ha, hfa⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
      rcases (by omega :
          ((A.filter fun a ↦ classOf k t a = r₁).card = 2 ∧
            (A.filter fun a ↦ classOf k t a = r₂).card = 2) ∨
          ((A.filter fun a ↦ classOf k t a = r₁).card = 3 ∧
            (A.filter fun a ↦ classOf k t a = r₂).card = 1) ∨
          ((A.filter fun a ↦ classOf k t a = r₁).card = 1 ∧
            (A.filter fun a ↦ classOf k t a = r₂).card = 3)) with
        ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
      · -- Shape (2, 2)
        have hno3 : ¬ ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
          rintro ⟨r, hr, hc3', _⟩
          rw [him2] at hr
          rcases Finset.mem_insert.mp hr with rfl | h
          · omega
          · rw [Finset.mem_singleton.mp h] at hc3'; omega
        have hall2 : ∀ r ∈ A.image (classOf k t),
            (A.filter fun a ↦ classOf k t a = r).card = 2 := by
          intro r hr; rw [him2] at hr
          rcases Finset.mem_insert.mp hr with rfl | h
          · exact hf1
          · rw [Finset.mem_singleton.mp h]; exact hf2
        by_cases hcond : ∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1
        · have hboth : ∀ r ∈ A.image (classOf k t),
              (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
            fun r hr ↦ ⟨hall2 r hr, hcond r hr⟩
          rw [ite_eq_left hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_left hboth, ite_eq_right hno3]; norm_num
        · have hnboth : ¬ ∀ r ∈ A.image (classOf k t),
              (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
            fun h ↦ hcond fun r hr ↦ (h r hr).2
          rw [ite_eq_right hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_right hnboth, ite_eq_right hno3]
      · -- Shape (3, 1) with `r₁` of size 3
        have hno22 : ¬ ∀ r ∈ A.image (classOf k t),
            (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
          intro h
          have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).1; omega
        have h1_auto : ((A.filter fun a ↦ classOf k t a = r₂).image (halfOf t)).card = 1 := by
          rcases Finset.card_eq_one.mp hf2 with ⟨x, hx⟩
          rw [hx, Finset.image_singleton, Finset.card_singleton]
        have hiff31 : (∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) ↔
            (∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) := by
          constructor
          · intro hall; exact ⟨r₁, him2 ▸ Finset.mem_insert_self _ _, hf1,
              hall r₁ (him2 ▸ Finset.mem_insert_self _ _)⟩
          · rintro ⟨r, hr, hc3', hh1⟩ r' hr'
            rw [him2] at hr hr'
            have hr_eq : r = r₁ := by
              rcases Finset.mem_insert.mp hr with h | h
              · exact h
              · rw [Finset.mem_singleton.mp h, hf2] at hc3'; omega
            subst hr_eq
            rcases Finset.mem_insert.mp hr' with rfl | h'
            · exact hh1
            · rw [Finset.mem_singleton.mp h']; exact h1_auto
        by_cases hcond : ∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1
        · rw [ite_eq_left hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_right hno22, ite_eq_left (hiff31.mp hcond)]; norm_num
        · have hnot : ¬ ∃ r ∈ A.image (classOf k t),
              (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
            fun h ↦ hcond (hiff31.mpr h)
          rw [ite_eq_right hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_right hno22, ite_eq_right hnot]
      · -- Shape (1, 3) with `r₂` of size 3
        have hno22 : ¬ ∀ r ∈ A.image (classOf k t),
            (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
          intro h
          have := (h r₁ (him2 ▸ Finset.mem_insert_self _ _)).1; omega
        have h1_auto : ((A.filter fun a ↦ classOf k t a = r₁).image (halfOf t)).card = 1 := by
          rcases Finset.card_eq_one.mp hf1 with ⟨x, hx⟩
          rw [hx, Finset.image_singleton, Finset.card_singleton]
        have hiff13 : (∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) ↔
            (∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) := by
          constructor
          · intro hall
            have hr2_mem : r₂ ∈ A.image (classOf k t) :=
              him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact ⟨r₂, hr2_mem, hf2, hall r₂ hr2_mem⟩
          · rintro ⟨r, hr, hc3', hh1⟩ r' hr'
            rw [him2] at hr hr'
            have hr_eq : r = r₂ := by
              rcases Finset.mem_insert.mp hr with h | h
              · rw [h, hf1] at hc3'; omega
              · exact Finset.mem_singleton.mp h
            subst hr_eq
            rcases Finset.mem_insert.mp hr' with rfl | h'
            · exact h1_auto
            · rw [Finset.mem_singleton.mp h']; exact hh1
        by_cases hcond : ∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1
        · rw [ite_eq_left hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_right hno22, ite_eq_left (hiff13.mp hcond)]; norm_num
        · have hnot : ¬ ∃ r ∈ A.image (classOf k t),
              (A.filter fun a ↦ classOf k t a = r).card = 3 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
            fun h ↦ hcond (hiff13.mpr h)
          rw [ite_eq_right hcond, hc2]
          simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte, zero_add, add_zero, true_and]
          rw [ite_eq_right hno22, ite_eq_right hnot]
    · -- Shape (4)
      rcases Finset.card_eq_one.mp hc1 with ⟨r₀, hr₀⟩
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
  rw [Finset.sum_congr rfl hfib4, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  -- Evaluate all five counts via `DyadicCounting`!
  have h1 := card_powersetCard_distinct_classes (n := k) (t := t) (k := 4) ht'
  have h2 := card_powersetCard_main_and_singletons (n := k) (t := t) (m := 2) (l := 2) ht'
    (by omega) (fun _ B ↦ (B.image (halfOf t)).card = 1) (2 * (2 ^ (k - t - 1)).choose 2)
    (fun r ↦ card_classFiber_powersetCard_same_half ht (by omega) r)
  have h3_sum := sum_quads_22_by_classes (n := k) (t := t)
    (fun _ B ↦ (B.image (halfOf t)).card = 1) (2 * (2 ^ (k - t - 1)).choose 2)
    (fun r ↦ card_classFiber_powersetCard_same_half ht (by omega) r) (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h3_sum
  have h4 := card_powersetCard_main_and_singletons (n := k) (t := t) (m := 3) (l := 1) ht'
    (by omega) (fun _ B ↦ (B.image (halfOf t)).card = 1) (2 * (2 ^ (k - t - 1)).choose 3)
    (fun r ↦ card_classFiber_powersetCard_same_half ht (by omega) r)
  simp only [Nat.choose_one_right, pow_one] at h4
  have h5 := card_powersetCard_single_half (n := k) (t := t) (k := 4) ht (by omega)
  rw [h1, h2, h3_sum, h4, h5]
  rw [← lem38Coeff_eq_dyadic ht]
  congr 1
  ring

/-! ### Lemma 3.8 and its $n = 5, m = 5$ concrete example -/

/-- **Lemma 3.8** (`main.tex:746-782`): For `2 ≤ m ≤ n`, the number of $2^n$-periodic binary
sequences with linear complexity $< 2^n$ and 4-error linear complexity $2^{n-1} - 2^{n-m}$ is
`lem38Coeff n m * 2 ^ (2 ^ (n - 1) - 2 ^ (n - m) - 1)`. -/
theorem lemma_3_8 {n m : ℕ} (hm1 : 2 ≤ m) (hm2 : m ≤ n) :
    (countKErrorLinearComplexityLt n 4 (2 ^ (n - 1) - 2 ^ (n - m)) : ℚ) =
      lem38Coeff n m * (2 ^ (2 ^ (n - 1) - 2 ^ (n - m) - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t : ℕ := k + 1 - m
  have ht : t + 1 ≤ k := by omega
  have hlt : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : 1 ≤ 2 ^ k - 2 ^ t := by omega
  have hc2 : 2 ^ k - 2 ^ t < 2 ^ k := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num); omega
  rw [countKErrorLinearComplexityLt_fiber_split hc1 hc2]
  have hd : 2 ^ k - (2 ^ k - 2 ^ t) = 2 ^ t := by omega
  rw [hd, Nat.cast_mul, sum_goodCosetCard_ballEven_four_pow ht, show k + 1 - t = m by omega]
  push_cast
  ring

/-- Concrete numerical verification from `main.tex:784-785`: for $n = 5, m = 5$,
$N_4(15) = 4587520$. -/
theorem lemma_3_8_example_n5_m5 :
    countKErrorLinearComplexityLt 5 4 15 = 4587520 := by
  have hq := lemma_3_8 (n := 5) (m := 5) (by omega) (by omega)
  have h15 : 2 ^ (5 - 1) - 2 ^ (5 - 5) = 15 := by norm_num
  rw [h15] at hq
  have hc32 : (32 : ℕ).choose 4 = 35960 := by decide
  have hc16 : (16 : ℕ).choose 4 = 1820 := by decide
  have hc14 : (14 : ℕ).choose 2 = 91 := by decide
  have hc8 : (8 : ℕ).choose 2 = 28 := by decide
  have hc12 : (1 : ℕ).choose 2 = 0 := by decide
  have hc13 : (1 : ℕ).choose 3 = 0 := by decide
  unfold lem38Coeff lem38E1 lem38E2 lem38E3 lem38E4 lem38E5 lem38E6 lem38E7 lem38E8 at hq
  norm_num [hc32, hc16, hc14, hc8, hc12, hc13] at hq
  exact_mod_cast hq

end

end Papers.arxiv_1112_6047
