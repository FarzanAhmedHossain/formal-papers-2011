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
import Papers.arxiv_1112_6047.TwoError
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Error Linear Complexity Counting Functions (Theorems 3.2 and 3.3)

This module formalizes Theorems 3.2 and 3.3 of Zhou–Liu–Liu (`arXiv:1112.6047`):

- `thm32F` and `thm32G`: verbatim rational-valued definitions of $f(n, m)$ and $g(n, m)$ from
  Theorem 3.2 (`main.tex:666-677`).
- `theorem_3_2_zero`, `theorem_3_2_branch2`, `theorem_3_2_branch3`, `theorem_3_2_branch4`,
  `theorem_3_2_others`, `theorem_3_2_four_error`: Theorem 3.2 and its 4-error odd-weight
  consequence.
- `theorem_3_3_zero`, `theorem_3_3_branch2`, `theorem_3_3_branch3`, `theorem_3_3_branch4`,
  `theorem_3_3_others`: Theorem 3.3 (with sharp $r > 2$ / $r \ge 2$ boundary bounds), plus
  compiling counterexamples `theorem_3_3_literal_others_counterexample_n2` and
  `theorem_3_3_literal_others_counterexample_n4` to the literal `r > 3` / `0, others` boundary
  clause in `main.tex:705-725`.
-/

namespace Papers.arxiv_1112_6047

public section

/-! ### Auxiliary functions `f(n, m)` and `g(n, m)` from Theorem 3.2 -/

/-- Auxiliary function $f(n, m)$ from Theorem 3.2 (`main.tex:666-670`), evaluated in `ℚ` so
$2^{n-m-1} \binom{2^{m-1}}{3}$ is exact even at the boundary $m = n$. -/
def thm32F (n m : ℕ) : ℚ :=
  ((2 ^ n).choose 3 : ℚ)
    - (2 ^ (n - m) : ℚ) * ((2 ^ m).choose 3 : ℚ)
    - ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ m).choose 2 : ℚ) * (2 ^ (m + 1) : ℚ)
    + ((2 ^ (n - m)).choose 2 : ℚ) * (2 ^ (2 * m) : ℚ) * ((2 ^ (m - 2) : ℚ) - 1)
    + (2 : ℚ) ^ ((n : ℤ) - m - 1) * ((2 ^ (m - 1)).choose 3 : ℚ)
    - (2 ^ (n - 2) : ℚ) * ((2 ^ (m - 2) : ℚ) - 1)

/-- Auxiliary function $g(n, m)$ from Theorem 3.2 (`main.tex:672-677`), evaluated in `ℚ`. -/
def thm32G (n m : ℕ) : ℚ :=
  ((2 ^ n).choose 3 : ℚ)
    - ((2 ^ (m - 2) : ℚ) - 1) * (2 ^ (n + 1) : ℚ)
    - ((2 ^ (m - 1) : ℚ) - 1) * ((2 ^ (n - m)).choose 2 : ℚ) * (2 ^ (m + 1) : ℚ)
    - 3 * (2 : ℚ) ^ ((n : ℤ) - m - 2) *
        (((2 ^ m).choose 3 : ℚ) - 4 * ((2 ^ (m - 1)).choose 2 : ℚ))
    - ((2 ^ (n - m)).choose 2 : ℚ) *
        (((2 ^ m).choose 2 : ℚ) - (2 ^ (m - 1) : ℚ)) * (2 ^ m : ℚ)

theorem thm32F_eq (n m : ℕ) :
    thm32F n m =
      ((2 ^ n).choose 3 : ℚ)
        - (2 ^ (n - m) : ℚ) * ((2 ^ m).choose 3 : ℚ)
        - ((2 ^ (n - m)).choose 2 : ℚ) * ((2 ^ m).choose 2 : ℚ) * (2 ^ (m + 1) : ℚ)
        + ((2 ^ (n - m)).choose 2 : ℚ) * (2 ^ (2 * m) : ℚ) * ((2 ^ (m - 2) : ℚ) - 1)
        + (2 : ℚ) ^ ((n : ℤ) - m - 1) * ((2 ^ (m - 1)).choose 3 : ℚ)
        - (2 ^ (n - 2) : ℚ) * ((2 ^ (m - 2) : ℚ) - 1) := by
  rfl

theorem thm32G_eq (n m : ℕ) :
    thm32G n m =
      ((2 ^ n).choose 3 : ℚ)
        - ((2 ^ (m - 2) : ℚ) - 1) * (2 ^ (n + 1) : ℚ)
        - ((2 ^ (m - 1) : ℚ) - 1) * ((2 ^ (n - m)).choose 2 : ℚ) * (2 ^ (m + 1) : ℚ)
        - 3 * (2 : ℚ) ^ ((n : ℤ) - m - 2) *
            (((2 ^ m).choose 3 : ℚ) - 4 * ((2 ^ (m - 1)).choose 2 : ℚ))
        - ((2 ^ (n - m)).choose 2 : ℚ) *
            (((2 ^ m).choose 2 : ℚ) - (2 ^ (m - 1) : ℚ)) * (2 ^ m : ℚ) := by
  rfl

/-! ### Rational binomial identities for `thm32F` and `thm32G` -/

private lemma rat_choose_two (N : ℕ) : (N.choose 2 : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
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

private lemma rat_choose_three (N : ℕ) :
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
    push_cast at hq
    linarith

/-- Algebraic identity equating the 3-term dyadic fiber sum to `thm32F (k + 1) (k + 1 - t)`. -/
private lemma thm32F_eq_dyadic {k t : ℕ} (ht : t + 1 ≤ k) :
    let K : ℕ := 2 ^ t
    let S : ℕ := 2 ^ (k - t)
    let H : ℕ := 2 ^ (k - t - 1)
    ((8 * K.choose 3 * S ^ 3 +
        4 * (K * (K - 1) * (2 * H.choose 2) * S) +
        2 * (2 * K * H.choose 3) : ℕ) : ℚ) =
      thm32F (k + 1) (k + 1 - t) := by
  dsimp only
  set m : ℕ := k + 1 - t
  have hnm : k + 1 - m = t := by omega
  have hm1 : m - 1 = k - t := by omega
  have hm2' : m - 2 = k - t - 1 := by omega
  set K : ℚ := (2 ^ t : ℚ)
  set H : ℚ := (2 ^ (k - t - 1) : ℚ)
  have hS_q : (2 : ℚ) ^ (k - t) = 2 * H := by
    rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
  have h2m_q : (2 : ℚ) ^ m = 4 * H := by
    rw [show m = (k - t - 1) + 2 by omega, pow_add]; dsimp only [H]; ring
  have h2k1_q : (2 : ℚ) ^ (k + 1) = 4 * K * H := by
    rw [show k + 1 = 2 + t + (k - t - 1) by omega, pow_add, pow_add]; dsimp only [K, H]; ring
  have h2m1_q : (2 : ℚ) ^ (m + 1) = 8 * H := by
    rw [show m + 1 = 3 + (k - t - 1) by omega, pow_add]; dsimp only [H]; ring
  have h22m_q : (2 : ℚ) ^ (2 * m) = 16 * H ^ 2 := by
    rw [show 2 * m = 4 + 2 * (k - t - 1) by omega, pow_add, mul_comm 2 (k - t - 1), pow_mul]
    dsimp only [H]; ring
  have h2k2_q : (2 : ℚ) ^ (k - 1) = K * H := by
    rw [show k - 1 = t + (k - t - 1) by omega, pow_add]
  have hzpow : (2 : ℚ) ^ (((k + 1 : ℕ) : ℤ) - (m : ℤ) - 1) = K / 2 := by
    rw [show (((k + 1 : ℕ) : ℤ) - (m : ℤ) - 1) = (t : ℤ) - 1 by omega,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  have hK1_pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
  rw [thm32F_eq, hnm, hm1, hm2', hzpow, show k + 1 - 2 = k - 1 by omega]
  push_cast
  simp only [rat_choose_three, rat_choose_two]
  rw [Nat.cast_sub hK1_pos]
  push_cast
  rw [h2k1_q, h2m_q, hS_q, h2m1_q, h22m_q, h2k2_q]
  dsimp only [K, H]
  ring

/-- Algebraic identity equating the 4-term dyadic fiber sum to `thm32G (k + 1) (k + 1 - t)`. -/
private lemma thm32G_eq_dyadic {k t : ℕ} (ht1 : 2 ≤ t) (ht2 : t + 1 ≤ k) :
    let K : ℕ := 2 ^ t
    let S : ℕ := 2 ^ (k - t)
    ((2 ^ (k + t + 1) +
        8 * K.choose 3 * S ^ 3 +
        4 * (K * (K - 1) * S.choose 2 * S) +
        2 * (K * S.choose 3) : ℕ) : ℚ) =
      thm32G (k + 1) (k + 1 - t) := by
  dsimp only
  set m : ℕ := k + 1 - t
  have hnm : k + 1 - m = t := by omega
  have hm1 : m - 1 = k - t := by omega
  have hm2' : m - 2 = k - t - 1 := by omega
  set K : ℚ := (2 ^ t : ℚ)
  set H : ℚ := (2 ^ (k - t - 1) : ℚ)
  have hS_q : (2 : ℚ) ^ (k - t) = 2 * H := by
    rw [show k - t = (k - t - 1) + 1 by omega, pow_succ']
  have h2m_q : (2 : ℚ) ^ m = 4 * H := by
    rw [show m = (k - t - 1) + 2 by omega, pow_add]; dsimp only [H]; ring
  have h2k1_q : (2 : ℚ) ^ (k + 1) = 4 * K * H := by
    rw [show k + 1 = 2 + t + (k - t - 1) by omega, pow_add, pow_add]; dsimp only [K, H]; ring
  have h2k2 : (2 : ℚ) ^ (k + 1 + 1) = 8 * K * H := by
    rw [show k + 1 + 1 = 3 + t + (k - t - 1) by omega, pow_add, pow_add]; dsimp only [K, H]; ring
  have h2kt1 : (2 : ℚ) ^ (k + t + 1) = 4 * K ^ 2 * H := by
    rw [show k + t + 1 = 2 + 2 * t + (k - t - 1) by omega, pow_add, pow_add,
      mul_comm 2 t, pow_mul]
    dsimp only [K, H]; ring
  have h2m1_q : (2 : ℚ) ^ (m + 1) = 8 * H := by
    rw [pow_succ, h2m_q]; ring
  have hzpow : (2 : ℚ) ^ (((k + 1 : ℕ) : ℤ) - (m : ℤ) - 2) = K / 4 := by
    rw [show (((k + 1 : ℕ) : ℤ) - (m : ℤ) - 2) = (t : ℤ) - 2 by omega,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    norm_num [K]
  have hK1_pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
  rw [thm32G_eq, hnm, hm1, hm2', hzpow]
  push_cast
  simp only [rat_choose_three, rat_choose_two]
  rw [Nat.cast_sub hK1_pos]
  push_cast
  rw [h2k1_q, h2m_q, hS_q, h2k2, h2kt1, h2m1_q]
  dsimp only [K, H]
  ring

/-- Boundary zeros of `thm32F` at `r ∈ {2, 3}`. -/
theorem thm32F_small_zeros :
    thm32F 2 2 = 0 ∧ thm32F 3 2 = 0 ∧ thm32F 3 3 = 0 := by
  have hc43 : (4 : ℕ).choose 3 = 4 := by decide
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  have hc83 : (8 : ℕ).choose 3 = 56 := by decide
  have hc82 : (8 : ℕ).choose 2 = 28 := by decide
  have hc23 : (2 : ℕ).choose 3 = 0 := by decide
  have hc22 : (2 : ℕ).choose 2 = 1 := by decide
  have hc12 : (1 : ℕ).choose 2 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [thm32F_eq] <;>
    norm_num [hc43, hc42, hc83, hc82, hc23, hc22, hc12]

/-! ### Bit-flip vanishing on `2^n - 2^j` for odd-weight 3-error complexity -/

private lemma exists_flip_bit_odd {n j : ℕ} (hj : j < n) (b : Fin (2 ^ n)) :
    ∃ b' : Fin (2 ^ n), (b.1 < b'.1 ∧ b'.1 - b.1 = 2 ^ j) ∨ (b'.1 < b.1 ∧ b.1 - b'.1 = 2 ^ j) := by
  have hpow : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  have h2pos : 0 < 2 ^ j := by positivity
  have hdiv : b.1 / 2 ^ j < 2 ^ (n - j) := by
    rw [Nat.div_lt_iff_lt_mul h2pos]; linarith [b.2]
  have heven_pow : Even (2 ^ (n - j)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n - j by omega)
    rw [hk, Nat.add_comm, pow_succ']; exact ⟨2 ^ k, by ring⟩
  by_cases hq : Even (b.1 / 2 ^ j)
  · have hq1 : b.1 / 2 ^ j + 1 < 2 ^ (n - j) := by
      rcases hq with ⟨u, hu⟩; rcases heven_pow with ⟨v, hv⟩; omega
    have hlt : b.1 + 2 ^ j < 2 ^ n := by
      have hdecomp := Nat.div_add_mod b.1 (2 ^ j)
      have hmod := Nat.mod_lt b.1 h2pos
      have hmul : (b.1 / 2 ^ j + 2) * 2 ^ j ≤ 2 ^ (n - j) * 2 ^ j :=
        Nat.mul_le_mul_right (2 ^ j) (by omega)
      nlinarith
    exact ⟨⟨b.1 + 2 ^ j, hlt⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · have hqpos : 1 ≤ b.1 / 2 ^ j := by
      by_contra h0; exact hq ⟨0, Nat.lt_one_iff.mp (Nat.not_le.mp h0)⟩
    have hge : 2 ^ j ≤ b.1 := by
      have hdecomp := Nat.div_add_mod b.1 (2 ^ j)
      have hmul : 2 ^ j * 1 ≤ 2 ^ j * (b.1 / 2 ^ j) := Nat.mul_le_mul_left _ hqpos
      omega
    exact ⟨⟨b.1 - 2 ^ j, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩

/-- No $2^n$-periodic binary sequence with linear complexity $2^n$ can have 3-error linear
complexity equal to $2^n - 2^j$ ($0 \le j < n$). -/
theorem countKErrorLinearComplexityEq_three_sub_two_pow {n j : ℕ} (hj : j < n) :
    countKErrorLinearComplexityEq n 3 (2 ^ n - 2 ^ j) = 0 := by
  rw [countKErrorLinearComplexityEq_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ ⟨hseq, hkeq⟩
  rcases kErrorLinearComplexity_le_iff.mp hkeq.le with ⟨e, hew, hLle⟩
  have hLeq : linearComplexity (s + e) = 2 ^ n - 2 ^ j := by
    have hge : 2 ^ n - 2 ^ j ≤ linearComplexity (s + e) :=
      hkeq ▸ le_kErrorLinearComplexity_iff.mp le_rfl e hew
    omega
  have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hpos : 0 < 2 ^ n - 2 ^ j := by
    have : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hj; omega
  have hs_odd : Odd (hammingNorm s) := (lemma_2_1 s).mp hseq
  have hse_even : Even (hammingNorm (s + e)) :=
    (linearComplexity_lt_two_pow_iff_even (s + e)).mp (by omega)
  have he_odd : Odd (hammingNorm e) := by
    have hpar := eval_one_seqPoly (s + e)
    rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly,
      ZMod.natCast_eq_one_iff_odd.mpr hs_odd, ZMod.natCast_eq_zero_iff_even.mpr hse_even] at hpar
    have he1 : (hammingNorm e : ZMod 2) = 1 := by
      have := congr_arg ((1 : ZMod 2) + ·) hpar
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at this
      exact this
    exact ZMod.natCast_eq_one_iff_odd.mp he1
  have he_pos : 0 < (seqSupport e).card := by
    rw [card_seqSupport_eq_hammingNorm]; rcases he_odd with ⟨q, hq⟩; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp he_pos
  obtain ⟨c', hc'⟩ := exists_flip_bit_odd hj c
  let e' : Fin (2 ^ n) → ZMod 2 := e + unitSeq c + unitSeq c'
  have he'w : hammingNorm e' ≤ 3 := by
    have hrm : hammingNorm (e + unitSeq c) = hammingNorm e - 1 := by
      have hsupp : seqSupport (e + unitSeq c) = (seqSupport e).erase c := by
        ext x
        simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_erase]
        by_cases hxc : x = c
        · subst hxc
          have hec : e x = 1 := (zmod2_ne_zero_iff_eq_one _).mp (mem_seqSupport.mp hc)
          simp [hec, CharTwo.add_self_eq_zero]
        · simp [hxc]
      rw [← card_seqSupport_eq_hammingNorm, hsupp, Finset.card_erase_of_mem hc,
        card_seqSupport_eq_hammingNorm]
    calc
      hammingNorm e' ≤ hammingNorm (e + unitSeq c) + hammingNorm (unitSeq c') :=
        hammingNorm_add_le_add _ _
      _ = hammingNorm e - 1 + 1 := by rw [hrm, hammingNorm_unitSeq]
      _ ≤ 3 := by rcases he_odd with ⟨q, hq⟩; omega
  have hee' : e + e' = unitSeq c + unitSeq c' := by
    ext x
    simp only [e', Pi.add_apply]
    have h2 : e x + e x = 0 := CharTwo.add_self_eq_zero _
    calc
      e x + (e x + unitSeq c x + unitSeq c' x)
          = (e x + e x) + (unitSeq c x + unitSeq c' x) := by ring
      _ = unitSeq c x + unitSeq c' x := by rw [h2, zero_add]
  have hLee' : linearComplexity (e + e') = 2 ^ n - 2 ^ j := by
    rw [hee']
    rcases hc' with ⟨hlt, hdiff⟩ | ⟨hlt, hdiff⟩
    · exact lemma_2_3 (r := j) (a := 0) hlt (by simpa using hdiff)
    · rw [add_comm]; exact lemma_2_3 (r := j) (a := 0) hlt (by simpa using hdiff)
  have hlt : linearComplexity (s + e') < 2 ^ n - 2 ^ j := by
    have heq_add : s + e' = (s + e) + (e + e') := by
      ext x
      simp only [Pi.add_apply]
      have h2 : e x + e x = 0 := CharTwo.add_self_eq_zero _
      calc
        s x + e' x = s x + (e x + e x) + e' x := by rw [h2, add_zero]
        _ = (s x + e x) + (e x + e' x) := by ring
    rw [heq_add]
    have := lemma_2_2_eq (hLeq.trans hLee'.symm) (by omega)
    omega
  have hge' : 2 ^ n - 2 ^ j ≤ linearComplexity (s + e') :=
    hkeq ▸ le_kErrorLinearComplexity_iff.mp le_rfl e' he'w
  omega

/-! ### Core `goodCosetCard` evaluations for 3-error odd-weight fibers -/

private lemma ballOdd_three_eq (k : ℕ) :
    ballOdd k 3 = weightShell k 1 ∪ weightShell k 3 := by
  ext e
  simp only [mem_ballOdd, Finset.mem_union, mem_weightShell]
  constructor
  · rintro ⟨hle, ⟨q, hq⟩⟩; omega
  · rintro (h1 | h3)
    · exact ⟨by omega, ⟨0, by omega⟩⟩
    · exact ⟨by omega, ⟨1, by omega⟩⟩

/-- Exact decomposition of `halfFiber k 3 (unitSeq a)` into odd-weight `S_odd` and its even-weight
translate `unitSeq a + S_odd`. -/
private lemma halfFiber_three_unitSeq {k : ℕ} (a : Fin (2 ^ k)) :
    halfFiber k 3 (unitSeq a) =
      Finset.univ.image (unitSeq (n := k)) ∪
      (Finset.univ.image (unitSeq (n := k))).image (unitSeq a + ·) := by
  ext B
  simp only [mem_halfFiber, hammingNorm_add_add_hammingNorm, hammingNorm_unitSeq, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and]
  have hsupp_a : seqSupport (unitSeq a) = {a} := by
    ext x; simp [mem_seqSupport, unitSeq_apply]
  rw [hsupp_a]
  constructor
  · intro hle
    rcases (by omega : (seqSupport B \ {a}).card = 0 ∨ (seqSupport B \ {a}).card = 1) with
      h0 | h1
    · by_cases ha : a ∈ seqSupport B
      · left
        refine ⟨a, ?_⟩
        have hS : seqSupport B = {a} := by
          ext x
          have hnot : x ∉ seqSupport B \ {a} := by rw [Finset.card_eq_zero.mp h0]; simp
          simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at hnot
          rw [Finset.mem_singleton]
          exact ⟨fun hx ↦ hnot hx, fun hx ↦ hx ▸ ha⟩
        rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
      · right
        refine ⟨unitSeq a, ⟨a, rfl⟩, ?_⟩
        rw [add_self_zmod2]
        have hS : seqSupport B = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          have : x ∈ seqSupport B \ {a} :=
            Finset.mem_sdiff.mpr ⟨hx, by simpa using (fun h : x = a ↦ ha (h ▸ hx))⟩
          rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this
        rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_empty]
    · rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
      have hi_mem : i ∈ seqSupport B \ {a} := hi ▸ Finset.mem_singleton_self i
      have hia : i ≠ a := by simpa using (Finset.mem_sdiff.mp hi_mem).2
      by_cases ha : a ∈ seqSupport B
      · right
        refine ⟨unitSeq i, ⟨i, rfl⟩, ?_⟩
        have hS : seqSupport B = {a, i} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · right
              have : x ∈ seqSupport B \ {a} := Finset.mem_sdiff.mpr ⟨hx, by simpa using hxa⟩
              exact Finset.mem_singleton.mp (hi ▸ this)
          · rintro (rfl | rfl)
            · exact ha
            · exact (Finset.mem_sdiff.mp hi_mem).1
        rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hia.symm]
      · left
        refine ⟨i, ?_⟩
        have hS : seqSupport B = {i} := by
          rw [← Finset.erase_eq_of_notMem ha, ← Finset.sdiff_singleton_eq_erase, hi]
        rw [← indicatorSeq_seqSupport B, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
  · rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · have hS : seqSupport (unitSeq i) = {i} := by ext x; simp [mem_seqSupport, unitSeq_apply]
      rw [hS]
      have : ({i} \ {a} : Finset (Fin (2 ^ k))).card ≤ 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      omega
    · by_cases hia : i = a
      · subst hia; rw [add_self_zmod2]
        have : seqSupport (0 : Fin (2 ^ k) → ZMod 2) = ∅ := by ext x; simp [mem_seqSupport]
        rw [this]; simp
      · have hS : seqSupport (unitSeq a + unitSeq i) = {a, i} := by
          ext x
          simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases hxa : x = a
          · subst hxa; simp [Ne.symm hia]
          · by_cases hxi : x = i
            · subst hxi; simp [hxa]
            · simp [hxa, hxi]
        have hsd : ({a, i} \ {a} : Finset (Fin (2 ^ k))) = {i} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · exact absurd rfl h
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hia⟩
        rw [hS, hsd]; simp

/-- Exact fiber sum for 3-error odd-weight ball at `d = 2 ^ t` ($t + 1 \le k$). -/
private lemma sum_goodCosetCard_ballOdd_three_pow {k t : ℕ} (ht : t + 1 ≤ k) :
    ((∑ w ∈ ballOdd k 3,
        goodCosetCard (halfFiber k 3 w) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) : ℕ) : ℚ) =
      thm32F (k + 1) (k + 1 - t) := by
  classical
  have ht' : t ≤ k := by omega
  have hdisj : Disjoint (weightShell k 1) (weightShell k 3) := by
    rw [Finset.disjoint_left]; intro e h1 h3; rw [mem_weightShell] at h1 h3; omega
  rw [ballOdd_three_eq k, Finset.sum_union hdisj]
  -- Fiber `W(w) = 1`: contributes `0`!
  have hfib1 : ∀ w ∈ weightShell k 1,
      goodCosetCard (halfFiber k 3 w) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) = 0 := by
    intro w hw
    have hcard : (seqSupport w).card = 1 := by
      rw [card_seqSupport_eq_hammingNorm, mem_weightShell.mp hw]
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hw_eq : w = unitSeq a := by
      rw [← indicatorSeq_seqSupport w, ha, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
    rw [hw_eq, goodCosetCard_congr_dyadicPhi_sigma ht', halfFiber_three_unitSeq a]
    set S_odd : Finset (Fin (2 ^ k) → ZMod 2) := Finset.univ.image (unitSeq (n := k))
    have hdisj_im : Disjoint (S_odd.image (dyadicPhiHom k t ht'))
        ((S_odd.image (unitSeq a + ·)).image (dyadicPhiHom k t ht')) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨_, hu, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨_, hv, hveq⟩
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨_, hv', rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
      have hodd1 : ¬ Even (hammingNorm (dyadicPhi k t ht' (unitSeq i))) := by
        rw [(dyadicPhi_weight_and_parity ht' (unitSeq i)).2, hammingNorm_unitSeq]; decide
      have heven2 : Even (hammingNorm (dyadicPhi k t ht' (unitSeq a + unitSeq j))) := by
        rw [(dyadicPhi_weight_and_parity ht' _).2]
        have hp := eval_one_seqPoly (unitSeq a + unitSeq j)
        rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly,
          hammingNorm_unitSeq, hammingNorm_unitSeq] at hp
        have h11 : ((1 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
        rw [h11] at hp
        exact ZMod.natCast_eq_zero_iff_even.mp hp.symm
      rw [dyadicPhiHom_apply, dyadicPhiHom_apply] at hveq
      exact hodd1 (hveq ▸ heven2)
    rw [goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj_im,
      goodCosetCard_translate S_odd (unitSeq a) (dyadicPhiHom k t ht') (dyadicSigmaHom k t ht')]
    have hSodd0 : goodCosetCard S_odd (dyadicPhiHom k t ht') (dyadicSigmaHom k t ht') = 0 := by
      refine goodCosetCard_eq_zero_of_forall_twin _ _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
        rw [card_halfClassFiber ht]; positivity :
          0 < (halfClassFiber k t (classOf k t i) (!halfOf t i)).card)
      rcases mem_halfClassFiber.mp hj with ⟨hcl, hhf⟩
      refine ⟨unitSeq j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_, ?_⟩
      · rw [dyadicPhiHom_apply, dyadicPhiHom_apply, dyadicPhi_unitSeq ht' j,
          dyadicPhi_unitSeq ht' i]
        congr 1; apply Fin.ext; dsimp only; rw [← classOf_val, ← classOf_val, hcl]
      · rw [dyadicSigmaHom_apply, dyadicSigmaHom_apply, dyadicSigma_unitSeq ht' j,
          dyadicSigma_unitSeq ht' i]
        cases hi : halfOf t i
        · rw [hi] at hhf
          simp [(halfOf_eq_true_iff j).mp hhf,
            Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hi)]
        · rw [hi] at hhf
          simp [Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff j).mp hhf),
            (halfOf_eq_true_iff i).mp hi]
    omega
  rw [Finset.sum_eq_zero hfib1, zero_add, sum_weightShell_eq_sum_powersetCard]
  -- Fiber `W(w) = 3`: ONE direct application of `goodCosetCard_halfFiber_dyadicPhi_sigma`!
  have hfib3 : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 3,
      goodCosetCard (halfFiber k 3 (indicatorSeq A)) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
        (if (A.image (classOf k t)).card = 3 then 8 else 0) +
        (if (A.image (classOf k t)).card = 2 ∧
            ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
              ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 then 4 else 0) +
        (if (A.image (classOf k t)).card = 1 ∧ (A.image (halfOf t)).card = 1 then 2 else 0) := by
    intro A hA
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    rw [goodCosetCard_halfFiber_dyadicPhi_sigma ht' hA3]
    have him_pos : 1 ≤ (A.image (classOf k t)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t a, Finset.mem_image_of_mem _ ha⟩
    have him_le : (A.image (classOf k t)).card ≤ 3 :=
      (Finset.card_image_le (f := classOf k t)).trans hA3.le
    rcases (by omega : (A.image (classOf k t)).card = 3 ∨
        (A.image (classOf k t)).card = 2 ∨ (A.image (classOf k t)).card = 1) with
      hc3 | hc2 | hc1
    · have hinj : Set.InjOn (classOf k t) A :=
        Finset.injOn_of_card_image_eq (by rw [hc3, hA3])
      have hall : ∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a₀, ha₀, rfl⟩
        have hf : A.filter (fun a ↦ classOf k t a = classOf k t a₀) = {a₀} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨ha, hcl⟩ ↦ hinj ha ha₀ hcl, fun h ↦ h.symm ▸ ⟨ha₀, rfl⟩⟩
        rw [hf, Finset.image_singleton, Finset.card_singleton]
      rw [ite_eq_left hall, hc3]; simp
    · have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := classOf k t) (s := A)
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
      obtain ⟨r, r', hrr', hfib2, hfib1', him_rr'⟩ :
          ∃ r r' : Fin (2 ^ t), r ≠ r' ∧
            (A.filter fun a ↦ classOf k t a = r).card = 2 ∧
            (A.filter fun a ↦ classOf k t a = r').card = 1 ∧
            A.image (classOf k t) = {r, r'} := by
        rcases (by omega : (A.filter fun a ↦ classOf k t a = r₁).card = 2 ∨
            (A.filter fun a ↦ classOf k t a = r₂).card = 2) with h | h
        · exact ⟨r₁, r₂, hr12, h, by omega, him2⟩
        · exact ⟨r₂, r₁, hr12.symm, h, by omega, by rw [him2, Finset.pair_comm]⟩
      have h1_auto : ((A.filter fun a ↦ classOf k t a = r').image (halfOf t)).card = 1 := by
        rcases Finset.card_eq_one.mp hfib1' with ⟨c, hc⟩
        rw [hc, Finset.image_singleton, Finset.card_singleton]
      have hiff_c : (∀ r₀ ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1) ↔
          (∃ r₀ ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r₀).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1) := by
        constructor
        · intro hall
          exact ⟨r, him_rr' ▸ Finset.mem_insert_self _ _, hfib2,
            hall r (him_rr' ▸ Finset.mem_insert_self _ _)⟩
        · rintro ⟨r₀, hr₀, hc2₀, hh1₀⟩ r'' hr''
          rw [him_rr'] at hr₀ hr''
          have hr₀_eq : r₀ = r := by
            rcases Finset.mem_insert.mp hr₀ with h | h
            · exact h
            · rw [Finset.mem_singleton.mp h, hfib1'] at hc2₀; omega
          subst hr₀_eq
          rcases Finset.mem_insert.mp hr'' with rfl | h'
          · exact hh1₀
          · rw [Finset.mem_singleton.mp h']; exact h1_auto
      by_cases hcond : ∀ r₀ ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1
      · have hex := hiff_c.mp hcond
        rw [ite_eq_left hcond, hc2]
        simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
          false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_left hex]; norm_num
      · have hnot : ¬ ∃ r₀ ∈ A.image (classOf k t),
            (A.filter fun a ↦ classOf k t a = r₀).card = 2 ∧
            ((A.filter fun a ↦ classOf k t a = r₀).image (halfOf t)).card = 1 :=
          fun h ↦ hcond (hiff_c.mpr h)
        rw [ite_eq_right hcond, hc2]
        simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
          false_and, ↓reduceIte, zero_add, add_zero, true_and]
        rw [ite_eq_right hnot]
    · rcases Finset.card_eq_one.mp hc1 with ⟨r₀, hr₀⟩
      have hall_iff : (∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) ↔
          (A.image (halfOf t)).card = 1 := by
        have hf : A.filter (fun a ↦ classOf k t a = r₀) = A :=
          Finset.filter_true_of_mem fun a ha ↦
            Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_image_of_mem _ ha)
        simp [hr₀, hf]
      by_cases hh1 : (A.image (halfOf t)).card = 1
      · rw [ite_eq_left (hall_iff.mpr hh1), hc1]
        simp [hh1]
      · have hnot : ¬ ∀ r ∈ A.image (classOf k t),
            ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1 :=
          fun h ↦ hh1 (hall_iff.mp h)
        rw [ite_eq_right hnot, hc1]
        simp [hh1]
  rw [Finset.sum_congr rfl hfib3, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have h1 := card_powersetCard_distinct_classes (n := k) (t := t) (k := 3) ht'
  have h2_fib : ∀ r : Fin (2 ^ t),
      (((classFiber k t r).powersetCard 2).filter
          fun B ↦ (B.image (halfOf t)).card = 1).card = 2 * (2 ^ (k - t - 1)).choose 2 := by
    intro r
    have hbiU :
        (((classFiber k t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 1) =
          (halfClassFiber k t r false).powersetCard 2 ∪
          (halfClassFiber k t r true).powersetCard 2 := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hB2⟩, h1⟩
        rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
        cases b
        · left
          exact ⟨fun a ha ↦ mem_halfClassFiber.mpr ⟨mem_classFiber.mp (hsub ha),
            Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hB2⟩
        · right
          exact ⟨fun a ha ↦ mem_halfClassFiber.mpr ⟨mem_classFiber.mp (hsub ha),
            Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)⟩, hB2⟩
      · rintro (⟨hsub, hB2⟩ | ⟨hsub, hB2⟩)
        · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hB2⟩,
            Finset.card_eq_one.mpr ⟨false, ?_⟩⟩
          ext b; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_halfClassFiber.mp (hsub ha)).2, fun h ↦ by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, h ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
        · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hB2⟩,
            Finset.card_eq_one.mpr ⟨true, ?_⟩⟩
          ext b; simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_halfClassFiber.mp (hsub ha)).2, fun h ↦ by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, h ▸ (mem_halfClassFiber.mp (hsub ha)).2⟩⟩
    have hdisj_ht : Disjoint ((halfClassFiber k t r false).powersetCard 2)
        ((halfClassFiber k t r true).powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro B hb1 hb2
      rcases Finset.mem_powersetCard.mp hb1 with ⟨hs1, hB2⟩
      rcases Finset.mem_powersetCard.mp hb2 with ⟨hs2, _⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      exact Bool.false_ne_true
        ((mem_halfClassFiber.mp (hs1 ha)).2.symm.trans (mem_halfClassFiber.mp (hs2 ha)).2)
    rw [hbiU, Finset.card_union_of_disjoint hdisj_ht, Finset.card_powersetCard,
      Finset.card_powersetCard, card_halfClassFiber ht, card_halfClassFiber ht]
    ring
  have h2 := card_powersetCard_main_and_singletons (n := k) (t := t) (m := 2) (l := 1) ht'
    (by omega) (fun _ B ↦ (B.image (halfOf t)).card = 1) (2 * (2 ^ (k - t - 1)).choose 2) h2_fib
  simp only [Nat.choose_one_right, pow_one] at h2
  have h3 := card_powersetCard_single_half (n := k) (t := t) (k := 3) ht (by omega)
  rw [h1, h2, h3, ← thm32F_eq_dyadic ht]
  congr 1
  ring

/-- Exact fiber sum for 3-error odd-weight ball when `2 ^ (t - 1) < d < 2 ^ t`
($1 \le t \le k$). -/
private lemma sum_goodCosetCard_ballOdd_three_between {k t d : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ k)
    (hd1 : 2 ^ (t - 1) < d) (hd2 : d < 2 ^ t) :
    ∑ w ∈ ballOdd k 3,
        goodCosetCard (halfFiber k 3 w) (polyMod d) (polyMod (d + 1)) =
      2 ^ (k + t + 1) +
        8 * (2 ^ t).choose 3 * (2 ^ (k - t)) ^ 3 +
        4 * (2 ^ t * (2 ^ t - 1) * (2 ^ (k - t)).choose 2 * 2 ^ (k - t)) +
        2 * (2 ^ t * (2 ^ (k - t)).choose 3) := by
  classical
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num); omega
  have hdisj : Disjoint (weightShell k 1) (weightShell k 3) := by
    rw [Finset.disjoint_left]; intro e h1 h3; rw [mem_weightShell] at h1 h3; omega
  rw [ballOdd_three_eq k, Finset.sum_union hdisj]
  have hndvd_odd : ∀ {m : ℕ} (_hm : 1 ≤ m) {z : Fin (2 ^ k) → ZMod 2},
      Odd (hammingNorm z) → ¬ (1 + Polynomial.X : Polynomial (ZMod 2)) ^ m ∣ seqPoly z := by
    intro m hm z hodd hdvd
    rcases (dvd_pow_self _ (by omega : m ≠ 0)).trans hdvd with ⟨q, hq⟩
    have hev := congr_arg (Polynomial.eval (1 : ZMod 2)) hq
    rw [eval_one_seqPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, CharTwo.add_self_eq_zero, zero_mul] at hev
    exact one_ne_zero ((ZMod.natCast_eq_one_iff_odd.mpr hodd).symm.trans hev)
  have hphi_u : ∀ i : Fin (2 ^ k), dyadicPhiHom k t ht2 (unitSeq i) = unitSeq (classOf k t i) := by
    intro i
    rw [dyadicPhiHom_apply, dyadicPhi_unitSeq ht2 i]
    congr 1; apply Fin.ext; rw [classOf_val]
  have hunit_inj : Function.Injective (unitSeq (n := t)) := by
    intro r₁ r₂ h; by_contra hne
    have := congr_fun h r₁; simp [unitSeq_apply, hne] at this
  have hd_iff : ∀ {m : ℕ}, 2 ^ (t - 1) < m → m ≤ 2 ^ t → ∀ i j : Fin (2 ^ k),
      polyMod m (unitSeq i) = polyMod m (unitSeq j) ↔
        dyadicPhiHom k t ht2 (unitSeq i) = dyadicPhiHom k t ht2 (unitSeq j) := by
    intro m hm1 hm2 i j
    rw [polyMod_eq_iff_dvd, dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2 hm1 hm2, hphi_u, hphi_u,
      hunit_inj.eq_iff, ← classOf_val, ← classOf_val, Fin.ext_iff]
  -- Fiber `W(w) = 1`: contributes `2 * 2 ^ t`.
  have hfib1 : ∀ w ∈ weightShell k 1,
      goodCosetCard (halfFiber k 3 w) (polyMod d) (polyMod (d + 1)) = 2 * 2 ^ t := by
    intro w hw
    have hcard : (seqSupport w).card = 1 := by
      rw [card_seqSupport_eq_hammingNorm, mem_weightShell.mp hw]
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    have hw_eq : w = unitSeq a := by
      rw [← indicatorSeq_seqSupport w, ha, indicatorSeq_eq_sum_unitSeq, Finset.sum_singleton]
    rw [hw_eq, halfFiber_three_unitSeq a]
    set S_odd : Finset (Fin (2 ^ k) → ZMod 2) := Finset.univ.image (unitSeq (n := k))
    have hdisj_im : Disjoint (S_odd.image (polyMod d))
        ((S_odd.image (unitSeq a + ·)).image (polyMod d)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨_, hu, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨_, hv, hveq⟩
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨_, hv', rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
      have hdvd : (1 + Polynomial.X) ^ d ∣ seqPoly (unitSeq i + (unitSeq a + unitSeq j)) :=
        (polyMod_eq_iff_dvd d _ _).mp hveq.symm
      have hodd : Odd (hammingNorm (unitSeq i + (unitSeq a + unitSeq j))) := by
        have hp := eval_one_seqPoly (unitSeq i + (unitSeq a + unitSeq j))
        rw [seqPoly_add, seqPoly_add, Polynomial.eval_add, Polynomial.eval_add,
          eval_one_seqPoly, eval_one_seqPoly, eval_one_seqPoly,
          hammingNorm_unitSeq, hammingNorm_unitSeq, hammingNorm_unitSeq] at hp
        have h11 : ((1 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
        rw [h11, add_zero] at hp
        exact ZMod.natCast_eq_one_iff_odd.mp hp.symm
      exact hndvd_odd hd_pos hodd hdvd
    rw [goodCosetCard_union_of_disjoint_image _ _ _ _ hdisj_im]
    have htr : goodCosetCard (S_odd.image (unitSeq a + ·)) (polyMod d) (polyMod (d + 1)) =
        goodCosetCard S_odd (polyMod d) (polyMod (d + 1)) := by
      rw [← goodCosetCard_image_factor S_odd (unitSeq a + ·) (polyMod d) (polyMod (d + 1))]
      refine goodCosetCard_congr S_odd _ _ _ _ (fun x _ y _ ↦ ?_) (fun x _ y _ _ ↦ ?_)
      · simp [polyMod_add]
      · simp [polyMod_add]
    rw [htr, ← two_mul]
    congr 1
    have hcongrS : goodCosetCard S_odd (polyMod d) (polyMod (d + 1)) =
        goodCosetCard S_odd (dyadicPhiHom k t ht2) (dyadicPhiHom k t ht2) := by
      refine goodCosetCard_congr S_odd _ _ _ _ ?_ ?_
      · intro x hx y hy
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hd_iff hd1 hd2.le i j
      · intro x hx y hy _
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hd_iff (by omega) (by omega) i j
    rw [hcongrS, goodCosetCard_self]
    have him : S_odd.image (dyadicPhiHom k t ht2) = Finset.univ.image (unitSeq (n := t)) := by
      ext y
      simp only [S_odd, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨classOf k t i, (hphi_u i).symm⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (by rw [card_classFiber ht2]; positivity : 0 < (classFiber k t r).card)
        exact ⟨unitSeq i, ⟨i, rfl⟩, by rw [hphi_u, mem_classFiber.mp hi]⟩
    rw [him, Finset.card_image_of_injective _ hunit_inj, Finset.card_univ, Fintype.card_fin]
  have hsum1 : ∑ w ∈ weightShell k 1,
      goodCosetCard (halfFiber k 3 w) (polyMod d) (polyMod (d + 1)) = 2 ^ (k + t + 1) := by
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, card_weightShell,
      Nat.choose_one_right, pow_add, pow_add, pow_one]
    ring
  rw [hsum1, sum_weightShell_eq_sum_powersetCard]
  -- Fiber `W(w) = 3`: `polyMod d` and `polyMod (d+1)` both coincide with `dyadicPhiHom k t ht2`.
  have hfib3 : ∀ A ∈ (Finset.univ : Finset (Fin (2 ^ k))).powersetCard 3,
      goodCosetCard (halfFiber k 3 (indicatorSeq A)) (polyMod d) (polyMod (d + 1)) =
        (if (A.image (classOf k t)).card = 3 then 8 else 0) +
        (if (A.image (classOf k t)).card = 2 then 4 else 0) +
        (if (A.image (classOf k t)).card = 1 then 2 else 0) := by
    intro A hA
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    set G := halfFiber k 3 (indicatorSeq A)
    have hw3 : hammingNorm (indicatorSeq A) = 3 := by rw [hammingNorm_indicatorSeq, hA3]
    have hGadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
      intro x hx y hy
      rw [mem_halfFiber_iff_subset_of_weight_eq hw3, seqSupport_indicatorSeq] at hx hy ⊢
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
        have := (mem_halfFiber_iff_subset_of_weight_eq hw3).mp hz
        rwa [seqSupport_indicatorSeq] at this
      have hle3 : hammingNorm z ≤ 3 := by
        rw [← card_seqSupport_eq_hammingNorm]; exact (Finset.card_le_card hsubA).trans hA3.le
      rcases (by omega : hammingNorm z = 0 ∨ hammingNorm z = 1 ∨
          hammingNorm z = 2 ∨ hammingNorm z = 3) with h0 | h1 | h2 | h3
      · rw [hammingNorm_eq_zero.mp h0, seqPoly_zero]; simp
      · exact iff_of_false (hndvd_odd hmpos ⟨0, by omega⟩)
          (hndvd_odd (Nat.one_le_pow t 2 (by norm_num)) ⟨0, by omega⟩)
      · have hcard2 : (seqSupport z).card = 2 := by rw [card_seqSupport_eq_hammingNorm, h2]
        rcases Finset.card_eq_two.mp hcard2 with ⟨i, j, hij, hS⟩
        have hz_eq : z = unitSeq i + unitSeq j := by
          rw [← indicatorSeq_seqSupport z, hS, indicatorSeq_eq_sum_unitSeq, Finset.sum_pair hij]
        rw [hz_eq, dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2 hm1 hm2,
          dvd_seqPoly_unitSeq_add_iff_mod_eq ht1 ht2
            (Nat.pow_lt_pow_right (by norm_num) (by omega)) le_rfl]
      · exact iff_of_false (hndvd_odd hmpos ⟨1, by omega⟩)
          (hndvd_odd (Nat.one_le_pow t 2 (by norm_num)) ⟨1, by omega⟩)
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
    rw [hcongrG, goodCosetCard_self, card_image_dyadicPhi_halfFiber ht2 hA3]
    have him_pos : 1 ≤ (A.image (classOf k t)).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.card_pos.mpr ⟨classOf k t a, Finset.mem_image_of_mem _ ha⟩
    have him_le : (A.image (classOf k t)).card ≤ 3 :=
      (Finset.card_image_le (f := classOf k t)).trans hA3.le
    rcases (by omega : (A.image (classOf k t)).card = 3 ∨
        (A.image (classOf k t)).card = 2 ∨ (A.image (classOf k t)).card = 1) with
      h3 | h2 | h1
    · simp [h3]
    · simp [h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hfib3, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have h1 := card_powersetCard_distinct_classes (n := k) (t := t) (k := 3) ht2
  have h3 := card_powersetCard_single_class (n := k) (t := t) (k := 3) ht2 (by omega)
  have h2_eq : (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard 3).filter
      fun A ↦ (A.image (classOf k t)).card = 2) =
      (((Finset.univ : Finset (Fin (2 ^ k))).powersetCard (2 + 1)).filter fun A ↦
        (A.image (classOf k t)).card = 1 + 1 ∧
        ∃ r ∈ A.image (classOf k t), (A.filter fun a ↦ classOf k t a = r).card = 2 ∧ True) := by
    ext A
    simp only [Finset.mem_filter, and_true]
    refine and_congr_right fun hA ↦ ?_
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    constructor
    · intro hc2
      refine ⟨hc2, ?_⟩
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
      rcases (by omega : (A.filter fun a ↦ classOf k t a = r₁).card = 2 ∨
          (A.filter fun a ↦ classOf k t a = r₂).card = 2) with h | h
      · exact ⟨r₁, him2 ▸ Finset.mem_insert_self _ _, h⟩
      · exact ⟨r₂, him2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · exact fun h ↦ h.1
  have h2 := card_powersetCard_main_and_singletons (n := k) (t := t) (m := 2) (l := 1) ht2
    (by omega) (fun _ _ ↦ True) ((2 ^ (k - t)).choose 2)
    (fun r ↦ by simp [Finset.card_powersetCard, card_classFiber ht2])
  simp only [Nat.choose_one_right, pow_one] at h2
  rw [h1, h2_eq, h2, h3]
  ring

/-! ### Theorem 3.2 -/

/-- **Theorem 3.2 (Branch 1, $L = 0$)** (`main.tex:682`). -/
theorem theorem_3_2_zero (n : ℕ) :
    countKErrorLinearComplexityEq n 3 0 = (2 ^ n).choose 3 + 2 ^ n := by
  rw [countKErrorLinearComplexityEq_zero, card_ballOdd_three, add_comm]

/-- **Theorem 3.2 (Branch 2, $1 \le c \le 2^{r-2} - 1, r > 2$)** (`main.tex:683-684`). -/
theorem theorem_3_2_branch2 {n r c : ℕ} (hr1 : 2 < r) (hr2 : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (r - 2) - 1) :
    countKErrorLinearComplexityEq n 3 (LParam n r c) =
      2 ^ (LParam n r c - 1) * ((2 ^ r).choose 3 + 2 ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [show k + 1 - 2 = k - 1 by omega] at hc2
  have h2k_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2k_lt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc_lt_k : c < 2 ^ k := by omega
  have hc_lt_r : c < 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [countKErrorLinearComplexityEq_reduction hr2 hc1 hc_lt_r,
    countKErrorLinearComplexityEq_fiber_split hc1 hc_lt_k]
  have hd1 : 2 ^ (k - 1) < 2 ^ k - c := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  have hd2 : 2 ^ k - c < 2 ^ k := by omega
  rw [sum_goodCosetCard_ballOdd_three_between (by omega : 1 ≤ k) le_rfl hd1 hd2, Nat.sub_self]
  have halg : 2 ^ (k + k + 1) + 8 * (2 ^ k).choose 3 * (2 ^ 0) ^ 3 +
      4 * (2 ^ k * (2 ^ k - 1) * (2 ^ 0).choose 2 * 2 ^ 0) +
      2 * (2 ^ k * (2 ^ 0).choose 3) = (2 ^ (k + 1)).choose 3 + 2 ^ (k + 1) := by
    have hq : ((2 ^ (k + k + 1) + 8 * (2 ^ k).choose 3 * (2 ^ 0) ^ 3 +
        4 * (2 ^ k * (2 ^ k - 1) * (2 ^ 0).choose 2 * 2 ^ 0) +
        2 * (2 ^ k * (2 ^ 0).choose 3) : ℕ) : ℚ) =
        (((2 ^ (k + 1)).choose 3 + 2 ^ (k + 1) : ℕ) : ℚ) := by
      push_cast
      simp only [rat_choose_three, rat_choose_two]
      have h1 : (2 : ℚ) ^ (k + k + 1) = 2 * ((2 : ℚ) ^ k) ^ 2 := by
        rw [pow_succ, pow_add]; ring
      have h2 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by rw [pow_succ]; ring
      rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]
      push_cast
      rw [h1, h2]
      ring
    exact_mod_cast hq
  rw [halg, ← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  have hle_pow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  omega

/-- General form of Theorem 3.2 Branch 3 valid for all `2 ≤ r ≤ n` and `1 < m ≤ r`
(which vanishes automatically at `r ∈ {2, 3}`). -/
theorem theorem_3_2_branch3_all {n r m : ℕ} (hr1 : 2 ≤ r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m ≤ r) :
    (countKErrorLinearComplexityEq n 3 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m))) : ℚ) =
      (2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m)) - 1) : ℚ) * thm32F r m := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t : ℕ := k + 1 - m
  have ht : t + 1 ≤ k := by omega
  have hlt1 : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : 1 ≤ 2 ^ k - 2 ^ t := by omega
  have hc2_k : 2 ^ k - 2 ^ t < 2 ^ k := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num); omega
  have hc2_r : 2 ^ k - 2 ^ t < 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [countKErrorLinearComplexityEq_reduction hr2 hc1 hc2_r,
    countKErrorLinearComplexityEq_fiber_split hc1 hc2_k]
  have hd : 2 ^ k - (2 ^ k - 2 ^ t) = 2 ^ t := by omega
  rw [hd, Nat.cast_mul, Nat.cast_mul, sum_goodCosetCard_ballOdd_three_pow ht,
    show k + 1 - t = m by omega]
  push_cast
  rw [← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  have hle_pow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  omega

/-- **Theorem 3.2 (Branch 3, $c = 2^{r-1} - 2^{r-m}, 1 < m \le r, r > 3$)**
(`main.tex:685-686`). -/
theorem theorem_3_2_branch3 {n r m : ℕ} (hr1 : 3 < r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m ≤ r) :
    (countKErrorLinearComplexityEq n 3 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m))) : ℚ) =
      (2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m)) - 1) : ℚ) * thm32F r m :=
  theorem_3_2_branch3_all (by omega) hr2 hm1 hm2

/-- **Theorem 3.2 (Branch 4, $c = 2^{r-1} - 2^{r-m} + x, 1 < m < r - 1, 0 < x < 2^{r-m-1},
r > 3$)** (`main.tex:687-689`). -/
theorem theorem_3_2_branch4 {n r m x : ℕ} (hr1 : 3 < r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m < r - 1) (hx1 : 0 < x) (hx2 : x < 2 ^ (r - m - 1)) :
    (countKErrorLinearComplexityEq n 3 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) : ℚ) =
      (2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x) - 1) : ℚ) * thm32G r m := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t : ℕ := k + 1 - m
  have ht1 : 2 ≤ t := by omega
  have ht2 : t + 1 ≤ k := by omega
  have hlt1 : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1 : 1 ≤ 2 ^ k - 2 ^ t + x := by omega
  have hc2_k : 2 ^ k - 2 ^ t + x < 2 ^ k := by omega
  have hc2_r : 2 ^ k - 2 ^ t + x < 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [countKErrorLinearComplexityEq_reduction hr2 hc1 hc2_r,
    countKErrorLinearComplexityEq_fiber_split hc1 hc2_k]
  have hd1 : 2 ^ (t - 1) < 2 ^ k - (2 ^ k - 2 ^ t + x) := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hd2 : 2 ^ k - (2 ^ k - 2 ^ t + x) < 2 ^ t := by omega
  rw [sum_goodCosetCard_ballOdd_three_between (by omega : 1 ≤ t) (by omega : t ≤ k) hd1 hd2]
  push_cast
  have hG := thm32G_eq_dyadic ht1 ht2
  simp only [show k + 1 - t = m by omega] at hG
  have hcast :
      ((2 ^ (k + t + 1) : ℚ) +
          8 * ((2 ^ t).choose 3 : ℚ) * ((2 ^ (k - t) : ℚ)) ^ 3 +
          4 * ((2 ^ t : ℚ) * ((2 ^ t - 1 : ℕ) : ℚ) * ((2 ^ (k - t)).choose 2 : ℚ) *
            (2 ^ (k - t) : ℚ)) +
          2 * ((2 ^ t : ℚ) * ((2 ^ (k - t)).choose 3 : ℚ))) = thm32G (k + 1) m := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hG
  rw [hcast, ← mul_assoc, ← pow_add]
  congr 2
  rw [LParam_eq]
  have hle_pow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hr2
  omega

/-- **Theorem 3.2 (Others branch)** (`main.tex:690`): For every `L` not falling into any of the
four explicit nonzero branches of Theorem 3.2, `countKErrorLinearComplexityEq n 3 L = 0`. -/
theorem theorem_3_2_others {n L : ℕ}
    (h0 : L ≠ 0)
    (h2 : ∀ r c : ℕ, 2 < r → r ≤ n → 1 ≤ c → c ≤ 2 ^ (r - 2) - 1 → L ≠ LParam n r c)
    (h3 : ∀ r m : ℕ, 3 < r → r ≤ n → 1 < m → m ≤ r →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m)))
    (h4 : ∀ r m x : ℕ, 3 < r → r ≤ n → 1 < m → m < r - 1 → 0 < x → x < 2 ^ (r - m - 1) →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) :
    countKErrorLinearComplexityEq n 3 L = 0 := by
  by_cases hLlt : L < 2 ^ n
  · rcases exists_LParam_or_sub_two_pow (by omega) hLlt with
      ⟨j, hj, rfl⟩ | ⟨r, c, hr1, hr2, hc1, hc2, rfl⟩
    · exact countKErrorLinearComplexityEq_three_sub_two_pow hj
    · by_cases hlow : c ≤ 2 ^ (r - 2) - 1
      · by_cases hr3 : 2 < r
        · exact absurd rfl (h2 r c hr3 hr2 hc1 hlow)
        · have hr_eq : r = 2 := by omega
          subst hr_eq; norm_num at hlow; omega
      · have hpos2 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ _ (by norm_num)
        rcases upper_half_branch3_or_branch4 hr1 (by omega) hc2 with
          ⟨m, hm1, hm2, rfl⟩ | ⟨hr4, m, x, hm1, hm2, hx1, hx2, rfl⟩
        · by_cases hr4 : 3 < r
          · exact absurd rfl (h3 r m hr4 hr2 hm1 hm2)
          · have hq := theorem_3_2_branch3_all hr1 hr2 hm1 hm2
            have hz : thm32F r m = 0 := by
              rcases (by omega : (r = 2 ∧ m = 2) ∨ (r = 3 ∧ m = 2) ∨ (r = 3 ∧ m = 3)) with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact thm32F_small_zeros.1
              · exact thm32F_small_zeros.2.1
              · exact thm32F_small_zeros.2.2
            rw [hz, mul_zero] at hq
            exact_mod_cast hq
        · exact absurd rfl (h4 r m x hr4 hr2 hm1 hm2 hx1 hx2)
  · rw [countKErrorLinearComplexityEq_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ ⟨hseq, hkeq⟩
    let e : Fin (2 ^ n) → ZMod 2 := unitSeq ⟨0, by positivity⟩
    have heven : Even (hammingNorm (s + e)) := by
      have hs_odd : Odd (hammingNorm s) := (lemma_2_1 s).mp hseq
      have hp := eval_one_seqPoly (s + e)
      rw [seqPoly_add, Polynomial.eval_add, eval_one_seqPoly, eval_one_seqPoly,
        hammingNorm_unitSeq, ZMod.natCast_eq_one_iff_odd.mpr hs_odd] at hp
      have h11 : (1 : ZMod 2) + ((1 : ℕ) : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
      rw [h11] at hp
      exact ZMod.natCast_eq_zero_iff_even.mp hp.symm
    have hlt : linearComplexity (s + e) < 2 ^ n :=
      (linearComplexity_lt_two_pow_iff_even (s + e)).mpr heven
    have hkle : kErrorLinearComplexity 3 s ≤ linearComplexity (s + e) :=
      kErrorLinearComplexity_le_iff.mpr ⟨e, by rw [hammingNorm_unitSeq]; omega, le_rfl⟩
    omega

/-- **Theorem 3.2 (4-error odd-weight corollary)**: Changing 4 bits of an odd-weight sequence
keeps its weight odd (linear complexity $2^n$), so the 4-error counting function for sequences
with linear complexity $2^n$ is identical to the 3-error counting function of Theorem 3.2. -/
theorem theorem_3_2_four_error (n L : ℕ) :
    countKErrorLinearComplexityEq n 4 L = countKErrorLinearComplexityEq n 3 L :=
  countKErrorLinearComplexityEq_succ_of_odd n 3 L ⟨1, rfl⟩

/-! ### Theorem 3.3 (Total 3-error linear complexity counting function, with boundary repair) -/

/-- **Theorem 3.3 (Branch 1, $L = 0$)** (`main.tex:714`). -/
theorem theorem_3_3_zero (n : ℕ) :
    countKErrorLinearComplexity n 3 0 = (2 ^ n).choose 3 + (2 ^ n).choose 2 + 2 ^ n + 1 := by
  rw [countKErrorLinearComplexity_eq_lt_add_eq, theorem_3_1_three_error, theorem_3_1_zero,
    theorem_3_2_zero]
  ring

/-- **Theorem 3.3 (Branch 2, sharp bound $r > 2$)** (`main.tex:715-716`): holds for all `2 < r ≤ n`
and `1 ≤ c ≤ 2 ^ (r - 2) - 1`, extending the paper's `r > 3` bound to `r = 3, c = 1`. -/
theorem theorem_3_3_branch2 {n r c : ℕ} (hr1 : 2 < r) (hr2 : r ≤ n)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ (r - 2) - 1) :
    countKErrorLinearComplexity n 3 (LParam n r c) =
      2 ^ (LParam n r c - 1) * ((2 ^ r).choose 3 + (2 ^ r).choose 2 + 2 ^ r + 1) := by
  rw [countKErrorLinearComplexity_eq_lt_add_eq, theorem_3_1_three_error,
    theorem_3_1_branch2 hr1 hr2 hc1 hc2, theorem_3_2_branch2 hr1 hr2 hc1 hc2]
  ring

/-- **Theorem 3.3 (Branch 3, sharp bound $r \ge 2$)** (`main.tex:717-718`): holds for all
`2 ≤ r ≤ n` and `1 < m ≤ r`, extending the paper's `r > 3` bound to `(r, m) ∈ {(2,2), (3,2),
(3,3)}` where `thm32F r m = 0`. -/
theorem theorem_3_3_branch3 {n r m : ℕ} (hr1 : 2 ≤ r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m ≤ r) :
    (countKErrorLinearComplexity n 3 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m))) : ℚ) =
      (2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m)) - 1) : ℚ) *
        ((((2 ^ r).choose 2 + 1 - 3 * 2 ^ (r + m - 3) : ℕ) : ℚ) + thm32F r m) := by
  rw [countKErrorLinearComplexity_eq_lt_add_eq, theorem_3_1_three_error, Nat.cast_add,
    theorem_3_1_branch3 hr1 hr2 hm1 hm2, theorem_3_2_branch3_all hr1 hr2 hm1 hm2]
  push_cast
  ring

/-- **Theorem 3.3 (Branch 4, $r > 3$)** (`main.tex:719-721`). -/
theorem theorem_3_3_branch4 {n r m x : ℕ} (hr1 : 3 < r) (hr2 : r ≤ n)
    (hm1 : 1 < m) (hm2 : m < r - 1) (hx1 : 0 < x) (hx2 : x < 2 ^ (r - m - 1)) :
    (countKErrorLinearComplexity n 3 (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) : ℚ) =
      (2 ^ (LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x) - 1) : ℚ) *
        ((((2 ^ r).choose 2 + 1 + 2 ^ (r - m) - 2 ^ (r + m - 2) : ℕ) : ℚ) + thm32G r m) := by
  rw [countKErrorLinearComplexity_eq_lt_add_eq, theorem_3_1_three_error, Nat.cast_add,
    theorem_3_1_branch4 hr1 hr2 hm1 hm2 hx1 hx2, theorem_3_2_branch4 hr1 hr2 hm1 hm2 hx1 hx2]
  push_cast
  ring

/-- **Theorem 3.3 (Sharp repaired Others branch)** (`main.tex:722-723`): For every `L` outside
`L = 0`, Branch 2 (`r > 2`), Branch 3 (`r ≥ 2`), and Branch 4 (`r > 3`),
`countKErrorLinearComplexity n 3 L = 0`. -/
theorem theorem_3_3_others {n L : ℕ}
    (h0 : L ≠ 0)
    (h2 : ∀ r c : ℕ, 2 < r → r ≤ n → 1 ≤ c → c ≤ 2 ^ (r - 2) - 1 → L ≠ LParam n r c)
    (h3 : ∀ r m : ℕ, 2 ≤ r → r ≤ n → 1 < m → m ≤ r →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m)))
    (h4 : ∀ r m x : ℕ, 3 < r → r ≤ n → 1 < m → m < r - 1 → 0 < x → x < 2 ^ (r - m - 1) →
      L ≠ LParam n r (2 ^ (r - 1) - 2 ^ (r - m) + x)) :
    countKErrorLinearComplexity n 3 L = 0 := by
  rw [countKErrorLinearComplexity_eq_lt_add_eq, theorem_3_1_three_error,
    theorem_3_1_others h0 h2 h3 h4,
    theorem_3_2_others h0 h2 (fun r m hr1 hr2 hm1 hm2 ↦ h3 r m (by omega) hr2 hm1 hm2) h4]

/-- **Counterexample to the literal `r > 3` / `0, others` clause of Theorem 3.3 at `n = 2`**
(`main.tex:705-725`): `L = 1 = LParam 2 2 1` lies in the literal `others` case (since `n = 2` has
no `r > 3`), yet `countKErrorLinearComplexity 2 3 1 = 1 ≠ 0`. -/
theorem theorem_3_3_literal_others_counterexample_n2 :
    (1 : ℕ) ≠ 0 ∧
    (∀ r : ℕ, 3 < r → r ≤ 2 → False) ∧
    countKErrorLinearComplexity 2 3 1 = 1 := by
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  refine ⟨by omega, fun r hr1 hr2 ↦ by omega, ?_⟩
  have hq := theorem_3_3_branch3 (n := 2) (r := 2) (m := 2) (by omega) (by omega) (by omega)
    (by omega)
  rw [thm32F_small_zeros.1] at hq
  rw [LParam_eq] at hq
  norm_num [hc42] at hq
  exact_mod_cast hq

/-- **Counterexample to the literal `r > 3` / `0, others` clause of Theorem 3.3 at `n = 4`**
(`main.tex:705-725`): All four values `L ∈ {9, 10, 11, 13}` (`r ∈ {2, 3}`) lie outside every
`r > 3` branch of Theorem 3.3, yet have nonzero counts `23808, 8704, 5120, 4096`. -/
theorem theorem_3_3_literal_others_counterexample_n4 :
    (∀ L ∈ ({9, 10, 11, 13} : Finset ℕ),
      L ≠ 0 ∧ ∀ r c : ℕ, 3 < r → r ≤ 4 → 1 ≤ c → c ≤ 2 ^ (r - 1) - 1 → L ≠ LParam 4 r c) ∧
    countKErrorLinearComplexity 4 3 9 = 93 * 2 ^ 8 ∧
    countKErrorLinearComplexity 4 3 10 = 17 * 2 ^ 9 ∧
    countKErrorLinearComplexity 4 3 11 = 5 * 2 ^ 10 ∧
    countKErrorLinearComplexity 4 3 13 = 2 ^ 12 := by
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  have hc82 : (8 : ℕ).choose 2 = 28 := by decide
  have hc83 : (8 : ℕ).choose 3 = 56 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    refine ⟨by omega, fun r c hr1 hr2 hc1 hc2 ↦ ?_⟩
    have hr4 : r = 4 := by omega
    subst hr4
    rw [LParam_eq]
    norm_num at hc2 ⊢
    omega
  · have h := theorem_3_3_branch2 (n := 4) (r := 3) (c := 1) (by omega) (by omega) (by omega)
      (by norm_num)
    rw [LParam_eq] at h; norm_num [hc82, hc83] at h; exact h
  · have hq := theorem_3_3_branch3 (n := 4) (r := 3) (m := 2) (by omega) (by omega) (by omega)
      (by omega)
    rw [thm32F_small_zeros.2.1] at hq
    rw [LParam_eq] at hq; norm_num [hc82] at hq; exact_mod_cast hq
  · have hq := theorem_3_3_branch3 (n := 4) (r := 3) (m := 3) (by omega) (by omega) (by omega)
      (by omega)
    rw [thm32F_small_zeros.2.2] at hq
    rw [LParam_eq] at hq; norm_num [hc82] at hq; exact_mod_cast hq
  · have hq := theorem_3_3_branch3 (n := 4) (r := 2) (m := 2) (by omega) (by omega) (by omega)
      (by omega)
    rw [thm32F_small_zeros.1] at hq
    rw [LParam_eq] at hq; norm_num [hc42] at hq; exact_mod_cast hq

end

end Papers.arxiv_1112_6047
