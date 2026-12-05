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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $2^n$-Periodic Binary Sequences and $k$-Error Linear Complexity

This module defines the fundamental mathematical objects for the formalization of
Jianqin Zhou, Jun Liu, and Wanquan Liu, *"Characterization of $2^n$-periodic binary sequences
with fixed 3-error or 4-error linear complexity"* (`arXiv:1112.6047`):

* Binary sequence periods $s^{(n)} : \mathrm{Fin}(2^n) \to \mathrm{ZMod}\,2$, `leftHalf`,
  `rightHalf`, the Meidl/Games–Chan folding map `phiMap` ($\varphi_n$), `joinHalves`, support
  `seqSupport`, periodic extension `periodicExtend`, and impulse sequences `unitSeq` ($E_i$).
* Generating polynomial `seqPoly` ($s^N(x) = \sum_{i=0}^{2^n-1} s_i x^i \in (\mathrm{ZMod}\,2)[X]$),
  minimal polynomial `minimalPoly` ($f_s(x) = (1 - x^{2^n}) / \gcd(s^N(x), 1 - x^{2^n})$),
  linear complexity `linearComplexity` ($L(s) = \deg f_s$), intrinsic LFSR generation
  `GeneratesLFSR`, and the Games–Chan algorithm `gamesChan`.
* The $k$-error linear complexity `kErrorLinearComplexity` ($L_k(s)$) via Mathlib's canonical
  `hammingNorm` and `hammingDist` (related by `hammingDist_eq_hammingNorm_add`), together with the
  counting functions `countLinearComplexity` ($N(L)$), `countKErrorLinearComplexity` ($N_k(L)$),
  `countKErrorLinearComplexityLt` ($N_k(L)$ on sequences with $L(s) < 2^n$), and
  `countKErrorLinearComplexityEq` ($N_k(L)$ on sequences with $L(s) = 2^n$).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1112_6047

/-! ### 1. Sequence Operations, Halving, and Hamming Weight -/

/-- Left half `Left(s)` of a length-$2^{n+1}$ binary vector. -/
def leftHalf {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) : Fin (2 ^ n) → ZMod 2 :=
  fun i ↦ s ⟨i.1, by have := i.2; rw [pow_succ']; omega⟩

/-- Right half `Right(s)` of a length-$2^{n+1}$ binary vector. -/
def rightHalf {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) : Fin (2 ^ n) → ZMod 2 :=
  fun i ↦ s ⟨i.1 + 2 ^ n, by have := i.2; rw [pow_succ']; omega⟩

/-- The folding map $\varphi_{n+1} : \mathbb{F}_2^{2^{n+1}} \to \mathbb{F}_2^{2^n}$
mapping $s$ to $\mathrm{Left}(s) + \mathrm{Right}(s)$ (Lemma 3.1). -/
def phiMap {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) : Fin (2 ^ n) → ZMod 2 :=
  leftHalf s + rightHalf s

/-- Assemble a length-$2^{n+1}$ binary vector from its left and right halves. -/
def joinHalves {n : ℕ} (a b : Fin (2 ^ n) → ZMod 2) : Fin (2 ^ (n + 1)) → ZMod 2 :=
  fun i ↦
    if h : i.1 < 2 ^ n then a ⟨i.1, h⟩
    else b ⟨i.1 - 2 ^ n, by
      have hi : i.1 < 2 * 2 ^ n := by simpa [pow_succ'] using i.2
      omega⟩

/-- Support $\mathrm{supp}(s)$ of one period of a binary sequence: positions with nonzero
entries. -/
def seqSupport {N : ℕ} (s : Fin N → ZMod 2) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ s i ≠ 0

/-- The $N$-periodic infinite binary sequence with first period `s`. -/
def periodicExtend {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) : ℕ → ZMod 2 :=
  fun k ↦ s ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩

/-- Impulse sequence $E_i$ having $1$ at position $i$ and $0$ elsewhere in one period of length
$2^n$ (Lemma 2.3). -/
def unitSeq {n : ℕ} (i : Fin (2 ^ n)) : Fin (2 ^ n) → ZMod 2 :=
  Pi.single i (1 : ZMod 2)

theorem leftHalf_apply {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) (i : Fin (2 ^ n)) :
    leftHalf s i = s ⟨i.1, by have := i.2; rw [pow_succ']; omega⟩ := by
  rfl

theorem rightHalf_apply {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) (i : Fin (2 ^ n)) :
    rightHalf s i = s ⟨i.1 + 2 ^ n, by have := i.2; rw [pow_succ']; omega⟩ := by
  rfl

theorem phiMap_eq_add {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    phiMap s = leftHalf s + rightHalf s := by
  rfl

theorem phiMap_apply {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) (i : Fin (2 ^ n)) :
    phiMap s i = leftHalf s i + rightHalf s i := by
  rfl

theorem periodicExtend_apply {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) (k : ℕ) :
    periodicExtend s k = s ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩ := by
  rfl

theorem periodicExtend_periodic {N : ℕ} [NeZero N] (s : Fin N → ZMod 2) :
    Function.Periodic (periodicExtend s) N := by
  intro k
  simp [periodicExtend, Nat.add_mod_right]

@[simp]
theorem leftHalf_zero {n : ℕ} : leftHalf (0 : Fin (2 ^ (n + 1)) → ZMod 2) = 0 := by
  rfl

@[simp]
theorem rightHalf_zero {n : ℕ} : rightHalf (0 : Fin (2 ^ (n + 1)) → ZMod 2) = 0 := by
  rfl

@[simp]
theorem phiMap_zero {n : ℕ} : phiMap (0 : Fin (2 ^ (n + 1)) → ZMod 2) = 0 := by
  ext i
  simp [phiMap]

@[simp]
theorem leftHalf_add {n : ℕ} (s t : Fin (2 ^ (n + 1)) → ZMod 2) :
    leftHalf (s + t) = leftHalf s + leftHalf t := by
  rfl

@[simp]
theorem rightHalf_add {n : ℕ} (s t : Fin (2 ^ (n + 1)) → ZMod 2) :
    rightHalf (s + t) = rightHalf s + rightHalf t := by
  rfl

@[simp]
theorem phiMap_add {n : ℕ} (s t : Fin (2 ^ (n + 1)) → ZMod 2) :
    phiMap (s + t) = phiMap s + phiMap t := by
  ext i
  simp only [phiMap, leftHalf_add, rightHalf_add, Pi.add_apply]
  ring

@[simp]
theorem leftHalf_joinHalves {n : ℕ} (a b : Fin (2 ^ n) → ZMod 2) :
    leftHalf (joinHalves a b) = a := by
  ext i
  simp [leftHalf, joinHalves, i.2]

@[simp]
theorem rightHalf_joinHalves {n : ℕ} (a b : Fin (2 ^ n) → ZMod 2) :
    rightHalf (joinHalves a b) = b := by
  ext i
  have hnot : ¬ (i.1 + 2 ^ n < 2 ^ n) := by omega
  simp [rightHalf, joinHalves, hnot]

@[simp]
theorem joinHalves_leftHalf_rightHalf {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    joinHalves (leftHalf s) (rightHalf s) = s := by
  ext i
  simp only [joinHalves, leftHalf, rightHalf]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp only
    omega

@[simp]
theorem phiMap_joinHalves {n : ℕ} (a b : Fin (2 ^ n) → ZMod 2) :
    phiMap (joinHalves a b) = a + b := by
  simp [phiMap]

@[simp]
theorem joinHalves_zero_zero {n : ℕ} :
    joinHalves (0 : Fin (2 ^ n) → ZMod 2) 0 = 0 := by
  ext i
  simp [joinHalves]

@[simp]
theorem joinHalves_add {n : ℕ} (a₁ b₁ a₂ b₂ : Fin (2 ^ n) → ZMod 2) :
    joinHalves a₁ b₁ + joinHalves a₂ b₂ = joinHalves (a₁ + a₂) (b₁ + b₂) := by
  ext i
  simp only [Pi.add_apply, joinHalves]
  split_ifs <;> rfl

/-- The equivalence splitting $\mathbb{F}_2^{2^{n+1}}$ into pairs of halves
$\mathbb{F}_2^{2^n} \times \mathbb{F}_2^{2^n}$. -/
def halvesEquiv (n : ℕ) :
    (Fin (2 ^ (n + 1)) → ZMod 2) ≃ (Fin (2 ^ n) → ZMod 2) × (Fin (2 ^ n) → ZMod 2) where
  toFun s := (leftHalf s, rightHalf s)
  invFun p := joinHalves p.1 p.2
  left_inv s := joinHalves_leftHalf_rightHalf s
  right_inv p := by
    ext <;> simp

/-- The cardinality of `seqSupport s` equals Mathlib's `hammingNorm s`. -/
theorem card_seqSupport_eq_hammingNorm {N : ℕ} (s : Fin N → ZMod 2) :
    (seqSupport s).card = hammingNorm s := by
  rfl

@[simp]
theorem mem_seqSupport {N : ℕ} {s : Fin N → ZMod 2} {i : Fin N} :
    i ∈ seqSupport s ↔ s i ≠ 0 := by
  simp [seqSupport]

/-- Adding a vector to itself in characteristic $2$ gives $0$. -/
@[simp]
theorem add_self_zmod2 {ι : Type*} (s : ι → ZMod 2) : s + s = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (s i)

/-- Negation is the identity on binary vectors over `ZMod 2`. -/
@[simp]
theorem neg_eq_self_zmod2 {ι : Type*} (s : ι → ZMod 2) : -s = s := by
  ext i
  exact CharTwo.neg_eq (s i)

/-- In characteristic $2$, subtraction equals addition on binary vectors. -/
@[simp]
theorem sub_eq_add_zmod2 {ι : Type*} (s t : ι → ZMod 2) : s - t = s + t := by
  ext i
  exact CharTwo.sub_eq_add (s i) (t i)

/-- Over `ZMod 2`, `hammingDist s t = hammingNorm (s + t)`. -/
theorem hammingDist_eq_hammingNorm_add {ι : Type*} [Fintype ι] (s t : ι → ZMod 2) :
    hammingDist s t = hammingNorm (s + t) := by
  rw [hammingDist_eq_hammingNorm, neg_eq_self_zmod2]

/-- Over `ZMod 2`, every entry is either `0` or `1`, so `s i ≠ 0 ↔ s i = 1`. -/
theorem zmod2_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h zero_ne_one⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

/-- The Hamming weight of `joinHalves a b` is the sum of the Hamming weights of `a` and `b`. -/
theorem hammingNorm_joinHalves {n : ℕ} (a b : Fin (2 ^ n) → ZMod 2) :
    hammingNorm (joinHalves a b) = hammingNorm a + hammingNorm b := by
  rw [← card_seqSupport_eq_hammingNorm, ← card_seqSupport_eq_hammingNorm,
    ← card_seqSupport_eq_hammingNorm]
  let fL : Fin (2 ^ n) → Fin (2 ^ (n + 1)) :=
    fun i ↦ ⟨i.1, by have := i.2; rw [pow_succ']; omega⟩
  let fR : Fin (2 ^ n) → Fin (2 ^ (n + 1)) :=
    fun i ↦ ⟨i.1 + 2 ^ n, by have := i.2; rw [pow_succ']; omega⟩
  have hfL : Function.Injective fL := fun i j h ↦ Fin.ext (by simpa [fL] using congr_arg Fin.val h)
  have hfR : Function.Injective fR := fun i j h ↦ Fin.ext (by
    have := congr_arg Fin.val h; simp [fR] at this; omega)
  have hdisj : Disjoint ((seqSupport a).image fL) ((seqSupport b).image fR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨j, _, hj⟩
    have hv := congr_arg Fin.val hj
    simp only [fL, fR] at hv
    omega
  have hunion :
      seqSupport (joinHalves a b) = (seqSupport a).image fL ∪ (seqSupport b).image fR := by
    ext x
    simp only [mem_seqSupport, Finset.mem_union, Finset.mem_image]
    by_cases hx : x.1 < 2 ^ n
    · constructor
      · intro hne
        left
        refine ⟨⟨x.1, hx⟩, ?_, Fin.ext rfl⟩
        simpa [joinHalves, hx] using hne
      · rintro (⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩)
        · simpa [joinHalves, fL, i.2] using hi
        · simp [fR] at hx
    · constructor
      · intro hne
        right
        have hx' : x.1 - 2 ^ n < 2 ^ n := by
          have hx2 : x.1 < 2 * 2 ^ n := by simpa [pow_succ'] using x.2
          omega
        refine ⟨⟨x.1 - 2 ^ n, hx'⟩, ?_, Fin.ext (by simp [fR]; omega)⟩
        simpa [joinHalves, hx] using hne
      · rintro (⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact absurd i.2 hx
        · have hnot : ¬ (j.1 + 2 ^ n < 2 ^ n) := by omega
          simpa [joinHalves, fR, hnot] using hj
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hfL, Finset.card_image_of_injective _ hfR]

/-- The Hamming weight of `s` equals the sum of the Hamming weights of its two halves. -/
theorem hammingNorm_eq_leftHalf_add_rightHalf {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    hammingNorm s = hammingNorm (leftHalf s) + hammingNorm (rightHalf s) := by
  conv_lhs => rw [← joinHalves_leftHalf_rightHalf s]
  exact hammingNorm_joinHalves (leftHalf s) (rightHalf s)

@[simp]
theorem hammingNorm_unitSeq {n : ℕ} (i : Fin (2 ^ n)) : hammingNorm (unitSeq i) = 1 := by
  rw [unitSeq]
  simp [hammingNorm, Pi.single_apply, Finset.filter_eq']

theorem unitSeq_apply {n : ℕ} (i j : Fin (2 ^ n)) :
    unitSeq i j = if j = i then 1 else 0 := by
  simp [unitSeq, Pi.single_apply]

/-- Indicator vector `indicatorSeq A` having `1` on `A : Finset (Fin N)` and `0` elsewhere. -/
def indicatorSeq {N : ℕ} (A : Finset (Fin N)) : Fin N → ZMod 2 :=
  fun i ↦ if i ∈ A then 1 else 0

@[simp]
theorem seqSupport_indicatorSeq {N : ℕ} (A : Finset (Fin N)) :
    seqSupport (indicatorSeq A) = A := by
  ext i
  simp [seqSupport, indicatorSeq]

@[simp]
theorem indicatorSeq_seqSupport {N : ℕ} (s : Fin N → ZMod 2) :
    indicatorSeq (seqSupport s) = s := by
  ext i
  simp only [indicatorSeq, mem_seqSupport]
  by_cases h : s i = 0
  · simp [h]
  · simp [(zmod2_ne_zero_iff_eq_one (s i)).mp h]

@[simp]
theorem hammingNorm_indicatorSeq {N : ℕ} (A : Finset (Fin N)) :
    hammingNorm (indicatorSeq A) = A.card := by
  rw [← card_seqSupport_eq_hammingNorm, seqSupport_indicatorSeq]

theorem indicatorSeq_eq_sum_unitSeq {n : ℕ} (A : Finset (Fin (2 ^ n))) :
    indicatorSeq A = ∑ i ∈ A, unitSeq i := by
  ext j
  simp only [indicatorSeq, Finset.sum_apply, unitSeq_apply]
  by_cases hj : j ∈ A
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Ne.symm hbj]
    · intro hnot
      exact absurd hj hnot
  · rw [ite_eq_right hj]
    symm
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : j ≠ b := fun h ↦ hj (h ▸ hb)
    simp [hne]

/-- Every binary vector equals the sum of `unitSeq i` over its support. -/
theorem eq_sum_unitSeq_seqSupport {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    s = ∑ i ∈ seqSupport s, unitSeq i := by
  rw [← indicatorSeq_eq_sum_unitSeq, indicatorSeq_seqSupport]

/-- Bijection between binary vectors of length `N` and subsets of `Fin N`. -/
def seqSupportEquiv (N : ℕ) : (Fin N → ZMod 2) ≃ Finset (Fin N) where
  toFun := seqSupport
  invFun := indicatorSeq
  left_inv := indicatorSeq_seqSupport
  right_inv := seqSupport_indicatorSeq

/-! ### 2. Generating Polynomial, Minimal Polynomial, Linear Complexity, and Games–Chan -/

/-- The finite generating polynomial $s^N(X) = \sum_{i=0}^{N-1} s_i X^i \in (\mathrm{ZMod}\,2)[X]$
of a length-$N$ binary sequence (Section 2). -/
noncomputable def seqPoly {N : ℕ} (s : Fin N → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin N, Polynomial.C (s i) * Polynomial.X ^ (i : ℕ)

/-- The minimal polynomial $f_s(X) = (1 - X^{2^n}) / \gcd(s^{2^n}(X), 1 - X^{2^n})$ of a
$2^n$-periodic binary sequence (Section 2, eq. (1)). -/
noncomputable def minimalPoly {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) : Polynomial (ZMod 2) :=
  (1 - Polynomial.X ^ (2 ^ n)) /
    EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n))

/-- The linear complexity $L(s) = \deg(f_s(X))$ of a $2^n$-periodic binary sequence
(Section 2). -/
noncomputable def linearComplexity {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) : ℕ :=
  (minimalPoly s).natDegree

/-- Intrinsic LFSR generation predicate: a monic polynomial $f \in (\mathrm{ZMod}\,2)[X]$ generates
$s : \mathbb{N} \to \mathrm{ZMod}\,2$ if $\sum_{j=0}^{\deg f} f_j s_{m+j} = 0$ for all $m$. -/
def GeneratesLFSR (f : Polynomial (ZMod 2)) (s : ℕ → ZMod 2) : Prop :=
  f.Monic ∧ ∀ m : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * s (m + j) = 0

/-- The Games–Chan recursive algorithm for computing the linear complexity of a $2^n$-periodic
binary sequence. -/
def gamesChan : ∀ {n : ℕ}, (Fin (2 ^ n) → ZMod 2) → ℕ
  | 0, s => if s ⟨0, by norm_num⟩ = 0 then 0 else 1
  | n + 1, s =>
    if leftHalf s = rightHalf s then
      gamesChan (leftHalf s)
    else
      2 ^ n + gamesChan (phiMap s)

@[simp]
theorem gamesChan_zero (s : Fin (2 ^ 0) → ZMod 2) :
    gamesChan s = if s ⟨0, by norm_num⟩ = 0 then 0 else 1 := by
  rfl

@[simp]
theorem gamesChan_succ {n : ℕ} (s : Fin (2 ^ (n + 1)) → ZMod 2) :
    gamesChan s =
      if leftHalf s = rightHalf s then gamesChan (leftHalf s)
      else 2 ^ n + gamesChan (phiMap s) := by
  rfl

theorem seqPoly_eq_sum {N : ℕ} (s : Fin N → ZMod 2) :
    seqPoly s = ∑ i : Fin N, Polynomial.C (s i) * Polynomial.X ^ (i : ℕ) := by
  rfl

theorem minimalPoly_eq {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    minimalPoly s =
      (1 - Polynomial.X ^ (2 ^ n)) /
        EuclideanDomain.gcd (seqPoly s) (1 - Polynomial.X ^ (2 ^ n)) := by
  rfl

theorem linearComplexity_eq_natDegree_minimalPoly {n : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    linearComplexity s = (minimalPoly s).natDegree := by
  rfl

theorem generatesLFSR_iff (f : Polynomial (ZMod 2)) (s : ℕ → ZMod 2) :
    GeneratesLFSR f s ↔
      f.Monic ∧ ∀ m : ℕ, ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j * s (m + j) = 0 :=
  Iff.rfl

@[simp]
theorem seqPoly_zero {N : ℕ} : seqPoly (0 : Fin N → ZMod 2) = 0 := by
  simp [seqPoly]

@[simp]
theorem seqPoly_add {N : ℕ} (s t : Fin N → ZMod 2) :
    seqPoly (s + t) = seqPoly s + seqPoly t := by
  simp only [seqPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem seqPoly_unitSeq {n : ℕ} (i : Fin (2 ^ n)) :
    seqPoly (unitSeq i) = Polynomial.X ^ (i : ℕ) := by
  simp only [seqPoly, unitSeq, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coeff_seqPoly {N : ℕ} (s : Fin N → ZMod 2) (k : ℕ) :
    (seqPoly s).coeff k = if h : k < N then s ⟨k, h⟩ else 0 := by
  classical
  simp only [seqPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : k ≠ (b : ℕ) := fun heq ↦ h (heq ▸ b.2)
    simp [hne]

/-- `seqPoly` is injective on `Fin N → ZMod 2`. -/
theorem seqPoly_injective {N : ℕ} : Function.Injective (@seqPoly N) := by
  intro s t hst
  ext i
  have h := congr_arg (fun p ↦ p.coeff i.1) hst
  simpa [coeff_seqPoly, i.2] using h

@[simp]
theorem seqPoly_eq_zero_iff {N : ℕ} (s : Fin N → ZMod 2) : seqPoly s = 0 ↔ s = 0 :=
  ⟨fun h ↦ seqPoly_injective (h.trans seqPoly_zero.symm), fun h ↦ h ▸ seqPoly_zero⟩

/-- Every nonzero `seqPoly s` has degree strictly less than `N`. -/
theorem natDegree_seqPoly_lt {N : ℕ} {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    (seqPoly s).natDegree < N := by
  by_contra hle
  push Not at hle
  have h0 : seqPoly s ≠ 0 := mt (seqPoly_eq_zero_iff s).mp hs
  have hlc : (seqPoly s).coeff (seqPoly s).natDegree = 0 := by
    rw [coeff_seqPoly, dite_eq_right (Nat.not_lt.mpr hle)]
  exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)

/-! ### 3. $k$-Error Linear Complexity and Counting Functions -/

/-- Closed Hamming ball of radius `k` centered at `0` in $\mathbb{F}_2^{2^n}$. -/
def hammingBall (n k : ℕ) : Finset (Fin (2 ^ n) → ZMod 2) :=
  Finset.univ.filter fun e ↦ hammingNorm e ≤ k

/-- The Hamming ball `hammingBall n k` always contains `0` and is therefore nonempty. -/
theorem hammingBall_nonempty (n k : ℕ) : (hammingBall n k).Nonempty :=
  ⟨0, by simp [hammingBall]⟩

@[simp]
theorem mem_hammingBall {n k : ℕ} {e : Fin (2 ^ n) → ZMod 2} :
    e ∈ hammingBall n k ↔ hammingNorm e ≤ k := by
  simp [hammingBall]

/-- The $k$-error linear complexity $L_k(s)$ of a $2^n$-periodic binary sequence: the minimum
linear complexity obtainable by changing at most $k$ bits per period (Section 1). -/
noncomputable def kErrorLinearComplexity {n : ℕ} (k : ℕ) (s : Fin (2 ^ n) → ZMod 2) : ℕ :=
  (hammingBall n k).inf' (hammingBall_nonempty n k) fun e ↦ linearComplexity (s + e)

/-- Characterization of `kErrorLinearComplexity k s ≤ c`. -/
theorem kErrorLinearComplexity_le_iff {n k c : ℕ} {s : Fin (2 ^ n) → ZMod 2} :
    kErrorLinearComplexity k s ≤ c ↔ ∃ e : Fin (2 ^ n) → ZMod 2,
      hammingNorm e ≤ k ∧ linearComplexity (s + e) ≤ c := by
  simp [kErrorLinearComplexity, Finset.inf'_le_iff]

/-- Characterization of `c ≤ kErrorLinearComplexity k s`. -/
theorem le_kErrorLinearComplexity_iff {n k c : ℕ} {s : Fin (2 ^ n) → ZMod 2} :
    c ≤ kErrorLinearComplexity k s ↔ ∀ e : Fin (2 ^ n) → ZMod 2,
      hammingNorm e ≤ k → c ≤ linearComplexity (s + e) := by
  simp [kErrorLinearComplexity, Finset.le_inf'_iff]

/-- Equivalent distance-based formulation of `kErrorLinearComplexity`: minimum of
`linearComplexity t` over all `t` at Hamming distance at most `k` from `s`. -/
theorem kErrorLinearComplexity_le_iff_hammingDist {n k c : ℕ} {s : Fin (2 ^ n) → ZMod 2} :
    kErrorLinearComplexity k s ≤ c ↔ ∃ t : Fin (2 ^ n) → ZMod 2,
      hammingDist s t ≤ k ∧ linearComplexity t ≤ c := by
  rw [kErrorLinearComplexity_le_iff]
  constructor
  · rintro ⟨e, he, hle⟩
    refine ⟨s + e, ?_, hle⟩
    rw [hammingDist_eq_hammingNorm_add, ← add_assoc, add_self_zmod2, zero_add]
    exact he
  · rintro ⟨t, ht, hle⟩
    refine ⟨s + t, ?_, ?_⟩
    · rwa [hammingDist_eq_hammingNorm_add] at ht
    · rwa [← add_assoc, add_self_zmod2, zero_add]

/-- Every $k$-error linear complexity is at most the linear complexity. -/
theorem kErrorLinearComplexity_le_linearComplexity {n k : ℕ} (s : Fin (2 ^ n) → ZMod 2) :
    kErrorLinearComplexity k s ≤ linearComplexity s :=
  kErrorLinearComplexity_le_iff.mpr ⟨0, by simp, by simp⟩

/-- Number $N(L)$ of $2^n$-periodic binary sequences with linear complexity $L$ (Lemma 3.2). -/
noncomputable def countLinearComplexity (n L : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ linearComplexity s = L).card

/-- Number $N_k(L)$ of all $2^n$-periodic binary sequences with $k$-error linear complexity $L$
(Theorem 3.3). -/
noncomputable def countKErrorLinearComplexity (n k L : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ kErrorLinearComplexity k s = L).card

/-- Number $N_k(L)$ of $2^n$-periodic binary sequences with linear complexity strictly less than
$2^n$ and $k$-error linear complexity $L$ (Lemmas 3.5–3.9, Theorem 3.1). -/
noncomputable def countKErrorLinearComplexityLt (n k L : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
    linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s = L).card

/-- Number $N_k(L)$ of $2^n$-periodic binary sequences with linear complexity equal to $2^n$ and
$k$-error linear complexity $L$ (Theorem 3.2). -/
noncomputable def countKErrorLinearComplexityEq (n k L : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
    linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s = L).card

theorem countLinearComplexity_eq (n L : ℕ) :
    countLinearComplexity n L =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦ linearComplexity s = L).card := by
  rfl

theorem countKErrorLinearComplexity_eq (n k L : ℕ) :
    countKErrorLinearComplexity n k L =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
        kErrorLinearComplexity k s = L).card := by
  rfl

theorem countKErrorLinearComplexityLt_eq (n k L : ℕ) :
    countKErrorLinearComplexityLt n k L =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
        linearComplexity s < 2 ^ n ∧ kErrorLinearComplexity k s = L).card := by
  rfl

theorem countKErrorLinearComplexityEq_eq (n k L : ℕ) :
    countKErrorLinearComplexityEq n k L =
      (Finset.univ.filter fun s : Fin (2 ^ n) → ZMod 2 ↦
        linearComplexity s = 2 ^ n ∧ kErrorLinearComplexity k s = L).card := by
  rfl

/-- Parameterized complexity value $L(r, c) = 2^n - 2^r + c$ used in Lemma 3.7 and
Theorems 3.1–3.3. -/
@[expose] def LParam (n r c : ℕ) : ℕ :=
  2 ^ n - 2 ^ r + c

theorem LParam_eq (n r c : ℕ) : LParam n r c = 2 ^ n - 2 ^ r + c := rfl

end Papers.arxiv_1112_6047
