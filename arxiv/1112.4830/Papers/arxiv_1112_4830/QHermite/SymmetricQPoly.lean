module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.QHermite.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Symmetric $q$-Polynomials $S_n^{(k)}$

Characteristic-free recursive definition `symQPoly`, multi-index $q$-multinomial expansion,
$q = 1$ power-sum specialization, bivariate recurrences and $q$-shifts, splitting/convolution
formulas, permutation invariance, analytic generating series for $\lVert a_i t \rVert < 1$,
classical $q = 1$ exponential generating series, and supremum bounds for `arXiv:1112.4830v3`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.symQPoly`, `Papers.arxiv_1112_4830.symQPoly_eq_sum_multiIndex`,
  `Papers.arxiv_1112_4830.symQPoly_one_left`, `Papers.arxiv_1112_4830.symQPoly_two_shift`,
  `Papers.arxiv_1112_4830.symQPoly_two_recurrence`, `Papers.arxiv_1112_4830.symQPoly_append`,
  `Papers.arxiv_1112_4830.symQPoly_split`, `Papers.arxiv_1112_4830.symQPoly_comp_perm`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly`,
  `Papers.arxiv_1112_4830.not_hasSum_symQPoly_counterexample`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_one_left_real`,
  `Papers.arxiv_1112_4830.norm_symQPoly_le`, `Papers.arxiv_1112_4830.abs_symQPoly_le_sup'`.

## Source correspondence

Corresponds to Section 2 (lines 411--482) of `main.tex` (`arXiv:1112.4830v3`):

* Eq. (2.1) (lines 413--418) and Remark 4 (lines 425--435): `symQPoly`,
  `symQPoly_eq_sum_multiIndex`, `symQPoly_comp_perm`, `symQPoly_one_left`.
* Proposition 2, Eqs. (2.2)--(2.3) (lines 437--466; proof on lines 468--482):
  `hasSum_symQPoly`, `tsum_symQPoly`, `not_hasSum_symQPoly_counterexample`, `symQPoly_append`,
  `symQPoly_split`, `hasSum_symQPoly_one_left_real`, `tsum_symQPoly_one_left_real`,
  `hasSum_symQPoly_one_left_complex`, `tsum_symQPoly_one_left_complex`, `norm_symQPoly_le`,
  `abs_symQPoly_le_sup'`.

## Formalization notes

* In `arXiv:1112.4830v3`, Proposition 2(i), Eq. (2.2) (lines 437--443), the generating series
  $\sum_{n \ge 0} \frac{t^n}{(q)_n} S_n^{(k)}(a_1, \ldots, a_k \mid q) =
  \prod_{j=1}^k \frac{1}{(a_j t)_\infty}$ omits the convergence condition $|a_j t| < 1$ (placing
  $|t| < 1$ on item (ii), Eq. (2.3)). Witnessed by `not_hasSum_symQPoly_counterexample` at
  $k = 1$, $q = 0$, $t = 1/2$, $a_1 = 4$, and repaired by `hasSum_symQPoly` and `tsum_symQPoly`
  under `∀ i, ‖a i * t‖ < 1` (see `README.md`, `## Formalization Notes`, item 1).
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

section SymmetricQPolynomials

/-- Characteristic-free homogeneous symmetric $q$-polynomial $S_n^{(k)}(a_0, \ldots, a_{k-1} \mid
q)$ over a commutative ring `R`, defined recursively on the number of variables `k`. -/
def symQPoly {R : Type*} [CommRing R] (q : R) : {k : ℕ} → (Fin k → R) → ℕ → R
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | k + 1, a, n =>
    ∑ m ∈ Finset.range (n + 1),
      QAnalogue.qBinom q n m * symQPoly q (Fin.init a) m * a (Fin.last k) ^ (n - m)

/-- Base evaluation $S_0^{(0)} = 1$ in zero variables at degree $0$. -/
@[simp, grind =]
theorem symQPoly_zero_vars_zero {R : Type*} [CommRing R] (q : R) (a : Fin 0 → R) :
    symQPoly q a 0 = 1 :=
  rfl

/-- Vanishing $S_{n + 1}^{(0)} = 0$ in zero variables at positive degree. -/
@[simp, grind =]
theorem symQPoly_zero_vars_succ {R : Type*} [CommRing R] (q : R) (a : Fin 0 → R) (n : ℕ) :
    symQPoly q a (n + 1) = 0 :=
  rfl

/-- Variable-step recurrence for `symQPoly` in `k + 1` variables. -/
theorem symQPoly_succ_vars {R : Type*} [CommRing R] (q : R) {k : ℕ} (a : Fin (k + 1) → R)
    (n : ℕ) :
    symQPoly q a n =
      ∑ m ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n m * symQPoly q (Fin.init a) m * a (Fin.last k) ^ (n - m) :=
  rfl

/-- Degree-zero evaluation $S_0^{(k)}(a \mid q) = 1$ for any number of variables $k$. -/
@[simp, grind =]
theorem symQPoly_zero_deg {R : Type*} [CommRing R] (q : R) {k : ℕ} (a : Fin k → R) :
    symQPoly q a 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [symQPoly_succ_vars, ih]

/-- Univariate evaluation $S_n^{(1)}(a_0 \mid q) = a_0^n$. -/
@[simp, grind =]
theorem symQPoly_one_var {R : Type*} [CommRing R] (q : R) (a : Fin 1 → R) (n : ℕ) :
    symQPoly q a n = a 0 ^ n := by
  rw [symQPoly_succ_vars, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    simp
  · simp

/-- Ring homomorphisms commute with `symQPoly`. -/
theorem map_symQPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) {k : ℕ}
    (a : Fin k → R) (n : ℕ) :
    f (symQPoly q a n) = symQPoly (f q) (f ∘ a) n := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    have hinit : Fin.init (f ∘ a) = f ∘ Fin.init a := rfl
    simp [symQPoly_succ_vars, QAnalogue.map_qBinom, ih, hinit]

/-- Multi-index $q$-multinomial expansion of $S_n^{(k + 1)}(a \mid q)$ in a normed field `𝕜` when
$\lVert q \rVert < 1$:
$S_n^{(k + 1)}(a \mid q) = \sum_{j_0 + \cdots + j_{k-1} \le n} \frac{(q; q)_n}{\prod_{i < k}
(q; q)_{j_i} \cdot (q; q)_{n - \sum j_i}} \left(\prod_{i < k} a_i^{j_i}\right) a_k^{n - \sum
j_i}$. -/
theorem symQPoly_eq_sum_multiIndex {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ}
    (a : Fin (k + 1) → 𝕜) (n : ℕ) :
    symQPoly q a n =
      ∑ j ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter (fun j ↦ ∑ i, j i ≤ n),
        TauCeti.qPochhammer q q n /
          ((∏ i : Fin k, TauCeti.qPochhammer q q (j i)) *
            TauCeti.qPochhammer q q (n - ∑ i, j i)) *
          (∏ i : Fin k, a i.castSucc ^ j i) * a (Fin.last k) ^ (n - ∑ i, j i) := by
  induction k generalizing n with
  | zero =>
    rw [symQPoly_one_var, Finset.sum_eq_single (Fin.elim0 : Fin 0 → ℕ)]
    · have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      simp [hqn]
    · intro j _ hj
      exact absurd (Subsingleton.elim j Fin.elim0) hj
    · intro hmem
      refine absurd (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i, ?_⟩) hmem
      simp
  | succ k ih =>
    rw [symQPoly_succ_vars]
    let S : ℕ → Finset (Fin k → ℕ) := fun m ↦
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter (fun j' ↦ ∑ i, j' i ≤ m)
    let G : (m : ℕ) × (Fin k → ℕ) → 𝕜 := fun p ↦
      TauCeti.qPochhammer q q n /
        (((∏ i : Fin k, TauCeti.qPochhammer q q (p.2 i)) *
          TauCeti.qPochhammer q q (p.1 - ∑ i, p.2 i)) *
          TauCeti.qPochhammer q q (n - p.1)) *
        ((∏ i : Fin k, a i.castSucc.castSucc ^ p.2 i) *
          a (Fin.last k).castSucc ^ (p.1 - ∑ i, p.2 i)) *
        a (Fin.last (k + 1)) ^ (n - p.1)
    have hstep :
        (∑ m ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n m * symQPoly q (Fin.init a) m * a (Fin.last (k + 1)) ^ (n - m)) =
          ∑ p ∈ (Finset.range (n + 1)).sigma S, G p := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [ih (Fin.init a) m, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmn,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
      have hqnm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - m)
      have hqprod : (∏ i : Fin k, TauCeti.qPochhammer q q (j' i)) *
          TauCeti.qPochhammer q q (m - ∑ i, j' i) ≠ 0 :=
        mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦
            QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (j' i))
          (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq _)
      dsimp only [G, Fin.init_def]
      field_simp [hqm, hqnm, hqprod]
    rw [hstep]
    refine Finset.sum_bij
      (fun p _ ↦ Fin.snoc p.2 (p.1 - ∑ i : Fin k, p.2 i)) ?_ ?_ ?_ ?_
    · rintro ⟨m, j'⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hm, hj'⟩
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hsum' : ∑ i : Fin k, j' i ≤ m := (Finset.mem_filter.mp hj').2
      dsimp only
      let v : Fin (k + 1) → ℕ := Fin.snoc j' (m - ∑ i, j' i)
      have hsnoc_sum : (∑ i : Fin (k + 1), v i) = m := by
        dsimp only [v]
        rw [Fin.sum_univ_castSucc]
        simp [Nat.add_sub_of_le hsum']
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ ?_, ?_⟩
      · rw [Finset.mem_range]
        have hr : v r ≤ ∑ i : Fin (k + 1), v i :=
          Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        change v r < n + 1
        omega
      · change (∑ i : Fin (k + 1), v i) ≤ n
        rw [hsnoc_sum]; exact hmn
    · rintro ⟨m₁, j₁⟩ hp₁ ⟨m₂, j₂⟩ hp₂ heq
      dsimp only at heq
      have hs₁ : ∑ i : Fin k, j₁ i ≤ m₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
      have hs₂ : ∑ i : Fin k, j₂ i ≤ m₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
      have hj : j₁ = j₂ := by
        funext i
        simpa using congrFun heq i.castSucc
      subst hj
      have hlast : m₁ - ∑ i : Fin k, j₁ i = m₂ - ∑ i : Fin k, j₁ i := by
        simpa using congrFun heq (Fin.last k)
      have hm : m₁ = m₂ := by omega
      subst hm
      rfl
    · intro j hj
      have hsum_le : ∑ i : Fin (k + 1), j i ≤ n := (Finset.mem_filter.mp hj).2
      let m : ℕ := ∑ i : Fin (k + 1), j i
      let j' : Fin k → ℕ := Fin.init j
      have hm_eq : m = (∑ i : Fin k, j' i) + j (Fin.last k) := Fin.sum_univ_castSucc j
      refine ⟨⟨m, j'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · dsimp only [m]; omega
      · dsimp only [S]
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, by omega⟩
        rw [Finset.mem_range]
        have hi : j' i ≤ ∑ r : Fin k, j' r :=
          Finset.single_le_sum (f := j') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · dsimp only
        have hsub : m - ∑ i : Fin k, j' i = j (Fin.last k) := by omega
        rw [hsub]
        exact Fin.snoc_init_self j
    · rintro ⟨m, j'⟩ hp
      have hs : ∑ i : Fin k, j' i ≤ m := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      dsimp only [G]
      have hsnoc_sum : (∑ i : Fin (k + 1), Fin.snoc j' (m - ∑ i, j' i) i) = m := by
        rw [Fin.sum_univ_castSucc]
        simp [Nat.add_sub_of_le hs]
      rw [hsnoc_sum, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Classical $q = 1$ specialization $S_n^{(k)}(a \mid 1) = \left(\sum_{i = 0}^{k - 1} a_i\right)^n$
in any commutative ring `R`. -/
theorem symQPoly_one_left {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) (n : ℕ) :
    symQPoly (1 : R) a n = (∑ i : Fin k, a i) ^ n := by
  induction k generalizing n with
  | zero =>
    rw [Fin.sum_univ_zero]
    cases n <;> simp
  | succ k ih =>
    rw [symQPoly_succ_vars, Fin.sum_univ_castSucc, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [QAnalogue.qBinom_one_left, ih (Fin.init a) m]
    simp only [Fin.init_def]
    ring

/-- Explicit bivariate expansion $S_n^{(2)}(a, b \mid q) = \sum_{m = 0}^n \binom{n}{m}_q a^m
b^{n - m}$ in any commutative ring `R`. -/
theorem symQPoly_two_eq {R : Type*} [CommRing R] (q a b : R) (n : ℕ) :
    symQPoly q ![a, b] n =
      ∑ m ∈ Finset.range (n + 1), QAnalogue.qBinom q n m * a ^ m * b ^ (n - m) := by
  rw [symQPoly_succ_vars]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [symQPoly_one_var]
  rfl

/-- Bivariate symmetry $S_n^{(2)}(a, b \mid q) = S_n^{(2)}(b, a \mid q)$ in any commutative ring
`R`. -/
theorem symQPoly_two_comm {R : Type*} [CommRing R] (q a b : R) (n : ℕ) :
    symQPoly q ![a, b] n = symQPoly q ![b, a] n := by
  rw [symQPoly_two_eq, symQPoly_two_eq, ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [show n + 1 - 1 - m = n - m by omega, QAnalogue.qBinom_sub_self q hmn, Nat.sub_sub_self hmn]
  ring

/-- Right specialization $S_n^{(2)}(x, 1 \mid q) = w_n(x \mid q)$ to Rogers--Szegő polynomials. -/
theorem symQPoly_two_one_right {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    symQPoly q ![x, 1] n = rogersSzego q x n := by
  simp [symQPoly_two_eq, rogersSzego_def]

/-- Left specialization $S_n^{(2)}(1, x \mid q) = w_n(x \mid q)$ to Rogers--Szegő polynomials. -/
theorem symQPoly_two_one_left {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    symQPoly q ![1, x] n = rogersSzego q x n := by
  rw [symQPoly_two_comm, symQPoly_two_one_right]

/-- One-step bivariate $q$-shift recurrence
$S_{m + 1}^{(2)}(a, b \mid q) = b S_m^{(2)}(a, b \mid q) + a S_m^{(2)}(a, q b \mid q)$ in any
commutative ring `R`. -/
theorem symQPoly_two_step {R : Type*} [CommRing R] (q a b : R) (m : ℕ) :
    symQPoly q ![a, b] (m + 1) =
      b * symQPoly q ![a, b] m + a * symQPoly q ![a, q * b] m := by
  rw [symQPoly_two_eq q a b (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero]
  have hsplit :
      (∑ k ∈ Finset.range (m + 1),
          QAnalogue.qBinom q (m + 1) (k + 1) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
        (∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * b ^ (m - k)) +
          ∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m k * a ^ (k + 1) * (q * b) ^ (m - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QAnalogue.qBinom_succ_succ', Nat.succ_sub_succ, mul_pow]
    ring
  have hfirst :
      (∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q m (k + 1) * a ^ (k + 1) * b ^ (m - k)) +
          b ^ (m + 1) =
        b * symQPoly q ![a, b] m := by
    rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), zero_mul,
      zero_mul, add_zero, symQPoly_two_eq, Finset.mul_sum, Finset.sum_range_succ' _ m]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
    have hexp : m - (k + 1) + 1 = m - k := by omega
    rw [← hexp, pow_succ']
    ring
  have hsecond :
      (∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom q m k * a ^ (k + 1) * (q * b) ^ (m - k)) =
        a * symQPoly q ![a, q * b] m := by
    rw [symQPoly_two_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  rw [hsplit, add_right_comm, hfirst, hsecond]

/-- Degree-addition $q$-shift expansion for bivariate symmetric $q$-polynomials in any commutative
ring `R`:
$S_{n + m}^{(2)}(a, b \mid q) = \sum_{r = 0}^n \binom{n}{r}_q a^r b^{n - r} S_m^{(2)}(a, q^r b \mid
q)$. -/
theorem symQPoly_two_shift {R : Type*} [CommRing R] (q a b : R) (n m : ℕ) :
    symQPoly q ![a, b] (n + m) =
      ∑ r ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) * symQPoly q ![a, q ^ r * b] m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + m = n + (m + 1) by omega, ih (m + 1)]
    have hstep :
        (∑ r ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n r * a ^ r * b ^ (n - r) * symQPoly q ![a, q ^ r * b] (m + 1)) =
          (∑ r ∈ Finset.range (n + 1),
            q ^ r * QAnalogue.qBinom q n r * a ^ r * b ^ (n + 1 - r) *
              symQPoly q ![a, q ^ r * b] m) +
          ∑ r ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n r * a ^ (r + 1) * b ^ (n - r) *
              symQPoly q ![a, q ^ (r + 1) * b] m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hsub : n + 1 - r = n - r + 1 := by omega
      rw [symQPoly_two_step, hsub, pow_succ b (n - r), pow_succ' q r, mul_assoc q (q ^ r) b]
      ring
    rw [hstep, Finset.sum_range_succ' _ n]
    simp only [pow_zero, QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero]
    have htail :
        (∑ r ∈ Finset.range n,
            q ^ (r + 1) * QAnalogue.qBinom q n (r + 1) * a ^ (r + 1) * b ^ (n + 1 - (r + 1)) *
              symQPoly q ![a, q ^ (r + 1) * b] m) =
          ∑ r ∈ Finset.range (n + 1),
            q ^ (r + 1) * QAnalogue.qBinom q n (r + 1) * a ^ (r + 1) * b ^ (n - r) *
              symQPoly q ![a, q ^ (r + 1) * b] m := by
      rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      simp
    rw [htail, Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, QAnalogue.qBinom_zero_right, one_mul, Nat.sub_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [QAnalogue.qBinom_succ_succ, Nat.succ_sub_succ]
    ring

/-- Degree-addition $q$-shift identity for Rogers--Szegő polynomials in any commutative ring `R`:
$w_{n + m}(x \mid q) = \sum_{r = 0}^n \binom{n}{r}_q x^{n - r} w_m(q^r x \mid q)$. -/
theorem rogersSzego_shift {R : Type*} [CommRing R] (q x : R) (n m : ℕ) :
    rogersSzego q x (n + m) =
      ∑ r ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n r * x ^ (n - r) * rogersSzego q (q ^ r * x) m := by
  rw [← symQPoly_two_one_left q x (n + m), symQPoly_two_shift]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one, symQPoly_two_one_left]

/-- Three-term recurrence for bivariate symmetric $q$-polynomials in any commutative ring `R`:
$S_{n + 2}^{(2)}(a, b \mid q) = (a + b) S_{n + 1}^{(2)}(a, b \mid q) - (1 - q^{n + 1}) a b
S_n^{(2)}(a, b \mid q)$. -/
theorem symQPoly_two_recurrence {R : Type*} [CommRing R] (q a b : R) (n : ℕ) :
    symQPoly q ![a, b] (n + 2) =
      (a + b) * symQPoly q ![a, b] (n + 1) -
        (1 - q ^ (n + 1)) * (a * b) * symQPoly q ![a, b] n := by
  have hdiff : symQPoly q ![a, b] (n + 1) - symQPoly q ![a, q * b] (n + 1) =
      (1 - q ^ (n + 1)) * b * symQPoly q ![a, b] n := by
    rw [symQPoly_two_eq q a b (n + 1), symQPoly_two_eq q a (q * b) (n + 1),
      ← Finset.sum_sub_distrib, Finset.sum_range_succ _ (n + 1)]
    simp only [Nat.sub_self, pow_zero, sub_self, add_zero]
    rw [symQPoly_two_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hkn1 : k ≤ n + 1 := Nat.le_succ_of_le hkn
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have habs := one_sub_pow_mul_qBinom q n (n - k)
    rw [QAnalogue.qBinom_sub_self q hkn, ← hsub, QAnalogue.qBinom_sub_self q hkn1] at habs
    calc
      QAnalogue.qBinom q (n + 1) k * a ^ k * b ^ (n + 1 - k) -
          QAnalogue.qBinom q (n + 1) k * a ^ k * (q * b) ^ (n + 1 - k)
          = ((1 - q ^ (n + 1 - k)) * QAnalogue.qBinom q (n + 1) k) * a ^ k *
              b ^ (n + 1 - k) := by rw [mul_pow]; ring
      _ = (1 - q ^ (n + 1)) * b * (QAnalogue.qBinom q n k * a ^ k * b ^ (n - k)) := by
            rw [← habs, hsub, pow_succ b (n - k)]; ring
  have hstep := symQPoly_two_step q a b (n + 1)
  linear_combination hstep - a * hdiff

private lemma symQPoly_cast {R : Type*} [CommRing R] (q : R) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (v : Fin k₂ → R) (n : ℕ) :
    symQPoly q (v ∘ Fin.cast h) n = symQPoly q v n := by
  subst h; rfl

/-- Concatenation convolution identity for symmetric $q$-polynomials in any commutative ring `R`:
$S_n^{(j + l)}(a \mathbin{+\!\!+} b \mid q) = \sum_{m = 0}^n \binom{n}{m}_q S_m^{(j)}(a \mid q)
S_{n - m}^{(l)}(b \mid q)$. -/
theorem symQPoly_append {R : Type*} [CommRing R] (q : R) {j l : ℕ} (a : Fin j → R) (b : Fin l → R)
    (n : ℕ) :
    symQPoly q (Fin.append a b) n =
      ∑ m ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n m * symQPoly q a m * symQPoly q b (n - m) := by
  induction l generalizing n with
  | zero =>
    have happ : Fin.append a b = a := funext fun i ↦ Fin.append_left a b i
    rw [happ, Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      have hlt : m < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hmn
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      simp [hd]
    · simp
  | succ l ih =>
    let e : Fin ((j + l) + 1) → Fin (j + (l + 1)) := Fin.cast (Nat.add_assoc j l 1)
    have hinit : Fin.init ((Fin.append a b) ∘ e) = Fin.append a (Fin.init b) := by
      funext i
      rcases lt_or_ge i.1 j with hij | hij
      · have h1 : ((Fin.append a b) ∘ e) i.castSucc =
            Fin.append a b (Fin.castAdd (l + 1) ⟨i.1, hij⟩) := by
          dsimp only [Function.comp_apply, e]; congr 1
        have h2 : Fin.append a (Fin.init b) i =
            Fin.append a (Fin.init b) (Fin.castAdd l ⟨i.1, hij⟩) := by
          congr 1
        change ((Fin.append a b) ∘ e) i.castSucc = Fin.append a (Fin.init b) i
        rw [h1, h2, Fin.append_left, Fin.append_left]
      · let r : Fin l := ⟨i.1 - j, by omega⟩
        have hi1 : e i.castSucc = Fin.natAdd j r.castSucc := by ext; simp [e, r]; omega
        have hi2 : i = Fin.natAdd j r := by ext; simp [r]; omega
        change Fin.append a b (e i.castSucc) = Fin.append a (Fin.init b) i
        rw [hi1, hi2, Fin.append_right, Fin.append_right]; rfl
    have hlast : ((Fin.append a b) ∘ e) (Fin.last (j + l)) = b (Fin.last l) := by
      have hl : e (Fin.last (j + l)) = Fin.natAdd j (Fin.last l) := by ext; simp [e]
      change Fin.append a b (e (Fin.last (j + l))) = b (Fin.last l)
      rw [hl, Fin.append_right]
    rw [← symQPoly_cast q (Nat.add_assoc j l 1) (Fin.append a b) n, symQPoly_succ_vars, hinit,
      hlast]
    have hexp :
        (∑ r ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n r * symQPoly q (Fin.append a (Fin.init b)) r *
              b (Fin.last l) ^ (n - r)) =
          ∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (r + 1),
            QAnalogue.qBinom q n r * QAnalogue.qBinom q r m * symQPoly q a m *
              symQPoly q (Fin.init b) (r - m) * b (Fin.last l) ^ (n - r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih (Fin.init b) r, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, sum_range_triangular_swap]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [symQPoly_succ_vars, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hms : m + s ≤ n := by have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hm; omega
    rw [qBinom_mul_qBinom q (Nat.le_add_right m s) hms, Nat.add_sub_cancel_left,
      show n - (m + s) = n - m - s by omega]
    ring

/-- Variable-splitting convolution identity for symmetric $q$-polynomials in any commutative ring
`R`: for $j \le k$,
$S_n^{(k)}(a \mid q) = \sum_{m = 0}^n \binom{n}{m}_q S_m^{(j)}(a_0, \ldots, a_{j-1} \mid q)
S_{n - m}^{(k - j)}(a_j, \ldots, a_{k-1} \mid q)$. -/
theorem symQPoly_split {R : Type*} [CommRing R] (q : R) {k : ℕ} (a : Fin k → R) {j : ℕ}
    (hj : j ≤ k) (n : ℕ) :
    symQPoly q a n =
      ∑ m ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n m *
          symQPoly q (fun i : Fin j ↦ a (Fin.castLE hj i)) m *
          symQPoly q (fun i : Fin (k - j) ↦ a ⟨j + i.1, by omega⟩) (n - m) := by
  let a₁ : Fin j → R := fun i ↦ a (Fin.castLE hj i)
  let a₂ : Fin (k - j) → R := fun i ↦ a ⟨j + i.1, by omega⟩
  have hcast : Fin.append a₁ a₂ = a ∘ Fin.cast (Nat.add_sub_of_le hj) := by
    funext i
    rcases lt_or_ge i.1 j with hij | hij
    · have hi : i = Fin.castAdd (k - j) ⟨i.1, hij⟩ := by ext; rfl
      rw [hi, Fin.append_left]; rfl
    · let r : Fin (k - j) := ⟨i.1 - j, by omega⟩
      have hi : i = Fin.natAdd j r := by ext; simp [r]; omega
      rw [hi, Fin.append_right]
      dsimp only [a₂, Function.comp_apply]
      apply congrArg a
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, r, Nat.add_sub_of_le hij]
  rw [← symQPoly_cast q (Nat.add_sub_of_le hj) a n, ← hcast, symQPoly_append]

private lemma symQPoly_comp_perm_fix_last {R : Type*} [CommRing R] (q : R) {k : ℕ}
    (ih : ∀ (v : Fin k → R) (τ : Equiv.Perm (Fin k)) (m : ℕ), symQPoly q (v ∘ τ) m = symQPoly q v m)
    (a : Fin (k + 1) → R) {π : Equiv.Perm (Fin (k + 1))} (hπ : π (Fin.last k) = Fin.last k)
    (n : ℕ) :
    symQPoly q (a ∘ π) n = symQPoly q a n := by
  have hπsymm : π.symm (Fin.last k) = Fin.last k := (π.symm_apply_eq).mpr hπ.symm
  let π' : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ (π i.castSucc).castPred
        (fun h ↦ Fin.castSucc_ne_last i (π.injective (h.trans hπ.symm)))
      invFun := fun i ↦ (π.symm i.castSucc).castPred
        (fun h ↦ Fin.castSucc_ne_last i (π.symm.injective (h.trans hπsymm.symm)))
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp }
  have hinit : Fin.init (a ∘ π) = Fin.init a ∘ π' := by funext i; simp [Fin.init_def, π']
  rw [symQPoly_succ_vars, symQPoly_succ_vars, hinit]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ih (Fin.init a) π' m, Function.comp_apply, hπ]

private lemma symQPoly_swap_last_two {R : Type*} [CommRing R] (q : R) {k : ℕ}
    (a : Fin (k + 2) → R) (n : ℕ) :
    symQPoly q (a ∘ Equiv.swap (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))) n =
      symQPoly q a n := by
  let s := Equiv.swap (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))
  have hk : k ≤ k + 2 := by omega
  rw [symQPoly_split q (a ∘ s) hk n, symQPoly_split q a hk n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hleft : (fun i : Fin k ↦ (a ∘ s) (Fin.castLE hk i)) =
      fun i : Fin k ↦ a (Fin.castLE hk i) := by
    funext i; dsimp only [Function.comp_apply, s]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  have hright1 : (fun i : Fin ((k + 2) - k) ↦ (a ∘ s) ⟨k + i.1, by omega⟩) =
      (![a (Fin.last (k + 1)), a (Fin.castSucc (Fin.last k))] ∘
        Fin.cast (show (k + 2) - k = 2 by omega)) := by
    funext ⟨i, hi⟩
    have hi2 : i < 2 := by omega
    interval_cases i
    · dsimp only [Function.comp_apply, s]
      have h0 : (⟨k + 0, by omega⟩ : Fin (k + 2)) = Fin.castSucc (Fin.last k) := by ext; simp
      rw [h0, Equiv.swap_apply_left]; rfl
    · dsimp only [Function.comp_apply, s]
      have h1 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
      rw [h1, Equiv.swap_apply_right]; rfl
  have hright2 : (fun i : Fin ((k + 2) - k) ↦ a ⟨k + i.1, by omega⟩) =
      (![a (Fin.castSucc (Fin.last k)), a (Fin.last (k + 1))] ∘
        Fin.cast (show (k + 2) - k = 2 by omega)) := by
    funext ⟨i, hi⟩
    have hi2 : i < 2 := by omega
    interval_cases i
    · have h0 : (⟨k + 0, by omega⟩ : Fin (k + 2)) = Fin.castSucc (Fin.last k) := by ext; simp
      change a ⟨k + 0, _⟩ = _; rw [h0]; rfl
    · have h1 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
      change a ⟨k + 1, _⟩ = _; rw [h1]; rfl
  rw [hleft, hright1, hright2, symQPoly_cast, symQPoly_cast, symQPoly_two_comm]

/-- Full permutation symmetry $S_n^{(k)}(a \circ \sigma \mid q) = S_n^{(k)}(a \mid q)$ for every
permutation $\sigma \in \mathfrak{S}_k$ in any commutative ring `R`. -/
theorem symQPoly_comp_perm {R : Type*} [CommRing R] (q : R) {k : ℕ} (a : Fin k → R)
    (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    symQPoly q (a ∘ σ) n = symQPoly q a n := by
  induction k generalizing n with
  | zero => rw [Subsingleton.elim (a ∘ σ) a]
  | succ k ih =>
    cases k with
    | zero =>
      have h : a ∘ σ = a := by
        funext i
        change a (σ i) = a i
        rw [Fin.eq_zero (σ i), Fin.eq_zero i]
      rw [h]
    | succ k' =>
      by_cases hlast : σ (Fin.last (k' + 1)) = Fin.last (k' + 1)
      · exact symQPoly_comp_perm_fix_last q ih a hlast n
      · let p := σ (Fin.last (k' + 1))
        let u := Fin.castSucc (Fin.last k')
        let v := Fin.last (k' + 1)
        let τ₁ := Equiv.swap p u
        let s := Equiv.swap u v
        let τ₂ := s * τ₁ * σ
        have hτ₁ : τ₁ v = v := Equiv.swap_apply_of_ne_of_ne (Ne.symm hlast)
          (Ne.symm (Fin.castSucc_ne_last _))
        have hτ₂ : τ₂ v = v := by
          change s (τ₁ (σ v)) = v; dsimp only [p, τ₁, s]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
        have hdecomp : a ∘ σ = ((a ∘ τ₁) ∘ s) ∘ τ₂ := by
          funext x; change a (σ x) = a (τ₁ (s (s (τ₁ (σ x))))); simp [τ₁, s]
        rw [hdecomp, symQPoly_comp_perm_fix_last q ih _ hτ₂ n, symQPoly_swap_last_two q _ n,
          symQPoly_comp_perm_fix_last q ih a hτ₁ n]

private lemma symQPoly_succ_cauchy_term {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} (a : Fin (k + 1) → 𝕜) (t : 𝕜) (n : ℕ) :
    t ^ n / TauCeti.qPochhammer q q n * symQPoly q a n =
      ∑ m ∈ Finset.range (n + 1),
        (t ^ m / TauCeti.qPochhammer q q m * symQPoly q (Fin.init a) m) *
          ((a (Fin.last k) * t) ^ (n - m) / TauCeti.qPochhammer q q (n - m)) := by
  rw [symQPoly_succ_vars, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqnm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - m)
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmn, mul_pow]
  calc
    t ^ n / TauCeti.qPochhammer q q n *
        (TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (n - m)) *
          symQPoly q (Fin.init a) m * a (Fin.last k) ^ (n - m))
        = (t ^ m * t ^ (n - m)) /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (n - m)) *
            symQPoly q (Fin.init a) m * a (Fin.last k) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]; field_simp [hqm, hqnm, hqn]
    _ = (t ^ m / TauCeti.qPochhammer q q m * symQPoly q (Fin.init a) m) *
          (a (Fin.last k) ^ (n - m) * t ^ (n - m) / TauCeti.qPochhammer q q (n - m)) := by
          field_simp [hqm, hqnm]

/-- Absolute summability of the generating series $\sum_{n = 0}^\infty \frac{t^n}{(q; q)_n}
S_n^{(k)}(a \mid q)$ in a complete normed field `𝕜` when $\lVert q \rVert < 1$ and
$\lVert a_i t \rVert < 1$ for all $i$. -/
theorem summable_norm_symQPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜}
    (hq : ‖q‖ < 1) {k : ℕ} {a : Fin k → 𝕜} (hat : ∀ i : Fin k, ‖a i * t‖ < 1) :
    Summable fun n : ℕ ↦ ‖t ^ n / TauCeti.qPochhammer q q n * symQPoly q a n‖ := by
  induction k with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0; simp
  | succ k ih =>
    have hf := ih fun i ↦ hat i.castSucc
    have hg : Summable fun s : ℕ ↦ ‖(a (Fin.last k) * t) ^ s / TauCeti.qPochhammer q q s‖ :=
      (QCalculus.summable_norm_qBinomial_term 0 hq (hat (Fin.last k))).congr fun s ↦ by
        rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
    exact (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n ↦
      congrArg norm (symQPoly_succ_cauchy_term hq a t n).symm

/-- Generating series (`HasSum` form) for symmetric $q$-polynomials in a complete normed field `𝕜`:
when $\lVert q \rVert < 1$ and $\lVert a_i t \rVert < 1$ for all $i$,
$\sum_{n = 0}^\infty \frac{t^n}{(q; q)_n} S_n^{(k)}(a \mid q) =
\frac{1}{\prod_{i = 0}^{k - 1} (a_i t; q)_\infty}$. -/
theorem hasSum_symQPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} {a : Fin k → 𝕜} (hat : ∀ i : Fin k, ‖a i * t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n * symQPoly q a n)
      (1 / ∏ i : Fin k, TauCeti.qPochhammerInf (a i * t) q) := by
  induction k with
  | zero =>
    have h0 := hasSum_single (f := fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n * symQPoly q a n)
      0 fun n hn ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp
    simpa using h0
  | succ k ih =>
    have hf_norm := summable_norm_symQPoly hq (a := Fin.init a) fun i ↦ hat i.castSucc
    have hg_norm : Summable fun s : ℕ ↦ ‖(a (Fin.last k) * t) ^ s / TauCeti.qPochhammer q q s‖ :=
      (QCalculus.summable_norm_qBinomial_term 0 hq (hat (Fin.last k))).congr fun s ↦ by
        rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    have htsum1 := (ih (a := Fin.init a) fun i ↦ hat i.castSucc).tsum_eq
    have hprod : (∏ i : Fin k, TauCeti.qPochhammerInf (Fin.init a i * t) q) *
        TauCeti.qPochhammerInf (a (Fin.last k) * t) q =
        ∏ i : Fin (k + 1), TauCeti.qPochhammerInf (a i * t) q := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [htsum1, QCalculus.tsum_inv_qPochhammer_mul_pow hq (hat (Fin.last k)), div_mul_div_comm,
      one_mul, hprod] at hcauchy
    exact hcauchy.congr_fun fun n ↦ symQPoly_succ_cauchy_term hq a t n

/-- Generating series (`tsum` form) for symmetric $q$-polynomials in a complete normed field `𝕜`
when $\lVert q \rVert < 1$ and $\lVert a_i t \rVert < 1$ for all $i$. -/
theorem tsum_symQPoly {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q t : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} {a : Fin k → 𝕜} (hat : ∀ i : Fin k, ‖a i * t‖ < 1) :
    (∑' n : ℕ, t ^ n / TauCeti.qPochhammer q q n * symQPoly q a n) =
      1 / ∏ i : Fin k, TauCeti.qPochhammerInf (a i * t) q :=
  (hasSum_symQPoly hq hat).tsum_eq

/-- Counterexample showing that $|q| < 1$ and $|t| < 1$ alone do not suffice for convergence of the
symmetric $q$-polynomial generating series when $|a_0 t| \ge 1$: at $k = 1$, $q = 0$, $t = 1/2$,
and $a_0 = 4$, the $n$-th summand equals $2^n$ and the series diverges. -/
theorem not_hasSum_symQPoly_counterexample :
    |(0 : ℝ)| < 1 ∧ |(1 / 2 : ℝ)| < 1 ∧
      ¬ Summable (fun n : ℕ ↦
          (1 / 2 : ℝ) ^ n / TauCeti.qPochhammer 0 0 n * symQPoly 0 ![(4 : ℝ)] n) ∧
      ¬ HasSum (fun n : ℕ ↦
          (1 / 2 : ℝ) ^ n / TauCeti.qPochhammer 0 0 n * symQPoly 0 ![(4 : ℝ)] n)
          (1 / ∏ i : Fin 1, TauCeti.qPochhammerInf ((![(4 : ℝ)] i) * (1 / 2)) 0) := by
  have hns : ¬ Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) ^ n / TauCeti.qPochhammer 0 0 n * symQPoly 0 ![(4 : ℝ)] n) := fun hs ↦ by
    have h2 : Summable (fun n : ℕ ↦ (2 : ℝ) ^ n) := hs.congr fun n ↦ by
      rw [TauCeti.qPochhammer_zero_left, div_one, symQPoly_one_var, Matrix.cons_val_zero, ← mul_pow]
      norm_num
    have hle : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto' h2.tendsto_atTop_zero fun n ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  exact ⟨by norm_num, by norm_num, hns, fun hh ↦ hns hh.summable⟩

/-- Classical $q = 1$ exponential generating series (`HasSum` form) over $\mathbb{R}$:
$\sum_{n = 0}^\infty \frac{t^n}{n!} S_n^{(k)}(a \mid 1) = \exp\left(t \sum_{i = 0}^{k - 1}
a_i\right)$. -/
theorem hasSum_symQPoly_one_left_real {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * symQPoly 1 a n)
      (Real.exp (t * ∑ i : Fin k, a i)) := by
  refine (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp
    (t * ∑ i : Fin k, a i)).congr_fun fun n ↦ ?_
  rw [symQPoly_one_left, mul_pow]; ring

/-- Classical $q = 1$ exponential generating series (`tsum` form) over $\mathbb{R}$. -/
theorem tsum_symQPoly_one_left_real {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * symQPoly 1 a n) = Real.exp (t * ∑ i : Fin k, a i) :=
  (hasSum_symQPoly_one_left_real a t).tsum_eq

/-- Classical $q = 1$ exponential generating series (`HasSum` form) over $\mathbb{C}$. -/
theorem hasSum_symQPoly_one_left_complex {k : ℕ} (a : Fin k → ℂ) (t : ℂ) :
    HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℂ) * symQPoly 1 a n)
      (Complex.exp (t * ∑ i : Fin k, a i)) := by
  refine (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp
    (t * ∑ i : Fin k, a i)).congr_fun fun n ↦ ?_
  rw [symQPoly_one_left, mul_pow]; ring

/-- Classical $q = 1$ exponential generating series (`tsum` form) over $\mathbb{C}$. -/
theorem tsum_symQPoly_one_left_complex {k : ℕ} (a : Fin k → ℂ) (t : ℂ) :
    (∑' n : ℕ, t ^ n / (n.factorial : ℂ) * symQPoly 1 a n) = Complex.exp (t * ∑ i : Fin k, a i) :=
  (hasSum_symQPoly_one_left_complex a t).tsum_eq

/-- Nonnegativity $0 \le S_n^{(k)}(1, \ldots, 1 \mid q)$ for real $|q| < 1$ and all $k, n \in
\mathbb{N}$. -/
theorem symQPoly_ones_nonneg_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (k n : ℕ) :
    0 ≤ symQPoly q (fun _ : Fin k ↦ (1 : ℝ)) n := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    rw [symQPoly_succ_vars]
    refine Finset.sum_nonneg fun m _ ↦ ?_
    have hinit : Fin.init (fun _ : Fin (k + 1) ↦ (1 : ℝ)) = fun _ : Fin k ↦ (1 : ℝ) := rfl
    rw [hinit, one_pow, mul_one]
    exact mul_nonneg (qBinom_nonneg_of_abs_lt_one hq n m) (ih m)

/-- Strict positivity $0 < S_n^{(k)}(1, \ldots, 1 \mid q)$ for real $|q| < 1$, $0 < k$, and all
$n \in \mathbb{N}$. -/
theorem symQPoly_ones_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    0 < symQPoly q (fun _ : Fin k ↦ (1 : ℝ)) n := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k' generalizing n with
  | zero => simp
  | succ k' ih =>
    rw [symQPoly_succ_vars]
    refine Finset.sum_pos (fun m hm ↦ ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hinit :
        Fin.init (fun _ : Fin (k' + 2) ↦ (1 : ℝ)) = fun _ : Fin (k' + 1) ↦ (1 : ℝ) := rfl
    rw [hinit, one_pow, mul_one]
    exact mul_pos (qBinom_pos_of_abs_lt_one hq hmn) (ih m)

private lemma norm_symQPoly_le_of_le {q : ℝ} (hq : |q| < 1) {k : ℕ} (a : Fin k → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i : Fin k, ‖a i‖ ≤ B) (n : ℕ) :
    ‖symQPoly (q : ℂ) a n‖ ≤ B ^ n * symQPoly q (fun _ : Fin k ↦ 1) n := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    rw [symQPoly_succ_vars, symQPoly_succ_vars, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmap : QAnalogue.qBinom (q : ℂ) n m = ((QAnalogue.qBinom q n m : ℝ) : ℂ) :=
      (QAnalogue.map_qBinom Complex.ofRealHom q n m).symm
    have hqnn : 0 ≤ QAnalogue.qBinom q n m := qBinom_nonneg_of_abs_lt_one hq n m
    have hinit_one : Fin.init (fun _ : Fin (k + 1) ↦ (1 : ℝ)) = fun _ : Fin k ↦ 1 := rfl
    have hih := ih (Fin.init a) (fun i ↦ hB i.castSucc) m
    have hlast : ‖a (Fin.last k)‖ ^ (n - m) ≤ B ^ (n - m) :=
      pow_le_pow_left₀ (norm_nonneg _) (hB (Fin.last k)) (n - m)
    rw [norm_mul, norm_mul, hmap, Complex.norm_real, Real.norm_of_nonneg hqnn, norm_pow, hinit_one,
      one_pow, mul_one]
    calc
      QAnalogue.qBinom q n m * ‖symQPoly (q : ℂ) (Fin.init a) m‖ * ‖a (Fin.last k)‖ ^ (n - m)
          ≤ QAnalogue.qBinom q n m * (B ^ m * symQPoly q (fun _ : Fin k ↦ 1) m) * B ^ (n - m) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hih hqnn) hlast (by positivity) ?_
            exact mul_nonneg hqnn (mul_nonneg (pow_nonneg hB0 m)
              (symQPoly_ones_nonneg_of_abs_lt_one hq k m))
      _ = (B ^ m * B ^ (n - m)) * (QAnalogue.qBinom q n m * symQPoly q (fun _ : Fin k ↦ 1) m) := by
            ring
      _ = B ^ n * (QAnalogue.qBinom q n m * symQPoly q (fun _ : Fin k ↦ 1) m) := by
            rw [← pow_add, Nat.add_sub_of_le hmn]

/-- Complex supremum bound $\lVert S_n^{(k)}(a \mid q) \rVert \le \left(\sup_i \lVert a_i
\rVert\right)^n S_n^{(k)}(1, \ldots, 1 \mid q)$ for real $|q| < 1$ and $a : \mathrm{Fin}\,k \to
\mathbb{C}$. -/
theorem norm_symQPoly_le {q : ℝ} (hq : |q| < 1) {k : ℕ} (a : Fin k → ℂ) (n : ℕ) :
    ‖symQPoly (q : ℂ) a n‖ ≤
      ((Finset.univ.sup (fun i : Fin k ↦ ‖a i‖₊) : NNReal) : ℝ) ^ n *
        symQPoly q (fun _ : Fin k ↦ 1) n :=
  norm_symQPoly_le_of_le hq a (NNReal.coe_nonneg _)
    (fun i ↦ by exact_mod_cast Finset.le_sup (f := fun j : Fin k ↦ ‖a j‖₊) (Finset.mem_univ i)) n

/-- Real supremum bound $|S_n^{(k)}(a \mid q)| \le \left(\sup'_i |a_i|\right)^n
S_n^{(k)}(1, \ldots, 1 \mid q)$ for real $|q| < 1$ and nonempty variable index set. -/
theorem abs_symQPoly_le_sup' {q : ℝ} (hq : |q| < 1) {k : ℕ}
    (hk : (Finset.univ : Finset (Fin k)).Nonempty) (a : Fin k → ℝ) (n : ℕ) :
    |symQPoly q a n| ≤
      (Finset.univ.sup' hk fun i : Fin k ↦ |a i|) ^ n *
        symQPoly q (fun _ : Fin k ↦ 1) n := by
  have hi₀ := hk.choose_spec
  have hB0 : 0 ≤ Finset.univ.sup' hk (fun i : Fin k ↦ |a i|) :=
    (abs_nonneg (a hk.choose)).trans (Finset.le_sup' (fun i : Fin k ↦ |a i|) hi₀)
  have h := norm_symQPoly_le_of_le hq (fun i ↦ (a i : ℂ)) hB0
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Finset.le_sup' (fun j : Fin k ↦ |a j|) (Finset.mem_univ i)) n
  have hmap : ((symQPoly q a n : ℝ) : ℂ) = symQPoly (q : ℂ) (fun i ↦ (a i : ℂ)) n :=
    map_symQPoly Complex.ofRealHom q a n
  rwa [← hmap, Complex.norm_real, Real.norm_eq_abs] at h

end SymmetricQPolynomials


end Papers.arxiv_1112_4830
