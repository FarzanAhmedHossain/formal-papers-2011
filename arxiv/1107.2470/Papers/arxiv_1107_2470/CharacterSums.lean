module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Liu, Quan-Hui Yang, "An identity on
   the $2m$-th power mean value of the generalized Gauss sums", arXiv:1107.2470 (v1),
   https://arxiv.org/abs/1107.2470. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Legendre Character Sums over Fixed-Sum Residue Tuples

This module formalizes the character sum $T_p(n, k, a)$ and the counting and quadratic character
sum evaluations needed in the computation of $2m$-th power moments of generalized quadratic Gauss
sums modulo prime powers, following Feng Liu and Quan-Hui Yang (`arXiv:1107.2470v1`).

For an odd prime $p$, natural numbers $n, k$, and an integer $a$, we define
$$T_p(n, k, a) = \sum_{\substack{1 \le x_1, \dots, x_n \le p - 1 \\
x_1 + \dots + x_n \equiv a \pmod p}} \left(\frac{\prod_{i < k} x_i}{p}\right)$$
and prove exact closed-form evaluations for the underlying fixed-sum tuple count ($k = 0$), the
quadratic Legendre polynomial sum $\sum_{x=1}^{p-1} \left(\frac{x^2 + a x}{p}\right)$, the
full-product cases $T_p(n, n, 0)$ and $T_p(n, n, a)$ with $\gcd(a, p) = 1$, and the general
formula for $T_p(n, k, a)$ when $1 \le k \le n$.

## Main declarations

* `Papers.arxiv_1107_2470.tpSum`: the Legendre character sum $T_p(n, k, a)$ over nonzero
  residues modulo $p$ summing to $a \pmod p$.
* `Papers.arxiv_1107_2470.tpSum_def`, `Papers.arxiv_1107_2470.tpSum_eq_castLE`,
  `Papers.arxiv_1107_2470.tpSum_congr_modEq`,
  `Papers.arxiv_1107_2470.tpSum_eq_sum_units`,
  `Papers.arxiv_1107_2470.tpSum_eq_sum_zmod`,
  `Papers.arxiv_1107_2470.tpSum_self_eq_sum_zmod`: unfolding, congruence, and `ZMod p` /
  `(ZMod p)ˣ` summation bridges for `tpSum`.
* `Papers.arxiv_1107_2470.dvd_sub_one_pow_sub_neg_one_pow`,
  `Papers.arxiv_1107_2470.dvd_sub_one_pow_add_mul_neg_one_pow`,
  `Papers.arxiv_1107_2470.sum_one_modEq_eq`,
  `Papers.arxiv_1107_2470.tpSum_zero_right`: exact count of $n$-tuples in $\{1, \dots, p-1\}^n$
  with sum congruent to $a \pmod p$ and divisibility of the numerators by $p$.
* `Papers.arxiv_1107_2470.sum_legendreSym_sq_add_mul`: evaluation of
  $\sum_{x=1}^{p-1} \left(\frac{x^2 + a x}{p}\right)$.
* `Papers.arxiv_1107_2470.tpSum_self_zero`: closed-form formula for $T_p(n, n, 0)$.
* `Papers.arxiv_1107_2470.tpSum_self_of_coprime`: closed-form formula for $T_p(n, n, a)$ when
  $\gcd(a, p) = 1$.
* `Papers.arxiv_1107_2470.tpSum_eq`: closed-form formula for $T_p(n, k, a)$ for $1 \le k \le n$.

## Source correspondence (`main.tex`, `arXiv:1107.2470v1`)

* Section 2, definition of $T_p(n, k, a)$: `Papers.arxiv_1107_2470.tpSum`.
* Section 2, Lemma 1: `Papers.arxiv_1107_2470.sum_legendreSym_sq_add_mul`.
* Section 2, Lemma 2: `Papers.arxiv_1107_2470.tpSum_self_zero`.
* Section 2, Lemma 3: `Papers.arxiv_1107_2470.tpSum_self_of_coprime`.
* Section 2, Lemma 4 (eq. (1)): `Papers.arxiv_1107_2470.tpSum_eq`.
* Section 2, Lemma 6: `Papers.arxiv_1107_2470.sum_one_modEq_eq`,
  `Papers.arxiv_1107_2470.tpSum_zero_right`.
-/

public section

namespace Papers.arxiv_1107_2470

open Finset

section DefinitionAndBridges

/-- The Legendre character sum $T_p(n, k, a)$ over tuples $x \in \{1, \dots, p - 1\}^n$ whose
coordinates sum to $a \pmod p$, summing the Legendre symbol
$\left(\frac{\prod_{i < k} x_i}{p}\right)$. -/
@[expose] def tpSum (p : ℕ) [Fact p.Prime] (n k : ℕ) (a : ℤ) : ℤ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)),
    if (∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p] then
      legendreSym p (∏ i : Fin n, if (i : ℕ) < k then (x i : ℤ) else 1)
    else 0

/-- Unfolding formula for `tpSum`. -/
theorem tpSum_def (p : ℕ) [Fact p.Prime] (n k : ℕ) (a : ℤ) :
    tpSum p n k a =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)),
        if (∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p] then
          legendreSym p (∏ i : Fin n, if (i : ℕ) < k then (x i : ℤ) else 1)
        else 0 :=
  rfl

/-- For `k ≤ n`, the partial product in `tpSum p n k a` restricts to `Fin k` via `Fin.castLE`. -/
theorem tpSum_eq_castLE {p : ℕ} [Fact p.Prime] {n k : ℕ} (hkn : k ≤ n) (a : ℤ) :
    tpSum p n k a =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)),
        if (∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p] then
          legendreSym p (∏ i : Fin k, (x (Fin.castLE hkn i) : ℤ))
        else 0 := by
  rw [tpSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hprod : (∏ i : Fin n, if (i : ℕ) < k then (x i : ℤ) else 1) =
      ∏ i : Fin k, (x (Fin.castLE hkn i) : ℤ) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    symm
    refine Finset.prod_bij (fun i _ ↦ Fin.castLE hkn i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      simp [Fin.is_lt]
    · intro i _ j _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hprod]

private lemma ringChar_zmod_ne_two {p : ℕ} (hp_odd : Odd p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  rintro rfl
  obtain ⟨k, hk⟩ := hp_odd
  omega

private lemma neZero_of_prime (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

private lemma val_mem_Icc_of_ne_zero {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z ≠ 0) :
    z.val ∈ Finset.Icc 1 (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := neZero_of_prime p
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
  have hlt : z.val < p := ZMod.val_lt z
  simp only [Finset.mem_Icc]
  omega

private lemma natCast_zmod_ne_zero_of_mem_Icc {p : ℕ} [Fact p.Prime] {x : ℕ}
    (hx : x ∈ Finset.Icc 1 (p - 1)) : (x : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  simp only [Finset.mem_Icc] at hx
  have hlt : x < p := by omega
  intro h
  have hval : (x : ZMod p).val = 0 := by rw [h, ZMod.val_zero]
  rw [ZMod.val_natCast_of_lt hlt] at hval
  omega

private lemma sum_Icc_eq_sum_units {M : Type*} [AddCommMonoid M] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)), f x =
      ∑ u : Fin n → (ZMod p)ˣ, f (fun i ↦ (u i : ZMod p).val) := by
  symm
  refine Finset.sum_bij (fun u _ i ↦ (u i : ZMod p).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _
    exact Fintype.mem_piFinset.mpr fun i ↦ val_mem_Icc_of_ne_zero (Units.ne_zero (u i))
  · intro u _ v _ huv
    ext i
    exact ZMod.val_injective p (congrFun huv i)
  · intro x hx
    have hmem : ∀ i, x i ∈ Finset.Icc 1 (p - 1) := Fintype.mem_piFinset.mp hx
    refine ⟨fun i ↦ Units.mk0 (x i : ZMod p) (natCast_zmod_ne_zero_of_mem_Icc (hmem i)),
      Finset.mem_univ _, ?_⟩
    ext i
    have hp : p.Prime := Fact.out
    have hx_i := hmem i
    simp only [Finset.mem_Icc] at hx_i
    have hlt : x i < p := by have := hp.pos; omega
    simp only [Units.val_mk0, ZMod.val_natCast_of_lt hlt]

private lemma sum_Icc_one_eq_sum_erase_zero {M : Type*} [AddCommMonoid M] (p : ℕ) [Fact p.Prime]
    (f : ZMod p → M) :
    ∑ x ∈ Finset.Icc 1 (p - 1), f (x : ZMod p) =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, f y := by
  refine Finset.sum_bij (fun x _ ↦ (x : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    exact Finset.mem_erase.mpr ⟨natCast_zmod_ne_zero_of_mem_Icc hx, Finset.mem_univ _⟩
  · intro x hx y hy hxy
    have hp : p.Prime := Fact.out
    have hp_pos : 0 < p := hp.pos
    simp only [Finset.mem_Icc] at hx hy
    have h1 : x < p := by omega
    have h2 : y < p := by omega
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    exact ⟨y.val, val_mem_Icc_of_ne_zero hy0, ZMod.natCast_zmod_val y⟩

/-- Congruence invariance of `tpSum p n k a` in `a` modulo `p`. -/
theorem tpSum_congr_modEq {p : ℕ} [Fact p.Prime] (n k : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD p]) :
    tpSum p n k a = tpSum p n k b := by
  rw [tpSum_def, tpSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hequiv : ((∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p]) ↔
      ((∑ i : Fin n, (x i : ℤ)) ≡ b [ZMOD p]) :=
    ⟨fun h ↦ h.trans hab, fun h ↦ h.trans hab.symm⟩
  simp only [hequiv]

/-- Bridge expressing `tpSum p n k a` as a sum over unit tuples `Fin n → (ZMod p)ˣ`. -/
theorem tpSum_eq_sum_units {p : ℕ} [Fact p.Prime] (n k : ℕ) (a : ℤ) :
    tpSum p n k a =
      ∑ u : Fin n → (ZMod p)ˣ,
        if (∑ i : Fin n, (u i : ZMod p)) = (a : ZMod p) then
          quadraticChar (ZMod p) (∏ i : Fin n, if (i : ℕ) < k then (u i : ZMod p) else 1)
        else 0 := by
  rw [tpSum_def, sum_Icc_eq_sum_units]
  refine sum_congr rfl fun u _ ↦ ?_
  have hmod : ((∑ i : Fin n, ((u i : ZMod p).val : ℤ)) ≡ a [ZMOD p]) ↔
      (∑ i : Fin n, (u i : ZMod p)) = (a : ZMod p) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hleg : legendreSym p (∏ i : Fin n, if (i : ℕ) < k then ((u i : ZMod p).val : ℤ) else 1) =
      quadraticChar (ZMod p) (∏ i : Fin n, if (i : ℕ) < k then (u i : ZMod p) else 1) := by
    change quadraticChar (ZMod p) _ = _
    congr 1
    push_cast
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp only [hmod, hleg]

/-- Bridge expressing `tpSum p n k a` as a sum over tuples in `(Finset.univ.erase (0 : ZMod p))`. -/
theorem tpSum_eq_sum_zmod {p : ℕ} [Fact p.Prime] (n k : ℕ) (a : ℤ) :
    tpSum p n k a =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (ZMod p)).erase 0),
        if (∑ i : Fin n, y i) = (a : ZMod p) then
          quadraticChar (ZMod p) (∏ i : Fin n, if (i : ℕ) < k then y i else 1)
        else 0 := by
  rw [tpSum_eq_sum_units]
  refine Finset.sum_bij (fun u _ i ↦ (u i : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _
    exact Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_erase.mpr ⟨Units.ne_zero (u i), Finset.mem_univ _⟩
  · intro u _ v _ huv
    ext i
    exact congrFun huv i
  · intro y hy
    have hy0 : ∀ i, y i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hy i)).1
    exact ⟨fun i ↦ Units.mk0 (y i) (hy0 i), Finset.mem_univ _, funext fun i ↦ rfl⟩

/-- When `k = n`, extending `tpSum p n n a` to all tuples `Fin n → ZMod p` leaves the sum
unchanged because any zero coordinate annihilates the quadratic character of the product. -/
theorem tpSum_self_eq_sum_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) (a : ℤ) :
    tpSum p n n a =
      ∑ y : Fin n → ZMod p,
        if (∑ i : Fin n, y i) = (a : ZMod p) then
          quadraticChar (ZMod p) (∏ i : Fin n, y i)
        else 0 := by
  classical
  rw [tpSum_eq_sum_units]
  have hzero : ∀ y : Fin n → ZMod p, ¬ (∀ i, y i ≠ 0) →
      (if (∑ i : Fin n, y i) = (a : ZMod p) then
        quadraticChar (ZMod p) (∏ i : Fin n, y i) else 0) = 0 := by
    intro y hy
    push Not at hy
    rcases hy with ⟨i, hi⟩
    have hprod : (∏ j : Fin n, y j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hprod]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → ZMod p))
      (fun y ↦ ∀ i, y i ≠ 0)]
  have hzero_sum : (∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod p ↦ ¬ ∀ i, y i ≠ 0),
      if (∑ i : Fin n, y i) = (a : ZMod p) then
        quadraticChar (ZMod p) (∏ i : Fin n, y i) else 0) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ hzero y (Finset.mem_filter.mp hy).2
  rw [hzero_sum, add_zero]
  refine Finset.sum_bij (fun y hy i ↦ Units.mk0 (y i) ((Finset.mem_filter.mp hy).2 i))
      ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ h
    ext i
    have hi : (Units.mk0 (y₁ i) ((Finset.mem_filter.mp hy₁).2 i) : ZMod p) =
        (Units.mk0 (y₂ i) ((Finset.mem_filter.mp hy₂).2 i) : ZMod p) :=
      congrArg Units.val (congrFun h i)
    simpa using hi
  · intro u _
    refine ⟨fun i ↦ (u i : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i ↦ Units.ne_zero (u i)⟩, ?_⟩
    ext i
    rfl
  · intro y _
    have hprod : (∏ i : Fin n, if (i : ℕ) < n then y i else 1) = ∏ i : Fin n, y i :=
      prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
    simp only [Units.val_mk0, hprod]

end DefinitionAndBridges

section FixedSumTupleCount

/-- Divisibility of `(p - 1) ^ n - (-1) ^ n` by `p` in `ℤ`. -/
theorem dvd_sub_one_pow_sub_neg_one_pow (p n : ℕ) :
    (p : ℤ) ∣ (p - 1 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  rw [← Int.modEq_zero_iff_dvd]
  have hbase : (p - 1 : ℤ) ≡ -1 [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  simpa using (hbase.pow n).sub_right ((-1 : ℤ) ^ n)

/-- Divisibility of `(p - 1) ^ n + (p - 1) * (-1) ^ n` by `p` in `ℤ`. -/
theorem dvd_sub_one_pow_add_mul_neg_one_pow (p n : ℕ) :
    (p : ℤ) ∣ (p - 1 : ℤ) ^ n + (p - 1 : ℤ) * (-1 : ℤ) ^ n := by
  have h1 := dvd_sub_one_pow_sub_neg_one_pow p n
  have h2 : (p : ℤ) ∣ (p : ℤ) * (-1 : ℤ) ^ n := dvd_mul_right _ _
  have hid : (p - 1 : ℤ) ^ n + (p - 1 : ℤ) * (-1 : ℤ) ^ n =
      ((p - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) + (p : ℤ) * (-1 : ℤ) ^ n := by ring
  rw [hid]
  exact h1.add h2

private def snocPi {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  Fin.snoc f x

@[simp]
private lemma snocPi_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
    snocPi f x (Fin.castSucc i) = f i := by
  simp [snocPi]

@[simp]
private lemma snocPi_last {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) :
    snocPi f x (Fin.last n) = x := by
  simp [snocPi]

private lemma sum_snocPi {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (x : M) :
    (∑ i : Fin (n + 1), snocPi f x i) = (∑ i : Fin n, f i) + x :=
  Fin.sum_snoc x f

private lemma prod_snocPi {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) (x : M) :
    (∏ i : Fin (n + 1), snocPi f x i) = (∏ i : Fin n, f i) * x :=
  Fin.prod_snoc x f

private def snocEquivPi (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := snocPi p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by simp [snocPi]
  right_inv f := by simp [snocPi]

private lemma sum_pi_succ {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n + 1) → α) → M) :
    ∑ f : Fin (n + 1) → α, F f = ∑ f₀ : Fin n → α, ∑ x : α, F (snocPi f₀ x) := by
  rw [← (snocEquivPi α n).sum_comp, Fintype.sum_prod_type]
  rfl

private def unitCount (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p) : ℤ :=
  ∑ u : Fin n → (ZMod p)ˣ, if (∑ i : Fin n, (u i : ZMod p)) = a then (1 : ℤ) else 0

private lemma card_zmod_units_int (p : ℕ) [Fact p.Prime] :
    (Fintype.card (ZMod p)ˣ : ℤ) = (p : ℤ) - 1 := by
  have hp : p.Prime := Fact.out
  rw [ZMod.card_units_eq_totient p, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

private lemma sum_units_eq_target (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (∑ v : (ZMod p)ˣ, if (v : ZMod p) = c then (1 : ℤ) else 0) =
      if c = 0 then 0 else 1 := by
  split_ifs with hc
  · subst hc
    exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Units.ne_zero v)
  · rw [Finset.sum_eq_single (Units.mk0 c hc)]
    · simp
    · intro v _ hv
      refine ite_eq_right_iff.mpr fun h ↦ absurd (Units.ext ?_) hv
      simpa using h
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma unitCount_succ (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p) :
    unitCount p (n + 1) a = (p - 1 : ℤ) ^ n - unitCount p n a := by
  rw [unitCount, sum_pi_succ]
  have hinner (u₀ : Fin n → (ZMod p)ˣ) :
      (∑ v : (ZMod p)ˣ,
        if (∑ i : Fin (n + 1), (snocPi u₀ v i).val) = a then (1 : ℤ) else 0) =
        1 - if (∑ i : Fin n, (u₀ i : ZMod p)) = a then (1 : ℤ) else 0 := by
    have hsum (v : (ZMod p)ˣ) :
        (∑ i : Fin (n + 1), (snocPi u₀ v i).val) = a ↔
          (v : ZMod p) = a - ∑ i : Fin n, (u₀ i : ZMod p) := by
      rw [Fin.sum_univ_castSucc]
      simp only [snocPi_castSucc, snocPi_last]
      exact eq_sub_iff_add_eq'.symm
    simp_rw [hsum, sum_units_eq_target, sub_eq_zero, eq_comm (a := a)]
    split_ifs <;> norm_num
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    card_zmod_units_int]
  rfl

private lemma mul_unitCount_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod p) :
    (p : ℤ) * unitCount p n a =
      if a = 0 then (p - 1 : ℤ) ^ n + (p - 1 : ℤ) * (-1 : ℤ) ^ n
      else (p - 1 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    have h0 : unitCount p 0 a = if a = 0 then 1 else 0 := by
      rw [unitCount]
      have heq : (∑ u : Fin 0 → (ZMod p)ˣ, if (0 : ZMod p) = a then (1 : ℤ) else 0) =
          if a = 0 then 1 else 0 := by
        simp [eq_comm]
      simpa using heq
    rw [h0]
    split_ifs <;> ring
  | succ n ih =>
    rw [unitCount_succ, mul_sub, ih]
    split_ifs <;> ring

/-- Exact count of tuples `(x₁, ..., xₙ) ∈ {1, ..., p - 1}ⁿ` whose sum is congruent to `a` modulo
a prime `p`. -/
theorem sum_one_modEq_eq {p n : ℕ} (hp : p.Prime) (a : ℤ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)),
      if (∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p] then (1 : ℤ) else 0) =
      if (p : ℤ) ∣ a then
        ((p - 1 : ℤ) ^ n + (p - 1 : ℤ) * (-1 : ℤ) ^ n) / p
      else
        ((p - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) / p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sum_Icc_eq_sum_units]
  have hcond : ∀ u : Fin n → (ZMod p)ˣ,
      ((∑ i : Fin n, ((u i : ZMod p).val : ℤ)) ≡ a [ZMOD p]) ↔
        (∑ i : Fin n, (u i : ZMod p)) = (a : ZMod p) := by
    intro u
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [hcond]
  change unitCount p n (a : ZMod p) = _
  have hmul := mul_unitCount_eq p n (a : ZMod p)
  have hdvd : (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hpa : (p : ℤ) ∣ a
  · have ha0 : (a : ZMod p) = 0 := hdvd.mpr hpa
    simp only [ha0, ↓reduceIte] at hmul ⊢
    simp only [hpa, ↓reduceIte, ← hmul, Int.mul_ediv_cancel_left _ hp0]
  · have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ hpa (hdvd.mp h)
    simp only [ha0, ↓reduceIte] at hmul
    simp only [hpa, ↓reduceIte, ← hmul, Int.mul_ediv_cancel_left _ hp0]

/-- Evaluation of `tpSum p n 0 a` as the fixed-sum residue tuple count for any prime `p`. -/
theorem tpSum_zero_right {p n : ℕ} [Fact p.Prime] (a : ℤ) :
    tpSum p n 0 a =
      if (p : ℤ) ∣ a then
        ((p - 1 : ℤ) ^ n + (p - 1 : ℤ) * (-1 : ℤ) ^ n) / p
      else
        ((p - 1 : ℤ) ^ n - (-1 : ℤ) ^ n) / p := by
  have h1 : tpSum p n 0 a =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 (p - 1)),
        if (∑ i : Fin n, (x i : ℤ)) ≡ a [ZMOD p] then (1 : ℤ) else 0 := by
    rw [tpSum_def]
    refine sum_congr rfl fun x _ ↦ ?_
    have hprod : (∏ i : Fin n, if (i : ℕ) < 0 then (x i : ℤ) else 1) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _)
    rw [hprod, legendreSym.at_one]
  rw [h1]
  exact sum_one_modEq_eq Fact.out a

end FixedSumTupleCount

section QuadraticLegendreSum

/-- For an odd prime `p` and any integer `a`, the quadratic Legendre sum
`∑ x ∈ Finset.Icc 1 (p - 1), legendreSym p (x ^ 2 + a * x)` equals `p - 1` if `p ∣ a` and `-1`
otherwise. -/
theorem sum_legendreSym_sq_add_mul {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) (a : ℤ) :
    ∑ x ∈ Finset.Icc 1 (p - 1), legendreSym p (x ^ 2 + a * x) =
      if (p : ℤ) ∣ a then (p : ℤ) - 1 else -1 := by
  have : NeZero p := neZero_of_prime p
  have hring : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp_odd
  have hcast : ∀ x : ℕ, legendreSym p ((x : ℤ) ^ 2 + a * (x : ℤ)) =
      quadraticChar (ZMod p) ((x : ZMod p) ^ 2 + (a : ZMod p) * (x : ZMod p)) := fun x ↦ by
    change quadraticChar (ZMod p) (((x : ℤ) ^ 2 + a * (x : ℤ) : ℤ) : ZMod p) = _
    push_cast
    rfl
  simp_rw [hcast]
  rw [sum_Icc_one_eq_sum_erase_zero p
    (fun y : ZMod p ↦ quadraticChar (ZMod p) (y ^ 2 + (a : ZMod p) * y))]
  have hadd0 : (∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      quadraticChar (ZMod p) (y ^ 2 + (a : ZMod p) * y)) =
      ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 + (a : ZMod p) * y) := by
    symm
    refine Finset.sum_erase_add (Finset.univ : Finset (ZMod p))
      (fun y ↦ quadraticChar (ZMod p) (y ^ 2 + (a : ZMod p) * y)) (Finset.mem_univ 0) |>.symm.trans
      ?_
    have h0 : quadraticChar (ZMod p) ((0 : ZMod p) ^ 2 + (a : ZMod p) * 0) = 0 := by simp
    rw [h0, add_zero]
  rw [hadd0]
  have hneg : ∀ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 + (a : ZMod p) * y) =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (y * (-(a : ZMod p) - y)) :=
    fun y ↦ by rw [← map_mul]; congr 1; ring
  simp_rw [hneg, ← Finset.mul_sum]
  rw [TauCeti.sum_quadraticChar_mul_sub hring (-(a : ZMod p))]
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := by
    have hp_pos : 1 < p := (Fact.out : p.Prime).one_lt
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp_pos.ne'
    exact neg_ne_zero.mpr one_ne_zero
  have hsq : quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-1) = 1 := by
    rw [← pow_two, quadraticChar_sq_one hneg1_ne]
  rw [← mul_assoc, hsq, one_mul, ZMod.card p]
  simp only [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

end QuadraticLegendreSum

section FullProductSums

private lemma sum_quadraticChar_prod_eq_zero {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    ∑ y : Fin n → ZMod p, quadraticChar (ZMod p) (∏ i : Fin n, y i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sum_pi_succ]
  have hsplit : ∀ (y₀ : Fin m → ZMod p) (v : ZMod p),
      quadraticChar (ZMod p) (∏ i : Fin (m + 1), snocPi y₀ v i) =
        quadraticChar (ZMod p) (∏ i : Fin m, y₀ i) * quadraticChar (ZMod p) v := fun y₀ v ↦ by
    rw [prod_snocPi, map_mul]
  simp_rw [hsplit, ← Finset.mul_sum,
    quadraticChar_sum_zero (ringChar_zmod_ne_two hp_odd), mul_zero, Finset.sum_const_zero]

private lemma tpSum_self_add_two {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n)
    (a : ℤ) :
    tpSum p (n + 2) (n + 2) a = legendreSym p (-1) * (p : ℤ) * tpSum p n n a := by
  have : NeZero p := neZero_of_prime p
  have hring : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp_odd
  rw [tpSum_self_eq_sum_zmod, sum_pi_succ]
  have hstep1 (y₁ : Fin (n + 1) → ZMod p) :
      (∑ v : ZMod p,
        if (∑ i : Fin (n + 2), snocPi y₁ v i) = (a : ZMod p) then
          quadraticChar (ZMod p) (∏ i : Fin (n + 2), snocPi y₁ v i)
        else 0) =
        quadraticChar (ZMod p) ((∏ i : Fin (n + 1), y₁ i) *
          ((a : ZMod p) - ∑ i : Fin (n + 1), y₁ i)) := by
    have hcond : ∀ v : ZMod p,
        (∑ i : Fin (n + 2), snocPi y₁ v i) = (a : ZMod p) ↔
          v = (a : ZMod p) - ∑ i : Fin (n + 1), y₁ i := fun v ↦ by
      rw [sum_snocPi]
      exact eq_sub_iff_add_eq'.symm
    simp_rw [hcond, prod_snocPi]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hstep1]
  rw [sum_pi_succ]
  have hstep2 (y₀ : Fin n → ZMod p) :
      (∑ u : ZMod p, quadraticChar (ZMod p) ((∏ i : Fin (n + 1), snocPi y₀ u i) *
        ((a : ZMod p) - ∑ i : Fin (n + 1), snocPi y₀ u i))) =
        quadraticChar (ZMod p) (∏ i : Fin n, y₀ i) *
          (quadraticChar (ZMod p) (-1) *
            if (∑ i : Fin n, y₀ i) = (a : ZMod p) then (p : ℤ) - 1 else -1) := by
    have hmul_eq (u : ZMod p) :
        quadraticChar (ZMod p) ((∏ i : Fin (n + 1), snocPi y₀ u i) *
          ((a : ZMod p) - ∑ i : Fin (n + 1), snocPi y₀ u i)) =
          quadraticChar (ZMod p) (∏ i : Fin n, y₀ i) *
            quadraticChar (ZMod p) (u * (((a : ZMod p) - ∑ i : Fin n, y₀ i) - u)) := by
      rw [prod_snocPi, sum_snocPi, ← map_mul]
      congr 1
      ring
    simp_rw [hmul_eq, ← Finset.mul_sum]
    rw [TauCeti.sum_quadraticChar_mul_sub hring ((a : ZMod p) - ∑ i : Fin n, y₀ i),
      ZMod.card p]
    simp only [sub_eq_zero, eq_comm (a := (a : ZMod p))]
  simp_rw [hstep2]
  have hrewrite (y₀ : Fin n → ZMod p) :
      quadraticChar (ZMod p) (∏ i : Fin n, y₀ i) *
        (quadraticChar (ZMod p) (-1) *
          if (∑ i : Fin n, y₀ i) = (a : ZMod p) then (p : ℤ) - 1 else -1) =
        quadraticChar (ZMod p) (-1) * (p : ℤ) *
          (if (∑ i : Fin n, y₀ i) = (a : ZMod p) then
            quadraticChar (ZMod p) (∏ i : Fin n, y₀ i) else 0) -
          quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (∏ i : Fin n, y₀ i) := by
    split_ifs <;> ring
  simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_quadraticChar_prod_eq_zero hp_odd hn, mul_zero, sub_zero, ← tpSum_self_eq_sum_zmod]
  have hleg : quadraticChar (ZMod p) (-1) = legendreSym p (-1) := by
    rw [legendreSym]; simp
  rw [hleg]

private lemma tpSum_one_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    tpSum p 1 1 a = legendreSym p a := by
  rw [tpSum_self_eq_sum_zmod]
  have heq : (∑ y : Fin 1 → ZMod p,
      if (∑ i : Fin 1, y i) = (a : ZMod p) then quadraticChar (ZMod p) (∏ i : Fin 1, y i) else 0) =
      ∑ z : ZMod p, if z = (a : ZMod p) then quadraticChar (ZMod p) z else 0 := by
    refine Finset.sum_bij (fun y _ ↦ y 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro y₁ _ y₂ _ h
      ext i
      rw [Subsingleton.elim i 0, h]
    · intro z _
      exact ⟨fun _ ↦ z, Finset.mem_univ _, rfl⟩
    · intro y _
      simp
  rw [heq]
  simp [legendreSym]

private lemma tpSum_two_two {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) (a : ℤ) :
    tpSum p 2 2 a = legendreSym p (-1) * if (p : ℤ) ∣ a then (p : ℤ) - 1 else -1 := by
  have : NeZero p := neZero_of_prime p
  have hring : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp_odd
  rw [tpSum_self_eq_sum_zmod, sum_pi_succ]
  have hinner (y₀ : Fin 1 → ZMod p) :
      (∑ v : ZMod p,
        if (∑ i : Fin 2, snocPi y₀ v i) = (a : ZMod p) then
          quadraticChar (ZMod p) (∏ i : Fin 2, snocPi y₀ v i)
        else 0) =
        quadraticChar (ZMod p) (y₀ 0 * ((a : ZMod p) - y₀ 0)) := by
    have hcond : ∀ v : ZMod p,
        (∑ i : Fin 2, snocPi y₀ v i) = (a : ZMod p) ↔ v = (a : ZMod p) - y₀ 0 := fun v ↦ by
      rw [sum_snocPi, Fin.sum_univ_one]
      exact eq_sub_iff_add_eq'.symm
    simp_rw [hcond, prod_snocPi, Fin.prod_univ_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have heq : (∑ y₀ : Fin 1 → ZMod p, quadraticChar (ZMod p) (y₀ 0 * ((a : ZMod p) - y₀ 0))) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u * ((a : ZMod p) - u)) := by
    refine Finset.sum_bij (fun y₀ _ ↦ y₀ 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro y₁ _ y₂ _ h
      ext i
      rw [Subsingleton.elim i 0, h]
    · intro u _
      exact ⟨fun _ ↦ u, Finset.mem_univ _, rfl⟩
  rw [heq, TauCeti.sum_quadraticChar_mul_sub hring (a : ZMod p), ZMod.card p]
  have hleg : quadraticChar (ZMod p) (-1) = legendreSym p (-1) := by
    rw [legendreSym]; simp
  simp only [hleg, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Exact formula for $T_p(n, n, 0)$ for an odd prime $p$ and $n \ge 1$. -/
theorem tpSum_self_zero {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n) :
    tpSum p n n 0 =
      if Even n then (p : ℤ) ^ ((n - 2) / 2) * (p - 1 : ℤ) * legendreSym p (-1) ^ (n / 2)
      else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simp [tpSum_one_one, legendreSym.at_zero]
    · simp [tpSum_two_two hp_odd 0, mul_comm]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [tpSum_self_add_two hp_odd hm1 0, ih m (by omega) hm1]
      have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
      by_cases hm : Even m
      · simp only [hm, hev.mpr hm, ↓reduceIte]
        have hm2 : 2 ≤ m := by rcases hm with ⟨r, rfl⟩; omega
        have h1 : (m + 2 - 2) / 2 = (m - 2) / 2 + 1 := by omega
        have h2 : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [h1, h2, pow_succ, pow_succ]
        ring
      · simp only [hm, mt hev.mp hm, ↓reduceIte, mul_zero]

/-- Exact formula for $T_p(n, n, a)$ for an odd prime $p$, $n \ge 1$, and $\gcd(a, p) = 1$. -/
theorem tpSum_self_of_coprime {p n : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n)
    {a : ℤ} (ha : Int.gcd a p = 1) :
    tpSum p n n a =
      if Even n then -((p : ℤ) ^ ((n - 2) / 2)) * legendreSym p (-1) ^ (n / 2)
      else legendreSym p a * (p : ℤ) ^ ((n - 1) / 2) * legendreSym p (-1) ^ ((n - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ a := by
    intro hdvd
    have hp_dvd_gcd : (p : ℕ) ∣ Int.gcd a p := by
      refine Nat.dvd_gcd ?_ (dvd_refl p)
      exact Int.natCast_dvd.mp hdvd
    rw [ha] at hp_dvd_gcd
    exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simp [tpSum_one_one]
    · simp [tpSum_two_two hp_odd a, hndvd]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [tpSum_self_add_two hp_odd hm1 a, ih m (by omega) hm1]
      have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
      by_cases hm : Even m
      · simp only [hm, hev.mpr hm, ↓reduceIte]
        have hm2 : 2 ≤ m := by rcases hm with ⟨r, rfl⟩; omega
        have h1 : (m + 2 - 2) / 2 = (m - 2) / 2 + 1 := by omega
        have h2 : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [h1, h2, pow_succ, pow_succ]
        ring
      · simp only [hm, mt hev.mp hm, ↓reduceIte]
        have h1 : (m + 2 - 1) / 2 = (m - 1) / 2 + 1 := by omega
        rw [h1, pow_succ, pow_succ]
        ring

end FullProductSums

section GeneralCharacterSum

private lemma tpSum_succ_of_le {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (a : ℤ) :
    tpSum p (m + 1) k a = -tpSum p m k a := by
  have : NeZero p := neZero_of_prime p
  rw [tpSum_eq_sum_units]
  rw [sum_pi_succ]
  have hinner (u₀ : Fin m → (ZMod p)ˣ) :
      (∑ v : (ZMod p)ˣ,
        if (∑ i : Fin (m + 1), ((snocPi u₀ v i).val)) = (a : ZMod p) then
          quadraticChar (ZMod p)
            (∏ i : Fin (m + 1), if (i : ℕ) < k then (snocPi u₀ v i).val else 1)
        else 0) =
        quadraticChar (ZMod p)
          (∏ i : Fin m, if (i : ℕ) < k then (u₀ i : ZMod p) else 1) *
          (1 - if (∑ i : Fin m, (u₀ i : ZMod p)) = (a : ZMod p) then (1 : ℤ) else 0) := by
    have hprod (v : (ZMod p)ˣ) :
        (∏ i : Fin (m + 1), if (i : ℕ) < k then (snocPi u₀ v i).val else 1) =
          ∏ i : Fin m, if (i : ℕ) < k then (u₀ i : ZMod p) else 1 := by
      rw [Fin.prod_univ_castSucc]
      have hlast : (if ((Fin.last m : Fin (m + 1)) : ℕ) < k then
          (snocPi u₀ v (Fin.last m)).val else 1) = 1 := by
        simp only [Fin.val_last]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hlast, mul_one]
      refine prod_congr rfl fun i _ ↦ ?_
      simp [Fin.val_castSucc]
    have hcond (v : (ZMod p)ˣ) :
        (∑ i : Fin (m + 1), (snocPi u₀ v i).val) = (a : ZMod p) ↔
          (v : ZMod p) = (a : ZMod p) - ∑ i : Fin m, (u₀ i : ZMod p) := by
      rw [Fin.sum_univ_castSucc]
      simp only [snocPi_castSucc, snocPi_last]
      exact eq_sub_iff_add_eq'.symm
    simp_rw [hprod, hcond]
    have hconst : ∀ (P : (ZMod p)ˣ → Prop) [DecidablePred P] (w : ℤ),
        (∑ v : (ZMod p)ˣ, if P v then w else 0) =
          w * ∑ v : (ZMod p)ˣ, if P v then (1 : ℤ) else 0 := fun P _ w ↦ by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hconst, sum_units_eq_target]
    simp only [sub_eq_zero, eq_comm (a := (a : ZMod p))]
    congr 1
    split_ifs <;> norm_num
  simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hfull : (∑ u₀ : Fin m → (ZMod p)ˣ,
      quadraticChar (ZMod p) (∏ i : Fin m, if (i : ℕ) < k then (u₀ i : ZMod p) else 1)) = 0 := by
    have hmap (u₀ : Fin m → (ZMod p)ˣ) :
        quadraticChar (ZMod p) (∏ i : Fin m, if (i : ℕ) < k then (u₀ i : ZMod p) else 1) =
          ∏ i : Fin m, if (i : ℕ) < k then quadraticChar (ZMod p) (u₀ i : ZMod p) else 1 := by
      rw [map_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hmap]
    rw [← Fintype.prod_sum (fun (i : Fin m) (v : (ZMod p)ˣ) ↦
      if (i : ℕ) < k then quadraticChar (ZMod p) (v : ZMod p) else 1)]
    have hm_pos : 0 < m := by omega
    have hk0 : 0 < k := by omega
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m)) ?_
    simp only [hk0, ↓reduceIte]
    have hsum_u : (∑ v : (ZMod p)ˣ, quadraticChar (ZMod p) (v : ZMod p)) =
        ∑ z : ZMod p, quadraticChar (ZMod p) z := by
      rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod p))
          (fun z ↦ quadraticChar (ZMod p) z) (Finset.mem_univ 0)]
      rw [quadraticChar_zero, add_zero]
      refine Finset.sum_bij (fun v _ ↦ (v : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro v _
        exact Finset.mem_erase.mpr ⟨Units.ne_zero v, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h
        exact Units.ext h
      · intro z hz
        exact ⟨Units.mk0 z (Finset.mem_erase.mp hz).1, Finset.mem_univ _, rfl⟩
    rw [hsum_u, quadraticChar_sum_zero (ringChar_zmod_ne_two hp_odd)]
  have htail : (∑ u₀ : Fin m → (ZMod p)ˣ,
      quadraticChar (ZMod p) (∏ i : Fin m, if (i : ℕ) < k then (u₀ i : ZMod p) else 1) *
        if (∑ i : Fin m, (u₀ i : ZMod p)) = (a : ZMod p) then (1 : ℤ) else 0) =
      tpSum p m k a := by
    rw [tpSum_eq_sum_units]
    refine sum_congr rfl fun u₀ _ ↦ by split_ifs <;> ring
  rw [hfull, htail, zero_sub]

/-- Exact closed-form evaluation of $T_p(n, k, a)$ for an odd prime $p$, $1 \le k \le n$, and any
integer $a$. -/
theorem tpSum_eq {p n k : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : ℤ) :
    tpSum p n k a =
      if Even k then
        if (p : ℤ) ∣ a then
          (-1 : ℤ) ^ (n - k) * (p - 1 : ℤ) * legendreSym p (-1) ^ (k / 2) *
            (p : ℤ) ^ ((k - 2) / 2)
        else
          (-1 : ℤ) ^ (n + 1 - k) * legendreSym p (-1) ^ (k / 2) * (p : ℤ) ^ ((k - 2) / 2)
      else
        if (p : ℤ) ∣ a then 0
        else
          (-1 : ℤ) ^ (n - k) * legendreSym p a * (p : ℤ) ^ ((k - 1) / 2) *
            legendreSym p (-1) ^ ((k - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hred : ∀ d : ℕ, tpSum p (k + d) k a = (-1 : ℤ) ^ d * tpSum p k k a := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, tpSum_succ_of_le hp_odd hk (by omega), ih, pow_succ']
      ring
  have hnk : tpSum p n k a = (-1 : ℤ) ^ (n - k) * tpSum p k k a := by
    have heq := hred (n - k)
    rwa [Nat.add_sub_of_le hkn] at heq
  rw [hnk]
  by_cases hpa : (p : ℤ) ∣ a
  · have hmod : a ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr hpa
    rw [tpSum_congr_modEq k k hmod, tpSum_self_zero hp_odd hk]
    by_cases hev : Even k
    · simp only [hev, hpa, ↓reduceIte]
      ring
    · simp only [hev, hpa, ↓reduceIte, mul_zero]
  · have hgcd : Int.gcd a p = 1 := by
      have hcop : Nat.Coprime a.natAbs p :=
        (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hpa (Int.natCast_dvd.mpr hdvd)).symm
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact hcop
    rw [tpSum_self_of_coprime hp_odd hk hgcd]
    by_cases hev : Even k
    · simp only [hev, hpa, ↓reduceIte]
      have hpow : n + 1 - k = n - k + 1 := by omega
      rw [hpow, pow_succ']
      ring
    · simp only [hev, hpa, ↓reduceIte]
      ring

end GeneralCharacterSum

end Papers.arxiv_1107_2470
