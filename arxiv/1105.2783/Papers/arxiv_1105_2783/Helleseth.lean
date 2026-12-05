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

public import Papers.arxiv_1105_2783.Basic

/-!
# Generalized Niho's Theorem and Helleseth's Five-Valued Decimation

This module formalizes Section 3 of Sun, Li, Wang, and Yan (`arXiv:1105.2783v1`):

- `Papers.arxiv_1105_2783.rosendahl_generalized_niho`: Lemma 1 (`main.tex:200-212`), expressing
  the periodic cross-correlation $C_d(\tau)$ of a Niho decimation $d \equiv 1 \pmod{p^m - 1}$ in
  terms of the root count $N(\alpha^\tau)$ of $x^{2s-1} - y^{p^m} x^s - y x^{s-1} + 1 = 0$ on
  $x^{p^m + 1} = 1$, where $s = (d - 1)/(p^m - 1)$.
- `Papers.arxiv_1105_2783.helleseth_plus_branch_iff` and
  `Papers.arxiv_1105_2783.helleseth_minus_branch_iff`: the linear system reductions
  `(3.1.1)` and `(3.1.2)` (`main.tex:238-279`) for $d = (p^{2m} - 1)/2 + 1$.
- `Papers.arxiv_1105_2783.helleseth_crossCorrelation_mem`: Theorem 1 (`main.tex:216-221`),
  proving that for an odd prime $p$ and $d = (p^{2m} - 1)/2 + 1$,
  $$C_d(\tau) \in \left\{-1 - p^m,\ -1,\ -1 + p^m,\ -1 + \frac{p^m - 1}{2} p^m,\
    -1 + \frac{p^m + 1}{2} p^m\right\}.$$

## Source correspondence

- `main.tex`, Section 3 (lines 196–287): Lemma 1 (`main.tex:200-212`)
  and Theorem 1 (`main.tex:216-280`).

## Formalization notes

- Under the paper's definitions (`main.tex:185-190`), Lemma 1 (`main.tex:209`) writes
  `x^{2s-1} + y^{p^m} x^s + y x^{s-1} + 1 = 0` with `+` signs on the middle terms instead of `-`
  signs (`x^{2s-1} - y^{p^m} x^s - y x^{s-1} + 1 = 0`), which swaps the `y = 1` and `y = -1`
  branches in `main.tex:264-278` while leaving the five-element value set of Theorem 1 invariant.
  See `Papers/arxiv_1105_2783/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_1105_2783/Errata.lean`.
-/

@[expose] public section

open Finset Polynomial PaperLib

namespace Papers.arxiv_1105_2783

/-- **Lemma 1 (generalized Niho's Theorem, Rosendahl 2006; `main.tex:200-212`)**: For a prime `p`,
`1 ≤ m`, a finite field `F` of characteristic `p` with `|F| = p^{2m}`, primitive element `α` of
order `p^{2m} - 1`, and a Niho decimation `d > 1` with `d ≡ 1 [MOD p^m - 1]`, setting
`s = (d - 1) / (p^m - 1)`, the cross-correlation `C_d(τ)` equals `-1 + (N(α^τ) - 1) * p^m`, where
`N(y)` is the number of common solutions in `F` to `x^{2s-1} - y^{p^m} x^s - y x^{s-1} + 1 = 0`
and `x^{p^m + 1} = 1`. -/
theorem rosendahl_generalized_niho (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] [CharP F p] (hF : Fintype.card F = p ^ (2 * m))
    {α : F} (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1))
    {d : ℕ} (hd_gt : 1 < d) (hd_mod : d ≡ 1 [MOD p ^ m - 1]) (τ : ℕ) :
    let s := (d - 1) / (p ^ m - 1)
    crossCorrelation p α d τ =
      -1 + ((Set.ncard {x : F |
        x ^ (p ^ m + 1) = 1 ∧ (FiniteField.nihoPoly (p ^ m) s (α ^ τ)).eval x = 0} : ℂ) - 1) *
          (p ^ m : ℂ) := by
  intro s
  have hm0 : m ≠ 0 := by omega
  have hq_gt : 1 < p ^ m := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hqm1_pos : 0 < p ^ m - 1 := Nat.sub_pos_of_lt hq_gt
  have hdvd : (p ^ m - 1) ∣ (d - 1) :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mp hd_mod.symm
  have hd_eq : d = s * (p ^ m - 1) + 1 := by
    have hmul : s * (p ^ m - 1) = d - 1 := Nat.div_mul_cancel hdvd
    omega
  have hs_pos : 1 ≤ s := by
    have hd_pos : 0 < d - 1 := by omega
    exact Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) hqm1_pos
  rw [crossCorrelation_apply, hd_eq]
  exact FiniteField.periodicCrossCorrelation_niho_eq_of_pos p m hm hF hα hs_pos τ

/-- Linear system reduction for `(3.1.1)` (`x^{(p^m+1)/2} = 1`): when `p` is odd and
`s = (p^m + 1) / 2`, a root `x` of `x^s = 1` satisfies `nihoPoly (p^m) s y .eval x = 0` if and
only if `(y^{p^m} - 1) * x + (y - 1) = 0`. -/
theorem helleseth_plus_branch_iff (p : ℕ) [Fact p.Prime] (hp : Odd p) (m : ℕ) (hm : 1 ≤ m)
    {F : Type*} [Field F] (y x : F)
    (hx : x ^ ((p ^ m + 1) / 2) = 1) :
    (FiniteField.nihoPoly (p ^ m) ((p ^ m + 1) / 2) y).eval x = 0 ↔
      (y ^ (p ^ m) - 1) * x + (y - 1) = 0 := by
  set q := p ^ m
  set s := (q + 1) / 2
  have hdvd : 2 ∣ (q + 1) := two_dvd_prime_pow_add_one hp m
  have hs2 : 2 * s = q + 1 := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by omega
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hs_pos : 1 ≤ s := by omega
  have hs_ne : s ≠ 0 := by omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hs_ne] at hx
    exact zero_ne_one hx
  have hx2sm1 : x ^ (2 * s - 1) * x = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hs2, ← Nat.div_mul_cancel hdvd,
      pow_mul, hx, one_pow]
  have hxs : x ^ s * x = x := by rw [hx, one_mul]
  have hxsm1 : x ^ (s - 1) * x = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hs_pos, hx]
  have hmul : (FiniteField.nihoPoly q s y).eval x * x =
      -((y ^ q - 1) * x + (y - 1)) := by
    simp only [FiniteField.eval_nihoPoly]
    calc
      (x ^ (2 * s - 1) - y ^ q * x ^ s - y * x ^ (s - 1) + 1) * x =
          x ^ (2 * s - 1) * x - y ^ q * (x ^ s * x) - y * (x ^ (s - 1) * x) + x := by ring
      _ = 1 - y ^ q * x - y * 1 + x := by rw [hx2sm1, hxs, hxsm1]
      _ = -((y ^ q - 1) * x + (y - 1)) := by ring
  constructor
  · intro h0
    have h1 : -((y ^ q - 1) * x + (y - 1)) = 0 := by rw [← hmul, h0, zero_mul]
    linear_combination -h1
  · intro h0
    have h1 : (FiniteField.nihoPoly q s y).eval x * x = 0 := by
      rw [hmul, h0, neg_zero]
    exact (mul_eq_zero.mp h1).resolve_right hx0

/-- Linear system reduction for `(3.1.2)` (`x^{(p^m+1)/2} = -1`): when `p` is odd and
`s = (p^m + 1) / 2`, a root `x` of `x^s = -1` satisfies `nihoPoly (p^m) s y .eval x = 0` if and
only if `(y^{p^m} + 1) * x + (y + 1) = 0`. -/
theorem helleseth_minus_branch_iff (p : ℕ) [Fact p.Prime] (hp : Odd p) (m : ℕ) (hm : 1 ≤ m)
    {F : Type*} [Field F] (y x : F)
    (hx : x ^ ((p ^ m + 1) / 2) = -1) :
    (FiniteField.nihoPoly (p ^ m) ((p ^ m + 1) / 2) y).eval x = 0 ↔
      (y ^ (p ^ m) + 1) * x + (y + 1) = 0 := by
  set q := p ^ m
  set s := (q + 1) / 2
  have hdvd : 2 ∣ (q + 1) := two_dvd_prime_pow_add_one hp m
  have hs2 : 2 * s = q + 1 := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by omega
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hs_pos : 1 ≤ s := by omega
  have hs_ne : s ≠ 0 := by omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hs_ne] at hx
    exact zero_ne_one (by linear_combination -hx : (0 : F) = 1)
  have hx2sm1 : x ^ (2 * s - 1) * x = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hs2, ← Nat.div_mul_cancel hdvd,
      pow_mul, hx]
    ring
  have hxs : x ^ s * x = -x := by rw [hx]; ring
  have hxsm1 : x ^ (s - 1) * x = -1 := by
    rw [← pow_succ, Nat.sub_add_cancel hs_pos, hx]
  have hmul : (FiniteField.nihoPoly q s y).eval x * x =
      (y ^ q + 1) * x + (y + 1) := by
    simp only [FiniteField.eval_nihoPoly]
    calc
      (x ^ (2 * s - 1) - y ^ q * x ^ s - y * x ^ (s - 1) + 1) * x =
          x ^ (2 * s - 1) * x - y ^ q * (x ^ s * x) - y * (x ^ (s - 1) * x) + x := by ring
      _ = 1 - y ^ q * (-x) - y * (-1) + x := by rw [hx2sm1, hxs, hxsm1]
      _ = (y ^ q + 1) * x + (y + 1) := by ring
  rw [← mul_left_inj' hx0, zero_mul, hmul]

private lemma ncard_subsingleton_of_linear {F : Type*} [Field F] [Finite F]
    {a b : F} (ha : a ≠ 0) (Q : F → Prop) :
    Set.ncard {x : F | Q x ∧ a * x + b = 0} ≤ 1 := by
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  intro x₁ x₂ hx₁ hx₂
  have h1 : a * x₁ = -b := by linear_combination hx₁.2
  have h2 : a * x₂ = -b := by linear_combination hx₂.2
  exact mul_left_cancel₀ ha (h1.trans h2.symm)

private lemma ncard_pow_half_eq_one {q : ℕ} (hq : 2 ≤ q) {F : Type*} [Field F] [Finite F]
    {α : F} (hα : IsPrimitiveRoot α ((q - 1) * (q + 1))) (hdvd2 : 2 ∣ (q + 1)) :
    Set.ncard {x : F | x ^ ((q + 1) / 2) = 1} = (q + 1) / 2 := by
  classical
  have := Fintype.ofFinite F
  set s := (q + 1) / 2
  have hs2 : 2 * s = q + 1 := Nat.mul_div_cancel' hdvd2
  have hqp1_pos : 0 < q + 1 := Nat.succ_pos q
  have hs_pos : 0 < s := by omega
  have hqm1_pos : 0 < q - 1 := by omega
  set δ : F := α ^ ((q - 1) * 2)
  have hδ_prim : IsPrimitiveRoot δ s := by
    have hdvd : ((q - 1) * 2) ∣ ((q - 1) * (q + 1)) := ⟨s, by rw [← hs2]; ring⟩
    have hquot : ((q - 1) * (q + 1)) / ((q - 1) * 2) = s := by
      have hprod : (q - 1) * (q + 1) = ((q - 1) * 2) * s := by rw [← hs2]; ring
      rw [hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos hqm1_pos (by decide : 0 < 2))]
    simpa [δ, hquot] using hα.pow_of_dvd (Nat.mul_pos hqm1_pos (by decide)).ne' hdvd
  have hset : {x : F | x ^ s = 1} =
      ((Finset.univ.filter (fun x : F ↦ x ^ s = 1) : Finset F) : Set F) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]
  calc
    (Finset.univ.filter (fun x : F ↦ x ^ s = 1)).card = (Finset.range s).card := by
      symm
      refine Finset.card_bij (fun k _ ↦ δ ^ k) ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← pow_mul, mul_comm k, pow_mul, hδ_prim.pow_eq_one, one_pow]
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        exact hδ_prim.pow_inj hk₁ hk₂ heq
      · intro x hx
        rw [Finset.mem_filter] at hx
        have : NeZero s := ⟨hs_pos.ne'⟩
        obtain ⟨k, hk, rfl⟩ := hδ_prim.eq_pow_of_pow_eq_one hx.2
        exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    _ = s := Finset.card_range s

private lemma ncard_pow_half_eq_neg_one {q : ℕ} (hq : 2 ≤ q)
    {F : Type*} [Field F] [Finite F]
    {α : F} (hα : IsPrimitiveRoot α ((q - 1) * (q + 1))) (hdvd2 : 2 ∣ (q + 1)) :
    Set.ncard {x : F | x ^ ((q + 1) / 2) = -1} = (q + 1) / 2 := by
  set s := (q + 1) / 2
  have hs2 : 2 * s = q + 1 := Nat.mul_div_cancel' hdvd2
  have hqp1_pos : 0 < q + 1 := Nat.succ_pos q
  have hs_pos : 0 < s := by omega
  have hqm1_pos : 0 < q - 1 := by omega
  set γ : F := α ^ (q - 1)
  have hγ_prim : IsPrimitiveRoot γ (q + 1) := by
    have hdvd : (q - 1) ∣ ((q - 1) * (q + 1)) := ⟨q + 1, rfl⟩
    have hquot : ((q - 1) * (q + 1)) / (q - 1) = q + 1 := Nat.mul_div_cancel_left _ hqm1_pos
    simpa [γ, hquot] using hα.pow_of_dvd hqm1_pos.ne' hdvd
  have hγs_sq : (γ ^ s) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm s 2, hs2, hγ_prim.pow_eq_one]
  have hγs_ne_one : γ ^ s ≠ 1 := by
    intro h1
    have hdvd : (q + 1) ∣ s := (hγ_prim.pow_eq_one_iff_dvd s).mp h1
    have hle := Nat.le_of_dvd hs_pos hdvd
    omega
  have hγs_eq : γ ^ s = -1 := (sq_eq_one_iff.mp hγs_sq).resolve_left hγs_ne_one
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hs_pos.ne'] at hγs_eq
    exact zero_ne_one (by linear_combination -hγs_eq : (0 : F) = 1)
  have hbij : Set.ncard {x : F | x ^ s = -1} = Set.ncard {z : F | z ^ s = 1} := by
    refine Set.ncard_congr (fun x _ ↦ x * γ⁻¹) ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_pow, hx, inv_pow, hγs_eq]
      norm_num
    · intro x₁ _ x₂ _ heq
      exact mul_right_cancel₀ (inv_ne_zero hγ_ne) heq
    · intro z hz
      rw [Set.mem_ofPred_eq] at hz
      refine ⟨z * γ, ?_, by rw [mul_assoc, mul_inv_cancel₀ hγ_ne, mul_one]⟩
      rw [Set.mem_ofPred_eq, mul_pow, hz, one_mul, hγs_eq]
  rw [hbij]
  exact ncard_pow_half_eq_one hq hα hdvd2

/-- **Theorem 1 (Helleseth 1976; `main.tex:216-221`)**: Let `p` be an odd prime, `1 ≤ m`, `F` a
finite field of characteristic `p` with `|F| = p^{2m}`, `α` a primitive element of `F`, and
`d = (p^{2m} - 1) / 2 + 1`. Then for every `τ : ℕ`,
$$C_d(\tau) \in \left\{-1 - p^m,\ -1,\ -1 + p^m,\ -1 + \frac{p^m - 1}{2} p^m,\
  -1 + \frac{p^m + 1}{2} p^m\right\}.$$ -/
theorem helleseth_crossCorrelation_mem (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (m : ℕ) (hm : 1 ≤ m) {F : Type*} [Field F] [Fintype F] [CharP F p]
    (hF : Fintype.card F = p ^ (2 * m)) {α : F}
    (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1)) (τ : ℕ) :
    crossCorrelation p α ((p ^ (2 * m) - 1) / 2 + 1) τ ∈
      ({-1 - (p ^ m : ℂ), -1, -1 + (p ^ m : ℂ),
        -1 + (((p ^ m - 1) / 2 : ℕ) : ℂ) * (p ^ m : ℂ),
        -1 + (((p ^ m + 1) / 2 : ℕ) : ℂ) * (p ^ m : ℂ)} : Set ℂ) := by
  set q := p ^ m
  set s := (q + 1) / 2
  set y := α ^ τ
  have hm0 : m ≠ 0 := by omega
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hq1 : 1 ≤ q := hq_gt.le
  have hdvd2 : 2 ∣ (q + 1) := two_dvd_prime_pow_add_one hp m
  have hs2 : 2 * s = q + 1 := Nat.mul_div_cancel' hdvd2
  have hs_pos : 1 ≤ s := by omega
  have hprod : (q - 1) * (q + 1) = p ^ (2 * m) - 1 := by
    zify [hq1, Nat.one_le_pow (2 * m) p hp_pos]
    dsimp [q]
    rw [pow_mul]
    ring
  have hd_eq : (p ^ (2 * m) - 1) / 2 + 1 = s * (q - 1) + 1 := by
    have h2 : p ^ (2 * m) - 1 = 2 * (s * (q - 1)) := by
      calc
        p ^ (2 * m) - 1 = (q - 1) * (q + 1) := hprod.symm
        _ = (q - 1) * (2 * s) := by rw [hs2]
        _ = 2 * (s * (q - 1)) := by ring
    rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [crossCorrelation_apply, hd_eq,
    FiniteField.periodicCrossCorrelation_niho_eq_of_pos p m hm hF hα hs_pos τ,
    ncard_normOne_eq_add_halfNorm p hp m]
  set N₁ := Set.ncard (halfNormPlusSet q
    (fun x : F ↦ (FiniteField.nihoPoly q s y).eval x = 0))
  set N₂ := Set.ncard (halfNormMinusSet q
    (fun x : F ↦ (FiniteField.nihoPoly q s y).eval x = 0))
  have hN₁_eq : N₁ = Set.ncard {x : F | x ^ s = 1 ∧ (y ^ q - 1) * x + (y - 1) = 0} := by
    dsimp only [N₁]
    congr 1
    ext x
    simp only [mem_halfNormPlusSet, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ helleseth_plus_branch_iff p hp m hm y x hx
  have hN₂_eq : N₂ = Set.ncard {x : F | x ^ s = -1 ∧ (y ^ q + 1) * x + (y + 1) = 0} := by
    dsimp only [N₂]
    congr 1
    ext x
    simp only [mem_halfNormMinusSet, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ helleseth_minus_branch_iff p hp m hm y x hx
  have hα' : IsPrimitiveRoot α ((q - 1) * (q + 1)) := by rwa [hprod]
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨r, rfl⟩ := hp
    have hle : 2 * r + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hodd_q : Odd q := hp.pow
  by_cases hy1 : y = 1
  · -- Case y = 1: N₁ = s and N₂ ∈ {0, 1}
    have h1_val : N₁ = s := by
      rw [hN₁_eq]
      have hset : {x : F | x ^ s = 1 ∧ (y ^ q - 1) * x + (y - 1) = 0} =
          {x : F | x ^ s = 1} := by
        ext x
        simp [hy1]
      rw [hset]
      exact ncard_pow_half_eq_one hq_gt hα' hdvd2
    have h2_le : N₂ ≤ 1 := by
      rw [hN₂_eq]
      refine ncard_subsingleton_of_linear ?_ _
      rw [hy1, one_pow]
      norm_num [htwo_ne]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hcases : N₁ + N₂ = s ∨ N₁ + N₂ = s + 1 := by omega
    have hsm1 : ((s - 1 : ℕ) : ℂ) = (((q - 1) / 2 : ℕ) : ℂ) := by
      congr 1
      omega
    rcases hcases with hsum | hsum
    · right; right; right; left
      rw [hsum]
      have hs1 : 1 ≤ s := hs_pos
      have : ((s : ℂ) - 1) = ((s - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hs1]; push_cast; ring
      rw [this, hsm1]
    · right; right; right; right
      rw [hsum]
      push_cast
      ring
  · by_cases hym1 : y = -1
    · -- Case y = -1: N₁ ∈ {0, 1} and N₂ = s
      have hym1_q : y ^ q = -1 := by rw [hym1]; exact hodd_q.neg_one_pow
      have h1_le : N₁ ≤ 1 := by
        rw [hN₁_eq]
        refine ncard_subsingleton_of_linear ?_ _
        rw [hym1_q]
        intro h0
        have : (2 : F) = 0 := by linear_combination -h0
        exact htwo_ne this
      have h2_val : N₂ = s := by
        rw [hN₂_eq]
        have hset : {x : F | x ^ s = -1 ∧ (y ^ q + 1) * x + (y + 1) = 0} =
            {x : F | x ^ s = -1} := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hym1_q, hym1]
          simp
        rw [hset]
        exact ncard_pow_half_eq_neg_one hq_gt hα' hdvd2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hcases : N₁ + N₂ = s ∨ N₁ + N₂ = s + 1 := by omega
      have hsm1 : ((s - 1 : ℕ) : ℂ) = (((q - 1) / 2 : ℕ) : ℂ) := by
        congr 1
        omega
      rcases hcases with hsum | hsum
      · right; right; right; left
        rw [hsum]
        have : ((s : ℂ) - 1) = ((s - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hs_pos]; push_cast; ring
        rw [this, hsm1]
      · right; right; right; right
        rw [hsum]
        push_cast
        ring
    · -- Case y ≠ ±1: N₁ ≤ 1 and N₂ ≤ 1, so N₁ + N₂ ∈ {0, 1, 2}
      have : ExpChar F p := ExpChar.prime Fact.out
      have h1_le : N₁ ≤ 1 := by
        rw [hN₁_eq]
        refine ncard_subsingleton_of_linear ?_ _
        have hpow : y ^ q - 1 = (y - 1) ^ q := by
          dsimp [q]
          rw [sub_pow_expChar_pow, one_pow]
        rw [hpow]
        exact pow_ne_zero q (sub_ne_zero.mpr hy1)
      have h2_le : N₂ ≤ 1 := by
        rw [hN₂_eq]
        refine ncard_subsingleton_of_linear ?_ _
        have hpow : y ^ q + 1 = (y + 1) ^ q := by
          dsimp [q]
          rw [add_pow_expChar_pow, one_pow]
        rw [hpow]
        exact pow_ne_zero q (fun h0 ↦ hym1 (by linear_combination h0))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hcases : N₁ + N₂ = 0 ∨ N₁ + N₂ = 1 ∨ N₁ + N₂ = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · left; rw [h0]; push_cast; ring
      · right; left; rw [h1]; push_cast; ring
      · right; right; left; rw [h2]; push_cast; ring

end Papers.arxiv_1105_2783
