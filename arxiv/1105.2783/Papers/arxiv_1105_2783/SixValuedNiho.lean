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
# Six-Valued Niho Decimation $d = (p^m - 1)^2 / 2 + 1$ and Magnitude Bound

This module formalizes Section 4, Remark 1, and the Abstract/Conclusion magnitude bound of Sun,
Li, Wang, and Yan (`arXiv:1105.2783v1`):

- `Papers.arxiv_1105_2783.nihoCubicPlusPoly` and
  `Papers.arxiv_1105_2783.nihoCubicMinusPoly`: the two cubic polynomials in `(4.1.1)` and
  `(4.1.2)` (`main.tex:302-316`) governing the halved-norm branches $x^{(p^m + 1)/2} = \pm 1$ for
  $d = (p^m - 1)^2 / 2 + 1$.
- `Papers.arxiv_1105_2783.card_sixValued_halfNorm_le_five`: the root-product parity argument
  (`main.tex:320-332`) ruling out $N_1(y) + N_{-1}(y) = 6$.
- `Papers.arxiv_1105_2783.sixValuedNiho_crossCorrelation_mem`: Theorem 2 (`main.tex:292-294`),
  proving that for an odd prime $p$ and $d = (p^m - 1)^2 / 2 + 1$,
  $$C_d(\tau) \in \{-1 + (j - 1) p^m \mid 0 \le j \le 5\}.$$
- `Papers.arxiv_1105_2783.sixValuedNiho_norm_crossCorrelation_le`: the magnitude bound
  $\|C_d(\tau)\| \le 4\sqrt{p^n} - 1$ (`main.tex:144, 372`).
- `Papers.arxiv_1105_2783.sixValuedNiho_modEq_add_one`,
  `Papers.arxiv_1105_2783.gcd_sixValuedNiho_eq_three`,
  `Papers.arxiv_1105_2783.gcd_sixValuedNiho_eq_one`, and
  `Papers.arxiv_1105_2783.decimated_isPrimitiveRoot_iff`: Remark 1 (`main.tex:334-342`),
  determining $\gcd(d, p^{2m} - 1) \in \{1, 3\}$ and when $\{s_{dt}\}$ is an $m$-sequence.

## Source correspondence

- `main.tex`, Abstract (`line 144`), Section 4 (`lines 289–346`),
  and Conclusion (`lines 364–373`).

## Formalization notes

None in the statements of this module; see `Papers/arxiv_1105_2783/README.md`
(`## Formalization Notes`) for the sign convention in Lemma 1 (`main.tex:209`), which exchanges
the labels `(4.1.1)` and `(4.1.2)` between the $x^{(p^m+1)/2} = 1$ and $x^{(p^m+1)/2} = -1$
branches while preserving the sum $N_1(y) + N_{-1}(y) \le 5$ and the value set of Theorem 2.
-/

@[expose] public section

open Finset Polynomial PaperLib

namespace Papers.arxiv_1105_2783

/-- The cubic polynomial $X^3 - y^q X^2 - y X + 1 \in F[X]$ on the $x^{(q+1)/2} = 1$ branch for
$d = (q - 1)^2 / 2 + 1$ (`main.tex:304, 313`). -/
noncomputable def nihoCubicPlusPoly (q : ℕ) {F : Type*} [CommRing F] (y : F) : F[X] :=
  X ^ 3 - C (y ^ q) * X ^ 2 - C y * X + 1

/-- Evaluation of `nihoCubicPlusPoly`. -/
@[simp, grind =]
lemma eval_nihoCubicPlusPoly (q : ℕ) {F : Type*} [CommRing F] (y x : F) :
    (nihoCubicPlusPoly q y).eval x = x ^ 3 - y ^ q * x ^ 2 - y * x + 1 := by
  simp [nihoCubicPlusPoly]

/-- `nihoCubicPlusPoly q y` is monic of degree `3`. -/
theorem monic_nihoCubicPlusPoly (q : ℕ) {F : Type*} [CommRing F] [Nontrivial F] (y : F) :
    (nihoCubicPlusPoly q y).Monic ∧ (nihoCubicPlusPoly q y).natDegree = 3 := by
  have hdeg : (C (y ^ q) * X ^ 2 + C y * X - 1 : F[X]).degree < 3 := by
    compute_degree!
  have heq : nihoCubicPlusPoly q y = X ^ 3 - (C (y ^ q) * X ^ 2 + C y * X - 1) := by
    dsimp [nihoCubicPlusPoly]; ring
  rw [heq]
  refine ⟨monic_X_pow_sub hdeg, ?_⟩
  compute_degree!

/-- The cubic polynomial $X^3 + y^q X^2 + y X + 1 \in F[X]$ on the $x^{(q+1)/2} = -1$ branch for
$d = (q - 1)^2 / 2 + 1$ (`main.tex:304, 313`). -/
noncomputable def nihoCubicMinusPoly (q : ℕ) {F : Type*} [CommRing F] (y : F) : F[X] :=
  X ^ 3 + C (y ^ q) * X ^ 2 + C y * X + 1

/-- Evaluation of `nihoCubicMinusPoly`. -/
@[simp, grind =]
lemma eval_nihoCubicMinusPoly (q : ℕ) {F : Type*} [CommRing F] (y x : F) :
    (nihoCubicMinusPoly q y).eval x = x ^ 3 + y ^ q * x ^ 2 + y * x + 1 := by
  simp [nihoCubicMinusPoly]

/-- `nihoCubicMinusPoly q y` is monic of degree `3`. -/
theorem monic_nihoCubicMinusPoly (q : ℕ) {F : Type*} [CommRing F] [Nontrivial F] (y : F) :
    (nihoCubicMinusPoly q y).Monic ∧ (nihoCubicMinusPoly q y).natDegree = 3 := by
  have hdeg : (-C (y ^ q) * X ^ 2 - C y * X - 1 : F[X]).degree < 3 := by
    compute_degree!
  have heq : nihoCubicMinusPoly q y = X ^ 3 - (-C (y ^ q) * X ^ 2 - C y * X - 1) := by
    dsimp [nihoCubicMinusPoly]; ring
  rw [heq]
  refine ⟨monic_X_pow_sub hdeg, ?_⟩
  compute_degree!

/-- Cubic reduction on the $x^{(p^m + 1)/2} = 1$ branch for $s = (p^m - 1) / 2$. -/
theorem sixValued_plus_branch_iff (p : ℕ) [Fact p.Prime] (hp : Odd p) (m : ℕ) (hm : 1 ≤ m)
    {F : Type*} [Field F] (y x : F)
    (hx : x ^ ((p ^ m + 1) / 2) = 1) :
    (FiniteField.nihoClearedPoly (p ^ m) ((p ^ m - 1) / 2) y).eval x = 0 ↔
      (nihoCubicPlusPoly (p ^ m) y).eval x = 0 := by
  set q := p ^ m
  set s := (q - 1) / 2
  have hm0 : m ≠ 0 := by omega
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hodd_q : Odd q := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hs_eq : s = k := by dsimp [s]; omega
  have hhalf_eq : (q + 1) / 2 = s + 1 := by omega
  rw [hhalf_eq] at hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero s)] at hx
    exact zero_ne_one hx
  have hmul : (FiniteField.nihoClearedPoly q s y).eval x * x ^ 2 =
      (nihoCubicPlusPoly q y).eval x := by
    simp only [FiniteField.eval_nihoClearedPoly, eval_nihoCubicPlusPoly]
    have h1 : x ^ (2 * s) * x ^ 2 = 1 := by
      calc
        x ^ (2 * s) * x ^ 2 = (x ^ (s + 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
        _ = 1 := by rw [hx, one_pow]
    have h2 : x ^ (s + 1) * x ^ 2 = x ^ 2 := by rw [hx, one_mul]
    have h3 : x ^ s * x ^ 2 = x := by
      calc
        x ^ s * x ^ 2 = x ^ (s + 1) * x := by rw [← pow_add, ← pow_succ]
        _ = x := by rw [hx, one_mul]
    calc
      (x ^ (2 * s) - y ^ q * x ^ (s + 1) - y * x ^ s + x) * x ^ 2 =
          x ^ (2 * s) * x ^ 2 - y ^ q * (x ^ (s + 1) * x ^ 2) - y * (x ^ s * x ^ 2) + x ^ 3 := by
        ring
      _ = x ^ 3 - y ^ q * x ^ 2 - y * x + 1 := by rw [h1, h2, h3]; ring
  rw [← mul_left_inj' (pow_ne_zero 2 hx0), zero_mul, hmul]

/-- Cubic reduction on the $x^{(p^m + 1)/2} = -1$ branch for $s = (p^m - 1) / 2$. -/
theorem sixValued_minus_branch_iff (p : ℕ) [Fact p.Prime] (hp : Odd p) (m : ℕ) (hm : 1 ≤ m)
    {F : Type*} [Field F] (y x : F)
    (hx : x ^ ((p ^ m + 1) / 2) = -1) :
    (FiniteField.nihoClearedPoly (p ^ m) ((p ^ m - 1) / 2) y).eval x = 0 ↔
      (nihoCubicMinusPoly (p ^ m) y).eval x = 0 := by
  set q := p ^ m
  set s := (q - 1) / 2
  have hm0 : m ≠ 0 := by omega
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hodd_q : Odd q := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hs_eq : s = k := by dsimp [s]; omega
  have hhalf_eq : (q + 1) / 2 = s + 1 := by omega
  rw [hhalf_eq] at hx
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero s)] at hx
    exact zero_ne_one (by linear_combination -hx : (0 : F) = 1)
  have hmul : (FiniteField.nihoClearedPoly q s y).eval x * x ^ 2 =
      (nihoCubicMinusPoly q y).eval x := by
    simp only [FiniteField.eval_nihoClearedPoly, eval_nihoCubicMinusPoly]
    have h1 : x ^ (2 * s) * x ^ 2 = 1 := by
      calc
        x ^ (2 * s) * x ^ 2 = (x ^ (s + 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
        _ = 1 := by rw [hx]; ring
    have h2 : x ^ (s + 1) * x ^ 2 = -x ^ 2 := by rw [hx]; ring
    have h3 : x ^ s * x ^ 2 = -x := by
      calc
        x ^ s * x ^ 2 = x ^ (s + 1) * x := by rw [← pow_add, ← pow_succ]
        _ = -x := by rw [hx]; ring
    calc
      (x ^ (2 * s) - y ^ q * x ^ (s + 1) - y * x ^ s + x) * x ^ 2 =
          x ^ (2 * s) * x ^ 2 - y ^ q * (x ^ (s + 1) * x ^ 2) - y * (x ^ s * x ^ 2) + x ^ 3 := by
        ring
      _ = x ^ 3 + y ^ q * x ^ 2 + y * x + 1 := by rw [h1, h2, h3]; ring
  rw [← mul_left_inj' (pow_ne_zero 2 hx0), zero_mul, hmul]

/-- **Vieta's root-product identity (`main.tex:322-323`)**: If a monic degree-3 polynomial
`P : F[X]` with constant term `P.eval 0 = 1` over a field `F` has `3` distinct roots `S : Finset F`,
then `∏ x ∈ S, x = -1`. -/
theorem prod_three_roots_of_monic_cubic_eval_zero_eq_one {F : Type*} [Field F]
    {P : F[X]} (hmonic : P.Monic) (hdeg : P.natDegree = 3) (heval0 : P.eval 0 = 1)
    {S : Finset F} (hcard : S.card = 3) (hroots : ∀ x ∈ S, P.eval x = 0) :
    ∏ x ∈ S, x = -1 := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x)) ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun x hx ↦ ?_
    · intro x hx y hy hxy
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 (x - y) (sub_ne_zero.mpr hxy))
    · exact Polynomial.dvd_iff_isRoot.mpr (hroots x hx)
  have hprod_monic : (∏ x ∈ S, (X - C x)).Monic :=
    Polynomial.monic_prod_of_monic S _ fun x _ ↦ Polynomial.monic_X_sub_C x
  have hprod_deg : (∏ x ∈ S, (X - C x)).natDegree = 3 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ ↦ Polynomial.monic_X_sub_C x)]
    simp [hcard]
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hmonic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hdeg, Polynomial.natDegree_mul hprod_monic.ne_zero hQ_ne, hprod_deg] at hd
    omega
  have hQ_eq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_lc : Q.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
      hQ_eq, Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  have hP_eq : P = ∏ x ∈ S, (X - C x) := by
    rw [hQ, hQ_eq, hQ_lc, map_one, mul_one]
  have hev := congrArg (Polynomial.eval 0) hP_eq
  rw [heval0, Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hev
  have hneg : (∏ x ∈ S, -x) = (-1 : F) ^ S.card * ∏ x ∈ S, x := by
    calc
      (∏ x ∈ S, -x) = ∏ x ∈ S, ((-1 : F) * x) := by simp
      _ = (∏ _ ∈ S, (-1 : F)) * ∏ x ∈ S, x := Finset.prod_mul_distrib
      _ = (-1 : F) ^ S.card * ∏ x ∈ S, x := by simp
  rw [hneg, hcard] at hev
  have hpow : (-1 : F) ^ 3 = -1 := by ring
  rw [hpow] at hev
  calc
    ∏ x ∈ S, x = -(-1 * ∏ x ∈ S, x) := by ring
    _ = -1 := by rw [← hev]

private lemma ncard_le_three_of_natDegree_eq_three {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P ≠ 0) (hdeg : P.natDegree = 3) (Q : F → Prop) :
    Set.ncard {x : F | Q x ∧ P.eval x = 0} ≤ 3 := by
  classical
  have hsub : {x : F | Q x ∧ P.eval x = 0} ⊆ ((P.roots.toFinset : Finset F) : Set F) := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hx.2
  calc
    Set.ncard {x : F | Q x ∧ P.eval x = 0} ≤
        Set.ncard ((P.roots.toFinset : Finset F) : Set F) :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 3 := hdeg

/-- **Parity obstruction (`main.tex:320-332`)**: For an odd prime `p`, `1 ≤ m`, and any `y : F`,
the two cubic systems `(4.1.1)` and `(4.1.2)` cannot simultaneously have `3` roots each; hence
$N_1(y) + N_{-1}(y) \le 5$. -/
theorem card_sixValued_halfNorm_le_five (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (m : ℕ) (hm : 1 ≤ m) {F : Type*} [Field F] [Finite F] [CharP F p]
    {α : F} (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1)) (y : F) :
    Set.ncard (halfNormPlusSet (p ^ m) (fun x : F ↦
        (FiniteField.nihoClearedPoly (p ^ m) ((p ^ m - 1) / 2) y).eval x = 0)) +
      Set.ncard (halfNormMinusSet (p ^ m) (fun x : F ↦
        (FiniteField.nihoClearedPoly (p ^ m) ((p ^ m - 1) / 2) y).eval x = 0)) ≤ 5 := by
  classical
  set q := p ^ m
  set s := (q - 1) / 2
  have hm0 : m ≠ 0 := by omega
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hq_gt : 1 < q := Nat.one_lt_pow hm0 (Fact.out : p.Prime).one_lt
  have hq1 : 1 ≤ q := hq_gt.le
  have hodd_q : Odd q := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hs_eq : s = k := by dsimp [s]; omega
  have hhalf_eq : (q + 1) / 2 = s + 1 := by omega
  have hqp1_eq : q + 1 = 2 * (s + 1) := by omega
  have hqm1_pos : 0 < q - 1 := by omega
  have hqp1_pos : 0 < q + 1 := Nat.succ_pos q
  have hprod : (q - 1) * (q + 1) = p ^ (2 * m) - 1 := by
    zify [hq1, Nat.one_le_pow (2 * m) p hp_pos]
    dsimp [q]
    rw [pow_mul]
    ring
  set A₁ := halfNormPlusSet q (fun x : F ↦ (FiniteField.nihoClearedPoly q s y).eval x = 0)
  set A₂ := halfNormMinusSet q (fun x : F ↦ (FiniteField.nihoClearedPoly q s y).eval x = 0)
  have hA₁_eq : A₁ = {x : F | x ^ (s + 1) = 1 ∧ (nihoCubicPlusPoly q y).eval x = 0} := by
    ext x
    simp only [A₁, mem_halfNormPlusSet, Set.mem_ofPred_eq, hhalf_eq]
    refine and_congr_right fun hx ↦ ?_
    have hx' : x ^ ((p ^ m + 1) / 2) = 1 := by
      dsimp [q, s] at hhalf_eq
      rw [hhalf_eq]
      exact hx
    exact sixValued_plus_branch_iff p hp m hm y x hx'
  have hA₂_eq : A₂ = {x : F | x ^ (s + 1) = -1 ∧ (nihoCubicMinusPoly q y).eval x = 0} := by
    ext x
    simp only [A₂, mem_halfNormMinusSet, Set.mem_ofPred_eq, hhalf_eq]
    refine and_congr_right fun hx ↦ ?_
    have hx' : x ^ ((p ^ m + 1) / 2) = -1 := by
      dsimp [q, s] at hhalf_eq
      rw [hhalf_eq]
      exact hx
    exact sixValued_minus_branch_iff p hp m hm y x hx'
  obtain ⟨hmon1, hdeg1⟩ := monic_nihoCubicPlusPoly q y
  obtain ⟨hmon2, hdeg2⟩ := monic_nihoCubicMinusPoly q y
  have hle1 : Set.ncard A₁ ≤ 3 := by
    rw [hA₁_eq]
    exact ncard_le_three_of_natDegree_eq_three hmon1.ne_zero hdeg1 _
  have hle2 : Set.ncard A₂ ≤ 3 := by
    rw [hA₂_eq]
    exact ncard_le_three_of_natDegree_eq_three hmon2.ne_zero hdeg2 _
  by_contra hgt5
  have hc1 : Set.ncard A₁ = 3 := by omega
  have hc2 : Set.ncard A₂ = 3 := by omega
  let S₁ : Finset F := (Set.toFinite A₁).toFinset
  let S₂ : Finset F := (Set.toFinite A₂).toFinset
  have hS₁_card : S₁.card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hc1
  have hS₂_card : S₂.card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hc2
  have hprod1 : ∏ x ∈ S₁, x = -1 := by
    refine prod_three_roots_of_monic_cubic_eval_zero_eq_one hmon1 hdeg1 (by simp) hS₁_card ?_
    intro x hx
    rw [Set.Finite.mem_toFinset, hA₁_eq, Set.mem_ofPred_eq] at hx
    exact hx.2
  have hprod2 : ∏ x ∈ S₂, x = -1 := by
    refine prod_three_roots_of_monic_cubic_eval_zero_eq_one hmon2 hdeg2 (by simp) hS₂_card ?_
    intro x hx
    rw [Set.Finite.mem_toFinset, hA₂_eq, Set.mem_ofPred_eq] at hx
    exact hx.2
  -- Primitive (q + 1)-st root γ = α^(q - 1), with γ^(s + 1) = -1
  set γ : F := α ^ (q - 1)
  have hγ_prim : IsPrimitiveRoot γ (q + 1) := by
    have hdvd : (q - 1) ∣ (p ^ (2 * m) - 1) := ⟨q + 1, hprod.symm⟩
    have hquot : (p ^ (2 * m) - 1) / (q - 1) = q + 1 := by
      rw [← hprod, Nat.mul_div_cancel_left _ hqm1_pos]
    simpa [γ, hquot] using hα.pow_of_dvd hqm1_pos.ne' hdvd
  have hγs1 : γ ^ (s + 1) = -1 := by
    have hsq : (γ ^ (s + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (s + 1) 2, ← hqp1_eq, hγ_prim.pow_eq_one]
    have hne1 : γ ^ (s + 1) ≠ 1 := by
      intro h1
      have hdvd : (q + 1) ∣ (s + 1) := (hγ_prim.pow_eq_one_iff_dvd (s + 1)).mp h1
      have hle := Nat.le_of_dvd (Nat.succ_pos s) hdvd
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero s)] at hγs1
    exact zero_ne_one (by linear_combination -hγs1 : (0 : F) = 1)
  have hexp1 : ∀ x ∈ S₁, ∃ j : ℕ, Even j ∧ γ ^ j = x := by
    intro x hx
    rw [Set.Finite.mem_toFinset, hA₁_eq, Set.mem_ofPred_eq] at hx
    have hx_qp1 : x ^ (q + 1) = 1 := by
      rw [hqp1_eq, mul_comm 2 (s + 1), pow_mul, hx.1, one_pow]
    have : NeZero (q + 1) := ⟨hqp1_pos.ne'⟩
    obtain ⟨j, _, rfl⟩ := hγ_prim.eq_pow_of_pow_eq_one hx_qp1
    have h1 : γ ^ (j * (s + 1)) = 1 := by
      rw [pow_mul]
      exact hx.1
    have hdvd : (q + 1) ∣ j * (s + 1) := (hγ_prim.pow_eq_one_iff_dvd (j * (s + 1))).mp h1
    rw [hqp1_eq, mul_comm 2 (s + 1)] at hdvd
    have h2dvd : 2 ∣ j := (mul_dvd_mul_iff_right (Nat.succ_ne_zero s)).mp
      (by simpa [mul_comm] using hdvd)
    exact ⟨j, even_iff_two_dvd.mpr h2dvd, rfl⟩
  have hexp2 : ∀ x ∈ S₂, ∃ j : ℕ, Odd j ∧ γ ^ j = x := by
    intro x hx
    rw [Set.Finite.mem_toFinset, hA₂_eq, Set.mem_ofPred_eq] at hx
    have hx_qp1 : x ^ (q + 1) = 1 := by
      rw [hqp1_eq, mul_comm 2 (s + 1), pow_mul, hx.1]
      ring
    have : NeZero (q + 1) := ⟨hqp1_pos.ne'⟩
    obtain ⟨j, _, rfl⟩ := hγ_prim.eq_pow_of_pow_eq_one hx_qp1
    have h1 : γ ^ (j * (s + 1)) = γ ^ (s + 1) := by
      rw [pow_mul, hx.1, hγs1]
    have hpow_one : γ ^ ((j - 1) * (s + 1)) = 1 := by
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, zero_mul, pow_zero] at h1
        exact neg_one_ne_one_of_odd_char p hp (hγs1.symm.trans h1.symm)
      have hsplit : j * (s + 1) = (j - 1) * (s + 1) + (s + 1) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hj1)]
      rw [hsplit, pow_add, hγs1] at h1
      exact mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) (by linear_combination h1)
    have hdvd : (q + 1) ∣ (j - 1) * (s + 1) :=
      (hγ_prim.pow_eq_one_iff_dvd ((j - 1) * (s + 1))).mp hpow_one
    rw [hqp1_eq, mul_comm 2 (s + 1)] at hdvd
    have h2dvd : 2 ∣ (j - 1) := (mul_dvd_mul_iff_right (Nat.succ_ne_zero s)).mp
      (by simpa [mul_comm] using hdvd)
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hx
      rw [one_pow] at hx
      exact neg_one_ne_one_of_odd_char p hp hx.1.symm
    obtain ⟨t, ht⟩ := h2dvd
    exact ⟨j, ⟨t, by omega⟩, rfl⟩
  choose f₁ hf₁_even hf₁_eq using hexp1
  choose f₂ hf₂_odd hf₂_eq using hexp2
  have hprod1_pow : γ ^ (∑ x ∈ S₁.attach, f₁ x.1 x.2) = -1 := by
    have hsum_pow : γ ^ (∑ x ∈ S₁.attach, f₁ x.1 x.2) =
        ∏ x ∈ S₁.attach, γ ^ (f₁ x.1 x.2) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hsum_pow]
    have hcongr : (∏ x ∈ S₁.attach, γ ^ (f₁ x.1 x.2)) = ∏ x ∈ S₁, x := by
      calc
        (∏ x ∈ S₁.attach, γ ^ (f₁ x.1 x.2)) = ∏ x ∈ S₁.attach, x.1 :=
          Finset.prod_congr rfl fun x _ ↦ hf₁_eq x.1 x.2
        _ = ∏ x ∈ S₁, x := Finset.prod_attach S₁ (fun x ↦ x)
    rw [hcongr, hprod1]
  have hprod2_pow : γ ^ (∑ x ∈ S₂.attach, f₂ x.1 x.2) = -1 := by
    have hsum_pow : γ ^ (∑ x ∈ S₂.attach, f₂ x.1 x.2) =
        ∏ x ∈ S₂.attach, γ ^ (f₂ x.1 x.2) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hsum_pow]
    have hcongr : (∏ x ∈ S₂.attach, γ ^ (f₂ x.1 x.2)) = ∏ x ∈ S₂, x := by
      calc
        (∏ x ∈ S₂.attach, γ ^ (f₂ x.1 x.2)) = ∏ x ∈ S₂.attach, x.1 :=
          Finset.prod_congr rfl fun x _ ↦ hf₂_eq x.1 x.2
        _ = ∏ x ∈ S₂, x := Finset.prod_attach S₂ (fun x ↦ x)
    rw [hcongr, hprod2]
  have htot_one : γ ^ ((∑ x ∈ S₁.attach, f₁ x.1 x.2) + (∑ x ∈ S₂.attach, f₂ x.1 x.2)) = 1 := by
    rw [pow_add, hprod1_pow, hprod2_pow]
    ring
  have hdvd_tot : (q + 1) ∣ ((∑ x ∈ S₁.attach, f₁ x.1 x.2) + (∑ x ∈ S₂.attach, f₂ x.1 x.2)) :=
    (hγ_prim.pow_eq_one_iff_dvd _).mp htot_one
  have heven_sum : Even (∑ x ∈ S₁.attach, f₁ x.1 x.2) := by
    induction S₁.attach using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf₁_even a.1 a.2).add ih
  have hodd_sum : Odd (∑ x ∈ S₂.attach, f₂ x.1 x.2) := by
    have hsum_card : ∀ (T : Finset {x // x ∈ S₂}),
        (Odd T.card → Odd (∑ x ∈ T, f₂ x.1 x.2)) ∧
        (Even T.card → Even (∑ x ∈ T, f₂ x.1 x.2)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
        constructor
        · intro hcard_odd
          have hT_even : Even T.card := by
            obtain ⟨r, hr⟩ := hcard_odd
            exact ⟨r, by omega⟩
          exact (hf₂_odd a.1 a.2).add_even (ih.2 hT_even)
        · intro hcard_even
          have hT_odd : Odd T.card := by
            obtain ⟨r, hr⟩ := hcard_even
            exact ⟨r - 1, by omega⟩
          exact (hf₂_odd a.1 a.2).add_odd (ih.1 hT_odd)
    refine (hsum_card S₂.attach).1 ?_
    rw [Finset.card_attach, hS₂_card]
    exact ⟨1, rfl⟩
  have hodd_tot : Odd ((∑ x ∈ S₁.attach, f₁ x.1 x.2) + (∑ x ∈ S₂.attach, f₂ x.1 x.2)) :=
    heven_sum.add_odd hodd_sum
  have heven_tot : Even ((∑ x ∈ S₁.attach, f₁ x.1 x.2) + (∑ x ∈ S₂.attach, f₂ x.1 x.2)) := by
    obtain ⟨u, hu⟩ := hdvd_tot
    rw [hu, hqp1_eq]
    exact ⟨(s + 1) * u, by ring⟩
  exact (Nat.not_even_iff_odd.mpr hodd_tot) heven_tot

/-- **Theorem 2 (`main.tex:292-294`)**: Let `p` be an odd prime, `1 ≤ m`, `F` a finite field of
characteristic `p` with `|F| = p^{2m}`, `α` a primitive element of `F`, and
`d = (p^m - 1)^2 / 2 + 1`. Then the cross-correlation `C_d(τ)` takes at most six values:
$$C_d(\tau) \in \{-1 + (j - 1) p^m \mid 0 \le j \le 5\}.$$ -/
theorem sixValuedNiho_crossCorrelation_mem (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (m : ℕ) (hm : 1 ≤ m) {F : Type*} [Field F] [Fintype F] [CharP F p]
    (hF : Fintype.card F = p ^ (2 * m)) {α : F}
    (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1)) (τ : ℕ) :
    crossCorrelation p α ((p ^ m - 1) ^ 2 / 2 + 1) τ ∈
      ({v : ℂ | ∃ j ∈ Finset.range 6, v = -1 + ((j : ℂ) - 1) * (p ^ m : ℂ)}) := by
  set q := p ^ m
  set s := (q - 1) / 2
  have hodd_q : Odd q := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hs_eq : s = k := by dsimp [s]; omega
  have hd_eq : (q - 1) ^ 2 / 2 + 1 = s * (q - 1) + 1 := by
    have hsq : (q - 1) ^ 2 = 2 * (s * (q - 1)) := by
      have hqm1 : q - 1 = 2 * s := by omega
      calc
        (q - 1) ^ 2 = (2 * s) * (q - 1) := by rw [sq, ← hqm1]
        _ = 2 * (s * (q - 1)) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [crossCorrelation_apply, hd_eq,
    FiniteField.periodicCrossCorrelation_niho_eq p m hm hF hα s τ,
    ncard_normOne_eq_add_halfNorm p hp m]
  set N := Set.ncard (halfNormPlusSet q (fun x : F ↦
      (FiniteField.nihoClearedPoly q s (α ^ τ)).eval x = 0)) +
    Set.ncard (halfNormMinusSet q (fun x : F ↦
      (FiniteField.nihoClearedPoly q s (α ^ τ)).eval x = 0))
  have hle : N ≤ 5 := card_sixValued_halfNorm_le_five p hp m hm hα (α ^ τ)
  rw [Set.mem_ofPred_eq]
  refine ⟨N, Finset.mem_range.mpr (by omega), ?_⟩
  ring

/-- **Abstract & Conclusion magnitude bound (`main.tex:144, 372`)**: For an odd prime `p`,
`1 ≤ m`, `n = 2m`, and `d = (p^m - 1)^2 / 2 + 1`, the cross-correlation satisfies
$\|C_d(\tau)\| \le 4\sqrt{p^{2m}} - 1$. -/
theorem sixValuedNiho_norm_crossCorrelation_le (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (m : ℕ) (hm : 1 ≤ m) {F : Type*} [Field F] [Fintype F] [CharP F p]
    (hF : Fintype.card F = p ^ (2 * m)) {α : F}
    (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1)) (τ : ℕ) :
    ‖crossCorrelation p α ((p ^ m - 1) ^ 2 / 2 + 1) τ‖ ≤
      4 * Real.sqrt (p ^ (2 * m) : ℝ) - 1 := by
  obtain ⟨j, hj, hval⟩ := sixValuedNiho_crossCorrelation_mem p hp m hm hF hα τ
  rw [Finset.mem_range] at hj
  have hsqrt : Real.sqrt (p ^ (2 * m) : ℝ) = (p ^ m : ℝ) := by
    have hpow : (p ^ (2 * m) : ℝ) = ((p ^ m : ℝ)) ^ 2 := by
      rw [← pow_mul, mul_comm m 2]
    rw [hpow, Real.sqrt_sq (by positivity)]
  rw [hsqrt, hval]
  have hreal : (-1 : ℂ) + ((j : ℂ) - 1) * (p ^ m : ℂ) =
      (((-1 : ℝ) + ((j : ℝ) - 1) * (p ^ m : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hge3 : (3 : ℝ) ≤ (p ^ m : ℝ) := by
    have hp3 : 3 ≤ p := by
      have h2 := (Fact.out : p.Prime).two_le
      have hne : p ≠ 2 := by
        rintro rfl
        exact absurd hp (by decide)
      omega
    have hm_pow : 3 ≤ p ^ m := le_trans hp3 (Nat.le_self_pow (by omega) p)
    exact_mod_cast hm_pow
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
  constructor
  · nlinarith
  · nlinarith

/-- **Remark 1 congruence (`main.tex:336-338`)**: For an odd prime `p`,
$(p^m - 1)^2 / 2 + 1 \equiv 3 \pmod{p^m + 1}$. -/
theorem sixValuedNiho_modEq_add_one {p : ℕ} (hp : Odd p) (m : ℕ) :
    (p ^ m - 1) ^ 2 / 2 + 1 ≡ 3 [MOD p ^ m + 1] := by
  have hodd_q : Odd (p ^ m) := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hd_val : (p ^ m - 1) ^ 2 / 2 + 1 = 2 * k ^ 2 + 1 := by
    have hsq : (p ^ m - 1) ^ 2 = 2 * (2 * k ^ 2) := by
      have hqm1 : p ^ m - 1 = 2 * k := by omega
      rw [hqm1]
      ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [Nat.ModEq, hd_val]
  have h1 : 2 * k ^ 2 + 1 + (p ^ m + 1) = k * (p ^ m + 1) + 3 := by
    rw [hk]
    ring
  have hmod1 : (2 * k ^ 2 + 1) % (p ^ m + 1) =
      (2 * k ^ 2 + 1 + (p ^ m + 1)) % (p ^ m + 1) := (Nat.add_mod_right _ _).symm
  rw [hmod1, h1, Nat.mul_add_mod_self_right]

private lemma two_pow_odd_add_one_mod_three (r : ℕ) : (2 ^ (2 * r + 1) + 1) % 3 = 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero ih
    have hstep : 2 ^ (2 * (r + 1) + 1) + 1 = 4 * (2 ^ (2 * r + 1) + 1) - 3 := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
      norm_num
      omega
    rw [hstep, ht]
    omega

private lemma two_pow_even_mod_three (r : ℕ) : (2 ^ (r + r)) % 3 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hstep : 2 ^ (r + 1 + (r + 1)) = 4 * 2 ^ (r + r) := by
      rw [show r + 1 + (r + 1) = (r + r) + 2 by omega, pow_add]
      norm_num
      ring
    rw [hstep]
    omega

/-- **Remark 1 (`main.tex:338-341`)**: When `p` is an odd prime with `p ≡ 2 [MOD 3]` and `m` is
odd, $\gcd((p^m - 1)^2 / 2 + 1, p^{2m} - 1) = 3$, so the decimated sequence $\{s_{dt}\}$ has
period $(p^{2m} - 1)/3$ rather than $p^{2m} - 1$. -/
theorem gcd_sixValuedNiho_eq_three {p : ℕ} (hp : Odd p) (hp3 : p ≡ 2 [MOD 3])
    {m : ℕ} (hm : Odd m) :
    Nat.gcd ((p ^ m - 1) ^ 2 / 2 + 1) (p ^ (2 * m) - 1) = 3 := by
  have hodd_q : Odd (p ^ m) := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hm_pos : 0 < m := hm.pos
  have hp_pos : 0 < p := hp.pos
  have hq1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hprod : p ^ (2 * m) - 1 = (p ^ m - 1) * (p ^ m + 1) := by
    zify [hq1, Nat.one_le_pow (2 * m) p hp_pos]
    rw [mul_comm 2 m, pow_mul]
    ring
  have hd_eq : (p ^ m - 1) ^ 2 / 2 + 1 = k * (p ^ m - 1) + 1 := by
    have hsq : (p ^ m - 1) ^ 2 = 2 * (k * (p ^ m - 1)) := by
      have hqm1 : p ^ m - 1 = 2 * k := by omega
      calc
        (p ^ m - 1) ^ 2 = (2 * k) * (p ^ m - 1) := by rw [sq, ← hqm1]
        _ = 2 * (k * (p ^ m - 1)) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hcop1 : Nat.Coprime ((p ^ m - 1) ^ 2 / 2 + 1) (p ^ m - 1) := by
    rw [hd_eq, Nat.Coprime, Nat.gcd_comm, mul_comm k, Nat.gcd_mul_left_add_right]
    simp
  rw [hprod, hcop1.symm.gcd_mul_left_cancel_right (p ^ m + 1)]
  have hmod3 : ((p ^ m - 1) ^ 2 / 2 + 1) % (p ^ m + 1) = 3 % (p ^ m + 1) :=
    sixValuedNiho_modEq_add_one hp m
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod3]
  have hp3' : 3 ≤ p := by
    rw [Nat.ModEq] at hp3
    obtain ⟨r, rfl⟩ := hp
    omega
  have hpm_ge3 : 3 ≤ p ^ m := le_trans hp3' (Nat.le_self_pow hm_pos.ne' p)
  have h3_lt : 3 < p ^ m + 1 := by omega
  rw [Nat.mod_eq_of_lt h3_lt, Nat.gcd_comm]
  have h3_dvd : 3 ∣ (p ^ m + 1) := by
    have hpm : p ^ m ≡ 2 ^ m [MOD 3] := hp3.pow m
    have h2m : (2 ^ m + 1) % 3 = 0 := by
      obtain ⟨r, rfl⟩ := hm
      exact two_pow_odd_add_one_mod_three r
    rw [Nat.ModEq] at hpm
    omega
  exact Nat.gcd_eq_right h3_dvd

/-- **Remark 1 (`main.tex:341-342`)**: For an odd prime `p` and `1 ≤ m`, when it is not the case
that `p ≡ 2 [MOD 3]` and `m` is odd, $\gcd((p^m - 1)^2 / 2 + 1, p^{2m} - 1) = 1$, so the
decimated sequence $\{s_{dt}\}$ is also an $m$-sequence of period $p^{2m} - 1$. -/
theorem gcd_sixValuedNiho_eq_one {p : ℕ} [Fact p.Prime] (hp : Odd p) {m : ℕ} (hm : 1 ≤ m)
    (hnot : ¬ (p ≡ 2 [MOD 3] ∧ Odd m)) :
    Nat.gcd ((p ^ m - 1) ^ 2 / 2 + 1) (p ^ (2 * m) - 1) = 1 := by
  have hodd_q : Odd (p ^ m) := hp.pow
  obtain ⟨k, hk⟩ := hodd_q
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hq1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hprod : p ^ (2 * m) - 1 = (p ^ m - 1) * (p ^ m + 1) := by
    zify [hq1, Nat.one_le_pow (2 * m) p hp_pos]
    rw [mul_comm 2 m, pow_mul]
    ring
  have hd_eq : (p ^ m - 1) ^ 2 / 2 + 1 = k * (p ^ m - 1) + 1 := by
    have hsq : (p ^ m - 1) ^ 2 = 2 * (k * (p ^ m - 1)) := by
      have hqm1 : p ^ m - 1 = 2 * k := by omega
      calc
        (p ^ m - 1) ^ 2 = (2 * k) * (p ^ m - 1) := by rw [sq, ← hqm1]
        _ = 2 * (k * (p ^ m - 1)) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hcop1 : Nat.Coprime ((p ^ m - 1) ^ 2 / 2 + 1) (p ^ m - 1) := by
    rw [hd_eq, Nat.Coprime, Nat.gcd_comm, mul_comm k, Nat.gcd_mul_left_add_right]
    simp
  rw [hprod, hcop1.symm.gcd_mul_left_cancel_right (p ^ m + 1)]
  have hmod3 : ((p ^ m - 1) ^ 2 / 2 + 1) % (p ^ m + 1) = 3 % (p ^ m + 1) :=
    sixValuedNiho_modEq_add_one hp m
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod3]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm_ge2 : 2 ≤ p ^ m := le_trans hp2 (Nat.le_self_pow (by omega : m ≠ 0) p)
  have h3_lt : 3 < p ^ m + 1 := by omega
  rw [Nat.mod_eq_of_lt h3_lt, Nat.gcd_comm]
  have hnot_dvd : ¬ (3 ∣ (p ^ m + 1)) := by
    intro hdvd
    have hmodp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmodp with hp0 | hp1 | hp2'
    · have hp_eq : p = 3 := ((Fact.out : p.Prime).dvd_iff_eq (by decide)).mp
        (Nat.dvd_of_mod_eq_zero hp0)
      rw [hp_eq] at hdvd
      have hpow0 : (3 ^ m + 1) % 3 = 1 := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [pow_succ']
        omega
      omega
    · have hpm : p ^ m ≡ 1 ^ m [MOD 3] := (by exact hp1 : p ≡ 1 [MOD 3]).pow m
      rw [one_pow, Nat.ModEq] at hpm
      omega
    · apply hnot
      refine ⟨hp2', ?_⟩
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      obtain ⟨r, hr⟩ := heven
      have hpm : p ^ m ≡ 2 ^ m [MOD 3] := (by exact hp2' : p ≡ 2 [MOD 3]).pow m
      have h2m : (2 ^ m) % 3 = 1 := by
        rw [hr]
        exact two_pow_even_mod_three r
      rw [Nat.ModEq] at hpm
      omega
  have hg_dvd : Nat.gcd (p ^ m + 1) 3 ∣ 3 := Nat.gcd_dvd_right _ _
  have hprime3 : Nat.Prime 3 := by decide
  rcases hprime3.eq_one_or_self_of_dvd _ hg_dvd with h1 | h3
  · exact h1
  · exfalso
    exact hnot_dvd (h3 ▸ Nat.gcd_dvd_left _ _)

/-- **Remark 1 primitive-element criterion (`main.tex:339-342`)**: For an odd prime `p`, `1 ≤ m`,
primitive element `α` of `GF(p^{2m})`, and `d = (p^m - 1)^2 / 2 + 1`, the decimated generator
`α ^ d` is primitive (so `{s_{dt}}` is an $m$-sequence of full period `p^{2m} - 1`) if and only
if `¬ (p ≡ 2 [MOD 3] ∧ Odd m)`. -/
theorem decimated_isPrimitiveRoot_iff {p : ℕ} [Fact p.Prime] (hp : Odd p) {m : ℕ} (hm : 1 ≤ m)
    {M : Type*} [CommMonoid M] {α : M} (hα : IsPrimitiveRoot α (p ^ (2 * m) - 1)) :
    IsPrimitiveRoot (α ^ ((p ^ m - 1) ^ 2 / 2 + 1)) (p ^ (2 * m) - 1) ↔
      ¬ (p ≡ 2 [MOD 3] ∧ Odd m) := by
  have h2m_pos : 0 < p ^ (2 * m) - 1 := by
    have hgt : 1 < p ^ (2 * m) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    omega
  set d := (p ^ m - 1) ^ 2 / 2 + 1
  set n := p ^ (2 * m) - 1
  have hcop_iff : IsPrimitiveRoot (α ^ d) n ↔ Nat.Coprime d n := by
    constructor
    · intro hd
      set g := Nat.gcd d n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d h2m_pos
      have hgd : g ∣ d := Nat.gcd_dvd_left d n
      have hgn : g ∣ n := Nat.gcd_dvd_right d n
      have hpow1 : (α ^ d) ^ (n / g) = 1 := by
        rw [← pow_mul]
        have hexp : d * (n / g) = (d / g) * n := by
          calc
            d * (n / g) = (d / g * g) * (n / g) := by rw [Nat.div_mul_cancel hgd]
            _ = (d / g) * (g * (n / g)) := by ring
            _ = (d / g) * n := by rw [Nat.mul_div_cancel' hgn]
        rw [hexp, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
      have hdvd : n ∣ n / g := (hd.pow_eq_one_iff_dvd (n / g)).mp hpow1
      have hdiv_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd h2m_pos hgn) hg_pos
      have hle : n ≤ n / g := Nat.le_of_dvd hdiv_pos hdvd
      have hg1 : g = 1 := by
        by_contra hne
        have hlt : n / g < n := Nat.div_lt_self h2m_pos (by omega)
        omega
      exact hg1
    · intro hcop
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · rw [← pow_mul, mul_comm d n, pow_mul, hα.pow_eq_one, one_pow]
      · rw [← pow_mul] at hl
        have hdvd : n ∣ d * l := (hα.pow_eq_one_iff_dvd (d * l)).mp hl
        exact hcop.symm.dvd_of_dvd_mul_left hdvd
  rw [hcop_iff, Nat.Coprime]
  refine ⟨fun hgcd hbad ↦ ?_, fun hnot ↦ gcd_sixValuedNiho_eq_one hp hm hnot⟩
  rw [gcd_sixValuedNiho_eq_three hp hbad.1 hbad.2] at hgcd
  omega

end Papers.arxiv_1105_2783
