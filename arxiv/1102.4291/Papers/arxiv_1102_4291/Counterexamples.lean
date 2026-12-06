module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, Andrej Dujella,
   and Juan C. Peral, "On the high rank π/3 and 2π/3-congruent number elliptic curves",
   arXiv:1102.4291v2 (2014-12-15), https://arxiv.org/abs/1102.4291. Original paper copyright (c)
   2011–2014 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_1102_4291.Defs

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Standing-Assumption-Compliant Witnesses for v2 Statement Clarifications

This module establishes Fermat's classical non-existence of non-$2$-torsion rational points on
$y^2 = x^3 - x$ (`not_fermat_sub_four`, `not_exists_rat_sq_eq_cube_sub_self`) and records
Lean-verified witnesses for the local wording and typographical clarifications noted in
`README.md` for Ali S. Janfada, Sajad Salami, Andrej Dujella, and
Juan C. Peral, *On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves*
(`arXiv:1102.4291v2`).

## Main declarations

* `Papers.arxiv_1102_4291.not_fermat_sub_four` and
  `Papers.arxiv_1102_4291.not_exists_rat_sq_eq_cube_sub_self`: Fermat's infinite descent for
  $a^4 - b^4 = c^2$ and the consequent absence of rational points with $y \neq 0$ on
  $y^2 = x^3 - x$.
* `Papers.arxiv_1102_4291.forall_two_nsmul_eq_zero_curve_piDivTwo_one` and
  `Papers.arxiv_1102_4291.not_isThetaCongruent_piDivTwo_one`: every rational point on
  $E_{1,\pi/2}$ is $2$-torsion, and $n = 1$ is not a $\pi/2$-congruent number.
* `Papers.arxiv_1102_4291.HasRationalTriangleWithArea` and
  `Papers.arxiv_1102_4291.counterexample_angleFree_piDivTwo_one`: the angle-free Euclidean area
  condition (Section 1) is satisfied at $(r, s, n) = (1, 0, 1)$ by $(17/6, 5/3, 3/2)$, whereas
  $1$ is not $\pi/2$-congruent.
* `Papers.arxiv_1102_4291.table1_piDivThree_column_mismatch`: verification that reversing the
  $2\pi/3$ signs in Table 1 does not match Yoshida's local root-number formula for $E_{n,\pi/3}$
  (e.g., at $n = 1$ and all five Table 4 curves).
* `Papers.arxiv_1102_4291.counterexample_rank6_twoPiDivThree_parameter`: verification that the
  Table 6 curve coefficients and six points belong to $n = 456249066$ (matching the Section 4.3
  prose) rather than the typographical Table 6 label $n = 4562490669$.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`):
  - Section 1 (lines 140–143): prose definition of $\theta$-congruent numbers omitting the
    included angle-$\theta$ clause.
  - Section 2, Table 1 (lines 234–245): $\pi/3$ column of the root-number table.
  - Section 4.3, Table 6 (line 674): parameter typo $n = 4562490669$ versus prose $n = 456249066$
    (line 617).
-/

public section

namespace Papers.arxiv_1102_4291

/-! ### Fermat infinite descent for $a^4 - b^4 = c^2$ and $y^2 = x^3 - x$ -/

section FermatDescent

private def FermatSub4 (a b c : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 4 - b ^ 4 = c ^ 2

private lemma fermatSub4_mul {a b c k : ℤ} (hk : k ≠ 0) :
    FermatSub4 a b c ↔ FermatSub4 (k * a) (k * b) (k ^ 2 * c) := by
  dsimp [FermatSub4]
  constructor
  · rintro ⟨ha, hb, hc, heq⟩
    refine ⟨mul_ne_zero hk ha, mul_ne_zero hk hb, mul_ne_zero (pow_ne_zero 2 hk) hc, ?_⟩
    linear_combination k ^ 4 * heq
  · rintro ⟨ha, hb, hc, heq⟩
    refine ⟨right_ne_zero_of_mul ha, right_ne_zero_of_mul hb, right_ne_zero_of_mul hc, ?_⟩
    apply (mul_right_inj' (pow_ne_zero 4 hk)).mp
    linear_combination heq

private def MinimalSub4 (a b c : ℤ) : Prop :=
  FermatSub4 a b c ∧ ∀ a₁ b₁ c₁ : ℤ, FermatSub4 a₁ b₁ c₁ → a.natAbs ≤ a₁.natAbs

private lemma exists_pos_minimalSub4 {a b c : ℤ} (h : FermatSub4 a b c) :
    ∃ a₀ b₀ c₀ : ℤ, MinimalSub4 a₀ b₀ c₀ ∧ 0 < a₀ := by
  classical
  let S : Set ℕ := { n | ∃ s : ℤ × ℤ × ℤ, FermatSub4 s.1 s.2.1 s.2.2 ∧ n = s.1.natAbs }
  have S_nonempty : S.Nonempty := ⟨a.natAbs, by rw [Set.mem_ofPred_eq]; exact ⟨⟨a, b, c⟩, h, rfl⟩⟩
  obtain ⟨s₀, hs₀, hs₁⟩ := Nat.find_spec S_nonempty
  have hmin : MinimalSub4 s₀.1 s₀.2.1 s₀.2.2 :=
    ⟨hs₀, fun a₁ b₁ c₁ h₁ ↦ hs₁ ▸ Nat.find_min' S_nonempty ⟨⟨a₁, b₁, c₁⟩, h₁, rfl⟩⟩
  rcases lt_trichotomy 0 s₀.1 with ha | ha | ha
  · exact ⟨s₀.1, s₀.2.1, s₀.2.2, hmin, ha⟩
  · exact absurd ha.symm hs₀.1
  · refine ⟨-s₀.1, s₀.2.1, s₀.2.2, ⟨⟨neg_ne_zero.mpr hs₀.1, hs₀.2.1, hs₀.2.2.1, ?_⟩, ?_⟩,
      neg_pos.mpr ha⟩
    · linear_combination hs₀.2.2.2
    · intro a₁ b₁ c₁ h₁
      rw [Int.natAbs_neg]
      exact hmin.2 a₁ b₁ c₁ h₁

private lemma isCoprime_of_minimalSub4 {a b c : ℤ} (h : MinimalSub4 a b c) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hab
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
  obtain ⟨a₁, rfl⟩ := Int.natCast_dvd.mpr hpa
  obtain ⟨b₁, rfl⟩ := Int.natCast_dvd.mpr hpb
  have hpc : (p : ℤ) ^ 2 ∣ c := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    exact ⟨a₁ ^ 4 - b₁ ^ 4, by ring⟩
  obtain ⟨c₁, rfl⟩ := hpc
  have hf : FermatSub4 a₁ b₁ c₁ :=
    (fermatSub4_mul (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr h.1
  have hle := h.2 a₁ b₁ c₁ hf
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hle
  have hlt : a₁.natAbs < p * a₁.natAbs :=
    (lt_mul_iff_one_lt_left (Int.natAbs_pos.mpr hf.1)).mpr hp.one_lt
  omega

private lemma sq_of_gcd_eq_one_pos {a b c : ℤ} (h : Int.gcd a b = 1) (ha : 0 < a)
    (heq : a * b = c ^ 2) : ∃ x : ℤ, x ≠ 0 ∧ a = x ^ 2 := by
  obtain ⟨x, hx | hx⟩ := Int.sq_of_gcd_eq_one h heq
  · refine ⟨x, ?_, hx⟩
    rintro rfl
    simp at hx
    omega
  · exfalso
    have : a ≤ 0 := hx ▸ neg_nonpos.mpr (sq_nonneg x)
    omega

private lemma exists_sq_two_mul_sq_of_mul_eq {a b k : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Int.gcd a b = 1) (ha_even : a % 2 = 0) (heq : a * b = 2 * k ^ 2) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ v % 2 = 1 ∧ Int.gcd (v ^ 2) (2 * u ^ 2) = 1 ∧
      a ^ 2 + b ^ 2 = (v ^ 2) ^ 2 + (2 * u ^ 2) ^ 2 := by
  obtain ⟨a₁, ha₁⟩ := Int.dvd_of_emod_eq_zero ha_even
  have ha₁_pos : 0 < a₁ := by omega
  have ha₁b_eq : a₁ * b = k ^ 2 := by
    apply (mul_right_inj' (by norm_num : (2 : ℤ) ≠ 0)).mp
    calc 2 * (a₁ * b) = (2 * a₁) * b := by ring
      _ = a * b := by rw [← ha₁]
      _ = 2 * k ^ 2 := heq
  have hgcd_a₁b : Int.gcd a₁ b = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply IsCoprime.of_mul_left_right (x := 2)
    rw [← ha₁]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨u, hu0, hu_eq⟩ := sq_of_gcd_eq_one_pos hgcd_a₁b ha₁_pos ha₁b_eq
  obtain ⟨v, hv0, hv_eq⟩ :=
    sq_of_gcd_eq_one_pos (by rwa [Int.gcd_comm]) hb (by rw [mul_comm]; exact ha₁b_eq)
  have ha_eq : a = 2 * u ^ 2 := by rw [ha₁, hu_eq]
  have hb_eq : b = v ^ 2 := hv_eq
  have hv_odd : v % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · obtain ⟨v₁, rfl⟩ := Int.dvd_of_emod_eq_zero hv2
      exfalso
      have hb_even : b % 2 = 0 := by rw [hb_eq]; ring_nf; omega
      have h2dvd : 2 ∣ Int.gcd a b := by
        exact_mod_cast Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero ha_even)
          (Int.dvd_of_emod_eq_zero hb_even)
      rw [hcop] at h2dvd
      omega
    · exact hv2
  refine ⟨u, v, hu0, hv0, hv_odd, ?_, ?_⟩
  · rw [← hb_eq, ← ha_eq, Int.gcd_comm]
    exact hcop
  · rw [← ha_eq, ← hb_eq]
    ring

private lemma not_minimalSub4 {a b c : ℤ} (h : MinimalSub4 a b c) (ha_pos : 0 < a) : False := by
  have hgcd_ab : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_minimalSub4 h)
  have hgcd_b2_c : Int.gcd (b ^ 2) c = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpb2, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hpb : p ∣ b.natAbs := hp.dvd_of_dvd_pow (Int.natAbs_pow b 2 ▸ hpb2)
    have hpa4 : (p : ℤ) ∣ a ^ 4 := by
      rw [show a ^ 4 = b ^ 4 + c ^ 2 by linear_combination h.1.2.2.2]
      exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpb) (by norm_num))
        (dvd_pow (Int.natCast_dvd.mpr hpc) two_ne_zero)
    exact hp.not_dvd_one (hgcd_ab ▸ Nat.dvd_gcd (Int.Prime.dvd_pow hp hpa4) hpb)
  have hpt : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
    rw [PythagoreanTriple]
    linear_combination -h.1.2.2.2
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  rcases hpt.even_odd_of_coprime hgcd_b2_c with ⟨hb2_even, hc_odd⟩ | ⟨hb2_odd, _⟩
  · obtain ⟨b₁, hb₁⟩ := Int.Prime.dvd_pow' Nat.prime_two (Int.dvd_of_emod_eq_zero hb2_even)
    obtain ⟨m, n, _, hb2_eq, ha2_eq, hgcd_mn, hpar_mn, hm_nonneg⟩ :=
      hpt.symm.coprime_classification' (by rwa [Int.gcd_comm]) hc_odd ha2_pos
    have hm_pos : 0 < m := by
      rcases eq_or_lt_of_le hm_nonneg with rfl | hm_lt
      · simp only [mul_zero, zero_mul, sq_eq_zero_iff] at hb2_eq
        exact absurd hb2_eq h.1.2.1
      · exact hm_lt
    have hn_pos : 0 < n := by
      have : 0 < 2 * m * n := hb2_eq ▸ sq_pos_of_ne_zero h.1.2.1
      nlinarith
    have hmn_eq : m * n = 2 * b₁ ^ 2 := by
      apply (mul_right_inj' (by norm_num : (2 : ℤ) ≠ 0)).mp
      calc 2 * (m * n) = 2 * m * n := by ring
        _ = b ^ 2 := hb2_eq.symm
        _ = 2 * (2 * b₁ ^ 2) := by rw [hb₁]; ring
    have huv : ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ v % 2 = 1 ∧ Int.gcd (v ^ 2) (2 * u ^ 2) = 1 ∧
        a ^ 2 = (v ^ 2) ^ 2 + (2 * u ^ 2) ^ 2 := by
      rcases hpar_mn with ⟨hm_even, _⟩ | ⟨_, hn_even⟩
      · obtain ⟨u, v, hu0, hv0, hv_odd, hgcd_vu, hsum⟩ :=
          exists_sq_two_mul_sq_of_mul_eq hm_pos hn_pos hgcd_mn hm_even hmn_eq
        exact ⟨u, v, hu0, hv0, hv_odd, hgcd_vu, by linear_combination ha2_eq + hsum⟩
      · obtain ⟨u, v, hu0, hv0, hv_odd, hgcd_vu, hsum⟩ :=
          exists_sq_two_mul_sq_of_mul_eq hn_pos hm_pos (by rwa [Int.gcd_comm]) hn_even
            (by rw [mul_comm]; exact hmn_eq)
        exact ⟨u, v, hu0, hv0, hv_odd, hgcd_vu, by linear_combination ha2_eq + hsum⟩
    obtain ⟨u, v, hu0, hv0, hv_odd, hgcd_vu, ha_sq_eq⟩ := huv
    have hpt2 : PythagoreanTriple (v ^ 2) (2 * u ^ 2) a := by
      rw [PythagoreanTriple]
      linear_combination -ha_sq_eq
    have hv2_odd : v ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hv_odd]; norm_num
    obtain ⟨p, q, hv2_eq, hu2_eq, ha_eq, hgcd_pq, _, hp_nonneg⟩ :=
      hpt2.coprime_classification' hgcd_vu hv2_odd ha_pos
    have hpq_eq : p * q = u ^ 2 := by
      apply (mul_right_inj' (by norm_num : (2 : ℤ) ≠ 0)).mp
      linear_combination -hu2_eq
    have hp_pos : 0 < p := by
      rcases eq_or_lt_of_le hp_nonneg with rfl | hp_lt
      · rw [zero_mul] at hpq_eq
        exact absurd hpq_eq.symm (pow_ne_zero 2 hu0)
      · exact hp_lt
    have hq_pos : 0 < q := by
      have : 0 < p * q := hpq_eq ▸ sq_pos_of_ne_zero hu0
      nlinarith
    obtain ⟨x, hx0, hx_eq⟩ := sq_of_gcd_eq_one_pos hgcd_pq hp_pos hpq_eq
    obtain ⟨y, hy0, hy_eq⟩ :=
      sq_of_gcd_eq_one_pos (by rwa [Int.gcd_comm]) hq_pos (by rw [mul_comm]; exact hpq_eq)
    have hf_new : FermatSub4 x y v := by
      refine ⟨hx0, hy0, hv0, ?_⟩
      rw [show x ^ 4 - y ^ 4 = (x ^ 2) ^ 2 - (y ^ 2) ^ 2 by ring, ← hx_eq, ← hy_eq, ← hv2_eq]
    have hle := h.2 x y v hf_new
    have hx_le_x4 : (x.natAbs : ℤ) ≤ (x ^ 2) ^ 2 :=
      (Int.natAbs_le_self_sq x).trans (Int.le_self_sq (x ^ 2))
    have h_lt : (x.natAbs : ℤ) < (a.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg ha_pos.le, ha_eq, hx_eq, hy_eq]
      exact hx_le_x4.trans_lt
        (lt_add_of_pos_right ((x ^ 2) ^ 2) (show 0 < (y ^ 2) ^ 2 by positivity))
    omega
  · obtain ⟨m, n, hb2_eq, hc_eq, ha2_eq, _, _, _⟩ :=
      hpt.coprime_classification' hgcd_b2_c hb2_odd ha2_pos
    have hm0 : m ≠ 0 := fun hm ↦ h.1.2.2.1 (by rw [hc_eq, hm, mul_zero, zero_mul])
    have hn0 : n ≠ 0 := fun hn ↦ h.1.2.2.1 (by rw [hc_eq, hn, mul_zero])
    have hf_new : FermatSub4 m n (a * b) := by
      refine ⟨hm0, hn0, mul_ne_zero h.1.1 h.1.2.1, ?_⟩
      rw [show m ^ 4 - n ^ 4 = (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) by ring, ← ha2_eq, ← hb2_eq]
      ring
    have hle := h.2 m n (a * b) hf_new
    have hm2_lt : m ^ 2 < a ^ 2 := by
      have : 0 < n ^ 2 := sq_pos_of_ne_zero hn0
      linarith
    have hsq : m.natAbs ^ 2 < a.natAbs ^ 2 := by
      have hsqZ : (m.natAbs : ℤ) ^ 2 < (a.natAbs : ℤ) ^ 2 := by
        simpa [Int.natAbs_sq] using hm2_lt
      exact_mod_cast hsqZ
    have hm_lt : m.natAbs < a.natAbs := (Nat.pow_lt_pow_iff_left two_ne_zero).mp hsq
    omega

/-- Fermat's infinite descent: there are no nonzero integers `a`, `b`, `c` with
`a ^ 4 - b ^ 4 = c ^ 2`. -/
theorem not_fermat_sub_four {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro heq
  obtain ⟨a₀, b₀, c₀, hmin, ha₀⟩ := exists_pos_minimalSub4 ⟨ha, hb, hc, heq⟩
  exact not_minimalSub4 hmin ha₀

private lemma rat_sq_ne_two (z : ℚ) : z ^ 2 ≠ 2 := by
  intro hz
  have hnum : z.num ^ 2 = 2 * (z.den : ℤ) ^ 2 := by
    have hdz : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    rw [← Rat.num_div_den z] at hz
    field_simp [hdz] at hz
    exact_mod_cast (by linarith : (z.num : ℚ) ^ 2 = 2 * (z.den : ℚ) ^ 2)
  obtain ⟨k, hk⟩ := Int.Prime.dvd_pow' Nat.prime_two ⟨(z.den : ℤ) ^ 2, hnum⟩
  have h2den : (2 : ℤ) ∣ (z.den : ℤ) := by
    apply Int.Prime.dvd_pow' (k := 2) Nat.prime_two
    exact ⟨k ^ 2, by rw [hk] at hnum; push_cast at hnum ⊢; linarith⟩
  exact Nat.Prime.not_dvd_one Nat.prime_two <|
    z.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp (hk ▸ dvd_mul_right 2 k)) (Int.natCast_dvd.mp h2den)

/-- The elliptic curve $y^2 = x^3 - x$ has no rational point with $y \neq 0$. -/
theorem not_exists_rat_sq_eq_cube_sub_self {x y : ℚ} (hy : y ≠ 0) :
    y ^ 2 ≠ x ^ 3 - x := by
  intro hy2
  let dx : ℤ := x.den
  let dy : ℤ := y.den
  let nx : ℤ := x.num
  let ny : ℤ := y.num
  have hdx0 : dx ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
  have hdy0 : dy ≠ 0 := Int.natCast_ne_zero.mpr y.den_nz
  have hx_eq : x = (nx : ℚ) / (dx : ℚ) := (Rat.num_div_den x).symm
  have hy_eq : y = (ny : ℚ) / (dy : ℚ) := (Rat.num_div_den y).symm
  have hny0 : ny ≠ 0 := fun h0 ↦ hy (by rw [hy_eq, h0]; simp)
  let A : ℤ := dy * (nx ^ 2 + dx ^ 2)
  let B : ℤ := 2 * dx ^ 2 * ny
  let C : ℤ := dy ^ 2 * (nx ^ 2 - 2 * nx * dx - dx ^ 2) * (nx ^ 2 + 2 * nx * dx - dx ^ 2)
  have hdxq : (dx : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdx0
  have hdyq : (dy : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdy0
  have hA0 : A ≠ 0 :=
    mul_ne_zero hdy0 (add_pos_of_nonneg_of_pos (sq_nonneg nx) (sq_pos_of_ne_zero hdx0)).ne'
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdx0)) hny0
  have hfac1 : nx ^ 2 - 2 * nx * dx - dx ^ 2 ≠ 0 := by
    intro h0
    apply rat_sq_ne_two (x - 1)
    have h0q : (nx : ℚ) ^ 2 - 2 * (nx : ℚ) * (dx : ℚ) - (dx : ℚ) ^ 2 = 0 := by exact_mod_cast h0
    rw [hx_eq]; field_simp [hdxq]; linear_combination h0q
  have hfac2 : nx ^ 2 + 2 * nx * dx - dx ^ 2 ≠ 0 := by
    intro h0
    apply rat_sq_ne_two (x + 1)
    have h0q : (nx : ℚ) ^ 2 + 2 * (nx : ℚ) * (dx : ℚ) - (dx : ℚ) ^ 2 = 0 := by exact_mod_cast h0
    rw [hx_eq]; field_simp [hdxq]; linear_combination h0q
  have hC0 : C ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hdy0) hfac1) hfac2
  have hid : (x ^ 2 + 1) ^ 4 - (2 * y) ^ 4 =
      ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1)) ^ 2 := by
    calc (x ^ 2 + 1) ^ 4 - (2 * y) ^ 4
        = ((x ^ 2 + 1) ^ 2 - 4 * y ^ 2) * ((x ^ 2 + 1) ^ 2 + 4 * y ^ 2) := by ring
      _ = ((x ^ 2 + 1) ^ 2 - 4 * (x ^ 3 - x)) * ((x ^ 2 + 1) ^ 2 + 4 * (x ^ 3 - x)) := by
          rw [hy2]
      _ = ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1)) ^ 2 := by ring
  have hAq : (A : ℚ) = (dx ^ 2 * dy : ℚ) * (x ^ 2 + 1) := by
    dsimp [A]; rw [hx_eq]; push_cast; field_simp [hdxq]
  have hBq : (B : ℚ) = (dx ^ 2 * dy : ℚ) * (2 * y) := by
    dsimp [B]; rw [hy_eq]; push_cast; field_simp [hdyq]
  have hCq : (C : ℚ) = (dx ^ 2 * dy : ℚ) ^ 2 * ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1)) := by
    dsimp [C]; rw [hx_eq]; push_cast; field_simp [hdxq]
  have hq_id : (A : ℚ) ^ 4 - (B : ℚ) ^ 4 = (C : ℚ) ^ 2 := by
    rw [hAq, hBq, hCq]; linear_combination (dx ^ 2 * dy : ℚ) ^ 4 * hid
  exact not_fermat_sub_four hA0 hB0 hC0 (by exact_mod_cast hq_id)

/-- Every rational point on $E_{1,\pi/2} : y^2 = x^3 - x$ is $2$-torsion. -/
theorem forall_two_nsmul_eq_zero_curve_piDivTwo_one :
    ∀ P : (curve 1 0 1).toAffine.Point, (2 : ℕ) • P = 0 := by
  intro P
  cases P with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def]
  | some x y hns =>
    have heq : y ^ 2 = x ^ 3 - x := by
      simpa using (equation_curve_iff 1 0 1 x y).mp hns.1
    have hy : y = 0 := by
      by_contra hne
      exact not_exists_rat_sq_eq_cube_sub_self hne heq
    subst hy
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
      simp [WeierstrassCurve.Affine.negY])

/-- The integer $n = 1$ is not a $\pi/2$-congruent number. -/
theorem not_isThetaCongruent_piDivTwo_one : ¬ IsThetaCongruent 1 0 1 := by
  intro h
  rw [isThetaCongruent_iff] at h
  obtain ⟨_, a, b, c, ha, hb, hc, hcos, hab⟩ := h
  have hc2 : c ^ 2 = a ^ 2 + b ^ 2 := by simpa using hcos
  have hab2 : a * b = 2 := by simpa using hab
  have hprod : (c - a + b) * (c + a - b) = 4 := by
    calc (c - a + b) * (c + a - b) = c ^ 2 - (a - b) ^ 2 := by ring
      _ = 2 * (a * b) := by rw [hc2]; ring
      _ = 4 := by rw [hab2]; norm_num
  have hsum : 0 < (c - a + b) + (c + a - b) := by linarith
  have hd_pos : 0 < c - a + b := by nlinarith
  have hs_pos : 0 < a + b + c := by linarith
  let d : ℚ := c - a + b
  let s : ℚ := a + b + c
  let x : ℚ := s / d
  let y : ℚ := 2 * x * (x + 1) / s
  have hx_pos : 0 < x := div_pos hs_pos hd_pos
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hx1 : x + 1 = 2 * (b + c) / d := by dsimp [x, s, d]; field_simp [hd_ne]; ring
  have hxm1 : x - 1 = 2 * a / d := by dsimp [x, s, d]; field_simp [hd_ne]; ring
  have hy' : y = 4 * (b + c) / d ^ 2 := by
    dsimp [y]; rw [hx1]; dsimp [x]; field_simp [hd_ne, hs_ne]; ring
  have hsd : s * d = 2 * b * (b + c) := by
    calc s * d = (b + c) ^ 2 - a ^ 2 := by dsimp [s, d]; ring
      _ = 2 * b * (b + c) := by linear_combination hc2
  have heq : y ^ 2 = x ^ 3 - x := by
    calc y ^ 2 = 16 * (b + c) ^ 2 / d ^ 4 := by rw [hy']; field_simp [hd_ne]; ring
      _ = 4 * (2 * (a * b) * (b + c)) * (b + c) / d ^ 4 := by rw [hab2]; ring
      _ = 4 * a * (b + c) * (s * d) / d ^ 4 := by rw [hsd]; ring
      _ = (s / d) * (2 * (b + c) / d) * (2 * a / d) := by field_simp [hd_ne]; ring
      _ = x * (x + 1) * (x - 1) := by rw [← hx1, ← hxm1]
      _ = x ^ 3 - x := by ring
  exact not_exists_rat_sq_eq_cube_sub_self hy_pos.ne' heq

end FermatDescent

/-! ### Discrepancy 1: Omitted angle-$\theta$ condition in Section 1 -/

section AngleFreeDefinition

/-- Angle-free rational-triangle area predicate: $n > 0$ and there exists a Euclidean triangle with
rational sides $a, b, c > 0$ whose Heron area equals $n \sqrt{r^2 - s^2}$ without prescribing an
included angle $\theta$ with $\cos\theta = s / r$. -/
@[expose]
def HasRationalTriangleWithArea (r : ℕ) (s : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    c < a + b ∧ b < a + c ∧ a < b + c ∧
    (let p : ℝ := ((a : ℝ) + b + c) / 2
     Real.sqrt (p * (p - a) * (p - b) * (p - c)) =
       (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2))

/-- Definitional unfolding of `HasRationalTriangleWithArea`. -/
theorem hasRationalTriangleWithArea_def (r : ℕ) (s : ℤ) (n : ℕ) :
    HasRationalTriangleWithArea r s n = (0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      c < a + b ∧ b < a + c ∧ a < b + c ∧
      (let p : ℝ := ((a : ℝ) + b + c) / 2
       Real.sqrt (p * (p - a) * (p - b) * (p - c)) =
         (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2))) :=
  rfl

/-- Characterization of `HasRationalTriangleWithArea`. -/
theorem hasRationalTriangleWithArea_iff (r : ℕ) (s : ℤ) (n : ℕ) :
    HasRationalTriangleWithArea r s n ↔ 0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      c < a + b ∧ b < a + c ∧ a < b + c ∧
      Real.sqrt ((((a : ℝ) + b + c) / 2) * ((((a : ℝ) + b + c) / 2) - a) *
        ((((a : ℝ) + b + c) / 2) - b) * ((((a : ℝ) + b + c) / 2) - c)) =
        (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) :=
  Iff.rfl

/-- Counterexample for `HasRationalTriangleWithArea` at $(r, s, n) = (1, 0, 1)$ ($\theta = \pi/2$):
the rational Heron triangle $(17/6, 5/3, 3/2)$ has area $1 = 1 \cdot \sqrt{1^2 - 0^2}$, while $1$
is not $\pi/2$-congruent and $E_{1,\pi/2}(\mathbb{Q})$ consists entirely of $2$-torsion points. -/
theorem counterexample_angleFree_piDivTwo_one :
    IsRationalCosine 1 0 ∧ 0 < 1 ∧ Squarefree (1 : ℕ) ∧
      HasRationalTriangleWithArea 1 0 1 ∧ ¬ IsThetaCongruent 1 0 1 ∧
      ¬ ∃ P : (curve 1 0 1).toAffine.Point, (2 : ℕ) • P ≠ 0 := by
  refine ⟨isRationalCosine_piDivTwo, one_pos, squarefree_one, ?_,
    not_isThetaCongruent_piDivTwo_one,
    fun ⟨P, hP⟩ ↦ hP (forall_two_nsmul_eq_zero_curve_piDivTwo_one P)⟩
  rw [hasRationalTriangleWithArea_iff]
  refine ⟨one_pos, 17 / 6, 5 / 3, 3 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have hrad : (((17 / 6 : ℚ) + (5 / 3 : ℚ) + (3 / 2 : ℚ)) / 2 : ℝ) *
      ((((17 / 6 : ℚ) + (5 / 3 : ℚ) + (3 / 2 : ℚ)) / 2 : ℝ) - (17 / 6 : ℚ)) *
      ((((17 / 6 : ℚ) + (5 / 3 : ℚ) + (3 / 2 : ℚ)) / 2 : ℝ) - (5 / 3 : ℚ)) *
      ((((17 / 6 : ℚ) + (5 / 3 : ℚ) + (3 / 2 : ℚ)) / 2 : ℝ) - (3 / 2 : ℚ)) = 1 := by
    norm_num
  rw [hrad]
  norm_num

end AngleFreeDefinition

/-! ### Clarification 2: Table 1 $\pi/3$ root-number column versus Yoshida's formula -/

section TableOneRootNumbers

/-- In Section 2, Table 1 of `arXiv:1102.4291v2`, the $\pi/3$ column prints the negation of the
$2\pi/3$ column (`-yoshidaRootNumberTwoPiDivThree n`). For the five Table 4 $\pi/3$ high-rank
curves (and for $n = 1$), that negated column disagrees with Yoshida's local root-number formula
`yoshidaRootNumberPiDivThree` and with the parity $(-1)^r$ of their ranks $r = 3, 4, 5, 6, 7$. -/
theorem table1_piDivThree_column_mismatch :
    -yoshidaRootNumberTwoPiDivThree 1 ≠ yoshidaRootNumberPiDivThree 1 ∧
    -yoshidaRootNumberTwoPiDivThree 646 ≠ yoshidaRootNumberPiDivThree 646 ∧
    -yoshidaRootNumberTwoPiDivThree 172081 ≠ yoshidaRootNumberPiDivThree 172081 ∧
    -yoshidaRootNumberTwoPiDivThree 221746 ≠ yoshidaRootNumberPiDivThree 221746 ∧
    -yoshidaRootNumberTwoPiDivThree 11229594411 ≠ yoshidaRootNumberPiDivThree 11229594411 ∧
    -yoshidaRootNumberTwoPiDivThree 365803464586 ≠ yoshidaRootNumberPiDivThree 365803464586 := by
  decide

end TableOneRootNumbers

/-! ### Clarification 3: Table 6 parameter typo `4562490669` vs `456249066` -/

section ParameterTypo

private lemma squarefree_prime_mul {p m : ℕ} (hp : Nat.Prime p) (hm : Squarefree m)
    (hcop : Nat.Coprime p m) : Squarefree (p * m) :=
  Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hm⟩

private lemma squarefree_4562490669 : Squarefree 4562490669 := by
  rw [show 4562490669 = 3 * (11 * (61 * (739 * 3067))) by norm_num]
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  exact (by norm_num : Nat.Prime 3067).squarefree

private lemma squarefree_456249066 : Squarefree 456249066 := by
  rw [show 456249066 = 2 * (3 * (7 * (13 * (41 * (89 * 229))))) by norm_num]
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  refine squarefree_prime_mul (by norm_num) ?_ (by norm_num)
  exact (by norm_num : Nat.Prime 229).squarefree

/-- Comparison of the squarefree parameters `4562490669` (Table 6 label) and `456249066`
(Section 4.3 prose) at $\theta = 2\pi/3$: the Weierstrass coefficients `a₂ = -912498132` and
`a₄ = -624489630677617068` and all six listed rational points belong to `curve 2 (-1) 456249066`
rather than `curve 2 (-1) 4562490669`. -/
theorem counterexample_rank6_twoPiDivThree_parameter :
    Squarefree 4562490669 ∧ Squarefree 456249066 ∧
      (curve 2 (-1) 4562490669).a₂ ≠ -912498132 ∧
      (curve 2 (-1) 4562490669).a₄ ≠ -624489630677617068 ∧
      (curve 2 (-1) 456249066).a₂ = -912498132 ∧
      (curve 2 (-1) 456249066).a₄ = -624489630677617068 ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation 1372171206 2930957696016 ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation 24303608784 3714988879700280 ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation 1677715326 (-33259028622624) ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation 3635049873 (-183588193835865) ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation
          (27273656667348 / 18769) (39342846732689875284 / 2571353) ∧
      ¬ (curve 2 (-1) 4562490669).toAffine.Equation
          (36967427406 / 25) (2217080599939296 / 125) ∧
      (curve 2 (-1) 456249066).toAffine.Equation 1372171206 2930957696016 ∧
      (curve 2 (-1) 456249066).toAffine.Equation 24303608784 3714988879700280 ∧
      (curve 2 (-1) 456249066).toAffine.Equation 1677715326 (-33259028622624) ∧
      (curve 2 (-1) 456249066).toAffine.Equation 3635049873 (-183588193835865) ∧
      (curve 2 (-1) 456249066).toAffine.Equation
        (27273656667348 / 18769) (39342846732689875284 / 2571353) ∧
      (curve 2 (-1) 456249066).toAffine.Equation
        (36967427406 / 25) (2217080599939296 / 125) := by
  refine ⟨squarefree_4562490669, squarefree_456249066, ?_⟩
  simp only [curve_a₂, curve_a₄, equation_curve_iff]
  norm_num

end ParameterTypo

end Papers.arxiv_1102_4291
