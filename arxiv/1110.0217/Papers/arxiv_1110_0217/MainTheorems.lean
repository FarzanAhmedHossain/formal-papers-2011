module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantine Zelator, "Reciprocal Properties
   of Pythagorean triangles", arXiv:1110.0217 (v1), https://arxiv.org/abs/1110.0217v1. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_1110_0217.Defs
import «Papers».arxiv_1110_0217.NumberTheory
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reciprocal Properties of Pythagorean Triangles: Main Theorems (Theorems 2–5)

This module formalizes Section 5 of `arXiv:1110.0217v1`, proving Theorems 2, 3, 4 (with
counterexamples and sharp repair for the extra factor in $d$), and Theorem 5 (with counterexample
and sharp coprime repair).

## Main declarations

- `Papers.arxiv_1110_0217.theorem_two_i`: divisibility necessity $m \mid v - 1$ and
  $n \mid v + 1$ for $R(v, k, 1)$ (Theorem 2(i)).
- `Papers.arxiv_1110_0217.theorem_two_ii`: non-existence of Pythagorean triples with
  $R(2, k, 1)$ (Theorem 2(ii)).
- `Papers.arxiv_1110_0217.theorem_two_iii`: uniqueness of $(3, 4, 5)$ (up to leg swap) for
  $R(1, 1, 1)$, solving Mayhem problem M390 (Theorem 2(iii)).
- `Papers.arxiv_1110_0217.theorem_two_iv`: non-existence of Pythagorean triples with
  $R(1, k, l)$ when $k \ge 2$ (Theorem 2(iv)).
- `Papers.arxiv_1110_0217.theorem_two_v`: non-existence of Pythagorean triples with
  $R(v, k, l)$ when $v$ is even and $l$ is odd (Theorem 2(v)).
- `Papers.arxiv_1110_0217.theorem_three`: non-existence of Pythagorean triples with
  $R(v, k, 1)$ when $v - 1$ and $v + 1$ are twin primes (Theorem 3).
- `Papers.arxiv_1110_0217.theorem_four_counterexample`: concrete counterexample
  $(m, n, d, l) = (2, 1, 17, 12)$ for the extra factor $(2 m n)(m^2 - n^2)$ in Theorem 4.
- `Papers.arxiv_1110_0217.theorem_four_repaired`: sharp parametric characterization of
  $R(2, 1, l)$ when $n \not\equiv 0 \pmod 3$ and $m \not\equiv n \pmod 3$ (Theorem 4 repair).
- `Papers.arxiv_1110_0217.theorem_five_counterexample`: concrete counterexample
  $(v, k, l) = (13, 12, 2)$ in Group 2 ($t = 2$) failing $\gcd(k, l) = 1$ (Theorem 5 discrepancy).
- `Papers.arxiv_1110_0217.theorem_five_repaired`: sharp characterization of $R(v, k, l)$ for
  $(3, 4, 5)$ via `InSixGroups v k l ∧ Int.gcd k l = 1` (Theorem 5 repair).
- `Papers.arxiv_1110_0217.theorem_five_explicit`: explicit coprime six-group characterization
  of $R(v, k, l)$ for $(3, 4, 5)$ via `InSixGroupsCoprime v k l`.

## Source correspondence

- `main.tex` (`arXiv:1110.0217v1`):
  - Theorem 2 (`main.tex:221-240`, proof `main.tex:242-307`):
    `theorem_two_i`, `theorem_two_ii`, `theorem_two_iii`, `theorem_two_iv`, `theorem_two_v`.
  - Theorem 3 (`main.tex:309-313`, proof `main.tex:315-373`): `theorem_three`.
  - Theorem 4 (`main.tex:375-392`, proof `main.tex:394-412`):
    `theorem_four_counterexample`, `theorem_four_repaired`.
  - Theorem 5 (`main.tex:414-430`, proof `main.tex:432-488`):
    `theorem_five_counterexample`, `theorem_five_repaired`, `theorem_five_explicit`.

## Formalization notes

- Theorem 4 (`main.tex:375-392`) retains an extra factor $(2 m n)(m^2 - n^2)$ in the formula for
  $d$; cancelling $(2 m n)(m^2 - n^2)$ in Equation (11) yields $d = t (3 m^2 + n^2 + 2 m n)$.
- Theorem 5 (`main.tex:414-430`) omits the coprimality condition $\gcd(k, l) = 1$ (Definition 1)
  from its six-group characterization; $(v, k, l) = (13, 12, 2)$ lies in Group 2 at $t = 2$ with
  $\gcd(12, 2) = 2 \ne 1$. See `Papers/arxiv_1110_0217/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1110_0217

/-- Helper lemma: if $\gcd(a, b) = 1$ in $\mathbb{Z}$, then $\gcd(a, b^2) = 1$. -/
private lemma gcd_sq_right_of_gcd_eq_one {a b : ℤ} (hcop : Int.gcd a b = 1) :
    Int.gcd a (b ^ 2) = 1 := by
  have h1 : Nat.Coprime a.natAbs (b.natAbs ^ 2) := Nat.Coprime.pow_right 2 hcop
  simpa [Int.gcd, Int.natAbs_pow] using h1

/-- **Theorem 2(i)**: if $(a, b, c)$ is a Pythagorean triple with Euclid parameters $(d, m, n)$
and satisfies $R(v, k, 1)$, then $m \mid v - 1$ and $n \mid v + 1$. -/
theorem theorem_two_i {a b c v k d m n : ℤ}
    (hd : 0 < d) (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1)
    (hab : (a = d * (m ^ 2 - n ^ 2) ∧ b = d * (2 * m * n)) ∨
      (a = d * (2 * m * n) ∧ b = d * (m ^ 2 - n ^ 2)))
    (hc : c = d * (m ^ 2 + n ^ 2))
    (hR : HasReciprocalProperty a b c v k 1) :
    m ∣ v - 1 ∧ n ∣ v + 1 := by
  rcases (key_equation_iff hd hn hnm hcop hpar hab hc).mp hR with ⟨hv, _, _, _, heq⟩
  have hm_pos : 0 < m := lt_trans hn hnm
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn
  refine ⟨?_, ?_⟩
  · by_cases hv1 : v = 1
    · subst hv1
      simp
    · have hv1_pos : 0 < v - 1 := by omega
      have hid1 : (v - 1) * n ^ 2 =
          m * (2 * d * k * n * (m ^ 2 - n ^ 2) - 2 * n - m * (v + 1)) := by
        linear_combination heq
      have hdvd1 : m ∣ n ^ 2 * (v - 1) :=
        ⟨2 * d * k * n * (m ^ 2 - n ^ 2) - 2 * n - m * (v + 1), by linarith⟩
      exact euclid_lemma hm_pos hn2_pos hv1_pos hdvd1 (gcd_sq_right_of_gcd_eq_one hcop)
  · have hv2_pos : 0 < v + 1 := by omega
    have hid2 : (v + 1) * m ^ 2 =
        n * (2 * d * k * m * (m ^ 2 - n ^ 2) - 2 * m - n * (v - 1)) := by
      linear_combination heq
    have hdvd2 : n ∣ m ^ 2 * (v + 1) :=
      ⟨2 * d * k * m * (m ^ 2 - n ^ 2) - 2 * m - n * (v - 1), by linarith⟩
    have hcop_nm : Int.gcd n m = 1 := by
      rw [Int.gcd_comm]
      exact hcop
    exact euclid_lemma hn hm2_pos hv2_pos hdvd2 (gcd_sq_right_of_gcd_eq_one hcop_nm)

/-- **Theorem 2(ii)**: no Pythagorean triple has the reciprocal property $R(2, k, 1)$. -/
theorem theorem_two_ii (a b c k : ℤ) :
    ¬ HasReciprocalProperty a b c 2 k 1 := by
  intro hR
  obtain ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩ :=
    pos_pythagoreanTriple_iff_euclid.mp ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
  have hm_dvd : m ∣ 2 - 1 := (theorem_two_i hd hn hnm hcop hpar hab hc hR).1
  have hm_le : m ≤ 1 := Int.le_of_dvd zero_lt_one hm_dvd
  omega

/-- **Theorem 2(iii)** (Mayhem problem M390): the only Pythagorean triples with the reciprocal
property $R(1, 1, 1)$ are $(3, 4, 5)$ and $(4, 3, 5)$. -/
theorem theorem_two_iii (a b c : ℤ) :
    HasReciprocalProperty a b c 1 1 1 ↔
      (a = 3 ∧ b = 4 ∧ c = 5) ∨ (a = 4 ∧ b = 3 ∧ c = 5) := by
  constructor
  · intro hR
    obtain ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩ :=
      pos_pythagoreanTriple_iff_euclid.mp ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
    rcases (key_equation_iff hd hn hnm hcop hpar hab hc).mp hR with ⟨_, _, _, _, heq⟩
    have hfac_pos : 0 < 2 * m * (m + n) := by nlinarith
    have hprod : d * n * (m - n) = 1 := by
      apply mul_left_cancel₀ hfac_pos.ne'
      calc
        2 * m * (m + n) * (d * n * (m - n))
          = d * 1 * (2 * m * n) * (m ^ 2 - n ^ 2) := by ring
        _ = 1 * ((1 + 1) * m ^ 2 + (1 - 1) * n ^ 2 + 2 * m * n) := heq.symm
        _ = 2 * m * (m + n) * 1 := by ring
    have hmn_pos : 0 < m - n := by omega
    have hdn_pos : 0 < d * n := mul_pos hd hn
    have hmn_eq : m - n = 1 := by nlinarith
    have hdn_eq : d * n = 1 := by nlinarith
    have hd_eq : d = 1 := by nlinarith
    have hn_eq : n = 1 := by nlinarith
    have hm_eq : m = 2 := by omega
    subst hd_eq hn_eq hm_eq
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      refine ⟨by linarith, by linarith, by linarith⟩
    · right
      refine ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact hasReciprocalProperty_three_four_five_one_one_one
    · exact hasReciprocalProperty_four_three_five_one_one_one

/-- **Theorem 2(iv)**: if $k \ge 2$, no Pythagorean triple has the reciprocal property
$R(1, k, l)$. -/
theorem theorem_two_iv {a b c k l : ℤ} (hk : 2 ≤ k) :
    ¬ HasReciprocalProperty a b c 1 k l := by
  intro hR
  obtain ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩ :=
    pos_pythagoreanTriple_iff_euclid.mp ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
  rcases (key_equation_iff hd hn hnm hcop hpar hab hc).mp hR with ⟨_, _, hl, hgcd, heq⟩
  have hfac_pos : 0 < 2 * m * (m + n) := by nlinarith
  have hl_eq : l = k * (d * n * (m - n)) := by
    apply mul_left_cancel₀ hfac_pos.ne'
    calc
      2 * m * (m + n) * l
        = l * ((1 + 1) * m ^ 2 + (1 - 1) * n ^ 2 + 2 * m * n) := by ring
      _ = d * k * (2 * m * n) * (m ^ 2 - n ^ 2) := heq
      _ = 2 * m * (m + n) * (k * (d * n * (m - n))) := by ring
  have hk_dvd_l : k ∣ l := ⟨d * n * (m - n), hl_eq⟩
  have hk_dvd_gcd : k ∣ (Int.gcd k l : ℤ) := Int.dvd_coe_gcd (dvd_refl k) hk_dvd_l
  rw [hgcd] at hk_dvd_gcd
  have hk_le : k ≤ 1 := Int.le_of_dvd zero_lt_one hk_dvd_gcd
  omega

/-- **Theorem 2(v)**: if $v$ is even and $l$ is odd, no Pythagorean triple has the reciprocal
property $R(v, k, l)$. -/
theorem theorem_two_v {a b c v k l : ℤ} (hv : v % 2 = 0) (hl : l % 2 = 1) :
    ¬ HasReciprocalProperty a b c v k l := by
  intro hR
  obtain ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩ :=
    pos_pythagoreanTriple_iff_euclid.mp ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
  rcases (key_equation_iff hd hn hnm hcop hpar hab hc).mp hR with ⟨_, _, _, _, heq⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, m + n = 2 * u + 1 := ⟨(m + n) / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, v = 2 * w := ⟨v / 2, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, l = 2 * q + 1 := ⟨l / 2, by omega⟩
  have hlhs_odd : (l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n)) % 2 = 1 := by
    have hid : l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n) =
        2 * (q * ((2 * u + 1) ^ 2 + 2 * w * (m ^ 2 + n ^ 2) - 2 * n ^ 2) +
          2 * u ^ 2 + 2 * u + w * (m ^ 2 + n ^ 2) - n ^ 2) + 1 := by
      calc
        l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n)
          = l * ((m + n) ^ 2 + v * (m ^ 2 + n ^ 2) - 2 * n ^ 2) := by ring
        _ = (2 * q + 1) * ((2 * u + 1) ^ 2 + (2 * w) * (m ^ 2 + n ^ 2) - 2 * n ^ 2) := by
            rw [hq, hu, hw]
        _ = 2 * (q * ((2 * u + 1) ^ 2 + 2 * w * (m ^ 2 + n ^ 2) - 2 * n ^ 2) +
              2 * u ^ 2 + 2 * u + w * (m ^ 2 + n ^ 2) - n ^ 2) + 1 := by ring
    rw [hid]
    omega
  have hrhs_even : (d * k * (2 * m * n) * (m ^ 2 - n ^ 2)) % 2 = 0 := by
    have hid : d * k * (2 * m * n) * (m ^ 2 - n ^ 2) =
        2 * (d * k * m * n * (m ^ 2 - n ^ 2)) := by ring
    rw [hid]
    omega
  omega

/-- **Theorem 3**: if $v - 1$ and $v + 1$ are twin primes, no Pythagorean triple has the
reciprocal property $R(v, k, 1)$. -/
theorem theorem_three {a b c v k : ℤ}
    (hp₁ : Prime (v - 1)) (hp₂ : Prime (v + 1)) :
    ¬ HasReciprocalProperty a b c v k 1 := by
  intro hR
  obtain ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩ :=
    pos_pythagoreanTriple_iff_euclid.mp ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1⟩
  have hdiv := theorem_two_i hd hn hnm hcop hpar hab hc hR
  rcases (key_equation_iff hd hn hnm hcop hpar hab hc).mp hR with ⟨hv, hk, _, _, heq⟩
  set p : ℤ := v - 1 with hp_def
  have hp_nonneg : 0 ≤ p := by omega
  have hp_ge_two : 2 ≤ p := by
    have hp0 : p ≠ 0 := hp₁.ne_zero
    have hp1_ne : p ≠ 1 := by
      intro h1
      rw [h1] at hp₁
      exact hp₁.not_isUnit isUnit_one
    omega
  have hp_pos : 0 < p := by omega
  have hm_eq_p : m = p := by
    obtain ⟨u, hu⟩ := hdiv.1
    have hu_pos : 0 < u := by nlinarith
    rcases hp₁.2.2 m u ⟨1, by linarith⟩ with hpm | hpu
    · have hp_le : p ≤ m := Int.le_of_dvd (by omega) hpm
      have hm_le : m ≤ p := Int.le_of_dvd hp_pos hdiv.1
      omega
    · have hp_le : p ≤ u := Int.le_of_dvd hu_pos hpu
      nlinarith
  have hv_plus : v + 1 = p + 2 := by omega
  have hp₂' : Prime (p + 2) := by rwa [hv_plus] at hp₂
  have hn_eq_one : n = 1 := by
    have hn_dvd : n ∣ p + 2 := by simpa [hv_plus] using hdiv.2
    obtain ⟨u, hu⟩ := hn_dvd
    have hu_pos : 0 < u := by nlinarith
    rcases hp₂'.2.2 n u ⟨1, by linarith⟩ with hpn | hpu
    · have hp2_le : p + 2 ≤ n := Int.le_of_dvd hn hpn
      omega
    · have hp2_le : p + 2 ≤ u := Int.le_of_dvd hu_pos hpu
      nlinarith
  have heq8 : (p + 2) * p ^ 2 + p + 2 * p = d * k * (2 * p) * (p ^ 2 - 1) := by
    have hsub := heq
    rw [hv_plus, hm_eq_p, hn_eq_one] at hsub
    linarith
  have heq8' : (p + 2) * p + 3 = 2 * d * k * (p ^ 2 - 1) := by
    apply mul_left_cancel₀ hp_pos.ne'
    calc
      p * ((p + 2) * p + 3) = (p + 2) * p ^ 2 + p + 2 * p := by ring
      _ = d * k * (2 * p) * (p ^ 2 - 1) := heq8
      _ = p * (2 * d * k * (p ^ 2 - 1)) := by ring
  have heq9 : (2 * d * k - 1) * p ^ 2 - 2 * p - (3 + 2 * d * k) = 0 := by
    linear_combination -heq8'
  set t : ℤ := (2 * d * k - 1) * p - 1
  have heq10 : t ^ 2 + 2 = 4 * (d * k * (d * k + 1)) := by
    calc
      t ^ 2 + 2 = (2 * d * k - 1) * ((2 * d * k - 1) * p ^ 2 - 2 * p - (3 + 2 * d * k)) +
          4 * (d * k * (d * k + 1)) := by dsimp [t]; ring
      _ = 4 * (d * k * (d * k + 1)) := by rw [heq9]; ring
  obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q + t % 2 := ⟨t / 2, by omega⟩
  have hrem : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
  rcases hrem with hr0 | hr1
  · have hsq : t ^ 2 = 4 * q ^ 2 := by rw [hq, hr0]; ring
    omega
  · have hsq : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq, hr1]; ring
    omega

/-- **Theorem 4 counterexample**: for $(m, n) = (2, 1)$ and $t = 1$, $(d, l) = (17, 12)$ yields
the Pythagorean triple $(51, 68, 85)$ satisfying $R(2, 1, 12)$, whereas the paper's uncancelled
formula $d = t (2 m n) (m^2 - n^2) (3 m^2 + n^2 + 2 m n) = 204$ produces $(612, 816, 1020)$
which fails $R(2, 1, 12)$. -/
theorem theorem_four_counterexample :
    HasReciprocalProperty 51 68 85 2 1 12 ∧
      ¬ HasReciprocalProperty 612 816 1020 2 1 12 := by
  refine ⟨?_, ?_⟩
  · rw [hasReciprocalProperty_iff_eq_four]
    refine ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by norm_num⟩
  · rw [hasReciprocalProperty_iff_eq_four]
    rintro ⟨_, _, _, _, _, _, _, _, heq⟩
    norm_num at heq

/-- **Theorem 4 (repaired)**: for a Pythagorean triple $(a, b, c)$ with Euclid parameters
$(d, m, n)$ satisfying $n \not\equiv 0 \pmod 3$ and $m \not\equiv n \pmod 3$, $(a, b, c)$ has
$R(2, 1, l)$ if and only if $d = t (3 m^2 + n^2 + 2 m n)$ and $l = t (2 m n) (m^2 - n^2)$
for some positive integer $t$. -/
theorem theorem_four_repaired {a b c l d m n : ℤ}
    (hd : 0 < d) (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1)
    (hn3 : n % 3 ≠ 0) (hmn3 : m % 3 ≠ n % 3)
    (hab : (a = d * (m ^ 2 - n ^ 2) ∧ b = d * (2 * m * n)) ∨
      (a = d * (2 * m * n) ∧ b = d * (m ^ 2 - n ^ 2)))
    (hc : c = d * (m ^ 2 + n ^ 2)) :
    HasReciprocalProperty a b c 2 1 l ↔
      ∃ t : ℤ, 0 < t ∧
        d = t * (3 * m ^ 2 + n ^ 2 + 2 * m * n) ∧
        l = t * (2 * m * n) * (m ^ 2 - n ^ 2) := by
  rw [key_equation_iff hd hn hnm hcop hpar hab hc]
  have hm_pos : 0 < m := lt_trans hn hnm
  have hmn_pos : 0 < m ^ 2 - n ^ 2 := by nlinarith
  have hB_pos : 0 < 2 * m * n * (m ^ 2 - n ^ 2) := by positivity
  have hA_pos : 0 < 3 * m ^ 2 + n ^ 2 + 2 * m * n := by nlinarith
  constructor
  · rintro ⟨_, _, hl, _, heq⟩
    have heq' : l * (3 * m ^ 2 + n ^ 2 + 2 * m * n) = d * (2 * m * n * (m ^ 2 - n ^ 2)) := by
      linarith
    have hcop_AB : Int.gcd (2 * m * n * (m ^ 2 - n ^ 2)) (3 * m ^ 2 + n ^ 2 + 2 * m * n) = 1 := by
      rw [Int.gcd_comm]
      exact coprime_three_sq_add_sq_add_two_mul hcop hpar hn3 hmn3
    have hdvd_l : 2 * m * n * (m ^ 2 - n ^ 2) ∣ l :=
      euclid_lemma hB_pos hA_pos hl ⟨d, by linarith⟩ hcop_AB
    obtain ⟨t, ht⟩ := hdvd_l
    have ht_pos : 0 < t := pos_of_mul_pos_right (ht ▸ hl) hB_pos.le
    refine ⟨t, ht_pos, ?_, by linarith⟩
    apply mul_left_cancel₀ hB_pos.ne'
    calc
      (2 * m * n * (m ^ 2 - n ^ 2)) * d
        = d * (2 * m * n * (m ^ 2 - n ^ 2)) := by ring
      _ = l * (3 * m ^ 2 + n ^ 2 + 2 * m * n) := heq'.symm
      _ = (2 * m * n * (m ^ 2 - n ^ 2)) * (t * (3 * m ^ 2 + n ^ 2 + 2 * m * n)) := by
          rw [ht]; ring
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨by decide, by decide, by positivity, Int.gcd_one_left _, ?_⟩
    ring

/-- **Theorem 5 counterexample**: $(v, k, l) = (13, 12, 2)$ belongs to Group 2 ($t = 2 \ge 0$),
yet $(3, 4, 5)$ does not have $R(13, 12, 2)$ because $\gcd(12, 2) = 2 \ne 1$. -/
theorem theorem_five_counterexample :
    InSixGroups 13 12 2 ∧ ¬ HasReciprocalProperty 3 4 5 13 12 2 := by
  refine ⟨⟨2, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
  rw [hasReciprocalProperty_iff]
  rintro ⟨_, _, _, _, _, _, _, hcop, _⟩
  norm_num at hcop

/-- Helper lemma: positive integer divisors of $12$ are $1, 2, 3, 4, 6$, or $12$. -/
private lemma pos_dvd_twelve_cases {l : ℤ} (hl : 0 < l) (hdvd : l ∣ 12) :
    l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 6 ∨ l = 12 := by
  have hle : l ≤ 12 := Int.le_of_dvd (by decide) hdvd
  obtain ⟨q, hq⟩ := hdvd
  interval_cases l <;> omega

/-- **Theorem 5 (repaired)**: the Pythagorean triple $(3, 4, 5)$ has the reciprocal property
$R(v, k, l)$ if and only if $(v, k, l)$ belongs to one of the six groups (`InSixGroups v k l`)
and satisfies $\gcd(k, l) = 1$. -/
theorem theorem_five_repaired (v k l : ℤ) :
    HasReciprocalProperty 3 4 5 v k l ↔ InSixGroups v k l ∧ Int.gcd k l = 1 := by
  have hab : (3 : ℤ) = 1 * (2 ^ 2 - 1 ^ 2) ∧ (4 : ℤ) = 1 * (2 * 2 * 1) ∨
      (3 : ℤ) = 1 * (2 * 2 * 1) ∧ (4 : ℤ) = 1 * (2 ^ 2 - 1 ^ 2) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  rw [key_equation_iff (d := 1) (m := 2) (n := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) hab (by norm_num)]
  constructor
  · rintro ⟨hv, hk, hl, hcop, heq⟩
    have hcop_lk : Int.gcd l k = 1 := by
      rw [Int.gcd_comm]
      exact hcop
    have hdvd12 : l ∣ 12 := euclid_lemma hl hk (by decide) ⟨7 + 5 * v, by linarith⟩ hcop_lk
    refine ⟨?_, hcop⟩
    rcases pos_dvd_twelve_cases hl hdvd12 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hlin : (-5 : ℤ) * v + 12 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 12) (C := 7) (x₀ := 1) (y₀ := 1)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inl ⟨hv_eq, hk_eq, rfl⟩⟩
    · have hlin : (-5 : ℤ) * v + 6 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 6) (C := 7) (x₀ := 1) (y₀ := 2)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inr (Or.inl ⟨hv_eq, hk_eq, rfl⟩)⟩
    · have hlin : (-5 : ℤ) * v + 4 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 4) (C := 7) (x₀ := 1) (y₀ := 3)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inr (Or.inr (Or.inl ⟨hv_eq, hk_eq, rfl⟩))⟩
    · have hlin : (-5 : ℤ) * v + 3 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 3) (C := 7) (x₀ := 1) (y₀ := 4)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hv_eq, hk_eq, rfl⟩)))⟩
    · have hlin : (-5 : ℤ) * v + 2 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 2) (C := 7) (x₀ := 1) (y₀ := 6)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv_eq, hk_eq, rfl⟩))))⟩
    · have hlin : (-5 : ℤ) * v + 1 * k = 7 := by linarith
      obtain ⟨t, hv_eq, hk_eq⟩ :=
        (linear_diophantine_solution_iff (A := -5) (B := 1) (C := 7) (x₀ := 1) (y₀ := 12)
          (Or.inl (by decide)) (by norm_num)).mp hlin
      norm_num at hv_eq hk_eq
      exact ⟨t, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv_eq, hk_eq, rfl⟩))))⟩
  · rintro ⟨⟨t, ht, hgrp⟩, hcop⟩
    rcases hgrp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨by omega, by omega, by omega, hcop, by ring⟩

/-- Helper lemma: if $\gcd(5, l) = 1$, then $\gcd(l + 5 t, l) = \gcd(t, l)$. -/
private lemma gcd_add_five_mul_eq {l : ℤ} (h5 : Int.gcd 5 l = 1) (t : ℤ) :
    Int.gcd (l + 5 * t) l = Int.gcd t l := by
  have h1 : Int.gcd (l + 5 * t) l = Int.gcd (5 * t) l := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hd1 : (Int.gcd (l + 5 * t) l : ℤ) ∣ l + 5 * t := Int.gcd_dvd_left _ _
      have hd2 : (Int.gcd (l + 5 * t) l : ℤ) ∣ l := Int.gcd_dvd_right _ _
      obtain ⟨u1, hu1⟩ := hd1
      obtain ⟨u2, hu2⟩ := hd2
      exact Int.ofNat_dvd_left.mp ⟨u1 - u2, by linear_combination hu1 - hu2⟩
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hd1 : (Int.gcd (5 * t) l : ℤ) ∣ 5 * t := Int.gcd_dvd_left _ _
      have hd2 : (Int.gcd (5 * t) l : ℤ) ∣ l := Int.gcd_dvd_right _ _
      obtain ⟨u1, hu1⟩ := hd1
      obtain ⟨u2, hu2⟩ := hd2
      exact Int.ofNat_dvd_left.mp ⟨u2 + u1, by linear_combination hu2 + hu1⟩
  rw [h1]
  have hcop5 : Nat.Coprime 5 l.natAbs := h5
  have h2 : (5 * t).natAbs.gcd l.natAbs = t.natAbs.gcd l.natAbs := by
    rw [Int.natAbs_mul]
    exact hcop5.gcd_mul_left_cancel t.natAbs
  exact h2

/-- **Theorem 5 (explicit coprime form)**: the Pythagorean triple $(3, 4, 5)$ has $R(v, k, l)$ if
and only if $(v, k, l)$ belongs to one of the six groups with $t \ge 0$ and $\gcd(t, l) = 1$. -/
theorem theorem_five_explicit (v k l : ℤ) :
    HasReciprocalProperty 3 4 5 v k l ↔ InSixGroupsCoprime v k l := by
  rw [theorem_five_repaired]
  constructor
  · rintro ⟨⟨t, ht, hgrp⟩, hcop⟩
    refine ⟨t, ht, ?_⟩
    rcases hgrp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [gcd_add_five_mul_eq (by decide)] at hcop
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hcop⟩)
    · rw [gcd_add_five_mul_eq (by decide)] at hcop
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hcop⟩))
    · rw [gcd_add_five_mul_eq (by decide)] at hcop
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hcop⟩)))
    · rw [gcd_add_five_mul_eq (by decide)] at hcop
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hcop⟩))))
    · rw [gcd_add_five_mul_eq (by decide)] at hcop
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hcop⟩))))
  · rintro ⟨t, ht, hgrp⟩
    rcases hgrp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hcop⟩ | ⟨rfl, rfl, rfl, hcop⟩ |
      ⟨rfl, rfl, rfl, hcop⟩ | ⟨rfl, rfl, rfl, hcop⟩ | ⟨rfl, rfl, rfl, hcop⟩
    · exact ⟨⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩, Int.gcd_one_right _⟩
    · refine ⟨⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
      rwa [gcd_add_five_mul_eq (by decide)]
    · refine ⟨⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩, ?_⟩
      rwa [gcd_add_five_mul_eq (by decide)]
    · refine ⟨⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩, ?_⟩
      rwa [gcd_add_five_mul_eq (by decide)]
    · refine ⟨⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩, ?_⟩
      rwa [gcd_add_five_mul_eq (by decide)]
    · refine ⟨⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩, ?_⟩
      rwa [gcd_add_five_mul_eq (by decide)]

/-- Concrete Group 2 witness ($t = 1$): $(3, 4, 5)$ has $R(7, 7, 2)$. -/
theorem hasReciprocalProperty_three_four_five_group2 :
    HasReciprocalProperty 3 4 5 7 7 2 :=
  (theorem_five_explicit 7 7 2).mpr ⟨1, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, by decide⟩)⟩

/-- Concrete Group 3 witness ($t = 1$): $(3, 4, 5)$ has $R(5, 8, 3)$. -/
theorem hasReciprocalProperty_three_four_five_group3 :
    HasReciprocalProperty 3 4 5 5 8 3 :=
  (theorem_five_explicit 5 8 3).mpr
    ⟨1, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by decide⟩))⟩

/-- Concrete Group 4 witness ($t = 1$): $(3, 4, 5)$ has $R(4, 9, 4)$. -/
theorem hasReciprocalProperty_three_four_five_group4 :
    HasReciprocalProperty 3 4 5 4 9 4 :=
  (theorem_five_explicit 4 9 4).mpr
    ⟨1, by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by decide⟩)))⟩

/-- Concrete Group 5 witness ($t = 1$): $(3, 4, 5)$ has $R(3, 11, 6)$. -/
theorem hasReciprocalProperty_three_four_five_group5 :
    HasReciprocalProperty 3 4 5 3 11 6 :=
  (theorem_five_explicit 3 11 6).mpr
    ⟨1, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by decide⟩))))⟩

/-- Concrete Group 6 witness ($t = 1$): $(3, 4, 5)$ has $R(2, 17, 12)$. -/
theorem hasReciprocalProperty_three_four_five_group6 :
    HasReciprocalProperty 3 4 5 2 17 12 :=
  (theorem_five_explicit 2 17 12).mpr
    ⟨1, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by decide⟩))))⟩

end Papers.arxiv_1110_0217
