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

public import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocal Properties of Pythagorean Triangles: Number-Theoretic Preliminaries

This module formalizes Section 3 of `arXiv:1110.0217v1`: Euclid's lemma for positive integers,
the coprimality of $3 r^2 + q^2 + 2 r q$ and $2 r q (r^2 - q^2)$ under parity and modulo-$3$
hypotheses, and the solvability and general parametric solution of two-variable linear
Diophantine equations $A x + B y = C$.

## Main declarations

- `Papers.arxiv_1110_0217.euclid_lemma`: Euclid's lemma for positive integers (Lemma 1).
- `Papers.arxiv_1110_0217.coprime_three_sq_add_sq_add_two_mul`: coprimality of
  $3 r^2 + q^2 + 2 r q$ and $2 r q (r^2 - q^2)$ (Lemma 2).
- `Papers.arxiv_1110_0217.linear_diophantine_no_solution`: non-existence of integer solutions to
  $A x + B y = C$ when $\gcd(A, B) \nmid C$ (Theorem 1(i)).
- `Papers.arxiv_1110_0217.linear_diophantine_solution_iff`: parametric description of all
  integer solutions to $A x + B y = C$ from a particular solution $(x_0, y_0)$ (Theorem 1(ii)).
- `Papers.arxiv_1110_0217.linear_diophantine_exists_particular`: existence of a particular
  integer solution when $\gcd(A, B) \mid C$ (Theorem 1(ii) / Remark).

## Source correspondence

- `main.tex` (`arXiv:1110.0217v1`):
  - Lemma 1 (`main.tex:105-109`): `euclid_lemma`.
  - Lemma 2 (`main.tex:111-119`, proof `main.tex:121-160`): `coprime_three_sq_add_sq_add_two_mul`.
  - Theorem 1 (`main.tex:164-177`) and Remark (`main.tex:490-493`):
    `linear_diophantine_no_solution`, `linear_diophantine_solution_iff`,
    `linear_diophantine_exists_particular`.

## Formalization notes

- No statement discrepancies for Section 3.
-/

public section

namespace Papers.arxiv_1110_0217

/-- **Euclid's lemma** (Lemma 1): if $\alpha, \beta, \gamma$ are positive integers such that
$\alpha \mid \beta \gamma$ and $\gcd(\alpha, \beta) = 1$, then $\alpha \mid \gamma$. -/
theorem euclid_lemma {α β γ : ℤ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hdvd : α ∣ β * γ) (hcop : Int.gcd α β = 1) : α ∣ γ := by
  have hdvd' : (α.natAbs : ℤ) ∣ (β.natAbs : ℤ) * (γ.natAbs : ℤ) := by
    rwa [Int.natAbs_of_nonneg hα.le, Int.natAbs_of_nonneg hβ.le, Int.natAbs_of_nonneg hγ.le]
  have hdvd_nat : α.natAbs ∣ β.natAbs * γ.natAbs := by
    exact_mod_cast hdvd'
  have hres_nat : α.natAbs ∣ γ.natAbs :=
    Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd_nat
  have hres_int : (α.natAbs : ℤ) ∣ (γ.natAbs : ℤ) := Int.ofNat_dvd.mpr hres_nat
  rwa [Int.natAbs_of_nonneg hα.le, Int.natAbs_of_nonneg hγ.le] at hres_int

/-- Helper lemma: if $\gcd(a, b) = 1$ in $\mathbb{Z}$ and $a \mid b c$, then $a \mid c$. -/
private lemma dvd_of_gcd_eq_one_dvd_mul {a b c : ℤ}
    (hcop : Int.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨u, hu⟩ := hdvd
  have hbez : (1 : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := by
    have h := Int.gcd_eq_gcd_ab a b
    omega
  refine ⟨c * Int.gcdA a b + u * Int.gcdB a b, ?_⟩
  calc
    c = c * (a * Int.gcdA a b + b * Int.gcdB a b) := by rw [← hbez, mul_one]
    _ = a * (c * Int.gcdA a b) + (b * c) * Int.gcdB a b := by ring
    _ = a * (c * Int.gcdA a b + u * Int.gcdB a b) := by rw [hu]; ring

/-- Helper lemma: divisibility of a difference in $\mathbb{Z}$. -/
private lemma int_dvd_sub {d x y : ℤ} (hx : d ∣ x) (hy : d ∣ y) : d ∣ x - y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by ring⟩

/-- **Lemma 2**: if $q$ and $r$ are relatively prime integers of opposite parities with
$q \not\equiv 0 \pmod 3$ and $r \not\equiv q \pmod 3$, then
$\gcd(3 r^2 + q^2 + 2 r q,\, 2 r q (r^2 - q^2)) = 1$. -/
theorem coprime_three_sq_add_sq_add_two_mul {q r : ℤ}
    (hcop : Int.gcd r q = 1) (hpar : (r + q) % 2 = 1)
    (hq3 : q % 3 ≠ 0) (hrq3 : r % 3 ≠ q % 3) :
    Int.gcd (3 * r ^ 2 + q ^ 2 + 2 * r * q) (2 * r * q * (r ^ 2 - q ^ 2)) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (3 * r ^ 2 + q ^ 2 + 2 * r * q).natAbs :=
    Nat.dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (2 * r * q * (r ^ 2 - q ^ 2)).natAbs :=
    Nat.dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hp1' : (p : ℤ) ∣ 3 * r ^ 2 + q ^ 2 + 2 * r * q := Int.ofNat_dvd_left.mpr hp1
  have hp2' : (p : ℤ) ∣ 2 * r * q * (r ^ 2 - q ^ 2) := Int.ofNat_dvd_left.mpr hp2
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hp1'
    obtain ⟨m, hm⟩ : ∃ m : ℤ, r + q = 2 * m + 1 := ⟨(r + q) / 2, by omega⟩
    have hid : 3 * r ^ 2 + q ^ 2 + 2 * r * q = 2 * (2 * m ^ 2 + 2 * m + r ^ 2) + 1 := by
      calc
        3 * r ^ 2 + q ^ 2 + 2 * r * q = (r + q) ^ 2 + 2 * r ^ 2 := by ring
        _ = (2 * m + 1) ^ 2 + 2 * r ^ 2 := by rw [hm]
        _ = 2 * (2 * m ^ 2 + 2 * m + r ^ 2) + 1 := by ring
    omega
  have hp_not_dvd_two : ¬ ((p : ℤ) ∣ 2) := by
    intro h2
    have h2' : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
    have hge : 2 ≤ p := hp.two_le
    omega
  have h_dvd_q_contra : (p : ℤ) ∣ q → False := by
    intro hpq
    have h3r2 : (p : ℤ) ∣ 3 * r ^ 2 := by
      have hid : 3 * r ^ 2 = (3 * r ^ 2 + q ^ 2 + 2 * r * q) - q * (q + 2 * r) := by ring
      rw [hid]
      exact int_dvd_sub hp1' (dvd_mul_of_dvd_left hpq _)
    rcases hp_prime.dvd_or_dvd h3r2 with hp3 | hpr2
    · have hp3_nat : p ∣ 3 := Int.ofNat_dvd.mp hp3
      have hp_eq_3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3_nat
      subst hp_eq_3
      obtain ⟨k, hk⟩ := hpq
      omega
    · have hpr : (p : ℤ) ∣ r := hp_prime.dvd_of_dvd_pow hpr2
      have hpgcd : p ∣ Int.gcd r q := Int.dvd_gcd hpr hpq
      rw [hcop] at hpgcd
      exact hp.not_dvd_one hpgcd
  have h_dvd_r_contra : (p : ℤ) ∣ r → False := by
    intro hpr
    have hpq2 : (p : ℤ) ∣ q ^ 2 := by
      have hid : q ^ 2 = (3 * r ^ 2 + q ^ 2 + 2 * r * q) - r * (3 * r + 2 * q) := by ring
      rw [hid]
      exact int_dvd_sub hp1' (dvd_mul_of_dvd_left hpr _)
    exact h_dvd_q_contra (hp_prime.dvd_of_dvd_pow hpq2)
  have hfac : 2 * r * q * (r ^ 2 - q ^ 2) = ((2 * r) * q) * ((r - q) * (r + q)) := by ring
  rw [hfac] at hp2'
  rcases hp_prime.dvd_or_dvd hp2' with hp2rq | hprq
  · rcases hp_prime.dvd_or_dvd hp2rq with hp2r | hpq
    · rcases hp_prime.dvd_or_dvd hp2r with hp2 | hpr
      · exact hp_not_dvd_two hp2
      · exact h_dvd_r_contra hpr
    · exact h_dvd_q_contra hpq
  · rcases hp_prime.dvd_or_dvd hprq with hsub | hadd
    · have hp6q2 : (p : ℤ) ∣ 2 * (3 * q ^ 2) := by
        have hid : 2 * (3 * q ^ 2) =
            (3 * r ^ 2 + q ^ 2 + 2 * r * q) - (r - q) * (3 * r + 5 * q) := by ring
        rw [hid]
        exact int_dvd_sub hp1' (dvd_mul_of_dvd_left hsub _)
      have hp3q2 : (p : ℤ) ∣ 3 * q ^ 2 :=
        (hp_prime.dvd_or_dvd hp6q2).resolve_left hp_not_dvd_two
      rcases hp_prime.dvd_or_dvd hp3q2 with hp3 | hpq2
      · have hp3_nat : p ∣ 3 := Int.ofNat_dvd.mp hp3
        have hp_eq_3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3_nat
        subst hp_eq_3
        obtain ⟨k, hk⟩ := hsub
        omega
      · exact h_dvd_q_contra (hp_prime.dvd_of_dvd_pow hpq2)
    · have hp2q2 : (p : ℤ) ∣ 2 * q ^ 2 := by
        have hid : 2 * q ^ 2 =
            (3 * r ^ 2 + q ^ 2 + 2 * r * q) - (r + q) * (3 * r - q) := by ring
        rw [hid]
        exact int_dvd_sub hp1' (dvd_mul_of_dvd_left hadd _)
      have hpq2 : (p : ℤ) ∣ q ^ 2 :=
        (hp_prime.dvd_or_dvd hp2q2).resolve_left hp_not_dvd_two
      exact h_dvd_q_contra (hp_prime.dvd_of_dvd_pow hpq2)

/-- **Theorem 1(i)**: if $A, B$ are integers not both zero and $\gcd(A, B) \nmid C$, then
$A x + B y = C$ has no integer solution. -/
theorem linear_diophantine_no_solution {A B C : ℤ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (hndvd : ¬ ((Int.gcd A B : ℤ) ∣ C)) (x y : ℤ) :
    A * x + B * y ≠ C := by
  intro heq
  have hg_pos : 0 < Int.gcd A B := by
    rcases hAB with hA | hB
    · exact Int.gcd_pos_of_ne_zero_left B hA
    · exact Int.gcd_pos_of_ne_zero_right A hB
  set D : ℤ := (Int.gcd A B : ℤ) with hD_def
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left A B
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right A B
  rw [← hD_def] at hu hv
  have hdvd : D ∣ C := by
    refine ⟨u * x + v * y, ?_⟩
    calc
      C = A * x + B * y := heq.symm
      _ = (D * u) * x + (D * v) * y := by rw [hu, hv]
      _ = D * (u * x + v * y) := by ring
  exact hndvd hdvd

/-- **Theorem 1(ii) (particular solution)**: if $A, B$ are integers not both zero and
$\gcd(A, B) \mid C$, then $A x + B y = C$ admits at least one integer solution $(x_0, y_0)$. -/
theorem linear_diophantine_exists_particular {A B C : ℤ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (hdvd : (Int.gcd A B : ℤ) ∣ C) :
    ∃ x₀ y₀ : ℤ, A * x₀ + B * y₀ = C := by
  have hg_pos : 0 < Int.gcd A B := by
    rcases hAB with hA | hB
    · exact Int.gcd_pos_of_ne_zero_left B hA
    · exact Int.gcd_pos_of_ne_zero_right A hB
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨Int.gcdA A B * k, Int.gcdB A B * k, ?_⟩
  have hbez : (Int.gcd A B : ℤ) = A * Int.gcdA A B + B * Int.gcdB A B := Int.gcd_eq_gcd_ab A B
  calc
    A * (Int.gcdA A B * k) + B * (Int.gcdB A B * k)
      = (A * Int.gcdA A B + B * Int.gcdB A B) * k := by ring
    _ = (Int.gcd A B : ℤ) * k := by rw [← hbez]

/-- **Theorem 1(ii) (general solution)**: if $A, B$ are integers not both zero,
$D = \gcd(A, B)$, and $(x_0, y_0)$ is a particular integer solution of $A x + B y = C$,
then $(x, y)$ is an integer solution if and only if
$x = x_0 + (B / D) t$ and $y = y_0 - (A / D) t$ for some $t \in \mathbb{Z}$. -/
theorem linear_diophantine_solution_iff {A B C x₀ y₀ x y : ℤ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (h₀ : A * x₀ + B * y₀ = C) :
    A * x + B * y = C ↔
      ∃ t : ℤ, x = x₀ + (B / (Int.gcd A B : ℤ)) * t ∧
        y = y₀ - (A / (Int.gcd A B : ℤ)) * t := by
  have hg_pos : 0 < Int.gcd A B := by
    rcases hAB with hA | hB
    · exact Int.gcd_pos_of_ne_zero_left B hA
    · exact Int.gcd_pos_of_ne_zero_right A hB
  set D : ℤ := (Int.gcd A B : ℤ) with hD_def
  have hD_ne : D ≠ 0 := by
    rw [hD_def]
    exact_mod_cast hg_pos.ne'
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left A B
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right A B
  rw [← hD_def] at ha' hb'
  have hdivA : A / D = a' := by
    rw [ha', Int.mul_ediv_cancel_left a' hD_ne]
  have hdivB : B / D = b' := by
    rw [hb', Int.mul_ediv_cancel_left b' hD_ne]
  rw [hdivA, hdivB]
  have hcop_ab : Int.gcd a' b' = 1 := by
    set uA : ℤ := Int.gcdA A B
    set uB : ℤ := Int.gcdB A B
    have hbez : D = A * uA + B * uB := Int.gcd_eq_gcd_ab A B
    rw [ha', hb'] at hbez
    have h1 : (1 : ℤ) = a' * uA + b' * uB := by
      apply mul_left_cancel₀ hD_ne
      linarith
    set g : ℤ := (Int.gcd a' b' : ℤ) with hg_def
    obtain ⟨g1, hg1⟩ := Int.gcd_dvd_left a' b'
    obtain ⟨g2, hg2⟩ := Int.gcd_dvd_right a' b'
    rw [← hg_def] at hg1 hg2
    have hdvd_g : g ∣ 1 := by
      refine ⟨g1 * uA + g2 * uB, ?_⟩
      calc
        (1 : ℤ) = a' * uA + b' * uB := h1
        _ = (g * g1) * uA + (g * g2) * uB := by rw [hg1, hg2]
        _ = g * (g1 * uA + g2 * uB) := by ring
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd_g)
  have hcop_ba : Int.gcd b' a' = 1 := by
    rw [Int.gcd_comm]
    exact hcop_ab
  constructor
  · intro heq
    have hrel : a' * (x - x₀) = b' * (y₀ - y) := by
      apply mul_left_cancel₀ hD_ne
      calc
        D * (a' * (x - x₀)) = A * x - A * x₀ := by rw [ha']; ring
        _ = B * y₀ - B * y := by linarith
        _ = D * (b' * (y₀ - y)) := by rw [hb']; ring
    by_cases hb0 : b' = 0
    · subst hb0
      simp only [Int.gcd_zero_right] at hcop_ab
      have ha_ne : a' ≠ 0 := by
        intro ha0
        simp [ha0] at hcop_ab
      have hx_eq : x = x₀ := by
        have hax : a' * (x - x₀) = 0 := by simpa using hrel
        have hx0 : x - x₀ = 0 := (mul_eq_zero.mp hax).resolve_left ha_ne
        linarith
      have ha_sq : a' * a' = 1 := by
        have habs : a'.natAbs * a'.natAbs = 1 := by simp [hcop_ab]
        have hsq : ((a'.natAbs : ℤ) * (a'.natAbs : ℤ)) = 1 := by exact_mod_cast habs
        rcases Int.natAbs_eq a' with hpos_a | hneg_a
        · calc
            a' * a' = (a'.natAbs : ℤ) * (a'.natAbs : ℤ) := by rw [← hpos_a]
            _ = 1 := hsq
        · calc
            a' * a' = (-(a'.natAbs : ℤ)) * (-(a'.natAbs : ℤ)) := by rw [← hneg_a]
            _ = (a'.natAbs : ℤ) * (a'.natAbs : ℤ) := by ring
            _ = 1 := hsq
      refine ⟨a' * (y₀ - y), by linarith, ?_⟩
      symm
      calc
        y₀ - a' * (a' * (y₀ - y)) = y₀ - (a' * a') * (y₀ - y) := by ring
        _ = y := by rw [ha_sq]; ring
    · have hb_dvd : b' ∣ x - x₀ :=
        dvd_of_gcd_eq_one_dvd_mul hcop_ba ⟨y₀ - y, hrel⟩
      obtain ⟨t, ht⟩ := hb_dvd
      refine ⟨t, by linarith, ?_⟩
      have hyt : y₀ - y = a' * t := by
        apply mul_left_cancel₀ hb0
        calc
          b' * (y₀ - y) = a' * (x - x₀) := hrel.symm
          _ = a' * (b' * t) := by rw [ht]
          _ = b' * (a' * t) := by ring
      linarith
  · rintro ⟨t, hx, hy⟩
    calc
      A * x + B * y = (D * a') * (x₀ + b' * t) + (D * b') * (y₀ - a' * t) := by
        rw [ha', hb', hx, hy]
      _ = (D * a') * x₀ + (D * b') * y₀ := by ring
      _ = A * x₀ + B * y₀ := by rw [← ha', ← hb']
      _ = C := h₀

end Papers.arxiv_1110_0217
