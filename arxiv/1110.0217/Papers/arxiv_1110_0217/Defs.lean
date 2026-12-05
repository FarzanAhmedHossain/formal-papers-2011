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

public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Data.Rat.Defs
public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocal Properties of Pythagorean Triangles: Core Definitions and Key Equation

This module defines the altitude to the hypotenuse of a right triangle with integer sides,
the reciprocal property $R(v, k, l)$ of a positive Pythagorean triple, the Euclid parametric
characterization of positive Pythagorean triples, the six parameter families for $(3, 4, 5)$,
and the algebraic key equation relating $R(v, k, l)$ to the Euclid generators $(d, m, n)$.

## Main declarations

- `Papers.arxiv_1110_0217.hypotenuseAltitude`: the altitude $h = a b / c$ to the hypotenuse $c$.
- `Papers.arxiv_1110_0217.HasReciprocalProperty`: the reciprocal property $R(v, k, l)$ for
  a positive Pythagorean triple $(a, b, c)$ and positive integers $v, k, l$ with $\gcd(k, l) = 1$.
- `Papers.arxiv_1110_0217.pos_pythagoreanTriple_iff_euclid`: bidirectional Euclid parametric
  characterization of positive Pythagorean triples.
- `Papers.arxiv_1110_0217.key_equation_iff`: equivalence between $R(v, k, l)$ and the
  generator equation $l ((v + 1) m^2 + (v - 1) n^2 + 2 m n) = d k (2 m n) (m^2 - n^2)$.
- `Papers.arxiv_1110_0217.InSixGroups`: membership of $(v, k, l)$ in one of the six integer
  parameter families for the triple $(3, 4, 5)$.

## Source correspondence

- `main.tex` (`arXiv:1110.0217v1`):
  - Definition 1 (`main.tex:60-69`): `HasReciprocalProperty`.
  - Definition 2 and Equation (1) (`main.tex:92-99`): `pos_pythagoreanTriple_iff_euclid`.
  - Equations (2)–(5) (`main.tex:186-215`): `hypotenuseAltitude`,
    `hasReciprocalProperty_iff_eq_four`, `key_equation_iff`.

## Formalization notes

- Theorem 4 (`main.tex:375-392`) retains an extra factor $(2 m n)(m^2 - n^2)$ in
  $d = t (3 m^2 + n^2 + 2 m n)$.
- Theorem 5 (`main.tex:414-430`) omits the coprimality condition $\gcd(k, l) = 1$ (Definition 1).
- See `Papers/arxiv_1110_0217/README.md` (`## Formalization Notes`) for counterexamples and sharp
  repairs.
-/

public section

namespace Papers.arxiv_1110_0217

/-- The altitude $h = a b / c$ to the hypotenuse of a right triangle with legs $a, b$ and
hypotenuse $c$, valued in $\mathbb{Q}$. -/
@[expose] def hypotenuseAltitude (a b c : ℤ) : ℚ :=
  (a : ℚ) * (b : ℚ) / (c : ℚ)

/-- Defining formula for `hypotenuseAltitude`. -/
theorem hypotenuseAltitude_def (a b c : ℤ) :
    hypotenuseAltitude a b c = (a : ℚ) * (b : ℚ) / (c : ℚ) :=
  rfl

/-- Swapping the two legs leaves `hypotenuseAltitude` unchanged. -/
theorem hypotenuseAltitude_comm (a b c : ℤ) :
    hypotenuseAltitude b a c = hypotenuseAltitude a b c := by
  simp only [hypotenuseAltitude, mul_comm]

/-- The altitude to the hypotenuse is strictly positive when $a, b, c > 0$. -/
theorem hypotenuseAltitude_pos {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < hypotenuseAltitude a b c := by
  have ha' : (0 : ℚ) < a := Int.cast_pos.mpr ha
  have hb' : (0 : ℚ) < b := Int.cast_pos.mpr hb
  have hc' : (0 : ℚ) < c := Int.cast_pos.mpr hc
  rw [hypotenuseAltitude_def]
  positivity

/-- For the $(3, 4, 5)$ triangle, the altitude to the hypotenuse is $12 / 5$. -/
@[simp]
theorem hypotenuseAltitude_three_four_five :
    hypotenuseAltitude 3 4 5 = 12 / 5 := by
  norm_num [hypotenuseAltitude]

/-- A positive Pythagorean triple $(a, b, c)$ has the reciprocal property $R(v, k, l)$ if
$a, b, c, v, k, l$ are positive integers, $\gcd(k, l) = 1$, and
$\frac{1}{a} + \frac{1}{b} + \frac{v}{h} = \frac{k}{l}$, where $h = a b / c$ is the altitude
to the hypotenuse. -/
@[expose] def HasReciprocalProperty (a b c v k l : ℤ) : Prop :=
  PythagoreanTriple a b c ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < v ∧ 0 < k ∧ 0 < l ∧
    Int.gcd k l = 1 ∧
    (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (v : ℚ) / hypotenuseAltitude a b c =
      (k : ℚ) / (l : ℚ)

/-- Defining equation for `HasReciprocalProperty`. -/
theorem hasReciprocalProperty_def (a b c v k l : ℤ) :
    HasReciprocalProperty a b c v k l =
      (PythagoreanTriple a b c ∧
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < v ∧ 0 < k ∧ 0 < l ∧
        Int.gcd k l = 1 ∧
        (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (v : ℚ) / hypotenuseAltitude a b c =
          (k : ℚ) / (l : ℚ)) :=
  rfl

/-- Unfolding equivalence for `HasReciprocalProperty`. -/
@[simp]
theorem hasReciprocalProperty_iff {a b c v k l : ℤ} :
    HasReciprocalProperty a b c v k l ↔
      PythagoreanTriple a b c ∧
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < v ∧ 0 < k ∧ 0 < l ∧
        Int.gcd k l = 1 ∧
        (1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (v : ℚ) / hypotenuseAltitude a b c =
          (k : ℚ) / (l : ℚ) :=
  Iff.rfl

/-- Swapping the two legs preserves `HasReciprocalProperty`. -/
theorem HasReciprocalProperty.symm {a b c v k l : ℤ}
    (h : HasReciprocalProperty a b c v k l) :
    HasReciprocalProperty b a c v k l := by
  rcases h with ⟨hpt, ha, hb, hc, hv, hk, hl, hcop, heq⟩
  refine ⟨hpt.symm, hb, ha, hc, hv, hk, hl, hcop, ?_⟩
  rw [hypotenuseAltitude_comm, add_comm ((1 : ℚ) / (b : ℚ)) ((1 : ℚ) / (a : ℚ))]
  exact heq

/-- Leg-swap equivalence for `HasReciprocalProperty`. -/
theorem hasReciprocalProperty_comm {a b c v k l : ℤ} :
    HasReciprocalProperty a b c v k l ↔ HasReciprocalProperty b a c v k l :=
  ⟨HasReciprocalProperty.symm, HasReciprocalProperty.symm⟩

/-- Equivalence between the rational reciprocal equation and the cleared-denominator integer
identity $l (b + a + v c) = k a b$ for positive integers $a, b, c, v, k, l$. -/
theorem reciprocal_rat_iff_int_eq {a b c v k l : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) :
    ((1 : ℚ) / (a : ℚ) + (1 : ℚ) / (b : ℚ) + (v : ℚ) / hypotenuseAltitude a b c =
        (k : ℚ) / (l : ℚ)) ↔
      l * (b + a + v * c) = k * (a * b) := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hl' : (l : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hl.ne'
  rw [hypotenuseAltitude_def]
  constructor
  · intro heq
    have hq : (l : ℚ) * ((b : ℚ) + (a : ℚ) + (v : ℚ) * (c : ℚ)) =
        (k : ℚ) * ((a : ℚ) * (b : ℚ)) := by
      field_simp at heq
      linarith
    exact_mod_cast hq
  · intro hint
    have hq : (l : ℚ) * ((b : ℚ) + (a : ℚ) + (v : ℚ) * (c : ℚ)) =
        (k : ℚ) * ((a : ℚ) * (b : ℚ)) := by
      exact_mod_cast hint
    field_simp
    linarith

/-- Integer equation characterization of `HasReciprocalProperty`: $R(v, k, l)$ holds if and only
if $(a, b, c)$ is a positive Pythagorean triple, $v, k, l > 0$, $\gcd(k, l) = 1$, and
$l (b + a + v c) = k a b$. -/
theorem hasReciprocalProperty_iff_eq_four {a b c v k l : ℤ} :
    HasReciprocalProperty a b c v k l ↔
      PythagoreanTriple a b c ∧
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < v ∧ 0 < k ∧ 0 < l ∧
        Int.gcd k l = 1 ∧
        l * (b + a + v * c) = k * (a * b) := by
  rw [hasReciprocalProperty_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun ha ↦ and_congr_right fun hb ↦
    and_congr_right fun hc ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hl ↦ and_congr_right fun _ ↦ ?_
  exact reciprocal_rat_iff_int_eq ha hb hc hl

/-- Bidirectional Euclid parametric characterization of positive Pythagorean triples:
$a^2 + b^2 = c^2$ with $a, b, c > 0$ holds if and only if there exist positive integers
$d, m, n$ with $n < m$, $\gcd(m, n) = 1$, $m + n \equiv 1 \pmod 2$, $c = d (m^2 + n^2)$,
and $\{a, b\} = \{d (m^2 - n^2), d (2 m n)\}$. -/
theorem pos_pythagoreanTriple_iff_euclid {a b c : ℤ} :
    (PythagoreanTriple a b c ∧ 0 < a ∧ 0 < b ∧ 0 < c) ↔
      ∃ d m n : ℤ,
        0 < d ∧ 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧ (m + n) % 2 = 1 ∧
          ((a = d * (m ^ 2 - n ^ 2) ∧ b = d * (2 * m * n)) ∨
            (a = d * (2 * m * n) ∧ b = d * (m ^ 2 - n ^ 2))) ∧
          c = d * (m ^ 2 + n ^ 2) := by
  constructor
  · rintro ⟨hpt, ha, hb, hc⟩
    exact hpt.exists_scaled_euclid ha hb hc
  · rintro ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, rfl⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp := PythagoreanTriple.isPosPrimitive_euclid_odd_left hn hnm hcop hpar
      exact ⟨hp.pythagoreanTriple.mul d, by nlinarith [hp.pos_left],
        by nlinarith [hp.pos_right], by nlinarith [hp.pos_hyp]⟩
    · have hp := PythagoreanTriple.isPosPrimitive_euclid_even_left hn hnm hcop hpar
      exact ⟨hp.pythagoreanTriple.mul d, by nlinarith [hp.pos_left],
        by nlinarith [hp.pos_right], by nlinarith [hp.pos_hyp]⟩

/-- Algebraic equivalence between the cleared-denominator equation $l (b + a + v c) = k a b$
and the key generator equation
$l ((v + 1) m^2 + (v - 1) n^2 + 2 m n) = d k (2 m n) (m^2 - n^2)$
when $(a, b, c)$ has Euclid parameters $(d, m, n)$ with $d > 0$. -/
theorem eq_four_iff_key_equation {a b c v k l d m n : ℤ}
    (hd : 0 < d)
    (hab : (a = d * (m ^ 2 - n ^ 2) ∧ b = d * (2 * m * n)) ∨
      (a = d * (2 * m * n) ∧ b = d * (m ^ 2 - n ^ 2)))
    (hc : c = d * (m ^ 2 + n ^ 2)) :
    l * (b + a + v * c) = k * (a * b) ↔
      l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n) =
        d * k * (2 * m * n) * (m ^ 2 - n ^ 2) := by
  have hlhs : l * (b + a + v * c) =
      d * (l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n)) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hc] <;> ring
  have hrhs : k * (a * b) = d * (d * k * (2 * m * n) * (m ^ 2 - n ^ 2)) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  rw [hlhs, hrhs]
  exact mul_right_inj' hd.ne'

/-- Key equation characterization of `HasReciprocalProperty` for a positive Pythagorean triple
with Euclid parameters $(d, m, n)$. -/
theorem key_equation_iff {a b c v k l d m n : ℤ}
    (hd : 0 < d) (hn : 0 < n) (hnm : n < m)
    (hcop : Int.gcd m n = 1) (hpar : (m + n) % 2 = 1)
    (hab : (a = d * (m ^ 2 - n ^ 2) ∧ b = d * (2 * m * n)) ∨
      (a = d * (2 * m * n) ∧ b = d * (m ^ 2 - n ^ 2)))
    (hc : c = d * (m ^ 2 + n ^ 2)) :
    HasReciprocalProperty a b c v k l ↔
      0 < v ∧ 0 < k ∧ 0 < l ∧ Int.gcd k l = 1 ∧
        l * ((v + 1) * m ^ 2 + (v - 1) * n ^ 2 + 2 * m * n) =
          d * k * (2 * m * n) * (m ^ 2 - n ^ 2) := by
  have hpos : PythagoreanTriple a b c ∧ 0 < a ∧ 0 < b ∧ 0 < c :=
    pos_pythagoreanTriple_iff_euclid.mpr ⟨d, m, n, hd, hn, hnm, hcop, hpar, hab, hc⟩
  rw [hasReciprocalProperty_iff_eq_four, eq_four_iff_key_equation hd hab hc]
  exact ⟨fun ⟨_, _, _, _, hv, hk, hl, hgcd, heq⟩ ↦ ⟨hv, hk, hl, hgcd, heq⟩,
    fun ⟨hv, hk, hl, hgcd, heq⟩ ↦
      ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2, hv, hk, hl, hgcd, heq⟩⟩

/-- Membership of $(v, k, l)$ in one of the six integer parameter families for $(3, 4, 5)$,
indexed by an integer $t \ge 0$ (Theorem 5). -/
@[expose] def InSixGroups (v k l : ℤ) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧
    ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
     (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2) ∨
     (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3) ∨
     (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4) ∨
     (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6) ∨
     (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12))

/-- Defining equation for `InSixGroups`. -/
theorem inSixGroups_def (v k l : ℤ) :
    InSixGroups v k l =
      (∃ t : ℤ, 0 ≤ t ∧
        ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
         (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2) ∨
         (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3) ∨
         (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4) ∨
         (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6) ∨
         (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12))) :=
  rfl

/-- Unfolding equivalence for `InSixGroups`. -/
@[simp]
theorem inSixGroups_iff {v k l : ℤ} :
    InSixGroups v k l ↔
      ∃ t : ℤ, 0 ≤ t ∧
        ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
         (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2) ∨
         (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3) ∨
         (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4) ∨
         (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6) ∨
         (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12)) :=
  Iff.rfl

/-- Sharp coprime refinement of `InSixGroups` requiring $\gcd(t, l) = 1$ in each of the six
parameter families for $(3, 4, 5)$. -/
@[expose] def InSixGroupsCoprime (v k l : ℤ) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧
    ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
     (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2 ∧ Int.gcd t 2 = 1) ∨
     (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3 ∧ Int.gcd t 3 = 1) ∨
     (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4 ∧ Int.gcd t 4 = 1) ∨
     (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6 ∧ Int.gcd t 6 = 1) ∨
     (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12 ∧ Int.gcd t 12 = 1))

/-- Defining equation for `InSixGroupsCoprime`. -/
theorem inSixGroupsCoprime_def (v k l : ℤ) :
    InSixGroupsCoprime v k l =
      (∃ t : ℤ, 0 ≤ t ∧
        ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
         (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2 ∧ Int.gcd t 2 = 1) ∨
         (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3 ∧ Int.gcd t 3 = 1) ∨
         (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4 ∧ Int.gcd t 4 = 1) ∨
         (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6 ∧ Int.gcd t 6 = 1) ∨
         (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12 ∧ Int.gcd t 12 = 1))) :=
  rfl

/-- Unfolding equivalence for `InSixGroupsCoprime`. -/
@[simp]
theorem inSixGroupsCoprime_iff {v k l : ℤ} :
    InSixGroupsCoprime v k l ↔
      ∃ t : ℤ, 0 ≤ t ∧
        ((v = 1 + 12 * t ∧ k = 1 + 5 * t ∧ l = 1) ∨
         (v = 1 + 6 * t ∧ k = 2 + 5 * t ∧ l = 2 ∧ Int.gcd t 2 = 1) ∨
         (v = 1 + 4 * t ∧ k = 3 + 5 * t ∧ l = 3 ∧ Int.gcd t 3 = 1) ∨
         (v = 1 + 3 * t ∧ k = 4 + 5 * t ∧ l = 4 ∧ Int.gcd t 4 = 1) ∨
         (v = 1 + 2 * t ∧ k = 6 + 5 * t ∧ l = 6 ∧ Int.gcd t 6 = 1) ∨
         (v = 1 + t ∧ k = 12 + 5 * t ∧ l = 12 ∧ Int.gcd t 12 = 1)) :=
  Iff.rfl

/-- Concrete positive witness: $(3, 4, 5)$ has the reciprocal property $R(1, 1, 1)$. -/
theorem hasReciprocalProperty_three_four_five_one_one_one :
    HasReciprocalProperty 3 4 5 1 1 1 := by
  rw [hasReciprocalProperty_iff_eq_four]
  refine ⟨by norm_num [PythagoreanTriple], by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by norm_num⟩

/-- Concrete positive witness with swapped legs: $(4, 3, 5)$ has $R(1, 1, 1)$. -/
theorem hasReciprocalProperty_four_three_five_one_one_one :
    HasReciprocalProperty 4 3 5 1 1 1 :=
  hasReciprocalProperty_three_four_five_one_one_one.symm

/-- Concrete negative witness: $(3, 4, 5)$ does not have $R(1, 2, 2)$ because
$\gcd(2, 2) = 2 \neq 1$, even though $(1, 2, 2)$ belongs to Group 2 at $t = 0$. -/
theorem not_hasReciprocalProperty_three_four_five_one_two_two :
    ¬ HasReciprocalProperty 3 4 5 1 2 2 := by
  rw [hasReciprocalProperty_iff]
  rintro ⟨_, _, _, _, _, _, _, hcop, _⟩
  norm_num at hcop

end Papers.arxiv_1110_0217
