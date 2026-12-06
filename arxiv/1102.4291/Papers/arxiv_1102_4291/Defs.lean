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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# $\theta$-Congruent Numbers, Elliptic Curves, Root Numbers, and Mestre Bounds

This module develops the core mathematical definitions and basic structural theorems for
$\theta$-congruent numbers and their associated elliptic curves over $\mathbb{Q}$, following
Sections 1, 2, and 4.1 of Ali S. Janfada, Sajad Salami, Andrej Dujella, and Juan C. Peral,
*On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves* (`arXiv:1102.4291v2`).

## Main declarations

* `Papers.arxiv_1102_4291.IsRationalCosine`: rational cosine parameters $(r, s)$ with $0 < r$,
  $|s| < r$, and $\gcd(r, s) = 1$ representing $\cos\theta = s/r$ for $0 < \theta < \pi$,
  together with the special cases $\theta = \pi/2$, $\pi/3$, and $2\pi/3$.
* `Papers.arxiv_1102_4291.IsThetaCongruent`: definition of $\theta$-congruent numbers via
  rational-sided $\theta$-triangles of area $n \sqrt{r^2 - s^2}$, proved equivalent to the full
  Euclidean triangle-inequality and real-area formulation
  (`isThetaCongruent_iff_triangle_area`), and closed under multiplication by positive integer
  squares (`IsThetaCongruent.mul_sq`).
* `Papers.arxiv_1102_4291.curveInt` and `Papers.arxiv_1102_4291.curve`: the $\theta$-congruent
  number elliptic curve $E_{n,\theta} : y^2 = x^3 + 2snx^2 - (r^2 - s^2)n^2 x$, proved elliptic
  and in characteristic-$\neq 2$ normal form whenever $0 < r$, $|s| < r$, and $0 < n$, with
  explicit full rational $2$-torsion (`card_ker_nsmul_two_curve`).
* `Papers.arxiv_1102_4291.mordellWeilRank`, `curveSelmerGroup₂`, `selmerRank`, and
  `mordellWeilRank_le_selmerRank`: the Mordell–Weil rank $r_\theta(n)$, the $2$-Selmer group and
  rank $s_\theta(n)$, and the general inequality $r_\theta(n) \le s_\theta(n)$.
* `Papers.arxiv_1102_4291.yoshidaRootNumberTwoPiDivThree`,
  `Papers.arxiv_1102_4291.yoshidaRootNumberPiDivThree`, and local-factor verification
  (`yoshidaRootNumberTwoPiDivThree_eq_localProduct`, `yoshidaRootNumberPiDivThree_eq_localProduct`):
  Yoshida's global root numbers for $E_{n, 2\pi/3}$ and $E_{n, \pi/3}$ modulo $24$ (Section 2,
  Table 1).
* `Papers.arxiv_1102_4291.mestreNagaoSum`, `mestreNagaoSum_eq_frobeniusTrace`, and
  `passesMestreNagaoSieve`: the Mestre–Nagao sum $S(t, E)$ over primes $p < t$.
* `Papers.arxiv_1102_4291.frobeniusPowerSum`, `mestreCoeffB`, `mestreTestF`, `mestreConstM`,
  and `mestreUpperBound`: Mestre's conditional (BSD + GRH) rank upper bound formula
  $M(\lambda, E)$ and its test-function bounds (Section 2).
* `Papers.arxiv_1102_4291.analyticOrderNatAt_eq_mordellWeilRank_of_bsd` and
  `analyticOrderNatAt_eq_mordellWeilRank_of_conjecture`: rank identity under
  `WeierstrassCurve.BirchSwinnertonDyer`.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`):
  - Section 1 (rational cosine parameters, definition of $\theta$-congruent numbers, square
    scaling, curve $E_{n,\theta}$).
  - Section 2 (Yoshida root numbers in Table 1, Mestre–Nagao sum $S(t, E)$, Mestre's conditional
    upper bound $M(\lambda, E)$, Birch–Swinnerton-Dyer conjecture).
  - Section 4.1 (`r_\theta(n) \le s_\theta(n)` and Mestre–Nagao sieve thresholds).
-/

public section

open WeierstrassCurve NumberField

namespace Papers.arxiv_1102_4291

/-! ### Rational cosine parameters and $\theta$-congruent numbers -/

section CosineAndCongruent

/-- Rational cosine parameters $(r, s)$ representing $\cos\theta = s / r$ with $0 < \theta < \pi$,
namely $0 < r$, $|s| < r$, and $\gcd(r, s) = 1$. -/
@[expose]
def IsRationalCosine (r : ℕ) (s : ℤ) : Prop :=
  0 < r ∧ |s| < (r : ℤ) ∧ Int.gcd r s = 1

/-- Unfolding characterization of `IsRationalCosine`. -/
theorem isRationalCosine_iff (r : ℕ) (s : ℤ) :
    IsRationalCosine r s ↔ 0 < r ∧ |s| < (r : ℤ) ∧ Int.gcd r s = 1 :=
  Iff.rfl

namespace IsRationalCosine

variable {r : ℕ} {s : ℤ}

/-- From `IsRationalCosine r s`, `0 < r`. -/
theorem r_pos (h : IsRationalCosine r s) : 0 < r := h.1

/-- From `IsRationalCosine r s`, `(r : ℚ) ≠ 0`. -/
theorem r_rat_ne_zero (h : IsRationalCosine r s) : (r : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.1.ne'

/-- From `IsRationalCosine r s`, `0 < (r : ℤ) - s`. -/
theorem r_sub_s_pos (h : IsRationalCosine r s) : 0 < (r : ℤ) - s := by
  have := abs_lt.mp h.2.1
  omega

/-- From `IsRationalCosine r s`, `0 < (r : ℤ) + s`. -/
theorem r_add_s_pos (h : IsRationalCosine r s) : 0 < (r : ℤ) + s := by
  have := abs_lt.mp h.2.1
  omega

/-- From `IsRationalCosine r s`, `0 < (r : ℤ) ^ 2 - s ^ 2`. -/
theorem r_sq_sub_s_sq_pos (h : IsRationalCosine r s) : 0 < (r : ℤ) ^ 2 - s ^ 2 := by
  have h1 := h.r_sub_s_pos
  have h2 := h.r_add_s_pos
  nlinarith

/-- From `IsRationalCosine r s`, `((r : ℚ) ^ 2 - (s : ℚ) ^ 2) > 0`. -/
theorem r_sq_sub_s_sq_rat_pos (h : IsRationalCosine r s) : (0 : ℚ) < (r : ℚ) ^ 2 - (s : ℚ) ^ 2 := by
  exact_mod_cast h.r_sq_sub_s_sq_pos

end IsRationalCosine

/-- Decidability of `IsRationalCosine`. -/
instance instDecidableIsRationalCosine (r : ℕ) (s : ℤ) : Decidable (IsRationalCosine r s) :=
  inferInstanceAs (Decidable (0 < r ∧ |s| < (r : ℤ) ∧ Int.gcd r s = 1))

/-- Parameters `(1, 0)` correspond to $\theta = \pi / 2$ ($\cos(\pi/2) = 0$). -/
theorem isRationalCosine_piDivTwo : IsRationalCosine 1 0 := by
  decide

/-- Parameters `(2, 1)` correspond to $\theta = \pi / 3$ ($\cos(\pi/3) = 1/2$). -/
theorem isRationalCosine_piDivThree : IsRationalCosine 2 1 := by
  decide

/-- Parameters `(2, -1)` correspond to $\theta = 2\pi / 3$ ($\cos(2\pi/3) = -1/2$). -/
theorem isRationalCosine_twoPiDivThree : IsRationalCosine 2 (-1) := by
  decide

/-- A positive integer $n$ is a **$\theta$-congruent number** (for $\cos\theta = s/r$) if there
exists a triangle with rational sides $a, b, c > 0$, angle $\theta$ opposite $c$
($c^2 = a^2 + b^2 - 2 (s/r) a b$), and area $n \sqrt{r^2 - s^2}$ (equivalently $a b = 2 r n$). -/
@[expose]
def IsThetaCongruent (r : ℕ) (s : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    c ^ 2 = a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b ∧
    a * b = 2 * (r : ℚ) * n

/-- Definitional unfolding of `IsThetaCongruent`. -/
theorem isThetaCongruent_def (r : ℕ) (s : ℤ) (n : ℕ) :
    IsThetaCongruent r s n = (0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      c ^ 2 = a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b ∧
      a * b = 2 * (r : ℚ) * n) :=
  rfl

/-- Characterization of `IsThetaCongruent`. -/
theorem isThetaCongruent_iff (r : ℕ) (s : ℤ) (n : ℕ) :
    IsThetaCongruent r s n ↔ 0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      c ^ 2 = a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b ∧
      a * b = 2 * (r : ℚ) * n :=
  Iff.rfl

/-- Equivalence between `IsThetaCongruent` and the explicit Euclidean triangle-inequality and
real-area condition $\frac{1}{2} a b \sqrt{1 - (s/r)^2} = n \sqrt{r^2 - s^2}$. -/
theorem isThetaCongruent_iff_triangle_area {r : ℕ} {s : ℤ} (hrs : IsRationalCosine r s) (n : ℕ) :
    IsThetaCongruent r s n ↔
      0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        c < a + b ∧ b < a + c ∧ a < b + c ∧
        c ^ 2 = a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b ∧
        (1 / 2 : ℝ) * a * b * Real.sqrt (1 - ((s : ℝ) / r) ^ 2) =
          (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hrq : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hsq : (0 : ℝ) < (r : ℝ) ^ 2 - (s : ℝ) ^ 2 := by
    exact_mod_cast hrs.r_sq_sub_s_sq_pos
  have hsqrt_pos : 0 < Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := Real.sqrt_pos.mpr hsq
  have hsin_eq : Real.sqrt (1 - ((s : ℝ) / r) ^ 2) =
      Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) / r := by
    have h1 : 1 - ((s : ℝ) / r) ^ 2 = ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) / (r : ℝ) ^ 2 := by
      field_simp [hr.ne']
    rw [h1, Real.sqrt_div hsq.le, Real.sqrt_sq hr.le]
  constructor
  · rintro ⟨hn, a, b, c, ha, hb, hc, hcos, hab⟩
    have hrs_lt1 : (s : ℚ) / r < 1 := by
      rw [div_lt_one hrq]
      exact_mod_cast (abs_lt.mp hrs.2.1).2
    have hrs_gt_neg1 : -1 < (s : ℚ) / r := by
      rw [lt_div_iff₀ hrq]
      have hneg : -(r : ℚ) < s := by exact_mod_cast (abs_lt.mp hrs.2.1).1
      linarith
    have hcab : c ^ 2 < (a + b) ^ 2 := by
      have : (a + b) ^ 2 - c ^ 2 = 2 * a * b * (1 + (s : ℚ) / r) := by
        rw [hcos]; ring
      have hpos : 0 < 2 * a * b * (1 + (s : ℚ) / r) := by
        have : 0 < 1 + (s : ℚ) / r := by linarith
        positivity
      linarith
    have hdiff : (a - b) ^ 2 < c ^ 2 := by
      have : c ^ 2 - (a - b) ^ 2 = 2 * a * b * (1 - (s : ℚ) / r) := by
        rw [hcos]; ring
      have hpos : 0 < 2 * a * b * (1 - (s : ℚ) / r) := by
        have : 0 < 1 - (s : ℚ) / r := by linarith
        positivity
      linarith
    have hcab' : c < a + b := by nlinarith
    have hbac' : b < a + c := by nlinarith
    have habc' : a < b + c := by nlinarith
    refine ⟨hn, a, b, c, ha, hb, hc, hcab', hbac', habc', hcos, ?_⟩
    have habR : (a : ℝ) * b = 2 * (r : ℝ) * n := by exact_mod_cast hab
    rw [hsin_eq]
    calc (1 / 2 : ℝ) * a * b * (Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) / r)
        = (a * b / (2 * r)) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by ring
      _ = (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by
          rw [habR]
          congr 1
          field_simp [hr.ne']
  · rintro ⟨hn, a, b, c, ha, hb, hc, _, _, _, hcos, harea⟩
    refine ⟨hn, a, b, c, ha, hb, hc, hcos, ?_⟩
    rw [hsin_eq] at harea
    have harea' : ((a : ℝ) * b / (2 * r)) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) =
        (n : ℝ) * Real.sqrt ((r : ℝ) ^ 2 - (s : ℝ) ^ 2) := by
      rw [← harea]
      ring
    have hdiv : (a : ℝ) * b / (2 * r) = n := mul_right_cancel₀ hsqrt_pos.ne' harea'
    have habR : (a : ℝ) * b = 2 * (r : ℝ) * n := by
      have h2r : (2 * r : ℝ) ≠ 0 := by positivity
      calc (a : ℝ) * b = ((a : ℝ) * b / (2 * r)) * (2 * r) := by field_simp [h2r]
        _ = (n : ℝ) * (2 * r) := by rw [hdiv]
        _ = 2 * (r : ℝ) * n := by ring
    exact_mod_cast habR

/-- Scaling property: if $n$ is $\theta$-congruent, then $n t^2$ is $\theta$-congruent for every
positive integer $t$. -/
theorem IsThetaCongruent.mul_sq {r : ℕ} {s : ℤ} {n t : ℕ}
    (hn : IsThetaCongruent r s n) (ht : 0 < t) :
    IsThetaCongruent r s (n * t ^ 2) := by
  obtain ⟨hn_pos, a, b, c, ha, hb, hc, hcos, hab⟩ := hn
  have htq : (0 : ℚ) < t := Nat.cast_pos.mpr ht
  refine ⟨Nat.mul_pos hn_pos (sq_pos_of_pos ht), t * a, t * b, t * c,
    mul_pos htq ha, mul_pos htq hb, mul_pos htq hc, ?_, ?_⟩
  · calc (t * c) ^ 2 = (t : ℚ) ^ 2 * c ^ 2 := by ring
      _ = (t : ℚ) ^ 2 * (a ^ 2 + b ^ 2 - 2 * ((s : ℚ) / r) * a * b) := by rw [hcos]
      _ = (t * a) ^ 2 + (t * b) ^ 2 - 2 * ((s : ℚ) / r) * (t * a) * (t * b) := by ring
  · calc (t * a) * (t * b) = (t : ℚ) ^ 2 * (a * b) := by ring
      _ = (t : ℚ) ^ 2 * (2 * r * n) := by rw [hab]
      _ = 2 * r * ↑(n * t ^ 2) := by push_cast; ring

end CosineAndCongruent

/-! ### The $\theta$-congruent number elliptic curve $E_{n,\theta}$ -/

section EllipticCurveModel

/-- Integral Weierstrass model of the $\theta$-congruent number elliptic curve
$E_{n,\theta} : y^2 = x^3 + 2snx^2 - (r^2 - s^2)n^2 x$. -/
@[expose]
def curveInt (r : ℕ) (s : ℤ) (n : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 2 * s * n, 0, -(((r : ℤ) ^ 2 - s ^ 2) * (n : ℤ) ^ 2), 0⟩

/-- Rational Weierstrass model of the $\theta$-congruent number elliptic curve
$E_{n,\theta} : y^2 = x^3 + 2snx^2 - (r^2 - s^2)n^2 x$ over $\mathbb{Q}$. -/
@[expose]
def curve (r : ℕ) (s : ℤ) (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 2 * s * n, 0, -(((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2), 0⟩

/-- Unfolded formula for `curveInt`. -/
theorem curveInt_def (r : ℕ) (s : ℤ) (n : ℕ) :
    curveInt r s n = ⟨0, 2 * s * n, 0, -(((r : ℤ) ^ 2 - s ^ 2) * (n : ℤ) ^ 2), 0⟩ :=
  rfl

/-- Unfolded formula for `curve`. -/
theorem curve_def (r : ℕ) (s : ℤ) (n : ℕ) :
    curve r s n = ⟨0, 2 * s * n, 0, -(((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2), 0⟩ :=
  rfl

@[simp, grind =]
theorem baseChange_curveInt (r : ℕ) (s : ℤ) (n : ℕ) :
    (curveInt r s n).baseChange ℚ = curve r s n := by
  ext <;> simp [curveInt, curve]

@[simp, grind =]
theorem curve_a₁ (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).a₁ = 0 := rfl

@[simp, grind =]
theorem curve_a₂ (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).a₂ = 2 * s * n := rfl

@[simp, grind =]
theorem curve_a₃ (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).a₃ = 0 := rfl

@[simp, grind =]
theorem curve_a₄ (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).a₄ = -(((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2) := rfl

@[simp, grind =]
theorem curve_a₆ (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).a₆ = 0 := rfl

/-- `curve r s n` is in characteristic-$\neq 2$ normal form ($a_1 = a_3 = 0$). -/
instance isCharNeTwoNF_curve (r : ℕ) (s : ℤ) (n : ℕ) : (curve r s n).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- `curveInt r s n` is in characteristic-$\neq 2$ normal form ($a_1 = a_3 = 0$). -/
instance isCharNeTwoNF_curveInt (r : ℕ) (s : ℤ) (n : ℕ) : (curveInt r s n).IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

/-- The discriminant of `curveInt r s n` is $64 r^2 (r^2 - s^2)^2 n^6$. -/
@[grind =]
theorem Δ_curveInt (r : ℕ) (s : ℤ) (n : ℕ) :
    (curveInt r s n).Δ = 64 * (r : ℤ) ^ 2 * ((r : ℤ) ^ 2 - s ^ 2) ^ 2 * (n : ℤ) ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈, curveInt]
  ring

/-- The discriminant of `curve r s n` is $64 r^2 (r^2 - s^2)^2 n^6$. -/
@[grind =]
theorem Δ_curve (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).Δ = 64 * (r : ℚ) ^ 2 * ((r : ℚ) ^ 2 - s ^ 2) ^ 2 * (n : ℚ) ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  ring

/-- The cubic polynomial of `curve r s n` factors completely over $\mathbb{Q}$ as
$X (X - (r - s) n) (X + (r + s) n)$. -/
theorem f_curve_eq (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.f =
      Polynomial.X * (Polynomial.X - Polynomial.C (((r : ℚ) - s) * n)) *
        (Polynomial.X + Polynomial.C (((r : ℚ) + s) * n)) := by
  simp only [WeierstrassCurve.Affine.f, curve_a₂, curve_a₄, curve_a₆, map_neg, map_mul, map_add,
    map_sub, map_pow, map_zero, map_ofNat]
  ring

/-- The discriminant of the cubic polynomial of `curve r s n` is $4 r^2 (r^2 - s^2)^2 n^6$. -/
@[simp, grind =]
theorem discr_f_curve (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s n).toAffine.f.discr =
      4 * (r : ℚ) ^ 2 * ((r : ℚ) ^ 2 - s ^ 2) ^ 2 * (n : ℚ) ^ 6 := by
  have h16 := (curve r s n).toAffine.Δ_eq_sixteen_mul_discr_f
  rw [show (curve r s n).toAffine.Δ = (curve r s n).Δ from rfl, Δ_curve] at h16
  linarith

/-- Whenever `IsRationalCosine r s` and `0 < n`, `curve r s n` is an elliptic curve over
$\mathbb{Q}$. -/
theorem isElliptic_curve {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (curve r s n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_curve]
  have hr : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
  have hrsq : (0 : ℚ) < (r : ℚ) ^ 2 - s ^ 2 := hrs.r_sq_sub_s_sq_rat_pos
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  exact ne_of_gt (by positivity)

/-- Affine equation equivalence for `curve r s n`. -/
@[simp, grind =]
theorem equation_curve_iff (r : ℕ) (s : ℤ) (n : ℕ) (x y : ℚ) :
    (curve r s n).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + 2 * s * n * x ^ 2 - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- Factored form of the affine equation for `curve r s n`. -/
theorem equation_curve_factored_iff (r : ℕ) (s : ℤ) (n : ℕ) (x y : ℚ) :
    (curve r s n).toAffine.Equation x y ↔
      y ^ 2 = x * (x - ((r : ℚ) - s) * n) * (x + ((r : ℚ) + s) * n) := by
  rw [equation_curve_iff]
  constructor <;> intro h <;> linear_combination h

/-- Every rational solution to the Weierstrass equation of `curve r s n` with
`IsRationalCosine r s` and `0 < n` is nonsingular. -/
theorem nonsingular_curve_of_equation {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + 2 * s * n * x ^ 2 - ((r : ℚ) ^ 2 - s ^ 2) * (n : ℚ) ^ 2 * x) :
    (curve r s n).toAffine.Nonsingular x y := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((equation_curve_iff r s n x y).mpr heq)

/-- The three nontrivial rational $2$-torsion points on `curve r s n`:
$(0, 0)$, $((r - s) n, 0)$, and $(-(r + s) n, 0)$. -/
@[expose]
def torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (curve r s n).toAffine.Point :=
  .some 0 0 (nonsingular_curve_of_equation hrs hn (by ring))

/-- The positive-$x$ rational $2$-torsion point $((r - s) n, 0)$ on `curve r s n`. -/
@[expose]
def torsionPos {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (curve r s n).toAffine.Point :=
  .some (((r : ℚ) - s) * n) 0 (nonsingular_curve_of_equation hrs hn (by ring))

/-- The negative-$x$ rational $2$-torsion point $(-(r + s) n, 0)$ on `curve r s n`. -/
@[expose]
def torsionNeg {r : ℕ} {s : ℤ} {n : ℕ} (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (curve r s n).toAffine.Point :=
  .some (-(((r : ℚ) + s) * n)) 0 (nonsingular_curve_of_equation hrs hn (by ring))

@[simp]
theorem torsionOrigin_ne_zero {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionOrigin hrs hn ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

@[simp]
theorem torsionPos_ne_zero {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionPos hrs hn ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

@[simp]
theorem torsionNeg_ne_zero {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionNeg hrs hn ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

theorem torsionOrigin_ne_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionOrigin hrs hn ≠ torsionPos hrs hn := by
  have h1 : (0 : ℚ) < ((r : ℚ) - s) * n := by
    have hr : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    positivity
  simp [torsionOrigin, torsionPos, h1.ne]

theorem torsionOrigin_ne_torsionNeg {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionOrigin hrs hn ≠ torsionNeg hrs hn := by
  have h1 : (0 : ℚ) < ((r : ℚ) + s) * n := by
    have hr : (0 : ℚ) < (r : ℚ) + s := by exact_mod_cast hrs.r_add_s_pos
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    positivity
  simp [torsionOrigin, torsionNeg, (neg_lt_zero.mpr h1).ne']

theorem torsionPos_ne_torsionNeg {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionPos hrs hn ≠ torsionNeg hrs hn := by
  have h1 : -(((r : ℚ) + s) * n) < ((r : ℚ) - s) * n := by
    have hr : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    nlinarith
  simp [torsionPos, torsionNeg, h1.ne']

@[simp]
theorem two_nsmul_torsionOrigin {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (2 : ℕ) • torsionOrigin hrs hn = 0 := by
  rw [two_nsmul]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)

@[simp]
theorem two_nsmul_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (2 : ℕ) • torsionPos hrs hn = 0 := by
  rw [two_nsmul]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)

@[simp]
theorem two_nsmul_torsionNeg {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    (2 : ℕ) • torsionNeg hrs hn = 0 := by
  rw [two_nsmul]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp)

/-- On `curve r s n`, the three nontrivial $2$-torsion points sum to $0$ (equivalently
`torsionOrigin + torsionPos = torsionNeg`). -/
@[simp]
theorem torsionOrigin_add_torsionPos {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    torsionOrigin hrs hn + torsionPos hrs hn = torsionNeg hrs hn := by
  have hne : (0 : ℚ) ≠ ((r : ℚ) - s) * n := by
    have hr : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    linarith [mul_pos hr hnq]
  simp only [torsionOrigin, torsionPos, torsionNeg]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : (curve r s n).toAffine.slope 0 (((r : ℚ) - s) * n) 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    ring
  have haddX : (curve r s n).toAffine.addX 0 (((r : ℚ) - s) * n) 0 = -(((r : ℚ) + s) * n) := by
    simp only [WeierstrassCurve.Affine.addX, curve_a₁, curve_a₂]
    ring
  rw [hsl, haddX]
  refine ⟨rfl, ?_⟩
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]

/-- Characterization of points killed by $2$ on `curve r s n`: $0$, `(0, 0)`,
`((r - s) n, 0)`, and `(-(r + s) n, 0)`. -/
theorem two_nsmul_eq_zero_iff {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) (P : (curve r s n).toAffine.Point) :
    (2 : ℕ) • P = 0 ↔ P = 0 ∨ P = torsionOrigin hrs hn ∨ P = torsionPos hrs hn ∨
      P = torsionNeg hrs hn := by
  constructor
  · intro hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y hns =>
      have hy : y = 0 := WeierstrassCurve.y_eq_zero_of_order_two (by norm_num) hns hP
      subst hy
      have heq := (equation_curve_factored_iff r s n x 0).mp hns.1
      have hmul : x * (x - ((r : ℚ) - s) * n) * (x + ((r : ℚ) + s) * n) = 0 := by
        simpa using heq.symm
      rcases mul_eq_zero.mp hmul with h1 | h2
      · rcases mul_eq_zero.mp h1 with hx | hx
        · subst hx
          exact Or.inr (Or.inl rfl)
        · have hx' : x = ((r : ℚ) - s) * n := sub_eq_zero.mp hx
          subst hx'
          exact Or.inr (Or.inr (Or.inl rfl))
      · have hx' : x = -(((r : ℚ) + s) * n) := eq_neg_of_add_eq_zero_left h2
        subst hx'
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · exact two_nsmul_torsionOrigin hrs hn
    · exact two_nsmul_torsionPos hrs hn
    · exact two_nsmul_torsionNeg hrs hn

/-- The $2$-torsion subgroup of `curve r s n` has cardinality $4$. -/
theorem card_ker_nsmul_two_curve {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Nat.card (nsmulAddMonoidHom (α := (curve r s n).toAffine.Point) 2).ker = 4 := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [WeierstrassCurve.Affine.card_ker_nsmul_two (W := (curve r s n).toAffine)]
  have hroots : {x : ℚ // (curve r s n).toAffine.f.eval x = 0} ≃ Fin 3 := by
    let x0 : ℚ := 0
    let x1 : ℚ := ((r : ℚ) - s) * n
    let x2 : ℚ := -(((r : ℚ) + s) * n)
    have hx01 : x0 ≠ x1 := by
      have hr : (0 : ℚ) < (r : ℚ) - s := by exact_mod_cast hrs.r_sub_s_pos
      have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
      exact (mul_pos hr hnq).ne
    have hx02 : x0 ≠ x2 := by
      have hr : (0 : ℚ) < (r : ℚ) + s := by exact_mod_cast hrs.r_add_s_pos
      have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
      exact (neg_lt_zero.mpr (mul_pos hr hnq)).ne'
    have hx12 : x1 ≠ x2 := by
      have hr : (0 : ℚ) < r := Nat.cast_pos.mpr hrs.r_pos
      have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
      exact ne_of_gt (by dsimp [x1, x2]; nlinarith)
    have heval : ∀ x : ℚ, (curve r s n).toAffine.f.eval x = 0 ↔
        x = x0 ∨ x = x1 ∨ x = x2 := by
      intro x
      rw [f_curve_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero, or_assoc]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (neg_add_cancel _))
    refine
      { toFun := fun x ↦
          if x.1 = x0 then 0 else if x.1 = x1 then 1 else 2
        invFun := fun i ↦ match i with
          | 0 => ⟨x0, (heval x0).mpr (Or.inl rfl)⟩
          | 1 => ⟨x1, (heval x1).mpr (Or.inr (Or.inl rfl))⟩
          | 2 => ⟨x2, (heval x2).mpr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases (heval x).mp hx with rfl | rfl | rfl
          · simp
          · simp [hx01.symm]
          · simp [hx02.symm, hx12.symm]
        right_inv := fun i ↦ by
          fin_cases i
          · simp
          · simp [hx01.symm]
          · simp [hx02.symm, hx12.symm] }
  rw [Nat.card_congr hroots, Nat.card_fin]

end EllipticCurveModel

/-! ### Mordell–Weil rank, $2$-Selmer rank, and rank-Selmer inequality -/

section RankAndSelmer

/-- The Mordell–Weil (algebraic) rank $r_\theta^g(n)$ of $E_{n,\theta}(\mathbb{Q})$. -/
noncomputable def mordellWeilRank (r : ℕ) (s : ℤ) (n : ℕ) : ℕ :=
  Module.finrank ℤ (curve r s n).toAffine.Point

/-- Unfolded formula for `mordellWeilRank`. -/
theorem mordellWeilRank_def (r : ℕ) (s : ℤ) (n : ℕ) :
    mordellWeilRank r s n = Module.finrank ℤ (curve r s n).toAffine.Point := by
  rw [mordellWeilRank]

/-- `mordellWeilRank r s n` is positive if and only if $E_{n,\theta}(\mathbb{Q})$ has a point of
infinite order. -/
theorem mordellWeilRank_pos_iff_exists_infinite_order {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    0 < mordellWeilRank r s n ↔ ∃ P : (curve r s n).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  have hfg : AddGroup.FG (curve r s n).toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := (curve r s n).toAffine)
  have hfin : Module.Finite ℤ (curve r s n).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  rw [mordellWeilRank_def, Nat.pos_iff_ne_zero, ne_eq, Module.finrank_eq_zero_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    refine hne fun P ↦ ?_
    obtain ⟨m, hm, hmP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h P)
    exact ⟨(m : ℤ), Int.natCast_ne_zero.mpr hm.ne', by simpa using hmP⟩
  · rintro ⟨P, hP⟩ hzero
    obtain ⟨a, ha, haP⟩ := hzero P
    exact hP (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, ha, haP⟩)

/-- The explicit $2$-Selmer group $\mathrm{Sel}_2(E_{n,\theta}/\mathbb{Q})$ of `curve r s n` for
`IsRationalCosine r s` and `0 < n`. -/
noncomputable def curveSelmerGroup₂ {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) : Subgroup (curve r s n).toAffine.M :=
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  (curve r s n).toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)

/-- Identification of `curveSelmerGroup₂ hrs hn` with `WeierstrassCurve.Affine.selmerGroup₂` once
`[(curve r s n).IsElliptic]` is in scope. -/
theorem curveSelmerGroup₂_eq {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) [(curve r s n).IsElliptic] :
    curveSelmerGroup₂ hrs hn =
      (curve r s n).toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) := by
  rw [curveSelmerGroup₂]

/-- The $2$-Selmer rank $s_\theta(n) := \dim_{\mathbb{F}_2} \mathrm{Sel}_2(E_{n,\theta}/\mathbb{Q})
- 2$ of $E_{n,\theta}(\mathbb{Q})$. -/
noncomputable def selmerRank {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) : ℕ :=
  Nat.log 2 (Nat.card (curveSelmerGroup₂ hrs hn)) - 2

/-- Unfolded formula for `selmerRank`. -/
theorem selmerRank_def {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    selmerRank hrs hn = Nat.log 2 (Nat.card (curveSelmerGroup₂ hrs hn)) - 2 := by
  rw [selmerRank]

private lemma card_eq_two_pow_of_sq_eq_one {G : Type*} [Group G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) :
    ∃ k : ℕ, Nat.card G = 2 ^ k :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (IsPGroup.iff_card (p := 2) (G := G)).mp fun g ↦ ⟨1, by simpa using hsq g⟩

private theorem card_ker_nsmul_two_curve_any [inst : DecidableEq ℚ] {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    Nat.card (nsmulAddMonoidHom (α := (curve r s n).toAffine.Point) 2).ker = 4 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact card_ker_nsmul_two_curve hrs hn

private theorem finrank_curve_eq_mordellWeilRank [inst : DecidableEq ℚ] (r : ℕ) (s : ℤ) (n : ℕ) :
    Module.finrank ℤ (curve r s n).toAffine.Point = mordellWeilRank r s n := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  rfl

/-- Every element in `W.M` satisfies `m ^ 2 = 1`, so `Nat.card (curveSelmerGroup₂ hrs hn)` is a
power of `2`. -/
theorem exists_card_selmerGroup₂_eq_two_pow {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    ∃ k : ℕ, Nat.card (curveSelmerGroup₂ hrs hn) = 2 ^ k := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [curveSelmerGroup₂_eq hrs hn]
  have : Finite ((curve r s n).toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) :=
    WeierstrassCurve.Affine.finite_selmerGroup₂ _ _
  refine card_eq_two_pow_of_sq_eq_one fun m ↦ Subtype.ext ?_
  exact QuotientGroup.pow_eq_one_quotient_range_powMonoidHom 2 m.1

/-- The Mordell–Weil rank bound $4 \cdot 2^{r_\theta^g(n)} \le
\#\mathrm{Sel}_2(E_{n,\theta}/\mathbb{Q})$. -/
theorem four_mul_pow_mordellWeilRank_le_card_selmerGroup₂ {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    2 ^ (mordellWeilRank r s n + 2) ≤ Nat.card (curveSelmerGroup₂ hrs hn) := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  rw [curveSelmerGroup₂_eq hrs hn]
  have h := WeierstrassCurve.Affine.pow_rank_le_card_selmerGroup₂ (W := (curve r s n).toAffine)
    (fun _ : Unit ↦ ℝ)
  rw [card_ker_nsmul_two_curve_any (inst := fun a b ↦ Classical.propDecidable (a = b)) hrs hn,
    finrank_curve_eq_mordellWeilRank (inst := fun a b ↦ Classical.propDecidable (a = b)) r s n] at h
  calc 2 ^ (mordellWeilRank r s n + 2) = 2 ^ mordellWeilRank r s n * 4 := by
        rw [pow_add]; ring
    _ ≤ Nat.card ((curve r s n).toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) := h

/-- Exact relation `#Sel_2(E_{n,θ}/ℚ) = 2 ^ (selmerRank hrs hn + 2)`. -/
theorem two_pow_selmerRank_add_two_eq_card_selmerGroup₂ {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    2 ^ (selmerRank hrs hn + 2) = Nat.card (curveSelmerGroup₂ hrs hn) := by
  obtain ⟨k, hk⟩ := exists_card_selmerGroup₂_eq_two_pow hrs hn
  have h4 : 2 ^ 2 ≤ 2 ^ k := by
    have := four_mul_pow_mordellWeilRank_le_card_selmerGroup₂ hrs hn
    rw [hk] at this
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 2 _)) this
  have hk2 : 2 ≤ k := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4
  rw [selmerRank_def, hk, Nat.log_pow (by norm_num : 1 < 2), Nat.sub_add_cancel hk2]

/-- General rank–Selmer inequality $r_\theta^g(n) \le s_\theta(n)$. -/
theorem mordellWeilRank_le_selmerRank {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) :
    mordellWeilRank r s n ≤ selmerRank hrs hn := by
  have h1 := four_mul_pow_mordellWeilRank_le_card_selmerGroup₂ hrs hn
  rw [← two_pow_selmerRank_add_two_eq_card_selmerGroup₂ hrs hn] at h1
  exact Nat.le_of_add_le_add_right ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1)

end RankAndSelmer

/-! ### Yoshida root numbers, Mestre–Nagao sums, Mestre bound, and BSD -/

section RootNumbers

/-- Yoshida's global root number $w(E_{n, 2\pi/3})$ for squarefree positive integers $n$
(Shin-ichi Yoshida, *Kyushu J. Math.* 55 (2001), 387–404; Section 2, Table 1 of
`arXiv:1102.4291v2`): $+1$ for $n \equiv 1, 2, 3, 6, 7, 11, 13, 14, 18 \pmod{24}$, $-1$ for
$n \equiv 5, 9, 10, 15, 17, 19, 21, 22, 23 \pmod{24}$, and $0$ on non-squarefree residue classes
divisible by $4$. -/
@[expose]
def yoshidaRootNumberTwoPiDivThree (n : ℕ) : ℤ :=
  if n % 24 ∈ ({1, 2, 3, 6, 7, 11, 13, 14, 18} : Finset ℕ) then 1
  else if n % 24 ∈ ({5, 9, 10, 15, 17, 19, 21, 22, 23} : Finset ℕ) then -1
  else 0

/-- Yoshida's global root number $w(E_{n, \pi/3})$ for squarefree positive integers $n$
(Shin-ichi Yoshida, *Kyushu J. Math.* 55 (2001), 387–404): $+1$ for
$n \equiv 1, 2, 3, 5, 7, 9, 14, 15, 19 \pmod{24}$, $-1$ for
$n \equiv 6, 10, 11, 13, 17, 18, 21, 22, 23 \pmod{24}$, and $0$ on non-squarefree residue classes
divisible by $4$. -/
@[expose]
def yoshidaRootNumberPiDivThree (n : ℕ) : ℤ :=
  if n % 24 ∈ ({1, 2, 3, 5, 7, 9, 14, 15, 19} : Finset ℕ) then 1
  else if n % 24 ∈ ({6, 10, 11, 13, 17, 18, 21, 22, 23} : Finset ℕ) then -1
  else 0

/-- Unfolded formula for `yoshidaRootNumberTwoPiDivThree`. -/
theorem yoshidaRootNumberTwoPiDivThree_def (n : ℕ) :
    yoshidaRootNumberTwoPiDivThree n =
      if n % 24 ∈ ({1, 2, 3, 6, 7, 11, 13, 14, 18} : Finset ℕ) then 1
      else if n % 24 ∈ ({5, 9, 10, 15, 17, 19, 21, 22, 23} : Finset ℕ) then -1
      else 0 :=
  rfl

/-- Unfolded formula for `yoshidaRootNumberPiDivThree`. -/
theorem yoshidaRootNumberPiDivThree_def (n : ℕ) :
    yoshidaRootNumberPiDivThree n =
      if n % 24 ∈ ({1, 2, 3, 5, 7, 9, 14, 15, 19} : Finset ℕ) then 1
      else if n % 24 ∈ ({6, 10, 11, 13, 17, 18, 21, 22, 23} : Finset ℕ) then -1
      else 0 :=
  rfl

private lemma not_four_dvd_of_squarefree {n : ℕ} (hsq : Squarefree n) : ¬ 4 ∣ n := by
  rintro ⟨k, hk⟩
  exact Nat.prime_two.not_isUnit (hsq 2 ⟨k, by omega⟩)

/-- For every squarefree integer $n$, `yoshidaRootNumberTwoPiDivThree n` takes values in
`{1, -1}`. -/
theorem yoshidaRootNumberTwoPiDivThree_eq_one_or_neg_one_of_squarefree {n : ℕ}
    (hsq : Squarefree n) :
    yoshidaRootNumberTwoPiDivThree n = 1 ∨ yoshidaRootNumberTwoPiDivThree n = -1 := by
  have h4 : n % 4 ≠ 0 := fun h ↦ not_four_dvd_of_squarefree hsq (Nat.dvd_of_mod_eq_zero h)
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  have hmod : (n % 24) % 4 ≠ 0 := by omega
  rw [yoshidaRootNumberTwoPiDivThree_def]
  set r := n % 24
  interval_cases r <;> simp_all

/-- For every squarefree integer $n$, `yoshidaRootNumberPiDivThree n` takes values in `{1, -1}`. -/
theorem yoshidaRootNumberPiDivThree_eq_one_or_neg_one_of_squarefree {n : ℕ}
    (hsq : Squarefree n) :
    yoshidaRootNumberPiDivThree n = 1 ∨ yoshidaRootNumberPiDivThree n = -1 := by
  have h4 : n % 4 ≠ 0 := fun h ↦ not_four_dvd_of_squarefree hsq (Nat.dvd_of_mod_eq_zero h)
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  have hmod : (n % 24) % 4 ≠ 0 := by omega
  rw [yoshidaRootNumberPiDivThree_def]
  set r := n % 24
  interval_cases r <;> simp_all

/-- Local root-number product $w_\infty \cdot w_2 \cdot w_3 \cdot \prod_{p \mid n,\, p \ge 5}
(-1/p)$ for $E_{n, 2\pi/3}$, expressed via the $2$-adic, $3$-adic, and coprime-to-$6$ parts of a
squarefree positive integer $n$. -/
@[expose]
def yoshidaLocalRootProductTwoPiDivThree (n : ℕ) : ℤ :=
  let m₂ : ℕ := if 2 ∣ n then n / 2 else n
  let m : ℕ := if 3 ∣ m₂ then m₂ / 3 else m₂
  let wInf : ℤ := -1
  let w2 : ℤ := if n % 8 ∈ ({1, 3, 5, 6} : Finset ℕ) then 1 else -1
  let w3 : ℤ := if 3 ∣ n then -1 else if n % 3 = 1 then -1 else 1
  let wOdd : ℤ := if m % 4 = 1 then 1 else -1
  wInf * w2 * w3 * wOdd

/-- Local root-number product $w_\infty \cdot w_2 \cdot w_3 \cdot \prod_{p \mid n,\, p \ge 5}
(-1/p)$ for $E_{n, \pi/3}$ (the $-1$ quadratic twist of $E_{n, 2\pi/3}$). -/
@[expose]
def yoshidaLocalRootProductPiDivThree (n : ℕ) : ℤ :=
  let m₂ : ℕ := if 2 ∣ n then n / 2 else n
  let m : ℕ := if 3 ∣ m₂ then m₂ / 3 else m₂
  let wInf : ℤ := -1
  let w2 : ℤ := if n % 8 ∈ ({2, 3, 5, 7} : Finset ℕ) then 1 else -1
  let w3 : ℤ := if 3 ∣ n then -1 else if n % 3 = 1 then 1 else -1
  let wOdd : ℤ := if m % 4 = 1 then 1 else -1
  wInf * w2 * w3 * wOdd

private lemma sqfree_mod_eight_of_three_dvd {n : ℕ} (hsq : Squarefree n) : ¬ 9 ∣ n := by
  rintro ⟨k, hk⟩
  exact Nat.prime_three.not_isUnit (hsq 3 ⟨k, by omega⟩)

/-- For every squarefree integer $n$, Yoshida's modulo-$24$ table for $E_{n, 2\pi/3}$ agrees
exactly with the local root-number product $w_\infty w_2 w_3 \prod_{p \mid n, p \ge 5} (-1/p)$. -/
theorem yoshidaRootNumberTwoPiDivThree_eq_localProduct {n : ℕ} (hsq : Squarefree n) :
    yoshidaRootNumberTwoPiDivThree n = yoshidaLocalRootProductTwoPiDivThree n := by
  have h4 : n % 4 ≠ 0 := fun h ↦ not_four_dvd_of_squarefree hsq (Nat.dvd_of_mod_eq_zero h)
  have h9 : n % 9 ≠ 0 := fun h ↦ sqfree_mod_eight_of_three_dvd hsq (Nat.dvd_of_mod_eq_zero h)
  have hlt : n % 72 < 72 := Nat.mod_lt n (by norm_num)
  have h24 : n % 24 = (n % 72) % 24 := by omega
  have h8 : n % 8 = (n % 72) % 8 := by omega
  have h3 : n % 3 = (n % 72) % 3 := by omega
  have hd2 : 2 ∣ n ↔ (n % 72) % 2 = 0 := by omega
  have hd3 : 3 ∣ n ↔ (n % 72) % 3 = 0 := by omega
  have h4' : (n % 72) % 4 ≠ 0 := by omega
  have h9' : (n % 72) % 9 ≠ 0 := by omega
  have hm_mod4 : (if 3 ∣ (if 2 ∣ n then n / 2 else n) then
      (if 2 ∣ n then n / 2 else n) / 3 else (if 2 ∣ n then n / 2 else n)) % 4 =
    (if 3 ∣ (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72)) then
      (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72)) / 3
      else (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72))) % 4 := by
    split_ifs <;> omega
  dsimp only [yoshidaRootNumberTwoPiDivThree, yoshidaLocalRootProductTwoPiDivThree]
  rw [h24, h8, h3, hm_mod4]
  simp only [Nat.dvd_iff_mod_eq_zero] at hd2 hd3 ⊢
  rw [show n % 3 = (n % 72) % 3 from h3]
  set r := n % 72
  interval_cases r <;> simp_all

/-- For every squarefree integer $n$, Yoshida's modulo-$24$ table for $E_{n, \pi/3}$ agrees
exactly with the local root-number product $w_\infty w_2 w_3 \prod_{p \mid n, p \ge 5} (-1/p)$. -/
theorem yoshidaRootNumberPiDivThree_eq_localProduct {n : ℕ} (hsq : Squarefree n) :
    yoshidaRootNumberPiDivThree n = yoshidaLocalRootProductPiDivThree n := by
  have h4 : n % 4 ≠ 0 := fun h ↦ not_four_dvd_of_squarefree hsq (Nat.dvd_of_mod_eq_zero h)
  have h9 : n % 9 ≠ 0 := fun h ↦ sqfree_mod_eight_of_three_dvd hsq (Nat.dvd_of_mod_eq_zero h)
  have hlt : n % 72 < 72 := Nat.mod_lt n (by norm_num)
  have h24 : n % 24 = (n % 72) % 24 := by omega
  have h8 : n % 8 = (n % 72) % 8 := by omega
  have h3 : n % 3 = (n % 72) % 3 := by omega
  have h4' : (n % 72) % 4 ≠ 0 := by omega
  have h9' : (n % 72) % 9 ≠ 0 := by omega
  have hm_mod4 : (if 3 ∣ (if 2 ∣ n then n / 2 else n) then
      (if 2 ∣ n then n / 2 else n) / 3 else (if 2 ∣ n then n / 2 else n)) % 4 =
    (if 3 ∣ (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72)) then
      (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72)) / 3
      else (if 2 ∣ (n % 72) then (n % 72) / 2 else (n % 72))) % 4 := by
    split_ifs <;> omega
  dsimp only [yoshidaRootNumberPiDivThree, yoshidaLocalRootProductPiDivThree]
  rw [h24, h8, h3, hm_mod4]
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [show n % 3 = (n % 72) % 3 from h3]
  set r := n % 72
  interval_cases r <;> simp_all

/-- Parity consistency of Yoshida's root numbers with all five $\pi/3$ high-rank curves of
Table 4 (ranks $3, 4, 5, 6, 7$) and all five $2\pi/3$ high-rank curves of Table 6 and Section 4.3
(ranks $3, 4, 5, 6, 7$). -/
theorem yoshidaRootNumber_highRank_parity :
    yoshidaRootNumberPiDivThree 646 = (-1 : ℤ) ^ 3 ∧
    yoshidaRootNumberPiDivThree 172081 = (-1 : ℤ) ^ 4 ∧
    yoshidaRootNumberPiDivThree 221746 = (-1 : ℤ) ^ 5 ∧
    yoshidaRootNumberPiDivThree 11229594411 = (-1 : ℤ) ^ 6 ∧
    yoshidaRootNumberPiDivThree 365803464586 = (-1 : ℤ) ^ 7 ∧
    yoshidaRootNumberTwoPiDivThree 221 = (-1 : ℤ) ^ 3 ∧
    yoshidaRootNumberTwoPiDivThree 12710 = (-1 : ℤ) ^ 4 ∧
    yoshidaRootNumberTwoPiDivThree 16470069 = (-1 : ℤ) ^ 5 ∧
    yoshidaRootNumberTwoPiDivThree 456249066 = (-1 : ℤ) ^ 6 ∧
    yoshidaRootNumberTwoPiDivThree 12748697412909916241 = (-1 : ℤ) ^ 7 := by
  decide

end RootNumbers

section MestreNagaoAndBounds

/-- The Mestre–Nagao sum $S(t, E) = \sum_{p < t,\, p \text{ prime}} (1 - (p - 1)/N_p) \log p$,
where $N_p$ is the projective point count `(E.map (Int.castRingHom (ZMod p))).pointCount`. -/
noncomputable def mestreNagaoSum (E : WeierstrassCurve ℤ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).subtype Nat.Prime,
    have : Fact p.1.Prime := ⟨p.2⟩
    (1 - ((p.1 : ℝ) - 1) / ((E.map (Int.castRingHom (ZMod p.1))).pointCount : ℝ)) * Real.log p.1

/-- Unfolded formula for `mestreNagaoSum`. -/
theorem mestreNagaoSum_def (E : WeierstrassCurve ℤ) (N : ℕ) :
    mestreNagaoSum E N =
      ∑ p ∈ (Finset.range N).subtype Nat.Prime,
        have : Fact p.1.Prime := ⟨p.2⟩
        (1 - ((p.1 : ℝ) - 1) / ((E.map (Int.castRingHom (ZMod p.1))).pointCount : ℝ)) *
          Real.log p.1 := by
  rw [mestreNagaoSum]

/-- Equivalent Frobenius-trace form of the Mestre–Nagao sum:
$S(t, E) = \sum_{p < t,\, p \text{ prime}} \frac{-a_p + 2}{N_p} \log p$. -/
theorem mestreNagaoSum_eq_frobeniusTrace (E : WeierstrassCurve ℤ) (N : ℕ) :
    mestreNagaoSum E N =
      ∑ p ∈ (Finset.range N).subtype Nat.Prime,
        have : Fact p.1.Prime := ⟨p.2⟩
        ((-(E.map (Int.castRingHom (ZMod p.1))).frobeniusTrace + 2 : ℝ) /
          ((E.map (Int.castRingHom (ZMod p.1))).pointCount : ℝ)) * Real.log p.1 := by
  rw [mestreNagaoSum_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have : Fact p.1.Prime := ⟨p.2⟩
  have hNp_pos : (0 : ℝ) < ((E.map (Int.castRingHom (ZMod p.1))).pointCount : ℝ) := by
    rw [WeierstrassCurve.pointCount_def]
    positivity
  have htr : ((E.map (Int.castRingHom (ZMod p.1))).frobeniusTrace : ℝ) =
      (p.1 : ℝ) + 1 - ((E.map (Int.castRingHom (ZMod p.1))).pointCount : ℝ) := by
    have h := WeierstrassCurve.frobeniusTrace_def (E.map (Int.castRingHom (ZMod p.1)))
    rw [Nat.card_zmod] at h
    exact_mod_cast h
  dsimp only
  rw [htr]
  congr 1
  field_simp [hNp_pos.ne']
  ring

/-- Mestre–Nagao three-cutoff sieving predicate:
$S(10^3, E) > 15$, $S(10^4, E) > 20$, and $S(10^5, E) > 40$. -/
def passesMestreNagaoSieve (E : WeierstrassCurve ℤ) : Prop :=
  15 < mestreNagaoSum E (10 ^ 3) ∧
    20 < mestreNagaoSum E (10 ^ 4) ∧
    40 < mestreNagaoSum E (10 ^ 5)

/-- Definitional unfolding of `passesMestreNagaoSieve`. -/
theorem passesMestreNagaoSieve_def (E : WeierstrassCurve ℤ) :
    passesMestreNagaoSieve E =
      (15 < mestreNagaoSum E (10 ^ 3) ∧
        20 < mestreNagaoSum E (10 ^ 4) ∧
        40 < mestreNagaoSum E (10 ^ 5)) := by
  rw [passesMestreNagaoSieve]

/-- Characterization of `passesMestreNagaoSieve`. -/
theorem passesMestreNagaoSieve_iff (E : WeierstrassCurve ℤ) :
    passesMestreNagaoSieve E ↔
      15 < mestreNagaoSum E (10 ^ 3) ∧
        20 < mestreNagaoSum E (10 ^ 4) ∧
        40 < mestreNagaoSum E (10 ^ 5) := by
  rw [passesMestreNagaoSieve]

/-- Integer Newton power-sum recurrence for the roots $\alpha, \alpha'$ of $x^2 - a x + p$:
$s_0 = 2$, $s_1 = a$, $s_{m+2} = a s_{m+1} - p s_m$. -/
@[expose]
def frobeniusPowerSum (a p : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | m + 2 => a * frobeniusPowerSum a p (m + 1) - p * frobeniusPowerSum a p m

/-- For any complex roots $\alpha, \alpha'$ of $x^2 - a x + p$ ($\alpha + \alpha' = a$ and
$\alpha \alpha' = p$), `frobeniusPowerSum a p m` equals $\alpha^m + (\alpha')^m$. -/
theorem frobeniusPowerSum_eq_add_pow (a p : ℤ) (α α' : ℂ)
    (hsum : α + α' = a) (hprod : α * α' = p) :
    ∀ m : ℕ, (frobeniusPowerSum a p m : ℂ) = α ^ m + α' ^ m
  | 0 => by simp [frobeniusPowerSum]; norm_num
  | 1 => by simp [frobeniusPowerSum, hsum]
  | m + 2 => by
      have ih1 := frobeniusPowerSum_eq_add_pow a p α α' hsum hprod (m + 1)
      have ih0 := frobeniusPowerSum_eq_add_pow a p α α' hsum hprod m
      simp only [frobeniusPowerSum, Int.cast_sub, Int.cast_mul, ih1, ih0, ← hsum, ← hprod]
      ring

/-- Mestre's prime-power coefficient $b(p^m)$ for an integral Weierstrass curve $E$ with conductor
$N$ (Section 2 of `arXiv:1102.4291v2`): $0$ when $p \mid N$ (or $p$ is not prime or $m = 0$),
and $\alpha_p^m + (\alpha'_p)^m$ otherwise, where $\alpha_p, \alpha'_p$ are the roots of
$x^2 - a_p x + p$. -/
noncomputable def mestreCoeffB (E : WeierstrassCurve ℤ) (N p m : ℕ) : ℤ :=
  if hp : p.Prime then
    if p ∣ N ∨ m = 0 then 0
    else
      have : Fact p.Prime := ⟨hp⟩
      frobeniusPowerSum (E.map (Int.castRingHom (ZMod p))).frobeniusTrace p m
  else 0

/-- When $p \mid N$, Mestre's coefficient $b(p^m)$ vanishes. -/
theorem mestreCoeffB_of_dvd (E : WeierstrassCurve ℤ) {N p : ℕ} (h : p ∣ N) (m : ℕ) :
    mestreCoeffB E N p m = 0 := by
  simp [mestreCoeffB, h]

/-- At a prime $p \nmid N$ and $m \ge 1$, `mestreCoeffB E N p m` equals $\alpha_p^m + (\alpha'_p)^m$
for the complex roots $\alpha_p, \alpha'_p$ of $x^2 - a_p x + p$. -/
theorem mestreCoeffB_eq_add_pow (E : WeierstrassCurve ℤ) {N p m : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ N) (hm : m ≠ 0) (α α' : ℂ)
    (hsum : α + α' = (have : Fact p.Prime := ⟨hp⟩
      ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ)))
    (hprod : α * α' = (p : ℂ)) :
    (mestreCoeffB E N p m : ℂ) = α ^ m + α' ^ m := by
  simp only [mestreCoeffB, hp, ↓reduceDIte, hndvd, hm, or_self, ↓reduceIte]
  exact frobeniusPowerSum_eq_add_pow _ p α α' (by simpa using hsum) (by simpa using hprod) m

/-- Odlyzko–Mestre test function $F(x) = (1 - x)\cos(\pi x) + \sin(\pi x)/\pi$ for
$x \in [0, 1]$ and $0$ otherwise (Section 2 of `arXiv:1102.4291v2`). -/
@[expose]
noncomputable def mestreTestF (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then (1 - x) * Real.cos (Real.pi * x) + Real.sin (Real.pi * x) / Real.pi
  else 0

/-- $F(0) = 1$. -/
@[simp]
theorem mestreTestF_zero : mestreTestF 0 = 1 := by
  simp [mestreTestF]

/-- $F(1) = 0$. -/
@[simp]
theorem mestreTestF_one : mestreTestF 1 = 0 := by
  simp [mestreTestF]

/-- $F(x) = 0$ for all $x > 1$. -/
theorem mestreTestF_of_gt_one {x : ℝ} (hx : 1 < x) : mestreTestF x = 0 := by
  simp [mestreTestF, not_le.mpr hx]

/-- The Odlyzko–Mestre test function is antitone on $[0, 1]$ and satisfies $0 \le F(x) \le 1$
everywhere on $[0, 1]$. -/
theorem mestreTestF_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ mestreTestF x ∧ mestreTestF x ≤ 1 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / Real.pi
  have hderiv : ∀ t : ℝ, HasDerivAt g (-(Real.pi * (1 - t) * Real.sin (Real.pi * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
        (-Real.sin (Real.pi * t) * Real.pi) t := h2.cos
    have h4 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s) / Real.pi)
        (Real.cos (Real.pi * t) * Real.pi / Real.pi) t := h2.sin.div_const Real.pi
    have hmul := h1.mul h3
    have hadd := hmul.add h4
    convert hadd using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hsin : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1.le)
        (by nlinarith [Real.pi_pos, ht.2])
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    exact neg_nonpos.mpr (by positivity)
  have hgx : mestreTestF x = g x := by simp [mestreTestF, g, hx0, hx1]
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  rw [hgx]
  exact ⟨hg1 ▸ hanti ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1,
    hg0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0⟩

/-- Mestre's integral constant
$M(\lambda) = 2\left(\log(2\pi) + \int_0^\infty \left(\frac{F(x/\lambda)}{e^x - 1} -
\frac{e^{-x}}{x}\right)\,dx\right)$ (Section 2 of `arXiv:1102.4291v2`). -/
noncomputable def mestreConstM (lam : ℝ) : ℝ :=
  2 * (Real.log (2 * Real.pi) +
    ∫ x in Set.Ioi (0 : ℝ),
      (mestreTestF (x / lam) / (Real.exp x - 1) - Real.exp (-x) / x))

/-- Mestre's conditional upper bound $M(\lambda, E)$ for the rank of an elliptic curve
$E / \mathbb{Q}$ of conductor $N$ at parameter $\lambda > 0$ (Section 2 of
`arXiv:1102.4291v2`):
$$M(\lambda, E) = \frac{\pi^2}{8\lambda}\left(\log N - 2 \sum_{p^m \le e^\lambda} b(p^m)
F\!\left(\frac{m\log p}{\lambda}\right)\frac{\log p}{p^m} - M(\lambda)\right).$$ -/
noncomputable def mestreUpperBound (E : WeierstrassCurve ℤ) (N : ℕ) (lam : ℝ) : ℝ :=
  let B : ℕ := Nat.floor (Real.exp lam)
  (Real.pi ^ 2 / (8 * lam)) *
    (Real.log N -
      2 * ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime,
        ∑ m ∈ (Finset.Icc 1 (Nat.log p B)).filter (fun m ↦ (p ^ m : ℝ) ≤ Real.exp lam),
          (mestreCoeffB E N p m : ℝ) * mestreTestF ((m : ℝ) * Real.log p / lam) *
            (Real.log p / (p : ℝ) ^ m) -
      mestreConstM lam)

/-- Under `WeierstrassCurve.BirchSwinnertonDyer` for `curve r s n`, every analytic continuation of
its $L$-series on a domain containing $s = 1$ has order of vanishing at $s = 1$ equal to
`mordellWeilRank r s n`. -/
theorem analyticOrderNatAt_eq_mordellWeilRank_of_bsd {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {F : ℂ → ℂ} {U : Set ℂ}
    (hbsd : @WeierstrassCurve.BirchSwinnertonDyer (curve r s n) (isElliptic_curve hrs hn))
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve r s n).LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderNatAt F 1 = mordellWeilRank r s n := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  exact (hbsd.analyticOrderNatAt_eq_finrank hF h₁).trans (mordellWeilRank_def r s n).symm

/-- Under the global Birch–Swinnerton-Dyer conjecture (`TauCeti.BirchSwinnertonDyerConjecture`),
every analytic continuation of the $L$-series of $E_{n,\theta}$ has order of vanishing at $s = 1$
equal to $r_\theta(n)$. -/
theorem analyticOrderNatAt_eq_mordellWeilRank_of_conjecture {r : ℕ} {s : ℤ} {n : ℕ}
    (hrs : IsRationalCosine r s) (hn : 0 < n) {F : ℂ → ℂ} {U : Set ℂ}
    (hBSD : TauCeti.BirchSwinnertonDyerConjecture)
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve r s n).LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderNatAt F 1 = mordellWeilRank r s n := by
  have : (curve r s n).IsElliptic := isElliptic_curve hrs hn
  exact analyticOrderNatAt_eq_mordellWeilRank_of_bsd hrs hn
    ((TauCeti.birchSwinnertonDyerConjecture_iff.mp hBSD) (curve r s n)) hF h₁

end MestreNagaoAndBounds

end Papers.arxiv_1102_4291
