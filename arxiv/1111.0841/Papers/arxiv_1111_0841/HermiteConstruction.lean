module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo, Xuecheng Pang, "A Non explicit
   counterexample to a problem of quasi-normality", arXiv:1111.0841 (v1),
   https://arxiv.org/abs/1111.0841. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Hermite-Interpolated Polynomial-Exponential Construction (`arXiv:1111.0841`)

This module formalizes the polynomial-exponential building blocks from Section 3 of `main.tex`
(`arXiv:1111.0841v1`, 2011-11-03) on canonical `Polynomial ℂ` and `Complex.exp` carriers under
standard Lean axioms:

1. For each $n \in \mathbb{N}$ and $p \in \mathbb{C}[X]$, we define $g_n(X) = X^n - 1$
   (`nevoPangGPoly n`), $h_n(z) = (z^n - 1) \exp(p(z))$ (`nevoPangH n p z`), the jet-target map
   `nevoPangJet n`, the canonical Hermite interpolant $p_n \in \mathbb{C}[X]$ (`nevoPangP n`) of
   degree `< 4n`, the second-derivative polynomial factor `nevoPangDeriv2Poly n p`, the entire
   removable-singularity quotient `nevoPangEntireQuot n p`, and the closed-disk suprema
   `nevoPangConst n p` and `nevoPangEntireConst n p` on $\overline{\Delta}(0, 2)$.
2. We compute exact formulas for the first four derivatives of $z \mapsto g(z) \exp(p(z))$ for
   entire functions $g, p : \mathbb{C} \to \mathbb{C}$, comparing the exact fourth derivative
   `nevoPangRepairedDeriv4` against the misprinted expression `nevoPangDisplayedDeriv4`.
3. For every $n \ge 1$ and every $n$-th root of unity $\zeta$, `nevoPangP n` satisfies the jet
   conditions up to order $3$, forcing the second, third, and fourth derivatives of
   `nevoPangH n (nevoPangP n)` to vanish at $\zeta$; at $n = 1$, `nevoPangP 1 = 0`.

## Main declarations

* `Papers.arxiv_1111_0841.nevoPangGPoly`, `Papers.arxiv_1111_0841.nevoPangG`,
  `Papers.arxiv_1111_0841.nevoPangH`, `Papers.arxiv_1111_0841.nevoPangJet`,
  `Papers.arxiv_1111_0841.nevoPangP`, `Papers.arxiv_1111_0841.nevoPangDeriv2Poly`,
  `Papers.arxiv_1111_0841.nevoPangEntireQuot`, `Papers.arxiv_1111_0841.nevoPangConst`,
  `Papers.arxiv_1111_0841.nevoPangEntireConst`,
  `Papers.arxiv_1111_0841.nevoPangDisplayedDeriv4`,
  `Papers.arxiv_1111_0841.nevoPangRepairedDeriv4`: Section 3 carriers and candidate vs. repaired
  fourth-derivative expressions.
* `Papers.arxiv_1111_0841.iteratedDeriv_one_mul_exp`,
  `Papers.arxiv_1111_0841.iteratedDeriv_two_mul_exp`,
  `Papers.arxiv_1111_0841.iteratedDeriv_three_mul_exp`,
  `Papers.arxiv_1111_0841.iteratedDeriv_four_mul_exp`,
  `Papers.arxiv_1111_0841.iteratedDeriv_four_mul_exp_sub_displayed`: exact higher derivatives of
  $g \cdot (\exp \circ p)$ and fourth-derivative discrepancy formula.
* `Papers.arxiv_1111_0841.nevoPangP_natDegree_lt`,
  `Papers.arxiv_1111_0841.nevoPangP_iteratedDeriv_eq`,
  `Papers.arxiv_1111_0841.nevoPangP_one_eq_zero`,
  `Papers.arxiv_1111_0841.nevoPangH_iteratedDeriv_eq_zero_of_jet`,
  `Papers.arxiv_1111_0841.nevoPangH_iteratedDeriv_roots_of_unity`: Hermite interpolation degree
  bound, root-of-unity jet matching, base case $p_1 = 0$, and vanishing of $h_n'', h_n''',
  h_n^{(4)}$ at all $n$-th roots of unity.

## Source correspondence

* `main.tex` (`arXiv:1111.0841v1`): Section 3, lines 409–462 (including eqs. `(7)`–`(9)` at lines
  416–448 and Hermite interpolation at lines 453–456).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Metric Polynomial
open scoped Topology Nat

section Section3Construction

/-- The auxiliary polynomial $g_n(X) = X^n - 1 \in \mathbb{C}[X]$. -/
noncomputable def nevoPangGPoly (n : ℕ) : ℂ[X] := X ^ n - 1

/-- Definitional unfolding of `nevoPangGPoly`. -/
theorem nevoPangGPoly_def (n : ℕ) : nevoPangGPoly n = X ^ n - 1 := by rfl

/-- The auxiliary function $g_n(z) = z^n - 1$. -/
noncomputable def nevoPangG (n : ℕ) (z : ℂ) : ℂ := z ^ n - 1

/-- Definitional unfolding of `nevoPangG`. -/
theorem nevoPangG_def (n : ℕ) (z : ℂ) : nevoPangG n z = z ^ n - 1 := by rfl

/-- Evaluation of `nevoPangGPoly n` at `z` agrees with `nevoPangG n z`. -/
@[simp, grind =]
theorem nevoPangG_eq_eval (n : ℕ) (z : ℂ) : nevoPangG n z = (nevoPangGPoly n).eval z := by
  simp [nevoPangG_def, nevoPangGPoly_def]

/-- Entirety of `nevoPangG n` on `ℂ` for every `n : ℕ`. -/
theorem nevoPangG_differentiable (n : ℕ) : Differentiable ℂ (nevoPangG n) := by
  rw [funext (nevoPangG_def n)]
  exact (differentiable_pow n).sub (differentiable_const 1)

/-- The product function $h_n(z) = (z^n - 1) \exp(p(z))$. -/
noncomputable def nevoPangH (n : ℕ) (p : ℂ[X]) (z : ℂ) : ℂ :=
  (z ^ n - 1) * Complex.exp (p.eval z)

/-- Definitional unfolding of `nevoPangH`. -/
theorem nevoPangH_def (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    nevoPangH n p z = (z ^ n - 1) * Complex.exp (p.eval z) := by rfl

/-- Factorization of `nevoPangH n p` as `nevoPangG n` times `exp ∘ p.eval`. -/
theorem nevoPangH_eq_nevoPangG_mul_exp (n : ℕ) (p : ℂ[X]) :
    nevoPangH n p = fun z ↦ nevoPangG n z * Complex.exp (p.eval z) := by
  ext z
  rw [nevoPangH_def, nevoPangG_def]

/-- Factorization of `nevoPangH n p` using `(nevoPangGPoly n).eval`. -/
theorem nevoPangH_eq_eval_mul_exp (n : ℕ) (p : ℂ[X]) :
    nevoPangH n p = fun z ↦ (nevoPangGPoly n).eval z * Complex.exp (p.eval z) := by
  ext z
  simp [nevoPangH_def, nevoPangGPoly_def]

/-- Entirety of `nevoPangH n p` on `ℂ` for every `n : ℕ` and `p : ℂ[X]`. -/
theorem nevoPangH_differentiable (n : ℕ) (p : ℂ[X]) :
    Differentiable ℂ (nevoPangH n p) := by
  rw [nevoPangH_eq_nevoPangG_mul_exp]
  exact (nevoPangG_differentiable n).mul (Complex.differentiable_exp.comp p.differentiable)

/-- The derivative-jet target `d z j` (`j = 1, 2, 3`) for $p$ at $z$ forcing the second, third,
and fourth derivatives of $(w^n - 1) \exp(p(w))$ to vanish at a simple root $z$ of $w^n - 1$,
with value `0` at order `0` and for orders `≥ 4`. -/
noncomputable def nevoPangJet (n : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  let g1 := (derivative (nevoPangGPoly n)).eval z
  let g2 := (derivative^[2] (nevoPangGPoly n)).eval z
  let g3 := (derivative^[3] (nevoPangGPoly n)).eval z
  let g4 := (derivative^[4] (nevoPangGPoly n)).eval z
  let p1 := -g2 / (2 * g1)
  let p2 := -(g3 + 3 * g2 * p1 + 3 * g1 * p1 ^ 2) / (3 * g1)
  let p3 := -(g4 + 4 * g3 * p1 + 6 * g2 * p2 + 6 * g2 * p1 ^ 2 +
    12 * g1 * p1 * p2 + 4 * g1 * p1 ^ 3) / (4 * g1)
  if j = 1 then p1 else if j = 2 then p2 else if j = 3 then p3 else 0

/-- Evaluation of `nevoPangJet` at order `0`. -/
@[simp, grind =]
theorem nevoPangJet_zero (n : ℕ) (z : ℂ) : nevoPangJet n z 0 = 0 := by
  simp [nevoPangJet]

/-- Evaluation of `nevoPangJet` at order `1`. -/
theorem nevoPangJet_one (n : ℕ) (z : ℂ) :
    nevoPangJet n z 1 =
      -(derivative^[2] (nevoPangGPoly n)).eval z /
        (2 * (derivative (nevoPangGPoly n)).eval z) := by
  simp [nevoPangJet]

/-- Evaluation of `nevoPangJet` at order `2`. -/
theorem nevoPangJet_two (n : ℕ) (z : ℂ) :
    nevoPangJet n z 2 =
      -((derivative^[3] (nevoPangGPoly n)).eval z +
          3 * (derivative^[2] (nevoPangGPoly n)).eval z * nevoPangJet n z 1 +
          3 * (derivative (nevoPangGPoly n)).eval z * nevoPangJet n z 1 ^ 2) /
        (3 * (derivative (nevoPangGPoly n)).eval z) := by
  simp [nevoPangJet]

/-- Evaluation of `nevoPangJet` at order `3`. -/
theorem nevoPangJet_three (n : ℕ) (z : ℂ) :
    nevoPangJet n z 3 =
      -((derivative^[4] (nevoPangGPoly n)).eval z +
          4 * (derivative^[3] (nevoPangGPoly n)).eval z * nevoPangJet n z 1 +
          6 * (derivative^[2] (nevoPangGPoly n)).eval z * nevoPangJet n z 2 +
          6 * (derivative^[2] (nevoPangGPoly n)).eval z * nevoPangJet n z 1 ^ 2 +
          12 * (derivative (nevoPangGPoly n)).eval z * nevoPangJet n z 1 * nevoPangJet n z 2 +
          4 * (derivative (nevoPangGPoly n)).eval z * nevoPangJet n z 1 ^ 3) /
        (4 * (derivative (nevoPangGPoly n)).eval z) := by
  simp [nevoPangJet]

/-- The Hermite interpolating polynomial $p_n \in \mathbb{C}[X]$ of degree `< 4n` matching
`nevoPangJet n` up to order `3` at every $n$-th root of unity. -/
noncomputable def nevoPangP (n : ℕ) : ℂ[X] :=
  PaperLib.Polynomial.hermiteInterpolant ((nevoPangGPoly n) ^ 4) (nevoPangJet n)

/-- Definitional unfolding of `nevoPangP`. -/
theorem nevoPangP_def (n : ℕ) :
    nevoPangP n =
      PaperLib.Polynomial.hermiteInterpolant ((nevoPangGPoly n) ^ 4) (nevoPangJet n) := by
  rfl

/-- The polynomial factor $P_2 = g_n'' + 2 g_n' p' + g_n (p'' + p'^2)$ in
$h_n''(z) = P_2(z) \exp(p(z))$. -/
noncomputable def nevoPangDeriv2Poly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  derivative^[2] (nevoPangGPoly n) + 2 * derivative (nevoPangGPoly n) * derivative p +
    nevoPangGPoly n * (derivative^[2] p + derivative p ^ 2)

/-- Definitional unfolding of `nevoPangDeriv2Poly`. -/
theorem nevoPangDeriv2Poly_def (n : ℕ) (p : ℂ[X]) :
    nevoPangDeriv2Poly n p =
      derivative^[2] (nevoPangGPoly n) + 2 * derivative (nevoPangGPoly n) * derivative p +
        nevoPangGPoly n * (derivative^[2] p + derivative p ^ 2) := by rfl

/-- The entire quotient $(P_2 /ₘ g_n^3)(z) \exp(-2 p(z))$ extending $h_n''(z) / h_n(z)^3$ across
the $n$-th roots of unity. -/
noncomputable def nevoPangEntireQuot (n : ℕ) (p : ℂ[X]) (z : ℂ) : ℂ :=
  (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).eval z * Complex.exp (-2 * p.eval z)

/-- Definitional unfolding of `nevoPangEntireQuot`. -/
theorem nevoPangEntireQuot_def (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    nevoPangEntireQuot n p z =
      (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).eval z *
        Complex.exp (-2 * p.eval z) := by rfl

/-- Entirety of the removable-singularity quotient `nevoPangEntireQuot n p` on `ℂ`. -/
theorem nevoPangEntireQuot_differentiable (n : ℕ) (p : ℂ[X]) :
    Differentiable ℂ (nevoPangEntireQuot n p) := by
  rw [funext (nevoPangEntireQuot_def n p)]
  exact (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).differentiable.mul
    (Complex.differentiable_exp.comp (p.differentiable.const_mul (-2)))

/-- The supremum $c_n = \sup_{z \in \overline{\Delta}(0, 2)} |h_n''(z) / h_n(z)^3|$ over
`Metric.closedBall (0 : ℂ) 2`. -/
noncomputable def nevoPangConst (n : ℕ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z ↦ ‖iteratedDeriv 2 (nevoPangH n p) z / nevoPangH n p z ^ 3‖) ''
    Metric.closedBall 0 2)

/-- Definitional unfolding of `nevoPangConst`. -/
theorem nevoPangConst_def (n : ℕ) (p : ℂ[X]) :
    nevoPangConst n p =
      sSup ((fun z ↦ ‖iteratedDeriv 2 (nevoPangH n p) z / nevoPangH n p z ^ 3‖) ''
        Metric.closedBall 0 2) := by rfl

/-- Maximum modulus of the holomorphic extension `nevoPangEntireQuot n p` on
$\overline{\Delta}(0, 2)$. -/
noncomputable def nevoPangEntireConst (n : ℕ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z ↦ ‖nevoPangEntireQuot n p z‖) '' Metric.closedBall 0 2)

/-- Definitional unfolding of `nevoPangEntireConst`. -/
theorem nevoPangEntireConst_def (n : ℕ) (p : ℂ[X]) :
    nevoPangEntireConst n p =
      sSup ((fun z ↦ ‖nevoPangEntireQuot n p z‖) '' Metric.closedBall 0 2) := by rfl

/-- Candidate fourth-derivative expression for $g \cdot (\exp \circ p)$ carrying coefficient `2`
(rather than `4`) on $g p' p^{(3)}$. -/
noncomputable def nevoPangDisplayedDeriv4 (g p : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (p z) * (iteratedDeriv 4 g z + 4 * iteratedDeriv 3 g z * deriv p z +
    6 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 4 * deriv g z * iteratedDeriv 3 p z +
    g z * iteratedDeriv 4 p z + 6 * iteratedDeriv 2 g z * deriv p z ^ 2 +
    12 * deriv g z * deriv p z * iteratedDeriv 2 p z + 3 * g z * iteratedDeriv 2 p z ^ 2 +
    2 * g z * deriv p z * iteratedDeriv 3 p z + 4 * deriv g z * deriv p z ^ 3 +
    6 * g z * deriv p z ^ 2 * iteratedDeriv 2 p z + g z * deriv p z ^ 4)

/-- Definitional unfolding of `nevoPangDisplayedDeriv4`. -/
theorem nevoPangDisplayedDeriv4_def (g p : ℂ → ℂ) (z : ℂ) :
    nevoPangDisplayedDeriv4 g p z =
      Complex.exp (p z) * (iteratedDeriv 4 g z + 4 * iteratedDeriv 3 g z * deriv p z +
        6 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 4 * deriv g z * iteratedDeriv 3 p z +
        g z * iteratedDeriv 4 p z + 6 * iteratedDeriv 2 g z * deriv p z ^ 2 +
        12 * deriv g z * deriv p z * iteratedDeriv 2 p z + 3 * g z * iteratedDeriv 2 p z ^ 2 +
        2 * g z * deriv p z * iteratedDeriv 3 p z + 4 * deriv g z * deriv p z ^ 3 +
        6 * g z * deriv p z ^ 2 * iteratedDeriv 2 p z + g z * deriv p z ^ 4) := by rfl

/-- Exact fourth-derivative expression for $g \cdot (\exp \circ p)$, carrying coefficient `4` on
$g p' p^{(3)}$. -/
noncomputable def nevoPangRepairedDeriv4 (g p : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (p z) * (iteratedDeriv 4 g z + 4 * iteratedDeriv 3 g z * deriv p z +
    6 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 4 * deriv g z * iteratedDeriv 3 p z +
    g z * iteratedDeriv 4 p z + 6 * iteratedDeriv 2 g z * deriv p z ^ 2 +
    12 * deriv g z * deriv p z * iteratedDeriv 2 p z + 3 * g z * iteratedDeriv 2 p z ^ 2 +
    4 * g z * deriv p z * iteratedDeriv 3 p z + 4 * deriv g z * deriv p z ^ 3 +
    6 * g z * deriv p z ^ 2 * iteratedDeriv 2 p z + g z * deriv p z ^ 4)

/-- Definitional unfolding of `nevoPangRepairedDeriv4`. -/
theorem nevoPangRepairedDeriv4_def (g p : ℂ → ℂ) (z : ℂ) :
    nevoPangRepairedDeriv4 g p z =
      Complex.exp (p z) * (iteratedDeriv 4 g z + 4 * iteratedDeriv 3 g z * deriv p z +
        6 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 4 * deriv g z * iteratedDeriv 3 p z +
        g z * iteratedDeriv 4 p z + 6 * iteratedDeriv 2 g z * deriv p z ^ 2 +
        12 * deriv g z * deriv p z * iteratedDeriv 2 p z + 3 * g z * iteratedDeriv 2 p z ^ 2 +
        4 * g z * deriv p z * iteratedDeriv 3 p z + 4 * deriv g z * deriv p z ^ 3 +
        6 * g z * deriv p z ^ 2 * iteratedDeriv 2 p z + g z * deriv p z ^ 4) := by rfl

end Section3Construction

section DerivativeFormulas

private lemma deriv_mul_exp {g p : ℂ → ℂ} (hg : Differentiable ℂ g) (hp : Differentiable ℂ p) :
    deriv (fun z ↦ g z * Complex.exp (p z)) =
      fun z ↦ (deriv g z + g z * deriv p z) * Complex.exp (p z) := by
  ext z
  have h1 := (hg z).hasDerivAt
  have h2 := (hp z).hasDerivAt.cexp
  have hmul : HasDerivAt (fun w ↦ g w * Complex.exp (p w))
      (deriv g z * Complex.exp (p z) + g z * (Complex.exp (p z) * deriv p z)) z :=
    h1.mul h2
  rw [hmul.deriv]
  ring

/-- First derivative of `z ↦ g z * exp (p z)` for entire functions `g, p`. -/
theorem iteratedDeriv_one_mul_exp {g p : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Differentiable ℂ p) (z : ℂ) :
    iteratedDeriv 1 (fun w ↦ g w * Complex.exp (p w)) z =
      Complex.exp (p z) * (deriv g z + g z * deriv p z) := by
  rw [iteratedDeriv_one, deriv_mul_exp hg hp]
  ring

/-- Second derivative of `z ↦ g z * exp (p z)` for entire functions `g, p`. -/
theorem iteratedDeriv_two_mul_exp {g p : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Differentiable ℂ p) (z : ℂ) :
    iteratedDeriv 2 (fun w ↦ g w * Complex.exp (p w)) z =
      Complex.exp (p z) *
        (iteratedDeriv 2 g z + 2 * deriv g z * deriv p z + g z * iteratedDeriv 2 p z +
          g z * deriv p z ^ 2) := by
  let q : ℂ → ℂ := fun w ↦ deriv g w + g w * deriv p w
  have hg1 : Differentiable ℂ (deriv g) := by
    simpa [iteratedDeriv_one] using hg.iteratedDeriv 1
  have hp1 : Differentiable ℂ (deriv p) := by
    simpa [iteratedDeriv_one] using hp.iteratedDeriv 1
  have hq : Differentiable ℂ q := hg1.add (hg.mul hp1)
  have hderiv1 : iteratedDeriv 1 (fun w ↦ g w * Complex.exp (p w)) =
      fun w ↦ q w * Complex.exp (p w) := by
    ext w
    rw [iteratedDeriv_one, deriv_mul_exp hg hp]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hderiv1, deriv_mul_exp hq hp]
  have hqd : HasDerivAt q
      (iteratedDeriv 2 g z + (deriv g z * deriv p z + g z * iteratedDeriv 2 p z)) z := by
    have hg' : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
      simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
        (hg1 z).hasDerivAt
    have hp' : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z := by
      simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
        (hp1 z).hasDerivAt
    exact hg'.add ((hg z).hasDerivAt.mul hp')
  have hq_eq : deriv q z =
      iteratedDeriv 2 g z + (deriv g z * deriv p z + g z * iteratedDeriv 2 p z) := hqd.deriv
  dsimp only
  rw [hq_eq]
  dsimp only [q]
  ring

/-- Third derivative of `z ↦ g z * exp (p z)` for entire functions `g, p`. -/
theorem iteratedDeriv_three_mul_exp {g p : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Differentiable ℂ p) (z : ℂ) :
    iteratedDeriv 3 (fun w ↦ g w * Complex.exp (p w)) z =
      Complex.exp (p z) *
        (iteratedDeriv 3 g z + 3 * iteratedDeriv 2 g z * deriv p z +
          3 * deriv g z * iteratedDeriv 2 p z + g z * iteratedDeriv 3 p z +
          3 * deriv g z * deriv p z ^ 2 + 3 * g z * deriv p z * iteratedDeriv 2 p z +
          g z * deriv p z ^ 3) := by
  let q : ℂ → ℂ := fun w ↦
    iteratedDeriv 2 g w + 2 * deriv g w * deriv p w + g w * iteratedDeriv 2 p w +
      g w * deriv p w ^ 2
  have hg1 : Differentiable ℂ (deriv g) := by
    simpa [iteratedDeriv_one] using hg.iteratedDeriv 1
  have hg2 : Differentiable ℂ (iteratedDeriv 2 g) := hg.iteratedDeriv 2
  have hp1 : Differentiable ℂ (deriv p) := by
    simpa [iteratedDeriv_one] using hp.iteratedDeriv 1
  have hp2 : Differentiable ℂ (iteratedDeriv 2 p) := hp.iteratedDeriv 2
  have hq : Differentiable ℂ q :=
    ((hg2.add ((hg1.const_mul 2).mul hp1)).add (hg.mul hp2)).add (hg.mul (hp1.pow 2))
  have hderiv2 : iteratedDeriv 2 (fun w ↦ g w * Complex.exp (p w)) =
      fun w ↦ q w * Complex.exp (p w) := by
    ext w
    rw [iteratedDeriv_two_mul_exp hg hp]
    dsimp only [q]
    ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hderiv2, deriv_mul_exp hq hp]
  have hdg : HasDerivAt g (deriv g z) z := (hg z).hasDerivAt
  have hdg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
    simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
      (hg1 z).hasDerivAt
  have hdg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z := by
    simpa [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] using (hg2 z).hasDerivAt
  have hdp1 : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z := by
    simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
      (hp1 z).hasDerivAt
  have hdp2 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p z) z := by
    simpa [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] using (hp2 z).hasDerivAt
  have hd1 : HasDerivAt (fun w ↦ 2 * deriv g w * deriv p w)
      (2 * iteratedDeriv 2 g z * deriv p z + 2 * deriv g z * iteratedDeriv 2 p z) z := by
    have hmul : HasDerivAt (fun w ↦ (2 * deriv g w) * deriv p w)
        ((2 * iteratedDeriv 2 g z) * deriv p z + (2 * deriv g z) * iteratedDeriv 2 p z) z :=
      (hdg1.const_mul 2).mul hdp1
    simpa [mul_assoc] using hmul
  have hd2 : HasDerivAt (fun w ↦ g w * iteratedDeriv 2 p w)
      (deriv g z * iteratedDeriv 2 p z + g z * iteratedDeriv 3 p z) z :=
    hdg.mul hdp2
  have hd3 : HasDerivAt (fun w ↦ g w * deriv p w ^ 2)
      (deriv g z * deriv p z ^ 2 + g z * (2 * deriv p z * iteratedDeriv 2 p z)) z := by
    have hpow : HasDerivAt (fun w ↦ deriv p w ^ 2) (2 * deriv p z * iteratedDeriv 2 p z) z := by
      convert hdp1.pow 2 using 1
      ring
    exact hdg.mul hpow
  have hqd : HasDerivAt q
      (iteratedDeriv 3 g z +
        (2 * iteratedDeriv 2 g z * deriv p z + 2 * deriv g z * iteratedDeriv 2 p z) +
        (deriv g z * iteratedDeriv 2 p z + g z * iteratedDeriv 3 p z) +
        (deriv g z * deriv p z ^ 2 + g z * (2 * deriv p z * iteratedDeriv 2 p z))) z := by
    change HasDerivAt (fun w ↦ iteratedDeriv 2 g w + 2 * deriv g w * deriv p w +
      g w * iteratedDeriv 2 p w + g w * deriv p w ^ 2) _ z
    exact ((hdg2.add hd1).add hd2).add hd3
  have hq_eq : deriv q z = _ := hqd.deriv
  dsimp only
  rw [hq_eq]
  dsimp only [q]
  ring

/-- Exact fourth derivative of `z ↦ g z * exp (p z)` for entire functions `g, p`: it equals
`nevoPangRepairedDeriv4 g p z`, carrying coefficient `4` on `g z * deriv p z * iteratedDeriv 3 p z`.
-/
theorem iteratedDeriv_four_mul_exp {g p : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Differentiable ℂ p) (z : ℂ) :
    iteratedDeriv 4 (fun w ↦ g w * Complex.exp (p w)) z = nevoPangRepairedDeriv4 g p z := by
  let q : ℂ → ℂ := fun w ↦
    iteratedDeriv 3 g w + 3 * iteratedDeriv 2 g w * deriv p w +
      3 * deriv g w * iteratedDeriv 2 p w + g w * iteratedDeriv 3 p w +
      3 * deriv g w * deriv p w ^ 2 + 3 * g w * deriv p w * iteratedDeriv 2 p w +
      g w * deriv p w ^ 3
  have hg1 : Differentiable ℂ (deriv g) := by
    simpa [iteratedDeriv_one] using hg.iteratedDeriv 1
  have hg2 : Differentiable ℂ (iteratedDeriv 2 g) := hg.iteratedDeriv 2
  have hg3 : Differentiable ℂ (iteratedDeriv 3 g) := hg.iteratedDeriv 3
  have hp1 : Differentiable ℂ (deriv p) := by
    simpa [iteratedDeriv_one] using hp.iteratedDeriv 1
  have hp2 : Differentiable ℂ (iteratedDeriv 2 p) := hp.iteratedDeriv 2
  have hp3 : Differentiable ℂ (iteratedDeriv 3 p) := hp.iteratedDeriv 3
  have hq : Differentiable ℂ q :=
    ((((((hg3.add ((hg2.const_mul 3).mul hp1)).add ((hg1.const_mul 3).mul hp2)).add
      (hg.mul hp3)).add ((hg1.const_mul 3).mul (hp1.pow 2))).add
      (((hg.const_mul 3).mul hp1).mul hp2)).add (hg.mul (hp1.pow 3)))
  have hderiv3 : iteratedDeriv 3 (fun w ↦ g w * Complex.exp (p w)) =
      fun w ↦ q w * Complex.exp (p w) := by
    ext w
    rw [iteratedDeriv_three_mul_exp hg hp]
    dsimp only [q]
    ring
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hderiv3, deriv_mul_exp hq hp,
    nevoPangRepairedDeriv4_def]
  have hdg : HasDerivAt g (deriv g z) z := (hg z).hasDerivAt
  have hdg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
    simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
      (hg1 z).hasDerivAt
  have hdg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z := by
    simpa [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] using (hg2 z).hasDerivAt
  have hdg3 : HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g z) z := by
    simpa [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ] using (hg3 z).hasDerivAt
  have hdp1 : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z := by
    simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
      (hp1 z).hasDerivAt
  have hdp2 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p z) z := by
    simpa [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] using (hp2 z).hasDerivAt
  have hdp3 : HasDerivAt (iteratedDeriv 3 p) (iteratedDeriv 4 p z) z := by
    simpa [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ] using (hp3 z).hasDerivAt
  have hd1 : HasDerivAt (fun w ↦ 3 * iteratedDeriv 2 g w * deriv p w)
      (3 * iteratedDeriv 3 g z * deriv p z + 3 * iteratedDeriv 2 g z * iteratedDeriv 2 p z) z := by
    convert (hdg2.const_mul 3).mul hdp1 using 1
  have hd2 : HasDerivAt (fun w ↦ 3 * deriv g w * iteratedDeriv 2 p w)
      (3 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 3 * deriv g z * iteratedDeriv 3 p z) z := by
    convert (hdg1.const_mul 3).mul hdp2 using 1
  have hd3 : HasDerivAt (fun w ↦ g w * iteratedDeriv 3 p w)
      (deriv g z * iteratedDeriv 3 p z + g z * iteratedDeriv 4 p z) z :=
    hdg.mul hdp3
  have hd4 : HasDerivAt (fun w ↦ 3 * deriv g w * deriv p w ^ 2)
      (3 * iteratedDeriv 2 g z * deriv p z ^ 2 +
        3 * deriv g z * (2 * deriv p z * iteratedDeriv 2 p z)) z := by
    have hpow : HasDerivAt (fun w ↦ deriv p w ^ 2) (2 * deriv p z * iteratedDeriv 2 p z) z := by
      convert hdp1.pow 2 using 1
      ring
    convert (hdg1.const_mul 3).mul hpow using 1
  have hd5 : HasDerivAt (fun w ↦ 3 * g w * deriv p w * iteratedDeriv 2 p w)
      ((3 * deriv g z * deriv p z + 3 * g z * iteratedDeriv 2 p z) * iteratedDeriv 2 p z +
        3 * g z * deriv p z * iteratedDeriv 3 p z) z := by
    have h12 : HasDerivAt (fun w ↦ 3 * g w * deriv p w)
        (3 * deriv g z * deriv p z + 3 * g z * iteratedDeriv 2 p z) z := by
      convert (hdg.const_mul 3).mul hdp1 using 1
    exact h12.mul hdp2
  have hd6 : HasDerivAt (fun w ↦ g w * deriv p w ^ 3)
      (deriv g z * deriv p z ^ 3 + g z * (3 * deriv p z ^ 2 * iteratedDeriv 2 p z)) z := by
    have hpow : HasDerivAt (fun w ↦ deriv p w ^ 3)
        (3 * deriv p z ^ 2 * iteratedDeriv 2 p z) z := by
      convert hdp1.pow 3 using 1
    exact hdg.mul hpow
  have hqd : HasDerivAt q
      (iteratedDeriv 4 g z +
        (3 * iteratedDeriv 3 g z * deriv p z + 3 * iteratedDeriv 2 g z * iteratedDeriv 2 p z) +
        (3 * iteratedDeriv 2 g z * iteratedDeriv 2 p z + 3 * deriv g z * iteratedDeriv 3 p z) +
        (deriv g z * iteratedDeriv 3 p z + g z * iteratedDeriv 4 p z) +
        (3 * iteratedDeriv 2 g z * deriv p z ^ 2 +
          3 * deriv g z * (2 * deriv p z * iteratedDeriv 2 p z)) +
        ((3 * deriv g z * deriv p z + 3 * g z * iteratedDeriv 2 p z) * iteratedDeriv 2 p z +
          3 * g z * deriv p z * iteratedDeriv 3 p z) +
        (deriv g z * deriv p z ^ 3 + g z * (3 * deriv p z ^ 2 * iteratedDeriv 2 p z))) z := by
    change HasDerivAt (fun w ↦ iteratedDeriv 3 g w + 3 * iteratedDeriv 2 g w * deriv p w +
      3 * deriv g w * iteratedDeriv 2 p w + g w * iteratedDeriv 3 p w +
      3 * deriv g w * deriv p w ^ 2 + 3 * g w * deriv p w * iteratedDeriv 2 p w +
      g w * deriv p w ^ 3) _ z
    exact ((((((hdg3.add hd1).add hd2).add hd3).add hd4).add hd5).add hd6)
  have hq_eq : deriv q z = _ := hqd.deriv
  dsimp only
  rw [hq_eq]
  dsimp only [q]
  ring

/-- Difference between the true fourth derivative of `g * exp ∘ p` and `nevoPangDisplayedDeriv4`:
the discrepancy equals `2 * exp (p z) * g z * deriv p z * iteratedDeriv 3 p z`. -/
theorem iteratedDeriv_four_mul_exp_sub_displayed {g p : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : Differentiable ℂ p) (z : ℂ) :
    iteratedDeriv 4 (fun w ↦ g w * Complex.exp (p w)) z - nevoPangDisplayedDeriv4 g p z =
      2 * Complex.exp (p z) * g z * deriv p z * iteratedDeriv 3 p z := by
  rw [iteratedDeriv_four_mul_exp hg hp z, nevoPangRepairedDeriv4_def, nevoPangDisplayedDeriv4_def]
  ring

end DerivativeFormulas

section InterpolationConstruction

/-- Monicity of `nevoPangGPoly n` for `n ≥ 1`. -/
theorem nevoPangGPoly_monic {n : ℕ} (hn : 1 ≤ n) : (nevoPangGPoly n).Monic := by
  rw [nevoPangGPoly_def]
  exact Polynomial.monic_X_pow_sub_C 1 (by omega)

/-- Monicity of `(nevoPangGPoly n) ^ 4` for `n ≥ 1`. -/
theorem nevoPangGPoly_pow_four_monic {n : ℕ} (hn : 1 ≤ n) :
    ((nevoPangGPoly n) ^ 4).Monic :=
  (nevoPangGPoly_monic hn).pow 4

/-- Exact degree `(nevoPangGPoly n).natDegree = n` for all `n : ℕ`. -/
theorem nevoPangGPoly_natDegree (n : ℕ) :
    (nevoPangGPoly n).natDegree = n := by
  rw [nevoPangGPoly_def, ← C_1]
  exact Polynomial.natDegree_X_pow_sub_C (R := ℂ) (1 : ℂ)

/-- Exact degree `((nevoPangGPoly n) ^ 4).natDegree = 4 * n` for all `n : ℕ`. -/
theorem nevoPangGPoly_pow_four_natDegree (n : ℕ) :
    ((nevoPangGPoly n) ^ 4).natDegree = 4 * n := by
  rw [Polynomial.natDegree_pow, nevoPangGPoly_natDegree n, mul_comm]

private lemma nevoPangGPoly_derivative_ne_zero {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ^ n = 1) :
    (derivative (nevoPangGPoly n)).eval ζ ≠ 0 := by
  rw [nevoPangGPoly_def, derivative_sub, derivative_one, sub_zero, derivative_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h, show n ≠ 0 by omega] at hζ
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hζ0)

/-- Every `n`-th root of unity is a simple root of `nevoPangGPoly n` for `n ≥ 1`. -/
theorem nevoPangGPoly_rootMultiplicity_of_root {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ^ n = 1) :
    (nevoPangGPoly n).rootMultiplicity ζ = 1 := by
  have hne : nevoPangGPoly n ≠ 0 := (nevoPangGPoly_monic hn).ne_zero
  have hrt : (nevoPangGPoly n).IsRoot ζ := by
    simp [IsRoot.def, nevoPangGPoly_def, hζ]
  have hpos : 1 ≤ (nevoPangGPoly n).rootMultiplicity ζ :=
    (rootMultiplicity_pos hne).mpr hrt
  have hle : (nevoPangGPoly n).rootMultiplicity ζ ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < (nevoPangGPoly n).rootMultiplicity ζ := Nat.lt_of_not_ge hgt
    have hdvd : (X - C ζ) ^ 2 ∣ nevoPangGPoly n :=
      (le_rootMultiplicity_iff hne).mp h1lt
    have hder : (X - C ζ) ∣ derivative (nevoPangGPoly n) := by
      simpa using pow_sub_dvd_iterate_derivative_of_pow_dvd 1 hdvd
    have hder0 : (derivative (nevoPangGPoly n)).eval ζ = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero hder (by simp)
    exact nevoPangGPoly_derivative_ne_zero hn hζ hder0
  omega

/-- Every `n`-th root of unity has multiplicity `4` in `(nevoPangGPoly n) ^ 4` for `n ≥ 1`. -/
theorem nevoPangGPoly_pow_four_rootMultiplicity {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ^ n = 1) :
    ((nevoPangGPoly n) ^ 4).rootMultiplicity ζ = 4 := by
  have hne : nevoPangGPoly n ≠ 0 := (nevoPangGPoly_monic hn).ne_zero
  have h2 : (nevoPangGPoly n ^ 2).rootMultiplicity ζ =
      (nevoPangGPoly n).rootMultiplicity ζ + (nevoPangGPoly n).rootMultiplicity ζ := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hne hne)]
  have h4 : (nevoPangGPoly n ^ 4).rootMultiplicity ζ =
      (nevoPangGPoly n ^ 2).rootMultiplicity ζ + (nevoPangGPoly n ^ 2).rootMultiplicity ζ := by
    rw [show (nevoPangGPoly n) ^ 4 = (nevoPangGPoly n ^ 2) * (nevoPangGPoly n ^ 2) by ring,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hne) (pow_ne_zero 2 hne))]
  rw [h4, h2, nevoPangGPoly_rootMultiplicity_of_root hn hζ]

/-- Degree bound for the Hermite interpolant `nevoPangP n`: for `n ≥ 1`,
`(nevoPangP n).natDegree < 4 * n` (hence `≤ 4 * n - 1`). -/
theorem nevoPangP_natDegree_lt {n : ℕ} (hn : 1 ≤ n) : (nevoPangP n).natDegree < 4 * n := by
  rw [nevoPangP_def, ← nevoPangGPoly_pow_four_natDegree n]
  refine PaperLib.Polynomial.natDegree_hermiteInterpolant_lt
    (nevoPangGPoly_pow_four_monic hn) ?_ (nevoPangJet n)
  rw [nevoPangGPoly_pow_four_natDegree n]
  omega

/-- For `n ≥ 1` and every `n`-th root of unity `ζ`, `nevoPangP n` matches `nevoPangJet n ζ j`
for `j ∈ {0, 1, 2, 3}`. -/
theorem nevoPangP_iteratedDeriv_eq {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ^ n = 1) {j : ℕ}
    (hj : j < 4) :
    iteratedDeriv j (fun z ↦ (nevoPangP n).eval z) ζ = nevoPangJet n ζ j := by
  rw [nevoPangP_def]
  refine PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant
    (nevoPangGPoly_pow_four_monic hn) (nevoPangJet n) ?_
  rwa [nevoPangGPoly_pow_four_rootMultiplicity hn hζ]

private lemma nevoPangJet_one_n1 (z : ℂ) :
    nevoPangJet 1 z 1 = 0 ∧ nevoPangJet 1 z 2 = 0 ∧ nevoPangJet 1 z 3 = 0 := by
  have hg2 : (derivative^[2] (nevoPangGPoly 1)).eval z = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hg3 : (derivative^[3] (nevoPangGPoly 1)).eval z = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hg4 : (derivative^[4] (nevoPangGPoly 1)).eval z = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have h1 : nevoPangJet 1 z 1 = 0 := by rw [nevoPangJet_one, hg2]; simp
  have h2 : nevoPangJet 1 z 2 = 0 := by rw [nevoPangJet_two, hg3, h1]; simp
  have h3 : nevoPangJet 1 z 3 = 0 := by rw [nevoPangJet_three, hg4, hg3, hg2, h1, h2]; simp
  exact ⟨h1, h2, h3⟩

/-- At `n = 1`, the Hermite interpolant `nevoPangP 1` vanishes identically. -/
theorem nevoPangP_one_eq_zero : nevoPangP 1 = 0 := by
  rw [nevoPangP_def]
  refine (PaperLib.Polynomial.eq_hermiteInterpolant_of_degree_lt
    (nevoPangGPoly_pow_four_monic le_rfl) (IsAlgClosed.splits _) ?_ ?_).symm
  · rw [degree_zero, degree_eq_natDegree (nevoPangGPoly_pow_four_monic le_rfl).ne_zero]
    exact WithBot.bot_lt_coe _
  · intro μ j hj
    have hrt : ((nevoPangGPoly 1) ^ 4).IsRoot μ :=
      (rootMultiplicity_pos (nevoPangGPoly_pow_four_monic le_rfl).ne_zero).mp
        ((Nat.zero_le j).trans_lt hj)
    have hμ : μ = 1 := by simpa [IsRoot.def, nevoPangGPoly_def, sub_eq_zero] using hrt
    subst hμ
    rw [nevoPangGPoly_pow_four_rootMultiplicity le_rfl (one_pow 1)] at hj
    have hjet := nevoPangJet_one_n1 (1 : ℂ)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp [hjet]

/-- Vanishing of `h_n''`, `h_n'''`, and `h_n''''` at an `n`-th root of unity `ζ` whenever the
first three derivatives of `p : ℂ[X]` at `ζ` match `nevoPangJet n ζ`. -/
theorem nevoPangH_iteratedDeriv_eq_zero_of_jet {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} {ζ : ℂ}
    (hζ : ζ ^ n = 1)
    (hp1 : deriv (fun z ↦ p.eval z) ζ = nevoPangJet n ζ 1)
    (hp2 : iteratedDeriv 2 (fun z ↦ p.eval z) ζ = nevoPangJet n ζ 2)
    (hp3 : iteratedDeriv 3 (fun z ↦ p.eval z) ζ = nevoPangJet n ζ 3) :
    iteratedDeriv 2 (nevoPangH n p) ζ = 0 ∧
      iteratedDeriv 3 (nevoPangH n p) ζ = 0 ∧
      iteratedDeriv 4 (nevoPangH n p) ζ = 0 := by
  have hg : Differentiable ℂ (fun z ↦ (nevoPangGPoly n).eval z) := (nevoPangGPoly n).differentiable
  have hp : Differentiable ℂ (fun z ↦ p.eval z) := p.differentiable
  have hg0 : (nevoPangGPoly n).eval ζ = 0 := by simp [nevoPangGPoly_def, hζ]
  have hg1_ne : (derivative (nevoPangGPoly n)).eval ζ ≠ 0 := nevoPangGPoly_derivative_ne_zero hn hζ
  have hd1 : deriv (fun z ↦ (nevoPangGPoly n).eval z) ζ =
      (derivative (nevoPangGPoly n)).eval ζ := (nevoPangGPoly n).deriv
  have hd2 : iteratedDeriv 2 (fun z ↦ (nevoPangGPoly n).eval z) ζ =
      (derivative^[2] (nevoPangGPoly n)).eval ζ :=
    congrFun ((nevoPangGPoly n).iteratedDeriv 2) ζ
  have hd3 : iteratedDeriv 3 (fun z ↦ (nevoPangGPoly n).eval z) ζ =
      (derivative^[3] (nevoPangGPoly n)).eval ζ :=
    congrFun ((nevoPangGPoly n).iteratedDeriv 3) ζ
  have hd4 : iteratedDeriv 4 (fun z ↦ (nevoPangGPoly n).eval z) ζ =
      (derivative^[4] (nevoPangGPoly n)).eval ζ :=
    congrFun ((nevoPangGPoly n).iteratedDeriv 4) ζ
  rw [nevoPangH_eq_eval_mul_exp]
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_two_mul_exp hg hp ζ, hg0, hd1, hd2, hp1, nevoPangJet_one]
    have h2g : (2 : ℂ) * (derivative (nevoPangGPoly n)).eval ζ ≠ 0 := mul_ne_zero two_ne_zero hg1_ne
    field_simp [h2g]
    ring
  · rw [iteratedDeriv_three_mul_exp hg hp ζ, hg0, hd1, hd2, hd3, hp1, hp2, nevoPangJet_two]
    have h3g : (3 : ℂ) * (derivative (nevoPangGPoly n)).eval ζ ≠ 0 :=
      mul_ne_zero (by norm_num) hg1_ne
    field_simp [h3g]
    ring
  · rw [iteratedDeriv_four_mul_exp hg hp ζ, nevoPangRepairedDeriv4_def, hg0, hd1, hd2, hd3, hd4,
      hp1, hp2, hp3, nevoPangJet_three]
    have h4g : (4 : ℂ) * (derivative (nevoPangGPoly n)).eval ζ ≠ 0 :=
      mul_ne_zero (by norm_num) hg1_ne
    field_simp [h4g]
    ring

/-- For `n ≥ 1`, `nevoPangH n (nevoPangP n)` has vanishing second, third, and fourth derivatives
at every `n`-th root of unity. -/
theorem nevoPangH_iteratedDeriv_roots_of_unity {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    iteratedDeriv 2 (nevoPangH n (nevoPangP n)) ζ = 0 ∧
      iteratedDeriv 3 (nevoPangH n (nevoPangP n)) ζ = 0 ∧
      iteratedDeriv 4 (nevoPangH n (nevoPangP n)) ζ = 0 := by
  refine nevoPangH_iteratedDeriv_eq_zero_of_jet hn hζ ?_ ?_ ?_
  · simpa [iteratedDeriv_one] using nevoPangP_iteratedDeriv_eq hn hζ (j := 1) (by omega)
  · exact nevoPangP_iteratedDeriv_eq hn hζ (j := 2) (by omega)
  · exact nevoPangP_iteratedDeriv_eq hn hζ (j := 3) (by omega)

end InterpolationConstruction

end Papers.arxiv_1111_0841
