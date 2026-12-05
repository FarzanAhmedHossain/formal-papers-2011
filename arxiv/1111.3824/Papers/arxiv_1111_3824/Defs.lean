module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v2), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Combinatorics.Ramsey.TransitiveColoring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp

/-!
# Core Definitions for Higher-Order Erdős–Szekeres Theorems

This module defines the basic planar point-set concepts from Sections 1 and 2 of Marek Eliáš and
Jiří Matoušek, *Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v2`):

1. **Real sign function and recursive divided differences**: `realSign`, `pointDividedDiff`, and
   the bridge `pointDividedDiff_eq_lagrange_dividedDiff` to `Lagrange.dividedDiff`, giving
   permutation invariance, top-coefficient identification with `Lagrange.interpolate`, vanishing on
   low-degree polynomials, and scaling under axis-aligned affine transformations.
2. **$k$-general position and $k$th-order monotonicity**: `IsKGeneralPosition`, `IsPositiveTuple`,
   `IsNegativeTuple`, `IsKthOrderMonotone`, `tupleSign`, the associated two-coloring
   `erdosSzekeresColoring`, and the higher-order Erdős–Szekeres Ramsey predicate and number
   `HasKthOrderMonotone` and `erdosSzekeresNumber` ($\mathrm{ES}_k(n)$).

## Main declarations

- `Papers.arxiv_1111_3824.realSign`: sign of a real number in `{-1, 0, 1}`.
- `Papers.arxiv_1111_3824.pointDividedDiff`,
  `Papers.arxiv_1111_3824.pointDividedDiff_eq_lagrange_dividedDiff`,
  `Papers.arxiv_1111_3824.pointDividedDiff_comp_equiv`,
  `Papers.arxiv_1111_3824.pointDividedDiff_eq_coeff_interpolate`: recursive $k$th divided
  difference on planar point tuples and its bridge to `Lagrange.dividedDiff`.
- `Papers.arxiv_1111_3824.IsKGeneralPosition`,
  `Papers.arxiv_1111_3824.isKGeneralPosition_iff_pointDividedDiff_ne_zero`: $k$-general position
  of planar point sequences.
- `Papers.arxiv_1111_3824.IsPositiveTuple`, `Papers.arxiv_1111_3824.IsNegativeTuple`,
  `Papers.arxiv_1111_3824.IsKthOrderMonotone`, `Papers.arxiv_1111_3824.tupleSign`:
  $k$th-order positivity, negativity, monotonicity, and sign of $(k + 1)$-tuples.
- `Papers.arxiv_1111_3824.erdosSzekeresColoring`,
  `Papers.arxiv_1111_3824.HasKthOrderMonotone`,
  `Papers.arxiv_1111_3824.erdosSzekeresNumber`: hyperedge coloring and higher-order
  Erdős–Szekeres number $\mathrm{ES}_k(n)$.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:1111.3824v2`):
- Section 1 (`Introduction`, lines 210–387): `IsKGeneralPosition`, `IsPositiveTuple`,
  `IsNegativeTuple`, `IsKthOrderMonotone`, `tupleSign`, `erdosSzekeresColoring`,
  `HasKthOrderMonotone`, `erdosSzekeresNumber`.
- Section 2 (lines 709–725): `pointDividedDiff` and its recursive definition.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial

/-! ### 1. Real Sign Function -/

section RealSign

/-- The sign of a real number as an integer in `{-1, 0, 1}`. -/
noncomputable def realSign (r : ℝ) : ℤ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Definitional characterization of `realSign`. -/
lemma realSign_def (r : ℝ) :
    realSign r = if 0 < r then 1 else if r < 0 then -1 else 0 := by
  rfl

/-- `realSign` of a strictly positive real number is `1`. -/
@[simp]
lemma realSign_of_pos {r : ℝ} (hr : 0 < r) : realSign r = 1 := by
  simp [realSign, hr]

/-- `realSign` of a strictly negative real number is `-1`. -/
@[simp]
lemma realSign_of_neg {r : ℝ} (hr : r < 0) : realSign r = -1 := by
  simp [realSign, hr, not_lt.mpr hr.le]

/-- `realSign 0 = 0`. -/
@[simp]
lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- Characterization of `realSign r = 1`. -/
@[simp]
lemma realSign_eq_one_iff {r : ℝ} : realSign r = 1 ↔ 0 < r := by
  rw [realSign_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- Characterization of `realSign r = -1`. -/
@[simp]
lemma realSign_eq_neg_one_iff {r : ℝ} : realSign r = -1 ↔ r < 0 := by
  rw [realSign_def]
  split_ifs with h1 h2
  · exact ⟨by norm_num, fun h ↦ absurd (h.trans h1) (lt_irrefl r)⟩
  · simp [h2]
  · simp [h2]

/-- Characterization of `realSign r = 0`. -/
@[simp]
lemma realSign_eq_zero_iff {r : ℝ} : realSign r = 0 ↔ r = 0 := by
  rw [realSign_def]
  split_ifs with h1 h2
  · exact ⟨by norm_num, fun h ↦ absurd h h1.ne'⟩
  · exact ⟨by norm_num, fun h ↦ absurd h h2.ne⟩
  · exact ⟨fun _ ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ ↦ rfl⟩

/-- Negation flips `realSign`. -/
@[simp]
lemma realSign_neg (r : ℝ) : realSign (-r) = -realSign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [realSign_of_neg h, realSign_of_pos (neg_pos.mpr h)]; ring
  · simp
  · rw [realSign_of_pos h, realSign_of_neg (neg_neg_of_pos h)]

/-- Multiplicativity of `realSign`. -/
theorem realSign_mul (a b : ℝ) : realSign (a * b) = realSign a * realSign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [realSign_of_neg ha, realSign_of_neg hb, realSign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    ring
  · simp
  · rw [realSign_of_neg ha, realSign_of_pos hb, realSign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    ring
  · simp
  · simp
  · simp
  · rw [realSign_of_pos ha, realSign_of_neg hb, realSign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    ring
  · simp
  · rw [realSign_of_pos ha, realSign_of_pos hb, realSign_of_pos (mul_pos ha hb)]; ring

/-- Multiplying by a strictly positive scalar leaves `realSign` unchanged. -/
theorem realSign_mul_of_pos_left {a : ℝ} (ha : 0 < a) (b : ℝ) :
    realSign (a * b) = realSign b := by
  rw [realSign_mul, realSign_of_pos ha, one_mul]

/-- Dividing by a strictly positive scalar leaves `realSign` unchanged. -/
theorem realSign_div_of_pos {a b : ℝ} (hb : 0 < b) :
    realSign (a / b) = realSign a := by
  rw [div_eq_mul_inv, realSign_mul, realSign_of_pos (inv_pos.mpr hb), mul_one]

end RealSign

/-! ### 2. Recursive Divided Differences of Planar Points -/

section DividedDiff

/-- The recursive $k$th divided difference $\Delta_k(p_1, \dots, p_{k+1})$ of a $(k + 1)$-tuple
of planar points: $\Delta_0(p_1) = y_1$ and
$\Delta_k(p_1, \dots, p_{k+1}) = (\Delta_{k-1}(p_2, \dots, p_{k+1}) -
\Delta_{k-1}(p_1, \dots, p_k)) / (x_{k+1} - x_1)$. -/
noncomputable def pointDividedDiff : {k : ℕ} → (Fin (k + 1) → ℝ × ℝ) → ℝ
  | 0, p => (p 0).2
  | k + 1, p =>
    (pointDividedDiff (fun i : Fin (k + 1) ↦ p i.succ) -
      pointDividedDiff (fun i : Fin (k + 1) ↦ p i.castSucc)) /
      ((p (Fin.last (k + 1))).1 - (p 0).1)

/-- Base case: the $0$th divided difference is the $y$-coordinate. -/
@[simp]
lemma pointDividedDiff_zero (p : Fin 1 → ℝ × ℝ) :
    pointDividedDiff p = (p 0).2 := by
  rfl

/-- Recursive step for `pointDividedDiff`. -/
lemma pointDividedDiff_succ {k : ℕ} (p : Fin (k + 2) → ℝ × ℝ) :
    pointDividedDiff p =
      (pointDividedDiff (fun i : Fin (k + 1) ↦ p i.succ) -
        pointDividedDiff (fun i : Fin (k + 1) ↦ p i.castSucc)) /
        ((p (Fin.last (k + 1))).1 - (p 0).1) := by
  rfl

/-- The $1$st divided difference is the slope between the two points. -/
lemma pointDividedDiff_one (p : Fin 2 → ℝ × ℝ) :
    pointDividedDiff p = ((p 1).2 - (p 0).2) / ((p 1).1 - (p 0).1) := by
  rfl

/-- Bridge from `pointDividedDiff` to the canonical `Lagrange.dividedDiff`: whenever the
$x$-coordinates of `p` are pairwise distinct and `f` passes through `p`, the two divided
differences agree. -/
theorem pointDividedDiff_eq_lagrange_dividedDiff {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) {f : ℝ → ℝ} (hf : ∀ i, f (p i).1 = (p i).2) :
    pointDividedDiff p = Lagrange.dividedDiff (fun i ↦ (p i).1) f := by
  induction k with
  | zero =>
    rw [pointDividedDiff_zero, Lagrange.dividedDiff_apply]
    simp [hf 0]
  | succ k ih =>
    have hxt : Function.Injective (fun i : Fin (k + 1) ↦ (p i.succ).1) :=
      hx.comp (Fin.succ_injective _)
    have hxi : Function.Injective (fun i : Fin (k + 1) ↦ (p i.castSucc).1) :=
      hx.comp (Fin.castSucc_injective _)
    have iht := ih hxt (fun i ↦ hf i.succ)
    have ihi := ih hxi (fun i ↦ hf i.castSucc)
    have hne : (p (Fin.last (k + 1))).1 - (p 0).1 ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (Fin.last_pos.ne'))
    have hrec := Lagrange.sub_mul_dividedDiff_tail_init hx f
    rw [pointDividedDiff_succ, iht, ihi]
    change (Lagrange.dividedDiff (Fin.tail (fun i ↦ (p i).1)) f -
        Lagrange.dividedDiff (Fin.init (fun i ↦ (p i).1)) f) /
        ((p (Fin.last (k + 1))).1 - (p 0).1) = _
    rw [← hrec, mul_div_cancel_left₀ _ hne]

/-- Identification of `pointDividedDiff p` with the degree-$k$ coefficient of the Lagrange
interpolating polynomial through `p`. -/
theorem pointDividedDiff_eq_coeff_interpolate {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) :
    pointDividedDiff p =
      (Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)).coeff k := by
  let L := Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
  have hL : ∀ i, (fun t ↦ L.eval t) (p i).1 = (p i).2 := fun i ↦
    Lagrange.eval_interpolate_at_node (fun j ↦ (p j).2) hx.injOn (Finset.mem_univ i)
  rw [pointDividedDiff_eq_lagrange_dividedDiff hx (f := fun t ↦ L.eval t) hL,
    Lagrange.dividedDiff_eq_coeff_interpolate hx (fun t ↦ L.eval t)]
  have hcomp : ((fun t ↦ L.eval t) ∘ fun i ↦ (p i).1) = fun i ↦ (p i).2 := funext hL
  rw [hcomp]
  rfl

/-- Explicit Lagrange nodal-weight sum formula for `pointDividedDiff`. -/
theorem pointDividedDiff_eq_sum {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) :
    pointDividedDiff p =
      ∑ i : Fin (k + 1), (p i).2 * ∏ j ∈ Finset.univ.erase i, ((p i).1 - (p j).1)⁻¹ := by
  let L := Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
  have hL : ∀ i, L.eval (p i).1 = (p i).2 := fun i ↦
    Lagrange.eval_interpolate_at_node (fun j ↦ (p j).2) hx.injOn (Finset.mem_univ i)
  rw [pointDividedDiff_eq_lagrange_dividedDiff hx (f := fun t ↦ L.eval t) hL,
    Lagrange.dividedDiff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hL i]

/-- Permutation invariance of `pointDividedDiff`. -/
theorem pointDividedDiff_comp_equiv {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) (e : Fin (k + 1) ≃ Fin (k + 1)) :
    pointDividedDiff (p ∘ e) = pointDividedDiff p := by
  let L := Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
  have hL : ∀ i, (fun t ↦ L.eval t) (p i).1 = (p i).2 := fun i ↦
    Lagrange.eval_interpolate_at_node (fun j ↦ (p j).2) hx.injOn (Finset.mem_univ i)
  have h1 := pointDividedDiff_eq_lagrange_dividedDiff (p := p ∘ e) (hx.comp e.injective)
    (f := fun t ↦ L.eval t) (fun i ↦ hL (e i))
  have h2 := pointDividedDiff_eq_lagrange_dividedDiff hx (f := fun t ↦ L.eval t) hL
  rw [h1, h2]
  exact Lagrange.dividedDiff_comp_equiv (fun i ↦ (p i).1) e (fun t ↦ L.eval t)

/-- Negating all $y$-coordinates negates `pointDividedDiff`. -/
theorem pointDividedDiff_neg_y {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) :
    pointDividedDiff (fun i ↦ ((p i).1, -(p i).2)) = -pointDividedDiff p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pointDividedDiff_succ, pointDividedDiff_succ]
    have h1 := ih (fun i : Fin (k + 1) ↦ p i.succ)
    have h2 := ih (fun i : Fin (k + 1) ↦ p i.castSucc)
    rw [h1, h2]
    ring

/-- Additivity of `pointDividedDiff` in the $y$-coordinates for fixed $x$-coordinates. -/
theorem pointDividedDiff_add_y {k : ℕ} (x y₁ y₂ : Fin (k + 1) → ℝ) :
    pointDividedDiff (fun i ↦ (x i, y₁ i + y₂ i)) =
      pointDividedDiff (fun i ↦ (x i, y₁ i)) + pointDividedDiff (fun i ↦ (x i, y₂ i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pointDividedDiff_succ, pointDividedDiff_succ, pointDividedDiff_succ]
    have h1 := ih (fun i ↦ x i.succ) (fun i ↦ y₁ i.succ) (fun i ↦ y₂ i.succ)
    have h2 := ih (fun i ↦ x i.castSucc) (fun i ↦ y₁ i.castSucc) (fun i ↦ y₂ i.castSucc)
    rw [h1, h2]
    ring

/-- The $k$th divided difference of a polynomial of degree strictly less than $k$ vanishes. -/
theorem pointDividedDiff_poly_eq_zero {k : ℕ} {x : Fin (k + 1) → ℝ} (hx : Function.Injective x)
    {q : Polynomial ℝ} (hq : q.degree < (k : WithBot ℕ)) :
    pointDividedDiff (fun i ↦ (x i, q.eval (x i))) = 0 := by
  rw [pointDividedDiff_eq_coeff_interpolate hx]
  have hlt : q.degree < ↑(#(Finset.univ : Finset (Fin (k + 1)))) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_trans hq (by exact_mod_cast Nat.lt_succ_self k)
  have huniq : Lagrange.interpolate Finset.univ x (fun i ↦ q.eval (x i)) = q :=
    Lagrange.eq_interpolate_of_eval_eq (fun i ↦ q.eval (x i)) hx.injOn hlt (fun _ _ ↦ rfl) |>.symm
  rw [huniq]
  exact Polynomial.coeff_eq_zero_of_degree_lt hq

/-- Adding a polynomial of degree strictly less than $k$ to the $y$-coordinates preserves the
$k$th divided difference. -/
theorem pointDividedDiff_add_poly {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) {q : Polynomial ℝ}
    (hq : q.degree < (k : WithBot ℕ)) :
    pointDividedDiff (fun i ↦ ((p i).1, (p i).2 + q.eval (p i).1)) = pointDividedDiff p := by
  rw [pointDividedDiff_add_y (fun i ↦ (p i).1) (fun i ↦ (p i).2) (fun i ↦ q.eval (p i).1),
    pointDividedDiff_poly_eq_zero hx hq, add_zero]

private lemma pointDividedDiff_affine_succ (m : ℕ) (p : Fin (m + 2) → ℝ × ℝ)
    {α : ℝ} (hα : α ≠ 0) (β γ δ : ℝ) :
    pointDividedDiff (fun i ↦ (α * (p i).1 + β, γ * (p i).2 + δ)) =
      (γ / α ^ (m + 1)) * pointDividedDiff p := by
  induction m with
  | zero =>
    rw [pointDividedDiff_one, pointDividedDiff_one]
    have hnum : γ * (p 1).2 + δ - (γ * (p 0).2 + δ) = γ * ((p 1).2 - (p 0).2) := by ring
    have hden : α * (p 1).1 + β - (α * (p 0).1 + β) = α * ((p 1).1 - (p 0).1) := by ring
    rw [hnum, hden, pow_one]
    by_cases h0 : (p 1).1 - (p 0).1 = 0
    · simp [h0]
    · field_simp [hα, h0]
  | succ m ih =>
    rw [pointDividedDiff_succ, pointDividedDiff_succ]
    have h1 := ih (p ∘ Fin.succ)
    have h2 := ih (p ∘ Fin.castSucc)
    change (pointDividedDiff (fun i : Fin (m + 2) ↦
        (α * ((p ∘ Fin.succ) i).1 + β, γ * ((p ∘ Fin.succ) i).2 + δ)) -
      pointDividedDiff (fun i : Fin (m + 2) ↦
        (α * ((p ∘ Fin.castSucc) i).1 + β, γ * ((p ∘ Fin.castSucc) i).2 + δ))) /
      (α * (p (Fin.last (m + 2))).1 + β - (α * (p 0).1 + β)) =
      γ / α ^ (m + 1 + 1) * ((pointDividedDiff (p ∘ Fin.succ) -
        pointDividedDiff (p ∘ Fin.castSucc)) / ((p (Fin.last (m + 2))).1 - (p 0).1))
    rw [h1, h2]
    have hden : α * (p (Fin.last (m + 2))).1 + β - (α * (p 0).1 + β) =
        α * ((p (Fin.last (m + 2))).1 - (p 0).1) := by ring
    rw [hden]
    by_cases h0 : (p (Fin.last (m + 2))).1 - (p 0).1 = 0
    · simp [h0]
    · field_simp [hα, h0]
      ring

/-- Scaling of `pointDividedDiff` under an axis-aligned affine map
$(x, y) \mapsto (\alpha x + \beta, \gamma y + \delta)$ for $k \ge 1$. -/
theorem pointDividedDiff_affine {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → ℝ × ℝ)
    {α : ℝ} (hα : α ≠ 0) (β γ δ : ℝ) :
    pointDividedDiff (fun i ↦ (α * (p i).1 + β, γ * (p i).2 + δ)) =
      (γ / α ^ k) * pointDividedDiff p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact pointDividedDiff_affine_succ m p hα β γ δ

end DividedDiff

/-! ### 3. General Position, $k$th-Order Monotonicity, and $\mathrm{ES}_k(n)$ -/

section MonotonicityAndES

/-- A planar point sequence `p : Fin N → ℝ × ℝ` is in **$k$-general position** if no $k + 1$
points lie on the graph of a polynomial of degree strictly less than $k$ (i.e., degree at most
$k - 1$ for $k \ge 1$, or the zero polynomial for $k = 0$). -/
def IsKGeneralPosition (k : ℕ) {N : ℕ} (p : Fin N → ℝ × ℝ) : Prop :=
  ∀ (f : Fin (k + 1) ↪o Fin N) (q : Polynomial ℝ),
    q.degree < (k : WithBot ℕ) → ¬ ∀ i : Fin (k + 1), q.eval (p (f i)).1 = (p (f i)).2

/-- Definitional characterization of `IsKGeneralPosition`. -/
lemma isKGeneralPosition_def (k : ℕ) {N : ℕ} (p : Fin N → ℝ × ℝ) :
    IsKGeneralPosition k p =
      (∀ (f : Fin (k + 1) ↪o Fin N) (q : Polynomial ℝ),
        q.degree < (k : WithBot ℕ) → ¬ ∀ i : Fin (k + 1), q.eval (p (f i)).1 = (p (f i)).2) := by
  rfl

/-- Characterization of `IsKGeneralPosition`. -/
@[simp]
lemma isKGeneralPosition_iff {k N : ℕ} {p : Fin N → ℝ × ℝ} :
    IsKGeneralPosition k p ↔
      ∀ (f : Fin (k + 1) ↪o Fin N) (q : Polynomial ℝ),
        q.degree < (k : WithBot ℕ) → ¬ ∀ i : Fin (k + 1), q.eval (p (f i)).1 = (p (f i)).2 := by
  rfl

/-- Subsequences of a point set in $k$-general position remain in $k$-general position. -/
theorem IsKGeneralPosition.comp_orderEmb {k M N : ℕ} {p : Fin N → ℝ × ℝ}
    (hp : IsKGeneralPosition k p) (g : Fin M ↪o Fin N) :
    IsKGeneralPosition k (p ∘ g) :=
  fun f q hq hval ↦ hp (f.trans g) q hq hval

/-- For a point sequence with injective $x$-coordinates, $k$-general position is equivalent to
nonvanishing of `pointDividedDiff` on every $(k + 1)$-subsequence. -/
theorem isKGeneralPosition_iff_pointDividedDiff_ne_zero {k N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) :
    IsKGeneralPosition k p ↔ ∀ f : Fin (k + 1) ↪o Fin N, pointDividedDiff (p ∘ f) ≠ 0 := by
  constructor
  · intro hp f hzero
    have hxf : Function.Injective (fun i ↦ (p (f i)).1) := hx.comp f.injective
    let L := Lagrange.interpolate Finset.univ (fun i ↦ (p (f i)).1) (fun i ↦ (p (f i)).2)
    have hL_coeff : L.coeff k = 0 := by
      rw [← pointDividedDiff_eq_coeff_interpolate hxf]; exact hzero
    have hL_deg_lt : L.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (k + 1))))
        (fun i ↦ (p (f i)).2) hxf.injOn
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hL_deg_k : L.degree < (k : WithBot ℕ) := by
      rcases eq_or_ne L 0 with hL0 | hL0
      · rw [hL0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
      · rw [Polynomial.degree_eq_natDegree hL0] at hL_deg_lt ⊢
        have hle : L.natDegree ≤ k := Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hL_deg_lt)
        have hne : L.natDegree ≠ k := fun heq ↦
          (Polynomial.leadingCoeff_ne_zero.mpr hL0) (by rw [Polynomial.leadingCoeff, heq, hL_coeff])
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle hne)
    exact hp f L hL_deg_k fun i ↦
      Lagrange.eval_interpolate_at_node (fun j ↦ (p (f j)).2) hxf.injOn (Finset.mem_univ i)
  · intro hne f q hq hval
    have hxf : Function.Injective (fun i ↦ (p (f i)).1) := hx.comp f.injective
    have heq : p ∘ f = fun i ↦ ((p (f i)).1, q.eval (p (f i)).1) :=
      funext fun i ↦ Prod.ext rfl (hval i).symm
    exact hne f (by rw [heq]; exact pointDividedDiff_poly_eq_zero hxf hq)

/-- A $(k + 1)$-tuple `p` is **$k$th-order positive** if it lies on the graph of a function
`f : ℝ → ℝ` whose $k$th derivative exists everywhere on `ℝ` and is everywhere nonnegative. -/
def IsPositiveTuple (k : ℕ) (p : Fin (k + 1) → ℝ × ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
    (∀ x : ℝ, 0 ≤ iteratedDeriv k f x) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2

/-- Definitional characterization of `IsPositiveTuple`. -/
lemma isPositiveTuple_def (k : ℕ) (p : Fin (k + 1) → ℝ × ℝ) :
    IsPositiveTuple k p =
      (∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
        (∀ x : ℝ, 0 ≤ iteratedDeriv k f x) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2) := by
  rfl

/-- Characterization of `IsPositiveTuple`. -/
@[simp]
lemma isPositiveTuple_iff {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ} :
    IsPositiveTuple k p ↔
      ∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
        (∀ x : ℝ, 0 ≤ iteratedDeriv k f x) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2 := by
  rfl

/-- A $(k + 1)$-tuple `p` is **$k$th-order negative** if it lies on the graph of a function
`f : ℝ → ℝ` whose $k$th derivative exists everywhere on `ℝ` and is everywhere nonpositive. -/
def IsNegativeTuple (k : ℕ) (p : Fin (k + 1) → ℝ × ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
    (∀ x : ℝ, iteratedDeriv k f x ≤ 0) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2

/-- Definitional characterization of `IsNegativeTuple`. -/
lemma isNegativeTuple_def (k : ℕ) (p : Fin (k + 1) → ℝ × ℝ) :
    IsNegativeTuple k p =
      (∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
        (∀ x : ℝ, iteratedDeriv k f x ≤ 0) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2) := by
  rfl

/-- Characterization of `IsNegativeTuple`. -/
@[simp]
lemma isNegativeTuple_iff {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ} :
    IsNegativeTuple k p ↔
      ∃ f : ℝ → ℝ, (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) ∧
        (∀ x : ℝ, iteratedDeriv k f x ≤ 0) ∧ ∀ i : Fin (k + 1), f (p i).1 = (p i).2 := by
  rfl

/-- Negativity of a $(k + 1)$-tuple is equivalent to positivity after negating all
$y$-coordinates. -/
theorem isNegativeTuple_iff_neg_y {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ} :
    IsNegativeTuple k p ↔ IsPositiveTuple k (fun i ↦ ((p i).1, -(p i).2)) := by
  constructor
  · rintro ⟨f, hdiff, hle, hval⟩
    refine ⟨fun x ↦ -f x, fun j hj ↦ ?_, fun x ↦ ?_, fun i ↦ by simp [hval i]⟩
    · have hneg : iteratedDeriv j (fun x ↦ -f x) = fun x ↦ -iteratedDeriv j f x := by
        ext x; exact iteratedDeriv_fun_neg j f x
      rw [hneg]; exact (hdiff j hj).neg
    · rw [iteratedDeriv_fun_neg]; exact neg_nonneg.mpr (hle x)
  · rintro ⟨f, hdiff, hge, hval⟩
    refine ⟨fun x ↦ -f x, fun j hj ↦ ?_, fun x ↦ ?_, fun i ↦ ?_⟩
    · have hneg : iteratedDeriv j (fun x ↦ -f x) = fun x ↦ -iteratedDeriv j f x := by
        ext x; exact iteratedDeriv_fun_neg j f x
      rw [hneg]; exact (hdiff j hj).neg
    · rw [iteratedDeriv_fun_neg]; exact neg_nonpos.mpr (hge x)
    · have := hval i; dsimp at this; linarith

/-- A planar point sequence `p : Fin n → ℝ × ℝ` is **$k$th-order monotone** if either all of its
$(k + 1)$-subsequences are positive or all of its $(k + 1)$-subsequences are negative. -/
def IsKthOrderMonotone (k : ℕ) {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  (∀ f : Fin (k + 1) ↪o Fin n, IsPositiveTuple k (p ∘ f)) ∨
    (∀ f : Fin (k + 1) ↪o Fin n, IsNegativeTuple k (p ∘ f))

/-- Definitional characterization of `IsKthOrderMonotone`. -/
lemma isKthOrderMonotone_def (k : ℕ) {n : ℕ} (p : Fin n → ℝ × ℝ) :
    IsKthOrderMonotone k p =
      ((∀ f : Fin (k + 1) ↪o Fin n, IsPositiveTuple k (p ∘ f)) ∨
        (∀ f : Fin (k + 1) ↪o Fin n, IsNegativeTuple k (p ∘ f))) := by
  rfl

/-- Characterization of `IsKthOrderMonotone`. -/
@[simp]
lemma isKthOrderMonotone_iff {k n : ℕ} {p : Fin n → ℝ × ℝ} :
    IsKthOrderMonotone k p ↔
      (∀ f : Fin (k + 1) ↪o Fin n, IsPositiveTuple k (p ∘ f)) ∨
        (∀ f : Fin (k + 1) ↪o Fin n, IsNegativeTuple k (p ∘ f)) := by
  rfl

/-- Subsequences of a $k$th-order monotone sequence remain $k$th-order monotone. -/
theorem IsKthOrderMonotone.comp_orderEmb {k m n : ℕ} {p : Fin n → ℝ × ℝ}
    (hp : IsKthOrderMonotone k p) (g : Fin m ↪o Fin n) :
    IsKthOrderMonotone k (p ∘ g) :=
  hp.imp (fun h f ↦ h (f.trans g)) (fun h f ↦ h (f.trans g))

/-- Every sequence of length at most $k$ is vacuously $k$th-order monotone. -/
theorem isKthOrderMonotone_of_le {k n : ℕ} (hn : n ≤ k) (p : Fin n → ℝ × ℝ) :
    IsKthOrderMonotone k p :=
  Or.inl fun f ↦ absurd (Fintype.card_le_of_injective f f.injective) (by simp; omega)

/-- The sign $\mathrm{sgn}(K) \in \{-1, 0, +1\}$ of a $(k + 1)$-tuple `p`: $+1$ if `p` is
exclusively positive, $-1$ if `p` is exclusively negative, and $0$ otherwise. -/
noncomputable def tupleSign (k : ℕ) (p : Fin (k + 1) → ℝ × ℝ) : ℤ :=
  @ite _ (IsPositiveTuple k p ∧ ¬ IsNegativeTuple k p) (Classical.propDecidable _) 1
    (@ite _ (IsNegativeTuple k p ∧ ¬ IsPositiveTuple k p) (Classical.propDecidable _) (-1) 0)

/-- `tupleSign` equals `1` on an exclusively positive tuple. -/
lemma tupleSign_eq_one {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hpos : IsPositiveTuple k p) (hnot : ¬ IsNegativeTuple k p) :
    tupleSign k p = 1 := by
  dsimp only [tupleSign]
  exact ite_eq_left ⟨hpos, hnot⟩

/-- `tupleSign` equals `-1` on an exclusively negative tuple. -/
lemma tupleSign_eq_neg_one {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hneg : IsNegativeTuple k p) (hnot : ¬ IsPositiveTuple k p) :
    tupleSign k p = -1 := by
  dsimp only [tupleSign]
  rw [ite_eq_right (fun h ↦ hnot h.1), ite_eq_left ⟨hneg, hnot⟩]

/-- The $2$-coloring of $(k + 1)$-element subsets of `Fin N` sending positive tuples to `0` and
non-positive tuples to `1`. -/
noncomputable def erdosSzekeresColoring (k : ℕ) {N : ℕ} (p : Fin N → ℝ × ℝ) :
    {e : Finset (Fin N) // e.card = k + 1} → Fin 2 :=
  fun e ↦ @ite _ (IsPositiveTuple k (p ∘ e.1.orderEmbOfFin e.2)) (Classical.propDecidable _) 0 1

/-- Evaluation of `erdosSzekeresColoring` equals `0` iff the sorted tuple is positive. -/
@[simp]
theorem erdosSzekeresColoring_eq_zero_iff {k N : ℕ} (p : Fin N → ℝ × ℝ)
    (e : {e : Finset (Fin N) // e.card = k + 1}) :
    erdosSzekeresColoring k p e = 0 ↔ IsPositiveTuple k (p ∘ e.1.orderEmbOfFin e.2) := by
  dsimp only [erdosSzekeresColoring]
  by_cases h : IsPositiveTuple k (p ∘ e.1.orderEmbOfFin e.2)
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun h10 ↦ absurd h10 (by decide), fun hp ↦ absurd hp h⟩

/-- Evaluation of `erdosSzekeresColoring` equals `1` iff the sorted tuple is not positive. -/
@[simp]
theorem erdosSzekeresColoring_eq_one_iff {k N : ℕ} (p : Fin N → ℝ × ℝ)
    (e : {e : Finset (Fin N) // e.card = k + 1}) :
    erdosSzekeresColoring k p e = 1 ↔ ¬ IsPositiveTuple k (p ∘ e.1.orderEmbOfFin e.2) := by
  dsimp only [erdosSzekeresColoring]
  by_cases h : IsPositiveTuple k (p ∘ e.1.orderEmbOfFin e.2)
  · rw [ite_eq_left h]
    exact ⟨fun h01 ↦ absurd h01 (by decide), fun hnp ↦ absurd h hnp⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Evaluation of `erdosSzekeresColoring` on the image of a strictly increasing $(k + 1)$-tuple. -/
theorem erdosSzekeresColoring_map_orderEmb_eq_zero_iff {k N : ℕ} (p : Fin N → ℝ × ℝ)
    (f : Fin (k + 1) ↪o Fin N) :
    erdosSzekeresColoring k p ⟨Finset.univ.map f.toEmbedding, by simp⟩ = 0 ↔
      IsPositiveTuple k (p ∘ f) := by
  have hemb : (Finset.univ.map f.toEmbedding).orderEmbOfFin (by simp) = f := by
    apply RelEmbedding.ext
    intro i
    have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.map f.toEmbedding)
      (h := by simp) (f := f) (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      f.strictMono
    exact congrFun h1.symm i
  rw [erdosSzekeresColoring_eq_zero_iff, hemb]

/-- The Ramsey property for $k$th-order monotonicity: every $N$-point planar sequence with
strictly increasing $x$-coordinates in $k$-general position contains an $n$-point $k$th-order
monotone subsequence. -/
def HasKthOrderMonotone (k n N : ℕ) : Prop :=
  ∀ p : Fin N → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) → IsKGeneralPosition k p →
    ∃ g : Fin n ↪o Fin N, IsKthOrderMonotone k (p ∘ g)

/-- Definitional characterization of `HasKthOrderMonotone`. -/
lemma hasKthOrderMonotone_def (k n N : ℕ) :
    HasKthOrderMonotone k n N =
      (∀ p : Fin N → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) → IsKGeneralPosition k p →
        ∃ g : Fin n ↪o Fin N, IsKthOrderMonotone k (p ∘ g)) := by
  rfl

/-- Characterization of `HasKthOrderMonotone`. -/
@[simp]
lemma hasKthOrderMonotone_iff {k n N : ℕ} :
    HasKthOrderMonotone k n N ↔
      ∀ p : Fin N → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) → IsKGeneralPosition k p →
        ∃ g : Fin n ↪o Fin N, IsKthOrderMonotone k (p ∘ g) := by
  rfl

/-- Upward monotonicity of `HasKthOrderMonotone` in the ambient cardinality `N`. -/
theorem HasKthOrderMonotone.of_le {k n N M : ℕ} (h : HasKthOrderMonotone k n N) (hNM : N ≤ M) :
    HasKthOrderMonotone k n M := by
  intro p hx hp
  let ι : Fin N ↪o Fin M := Fin.castLEOrderEmb hNM
  obtain ⟨g, hg⟩ := h (p ∘ ι) (hx.comp ι.strictMono) (hp.comp_orderEmb ι)
  exact ⟨g.trans ι, hg⟩

/-- Antitonicity of `HasKthOrderMonotone` in the target size `n`. -/
theorem HasKthOrderMonotone.mono_target {k n n' N : ℕ} (h : HasKthOrderMonotone k n N)
    (hnn' : n' ≤ n) :
    HasKthOrderMonotone k n' N := by
  intro p hx hp
  obtain ⟨g, hg⟩ := h p hx hp
  exact ⟨(Fin.castLEOrderEmb hnn').trans g, hg.comp_orderEmb (Fin.castLEOrderEmb hnn')⟩

/-- The higher-order Erdős–Szekeres number $\mathrm{ES}_k(n)$: the smallest $N \in \mathbb{N}$
such that every $N$-point planar set in $k$-general position contains an $n$-point $k$th-order
monotone subset. -/
noncomputable def erdosSzekeresNumber (k n : ℕ) : ℕ :=
  sInf {N : ℕ | HasKthOrderMonotone k n N}

/-- Definitional characterization of `erdosSzekeresNumber`. -/
lemma erdosSzekeresNumber_def (k n : ℕ) :
    erdosSzekeresNumber k n = sInf {N : ℕ | HasKthOrderMonotone k n N} := by
  rfl

end MonotonicityAndES

end Papers.arxiv_1111_3824
