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

public import PaperLib.Combinatorics.Ramsey.TransitiveBounds
public import Papers.arxiv_1111_3824.Defs

import PaperLib.Order.Monotone.ErdosSzekeres
import Papers.arxiv_1111_3824.DividedDiff
import Papers.arxiv_1111_3824.TransitiveStepDown
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Order Equivalences, Classical Erdős–Szekeres Bounds, and Theorem 1.4

This module formalizes the geometric low-order characterizations, the classical planar
Erdős–Szekeres theorems, the existence and basic API of $\mathrm{ES}_k(n)$, the exact geometric
evaluations for $k \in \{0, 1, 2\}$, and the main upper-bound theorem from Sections 1 and 3 of
Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v2`):

1. **First- and second-order monotonicity**: `segmentSlope`, `IsConvexConfig`, `IsConcaveConfig`,
   `isKthOrderMonotone_one_iff`, and `isKthOrderMonotone_two_iff`.
2. **Classical planar Erdős–Szekeres theorems**: `erdos_szekeres_monotone` (Theorem 1.1) and
   `erdos_szekeres_convex_concave` (Theorem 1.2), both proved without general-position
   hypotheses.
3. **Existence and basic API of $\mathrm{ES}_k(n)$**: `hasKthOrderMonotone_transitiveRamsey₂`,
   `exists_hasKthOrderMonotone` (Proposition 1.3), `erdosSzekeresNumber_le_iff`,
   `erdosSzekeresNumber_mono`, `erdosSzekeresNumber_le_transitiveRamsey₂`,
   `erdosSzekeresNumber_le_hypergraphRamsey₂`, and exact $k = 0$ values.
4. **Geometric lower bounds and exact evaluations for $k = 1, 2$**: `erdosSzekeresNumber_one`,
   `erdosSzekeresNumber_one_eq`, the inductive cups-and-caps construction
   `exists_cups_caps_avoiding`, `erdosSzekeresNumber_two`, `erdosSzekeresNumber_two_eq`, and
   `two_pow_le_erdosSzekeresNumber_two`.
5. **Iterated-exponential upper bound**: `erdosSzekeresNumber_le_tower` and `theorem_ub`
   (Theorem 1.4).

## Main declarations

- `Papers.arxiv_1111_3824.segmentSlope`, `Papers.arxiv_1111_3824.IsConvexConfig`,
  `Papers.arxiv_1111_3824.IsConcaveConfig`,
  `Papers.arxiv_1111_3824.isKthOrderMonotone_one_iff`,
  `Papers.arxiv_1111_3824.isKthOrderMonotone_two_iff`: slope and convexity/concavity
  equivalences for $k = 1, 2$.
- `Papers.arxiv_1111_3824.erdos_szekeres_monotone`,
  `Papers.arxiv_1111_3824.erdos_szekeres_convex_concave`: classical planar Erdős–Szekeres
  theorems for monotone subsequences and convex/concave configurations.
- `Papers.arxiv_1111_3824.exists_hasKthOrderMonotone`,
  `Papers.arxiv_1111_3824.erdosSzekeresNumber_le_iff`,
  `Papers.arxiv_1111_3824.erdosSzekeresNumber_le_transitiveRamsey₂`: existence and Ramsey
  comparison for $\mathrm{ES}_k(n)$.
- `Papers.arxiv_1111_3824.exists_cups_caps_avoiding`,
  `Papers.arxiv_1111_3824.erdosSzekeresNumber_one`,
  `Papers.arxiv_1111_3824.erdosSzekeresNumber_two`: geometric tightness for $k = 1, 2$.
- `Papers.arxiv_1111_3824.erdosSzekeresNumber_le_tower`,
  `Papers.arxiv_1111_3824.theorem_ub`: main upper-bound theorem comparing $\mathrm{ES}_k(n)$
  and $\mathrm{R}^{\mathrm{trans}}_{k+1}(n, n)$.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:1111.3824v2`):
- Section 1 (`Introduction`, lines 223–263): `erdos_szekeres_monotone` (Theorem 1.1) and
  `erdos_szekeres_convex_concave` (Theorem 1.2).
- Section 1 (lines 283–287, 331–333): `erdosSzekeresNumber_zero`, `isKthOrderMonotone_one_iff`,
  `isKthOrderMonotone_two_iff`.
- Section 1 (lines 354–389): `exists_hasKthOrderMonotone` (Proposition 1.3),
  `erdosSzekeresNumber_le_hypergraphRamsey₂`, `erdosSzekeresNumber_one_eq`,
  `erdosSzekeresNumber_two_eq`.
- Section 1 & Section 3 (Theorem 1.4, lines 443–449, 912–1008):
  `erdosSzekeresNumber_le_tower`, `theorem_ub`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset

/-! ### 1. Segment Slopes and First- and Second-Order Monotonicity -/

section LowOrderEquivalences

/-- The slope `(q.2 - p.2) / (q.1 - p.1)` of the segment between two planar points `p` and `q`. -/
noncomputable def segmentSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (q.1 - p.1)

/-- Definitional characterization of `segmentSlope`. -/
lemma segmentSlope_def (p q : ℝ × ℝ) :
    segmentSlope p q = (q.2 - p.2) / (q.1 - p.1) := by
  rfl

/-- A planar point sequence `p : Fin n → ℝ × ℝ` is a convex configuration if the slopes of its
consecutive segments are monotone nondecreasing. -/
def IsConvexConfig {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
    segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) ≤
      segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)

/-- Definitional characterization of `IsConvexConfig`. -/
lemma isConvexConfig_def {n : ℕ} (p : Fin n → ℝ × ℝ) :
    IsConvexConfig p =
      (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
        segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) ≤
          segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)) := by
  rfl

/-- Characterization of `IsConvexConfig`. -/
@[simp]
lemma isConvexConfig_iff {n : ℕ} {p : Fin n → ℝ × ℝ} :
    IsConvexConfig p ↔
      ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
        segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) ≤
          segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩) := by
  rfl

/-- A planar point sequence `p : Fin n → ℝ × ℝ` is a concave configuration if the slopes of its
consecutive segments are monotone nonincreasing. -/
def IsConcaveConfig {n : ℕ} (p : Fin n → ℝ × ℝ) : Prop :=
  ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
    segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩) ≤
      segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

/-- Definitional characterization of `IsConcaveConfig`. -/
lemma isConcaveConfig_def {n : ℕ} (p : Fin n → ℝ × ℝ) :
    IsConcaveConfig p =
      (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
        segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩) ≤
          segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) := by
  rfl

/-- Characterization of `IsConcaveConfig`. -/
@[simp]
lemma isConcaveConfig_iff {n : ℕ} {p : Fin n → ℝ × ℝ} :
    IsConcaveConfig p ↔
      ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i ≤ j →
        segmentSlope (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩) ≤
          segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
  rfl

private lemma segmentSlope_neg_y (p q : ℝ × ℝ) :
    segmentSlope (p.1, -p.2) (q.1, -q.2) = -segmentSlope p q := by
  rw [segmentSlope_def, segmentSlope_def]; ring

private lemma segmentSlope_translate (p q : ℝ × ℝ) (dx dy : ℝ) :
    segmentSlope (p.1 + dx, p.2 + dy) (q.1 + dx, q.2 + dy) = segmentSlope p q := by
  rw [segmentSlope_def, segmentSlope_def]
  have h1 : q.2 + dy - (p.2 + dy) = q.2 - p.2 := by ring
  have h2 : q.1 + dx - (p.1 + dx) = q.1 - p.1 := by ring
  rw [h1, h2]

private lemma isConcaveConfig_iff_isConvexConfig_neg_y {n : ℕ} (p : Fin n → ℝ × ℝ) :
    IsConcaveConfig p ↔ IsConvexConfig (fun i ↦ ((p i).1, -(p i).2)) := by
  simp only [isConcaveConfig_iff, isConvexConfig_iff, segmentSlope_neg_y, neg_le_neg_iff]

private lemma pointDividedDiff_two_eq (q : Fin 3 → ℝ × ℝ) :
    pointDividedDiff q =
      (segmentSlope (q 1) (q 2) - segmentSlope (q 0) (q 1)) / ((q 2).1 - (q 0).1) := by
  rw [pointDividedDiff_succ, pointDividedDiff_one, pointDividedDiff_one,
    segmentSlope_def, segmentSlope_def]
  rfl

private lemma pointDividedDiff_two_nonneg_iff {q : Fin 3 → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) :
    0 ≤ pointDividedDiff q ↔ segmentSlope (q 0) (q 1) ≤ segmentSlope (q 1) (q 2) := by
  have hdx : 0 < (q 2).1 - (q 0).1 := sub_pos.mpr (hx (by decide : (0 : Fin 3) < 2))
  rw [pointDividedDiff_two_eq, div_nonneg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, hdx.le⟩⟩

private lemma pointDividedDiff_two_pos_iff {q : Fin 3 → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) :
    0 < pointDividedDiff q ↔ segmentSlope (q 0) (q 1) < segmentSlope (q 1) (q 2) := by
  have hdx : 0 < (q 2).1 - (q 0).1 := sub_pos.mpr (hx (by decide : (0 : Fin 3) < 2))
  rw [pointDividedDiff_two_eq, div_pos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, hdx⟩⟩

private lemma pointDividedDiff_two_neg_iff {q : Fin 3 → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) :
    pointDividedDiff q < 0 ↔ segmentSlope (q 1) (q 2) < segmentSlope (q 0) (q 1) := by
  have hdx : 0 < (q 2).1 - (q 0).1 := sub_pos.mpr (hx (by decide : (0 : Fin 3) < 2))
  rw [pointDividedDiff_two_eq, div_neg_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, hdx⟩⟩

private lemma segmentSlope_sub_left {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    segmentSlope a c - segmentSlope a b =
      ((c.1 - b.1) / (c.1 - a.1)) * (segmentSlope b c - segmentSlope a b) := by
  have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h2 : c.1 - b.1 ≠ 0 := sub_ne_zero.mpr hbc.ne'
  have h3 : c.1 - a.1 ≠ 0 := sub_ne_zero.mpr (hab.trans hbc).ne'
  rw [segmentSlope_def, segmentSlope_def, segmentSlope_def]
  field_simp [h1, h2, h3]
  ring

private lemma segmentSlope_sub_right {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    segmentSlope b c - segmentSlope a c =
      ((b.1 - a.1) / (c.1 - a.1)) * (segmentSlope b c - segmentSlope a b) := by
  have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h2 : c.1 - b.1 ≠ 0 := sub_ne_zero.mpr hbc.ne'
  have h3 : c.1 - a.1 ≠ 0 := sub_ne_zero.mpr (hab.trans hbc).ne'
  rw [segmentSlope_def, segmentSlope_def, segmentSlope_def]
  field_simp [h1, h2, h3]
  ring

private lemma segmentSlope_le_of_le {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : segmentSlope a b ≤ segmentSlope b c) :
    segmentSlope a b ≤ segmentSlope a c ∧ segmentSlope a c ≤ segmentSlope b c := by
  have h1 : 0 ≤ (c.1 - b.1) / (c.1 - a.1) :=
    div_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr (hab.trans hbc).le)
  have h2 : 0 ≤ (b.1 - a.1) / (c.1 - a.1) :=
    div_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr (hab.trans hbc).le)
  have hp1 : 0 ≤ segmentSlope a c - segmentSlope a b :=
    segmentSlope_sub_left hab hbc ▸ mul_nonneg h1 (sub_nonneg.mpr hs)
  have hp2 : 0 ≤ segmentSlope b c - segmentSlope a c :=
    segmentSlope_sub_right hab hbc ▸ mul_nonneg h2 (sub_nonneg.mpr hs)
  exact ⟨by linarith, by linarith⟩

private lemma segmentSlope_lt_of_gt {a b c : ℝ × ℝ} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : segmentSlope b c < segmentSlope a b) :
    segmentSlope b c < segmentSlope a c ∧ segmentSlope a c < segmentSlope a b := by
  have h1 : 0 < (c.1 - b.1) / (c.1 - a.1) :=
    div_pos (sub_pos.mpr hbc) (sub_pos.mpr (hab.trans hbc))
  have h2 : 0 < (b.1 - a.1) / (c.1 - a.1) :=
    div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))
  have hn1 : segmentSlope a c - segmentSlope a b < 0 :=
    segmentSlope_sub_left hab hbc ▸ mul_neg_of_pos_of_neg h1 (sub_neg.mpr hs)
  have hn2 : segmentSlope b c - segmentSlope a c < 0 :=
    segmentSlope_sub_right hab hbc ▸ mul_neg_of_pos_of_neg h2 (sub_neg.mpr hs)
  exact ⟨by linarith, by linarith⟩

private lemma isConvexConfig_of_consecutive {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 2 < n),
      segmentSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) ≤
        segmentSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, hi⟩)) :
    IsConvexConfig p := by
  rw [isConvexConfig_iff]
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (i + d) (by omega))

private lemma segmentSlope_between_endpoints_of_isConvexConfig {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hc : IsConvexConfig p) :
    ∀ (d a : ℕ) (hb : a + d + 1 < n),
      segmentSlope (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) ≤
        segmentSlope (p ⟨a, by omega⟩) (p ⟨a + d + 1, hb⟩) ∧
      segmentSlope (p ⟨a, by omega⟩) (p ⟨a + d + 1, hb⟩) ≤
        segmentSlope (p ⟨a + d, by omega⟩) (p ⟨a + d + 1, hb⟩) := by
  intro d
  induction d with
  | zero => intro a hb; exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    intro a hb
    have hih := ih (a + 1) (by omega)
    have hfin1 : (⟨a + 1 + d + 1, by omega⟩ : Fin n) = ⟨a + (d + 1) + 1, hb⟩ :=
      Fin.ext (by dsimp; omega)
    have hfin2 : (⟨a + 1 + d, by omega⟩ : Fin n) = ⟨a + (d + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin1, hfin2] at hih
    have hadj : segmentSlope (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) ≤
        segmentSlope (p ⟨a + 1, by omega⟩) (p ⟨a + 1 + 1, by omega⟩) :=
      (isConvexConfig_iff.mp hc) a (a + 1) (by omega) (by omega) (Nat.le_succ a)
    have hmid := segmentSlope_le_of_le
      (hx (show (⟨a, by omega⟩ : Fin n) < ⟨a + 1, by omega⟩ from by simp [Fin.lt_def]))
      (hx (show (⟨a + 1, by omega⟩ : Fin n) < ⟨a + (d + 1) + 1, hb⟩ from by
        simp [Fin.lt_def]))
      (hadj.trans hih.1)
    exact ⟨hmid.1, hmid.2.trans hih.2⟩

private lemma forall_pointDividedDiff_two_nonneg_iff_isConvexConfig {n : ℕ}
    {p : Fin n → ℝ × ℝ} (hx : StrictMono (fun i ↦ (p i).1)) :
    (∀ f : Fin 3 ↪o Fin n, 0 ≤ pointDividedDiff (p ∘ f)) ↔ IsConvexConfig p := by
  constructor
  · intro hall
    apply isConvexConfig_of_consecutive
    intro i hi
    let f : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t : Fin 3 ↦ ⟨i + t.val, by omega⟩) fun _ _ hlt ↦ by
        simp only [Fin.lt_def] at hlt ⊢; omega
    have h0 := (pointDividedDiff_two_nonneg_iff (q := p ∘ f) (hx.comp f.strictMono)).mp (hall f)
    simpa [f, OrderEmbedding.ofStrictMono] using h0
  · intro hc f
    rw [pointDividedDiff_two_nonneg_iff (q := p ∘ f) (hx.comp f.strictMono)]
    have h01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
    have hleft := (segmentSlope_between_endpoints_of_isConvexConfig hx hc
      ((f 1).val - (f 0).val - 1) (f 0).val (by omega)).2
    have hright := (segmentSlope_between_endpoints_of_isConvexConfig hx hc
      ((f 2).val - (f 1).val - 1) (f 1).val (by omega)).1
    have hmid : segmentSlope (p ⟨(f 1).val - 1, by omega⟩) (p (f 1)) ≤
        segmentSlope (p (f 1)) (p ⟨(f 1).val + 1, by omega⟩) := by
      have h := (isConvexConfig_iff.mp hc) ((f 1).val - 1) (f 1).val
        (by omega) (by omega) (by omega)
      have heq : (⟨(f 1).val - 1 + 1, by omega⟩ : Fin n) = f 1 := Fin.ext (by dsimp; omega)
      simpa [heq] using h
    have hf0 : (⟨(f 0).val, by omega⟩ : Fin n) = f 0 := Fin.ext rfl
    have hf1 : (⟨(f 0).val + ((f 1).val - (f 0).val - 1) + 1, by omega⟩ : Fin n) = f 1 :=
      Fin.ext (by dsimp; omega)
    have hf1m : (⟨(f 0).val + ((f 1).val - (f 0).val - 1), by omega⟩ : Fin n) =
        ⟨(f 1).val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hf1' : (⟨(f 1).val, by omega⟩ : Fin n) = f 1 := Fin.ext rfl
    have hf2 : (⟨(f 1).val + ((f 2).val - (f 1).val - 1) + 1, by omega⟩ : Fin n) = f 2 :=
      Fin.ext (by dsimp; omega)
    rw [hf0, hf1, hf1m] at hleft
    rw [hf1', hf2] at hright
    exact (hleft.trans hmid).trans hright

/-- First-order monotonicity of a planar point sequence with strictly increasing $x$-coordinates
is equivalent to monotonicity or antitonicity of its $y$-coordinates. -/
theorem isKthOrderMonotone_one_iff {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) :
    IsKthOrderMonotone 1 p ↔
      Monotone (fun i ↦ (p i).2) ∨ Antitone (fun i ↦ (p i).2) := by
  rw [isKthOrderMonotone_iff_pointDividedDiff hx]
  have hpos : (∀ f : Fin 2 ↪o Fin n, 0 ≤ pointDividedDiff (p ∘ f)) ↔
      Monotone (fun i ↦ (p i).2) := by
    constructor
    · intro hall i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · let f : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun t : Fin 2 ↦ if t = 0 then i else j) fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all
        have h := hall f
        rw [pointDividedDiff_one] at h
        have h0 : f 0 = i := by change (if (0 : Fin 2) = 0 then i else j) = i; simp
        have h1 : f 1 = j := by change (if (1 : Fin 2) = 0 then i else j) = j; simp
        simp only [Function.comp_apply, h0, h1] at h
        have hdx : 0 < (p j).1 - (p i).1 := sub_pos.mpr (hx hlt)
        rw [div_nonneg_iff] at h
        rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    · intro hm f
      rw [pointDividedDiff_one]
      exact div_nonneg
        (sub_nonneg.mpr (hm (f.monotone (by decide : (0 : Fin 2) ≤ 1))))
        (sub_nonneg.mpr (hx.monotone (f.monotone (by decide : (0 : Fin 2) ≤ 1))))
  have hneg : (∀ f : Fin 2 ↪o Fin n, pointDividedDiff (p ∘ f) ≤ 0) ↔
      Antitone (fun i ↦ (p i).2) := by
    constructor
    · intro hall i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · let f : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun t : Fin 2 ↦ if t = 0 then i else j) fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all
        have h := hall f
        rw [pointDividedDiff_one] at h
        have h0 : f 0 = i := by change (if (0 : Fin 2) = 0 then i else j) = i; simp
        have h1 : f 1 = j := by change (if (1 : Fin 2) = 0 then i else j) = j; simp
        simp only [Function.comp_apply, h0, h1] at h
        have hdx : 0 < (p j).1 - (p i).1 := sub_pos.mpr (hx hlt)
        rw [div_nonpos_iff] at h
        rcases h with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith
    · intro ha f
      rw [pointDividedDiff_one]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (ha (f.monotone (by decide : (0 : Fin 2) ≤ 1))))
        (sub_nonneg.mpr (hx.monotone (f.monotone (by decide : (0 : Fin 2) ≤ 1))))
  exact or_congr hpos hneg

/-- Second-order monotonicity of a planar point sequence with strictly increasing $x$-coordinates
is equivalent to forming a convex or concave configuration. -/
theorem isKthOrderMonotone_two_iff {n : ℕ} {p : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) :
    IsKthOrderMonotone 2 p ↔ IsConvexConfig p ∨ IsConcaveConfig p := by
  rw [isKthOrderMonotone_iff_pointDividedDiff hx]
  refine or_congr (forall_pointDividedDiff_two_nonneg_iff_isConvexConfig hx) ?_
  rw [isConcaveConfig_iff_isConvexConfig_neg_y,
    ← forall_pointDividedDiff_two_nonneg_iff_isConvexConfig
      (p := fun i ↦ ((p i).1, -(p i).2)) hx]
  refine forall_congr' fun f ↦ ?_
  have hneg : pointDividedDiff ((fun i ↦ ((p i).1, -(p i).2)) ∘ f) =
      -pointDividedDiff (p ∘ f) := pointDividedDiff_neg_y (p ∘ f)
  rw [hneg, neg_nonneg]

end LowOrderEquivalences

/-! ### 2. Classical Erdős–Szekeres Theorems on Planar Point Sets -/

section ClassicalErdosSzekeres

/-- Erdős–Szekeres theorem on monotone subsequences of planar point sets: for every
$n \in \mathbb{N}$, every sequence of $(n - 1)^2 + 1$ planar points contains an $n$-point
subsequence with monotone nondecreasing or monotone nonincreasing $y$-coordinates. -/
theorem erdos_szekeres_monotone (n : ℕ) (p : Fin ((n - 1) ^ 2 + 1) → ℝ × ℝ) :
    ∃ g : Fin n ↪o Fin ((n - 1) ^ 2 + 1),
      Monotone (fun i ↦ (p (g i)).2) ∨ Antitone (fun i ↦ (p (g i)).2) := by
  rcases exists_monotone_or_antitone_sq n (fun i ↦ (p i).2) with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact ⟨g, Or.inl hg⟩
  · exact ⟨g, Or.inr hg⟩

/-- Erdős–Szekeres theorem on convex and concave configurations: for every $n \ge 2$, among any
$\binom{2n - 4}{n - 2} + 1$ planar points with strictly increasing $x$-coordinates there is an
$n$-point convex or concave configuration. -/
theorem erdos_szekeres_convex_concave {n : ℕ} (hn : 2 ≤ n)
    (p : Fin (Nat.choose (2 * n - 4) (n - 2) + 1) → ℝ × ℝ)
    (hx : StrictMono (fun i ↦ (p i).1)) :
    ∃ g : Fin n ↪o Fin (Nat.choose (2 * n - 4) (n - 2) + 1),
      IsConvexConfig (p ∘ g) ∨ IsConcaveConfig (p ∘ g) := by
  classical
  let N := Nat.choose (2 * n - 4) (n - 2) + 1
  let c : {e : Finset (Fin N) // e.card = 3} → Fin 2 := fun e ↦
    if segmentSlope (p (e.1.orderEmbOfFin e.2 0)) (p (e.1.orderEmbOfFin e.2 1)) ≤
        segmentSlope (p (e.1.orderEmbOfFin e.2 1)) (p (e.1.orderEmbOfFin e.2 2))
    then 0 else 1
  have hc_eval : ∀ (f : Fin 3 ↪o Fin N),
      c ⟨Finset.univ.map f.toEmbedding, by simp⟩ = 0 ↔
        segmentSlope (p (f 0)) (p (f 1)) ≤ segmentSlope (p (f 1)) (p (f 2)) := fun f ↦ by
    have hemb : (Finset.univ.map f.toEmbedding).orderEmbOfFin (by simp) = f := by
      apply RelEmbedding.ext; intro i
      exact congrFun (Finset.orderEmbOfFin_unique (s := Finset.univ.map f.toEmbedding)
        (h := by simp) (f := f) (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        f.strictMono).symm i
    dsimp only [c]; rw [hemb]
    split_ifs with h <;> simp [h]
  have htrans : Finset.IsTransitiveColoring 3 c := by
    rw [Finset.isTransitiveColoring_iff]
    intro f heq j
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hcol : ∀ (g : Fin 3 → Fin 4) (hg : StrictMono g),
        c ⟨Finset.univ.map ⟨f ∘ g, f.injective.comp hg.injective⟩, by simp⟩ = 0 ↔
          segmentSlope (p (f (g 0))) (p (f (g 1))) ≤
            segmentSlope (p (f (g 1))) (p (f (g 2))) := fun g hg ↦ by
      let ge := OrderEmbedding.ofStrictMono g hg
      exact (Iff.trans (Eq.to_iff (congrArg (· = 0) (congrArg c
        (Subtype.ext (by ext x; simp [ge]))))) (hc_eval (ge.trans f)))
    have h012 := hcol Fin.castSucc Fin.strictMono_castSucc
    have h123 := hcol Fin.succ Fin.strictMono_succ
    have hj := hcol j.succAbove (Fin.succAboveOrderEmb j).strictMono
    have hx01 : (p (f 0)).1 < (p (f 1)).1 := hx (f.strictMono (by decide : (0 : Fin 4) < 1))
    have hx12 : (p (f 1)).1 < (p (f 2)).1 := hx (f.strictMono (by decide : (1 : Fin 4) < 2))
    have hx23 : (p (f 2)).1 < (p (f 3)).1 := hx (f.strictMono (by decide : (2 : Fin 4) < 3))
    rcases hfin2 (c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc,
        f.injective.comp (Fin.castSucc_injective _)⟩, by simp⟩) with h0 | h1
    · rw [h0, hj]
      have ha : segmentSlope (p (f 0)) (p (f 1)) ≤ segmentSlope (p (f 1)) (p (f 2)) := h012.mp h0
      have hb : segmentSlope (p (f 1)) (p (f 2)) ≤ segmentSlope (p (f 2)) (p (f 3)) :=
        h123.mp (heq.symm.trans h0)
      fin_cases j
      · exact hb
      · exact (segmentSlope_le_of_le hx01 hx12 ha).2.trans hb
      · exact ha.trans (segmentSlope_le_of_le hx12 hx23 hb).1
      · exact ha
    · rw [h1]
      have ha : segmentSlope (p (f 1)) (p (f 2)) < segmentSlope (p (f 0)) (p (f 1)) :=
        not_le.mp fun hle ↦ by
          have := h012.mpr hle; rw [h1] at this; exact absurd this (by decide)
      have hb : segmentSlope (p (f 2)) (p (f 3)) < segmentSlope (p (f 1)) (p (f 2)) :=
        not_le.mp fun hle ↦ by
          have := h123.mpr hle; rw [heq.symm.trans h1] at this; exact absurd this (by decide)
      refine (hfin2 _).resolve_left fun h0 ↦ ?_
      have hle := hj.mp h0
      fin_cases j
      · simp only [Fin.zero_eta, Fin.succAbove_zero] at hle
        exact not_lt.mpr hle hb
      · have hle' : segmentSlope (p (f 0)) (p (f 2)) ≤ segmentSlope (p (f 2)) (p (f 3)) := hle
        linarith [(segmentSlope_lt_of_gt hx01 hx12 ha).1]
      · have hle' : segmentSlope (p (f 0)) (p (f 1)) ≤ segmentSlope (p (f 1)) (p (f 3)) := hle
        linarith [(segmentSlope_lt_of_gt hx12 hx23 hb).2]
      · have hle' : segmentSlope (p (f 0)) (p (f 1)) ≤ segmentSlope (p (f 1)) (p (f 2)) := hle
        exact not_lt.mpr hle' ha
  have hram : Finset.IsTransitiveRamsey₂ 3 (Fin N) n n := by
    have h := Finset.isTransitiveRamsey₂_transitiveRamsey₂ 3 n n
    have htr : Finset.transitiveRamsey₂ 3 n n = N := by
      rw [Finset.transitiveRamsey₂_three hn hn]
      have : n + n - 4 = 2 * n - 4 := by omega
      rw [this]
    rwa [htr] at h
  rcases Finset.isTransitiveRamsey₂_iff.mp hram c htrans with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine ⟨S.orderEmbOfFin hScard, Or.inl (isConvexConfig_of_consecutive fun i hi ↦ ?_)⟩
    let g := S.orderEmbOfFin hScard
    let f : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t : Fin 3 ↦ ⟨i + t.val, by omega⟩) fun _ _ hlt ↦ by
        simp only [Fin.lt_def] at hlt ⊢; omega
    have hsub : Finset.univ.map (f.trans g).toEmbedding ⊆ S := by
      intro x hx'
      rcases mem_map.mp hx' with ⟨t, -, rfl⟩
      exact orderEmbOfFin_mem S hScard _
    have h0 := (hc_eval (f.trans g)).mp (Finset.isUniformMono_iff.mp hSmono
      (Finset.univ.map (f.trans g).toEmbedding) (by simp) hsub)
    have hf0 : f 0 = ⟨i, by omega⟩ := Fin.ext (show i + 0 = i by omega)
    have hf1 : f 1 = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hf2 : f 2 = ⟨i + 2, hi⟩ := Fin.ext rfl
    simpa [RelEmbedding.trans_apply, hf0, hf1, hf2, g] using h0
  · refine ⟨T.orderEmbOfFin hTcard, Or.inr ?_⟩
    rw [isConcaveConfig_iff_isConvexConfig_neg_y]
    apply isConvexConfig_of_consecutive
    intro i hi
    let g := T.orderEmbOfFin hTcard
    let f : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t : Fin 3 ↦ ⟨i + t.val, by omega⟩) fun _ _ hlt ↦ by
        simp only [Fin.lt_def] at hlt ⊢; omega
    have hsub : Finset.univ.map (f.trans g).toEmbedding ⊆ T := by
      intro x hx'
      rcases mem_map.mp hx' with ⟨t, -, rfl⟩
      exact orderEmbOfFin_mem T hTcard _
    have h1 := Finset.isUniformMono_iff.mp hTmono
      (Finset.univ.map (f.trans g).toEmbedding) (by simp) hsub
    have hlt : segmentSlope (p (g (f 1))) (p (g (f 2))) <
        segmentSlope (p (g (f 0))) (p (g (f 1))) :=
      not_le.mp fun hle ↦ by
        have h0 := (hc_eval (f.trans g)).mpr hle
        rw [h1] at h0; exact absurd h0 (by decide)
    have hf0 : f 0 = ⟨i, by omega⟩ := Fin.ext (show i + 0 = i by omega)
    have hf1 : f 1 = ⟨i + 1, by omega⟩ := Fin.ext rfl
    have hf2 : f 2 = ⟨i + 2, hi⟩ := Fin.ext rfl
    have hle := hlt.le
    rw [hf0, hf1, hf2] at hle
    simpa [segmentSlope_neg_y, g] using hle

end ClassicalErdosSzekeres

/-! ### 3. Existence and Basic API of $\mathrm{ES}_k(n)$ -/

section BasicES

/-- The transitive hypergraph Ramsey number $\mathrm{R}^{\mathrm{trans}}_{k+1}(n, n)$ always
forces an $n$-point $k$th-order monotone subset in any planar point set in
$k$-general position. -/
theorem hasKthOrderMonotone_transitiveRamsey₂ (k n : ℕ) :
    HasKthOrderMonotone k n (Finset.transitiveRamsey₂ (k + 1) n n) := by
  rw [hasKthOrderMonotone_iff]
  intro p hx hgp
  have hram := Finset.isTransitiveRamsey₂_transitiveRamsey₂ (k + 1) n n
  rcases Finset.isTransitiveRamsey₂_iff.mp hram (erdosSzekeresColoring k p)
      (erdosSzekeresColoring_isTransitive hx hgp) with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine ⟨S.orderEmbOfFin hScard, isKthOrderMonotone_iff.mpr (Or.inl fun f ↦ ?_)⟩
    let g := S.orderEmbOfFin hScard
    have hsub : Finset.univ.map (f.trans g).toEmbedding ⊆ S := by
      intro x hx'
      rcases mem_map.mp hx' with ⟨t, -, rfl⟩
      exact orderEmbOfFin_mem S hScard _
    have h0 := Finset.isUniformMono_iff.mp hSmono
      (Finset.univ.map (f.trans g).toEmbedding) (by simp) hsub
    exact (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p (f.trans g)).mp h0
  · refine ⟨T.orderEmbOfFin hTcard, isKthOrderMonotone_iff.mpr (Or.inr fun f ↦ ?_)⟩
    let g := T.orderEmbOfFin hTcard
    have hsub : Finset.univ.map (f.trans g).toEmbedding ⊆ T := by
      intro x hx'
      rcases mem_map.mp hx' with ⟨t, -, rfl⟩
      exact orderEmbOfFin_mem T hTcard _
    have h1 := Finset.isUniformMono_iff.mp hTmono
      (Finset.univ.map (f.trans g).toEmbedding) (by simp) hsub
    have hnot : ¬ IsPositiveTuple k ((p ∘ g) ∘ f) := fun hpos ↦ by
      have h0 := (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p (f.trans g)).mpr hpos
      rw [h1] at h0; exact absurd h0 (by decide)
    exact (isPositiveTuple_or_isNegativeTuple
      (hx.comp (g.strictMono.comp f.strictMono))).resolve_left hnot

/-- Existence of the higher-order Erdős–Szekeres threshold for every order $k$ and target
size $n$. -/
theorem exists_hasKthOrderMonotone (k n : ℕ) : ∃ N : ℕ, HasKthOrderMonotone k n N :=
  ⟨Finset.transitiveRamsey₂ (k + 1) n n, hasKthOrderMonotone_transitiveRamsey₂ k n⟩

/-- The threshold `erdosSzekeresNumber k n` itself satisfies `HasKthOrderMonotone k n`. -/
theorem hasKthOrderMonotone_erdosSzekeresNumber (k n : ℕ) :
    HasKthOrderMonotone k n (erdosSzekeresNumber k n) := by
  rw [erdosSzekeresNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | HasKthOrderMonotone k n N}) (exists_hasKthOrderMonotone k n)

/-- Upper-bound characterization of `erdosSzekeresNumber k n`. -/
@[simp]
theorem erdosSzekeresNumber_le_iff {k n N : ℕ} :
    erdosSzekeresNumber k n ≤ N ↔ HasKthOrderMonotone k n N :=
  ⟨fun h ↦ (hasKthOrderMonotone_erdosSzekeresNumber k n).of_le h,
   fun h ↦ by rw [erdosSzekeresNumber_def]; exact Nat.sInf_le h⟩

/-- Monotonicity of `erdosSzekeresNumber` in the target size `n`. -/
theorem erdosSzekeresNumber_mono {k n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    erdosSzekeresNumber k n₁ ≤ erdosSzekeresNumber k n₂ :=
  erdosSzekeresNumber_le_iff.mpr ((hasKthOrderMonotone_erdosSzekeresNumber k n₂).mono_target h)

/-- Comparison $\mathrm{ES}_k(n) \le \mathrm{R}^{\mathrm{trans}}_{k+1}(n, n)$. -/
theorem erdosSzekeresNumber_le_transitiveRamsey₂ (k n : ℕ) :
    erdosSzekeresNumber k n ≤ Finset.transitiveRamsey₂ (k + 1) n n :=
  erdosSzekeresNumber_le_iff.mpr (hasKthOrderMonotone_transitiveRamsey₂ k n)

/-- Comparison $\mathrm{ES}_k(n) \le \mathrm{R}_{k+1}(n, n)$ with the ordinary hypergraph Ramsey
number. -/
theorem erdosSzekeresNumber_le_hypergraphRamsey₂ (k n : ℕ) :
    erdosSzekeresNumber k n ≤ Finset.hypergraphRamsey₂ (k + 1) n n :=
  (erdosSzekeresNumber_le_transitiveRamsey₂ k n).trans
    (Finset.transitiveRamsey₂_le_hypergraphRamsey₂ (k + 1) n n)

/-- Boundary evaluation $\mathrm{ES}_0(0) = 0$. -/
theorem erdosSzekeresNumber_zero_eq_zero : erdosSzekeresNumber 0 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [erdosSzekeresNumber_le_iff, hasKthOrderMonotone_iff]
  intro p _ _
  exact ⟨RelEmbedding.refl _, isKthOrderMonotone_of_le le_rfl _⟩

private def singletonOrderEmb {n : ℕ} (i : Fin n) : Fin 1 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦ by
    have : a.val < b.val := hab
    omega

/-- Exact evaluation $\mathrm{ES}_0(n) = 2n - 1$ for every $n \ge 1$. -/
theorem erdosSzekeresNumber_zero {n : ℕ} (hn : 1 ≤ n) :
    erdosSzekeresNumber 0 n = 2 * n - 1 := by
  apply le_antisymm
  · calc erdosSzekeresNumber 0 n
        ≤ Finset.transitiveRamsey₂ 1 n n := erdosSzekeresNumber_le_transitiveRamsey₂ 0 n
      _ = n + n - 1 := Finset.transitiveRamsey₂_one hn hn
      _ = 2 * n - 1 := by omega
  · by_contra! hlt
    have hhas : HasKthOrderMonotone 0 n (2 * n - 2) :=
      erdosSzekeresNumber_le_iff.mp (by omega)
    let p : Fin (2 * n - 2) → ℝ × ℝ :=
      fun i ↦ ((i.val : ℝ), if i.val < n - 1 then 1 else -1)
    have hx : StrictMono (fun i ↦ (p i).1) := fun a b hab ↦
      Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    have hgp : IsKGeneralPosition 0 p := by
      rw [isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective]
      intro f
      rw [pointDividedDiff_zero]
      dsimp only [Function.comp_apply, p]
      split_ifs <;> norm_num
    obtain ⟨g, hg⟩ := hasKthOrderMonotone_iff.mp hhas p hx hgp
    rcases (isKthOrderMonotone_iff_pointDividedDiff (hx.comp g.strictMono)).mp hg with hpos | hneg
    · have hlt_n : ∀ i : Fin n, (g i).val < n - 1 := fun i ↦ by
        have h := hpos (singletonOrderEmb i)
        rw [pointDividedDiff_zero] at h
        have hs0 : singletonOrderEmb i 0 = i := rfl
        simp only [Function.comp_apply, hs0, p] at h
        by_contra! hge
        rw [ite_eq_right_iff.mpr (fun hlt' ↦ absurd hlt' (not_lt.mpr hge))] at h
        linarith
      let φ : Fin n → Fin (n - 1) := fun i ↦ ⟨(g i).val, hlt_n i⟩
      have hinj : Function.Injective φ := fun a b hab ↦
        g.injective (Fin.ext (by simpa [φ] using congrArg Fin.val hab))
      have hcard := Fintype.card_le_of_injective φ hinj
      simp only [Fintype.card_fin] at hcard; omega
    · have hge_n : ∀ i : Fin n, n - 1 ≤ (g i).val := fun i ↦ by
        have h := hneg (singletonOrderEmb i)
        rw [pointDividedDiff_zero] at h
        have hs0 : singletonOrderEmb i 0 = i := rfl
        simp only [Function.comp_apply, hs0, p] at h
        by_contra! hlt'
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt' hnot)] at h
        linarith
      let φ : Fin n → Fin (n - 1) := fun i ↦ ⟨(g i).val - (n - 1), by have := (g i).isLt; omega⟩
      have hinj : Function.Injective φ := fun a b hab ↦ by
        have hv : (g a).val - (n - 1) = (g b).val - (n - 1) := congrArg Fin.val hab
        have hga := hge_n a; have hgb := hge_n b
        exact g.injective (Fin.ext (by omega))
      have hcard := Fintype.card_le_of_injective φ hinj
      simp only [Fintype.card_fin] at hcard; omega

end BasicES

/-! ### 4. Geometric Lower Bounds and Exact Evaluations for $k = 1, 2$ -/

section ExactLowOrder

private noncomputable def lexRealEmbed (m : ℕ) (x : Fin m ×ₗ (Fin m)ᵒᵈ) : ℝ :=
  ((ofLex x).1.val : ℝ) * (m : ℝ) - ((OrderDual.ofDual (ofLex x).2).val : ℝ)

private lemma strictMono_lexRealEmbed (m : ℕ) : StrictMono (lexRealEmbed m) := by
  intro x y hxy
  dsimp only [lexRealEmbed]
  rcases Prod.Lex.lt_iff.mp hxy with hfst | ⟨hfst, hsnd⟩
  · have h1 : ((ofLex x).1.val : ℝ) + 1 ≤ ((ofLex y).1.val : ℝ) := by
      exact_mod_cast hfst
    have h2 : ((OrderDual.ofDual (ofLex y).2).val : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (OrderDual.ofDual (ofLex y).2).isLt
    have h3 : (0 : ℝ) ≤ ((OrderDual.ofDual (ofLex x).2).val : ℝ) := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hlt : (OrderDual.ofDual (ofLex y).2).val < (OrderDual.ofDual (ofLex x).2).val := hsnd
    have hlt' : ((OrderDual.ofDual (ofLex y).2).val : ℝ) <
        ((OrderDual.ofDual (ofLex x).2).val : ℝ) := by exact_mod_cast hlt
    rw [hfst]; linarith

/-- Exact equality $\mathrm{ES}_1(n) = \mathrm{R}^{\mathrm{trans}}_2(n, n)$ for every
$n \in \mathbb{N}$. -/
theorem erdosSzekeresNumber_one (n : ℕ) :
    erdosSzekeresNumber 1 n = Finset.transitiveRamsey₂ 2 n n := by
  apply le_antisymm (erdosSzekeresNumber_le_transitiveRamsey₂ 1 n)
  rcases n with _ | m
  · rw [Finset.transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]
    exact Nat.zero_le _
  · rw [Finset.transitiveRamsey₂_two_self (Nat.succ_pos m)]
    have hsq : (m + 1 - 1) ^ 2 + 1 = m * m + 1 := by simp [sq]
    rw [hsq]
    by_contra! hlt
    have hhas : HasKthOrderMonotone 1 (m + 1) (m * m) :=
      erdosSzekeresNumber_le_iff.mp (by omega)
    let p : Fin (m * m) → ℝ × ℝ :=
      fun k ↦ ((k.val : ℝ), lexRealEmbed m (erdosSzekeresExtremalSeq m m k))
    have hx : StrictMono (fun k ↦ (p k).1) := fun a b hab ↦
      Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    have hgp : IsKGeneralPosition 1 p := by
      rw [isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective]
      intro f
      rw [pointDividedDiff_one]
      have hne_x : (p (f 1)).1 - (p (f 0)).1 ≠ 0 :=
        sub_ne_zero.mpr (hx (f.strictMono (by decide : (0 : Fin 2) < 1))).ne'
      have hne_y : (p (f 1)).2 - (p (f 0)).2 ≠ 0 := by
        apply sub_ne_zero.mpr
        have hinj := (strictMono_lexRealEmbed m).injective.comp
          (injective_erdosSzekeresExtremalSeq m m)
        exact hinj.ne (f.injective.ne (by decide : (1 : Fin 2) ≠ 0))
      exact div_ne_zero hne_y hne_x
    obtain ⟨g, hg⟩ := hasKthOrderMonotone_iff.mp hhas p hx hgp
    rcases (isKthOrderMonotone_one_iff (hx.comp g.strictMono)).mp hg with hmono | hanti
    · exact not_exists_monotone_erdosSzekeresExtremalSeq m m
        ⟨g, fun a b hab ↦ (strictMono_lexRealEmbed m).le_iff_le.mp (hmono hab)⟩
    · exact not_exists_antitone_erdosSzekeresExtremalSeq m m
        ⟨g, fun a b hab ↦ (strictMono_lexRealEmbed m).le_iff_le.mp (hanti hab)⟩

/-- Exact formula $\mathrm{ES}_1(n) = (n - 1)^2 + 1$ for every $n \ge 1$. -/
theorem erdosSzekeresNumber_one_eq {n : ℕ} (hn : 1 ≤ n) :
    erdosSzekeresNumber 1 n = (n - 1) ^ 2 + 1 := by
  rw [erdosSzekeresNumber_one, Finset.transitiveRamsey₂_two_self hn]

private lemma singleton_cups_caps_avoiding {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    StrictMono (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ)).1) ∧
    IsKGeneralPosition 2 (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) ∧
    (¬ ∃ g : Fin a ↪o Fin 1,
      ∀ f : Fin 3 ↪o Fin a,
        IsPositiveTuple 2 (((fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) ∘ g) ∘ f)) ∧
    (¬ ∃ g : Fin b ↪o Fin 1,
      ∀ f : Fin 3 ↪o Fin b,
        IsNegativeTuple 2 (((fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) ∘ g) ∘ f)) := by
  refine ⟨fun i j hij ↦ absurd hij (by omega), isKGeneralPosition_iff.mpr fun f ↦ ?_, ?_, ?_⟩
  · exact absurd (Fintype.card_le_of_injective f f.injective) (by simp)
  · rintro ⟨g, -⟩
    have h := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at h; omega
  · rintro ⟨g, -⟩
    have h := Fintype.card_le_of_injective g g.injective
    simp only [Fintype.card_fin] at h; omega

private lemma cups_caps_combine {a b N₁ N₂ : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (p₁ : Fin N₁ → ℝ × ℝ) (hx₁ : StrictMono (fun i ↦ (p₁ i).1)) (hgp₁ : IsKGeneralPosition 2 p₁)
    (hnoPos₁ : ¬ ∃ g : Fin a ↪o Fin N₁, ∀ f : Fin 3 ↪o Fin a, IsPositiveTuple 2 ((p₁ ∘ g) ∘ f))
    (hnoNeg₁ : ¬ ∃ g : Fin (b + 1) ↪o Fin N₁,
      ∀ f : Fin 3 ↪o Fin (b + 1), IsNegativeTuple 2 ((p₁ ∘ g) ∘ f))
    (p₂ : Fin N₂ → ℝ × ℝ) (hx₂ : StrictMono (fun i ↦ (p₂ i).1)) (hgp₂ : IsKGeneralPosition 2 p₂)
    (hnoPos₂ : ¬ ∃ g : Fin (a + 1) ↪o Fin N₂,
      ∀ f : Fin 3 ↪o Fin (a + 1), IsPositiveTuple 2 ((p₂ ∘ g) ∘ f))
    (hnoNeg₂ : ¬ ∃ g : Fin b ↪o Fin N₂, ∀ f : Fin 3 ↪o Fin b, IsNegativeTuple 2 ((p₂ ∘ g) ∘ f)) :
    ∃ q : Fin (N₁ + N₂) → ℝ × ℝ,
      StrictMono (fun i ↦ (q i).1) ∧
      IsKGeneralPosition 2 q ∧
      (¬ ∃ g : Fin (a + 1) ↪o Fin (N₁ + N₂),
        ∀ f : Fin 3 ↪o Fin (a + 1), IsPositiveTuple 2 ((q ∘ g) ∘ f)) ∧
      (¬ ∃ g : Fin (b + 1) ↪o Fin (N₁ + N₂),
        ∀ f : Fin 3 ↪o Fin (b + 1), IsNegativeTuple 2 ((q ∘ g) ∘ f)) := by
  let dx : ℝ := (p₁ ⟨N₁ - 1, by omega⟩).1 - (p₂ ⟨0, hN₂⟩).1 + 1
  let M₁ : ℝ := Finset.univ.sup' ⟨(⟨0, hN₁⟩, ⟨0, hN₁⟩), mem_univ _⟩
    fun u : Fin N₁ × Fin N₁ ↦ |segmentSlope (p₁ u.1) (p₁ u.2)|
  let M₂ : ℝ := Finset.univ.sup' ⟨(⟨0, hN₂⟩, ⟨0, hN₂⟩), mem_univ _⟩
    fun u : Fin N₂ × Fin N₂ ↦ |segmentSlope (p₂ u.1) (p₂ u.2)|
  let M : ℝ := M₁ + M₂ + 1
  have hM₁_nonneg : 0 ≤ M₁ :=
    (abs_nonneg _).trans (le_sup' (f := fun u : Fin N₁ × Fin N₁ ↦
      |segmentSlope (p₁ u.1) (p₁ u.2)|) (mem_univ (⟨0, hN₁⟩, ⟨0, hN₁⟩)))
  have hM₂_nonneg : 0 ≤ M₂ :=
    (abs_nonneg _).trans (le_sup' (f := fun u : Fin N₂ × Fin N₂ ↦
      |segmentSlope (p₂ u.1) (p₂ u.2)|) (mem_univ (⟨0, hN₂⟩, ⟨0, hN₂⟩)))
  have hslope₁ : ∀ u v : Fin N₁, segmentSlope (p₁ u) (p₁ v) < M := fun u v ↦ by
    have hle : |segmentSlope (p₁ u) (p₁ v)| ≤ M₁ :=
      le_sup' (f := fun w : Fin N₁ × Fin N₁ ↦ |segmentSlope (p₁ w.1) (p₁ w.2)|) (mem_univ (u, v))
    linarith [le_abs_self (segmentSlope (p₁ u) (p₁ v))]
  have hslope₂ : ∀ u v : Fin N₂, segmentSlope (p₂ u) (p₂ v) < M := fun u v ↦ by
    have hle : |segmentSlope (p₂ u) (p₂ v)| ≤ M₂ :=
      le_sup' (f := fun w : Fin N₂ × Fin N₂ ↦ |segmentSlope (p₂ w.1) (p₂ w.2)|) (mem_univ (u, v))
    linarith [le_abs_self (segmentSlope (p₂ u) (p₂ v))]
  let dy : ℝ := (Finset.univ.sup' ⟨(⟨0, hN₁⟩, ⟨0, hN₂⟩), mem_univ _⟩
    fun u : Fin N₁ × Fin N₂ ↦
      M * (((p₂ u.2).1 + dx) - (p₁ u.1).1) + (p₁ u.1).2 - (p₂ u.2).2) + 1
  have hdx_cross : ∀ (i : Fin N₁) (j : Fin N₂), (p₁ i).1 < (p₂ j).1 + dx := fun i j ↦ by
    have hi : (p₁ i).1 ≤ (p₁ ⟨N₁ - 1, by omega⟩).1 :=
      hx₁.monotone (show i ≤ ⟨N₁ - 1, by omega⟩ from Nat.le_pred_of_lt i.isLt)
    have hj : (p₂ ⟨0, hN₂⟩).1 ≤ (p₂ j).1 :=
      hx₂.monotone (show (⟨0, hN₂⟩ : Fin N₂) ≤ j from Nat.zero_le _)
    dsimp only [dx]; linarith
  have hslope_cross : ∀ (i : Fin N₁) (j : Fin N₂),
      M < segmentSlope (p₁ i) ((p₂ j).1 + dx, (p₂ j).2 + dy) := fun i j ↦ by
    have hpos : 0 < ((p₂ j).1 + dx) - (p₁ i).1 := sub_pos.mpr (hdx_cross i j)
    have hle : M * (((p₂ j).1 + dx) - (p₁ i).1) + (p₁ i).2 - (p₂ j).2 ≤ dy - 1 := by
      have := le_sup' (f := fun u : Fin N₁ × Fin N₂ ↦
        M * (((p₂ u.2).1 + dx) - (p₁ u.1).1) + (p₁ u.1).2 - (p₂ u.2).2) (mem_univ (i, j))
      dsimp only [dy]; linarith
    rw [segmentSlope_def, lt_div_iff₀ hpos]; linarith
  let q : Fin (N₁ + N₂) → ℝ × ℝ := fun k ↦
    if h : k.val < N₁ then p₁ ⟨k.val, h⟩
    else ((p₂ ⟨k.val - N₁, by omega⟩).1 + dx, (p₂ ⟨k.val - N₁, by omega⟩).2 + dy)
  have hq_left : ∀ (k : Fin (N₁ + N₂)) (hk : k.val < N₁), q k = p₁ ⟨k.val, hk⟩ := fun k hk ↦ by
    simp [q, hk]
  have hq_right : ∀ (k : Fin (N₁ + N₂)) (hk : N₁ ≤ k.val),
      q k = ((p₂ ⟨k.val - N₁, by omega⟩).1 + dx, (p₂ ⟨k.val - N₁, by omega⟩).2 + dy) :=
    fun k hk ↦ by simp [q, not_lt.mpr hk]
  have hxq : StrictMono (fun k ↦ (q k).1) := fun i j hij ↦ by
    dsimp only
    by_cases hi : i.val < N₁
    · by_cases hj : j.val < N₁
      · rw [hq_left i hi, hq_left j hj]
        exact hx₁ (show (⟨i.val, hi⟩ : Fin N₁) < ⟨j.val, hj⟩ from Fin.lt_def.mp hij)
      · rw [hq_left i hi, hq_right j (not_lt.mp hj)]
        exact hdx_cross ⟨i.val, hi⟩ ⟨j.val - N₁, by omega⟩
    · have hj : ¬ j.val < N₁ := by have : i.val < j.val := hij; omega
      rw [hq_right i (not_lt.mp hi), hq_right j (not_lt.mp hj)]
      have hlt : (⟨i.val - N₁, by omega⟩ : Fin N₂) < ⟨j.val - N₁, by omega⟩ := by
        have : i.val < j.val := hij; simp only [Fin.lt_def]; omega
      dsimp only; linarith [hx₂ hlt]
  have hcross_pos : ∀ (f : Fin 3 ↪o Fin (N₁ + N₂)),
      (f 1).val < N₁ → N₁ ≤ (f 2).val → 0 < pointDividedDiff (q ∘ f) := fun f h1 h2 ↦ by
    have h0 : (f 0).val < N₁ := lt_trans (f.strictMono (by decide : (0 : Fin 3) < 1)) h1
    rw [pointDividedDiff_two_pos_iff (q := q ∘ f) (hxq.comp f.strictMono)]
    simp only [Function.comp_apply, hq_left (f 0) h0, hq_left (f 1) h1, hq_right (f 2) h2]
    exact (hslope₁ _ _).trans (hslope_cross _ _)
  have hcross_neg : ∀ (f : Fin 3 ↪o Fin (N₁ + N₂)),
      (f 0).val < N₁ → N₁ ≤ (f 1).val → pointDividedDiff (q ∘ f) < 0 := fun f h0 h1 ↦ by
    have h2 : N₁ ≤ (f 2).val := le_trans h1 (f.monotone (by decide : (1 : Fin 3) ≤ 2))
    rw [pointDividedDiff_two_neg_iff (q := q ∘ f) (hxq.comp f.strictMono)]
    simp only [Function.comp_apply, hq_left (f 0) h0, hq_right (f 1) h1, hq_right (f 2) h2,
      segmentSlope_translate]
    exact (hslope₂ _ _).trans (hslope_cross _ _)
  have hdiff_right : ∀ (f : Fin 3 ↪o Fin (N₁ + N₂)) (h0 : N₁ ≤ (f 0).val),
      ∃ f₂ : Fin 3 ↪o Fin N₂, (∀ t, (f₂ t).val = (f t).val - N₁) ∧
        pointDividedDiff (q ∘ f) = pointDividedDiff (p₂ ∘ f₂) := fun f h0 ↦ by
    let f₂ : Fin 3 ↪o Fin N₂ := OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(f t).val - N₁, by omega⟩) fun u v huv ↦ by
        have hlt : (f u).val < (f v).val := f.strictMono huv
        have hu : N₁ ≤ (f u).val := le_trans h0 (f.monotone (Fin.zero_le u))
        simp only [Fin.lt_def]; omega
    refine ⟨f₂, fun _ ↦ rfl, ?_⟩
    have heq : q ∘ f = fun t ↦ (1 * ((p₂ ∘ f₂) t).1 + dx, 1 * ((p₂ ∘ f₂) t).2 + dy) :=
      funext fun t ↦ by
        have ht : N₁ ≤ (f t).val := le_trans h0 (f.monotone (Fin.zero_le t))
        simp only [Function.comp_apply, hq_right (f t) ht, one_mul, f₂]
        rfl
    rw [heq, pointDividedDiff_affine (by omega : 1 ≤ 2) (p₂ ∘ f₂) one_ne_zero,
      one_pow, div_one, one_mul]
  have hgpq : IsKGeneralPosition 2 q := by
    rw [isKGeneralPosition_iff_pointDividedDiff_ne_zero hxq.injective]
    intro f
    by_cases h2 : (f 2).val < N₁
    · have ht_lt : ∀ t : Fin 3, (f t).val < N₁ := fun t ↦
        lt_of_le_of_lt (f.monotone (show t ≤ 2 from by omega)) h2
      let f₁ : Fin 3 ↪o Fin N₁ := OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(f t).val, ht_lt t⟩) fun u v huv ↦ f.strictMono huv
      have heq : q ∘ f = p₁ ∘ f₁ := funext fun t ↦ hq_left (f t) (ht_lt t)
      rw [heq]
      exact (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx₁.injective).mp hgp₁ f₁
    · push Not at h2
      by_cases h1 : (f 1).val < N₁
      · exact (hcross_pos f h1 h2).ne'
      · push Not at h1
        by_cases h0 : (f 0).val < N₁
        · exact (hcross_neg f h0 h1).ne
        · push Not at h0
          obtain ⟨f₂, -, hdiff⟩ := hdiff_right f h0
          rw [hdiff]
          exact (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx₂.injective).mp hgp₂ f₂
  have hnoPosq : ¬ ∃ g : Fin (a + 1) ↪o Fin (N₁ + N₂),
      ∀ f : Fin 3 ↪o Fin (a + 1), IsPositiveTuple 2 ((q ∘ g) ∘ f) := by
    rintro ⟨g, hg⟩
    by_cases hmid : (g ⟨a - 1, by omega⟩).val < N₁
    · have hi_lt : ∀ i : Fin a, (g ⟨i.val, by omega⟩).val < N₁ := fun i ↦
        lt_of_le_of_lt (g.monotone (show (⟨i.val, by omega⟩ : Fin (a + 1)) ≤ ⟨a - 1, by omega⟩
          from by simp only [Fin.le_def]; omega)) hmid
      let g₁ : Fin a ↪o Fin N₁ := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(g ⟨i.val, by omega⟩).val, hi_lt i⟩) fun u v huv ↦ g.strictMono huv
      refine hnoPos₁ ⟨g₁, fun f ↦ ?_⟩
      let f' : Fin 3 ↪o Fin (a + 1) := OrderEmbedding.ofStrictMono
        (fun t ↦ ⟨(f t).val, by omega⟩) fun u v huv ↦ f.strictMono huv
      have heq : (p₁ ∘ g₁) ∘ f = (q ∘ g) ∘ f' := funext fun t ↦
        (hq_left (g (f' t)) (hi_lt (f t))).symm
      rw [heq]; exact hg f'
    · push Not at hmid
      by_cases h0 : (g ⟨0, by omega⟩).val < N₁
      · let f : Fin 3 ↪o Fin (a + 1) := OrderEmbedding.ofStrictMono
          (fun t : Fin 3 ↦ if t.val = 0 then ⟨0, by omega⟩
            else if t.val = 1 then ⟨a - 1, by omega⟩ else ⟨a, by omega⟩)
          fun u v huv ↦ by
            have hu : u.val < 3 := u.isLt; have hv : v.val < 3 := v.isLt
            have huv' : u.val < v.val := huv
            simp only [Fin.lt_def]
            split_ifs <;> dsimp <;> omega
        have hf0 : f 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have hf1 : f 1 = ⟨a - 1, by omega⟩ := Fin.ext rfl
        have hneg := hcross_neg (f.trans g) (by simpa [hf0] using h0) (by simpa [hf1] using hmid)
        have hpos : 0 ≤ pointDividedDiff (q ∘ f.trans g) :=
          (isPositiveTuple_iff_pointDividedDiff_nonneg (p := (q ∘ g) ∘ f)
            (hxq.comp (g.strictMono.comp f.strictMono))).mp (hg f)
        exact not_lt.mpr hpos hneg
      · push Not at h0
        have hi_ge : ∀ i : Fin (a + 1), N₁ ≤ (g i).val := fun i ↦
          le_trans h0 (g.monotone (show (⟨0, by omega⟩ : Fin (a + 1)) ≤ i from Nat.zero_le _))
        let g₂ : Fin (a + 1) ↪o Fin N₂ := OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨(g i).val - N₁, by omega⟩) fun u v huv ↦ by
            have hlt : (g u).val < (g v).val := g.strictMono huv
            have hu := hi_ge u
            simp only [Fin.lt_def]; omega
        refine hnoPos₂ ⟨g₂, fun f ↦ ?_⟩
        rw [isPositiveTuple_iff_pointDividedDiff_nonneg (p := (p₂ ∘ g₂) ∘ f)
          (hx₂.comp (g₂.strictMono.comp f.strictMono))]
        have hpos : 0 ≤ pointDividedDiff (q ∘ f.trans g) :=
          (isPositiveTuple_iff_pointDividedDiff_nonneg (p := (q ∘ g) ∘ f)
            (hxq.comp (g.strictMono.comp f.strictMono))).mp (hg f)
        obtain ⟨f₂, hf₂, hdiff⟩ := hdiff_right (f.trans g) (hi_ge (f 0))
        have hfeq : f₂ = f.trans g₂ := RelEmbedding.ext fun t ↦ Fin.ext (hf₂ t)
        rw [hdiff, hfeq] at hpos
        exact hpos
  have hnoNegq : ¬ ∃ g : Fin (b + 1) ↪o Fin (N₁ + N₂),
      ∀ f : Fin 3 ↪o Fin (b + 1), IsNegativeTuple 2 ((q ∘ g) ∘ f) := by
    rintro ⟨g, hg⟩
    by_cases h1 : (g ⟨1, by omega⟩).val < N₁
    · by_cases hlast : (g ⟨b, by omega⟩).val < N₁
      · have hi_lt : ∀ i : Fin (b + 1), (g i).val < N₁ := fun i ↦
          lt_of_le_of_lt (g.monotone (show i ≤ ⟨b, by omega⟩ from by
            simp only [Fin.le_def]; omega)) hlast
        let g₁ : Fin (b + 1) ↪o Fin N₁ := OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨(g i).val, hi_lt i⟩) fun u v huv ↦ g.strictMono huv
        refine hnoNeg₁ ⟨g₁, fun f ↦ ?_⟩
        have heq : (p₁ ∘ g₁) ∘ f = (q ∘ g) ∘ f := funext fun t ↦
          (hq_left (g (f t)) (hi_lt (f t))).symm
        rw [heq]; exact hg f
      · push Not at hlast
        let f : Fin 3 ↪o Fin (b + 1) := OrderEmbedding.ofStrictMono
          (fun t : Fin 3 ↦ if t.val = 0 then ⟨0, by omega⟩
            else if t.val = 1 then ⟨1, by omega⟩ else ⟨b, by omega⟩)
          fun u v huv ↦ by
            have hu : u.val < 3 := u.isLt; have hv : v.val < 3 := v.isLt
            have huv' : u.val < v.val := huv
            simp only [Fin.lt_def]
            split_ifs <;> dsimp <;> omega
        have hf1 : f 1 = ⟨1, by omega⟩ := Fin.ext rfl
        have hf2 : f 2 = ⟨b, by omega⟩ := Fin.ext rfl
        have hpos := hcross_pos (f.trans g) (by simpa [hf1] using h1) (by simpa [hf2] using hlast)
        have hneg : pointDividedDiff (q ∘ f.trans g) ≤ 0 :=
          (isNegativeTuple_iff_pointDividedDiff_nonpos (p := (q ∘ g) ∘ f)
            (hxq.comp (g.strictMono.comp f.strictMono))).mp (hg f)
        exact not_lt.mpr hneg hpos
    · push Not at h1
      have hi_ge : ∀ i : Fin b, N₁ ≤ (g i.succ).val := fun i ↦
        le_trans h1 (g.monotone (show (⟨1, by omega⟩ : Fin (b + 1)) ≤ i.succ from by
          simp only [Fin.le_def, Fin.val_succ]; omega))
      let g₂ : Fin b ↪o Fin N₂ := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(g i.succ).val - N₁, by omega⟩) fun u v huv ↦ by
          have hlt : (g u.succ).val < (g v.succ).val := g.strictMono (Fin.strictMono_succ huv)
          have hu := hi_ge u
          simp only [Fin.lt_def]; omega
      refine hnoNeg₂ ⟨g₂, fun f ↦ ?_⟩
      rw [isNegativeTuple_iff_pointDividedDiff_nonpos (p := (p₂ ∘ g₂) ∘ f)
        (hx₂.comp (g₂.strictMono.comp f.strictMono))]
      let f' : Fin 3 ↪o Fin (b + 1) :=
        OrderEmbedding.ofStrictMono (fun t ↦ (f t).succ) fun u v huv ↦
          Fin.strictMono_succ (f.strictMono huv)
      have hneg : pointDividedDiff (q ∘ f'.trans g) ≤ 0 :=
        (isNegativeTuple_iff_pointDividedDiff_nonpos (p := (q ∘ g) ∘ f')
          (hxq.comp (g.strictMono.comp f'.strictMono))).mp (hg f')
      obtain ⟨f₂, hf₂, hdiff⟩ := hdiff_right (f'.trans g) (hi_ge (f 0))
      have hfeq : f₂ = f.trans g₂ := RelEmbedding.ext fun t ↦ Fin.ext (hf₂ t)
      rw [hdiff, hfeq] at hneg
      exact hneg
  exact ⟨q, hxq, hgpq, hnoPosq, hnoNegq⟩

private lemma exists_cups_caps_avoiding_aux :
    ∀ (s a' b' : ℕ), a' + b' = s →
      ∃ p : Fin (Nat.choose (a' + b') a') → ℝ × ℝ,
        StrictMono (fun i ↦ (p i).1) ∧
        IsKGeneralPosition 2 p ∧
        (¬ ∃ g : Fin (a' + 2) ↪o Fin (Nat.choose (a' + b') a'),
          ∀ f : Fin 3 ↪o Fin (a' + 2), IsPositiveTuple 2 ((p ∘ g) ∘ f)) ∧
        (¬ ∃ g : Fin (b' + 2) ↪o Fin (Nat.choose (a' + b') a'),
          ∀ f : Fin 3 ↪o Fin (b' + 2), IsNegativeTuple 2 ((p ∘ g) ∘ f)) := by
  intro s
  induction s with
  | zero =>
    intro a' b' hs
    have ha0 : a' = 0 := by omega
    have hb0 : b' = 0 := by omega
    subst ha0; subst hb0
    exact ⟨fun _ ↦ (0, 0), singleton_cups_caps_avoiding le_rfl le_rfl⟩
  | succ s ih =>
    intro a' b' hs
    rcases a' with _ | a''
    · have h1 : Nat.choose (0 + b') 0 = 1 := by simp
      rw [h1]
      exact ⟨fun _ ↦ (0, 0), singleton_cups_caps_avoiding le_rfl (by omega : 2 ≤ b' + 2)⟩
    · rcases b' with _ | b''
      · have h1 : Nat.choose (a'' + 1 + 0) (a'' + 1) = 1 := by simp
        rw [h1]
        exact ⟨fun _ ↦ (0, 0), singleton_cups_caps_avoiding (by omega : 2 ≤ a'' + 1 + 2) le_rfl⟩
      · obtain ⟨p₁, hx₁, hgp₁, hnoPos₁, hnoNeg₁⟩ := ih a'' (b'' + 1) (by omega)
        obtain ⟨p₂, hx₂, hgp₂, hnoPos₂, hnoNeg₂⟩ := ih (a'' + 1) b'' (by omega)
        have hN_eq : Nat.choose (a'' + (b'' + 1)) a'' +
            Nat.choose ((a'' + 1) + b'') (a'' + 1) =
            Nat.choose ((a'' + 1) + (b'' + 1)) (a'' + 1) := by
          have h1 : a'' + (b'' + 1) = a'' + b'' + 1 := by omega
          have h2 : (a'' + 1) + b'' = a'' + b'' + 1 := by omega
          have h3 : (a'' + 1) + (b'' + 1) = (a'' + b'' + 1) + 1 := by omega
          rw [h1, h2, h3]
          exact (Nat.choose_succ_succ (a'' + b'' + 1) a'').symm
        obtain ⟨q, hxq, hgpq, hnoPosq, hnoNegq⟩ := cups_caps_combine (a := a'' + 2) (b := b'' + 2)
          (by omega) (by omega) (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
          p₁ hx₁ hgp₁ hnoPos₁ (by simpa [Nat.add_assoc] using hnoNeg₁)
          p₂ hx₂ hgp₂ (by simpa [Nat.add_assoc] using hnoPos₂) hnoNeg₂
        let e : Fin (Nat.choose ((a'' + 1) + (b'' + 1)) (a'' + 1)) ≃o
            Fin (Nat.choose (a'' + (b'' + 1)) a'' + Nat.choose ((a'' + 1) + b'') (a'' + 1)) :=
          Fin.castOrderIso hN_eq.symm
        refine ⟨q ∘ e, hxq.comp e.strictMono, hgpq.comp_orderEmb e.toOrderEmbedding, ?_, ?_⟩
        · rintro ⟨g, hg⟩; exact hnoPosq ⟨g.trans e.toOrderEmbedding, hg⟩
        · rintro ⟨g, hg⟩; exact hnoNegq ⟨g.trans e.toOrderEmbedding, hg⟩

/-- Erdős–Szekeres cups-and-caps geometric lower bound: for every $a, b \ge 2$, there exists a
planar point sequence of size $\binom{a + b - 4}{a - 2}$ in $2$-general position with strictly
increasing $x$-coordinates containing neither an $a$-point convex nor a $b$-point concave
subsequence. -/
theorem exists_cups_caps_avoiding {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ p : Fin (Nat.choose (a + b - 4) (a - 2)) → ℝ × ℝ,
      StrictMono (fun i ↦ (p i).1) ∧
      IsKGeneralPosition 2 p ∧
      (¬ ∃ g : Fin a ↪o Fin (Nat.choose (a + b - 4) (a - 2)),
        ∀ f : Fin 3 ↪o Fin a, IsPositiveTuple 2 ((p ∘ g) ∘ f)) ∧
      (¬ ∃ g : Fin b ↪o Fin (Nat.choose (a + b - 4) (a - 2)),
        ∀ f : Fin 3 ↪o Fin b, IsNegativeTuple 2 ((p ∘ g) ∘ f)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h1 : a' + 2 + (b' + 2) - 4 = a' + b' := by omega
  have h2 : a' + 2 - 2 = a' := by omega
  rw [h1, h2]
  exact exists_cups_caps_avoiding_aux (a' + b') a' b' rfl

/-- Exact equality $\mathrm{ES}_2(n) = \mathrm{R}^{\mathrm{trans}}_3(n, n)$ for every
$n \in \mathbb{N}$. -/
theorem erdosSzekeresNumber_two (n : ℕ) :
    erdosSzekeresNumber 2 n = Finset.transitiveRamsey₂ 3 n n := by
  apply le_antisymm (erdosSzekeresNumber_le_transitiveRamsey₂ 2 n)
  rcases n with _ | _ | m
  · rw [Finset.transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]
    exact Nat.zero_le _
  · rw [Finset.transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]
    by_contra! hlt
    have hle0 : erdosSzekeresNumber 2 1 ≤ 0 := Nat.le_of_eq (Nat.lt_one_iff.mp hlt)
    have hhas : HasKthOrderMonotone 2 1 0 := erdosSzekeresNumber_le_iff.mp hle0
    obtain ⟨g, -⟩ := hasKthOrderMonotone_iff.mp hhas Fin.elim0
      (fun i ↦ Fin.elim0 i) (isKGeneralPosition_iff.mpr fun f ↦ Fin.elim0 (f 0))
    exact Fin.elim0 (g 0)
  · have hn : 2 ≤ m + 2 := by omega
    rw [Finset.transitiveRamsey₂_three hn hn]
    by_contra! hlt
    have hle : erdosSzekeresNumber 2 (m + 2) ≤
        Nat.choose ((m + 2) + (m + 2) - 4) ((m + 2) - 2) := Nat.lt_succ_iff.mp hlt
    have hhas : HasKthOrderMonotone 2 (m + 2)
        (Nat.choose ((m + 2) + (m + 2) - 4) ((m + 2) - 2)) := erdosSzekeresNumber_le_iff.mp hle
    obtain ⟨p, hx, hgp, hnoPos, hnoNeg⟩ := exists_cups_caps_avoiding hn hn
    obtain ⟨g, hg⟩ := hasKthOrderMonotone_iff.mp hhas p hx hgp
    rcases isKthOrderMonotone_iff.mp hg with hpos | hneg
    · exact hnoPos ⟨g, hpos⟩
    · exact hnoNeg ⟨g, hneg⟩

/-- Exact formula $\mathrm{ES}_2(n) = \binom{2n - 4}{n - 2} + 1$ for every $n \ge 2$. -/
theorem erdosSzekeresNumber_two_eq {n : ℕ} (hn : 2 ≤ n) :
    erdosSzekeresNumber 2 n = Nat.choose (2 * n - 4) (n - 2) + 1 := by
  rw [erdosSzekeresNumber_two, Finset.transitiveRamsey₂_three hn hn]
  have : n + n - 4 = 2 * n - 4 := by omega
  rw [this]

private lemma two_pow_le_choose_two_mul (m : ℕ) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rwa [hsub] at this
    have hle : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) (m + 1) := by
      rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    have hstep : Nat.choose (2 * (m + 1)) (m + 1) =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
    rw [hstep, ← hsymm, pow_succ]
    omega

/-- Exponential lower bound $2^{n - 2} + 1 \le \mathrm{ES}_2(n)$ for every $n \ge 2$. -/
theorem two_pow_le_erdosSzekeresNumber_two {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ erdosSzekeresNumber 2 n := by
  rw [erdosSzekeresNumber_two_eq hn]
  have h : 2 * (n - 2) = 2 * n - 4 := by omega
  have hle := two_pow_le_choose_two_mul (n - 2)
  rw [h] at hle
  omega

end ExactLowOrder

/-! ### 5. Main Upper-Bound Theorem -/

section MainUpperBound

/-- For every fixed $k \ge 3$, there exists a constant $C \ge 1$ such that
$\mathrm{ES}_k(n) \le \mathrm{R}^{\mathrm{trans}}_{k+1}(n, n) \le \mathrm{twr}_k(C n)$ for all
$n \in \mathbb{N}$. -/
theorem erdosSzekeresNumber_le_tower {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      erdosSzekeresNumber k n ≤ Finset.transitiveRamsey₂ (k + 1) n n ∧
        Finset.transitiveRamsey₂ (k + 1) n n ≤ Finset.tower k (C * n) := by
  obtain ⟨C, hC1, hCn⟩ := transitiveRamsey₂_succ_le_tower (by omega : 2 ≤ k)
  exact ⟨C, hC1, fun n ↦ ⟨erdosSzekeresNumber_le_transitiveRamsey₂ k n, hCn n⟩⟩

/-- Main upper-bound theorem relating $\mathrm{ES}_k(n)$ and
$\mathrm{R}^{\mathrm{trans}}_{k+1}(n, n)$: equality holds for $k = 1, 2$, and for every fixed
$k \ge 3$ there is a constant $C \ge 1$ with
$\mathrm{ES}_k(n) \le \mathrm{R}^{\mathrm{trans}}_{k+1}(n, n) \le \mathrm{twr}_k(C n)$ for all
$n \in \mathbb{N}$. -/
theorem theorem_ub :
    (∀ n : ℕ, Finset.transitiveRamsey₂ 2 n n = erdosSzekeresNumber 1 n) ∧
    (∀ n : ℕ, Finset.transitiveRamsey₂ 3 n n = erdosSzekeresNumber 2 n) ∧
    ∀ k : ℕ, 3 ≤ k →
      ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
        erdosSzekeresNumber k n ≤ Finset.transitiveRamsey₂ (k + 1) n n ∧
          Finset.transitiveRamsey₂ (k + 1) n n ≤ Finset.tower k (C * n) :=
  ⟨fun n ↦ (erdosSzekeresNumber_one n).symm,
   fun n ↦ (erdosSzekeresNumber_two n).symm,
   fun _ hk ↦ erdosSzekeresNumber_le_tower hk⟩

end MainUpperBound

end Papers.arxiv_1111_3824
