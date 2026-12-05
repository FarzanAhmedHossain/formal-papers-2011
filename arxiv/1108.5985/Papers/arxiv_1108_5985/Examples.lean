module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Z. Emiris, Vissarion Fisikopoulos,
   Christos Konaxis, Luis Peñaranda, "An Oracle-based, Output-sensitive Algorithm for
   Projections of Resultant Polytopes", arXiv:1108.5985, https://arxiv.org/abs/1108.5985.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_1108_5985.Algorithm
public import Papers.arxiv_1108_5985.Cayley
public import Papers.arxiv_1108_5985.Complexity
public import Papers.arxiv_1108_5985.FacetGeometry
public import Papers.arxiv_1108_5985.HashedDeterminants
public import Papers.arxiv_1108_5985.PolytopeGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper Examples (Examples 1–5), Sharpness Counterexample, and Non-Vacuity Witnesses

Verifies all five worked examples of `arXiv:1108.5985`, sharpness of positive parallelism in
Lemma 4, and concrete intended-domain joint-hypothesis witnesses for the main theorems:

* **Example 1 (`ExamBicubic`, `main.tex:196–319`)**: exact 5-facet H-representation of
  `CH{(1,0,0),(0,1,0),(0,0,1),(18,0,0),(0,18,0),(0,0,9)}` and exact lattice point counts
  (`714` excluding `(0,0,0)`, `715` including `(0,0,0)`).
* **Example 2 (`ExamGenRes`, `main.tex:727–748`)**: exact Sylvester resultant via Mathlib's
  `Polynomial.resultant`, Kapranov parameterization vanishing identity, and midpoint relation
  among exponent vectors.
* **Example 3 (`ExamUres`, `main.tex:764–774`)**: exact polynomial factorization, exact roots of
  `x₁² + x₂² = 4, x₁ - x₂ + 2 = 0` (recording the sign flip in `main.tex:772–773`), and strict
  Newton polytope containment.
* **Example 4 (`ExamBuchberger`, `main.tex:802–821`)**: vanishing of
  `-c₀₀⁴ c₁₁² c₂₁ + c₀₁⁴ c₁₀² c₂₀` on common roots, implicit equation `-y₁⁴ + y₂² y₃ = 0` on
  `(x₁ x₂, x₁ x₂², x₁²)`, and specialization sign witness for `main.tex:816`.
* **Example 5 (`ExamHash`, `main.tex:1238–1288`)**: minor counts `C(6, 4) = 15` and
  `C(6, 4) - C(5, 4) = 10`, plus `w`-invariance and `O(n)` cached evaluation on the explicit
  `4 × 9` Cayley matrix of Example 5.
* **Lemma 4 sharpness (`noparallel_antiparallel_counterexample`)**: opposite-normal parallel
  facets (`IsParallel`, `¬ SameNormalDir`) can be illegal for `K`.
* **Non-vacuity witnesses**: non-degenerate Euclidean and algebraic witnesses for Cayley
  essentiality, homogeneity reconstruction, Lemma 2, Lemmas 3–6 / Algorithm 1, Theorem 1 (both
  geometric triangulation bound and `PolylogOutputInput`), Lemma 7, and Cayley block reduction.
-/

public section

namespace Papers.arxiv_1108_5985

open Cslib.Polyhedra Set Finset Matrix Polynomial MeasureTheory
open scoped RealInnerProductSpace Pointwise

/-- Explicit constructor for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Explicit constructor for vectors in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec2, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma vec2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) (h2 : u.ofLp 2 = v.ofLp 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

section Example1Bicubic

/-- Predicted vertices of the 3D projected resultant polytope in **Example 1 (`ExamBicubic`,
`main.tex:311`)**: `{(0,0,1), (0,1,0), (1,0,0), (0,0,9), (0,18,0), (18,0,0)}`. -/
noncomputable def bicubicVertices : Set (EuclideanSpace ℝ (Fin 3)) :=
  {vec3 0 0 1, vec3 0 1 0, vec3 1 0 0, vec3 0 0 9, vec3 0 18 0, vec3 18 0 0}

/-- Exact 5-facet H-representation of the bicubic polytope of **Example 1 (`main.tex:311`)**:
`conv(bicubicVertices) = {(x, y, z) | x ≥ 0, y ≥ 0, z ≥ 0, x + y + z ≥ 1, x + y + 2z ≤ 18}`. -/
theorem examBicubic_polytope_eq :
    convexHull ℝ bicubicVertices =
      {p : EuclideanSpace ℝ (Fin 3) |
        0 ≤ p.ofLp 0 ∧ 0 ≤ p.ofLp 1 ∧ 0 ≤ p.ofLp 2 ∧
        1 ≤ p.ofLp 0 + p.ofLp 1 + p.ofLp 2 ∧
        p.ofLp 0 + p.ofLp 1 + 2 * p.ofLp 2 ≤ 18} := by
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [bicubicVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [vec3] <;> norm_num
    · intro p hp q hq a b ha hb hab
      rcases hp with ⟨hx, hy, hz, hlow, hup⟩
      rcases hq with ⟨hx', hy', hz', hlow', hup'⟩
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith,
        by simp; nlinarith, by simp; nlinarith⟩
  · intro p ⟨hx, hy, hz, hlow, hup⟩
    set x := p.ofLp 0
    set y := p.ofLp 1
    set z := p.ofLp 2
    set s := x + y + z
    set u := x + y + 2 * z
    have hs_pos : 0 < s := by linarith
    have hu_pos : 0 < u := by linarith
    have hden_pos : 0 < 18 * s - u := by dsimp only [s, u]; linarith
    set q₁ : EuclideanSpace ℝ (Fin 3) := vec3 (x / s) (y / s) (z / s)
    set q₂ : EuclideanSpace ℝ (Fin 3) := vec3 (18 * x / u) (18 * y / u) (18 * z / u)
    have hq₁_mem : q₁ ∈ convexHull ℝ bicubicVertices := by
      have hconv := convex_convexHull ℝ bicubicVertices
      have hv1 : vec3 1 0 0 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hv2 : vec3 0 1 0 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hv3 : vec3 0 0 1 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hcomb : (x / s) • vec3 1 0 0 + (y / s) • vec3 0 1 0 + (z / s) • vec3 0 0 1 = q₁ := by
        apply vec3_ext <;> simp [vec3, q₁]
      rw [← hcomb]
      by_cases hxy : x + y = 0
      · have hx0 : x = 0 := by linarith
        have hy0 : y = 0 := by linarith
        have hzs : z / s = 1 := by
          have hs_eq : s = z := by dsimp only [s]; linarith
          rw [hs_eq, div_self (by linarith)]
        have heq : (x / s) • vec3 1 0 0 + (y / s) • vec3 0 1 0 + (z / s) • vec3 0 0 1 =
            vec3 0 0 1 := by simp [hx0, hy0, hzs]
        rw [heq]; exact hv3
      · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
        have hmid : (x / (x + y)) • vec3 1 0 0 + (y / (x + y)) • vec3 0 1 0 ∈
            convexHull ℝ bicubicVertices :=
          hconv hv1 hv2 (div_nonneg hx hxy_pos.le) (div_nonneg hy hxy_pos.le)
            (by field_simp [hxy_pos.ne'])
        have h12 := hconv hmid hv3 (div_nonneg hxy_pos.le hs_pos.le) (div_nonneg hz hs_pos.le)
          (by dsimp only [s]; field_simp [hs_pos.ne'])
        have heq : (x / s) • vec3 1 0 0 + (y / s) • vec3 0 1 0 + (z / s) • vec3 0 0 1 =
            ((x + y) / s) • ((x / (x + y)) • vec3 1 0 0 + (y / (x + y)) • vec3 0 1 0) +
            (z / s) • vec3 0 0 1 := by
          apply vec3_ext <;> simp [vec3] <;> field_simp [hxy, hs_pos.ne']
        rwa [heq]
    have hq₂_mem : q₂ ∈ convexHull ℝ bicubicVertices := by
      have hconv := convex_convexHull ℝ bicubicVertices
      have hv1 : vec3 18 0 0 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hv2 : vec3 0 18 0 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hv3 : vec3 0 0 9 ∈ convexHull ℝ bicubicVertices :=
        subset_convexHull ℝ _ (by simp [bicubicVertices])
      have hcomb : (x / u) • vec3 18 0 0 + (y / u) • vec3 0 18 0 + (2 * z / u) • vec3 0 0 9 =
          q₂ := by
        apply vec3_ext <;> simp [vec3, q₂] <;> ring
      rw [← hcomb]
      by_cases hxy : x + y = 0
      · have hx0 : x = 0 := by linarith
        have hy0 : y = 0 := by linarith
        have hzu : 2 * z / u = 1 := by
          have hu_eq : u = 2 * z := by dsimp only [u]; linarith
          rw [hu_eq, div_self (by linarith)]
        have heq : (x / u) • vec3 18 0 0 + (y / u) • vec3 0 18 0 + (2 * z / u) • vec3 0 0 9 =
            vec3 0 0 9 := by simp [hx0, hy0, hzu]
        rw [heq]; exact hv3
      · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
        have hmid : (x / (x + y)) • vec3 18 0 0 + (y / (x + y)) • vec3 0 18 0 ∈
            convexHull ℝ bicubicVertices :=
          hconv hv1 hv2 (div_nonneg hx hxy_pos.le) (div_nonneg hy hxy_pos.le)
            (by field_simp [hxy_pos.ne'])
        have h12 := hconv hmid hv3 (div_nonneg hxy_pos.le hu_pos.le)
          (div_nonneg (by linarith : 0 ≤ 2 * z) hu_pos.le)
          (by dsimp only [u]; field_simp [hu_pos.ne'])
        have heq : (x / u) • vec3 18 0 0 + (y / u) • vec3 0 18 0 + (2 * z / u) • vec3 0 0 9 =
            ((x + y) / u) • ((x / (x + y)) • vec3 18 0 0 + (y / (x + y)) • vec3 0 18 0) +
            (2 * z / u) • vec3 0 0 9 := by
          apply vec3_ext <;> simp [vec3] <;> field_simp [hxy, hu_pos.ne']
        rwa [heq]
    set lam : ℝ := (18 - u) * s / (18 * s - u)
    set mu : ℝ := u * (s - 1) / (18 * s - u)
    have hlam_nn : 0 ≤ lam := div_nonneg (mul_nonneg (by linarith) hs_pos.le) hden_pos.le
    have hmu_nn : 0 ≤ mu := div_nonneg (mul_nonneg hu_pos.le (by linarith)) hden_pos.le
    have hsum1 : lam + mu = 1 := by
      dsimp only [lam, mu]
      field_simp [hden_pos.ne']
      ring
    have hp_eq : lam • q₁ + mu • q₂ = p := by
      apply vec3_ext <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q₁, q₂, vec3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons];
         dsimp only [lam, mu, x, y, z];
         field_simp [hden_pos.ne', hs_pos.ne', hu_pos.ne'];
         ring)
    rw [← hp_eq]
    exact (convex_convexHull ℝ bicubicVertices) hq₁_mem hq₂_mem hlam_nn hmu_nn hsum1

/-- Lattice points `(x, y, z) ∈ ℕ³` satisfying `x + y + 2z ≤ 18` (including `(0,0,0)`). -/
def bicubicLatticeWithOrigin : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range 19) ×ˢ (Finset.range 19) ×ˢ (Finset.range 10)).filter
    fun p ↦ p.1 + p.2.1 + 2 * p.2.2 ≤ 18

/-- Lattice points `(x, y, z) ∈ ℕ³` in `conv(bicubicVertices)` (`1 ≤ x + y + z ∧ x + y + 2z ≤ 18`,
**Example 1, `main.tex:311–318`**). -/
def bicubicLattice : Finset (ℕ × ℕ × ℕ) :=
  bicubicLatticeWithOrigin.filter fun p ↦ 1 ≤ p.1 + p.2.1 + p.2.2

/-- Exact count of nonnegative integer points satisfying `x + y + 2z ≤ 18` is **715**
(matching the 715-term degree-18 bicubic implicit equation, `main.tex:317–318`). -/
theorem examBicubic_latticeWithOrigin_card : bicubicLatticeWithOrigin.card = 715 := by
  have hcount : ∀ n : ℕ, n ≤ 18 →
      2 * (((Finset.range 19) ×ˢ (Finset.range 19)).filter
        fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ n).card = (n + 1) * (n + 2) := by
    intro n hn
    induction n with
    | zero =>
      have h : (((Finset.range 19) ×ˢ (Finset.range 19)).filter
          fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ 0) = {(0, 0)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [h]; norm_num
    | succ k ih =>
      have hsplit : (((Finset.range 19) ×ˢ (Finset.range 19)).filter
            fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k + 1) =
          (((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k) ∪
          (Finset.range (k + 2)).image (fun x ↦ (x, k + 1 - x)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro ⟨⟨hx, hy⟩, hle⟩
          by_cases hle' : x + y ≤ k
          · exact Or.inl ⟨⟨hx, hy⟩, hle'⟩
          · exact Or.inr ⟨x, by omega, rfl, by omega⟩
        · rintro (⟨⟨hx, hy⟩, hle⟩ | ⟨a, ha, rfl, rfl⟩)
          · exact ⟨⟨hx, hy⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint
          (((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ k)
          ((Finset.range (k + 2)).image (fun x ↦ (x, k + 1 - x))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨a, ha, rfl, rfl⟩
        omega
      have himg_card : ((Finset.range (k + 2)).image (fun x ↦ (x, k + 1 - x))).card = k + 2 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_range]
      rw [hsplit, Finset.card_union_of_disjoint hdisj, himg_card, mul_add, ih (by omega)]
      ring
  have hfiber : bicubicLatticeWithOrigin =
      (Finset.range 10).biUnion fun z ↦
        (((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p : ℕ × ℕ ↦
          p.1 + p.2 ≤ 18 - 2 * z).image fun p ↦ (p.1, p.2, z) := by
    ext ⟨x, y, z⟩
    simp only [bicubicLatticeWithOrigin, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨⟨hx, hy, hz⟩, hle⟩
      exact ⟨z, hz, (x, y), ⟨⟨hx, hy⟩, by omega⟩, rfl, rfl, rfl⟩
    · rintro ⟨z', hz', ⟨a, b⟩, ⟨⟨ha, hb⟩, hle⟩, rfl, rfl, rfl⟩
      exact ⟨⟨ha, hb, hz'⟩, by omega⟩
  rw [hfiber, Finset.card_biUnion]
  · have hsum : ∑ z ∈ Finset.range 10,
        ((((Finset.range 19) ×ˢ (Finset.range 19)).filter fun p : ℕ × ℕ ↦
          p.1 + p.2 ≤ 18 - 2 * z).image fun p ↦ (p.1, p.2, z)).card =
        ∑ z ∈ Finset.range 10, (19 - 2 * z) * (20 - 2 * z) / 2 := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.mk.inj h2).1)]
      have hc := hcount (18 - 2 * z) (by omega)
      have hz' : z < 10 := Finset.mem_range.1 hz
      have h1 : 18 - 2 * z + 1 = 19 - 2 * z := by omega
      have h2 : 18 - 2 * z + 2 = 20 - 2 * z := by omega
      rw [h1, h2] at hc
      omega
    rw [hsum]
    decide
  · intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm

/-- **Example 1 (`ExamBicubic`, `main.tex:311–318`)**: the exact convex hull of the six vertices
`{(0,0,1), (0,1,0), (1,0,0), (0,0,9), (0,18,0), (18,0,0)}` contains **714** lattice points
(excluding the origin `(0,0,0)`), while including `(0,0,0)` gives **715**. -/
theorem examBicubic_lattice_card : bicubicLattice.card = 714 := by
  have heq : bicubicLattice = bicubicLatticeWithOrigin.erase (0, 0, 0) := by
    ext ⟨x, y, z⟩
    simp only [bicubicLattice, bicubicLatticeWithOrigin, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_product, Finset.mem_range, Prod.mk.injEq, ne_eq]
    omega
  have hmem0 : (0, 0, 0) ∈ bicubicLatticeWithOrigin := by
    simp [bicubicLatticeWithOrigin]
  rw [heq, Finset.card_erase_of_mem hmem0, examBicubic_latticeWithOrigin_card]

end Example1Bicubic

section Example2GenRes

/-- **Example 2 (`ExamGenRes`, `main.tex:727–748`)**: the Sylvester resultant of
`f₀ = a₂ x² + a₁ x + a₀` and `f₁ = b₁ x² + b₀` computed via Mathlib's `Polynomial.resultant`
equals `a₁² b₁ b₀ + a₀² b₁² - 2 a₂ a₀ b₁ b₀ + a₂² b₀²`. -/
theorem examGenRes_resultant {R : Type*} [CommRing R] (a₂ a₁ a₀ b₁ b₀ : R) :
    let f₀ : R[X] := C a₂ * X ^ 2 + C a₁ * X + C a₀
    let f₁ : R[X] := C b₁ * X ^ 2 + C b₀
    f₀.resultant f₁ 2 2 =
      a₁ ^ 2 * b₁ * b₀ + a₀ ^ 2 * b₁ ^ 2 - 2 * a₂ * a₀ * b₁ * b₀ + a₂ ^ 2 * b₀ ^ 2 := by
  intro f₀ f₁
  unfold Polynomial.resultant
  have hM : f₀.sylvester f₁ 2 2 =
      !![b₀, 0, a₀, 0;
         0, b₀, a₁, a₀;
         b₁, 0, a₂, a₁;
         0, b₁, 0, a₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, f₀, f₁, Fin.addCases, Polynomial.coeff_X]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove]
  norm_num
  ring

/-- **Example 2 Kapranov parameterization (`main.tex:741–747`)**: substituting the Kapranov
parameterization `(a₂, a₁, a₀, b₁, b₀) = ((2t₁+t₂)t₃²t₄, (-2t₁-2t₂)t₃t₄, t₂t₄, -t₁t₃²t₅, t₁t₅)`
causes the resultant `a₁² b₁ b₀ + a₀² b₁² - 2 a₂ a₀ b₁ b₀ + a₂² b₀²` to vanish identically. -/
theorem examGenRes_kapranov_vanishes {R : Type*} [CommRing R] (t₁ t₂ t₃ t₄ t₅ : R) :
    let a₂ := (2 * t₁ + t₂) * t₃ ^ 2 * t₄
    let a₁ := (-2 * t₁ - 2 * t₂) * t₃ * t₄
    let a₀ := t₂ * t₄
    let b₁ := -t₁ * t₃ ^ 2 * t₅
    let b₀ := t₁ * t₅
    a₁ ^ 2 * b₁ * b₀ + a₀ ^ 2 * b₁ ^ 2 - 2 * a₂ * a₀ * b₁ * b₀ + a₂ ^ 2 * b₀ ^ 2 = 0 := by
  ring

/-- In **Example 2 (`main.tex:732–734`)**, the fourth exponent vector `(1, 0, 1, 1, 1)` of
`a₂ a₀ b₁ b₀` is the exact midpoint of vertices `(0, 0, 2, 2, 0)` and `(2, 0, 0, 0, 2)`. -/
theorem examGenRes_fourth_exponent_midpoint :
    ((1 / 2 : ℝ) • (![0, 0, 2, 2, 0] : Fin 5 → ℝ) +
     (1 / 2 : ℝ) • (![2, 0, 0, 0, 2] : Fin 5 → ℝ)) = ![1, 0, 1, 1, 1] := by
  ext i
  fin_cases i <;> norm_num

end Example2GenRes

section Example3Ures

/-- **Example 3 (`ExamUres`, `main.tex:772–773`)**: algebraic factorization of the printed
polynomial `2 u₀² + 4 u₀ u₁ - 4 u₀ u₂ - 8 u₁ u₂ = 2 (u₀ + 2 u₁) (u₀ - 2 u₂)`. -/
theorem examUres_printed_factorization {R : Type*} [CommRing R] (u₀ u₁ u₂ : R) :
    2 * u₀ ^ 2 + 4 * u₀ * u₁ - 4 * u₀ * u₂ - 8 * u₁ * u₂ =
      2 * (u₀ + 2 * u₁) * (u₀ - 2 * u₂) := by
  ring

/-- **Example 3 root characterization (`main.tex:765`)**: over `ℝ`, the exact roots of
`x₁² + x₂² - 4 = 0` and `x₁ - x₂ + 2 = 0` are `(0, 2)` and `(-2, 0)`, giving the `u`-resultant
`2 (u₀ + 2 u₂) (u₀ - 2 u₁) = 2 u₀² - 4 u₀ u₁ + 4 u₀ u₂ - 8 u₁ u₂`. -/
theorem examUres_roots_and_ures (x₁ x₂ : ℝ) :
    (x₁ ^ 2 + x₂ ^ 2 - 4 = 0 ∧ x₁ - x₂ + 2 = 0) ↔
      (x₁ = 0 ∧ x₂ = 2) ∨ (x₁ = -2 ∧ x₂ = 0) := by
  constructor
  · intro ⟨h1, h2⟩
    have hx₂ : x₂ = x₁ + 2 := by linarith
    rw [hx₂] at h1
    have hfac : 2 * x₁ * (x₁ + 2) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | hneg2
    · have hx₁ : x₁ = 0 := by linarith
      exact Or.inl ⟨hx₁, by linarith⟩
    · have hx₁ : x₁ = -2 := by linarith
      exact Or.inr ⟨hx₁, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num

/-- **Example 3 Newton polytope strict containment (`main.tex:767–770`)**:
`conv{(2,0,0), (1,1,0), (1,0,1), (0,1,1)} ⊂ conv{(2,0,0), (0,2,0), (0,0,2)}`. -/
theorem examUres_newtonPolytope_ssubset :
    convexHull ℝ ({vec3 2 0 0, vec3 1 1 0, vec3 1 0 1, vec3 0 1 1} :
        Set (EuclideanSpace ℝ (Fin 3))) ⊂
      convexHull ℝ ({vec3 2 0 0, vec3 0 2 0, vec3 0 0 2} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  set S₁ : Set (EuclideanSpace ℝ (Fin 3)) := {vec3 2 0 0, vec3 1 1 0, vec3 1 0 1, vec3 0 1 1}
  set S₂ : Set (EuclideanSpace ℝ (Fin 3)) := {vec3 2 0 0, vec3 0 2 0, vec3 0 0 2}
  have hsub : convexHull ℝ S₁ ⊆ convexHull ℝ S₂ := by
    refine convexHull_min ?_ (convex_convexHull ℝ S₂)
    intro p hp
    simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hv0 : vec3 2 0 0 ∈ convexHull ℝ S₂ := subset_convexHull ℝ S₂ (by simp [S₂])
    have hv1 : vec3 0 2 0 ∈ convexHull ℝ S₂ := subset_convexHull ℝ S₂ (by simp [S₂])
    have hv2 : vec3 0 0 2 ∈ convexHull ℝ S₂ := subset_convexHull ℝ S₂ (by simp [S₂])
    rcases hp with rfl | rfl | rfl | rfl
    · exact hv0
    · have hmid : (1 / 2 : ℝ) • vec3 2 0 0 + (1 / 2 : ℝ) • vec3 0 2 0 = vec3 1 1 0 := by
        apply vec3_ext <;> simp [vec3]
      rw [← hmid]
      exact (convex_convexHull ℝ S₂) hv0 hv1 (by norm_num) (by norm_num) (by norm_num)
    · have hmid : (1 / 2 : ℝ) • vec3 2 0 0 + (1 / 2 : ℝ) • vec3 0 0 2 = vec3 1 0 1 := by
        apply vec3_ext <;> simp [vec3]
      rw [← hmid]
      exact (convex_convexHull ℝ S₂) hv0 hv2 (by norm_num) (by norm_num) (by norm_num)
    · have hmid : (1 / 2 : ℝ) • vec3 0 2 0 + (1 / 2 : ℝ) • vec3 0 0 2 = vec3 0 1 1 := by
        apply vec3_ext <;> simp [vec3]
      rw [← hmid]
      exact (convex_convexHull ℝ S₂) hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
  refine ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ ?_⟩
  have hle1 : ∀ p ∈ convexHull ℝ S₁, p.ofLp 1 ≤ 1 := by
    refine convexHull_min (s := S₁) (t := {p : EuclideanSpace ℝ (Fin 3) | p.ofLp 1 ≤ 1}) ?_ ?_
    · intro p hp
      simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [vec3]
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
  have hv1_in : vec3 0 2 0 ∈ convexHull ℝ S₁ := heq ▸ subset_convexHull ℝ S₂ (by simp [S₂])
  have h2le1 := hle1 (vec3 0 2 0) hv1_in
  simp [vec3] at h2le1

end Example3Ures

section Example4Buchberger

/-- **Example 4 (`ExamBuchberger`, `main.tex:807–812`)**: the resultant
`ℛ = -c₀₀⁴ c₁₁² c₂₁ + c₀₁⁴ c₁₀² c₂₀` vanishes whenever `f₀ = f₁ = f₂ = 0`. -/
theorem examBuchberger_resultant_vanishes {R : Type*} [CommRing R]
    (c₀₀ c₀₁ c₁₀ c₁₁ c₂₀ c₂₁ x₁ x₂ : R)
    (hf₀ : c₀₀ - c₀₁ * x₁ * x₂ = 0)
    (hf₁ : c₁₀ - c₁₁ * x₁ * x₂ ^ 2 = 0)
    (hf₂ : c₂₀ - c₂₁ * x₁ ^ 2 = 0) :
    -(c₀₀ ^ 4 * c₁₁ ^ 2 * c₂₁) + c₀₁ ^ 4 * c₁₀ ^ 2 * c₂₀ = 0 := by
  have h₀ : c₀₀ = c₀₁ * x₁ * x₂ := sub_eq_zero.1 hf₀
  have h₁ : c₁₀ = c₁₁ * x₁ * x₂ ^ 2 := sub_eq_zero.1 hf₁
  have h₂ : c₂₀ = c₂₁ * x₁ ^ 2 := sub_eq_zero.1 hf₂
  rw [h₀, h₁, h₂]
  ring

/-- **Example 4 implicitization (`main.tex:805, 816–820`)**: specializing
`(c₀₀, c₀₁, c₁₀, c₁₁, c₂₀, c₂₁) ↦ (y₁, 1, y₂, 1, y₃, 1)` turns `ℛ` into the implicit equation
`-y₁⁴ + y₂² y₃`, which vanishes identically on `(y₁, y₂, y₃) = (x₁ x₂, x₁ x₂², x₁²)`. -/
theorem examBuchberger_implicit_eq {R : Type*} [CommRing R] (x₁ x₂ : R) :
    let y₁ := x₁ * x₂;
    let y₂ := x₁ * x₂ ^ 2;
    let y₃ := x₁ ^ 2;
    -(y₁ ^ 4 * (1 : R) ^ 2 * 1) + (1 : R) ^ 4 * y₂ ^ 2 * y₃ = 0 ∧
      -(y₁ ^ 4) + y₂ ^ 2 * y₃ = 0 := by
  constructor <;> ring

/-- **Example 4 sign witness (`main.tex:816`)**: substituting `(c₀₀, c₀₁, c₁₀, c₁₁, c₂₀, c₂₁) =
(y₁, -1, y₂, -1, y₃, -1)` into `-c₀₀⁴ c₁₁² c₂₁ + c₀₁⁴ c₁₀² c₂₀` yields `+y₁⁴ + y₂² y₃`, which
evaluates to `2 ≠ 0` at the parameterized point `(x₁, x₂) = (1, 1)`. -/
theorem examBuchberger_printed_sign_counterexample :
    let y₁ : ℝ := 1 * 1;
    let y₂ : ℝ := 1 * 1 ^ 2;
    let y₃ : ℝ := 1 ^ 2;
    -(y₁ ^ 4 * (-1 : ℝ) ^ 2 * (-1)) + (-1 : ℝ) ^ 4 * y₂ ^ 2 * y₃ = 2 ∧
      -(y₁ ^ 4 * (-1 : ℝ) ^ 2 * (-1)) + (-1 : ℝ) ^ 4 * y₂ ^ 2 * y₃ ≠ 0 := by
  norm_num

end Example4Buchberger

section Example5Hash

/-- **Example 5 (`ExamHash`, `main.tex:1254–1265`)**: the `4 × 9` coordinate matrix `A`
(support coordinates + Cayley coordinates) obtained by deleting the lifting row `ŵ` from `P`. -/
def examHashCoordMatrix : Fin 4 → Fin 9 → ℝ :=
  ![![0, 0, 0, 1, 1, 2, 0, 0, 0],
    ![0, 0, 0, 1, 2, 0, 1, 2, 1],
    ![0, 1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1, 0, 0, 1]]

/-- **Example 5 minor counts (`main.tex:1280–1284`)**: Laplace expansion computes `C(6, 4) = 15`
minors, and shifting from columns `(1,2,3,4,5,6)` to `(1,2,3,4,5,7)` needs only
`C(6, 4) - C(5, 4) = 10` new minors. -/
theorem examHash_minor_counts :
    Nat.choose 6 4 = 15 ∧ Nat.choose 6 4 - Nat.choose 5 4 = 10 := by
  decide

/-- **Example 5 lifting reuse (`main.tex:1285–1287`)**: once the six `5 × 5` Volume minors for
columns `cols = (0,1,2,3,4,5)` are stored in a sound cache, evaluating the Orientation predicate
for ANY new lifting `w'` returns the exact determinant in `18 = 3 * (4 + 2)` operations with
zero new minor computations. -/
theorem examHash_reused_lifting (w' : Fin 9 → ℝ) :
    let cols : Fin 6 → Fin 9 := fun j ↦ ⟨j.val, by omega⟩
    let cache : MinorCache 4 (Fin 9) := fun c ↦ some (volumeDet examHashCoordMatrix c)
    (evalOrientationHashed examHashCoordMatrix cache w' cols).1 =
      orientationDet examHashCoordMatrix w' cols ∧
    (evalOrientationHashed examHashCoordMatrix cache w' cols).2 = 18 := by
  intro cols cache
  have hsound : IsSoundCache examHashCoordMatrix cache :=
    isSoundCache_mk fun c v h ↦ (Option.some.inj h).symm
  have hcached : AllMinorsCached cache cols :=
    allMinorsCached_mk fun _ ↦ rfl
  exact ⟨evalOrientationHashed_val hsound w' cols,
    evalOrientationHashed_ops_of_cached examHashCoordMatrix w' hcached⟩

end Example5Hash

section SharpnessAndNonVacuityWitnesses

/-- The unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)` as a V-polytope. -/
noncomputable def unitSquareVerts : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {vec2 0 0, vec2 1 0, vec2 0 1, vec2 1 1}

/-- The unit square `convexHull ℝ unitSquareVerts ⊂ ℝ²`. -/
noncomputable def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (unitSquareVerts : Set (EuclideanSpace ℝ (Fin 2)))

private lemma mem_unitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitSquare ↔
      0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 ∧ 0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 := by
  constructor
  · intro hp
    refine convexHull_min
      (t := {q : EuclideanSpace ℝ (Fin 2) |
        0 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ 1 ∧ 0 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 1}) ?_ ?_ hp
    · intro q hq
      simp only [unitSquareVerts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [vec2]
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hx1, hy0, hy1⟩
      rcases hy with ⟨hx0', hx1', hy0', hy1'⟩
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    set x := p.ofLp 0
    set y := p.ofLp 1
    have hconv := convex_convexHull ℝ (unitSquareVerts : Set (EuclideanSpace ℝ (Fin 2)))
    have hv00 : vec2 0 0 ∈ unitSquare := subset_convexHull ℝ _ (by simp [unitSquareVerts])
    have hv10 : vec2 1 0 ∈ unitSquare := subset_convexHull ℝ _ (by simp [unitSquareVerts])
    have hv01 : vec2 0 1 ∈ unitSquare := subset_convexHull ℝ _ (by simp [unitSquareVerts])
    have hv11 : vec2 1 1 ∈ unitSquare := subset_convexHull ℝ _ (by simp [unitSquareVerts])
    have hbot : (1 - x) • vec2 0 0 + x • vec2 1 0 ∈ unitSquare :=
      hconv hv00 hv10 (by linarith) hx0 (by ring)
    have htop : (1 - x) • vec2 0 1 + x • vec2 1 1 ∈ unitSquare :=
      hconv hv01 hv11 (by linarith) hx0 (by ring)
    have hcomb : (1 - y) • ((1 - x) • vec2 0 0 + x • vec2 1 0) +
        y • ((1 - x) • vec2 0 1 + x • vec2 1 1) = p := by
      apply vec2_ext <;> simp [vec2, x, y] <;> ring
    rw [← hcomb]
    exact hconv hbot htop (by linarith) hy0 (by ring)

private lemma isPolytope_unitSquare : IsPolytope unitSquare :=
  isPolytope_convexHull unitSquareVerts.finite_toSet

private lemma polytopeDim_unitSquare : polytopeDim unitSquare = 2 := by
  have htop : affineSpan ℝ unitSquare = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have h00 : vec2 0 0 ∈ affineSpan ℝ unitSquare :=
      subset_affineSpan ℝ _ ((mem_unitSquare_iff _).2 (by simp [vec2]))
    have h10 : vec2 1 0 ∈ affineSpan ℝ unitSquare :=
      subset_affineSpan ℝ _ ((mem_unitSquare_iff _).2 (by simp [vec2]))
    have h01 : vec2 0 1 ∈ affineSpan ℝ unitSquare :=
      subset_affineSpan ℝ _ ((mem_unitSquare_iff _).2 (by simp [vec2]))
    have hd1 : vec2 1 0 ∈ (affineSpan ℝ unitSquare).direction := by
      have h := AffineSubspace.vsub_mem_direction h10 h00
      have heq : vec2 1 0 -ᵥ vec2 0 0 = vec2 1 0 := by apply vec2_ext <;> simp [vec2]
      rwa [heq] at h
    have hd2 : vec2 0 1 ∈ (affineSpan ℝ unitSquare).direction := by
      have h := AffineSubspace.vsub_mem_direction h01 h00
      have heq : vec2 0 1 -ᵥ vec2 0 0 = vec2 0 1 := by apply vec2_ext <;> simp [vec2]
      rwa [heq] at h
    have hp_dir : p ∈ (affineSpan ℝ unitSquare).direction := by
      have heq : p = p.ofLp 0 • vec2 1 0 + p.ofLp 1 • vec2 0 1 := by
        apply vec2_ext <;> simp [vec2]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd2)
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hp_dir h00
    have heq : p +ᵥ vec2 0 0 = p := by apply vec2_ext <;> simp [vec2]
    rwa [heq] at hadd
  rw [polytopeDim_eq_finrank, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

/-- **Sharpness counterexample for Lemma 4 (`Noparallel`, `main.tex:990–1003`)**:
with `Q' = [0, 1] × [0, 1] ⊆ K = [-1, 1] × [0, 1]` in `ℝ²`, the right facet `H = {x₀ = 1}`
(outer normal `(1, 0)`) has its oracle vertex in `Q'`, and the left facet `H' = {x₀ = 0}` of `Q'`
(outer normal `(-1, 0)`) is **parallel** (`H.IsParallel H'`) to `H` with opposite orientation
(`¬ H.SameNormalDir H'`), yet `H'` is **illegal** for `K`. -/
theorem noparallel_antiparallel_counterexample :
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      convexHull ℝ ({vec2 (-1) 0, vec2 1 0, vec2 (-1) 1, vec2 1 1} :
        Set (EuclideanSpace ℝ (Fin 2)))
    let Q' : Set (EuclideanSpace ℝ (Fin 2)) := unitSquare
    let H : OrientedHyperplane (EuclideanSpace ℝ (Fin 2)) :=
      ⟨vec2 1 0, 1, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
        simp [vec2] at this⟩
    let H' : OrientedHyperplane (EuclideanSpace ℝ (Fin 2)) :=
      ⟨vec2 (-1) 0, 0, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
        simp [vec2] at this⟩
    ∃ vtx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPolytope K ∧ Q' ⊆ K ∧ polytopeDim Q' = polytopeDim K ∧
      IsVertexOracle K vtx ∧ vtx H.normal ∈ Q' ∧
      SupportsFacet Q' H' ∧ H.IsParallel H' ∧ ¬ H.SameNormalDir H' ∧ ¬ IsLegal K H' := by
  intro K Q' H H'
  have hK : IsPolytope K := isPolytope_convexHull (by simp)
  have hKne : K.Nonempty := ⟨vec2 1 0, subset_convexHull ℝ _ (by simp)⟩
  have hmemK : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ K ↔ -1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 ∧ 0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 := by
    intro p
    constructor
    · intro hp
      refine convexHull_min
        (t := {q : EuclideanSpace ℝ (Fin 2) |
          -1 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ 1 ∧ 0 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 1}) ?_ ?_ hp
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp [vec2]
      · intro x hx y hy a b ha hb hab
        rcases hx with ⟨hx0, hx1, hy0, hy1⟩
        rcases hy with ⟨hx0', hx1', hy0', hy1'⟩
        refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      set x := p.ofLp 0
      set y := p.ofLp 1
      have hconv := convex_convexHull ℝ ({vec2 (-1) 0, vec2 1 0, vec2 (-1) 1, vec2 1 1} :
        Set (EuclideanSpace ℝ (Fin 2)))
      have hv00 : vec2 (-1) 0 ∈ K := subset_convexHull ℝ _ (by simp)
      have hv10 : vec2 1 0 ∈ K := subset_convexHull ℝ _ (by simp)
      have hv01 : vec2 (-1) 1 ∈ K := subset_convexHull ℝ _ (by simp)
      have hv11 : vec2 1 1 ∈ K := subset_convexHull ℝ _ (by simp)
      set t : ℝ := (x + 1) / 2
      have hbot : (1 - t) • vec2 (-1) 0 + t • vec2 1 0 ∈ K :=
        hconv hv00 hv10 (by dsimp only [t]; linarith) (by dsimp only [t]; linarith) (by ring)
      have htop : (1 - t) • vec2 (-1) 1 + t • vec2 1 1 ∈ K :=
        hconv hv01 hv11 (by dsimp only [t]; linarith) (by dsimp only [t]; linarith) (by ring)
      have hcomb : (1 - y) • ((1 - t) • vec2 (-1) 0 + t • vec2 1 0) +
          y • ((1 - t) • vec2 (-1) 1 + t • vec2 1 1) = p := by
        apply vec2_ext <;> simp [vec2, x, y, t] <;> ring
      rw [← hcomb]
      exact hconv hbot htop (by linarith) hy0 (by ring)
  have hQ'K : Q' ⊆ K := fun p hp ↦ by
    rcases (mem_unitSquare_iff p).1 hp with ⟨h0, h1, h2, h3⟩
    exact (hmemK p).2 ⟨by linarith, h1, h2, h3⟩
  have hdim : polytopeDim Q' = polytopeDim K := by
    have hle1 : polytopeDim Q' ≤ polytopeDim K := polytopeDim_mono hQ'K
    have hle2 : polytopeDim K ≤ 2 := by
      rw [polytopeDim_eq_finrank]
      calc Module.finrank ℝ (affineSpan ℝ K).direction
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
        _ = 2 := finrank_euclideanSpace_fin
    have h2 : polytopeDim Q' = 2 := polytopeDim_unitSquare
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let vtx := lexMaxVertex b K
  have horacle : IsVertexOracle K vtx := isVertexOracle_lexMaxVertex b hK hKne
  have hvQ' : vtx H.normal ∈ Q' := by
    have hmem := (hmemK (vtx H.normal)).1 (horacle.mem H.normal)
    have hge := horacle.le H.normal ((hmemK (vec2 1 0)).2 (by simp [vec2]))
    have hinner1 : ⟪H.normal, vec2 1 0⟫ = 1 := by
      dsimp only [H]; rw [inner_vec2]; norm_num
    have hinnerv : ⟪H.normal, vtx H.normal⟫ = (vtx H.normal).ofLp 0 := by
      dsimp only [H]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [vec2]
    rw [hinner1, hinnerv] at hge
    exact (mem_unitSquare_iff _).2 ⟨by linarith, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
  have hH'sup : IsSupportingHyperplane Q' H' := by
    refine isSupportingHyperplane_mk (fun x hx ↦ ?_) ⟨vec2 0 0,
      (mem_unitSquare_iff _).2 (by simp [vec2]),
      OrientedHyperplane.mem_plane_iff.2 (by dsimp only [H']; rw [inner_vec2]; norm_num)⟩
    rw [OrientedHyperplane.mem_halfspace_iff]
    have hx' := (mem_unitSquare_iff x).1 hx
    dsimp only [H']
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [vec2, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hH'facet : SupportsFacet Q' H' := by
    refine supportsFacet_mk hH'sup (isFacet_mk ?_ hH'sup.inter_plane_nonempty ?_)
    · rw [hH'sup.inter_plane_eq_exposedFace]
      exact isPolytopeFace_exposedFace isPolytope_unitSquare.convex H'.normal
    · have hface_eq : Q' ∩ H'.plane =
          {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 = 0 ∧ 0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1} := by
        ext p
        dsimp only [Q']
        simp only [Set.mem_inter_iff, mem_unitSquare_iff, OrientedHyperplane.mem_plane_iff,
          Set.mem_ofPred_eq]
        have hp_in : ⟪H'.normal, p⟫ = -p.ofLp 0 := by
          dsimp only [H']
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [vec2]
        rw [hp_in]
        constructor
        · rintro ⟨⟨_, _, hy0, hy1⟩, h0⟩; exact ⟨by linarith, hy0, hy1⟩
        · rintro ⟨h0, hy0, hy1⟩; exact ⟨⟨by linarith, by linarith, hy0, hy1⟩, by linarith⟩
      have hdir_eq : (affineSpan ℝ (Q' ∩ H'.plane)).direction =
          Submodule.span ℝ {vec2 0 1} := by
        have h00 : vec2 0 0 ∈ Q' ∩ H'.plane := by rw [hface_eq]; simp [vec2]
        have h01 : vec2 0 1 ∈ Q' ∩ H'.plane := by rw [hface_eq]; simp [vec2]
        refine le_antisymm ?_ ?_
        · have hsub : Q' ∩ H'.plane ⊆
              (AffineSubspace.mk' (vec2 0 0) (Submodule.span ℝ {vec2 0 1}) : Set _) := by
            intro p hp
            rw [hface_eq] at hp
            rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
            refine ⟨p.ofLp 1, ?_⟩
            apply vec2_ext <;> simp [vec2, hp.1]
          have hle := AffineSubspace.direction_le (affineSpan_le.2 hsub)
          simpa only [AffineSubspace.direction_mk'] using hle
        · rw [Submodule.span_singleton_le_iff_mem]
          have hv := AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ h01) (subset_affineSpan ℝ _ h00)
          have heq : vec2 0 1 -ᵥ vec2 0 0 = vec2 0 1 := by apply vec2_ext <;> simp [vec2]
          rwa [heq] at hv
      have hv_ne : vec2 0 1 ≠ 0 := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
        simp [vec2] at this
      rw [polytopeDim_unitSquare, polytopeDim_eq_finrank, hdir_eq, finrank_span_singleton hv_ne]
  have hpar : H.IsParallel H' :=
    OrientedHyperplane.isParallel_of_smul (c := -1) (by norm_num) (by
      apply vec2_ext <;> simp [H, H', vec2])
  have hnotSame : ¬ H.SameNormalDir H' := by
    intro hsame
    rcases hsame.exists_pos_smul with ⟨c, hcpos, hnorm⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hnorm
    simp only [H, H', PiLp.smul_apply, smul_eq_mul, vec2, Matrix.cons_val_zero] at h0
    linarith
  have hnotLegal : ¬ IsLegal K H' := by
    intro hleg
    have hle := OrientedHyperplane.mem_halfspace_iff.1
      (hleg.supportsFacet.isSupportingHyperplane.subset_halfspace
        ((hmemK (vec2 (-1) 0)).2 (by simp [vec2])))
    dsimp only [H'] at hle
    rw [inner_vec2] at hle
    norm_num at hle
  exact ⟨vtx, hK, hQ'K, hdim, horacle, hvQ', hH'facet, hpar, hnotSame, hnotLegal⟩

/-- **Non-vacuity witness for `Cayley.lean`**: concrete essential `n = 1` Cayley family with
`A₀ = {0, 1}`, `A₁ = {0, 1, 2}` (`|𝒜| = 5 ≥ 3`) and invertible homogeneity system
`M₁ X + M₂ V = C` (`homogeneity_reconstruct`, `homogeneity_proj_bijective`). -/
theorem witness_cayley_and_homogeneity :
    let A : Fin 2 → Finset (Fin 1 → ℤ) :=
      ![{fun _ ↦ 0, fun _ ↦ 1}, {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2}]
    (cayleyPointSet A).card = 5 ∧ IsEssential A ∧
    ∃ (M₁ : Matrix (Fin 2) (Fin 2) ℝ) (M₂ : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 2 → ℝ)
      (_ : Invertible M₁),
      Function.Bijective
        (fun p : {z : (Fin 2 → ℝ) × (Fin 1 → ℝ) // M₁ *ᵥ z.1 + M₂ *ᵥ z.2 = c} ↦ p.1.2) := by
  intro A
  have h01 : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ (fun _ : Fin 1 ↦ (1 : ℤ)) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h02 : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ (fun _ : Fin 1 ↦ (2 : ℤ)) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have h12 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (2 : ℤ)) := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hcard : (cayleyPointSet A).card = 5 := by
    rw [card_cayleyPointSet, Fin.sum_univ_two]
    have h0 : (A 0).card = 2 := by
      change ({fun _ ↦ 0, fun _ ↦ 1} : Finset (Fin 1 → ℤ)).card = 2
      exact Finset.card_pair h01
    have h1 : (A 1).card = 3 := by
      change ({fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2} : Finset (Fin 1 → ℤ)).card = 3
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp [h01, h02]
    omega
  have hspan_of_01 : ∀ S : Set (EuclideanSpace ℝ (Fin 1)),
      supportToReal (fun _ : Fin 1 ↦ (0 : ℤ)) ∈ S →
      supportToReal (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ S →
      affineSpan ℝ S = ⊤ := by
    intro S hS0 hS1
    rw [eq_top_iff]
    intro v _
    set z0 : Fin 1 → ℤ := fun _ ↦ 0
    set z1 : Fin 1 → ℤ := fun _ ↦ 1
    have hp0 : supportToReal z0 ∈ affineSpan ℝ S := subset_affineSpan ℝ S hS0
    have hp1 : supportToReal z1 ∈ affineSpan ℝ S := subset_affineSpan ℝ S hS1
    have hd1 : supportToReal z1 ∈ (affineSpan ℝ S).direction := by
      have hv := AffineSubspace.vsub_mem_direction hp1 hp0
      have heq : supportToReal z1 -ᵥ supportToReal z0 = supportToReal z1 := by
        ext i; simp [supportToReal_apply, z0, z1]
      rwa [heq] at hv
    have hvd : v ∈ (affineSpan ℝ S).direction := by
      have heq : v = (v.ofLp 0) • supportToReal z1 := by
        ext i; fin_cases i; simp [supportToReal_apply, z1]
      rw [heq]
      exact Submodule.smul_mem _ _ hd1
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hvd hp0
    have heq : v +ᵥ supportToReal z0 = v := by
      ext i; simp [supportToReal_apply, z0]
    rwa [heq] at hadd
  have hess : IsEssential A := by
    refine isEssential_mk ?_ ?_
    · refine hspan_of_01 _ ?_ ?_
      · exact Set.mem_iUnion.2 ⟨0, ⟨fun _ ↦ 0, by simp [A], rfl⟩⟩
      · exact Set.mem_iUnion.2 ⟨0, ⟨fun _ ↦ 1, by simp [A], rfl⟩⟩
    · intro I hIne hIcard
      obtain ⟨i₀, hi₀I⟩ := hIne
      have h0mem : supportToReal (fun _ ↦ 0) ∈
          ⋃ i ∈ I, supportToReal '' (A i : Set (Fin 1 → ℤ)) :=
        Set.mem_biUnion hi₀I ⟨fun _ ↦ 0, by fin_cases i₀ <;> simp [A], rfl⟩
      have h1mem : supportToReal (fun _ ↦ 1) ∈
          ⋃ i ∈ I, supportToReal '' (A i : Set (Fin 1 → ℤ)) :=
        Set.mem_biUnion hi₀I ⟨fun _ ↦ 1, by fin_cases i₀ <;> simp [A], rfl⟩
      have htop := hspan_of_01 _ h0mem h1mem
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        finrank_euclideanSpace_fin]
      exact hIcard
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let M₁inv : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
  let hinv : Invertible M₁ :=
    { invOf := M₁inv
      invOf_mul_self := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M₁, M₁inv, Matrix.mul_apply, Fin.sum_univ_two]
      mul_invOf_self := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M₁, M₁inv, Matrix.mul_apply, Fin.sum_univ_two] }
  exact ⟨hcard, hess, M₁, !![2; 3], ![1, 2], hinv,
    @homogeneity_proj_bijective ℝ _ (Fin 2) (Fin 1) _ _ _ M₁ !![2; 3] hinv ![1, 2]⟩

/-- **Non-vacuity witness for Lemma 2 (`PolytopeGeometry.lean`) and end-to-end Algorithm 1
(`Algorithm.lean`)**: projects a 3D polytope `P ⊂ ℝ³` onto `ℝ²` via `coordProj`, witnessing
both `lemma_Lpointonboundary` and `computeProjectedPolytope_end_to_end`. -/
theorem witness_lemma2_and_algorithm1_end_to_end :
    let P : Set (EuclideanSpace ℝ (Fin 3)) :=
      convexHull ℝ ({vec3 0 0 0, vec3 1 0 0, vec3 0 1 0, vec3 0 0 1, vec3 1 1 1} :
        Set (EuclideanSpace ℝ (Fin 3)))
    let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      coordProj (by omega : 2 ≤ 3)
    (∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 →
      (π '' exposedFace (P + P) (π.adjoint w)) ⊆ frontier (π '' (P + P))) ∧
    ∃ (V₀ : Finset (EuclideanSpace ℝ (Fin 2))) (sFinal : AlgState (EuclideanSpace ℝ (Fin 2))),
      V₀.Nonempty ∧ sFinal.pending = ∅ ∧ sFinal.polytope = π '' P ∧
      sFinal.oracleCalls ≤ numVertices (π '' P) + numFacets (π '' P) := by
  intro P π
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have hP : IsPolytope P := isPolytope_convexHull (by simp)
  have hPne : P.Nonempty := ⟨vec3 0 0 0, subset_convexHull ℝ _ (by simp)⟩
  have hL2 : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 →
      (π '' exposedFace (P + P) (π.adjoint w)) ⊆ frontier (π '' (P + P)) := by
    intro w hw
    rw [image_exposedFace_adjoint_eq (P + P) π w]
    exact exposedFace_subset_frontier hw
  obtain ⟨V₀, sFinal, hV₀ne, _, _, _, hemp, heq, _, hcalls⟩ :=
    computeProjectedPolytope_end_to_end b hP hPne π (vec2 1 0)
  exact ⟨hL2, V₀, sFinal, hV₀ne, hemp, heq, hcalls⟩

/-- **Non-vacuity witness for `numFacets_le_mul_triangSize` and `volume_approx_guarantee`**:
triangulates `unitSquare` into two `2`-simplices (`T.card = 2`), verifying
`numFacets unitSquare ≤ 3 * 2` and the inner/outer volume approximation guarantee on a concrete
measure with `0 < μ.real unitSquare`. -/
theorem witness_triangulation_and_volume_approx :
    numFacets unitSquare ≤ 6 ∧
    ∃ (_ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (vtx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (W : Finset (EuclideanSpace ℝ (Fin 2))),
      IsVertexOracle unitSquare vtx ∧ Q ⊆ unitSquare ∧
      μ (outerApprox vtx W) ≠ ⊤ ∧ 0 < μ.real unitSquare ∧
      (1 / 2 : ℝ) ≤ μ.real Q / μ.real unitSquare ∧ μ.real Q / μ.real unitSquare ≤ 1 := by
  have hind1 : AffineIndependent ℝ ![vec2 0 0, vec2 1 0, vec2 1 1] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vsub_eq_sub,
      PiLp.sub_apply, vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc0 hc1
    have h1 : g ⟨1, by decide⟩ = 0 := by linarith
    have h2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
  have hind2 : AffineIndependent ℝ ![vec2 0 0, vec2 0 1, vec2 1 1] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vsub_eq_sub,
      PiLp.sub_apply, vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc0 hc1
    have h1 : g ⟨1, by decide⟩ = 0 := by linarith
    have h2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
  let σ₁ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![vec2 0 0, vec2 1 0, vec2 1 1], hind1⟩
  let σ₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![vec2 0 0, vec2 0 1, vec2 1 1], hind2⟩
  let _ := Classical.decEq (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
  let T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) := {σ₁, σ₂}
  have hcov : unitSquare = ⋃ σ ∈ T, convexHull ℝ (Set.range σ.points) := by
    ext p
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion]
    constructor
    · intro hp
      rcases (mem_unitSquare_iff p).1 hp with ⟨hx0, hx1, hy0, hy1⟩
      by_cases hle : p.ofLp 1 ≤ p.ofLp 0
      · refine ⟨σ₁, Or.inl rfl, ?_⟩
        set x := p.ofLp 0
        set y := p.ofLp 1
        have hconv := convex_convexHull ℝ (Set.range σ₁.points)
        have hv0 : vec2 0 0 ∈ convexHull ℝ (Set.range σ₁.points) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        have hv1 : vec2 1 0 ∈ convexHull ℝ (Set.range σ₁.points) :=
          subset_convexHull ℝ _ ⟨1, rfl⟩
        have hv2 : vec2 1 1 ∈ convexHull ℝ (Set.range σ₁.points) :=
          subset_convexHull ℝ _ ⟨2, rfl⟩
        have hp_eq : (1 - x) • vec2 0 0 + (x - y) • vec2 1 0 + y • vec2 1 1 = p := by
          apply vec2_ext <;> simp [vec2, x, y]
        rw [← hp_eq]
        by_cases hx : x = 0
        · have hy : y = 0 := by linarith
          have h0eq : (1 - x) • vec2 0 0 + (x - y) • vec2 1 0 + y • vec2 1 1 = vec2 0 0 := by
            simp [hx, hy]
          rw [h0eq]; exact hv0
        · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
          have hmid : ((x - y) / x) • vec2 1 0 + (y / x) • vec2 1 1 ∈
              convexHull ℝ (Set.range σ₁.points) :=
            hconv hv1 hv2 (div_nonneg (by linarith) hx_pos.le) (div_nonneg hy0 hx_pos.le)
              (by field_simp [hx_pos.ne']; ring)
          have hstep := hconv hv0 hmid (by linarith : 0 ≤ 1 - x) hx0 (by ring)
          have heq : (1 - x) • vec2 0 0 + x • (((x - y) / x) • vec2 1 0 + (y / x) • vec2 1 1) =
              (1 - x) • vec2 0 0 + (x - y) • vec2 1 0 + y • vec2 1 1 := by
            apply vec2_ext
            · simp [vec2]; field_simp [hx_pos.ne']; ring
            · simp [vec2]; field_simp [hx_pos.ne']
          rwa [← heq]
      · refine ⟨σ₂, Or.inr rfl, ?_⟩
        set x := p.ofLp 0
        set y := p.ofLp 1
        have hxy : x ≤ y := by linarith
        have hconv := convex_convexHull ℝ (Set.range σ₂.points)
        have hv0 : vec2 0 0 ∈ convexHull ℝ (Set.range σ₂.points) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        have hv1 : vec2 0 1 ∈ convexHull ℝ (Set.range σ₂.points) :=
          subset_convexHull ℝ _ ⟨1, rfl⟩
        have hv2 : vec2 1 1 ∈ convexHull ℝ (Set.range σ₂.points) :=
          subset_convexHull ℝ _ ⟨2, rfl⟩
        have hp_eq : (1 - y) • vec2 0 0 + (y - x) • vec2 0 1 + x • vec2 1 1 = p := by
          apply vec2_ext <;> simp [vec2, x, y]
        rw [← hp_eq]
        by_cases hy : y = 0
        · have hx : x = 0 := by linarith
          have h0eq : (1 - y) • vec2 0 0 + (y - x) • vec2 0 1 + x • vec2 1 1 = vec2 0 0 := by
            simp [hx, hy]
          rw [h0eq]; exact hv0
        · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
          have hmid : ((y - x) / y) • vec2 0 1 + (x / y) • vec2 1 1 ∈
              convexHull ℝ (Set.range σ₂.points) :=
            hconv hv1 hv2 (div_nonneg (by linarith) hy_pos.le) (div_nonneg hx0 hy_pos.le)
              (by field_simp [hy_pos.ne']; ring)
          have hstep := hconv hv0 hmid (by linarith : 0 ≤ 1 - y) hy0 (by ring)
          have heq : (1 - y) • vec2 0 0 + y • (((y - x) / y) • vec2 0 1 + (x / y) • vec2 1 1) =
              (1 - y) • vec2 0 0 + (y - x) • vec2 0 1 + x • vec2 1 1 := by
            apply vec2_ext
            · simp [vec2]; field_simp [hy_pos.ne']
            · simp [vec2]; field_simp [hy_pos.ne']; ring
          rwa [← heq]
    · rintro ⟨σ, rfl | rfl, hp⟩
      · refine convexHull_min ?_ isPolytope_unitSquare.convex hp
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> exact (mem_unitSquare_iff _).2 (by simp [σ₁, vec2])
      · refine convexHull_min ?_ isPolytope_unitSquare.convex hp
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> exact (mem_unitSquare_iff _).2 (by simp [σ₂, vec2])
  have hFbound : numFacets unitSquare ≤ 6 := by
    have h := numFacets_le_mul_triangSize isPolytope_unitSquare polytopeDim_unitSquare T hcov
    have hTle : T.card ≤ 2 := Finset.card_le_two
    omega
  let mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := ⊤
  let μ : @Measure (EuclideanSpace ℝ (Fin 2)) mE :=
    @Measure.dirac _ mE (vec2 0 0) + @Measure.dirac _ mE (vec2 1 1)
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {vec2 0 0}
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let vtx := lexMaxVertex b unitSquare
  have horacle : IsVertexOracle unitSquare vtx :=
    isVertexOracle_lexMaxVertex b isPolytope_unitSquare
      ⟨vec2 0 0, (mem_unitSquare_iff _).2 (by simp [vec2])⟩
  have hQsub : Q ⊆ unitSquare := by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact (mem_unitSquare_iff _).2 (by simp [vec2])
  have hfin : μ (outerApprox vtx ∅) ≠ ⊤ := by
    have htot : μ Set.univ = 2 := by
      simp only [μ, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply]
      norm_num
    exact ne_top_of_le_ne_top (by rw [htot]; exact ENNReal.ofNat_ne_top)
      (measure_mono (Set.subset_univ _))
  have hμK : μ.real unitSquare = 2 := by
    have h00 : vec2 0 0 ∈ unitSquare := (mem_unitSquare_iff _).2 (by simp [vec2])
    have h11 : vec2 1 1 ∈ unitSquare := (mem_unitSquare_iff _).2 (by simp [vec2])
    have hmeas : @MeasurableSet _ mE unitSquare := trivial
    simp only [Measure.real, μ, add_apply,
      Measure.dirac_apply' _ hmeas, Set.indicator_of_mem h00, Set.indicator_of_mem h11,
      Pi.one_apply]
    norm_num
  have hμQ : μ.real Q = 1 := by
    have h00 : vec2 0 0 ∈ Q := Set.mem_singleton _
    have h11 : vec2 1 1 ∉ Q := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (Set.mem_singleton_iff.1 h)
      simp [vec2] at this
    have hmeas : @MeasurableSet _ mE Q := trivial
    simp only [Measure.real, μ, add_apply,
      Measure.dirac_apply' _ hmeas, Set.indicator_of_mem h00, Set.indicator_of_notMem h11,
      Pi.one_apply]
    norm_num
  have hμO : μ.real (outerApprox vtx ∅) = 2 := by
    have h00 : vec2 0 0 ∈ outerApprox vtx ∅ := subset_outerApprox horacle ∅
      ((mem_unitSquare_iff _).2 (by simp [vec2]))
    have h11 : vec2 1 1 ∈ outerApprox vtx ∅ := subset_outerApprox horacle ∅
      ((mem_unitSquare_iff _).2 (by simp [vec2]))
    have hmeas : @MeasurableSet _ mE (outerApprox vtx ∅) := trivial
    simp only [Measure.real, μ, add_apply,
      Measure.dirac_apply' _ hmeas, Set.indicator_of_mem h00, Set.indicator_of_mem h11,
      Pi.one_apply]
    norm_num
  have hpos : 0 < μ.real unitSquare := by linarith
  have hguar := @volume_approx_guarantee (EuclideanSpace ℝ (Fin 2)) _ _ mE μ unitSquare Q vtx
    horacle ∅ hQsub hfin hpos (1 / 2) (by rw [hμQ, hμO])
  exact ⟨hFbound, mE, μ, Q, vtx, ∅, horacle, hQsub, hfin, hpos, hguar.1, hguar.2⟩

/-- **Non-vacuity witness for `PolylogOutputInput` (`Complexity.lean`)**: concrete instance in
the polylogarithmic large-output regime of Theorem 1 (`Õ`). -/
theorem witness_polylogOutputInput : Nonempty (PolylogOutputInput 10 1) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log ((1000 * 1000 ^ 2 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbig : (3 : ℝ) ≤ ((1000 * 1000 ^ 2 : ℕ) : ℝ) := by norm_num
    linarith
  exact ⟨{
    m := 2
    numVerts := 1000
    numFacets := 100
    sPi := 1000
    oracleCalls := 1100
    n := 2
    cardA := 5
    sA := 2
    hcalls := by omega
    hn := by omega
    hA := by omega
    hsA := by omega
    hfacets := by omega
    hn_le := by omega
    hm_le := by omega
    hsA_le_sPi := by omega
    hsA_sq_le := by omega
    hscale := by omega
    hpolylog := by
      simp only [pow_one]
      norm_num at hlog_ge ⊢
      linarith
  }⟩

/-- **Non-vacuity witness for Cayley block-determinant reduction (`HashedDeterminants.lean`)**:
concrete `4 × 4` Cayley matrix over `ℤ` (`n = 2`) with nonzero determinant `-2`, witnessing
`HasCayleyBottomRows`, all bottom rows containing a `1`, and `cayleyMinor_block_reduction`. -/
theorem witness_cayleyMinor_block_reduction :
    let M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      !![1, 2, 0, 3;
         0, 1, 1, 2;
         1, 0, 0, 1;
         0, 1, 0, 0]
    HasCayleyBottomRows M ∧
    (∀ i : Fin 2, ∃ j : Fin (2 * 2), M (finTwoMulEquiv 2 (Sum.inr i)) j = 1) ∧
    M.det ≠ 0 ∧
    ∃ (σ : Equiv.Perm (Fin (2 * 2))) (A B D : Matrix (Fin 2) (Fin 2) ℤ),
      M.det = (Equiv.Perm.sign σ : ℤ) * (B - A * D).det := by
  intro M
  have hcayley : HasCayleyBottomRows M := hasCayleyBottomRows_mk fun j ↦ by
    fin_cases j
    · right; refine ⟨0, fun i ↦ ?_⟩; fin_cases i <;> decide
    · right; refine ⟨1, fun i ↦ ?_⟩; fin_cases i <;> decide
    · left; intro i; fin_cases i <;> decide
    · right; refine ⟨0, fun i ↦ ?_⟩; fin_cases i <;> decide
  have hones : ∀ i : Fin 2, ∃ j : Fin (2 * 2), M (finTwoMulEquiv 2 (Sum.inr i)) j = 1 := by
    intro i
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hdet : M.det ≠ 0 := by
    have hval : M.det = -2 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, M, Matrix.of_apply]
      decide
    rw [hval]
    norm_num
  obtain ⟨σ, A, B, D, _, _, hred, _⟩ := cayleyMinor_block_reduction M hcayley hones
  exact ⟨hcayley, hones, hdet, σ, A, B, D, hred⟩

end SharpnessAndNonVacuityWitnesses

end Papers.arxiv_1108_5985
