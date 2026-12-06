module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "On the Expected
   Complexity of Random Convex Hulls", arXiv:1111.5340, https://arxiv.org/abs/1111.5340.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_5340.PolarSectors

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Quadrant Hull, Maxima, and Convex Hull in a Hypercube (Section 4)

This module formalizes Section 4 of Har-Peled (`arXiv:1111.5340v1`):

* Exact topological characterization of `quadrantHull`, its interior (`¬ IsQscExposedPoint`), its
  frontier, and closedness of its graph.
* **Theorem 4.5** (`theorem_main`, `main.tex:1404-1411`): for any axis-parallel unit hypercube
  `C = unitHypercube a` in `ℝᵈ` (`d ≥ 1`), the expected number of sample points on the boundary of
  `𝒬_{sc}-co(S)` for `n` i.i.d. uniform points in `C` is `O_d((log n + 1)^{d - 1})`.
* **Remark 4.6** (`theorem_expected_maxima_hypercube`,
  `theorem_expected_convexHull_vertices_hypercube`, `main.tex:1511-1528`): both the maxima set
  and the convex-hull vertices of `S` lie in `S ∩ frontier (quadrantHull S)`, yielding
  `O_d((log n + 1)^{d - 1})` bounds for the expected number of maxima and convex-hull vertices in
  a unit hypercube.

## Main results

* `isClosed_quadrantHull`, `mem_interior_quadrantHull_iff`, `quadrantHull_subset_convexHull`.
* `maximaSet_subset_frontier_quadrantHull`, `convexHullVertices_subset_frontier_quadrantHull`.
* `theorem_main`: Theorem 4.5 (`main.tex:1404-1411`).
* `theorem_expected_maxima_hypercube`, `theorem_expected_convexHull_vertices_hypercube`:
  Remark 4.6 (`main.tex:1511-1528`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Basic topology and geometry of `quadrantHull` -/

/-- Every translated open orthant is open. -/
theorem isOpen_translatedOrthant {d : ℕ} (s : Fin d → Bool) (a : EuclideanSpace ℝ (Fin d)) :
    IsOpen (translatedOrthant s a) := by
  have heq : translatedOrthant s a =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | if s i then a i < x i else x i < a i} := by
    ext x; simp [mem_translatedOrthant_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases hs : s i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const
  · simp only [↓reduceIte]
    exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- `quadrantHull A` is closed. -/
theorem isClosed_quadrantHull {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (quadrantHull A) := by
  have heq : (quadrantHull A)ᶜ =
      ⋃ (a : EuclideanSpace ℝ (Fin d)), ⋃ (s : Fin d → Bool),
        ⋃ (_ : translatedOrthant s a ∩ A = ∅), translatedOrthant s a := by
    ext x
    simp only [mem_compl_iff, mem_quadrantHull_iff, mem_iUnion, Set.nonempty_iff_ne_empty]
    push Not
    constructor
    · rintro ⟨a, s, hxa, hemp⟩; exact ⟨a, s, hemp, hxa⟩
    · rintro ⟨a, s, hemp, hxa⟩; exact ⟨a, s, hxa, hemp⟩
  rw [← isOpen_compl_iff, heq]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦
    isOpen_translatedOrthant s a

/-- `A` is contained in `quadrantHull A`. -/
theorem subset_quadrantHull {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    A ⊆ quadrantHull A := fun x hx ↦
  mem_quadrantHull_iff.mpr fun _ _ hxa ↦ ⟨x, hxa, hx⟩

/-- Monotonicity of `quadrantHull`. -/
theorem quadrantHull_mono {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    quadrantHull A ⊆ quadrantHull B := fun _ hx ↦
  mem_quadrantHull_iff.mpr fun a s hxa ↦
    let ⟨y, hyq, hyA⟩ := mem_quadrantHull_iff.mp hx a s hxa
    ⟨y, hyq, hAB hyA⟩

/-- Nested monotonicity of translated open orthants: if `x ∈ translatedOrthant s a`, then
`translatedOrthant s x ⊆ translatedOrthant s a`. -/
private theorem translatedOrthant_subset_of_mem {d : ℕ} {s : Fin d → Bool}
    {a x : EuclideanSpace ℝ (Fin d)} (hxa : x ∈ translatedOrthant s a) :
    translatedOrthant s x ⊆ translatedOrthant s a := by
  intro y hy
  rw [mem_translatedOrthant_iff] at hxa hy ⊢
  intro i
  have h1 := hxa i
  have h2 := hy i
  cases hs : s i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> linarith

/-- Exact characterization of the interior of `quadrantHull S`: a point `x` lies in
`interior (quadrantHull S)` iff it is not `𝒬_{sc}`-exposed relative to `S`. -/
theorem mem_interior_quadrantHull_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (quadrantHull S) ↔ ¬ IsQscExposedPoint S x := by
  constructor
  · intro hx hExp
    obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hExp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    let z : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ x i + if s i then δ else -δ)
    have hz_ball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖z - x‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin d, ‖(z - x) i‖ ^ 2 = δ ^ 2 := fun i ↦ by
          have : (z - x) i = if s i then δ else -δ := by
            simp [z, PiLp.sub_apply]
          rw [this]; cases s i <;> simp
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : (d : ℝ) * δ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
          exact mul_le_mul_of_nonneg_right hd (sq_nonneg δ)
        have h2 : ((d : ℝ) + 1) ^ 2 * δ ^ 2 = ε ^ 2 / 4 := by
          dsimp only [δ]; field_simp [(show (0 : ℝ) < (d : ℝ) + 1 by positivity).ne']; ring
        nlinarith
      nlinarith [norm_nonneg (z - x)]
    have hzQ : z ∈ quadrantHull S := hball hz_ball
    have hzx : z ∈ translatedOrthant s x := mem_translatedOrthant_iff.mpr fun i ↦ by
      cases hsi : s i <;> simp [z, hsi, hδ_pos]
    obtain ⟨y, hyq, hyS⟩ := mem_quadrantHull_iff.mp hzQ x s hzx
    exact Set.eq_empty_iff_forall_notMem.mp hs y ⟨hyq, hyS⟩
  · intro hnot
    simp only [isQscExposedPoint_iff, not_exists, ← Set.nonempty_iff_ne_empty] at hnot
    by_cases hd0 : d = 0
    · subst hd0
      have hall : quadrantHull S = Set.univ := by
        ext z; simp only [mem_univ, iff_true, mem_quadrantHull_iff]
        intro a s _
        obtain ⟨y, _, hyS⟩ := hnot s
        exact ⟨y, mem_translatedOrthant_iff.mpr fun i ↦ Fin.elim0 i, hyS⟩
      rw [hall, interior_univ]; trivial
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      choose y hy using hnot
      let Sfin : Finset ((Fin d → Bool) × Fin d) := Finset.univ
      have hSne : Sfin.Nonempty := ⟨⟨fun _ ↦ true, ⟨0, hd_pos⟩⟩, Finset.mem_univ _⟩
      let δ : ℝ := Sfin.inf' hSne (fun p ↦ |y p.1 p.2 - x p.2|)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro ⟨s, i⟩ _
        have hi := mem_translatedOrthant_iff.mp (hy s).1 i
        cases hsi : s i
        · simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hi
          exact abs_pos.mpr (sub_ne_zero.mpr hi.ne)
        · simp only [hsi, ↓reduceIte] at hi
          exact abs_pos.mpr (sub_ne_zero.mpr hi.ne')
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [mem_quadrantHull_iff]
      intro a s hza
      refine ⟨y s, translatedOrthant_subset_of_mem hza (mem_translatedOrthant_iff.mpr fun i ↦ ?_),
        (hy s).2⟩
      have hcoord : |z i - x i| < δ := by
        have h1 : |z i - x i| ≤ ‖z - x‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - x) i
        exact lt_of_le_of_lt h1 hz
      have hle_y : δ ≤ |y s i - x i| :=
        Finset.inf'_le (f := fun p : (Fin d → Bool) × Fin d ↦ |y p.1 p.2 - x p.2|)
          (Finset.mem_univ (s, i))
      have hi := mem_translatedOrthant_iff.mp (hy s).1 i
      cases hsi : s i
      · simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        rw [abs_of_neg (sub_neg.mpr hi)] at hle_y
        have hzx : -δ < z i - x i := (abs_lt.mp hcoord).1
        linarith
      · simp only [hsi, ↓reduceIte] at hi ⊢
        rw [abs_of_pos (sub_pos.mpr hi)] at hle_y
        have hzx : z i - x i < δ := (abs_lt.mp hcoord).2
        linarith

/-- Characterization of points of `S` lying on `frontier (quadrantHull S)`. -/
theorem mem_inter_frontier_quadrantHull_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ S ∩ frontier (quadrantHull S) ↔ x ∈ S ∧ IsQscExposedPoint S x := by
  rw [mem_inter_iff, frontier, (isClosed_quadrantHull S).closure_eq, Set.mem_sdiff,
    mem_interior_quadrantHull_iff, not_not]
  exact ⟨fun ⟨hxS, _, hexp⟩ ↦ ⟨hxS, hexp⟩, fun ⟨hxS, hexp⟩ ↦ ⟨hxS, subset_quadrantHull S hxS, hexp⟩⟩

/-- For any finite point set `S = Set.range η`, `frontier (quadrantHull S)` is contained in the
finite union of coordinate hyperplanes passing through points of `S`. -/
theorem frontier_quadrantHull_range_subset_hyperplanes {d k : ℕ}
    (η : Fin k → EuclideanSpace ℝ (Fin d)) :
    frontier (quadrantHull (Set.range η)) ⊆
      ⋃ j : Fin k, ⋃ r : Fin d, {x : EuclideanSpace ℝ (Fin d) | x r = η j r} := by
  intro x hx
  rw [frontier, (isClosed_quadrantHull _).closure_eq, Set.mem_sdiff,
    mem_interior_quadrantHull_iff, not_not] at hx
  obtain ⟨hxQ, hexp⟩ := hx
  obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hexp
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
  by_cases hkd : k = 0 ∨ d = 0
  · rcases hkd with rfl | rfl
    · have hemp : Set.range η = ∅ := Set.range_eq_empty _
      have ha : x ∈ translatedOrthant s (x -
          WithLp.toLp 2 (fun i : Fin d ↦ if s i then 1 else -1)) :=
        mem_translatedOrthant_iff.mpr fun i ↦ by
          cases hsi : s i <;> simp [hsi, PiLp.sub_apply]
      obtain ⟨_, _, hy⟩ := mem_quadrantHull_iff.mp hxQ _ s ha
      rw [hemp] at hy; exact hy
    · -- For `d = 0`, `translatedOrthant s x = Set.univ`; `hs` forces `Set.range η = ∅`,
      -- contradicting `x ∈ quadrantHull (Set.range η)`.
      have hxa : x ∈ translatedOrthant s x := mem_translatedOrthant_iff.mpr fun i ↦ Fin.elim0 i
      obtain ⟨y, hyq, hyS⟩ := mem_quadrantHull_iff.mp hxQ x s hxa
      exact Set.eq_empty_iff_forall_notMem.mp hs y ⟨hyq, hyS⟩
  · push Not at hkd
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hkd.1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hkd.2
    let Sfin : Finset (Fin k × Fin d) := Finset.univ
    have hSne : Sfin.Nonempty := ⟨⟨⟨0, hk_pos⟩, ⟨0, hd_pos⟩⟩, Finset.mem_univ _⟩
    let δ : ℝ := Sfin.inf' hSne (fun p ↦ |x p.2 - η p.1 p.2|) / 2
    have hδ_pos : 0 < δ := by
      refine div_pos ?_ two_pos
      rw [Finset.lt_inf'_iff]
      intro ⟨j, r⟩ _
      exact abs_pos.mpr (sub_ne_zero.mpr (hnot j r))
    let a : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun r : Fin d ↦ x r - if s r then δ else -δ)
    have hxa : x ∈ translatedOrthant s a := mem_translatedOrthant_iff.mpr fun r ↦ by
      cases hsr : s r <;> simp [a, hsr, hδ_pos]
    obtain ⟨y, hyq, j, rfl⟩ := mem_quadrantHull_iff.mp hxQ a s hxa
    have hnot_x : η j ∉ translatedOrthant s x := fun hm ↦
      Set.eq_empty_iff_forall_notMem.mp hs (η j) ⟨hm, ⟨j, rfl⟩⟩
    simp only [mem_translatedOrthant_iff, not_forall] at hnot_x
    obtain ⟨r, hr⟩ := hnot_x
    have hle_δ : 2 * δ ≤ |x r - η j r| := by
      have h1 : Sfin.inf' hSne (fun p ↦ |x p.2 - η p.1 p.2|) ≤ |x r - η j r| :=
        Finset.inf'_le (f := fun p : Fin k × Fin d ↦ |x p.2 - η p.1 p.2|) (Finset.mem_univ (j, r))
      dsimp only [δ]; linarith
    have hyr := mem_translatedOrthant_iff.mp hyq r
    cases hsr : s r
    · simp only [hsr, Bool.false_eq_true, ↓reduceIte, not_lt] at hr hyr
      have habs : |x r - η j r| = η j r - x r := by rw [abs_of_nonpos (sub_nonpos.mpr hr)]; ring
      have ha_r : a r = x r + δ := by simp [a, hsr]
      rw [ha_r] at hyr; linarith
    · simp only [hsr, ↓reduceIte, not_lt] at hr hyr
      have habs : |x r - η j r| = x r - η j r := abs_of_nonneg (sub_nonneg.mpr hr)
      have ha_r : a r = x r - δ := by simp [a, hsr]
      rw [ha_r] at hyr; linarith

/-- The graph `{(η, x) | x ∈ quadrantHull (Set.range η)}` is closed. -/
theorem isClosed_graph_quadrantHull (d k : ℕ) :
    IsClosed {p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ quadrantHull (Set.range p.1)} := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  rintro ⟨η, x⟩ hnot
  simp only [mem_compl_iff, mem_ofPred_eq, mem_quadrantHull_iff, not_forall,
    Set.not_nonempty_iff_eq_empty] at hnot
  obtain ⟨a, s, hxa, hemp⟩ := hnot
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun ⟨η', x'⟩ _ ↦ ?_⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_quadrantHull_iff, not_forall,
      Set.not_nonempty_iff_eq_empty]
    refine ⟨a, s, mem_translatedOrthant_iff.mpr fun i ↦ Fin.elim0 i, ?_⟩
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨j, _⟩
    exact Set.eq_empty_iff_forall_notMem.mp hemp (η j)
      ⟨mem_translatedOrthant_iff.mpr fun i ↦ Fin.elim0 i, ⟨j, rfl⟩⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let a' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r : Fin d ↦ (a r + x r) / 2)
    have hSne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hSne (fun r : Fin d ↦ |x r - a r| / 2)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro r _
      have hr := mem_translatedOrthant_iff.mp hxa r
      cases hsr : s r <;> simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hr
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hr.ne)) two_pos
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hr.ne')) two_pos
    refine ⟨δ, hδ_pos, fun ⟨η', x'⟩ hdist ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
    simp only [mem_compl_iff, mem_ofPred_eq, mem_quadrantHull_iff, not_forall,
      Set.not_nonempty_iff_eq_empty]
    refine ⟨a', s, ?_, ?_⟩
    · rw [mem_translatedOrthant_iff]
      intro r
      have hcoord : |x' r - x r| < δ := by
        have h1 : |x' r - x r| ≤ ‖x' - x‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x' - x) r
        have h2 : ‖x' - x‖ < δ := by have h := hdist.2; rwa [dist_eq_norm] at h
        exact lt_of_le_of_lt h1 h2
      have hδr : δ ≤ |x r - a r| / 2 :=
        Finset.inf'_le (f := fun r : Fin d ↦ |x r - a r| / 2) (Finset.mem_univ r)
      have hr := mem_translatedOrthant_iff.mp hxa r
      cases hsr : s r <;> simp only [hsr, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      · rw [abs_of_neg (sub_neg.mpr hr)] at hδr
        have hlt := (abs_lt.mp hcoord).2
        have ha'_r : a' r = (a r + x r) / 2 := by simp [a']
        rw [ha'_r]; linarith
      · rw [abs_of_pos (sub_pos.mpr hr)] at hδr
        have hlt := (abs_lt.mp hcoord).1
        have ha'_r : a' r = (a r + x r) / 2 := by simp [a']
        rw [ha'_r]; linarith
    · ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hyq ⟨j, rfl⟩
      have hnot_j : η j ∉ translatedOrthant s a := fun hm ↦
        Set.eq_empty_iff_forall_notMem.mp hemp (η j) ⟨hm, ⟨j, rfl⟩⟩
      simp only [mem_translatedOrthant_iff, not_forall] at hnot_j
      obtain ⟨r, hr⟩ := hnot_j
      have hcoord : |η' j r - η j r| < δ := by
        have h1 : |η' j r - η j r| ≤ ‖η' j - η j‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (η' j - η j) r
        have h2 : dist (η' j) (η j) ≤ dist η' η := dist_le_pi_dist η' η j
        exact lt_of_le_of_lt (h1.trans (by rwa [dist_eq_norm] at h2)) hdist.1
      have hδr : δ ≤ |x r - a r| / 2 :=
        Finset.inf'_le (f := fun r : Fin d ↦ |x r - a r| / 2) (Finset.mem_univ r)
      have hxr := mem_translatedOrthant_iff.mp hxa r
      have hyr := mem_translatedOrthant_iff.mp hyq r
      cases hsr : s r <;> simp only [hsr, Bool.false_eq_true, ↓reduceIte, not_lt] at hr hxr hyr
      · rw [abs_of_neg (sub_neg.mpr hxr)] at hδr
        have hlt := (abs_lt.mp hcoord).1
        have ha'_r : a' r = (a r + x r) / 2 := by simp [a']
        rw [ha'_r] at hyr; linarith
      · rw [abs_of_pos (sub_pos.mpr hxr)] at hδr
        have hlt := (abs_lt.mp hcoord).2
        have ha'_r : a' r = (a r + x r) / 2 := by simp [a']
        rw [ha'_r] at hyr; linarith

/-- Every closed box contains the `quadrantHull` of any of its subsets. -/
theorem quadrantHull_subset_unitHypercube {d : ℕ} {a : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ unitHypercube a) :
    quadrantHull S ⊆ unitHypercube a := by
  intro x hx
  rw [mem_unitHypercube_iff]
  intro i
  constructor
  · by_contra hlt
    push Not at hlt
    let s : Fin d → Bool := fun j ↦ decide (j ≠ i)
    let p : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if j = i then a i else x j - 1)
    have hxp : x ∈ translatedOrthant s p := mem_translatedOrthant_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [s, p, hlt]
      · simp [s, p, hji]
    obtain ⟨y, hyq, hyS⟩ := mem_quadrantHull_iff.mp hx p s hxp
    have hyi := mem_translatedOrthant_iff.mp hyq i
    simp only [s, p, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hyi
    linarith [(mem_unitHypercube_iff.mp (hS hyS) i).1]
  · by_contra hlt
    push Not at hlt
    let s : Fin d → Bool := fun _ ↦ true
    let p : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if j = i then a i + 1 else x j - 1)
    have hxp : x ∈ translatedOrthant s p := mem_translatedOrthant_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [s, p, hlt]
      · simp [s, p, hji]
    obtain ⟨y, hyq, hyS⟩ := mem_quadrantHull_iff.mp hx p s hxp
    have hyi := mem_translatedOrthant_iff.mp hyq i
    simp only [s, p, ↓reduceIte] at hyi
    linarith [(mem_unitHypercube_iff.mp (hS hyS) i).2]

/-- For any finite set `S ⊆ ℝᵈ`, `quadrantHull S ⊆ convexHull ℝ S`. -/
theorem quadrantHull_subset_convexHull {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S.Finite) :
    quadrantHull S ⊆ convexHull ℝ S := by
  intro x hxQ
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ S) := by
    let sFin : Finset (EuclideanSpace ℝ (Fin d)) := hS.toFinset
    let ω : Fin sFin.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (sFin.equivFin.symm i).1
    have hrange : Set.range ω = S := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact hS.mem_toFinset.mp (sFin.equivFin.symm i).2
      · intro hy
        exact ⟨sFin.equivFin ⟨y, hS.mem_toFinset.mpr hy⟩, by simp [ω]⟩
    rw [← hrange]
    exact (isClosed_graph_convexHull d sFin.card).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    hclosed hnot
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
  have hfw : ∀ y, f y = inner ℝ w y := fun y ↦ by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
      (y := f) (x := y)
    simp [w]
  let s : Fin d → Bool := fun i ↦ decide (0 ≤ w i)
  have hgap : 0 < f x - u := sub_pos.mpr hfx
  -- Choose `δ > 0` small enough that shifting `x` by `δ` in the `-s` direction keeps `f > u`
  let Wsum : ℝ := ∑ i : Fin d, |w i|
  let δ : ℝ := (f x - u) / (2 * (Wsum + 1))
  have hδ_pos : 0 < δ := by positivity
  let a : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ x i - if s i then δ else -δ)
  have hxa : x ∈ translatedOrthant s a := mem_translatedOrthant_iff.mpr fun i ↦ by
    cases hsi : s i <;> simp [a, hsi, hδ_pos]
  obtain ⟨y, hyq, hyS⟩ := mem_quadrantHull_iff.mp hxQ a s hxa
  have hfy_lt : f y < u := hfu y (subset_convexHull ℝ S hyS)
  have hfy_ge : f x - δ * Wsum ≤ f y := by
    rw [hfw y, hfw x, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
    have hterm : ∀ i : Fin d, w i * x i - δ * |w i| ≤ w i * y i := by
      intro i
      have hyi := mem_translatedOrthant_iff.mp hyq i
      by_cases hwi : 0 ≤ w i
      · have hsi : s i = true := decide_eq_true hwi
        simp only [hsi, ↓reduceIte] at hyi
        have ha_i : a i = x i - δ := by simp [a, hsi]
        rw [ha_i] at hyi
        rw [abs_of_nonneg hwi]; nlinarith
      · push Not at hwi
        have hsi : s i = false := decide_eq_false (not_le.mpr hwi)
        simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hyi
        have ha_i : a i = x i + δ := by simp [a, hsi]
        rw [ha_i] at hyi
        rw [abs_of_neg hwi]; nlinarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have h1 : ∑ i : Fin d, w i * x i = ∑ i : Fin d, x i * (star w.ofLp) i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have h2 : ∑ i : Fin d, w i * y i = ∑ i : Fin d, y i * (star w.ofLp) i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    dsimp only [Wsum]; linarith
  have hδW : δ * Wsum ≤ (f x - u) / 2 := by
    dsimp only [δ]
    have h1 : Wsum ≤ Wsum + 1 := by linarith
    have hden : 0 < 2 * (Wsum + 1) := by positivity
    calc (f x - u) / (2 * (Wsum + 1)) * Wsum
        ≤ (f x - u) / (2 * (Wsum + 1)) * (Wsum + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (f x - u) / 2 := by field_simp [(show (0 : ℝ) < Wsum + 1 by positivity).ne']
  linarith

/-- Every maximum of `S ⊆ ℝᵈ` (`d ≥ 1`) lies in `S ∩ frontier (quadrantHull S)`
(Remark 4.6, `main.tex:1512-1515`). -/
theorem maximaSet_subset_frontier_quadrantHull {d : ℕ} (hd : 1 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    maximaSet S ⊆ S ∩ frontier (quadrantHull S) := by
  intro p hp
  rw [mem_maximaSet_iff, isMaximum_iff] at hp
  rw [mem_inter_frontier_quadrantHull_iff]
  refine ⟨hp.1, isQscExposedPoint_iff.mpr ⟨fun _ ↦ true, ?_⟩⟩
  ext q; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hq hqS
  have hne : q ≠ p := by
    intro heq; subst heq
    have hlt := mem_translatedOrthant_iff.mp hq ⟨0, hd⟩
    simp at hlt
  exact hp.2 q hqS hne fun i ↦ by
    have hlt := mem_translatedOrthant_iff.mp hq i; simp only [↓reduceIte] at hlt; exact hlt.le

/-- Every convex-hull vertex of a finite set `S ⊆ ℝᵈ` (`d ≥ 1`) lies in
`S ∩ frontier (quadrantHull S)` (Remark 4.6, `main.tex:1522-1524`). -/
theorem convexHullVertices_subset_frontier_quadrantHull {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) :
    convexHullVertices S ⊆ S ∩ frontier (quadrantHull S) := by
  intro p hp
  have hpS : p ∈ S := by
    rw [convexHullVertices_eq] at hp; exact extremePoints_convexHull_subset hp
  rw [mem_inter_iff, frontier, (isClosed_quadrantHull S).closure_eq, Set.mem_sdiff]
  refine ⟨hpS, subset_quadrantHull S hpS, fun hp_int ↦ ?_⟩
  have hsub : interior (quadrantHull S) ⊆ interior (convexHull ℝ S) :=
    interior_mono (quadrantHull_subset_convexHull hS)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hsub hp_int))
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have h1 : p + (ε / 2) • e0 ∈ convexHull ℝ S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he0_norm, mul_one]; linarith)
  have h2 : p - (ε / 2) • e0 ∈ convexHull ℝ S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), he0_norm, mul_one]; linarith)
  have hopen : p ∈ openSegment ℝ (p + (ε / 2) • e0) (p - (ε / 2) • e0) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  rw [convexHullVertices_eq, mem_extremePoints] at hp
  have hEq := hp.2 _ h1 _ h2 hopen
  have h0 : (ε / 2) • e0 = 0 := by
    have := congrArg (· - p) hEq.1
    simpa using this
  have := congrArg norm h0
  rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one, norm_zero] at this
  linarith

/-! ### Volume of coordinate boxes and unit hypercubes in `ℝᵈ` -/

/-- Coordinate box `∏ i, [a i, b i]` in `ℝᵈ`. -/
def coordBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (a i) (b i)}

/-- Open coordinate box `∏ i, (a i, b i)` in `ℝᵈ`. -/
def openCoordBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)}

/-- Membership characterization for `coordBox`. -/
theorem mem_coordBox_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordBox a b ↔ ∀ i : Fin d, x i ∈ Icc (a i) (b i) := Iff.rfl

/-- Membership characterization for `openCoordBox`. -/
theorem mem_openCoordBox_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openCoordBox a b ↔ ∀ i : Fin d, x i ∈ Ioo (a i) (b i) := Iff.rfl

/-- `coordBox a b` is closed. -/
theorem isClosed_coordBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (coordBox a b) := by
  have heq : coordBox a b =
    ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Icc (a i) (b i)} := by
    ext x; simp [coordBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `openCoordBox a b` is open. -/
theorem isOpen_openCoordBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openCoordBox a b) := by
  have heq : openCoordBox a b =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Ioo (a i) (b i)} := by
    ext x; simp [openCoordBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- Exact Lebesgue volume of a closed coordinate box. -/
theorem volume_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (coordBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : coordBox a b =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Icc (a i) (b i)) := by
    ext x
    simp only [coordBox, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff,
      MeasurableEquiv.toLp_symm_apply]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι :=
    Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi fun i ↦ Icc (a i) (b i)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc

/-- Exact Lebesgue volume of an open coordinate box. -/
theorem volume_openCoordBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (openCoordBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : openCoordBox a b =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Ioo (a i) (b i)) := by
    ext x; simp [openCoordBox, Set.mem_pi]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι :=
    Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi fun i ↦ Ioo (a i) (b i)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ Real.volume_Ioo

/-- `unitHypercube a` equals `coordBox (fun i ↦ a i) (fun i ↦ a i + 1)`. -/
theorem unitHypercube_eq_coordBox {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    unitHypercube a = coordBox (fun i ↦ a i) (fun i ↦ a i + 1) := by
  ext x; simp [mem_unitHypercube_iff, mem_coordBox_iff]

/-- `unitHypercube a` is closed. -/
theorem isClosed_unitHypercube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    IsClosed (unitHypercube a) := by
  rw [unitHypercube_eq_coordBox]
  exact isClosed_coordBox (fun i ↦ a i) (fun i ↦ a i + 1)

/-- `unitHypercube a` is measurable. -/
theorem measurableSet_unitHypercube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (unitHypercube a) := (isClosed_unitHypercube a).measurableSet

/-- Lebesgue volume of `unitHypercube a` is `1`. -/
theorem volume_unitHypercube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    volume (unitHypercube a) = 1 := by
  have hpre : unitHypercube a =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Icc (a i) (a i + 1)) := by
    ext x
    simp only [mem_unitHypercube_iff, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff,
      MeasurableEquiv.toLp_symm_apply]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι :=
    Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i ↦ Icc (a i) (a i + 1)) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Real Lebesgue volume of `unitHypercube a` is `1`. -/
theorem volume_real_unitHypercube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    volume.real (unitHypercube a) = 1 := by
  rw [Measure.real, volume_unitHypercube, ENNReal.toReal_one]

/-! ### Measurability of `quadrantBoundaryCount` and `maximaSet.ncard` -/

/-- Measurability of `ω ↦ (quadrantBoundaryCount (Set.range ω) : ℝ)`. -/
theorem measurable_quadrantBoundaryCount (d n : ℕ) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (quadrantBoundaryCount (Set.range ω) : ℝ)) := by
  classical
  have hmem_meas : ∀ i : Fin n,
      MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        ω i ∈ frontier (quadrantHull (Set.range ω))} := by
    intro i
    have heq : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        ω i ∈ frontier (quadrantHull (Set.range ω))} =
        ⋃ s : Fin d → Bool, ⋂ j : Fin n,
          {ω : Fin n → EuclideanSpace ℝ (Fin d) | ω j ∉ translatedOrthant s (ω i)} := by
      ext ω
      have hiff := mem_inter_frontier_quadrantHull_iff (S := Set.range ω) (x := ω i)
      simp only [mem_inter_iff, mem_range, exists_apply_eq_apply, true_and] at hiff
      simp only [mem_ofPred_eq, hiff, isQscExposedPoint_iff, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨s, fun j hmem ↦ Set.eq_empty_iff_forall_notMem.mp hs (ω j) ⟨hmem, ⟨j, rfl⟩⟩⟩
      · rintro ⟨s, hs⟩
        refine ⟨s, ?_⟩
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro hy ⟨j, rfl⟩; exact hs j hy
    rw [heq]
    refine MeasurableSet.iUnion fun s ↦ MeasurableSet.iInter fun j ↦ ?_
    have hopen : IsOpen {ω : Fin n →
      EuclideanSpace ℝ (Fin d) | ω j ∈ translatedOrthant s (ω i)} := by
      have hset : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ω j ∈ translatedOrthant s (ω i)} =
          ⋂ r : Fin d, {ω | if s r then ω i r < ω j r else ω j r < ω i r} := by
        ext ω; simp [mem_translatedOrthant_iff]
      rw [hset]
      refine isOpen_iInter_of_finite fun r ↦ ?_
      cases hsr : s r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isOpen_lt ((PiLp.continuous_apply 2 _ r).comp (continuous_apply j))
          ((PiLp.continuous_apply 2 _ r).comp (continuous_apply i))
      · simp only [↓reduceIte]
        exact isOpen_lt ((PiLp.continuous_apply 2 _ r).comp (continuous_apply i))
          ((PiLp.continuous_apply 2 _ r).comp (continuous_apply j))
    exact hopen.isClosed_compl.measurableSet
  have hsum : (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (quadrantBoundaryCount (Set.range ω) : ℝ)) =
      fun ω ↦ ∑ i : Fin n, Set.indicator
        ({ω | ω i ∈ frontier (quadrantHull (Set.range ω))} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i})
        (fun _ ↦ (1 : ℝ)) ω := by
    funext ω
    rw [quadrantBoundaryCount_eq]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      ω i ∈ frontier (quadrantHull (Set.range ω)) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i
    have hcard : (Set.range ω ∩ frontier (quadrantHull (Set.range ω))).ncard = S.card := by
      have himg : Set.range ω ∩ frontier (quadrantHull (Set.range ω)) = (S.image ω : Set _) := by
        ext x
        simp only [mem_inter_iff, mem_range, Finset.coe_image, mem_image, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨⟨i, rfl⟩, hx⟩
          let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ω j = ω i)
          have hTne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let i₀ : Fin n := T.min' hTne
          have hi₀_eq : ω i₀ = ω i := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
          refine ⟨i₀, ⟨by rwa [hi₀_eq], fun j hj heq ↦ ?_⟩, hi₀_eq⟩
          have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi₀_eq⟩
          exact not_lt.mpr (Finset.min'_le T j hjT) hj
        · rintro ⟨i, ⟨hi, _⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      have hinj : Set.InjOn ω (S : Set (Fin n)) := by
        intro i hi j hj heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi hj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (hj.2 i hlt)
        · rfl
        · exact absurd heq.symm (hi.2 j hgt)
      rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : ω i ∈ frontier (quadrantHull (Set.range ω)) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i
    · have hm : ω ∈ {ω | ω i ∈ frontier (quadrantHull (Set.range ω))} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i} :=
        ⟨h.1, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ h.2 j hj⟩
      rw [Set.indicator_of_mem hm]; split_ifs; simp
    · have hm : ω ∉ {ω | ω i ∈ frontier (quadrantHull (Set.range ω))} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i} := fun hm ↦
        h ⟨hm.1, fun j hj ↦ mem_iInter.mp (mem_iInter.mp hm.2 j) hj⟩
      rw [Set.indicator_of_notMem hm]; split_ifs; simp
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
  refine (hmem_meas i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet

/-- Measurability of `ω ↦ ((maximaSet (Set.range ω)).ncard : ℝ)`. -/
theorem measurable_maximaSet_ncard (d n : ℕ) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((maximaSet (Set.range ω)).ncard : ℝ)) := by
  classical
  have hmem_meas : ∀ i : Fin n,
      MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) | ω i ∈ maximaSet (Set.range ω)} := by
    intro i
    have heq : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ω i ∈ maximaSet (Set.range ω)} =
        ⋂ j : Fin n, ({ω | ω j = ω i} ∪ ⋃ r : Fin d, {ω | ω j r < ω i r}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_maximaSet_iff, isMaximum_iff, mem_range, exists_apply_eq_apply,
        true_and, mem_iInter, mem_union, mem_iUnion]
      constructor
      · intro h j
        by_cases heq : ω j = ω i
        · exact Or.inl heq
        · right
          have hnot := h (ω j) ⟨j, rfl⟩ heq
          push Not at hnot
          exact hnot
      · rintro h _ ⟨j, rfl⟩ hne hle
        rcases h j with heq | ⟨r, hr⟩
        · exact hne heq
        · linarith [hle r]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦
      (isClosed_eq (continuous_apply j) (continuous_apply i)).measurableSet.union
        (MeasurableSet.iUnion fun r ↦
          (isOpen_lt ((PiLp.continuous_apply 2 _ r).comp (continuous_apply j))
            ((PiLp.continuous_apply 2 _ r).comp (continuous_apply i))).measurableSet)
  have hsum : (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((maximaSet (Set.range ω)).ncard : ℝ)) =
      fun ω ↦ ∑ i : Fin n, Set.indicator
        ({ω | ω i ∈ maximaSet (Set.range ω)} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i})
        (fun _ ↦ (1 : ℝ)) ω := by
    funext ω
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      ω i ∈ maximaSet (Set.range ω) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i
    have hcard : (maximaSet (Set.range ω)).ncard = S.card := by
      have himg : maximaSet (Set.range ω) = (S.image ω : Set _) := by
        ext x
        simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        constructor
        · intro hx
          rcases (isMaximum_iff.mp (mem_maximaSet_iff.mp hx)).1 with ⟨i, rfl⟩
          let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ω j = ω i)
          have hTne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let i₀ : Fin n := T.min' hTne
          have hi₀_eq : ω i₀ = ω i := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
          refine ⟨i₀, ⟨by rwa [hi₀_eq], fun j hj heq ↦ ?_⟩, hi₀_eq⟩
          have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi₀_eq⟩
          exact not_lt.mpr (Finset.min'_le T j hjT) hj
        · rintro ⟨i, ⟨hi, _⟩, rfl⟩; exact hi
      have hinj : Set.InjOn ω (S : Set (Fin n)) := by
        intro i hi j hj heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi hj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (hj.2 i hlt)
        · rfl
        · exact absurd heq.symm (hi.2 j hgt)
      rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : ω i ∈ maximaSet (Set.range ω) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i
    · have hm : ω ∈ {ω | ω i ∈ maximaSet (Set.range ω)} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i} :=
        ⟨h.1, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ h.2 j hj⟩
      rw [Set.indicator_of_mem hm]; split_ifs; simp
    · have hm : ω ∉ {ω | ω i ∈ maximaSet (Set.range ω)} ∩
          ⋂ (j : Fin n) (_ : j < i), {ω | ω j ≠ ω i} := fun hm ↦
        h ⟨hm.1, fun j hj ↦ mem_iInter.mp (mem_iInter.mp hm.2 j) hj⟩
      rw [Set.indicator_of_notMem hm]; split_ifs; simp
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
  refine (hmem_meas i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet


end Papers.arxiv_1111_5340
