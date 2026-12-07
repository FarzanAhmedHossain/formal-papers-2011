module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v3), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3824.Defs
public import PaperLib.Order.Monotone.ErdosSzekeres
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Cluster Construction and Slope Lemma for $\mathrm{ES}_3$

Section 4 (lines 1025–1126) of Marek Eliáš and Jiří Matoušek,
*Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v3`):

- `exists_min_x_gap`, `exists_normalized_pointSet` (lines 1025–1029): normalization into
  $[1, 19/10] \times [0, 1]$; `exists_perturbation_delta` (lines 1030–1036): stability radius.
- `clusterEps`, `clusterQuad`, `clusterAffinePoint`, `clusterPoint`, `clusterIdx`, `innerIdx`,
  `mkClusterIdx`, `nextPointSet`, `strictMono_nextPointSet_fst`, `nextPointSet_x_mem_Icc`
  (lines 1038–1058): construction of $Q_p$, $\psi_p$, $\breve{Q}_p$, and $P_{n+1}$.
- `clusterPoint_close` (Lemma 4.1, lines 1063–1078) and `slope_lemma` (Lemma 4.2,
  lines 1083–1125).
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial

/-! ### 1. Minimum $x$-Gap and Affine Normalization -/

/-- Any finite planar point sequence with strictly increasing $x$-coordinates has a strictly
positive minimum gap between distinct $x$-coordinates. -/
theorem exists_min_x_gap {N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) :
    ∃ g : ℝ, 0 < g ∧ ∀ i j : Fin N, i < j → g ≤ (p j).1 - (p i).1 := by
  let diffs := ((univ ×ˢ univ).filter (fun ab : Fin N × Fin N ↦ ab.1 < ab.2)).image
    (fun ab ↦ (p ab.2).1 - (p ab.1).1)
  have hmem : ∀ i j : Fin N, i < j → (p j).1 - (p i).1 ∈ diffs := fun i j hij ↦
    mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hij⟩, rfl⟩
  by_cases hne : diffs.Nonempty
  · refine ⟨diffs.min' hne, ?_, fun i j hij ↦ min'_le diffs _ (hmem i j hij)⟩
    obtain ⟨ab, hab, heq⟩ := mem_image.mp (min'_mem diffs hne)
    rw [← heq]; exact sub_pos.mpr (hx (mem_filter.mp hab).2)
  · exact ⟨1, one_pos, fun i j hij ↦ False.elim (hne ⟨_, hmem i j hij⟩)⟩

/-- Every $N$-point planar sequence ($N \ge 2$) in $3$-general position with strictly increasing
$x$-coordinates can be affinely normalized into $[1, 19/10] \times [0, 1]$ while preserving
$x$-ordering, $3$-general position, and all $4$-tuple divided-difference signs. -/
theorem exists_normalized_pointSet {N : ℕ} (hN : 2 ≤ N) {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition 3 p) :
    ∃ p' : Fin N → ℝ × ℝ,
      StrictMono (fun i ↦ (p' i).1) ∧ IsKGeneralPosition 3 p' ∧
      (∀ i, (p' i).1 ∈ Set.Icc (1 : ℝ) (19 / 10) ∧ (p' i).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ f : Fin 4 ↪o Fin N,
        realSign (pointDividedDiff (p' ∘ f)) = realSign (pointDividedDiff (p ∘ f)) := by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨N - 1, by omega⟩
  have hdx : 0 < (p i₁).1 - (p i₀).1 := sub_pos.mpr (hx (show (0 : ℕ) < N - 1 by omega))
  let α : ℝ := (9 / 10 : ℝ) / ((p i₁).1 - (p i₀).1); let β : ℝ := 1 - α * (p i₀).1
  have hα : 0 < α := div_pos (by norm_num) hdx
  let ys := univ.image (fun i : Fin N ↦ (p i).2)
  have hys : ys.Nonempty := ⟨(p i₀).2, mem_image.mpr ⟨i₀, mem_univ _, rfl⟩⟩
  let yMin := ys.min' hys; let yMax := ys.max' hys
  have hy_le : ∀ i : Fin N, yMin ≤ (p i).2 ∧ (p i).2 ≤ yMax := fun i ↦
    ⟨min'_le ys _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩),
      le_max' ys _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩
  have hdy : 0 < yMax - yMin + 1 := by linarith [(hy_le i₀).1, (hy_le i₀).2]
  let γ : ℝ := 1 / (yMax - yMin + 1); let δ : ℝ := -(γ * yMin)
  have hγ : 0 < γ := div_pos one_pos hdy
  let p' : Fin N → ℝ × ℝ := fun i ↦ (α * (p i).1 + β, γ * (p i).2 + δ)
  have hx' : StrictMono (fun i ↦ (p' i).1) := fun i j hij ↦ by dsimp [p']; nlinarith [hx hij]
  have hscale : ∀ f : Fin 4 ↪o Fin N,
      pointDividedDiff (p' ∘ f) = (γ / α ^ 3) * pointDividedDiff (p ∘ f) := fun f ↦
    pointDividedDiff_affine (k := 3) (by decide) (p ∘ f) hα.ne' β γ δ
  have hfac : 0 < γ / α ^ 3 := by positivity
  have hgp' : IsKGeneralPosition 3 p' :=
    (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx'.injective).mpr fun f ↦ by
      rw [hscale f]; exact mul_ne_zero hfac.ne'
        ((isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mp hgp f)
  refine ⟨p', hx', hgp', fun i ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun f ↦ by
    rw [hscale f, realSign_mul_of_pos_left hfac]⟩
  · have := hx.monotone (show i₀ ≤ i from Nat.zero_le i.val); dsimp [p', β]; nlinarith
  · have := hx.monotone (show i ≤ i₁ from Nat.le_sub_one_of_lt i.isLt)
    have : α * ((p i₁).1 - (p i₀).1) = 9 / 10 := div_mul_cancel₀ _ hdx.ne'
    dsimp [p', β]; nlinarith
  · dsimp [p', δ]; nlinarith [(hy_le i).1]
  · have : γ * (yMax - yMin + 1) = 1 := div_mul_cancel₀ _ hdy.ne'
    dsimp [p', δ]; nlinarith [(hy_le i).2]

/-! ### 2. Perturbation Stability Radius -/

private noncomputable def nodalSum {k : ℕ} (q : Fin (k + 1) → ℝ × ℝ) : ℝ :=
  ∑ i : Fin (k + 1), (q i).2 * ∏ j ∈ univ.erase i, ((q i).1 - (q j).1)⁻¹
private lemma continuousAt_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y from
      funext fun y ↦ sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
private lemma continuousAt_prod_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a t ha ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y from
      funext fun y ↦ prod_insert ha]
    exact (hf a (mem_insert_self a t)).mul (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
private lemma continuousAt_nodalSum {k : ℕ} {r : Fin (k + 1) → ℝ × ℝ}
    (hr : Function.Injective (fun i ↦ (r i).1)) : ContinuousAt (nodalSum (k := k)) r :=
  continuousAt_sum_real univ _ fun i _ ↦
    (continuous_snd.comp (continuous_apply i)).continuousAt.mul <|
      continuousAt_prod_real (univ.erase i) _ fun j hj ↦
        ((continuous_fst.comp (continuous_apply i)).sub
          (continuous_fst.comp (continuous_apply j))).continuousAt.inv₀
            (sub_ne_zero.mpr (hr.ne (ne_of_mem_erase hj).symm))
private lemma realSign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    realSign a = realSign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb, abs_lt] at h; rw [realSign_of_neg (by linarith), realSign_of_neg hb]
  · rw [sub_zero, abs_zero] at h; linarith [abs_nonneg a]
  · rw [abs_of_pos hb, abs_lt] at h; rw [realSign_of_pos (by linarith), realSign_of_pos hb]
private lemma exists_forall_pos_of_finset {α : Type*} (T : Finset α)
    (P : α → ℝ → Prop) (hmono : ∀ a δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → P a δ₂ → P a δ₁)
    (hex : ∀ a ∈ T, ∃ δ > 0, P a δ) : ∃ δ > 0, ∀ a ∈ T, P a δ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨δ₁, hδ₁, hP₁⟩ := hex a (mem_insert_self a s)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := ih fun b hb ↦ hex b (mem_insert_of_mem hb)
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb ↦ (mem_insert.mp hb).elim
      (fun h ↦ h ▸ hmono a _ _ (lt_min hδ₁ hδ₂) (min_le_left _ _) hP₁)
      (fun hb' ↦ hmono b _ _ (lt_min hδ₁ hδ₂) (min_le_right _ _) (hP₂ b hb'))⟩

/-- Every planar point sequence in $3$-general position with strictly increasing $x$-coordinates
admits a radius $\delta > 0$ such that any coordinatewise $\delta$-perturbation preserves
$x$-ordering, $3$-general position, and all $4$-tuple divided-difference signs. -/
theorem exists_perturbation_delta {N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition 3 p) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ q : Fin N → ℝ × ℝ,
        (∀ i, |(q i).1 - (p i).1| < δ ∧ |(q i).2 - (p i).2| < δ) →
          StrictMono (fun i ↦ (q i).1) ∧ IsKGeneralPosition 3 q ∧
          ∀ f : Fin 4 ↪o Fin N,
            realSign (pointDividedDiff (q ∘ f)) = realSign (pointDividedDiff (p ∘ f)) := by
  obtain ⟨g, hg, hgap⟩ := exists_min_x_gap hx
  let P : Finset (Fin N) → ℝ → Prop := fun s δ ↦
    ∀ hs : s.card = 4, ∀ q : Fin N → ℝ × ℝ,
      (∀ i, |(q i).1 - (p i).1| < δ ∧ |(q i).2 - (p i).2| < δ) →
      StrictMono (fun i ↦ (q i).1) →
      realSign (pointDividedDiff (q ∘ s.orderEmbOfFin hs)) =
        realSign (pointDividedDiff (p ∘ s.orderEmbOfFin hs))
  have hex : ∀ s ∈ (univ : Finset (Fin N)).powersetCard 4, ∃ δ > 0, P s δ := fun s hsT ↦ by
    have hs : s.card = 4 := (mem_powersetCard.mp hsT).2
    let f : Fin 4 ↪o Fin N := s.orderEmbOfFin hs
    have hxf : Function.Injective (fun i ↦ ((p ∘ f) i).1) := hx.injective.comp f.injective
    have hpf_ne := (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mp hgp f
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (continuousAt_nodalSum (k := 3) (r := p ∘ f) hxf)
      |pointDividedDiff (p ∘ f)| (abs_pos.mpr hpf_ne)
    refine ⟨δ, hδ, fun hs' q hq hxq ↦ ?_⟩
    have hdist : dist (q ∘ f) (p ∘ f) < δ := (dist_pi_lt_iff hδ).mpr fun i ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact hq (f i)
    have hlt : |nodalSum (q ∘ f) - nodalSum (p ∘ f)| < |pointDividedDiff (p ∘ f)| := by
      simpa [Real.dist_eq] using hball hdist
    rw [show nodalSum (q ∘ f) = pointDividedDiff (q ∘ f) from
        (pointDividedDiff_eq_sum (hxq.injective.comp f.injective)).symm,
      show nodalSum (p ∘ f) = pointDividedDiff (p ∘ f) from
        (pointDividedDiff_eq_sum hxf).symm] at hlt
    exact realSign_eq_of_abs_sub_lt hlt
  obtain ⟨δ₁, hδ₁, hP⟩ := exists_forall_pos_of_finset (univ.powersetCard 4) P
    (fun _ _ _ _ hle hP₂ hs q hq hxq ↦
      hP₂ hs q (fun i ↦ ⟨(hq i).1.trans_le hle, (hq i).2.trans_le hle⟩) hxq) hex
  refine ⟨min (g / 2) δ₁, lt_min (half_pos hg) hδ₁, fun q hq ↦ ?_⟩
  have hxq : StrictMono (fun i ↦ (q i).1) := fun i j hij ↦ by
    have := abs_lt.mp ((hq i).1.trans_le (min_le_left _ _))
    have := abs_lt.mp ((hq j).1.trans_le (min_le_left _ _)); linarith [hgap i j hij]
  have hsigns : ∀ f : Fin 4 ↪o Fin N,
      realSign (pointDividedDiff (q ∘ f)) = realSign (pointDividedDiff (p ∘ f)) := fun f ↦ by
    let s : Finset (Fin N) := univ.map f.toEmbedding
    have hs : s.card = 4 := by simp [s]
    have hemb : s.orderEmbOfFin hs = f := RelEmbedding.ext fun i ↦ congrFun
      (orderEmbOfFin_unique (s := s) (h := hs) (f := f)
        (fun j ↦ mem_map.mpr ⟨j, mem_univ j, rfl⟩) f.strictMono).symm i
    simpa [hemb] using hP s (mem_powersetCard.mpr ⟨subset_univ _, hs⟩) hs q
      (fun i ↦ ⟨(hq i).1.trans_le (min_le_right _ _), (hq i).2.trans_le (min_le_right _ _)⟩) hxq
  have hgpq : IsKGeneralPosition 3 q :=
    (isKGeneralPosition_iff_pointDividedDiff_ne_zero hxq.injective).mpr fun f hzero ↦ by
      have h0 := hsigns f; rw [hzero, realSign_zero] at h0
      exact (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mp hgp f
        (realSign_eq_zero_iff.mp h0.symm)
  exact ⟨hxq, hgpq, hsigns⟩

/-! ### 3. The Cluster Construction -/

/-- The scaling parameter $\varepsilon = 1 / A^2$. -/
noncomputable def clusterEps (A : ℝ) : ℝ := 1 / A ^ 2
/-- Definitional unfolding of `clusterEps`. -/
lemma clusterEps_def (A : ℝ) : clusterEps A = 1 / A ^ 2 := by rfl
/-- `clusterEps A` is strictly positive whenever `0 < A`. -/
lemma clusterEps_pos {A : ℝ} (hA : 0 < A) : 0 < clusterEps A := by rw [clusterEps_def]; positivity
/-- For `0 ≤ A`, $\sqrt{\varepsilon} = 1 / A$. -/
lemma sqrt_clusterEps {A : ℝ} (hA : 0 ≤ A) : Real.sqrt (clusterEps A) = 1 / A := by
  rw [clusterEps_def, show (1 : ℝ) / A ^ 2 = (1 / A) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- The vertical quadratic shift $\psi_p(x) = A x^2 - A x_0^2$, normalized so $\psi_p(x_0) = 0$. -/
noncomputable def clusterQuad (A x₀ x : ℝ) : ℝ := A * x ^ 2 - A * x₀ ^ 2
/-- Definitional unfolding of `clusterQuad`. -/
lemma clusterQuad_def (A x₀ x : ℝ) : clusterQuad A x₀ x = A * x ^ 2 - A * x₀ ^ 2 := by rfl
/-- The quadratic shift vanishes at the cluster center $x_0$. -/
@[simp] lemma clusterQuad_self (A x₀ : ℝ) : clusterQuad A x₀ x₀ = 0 := by
  rw [clusterQuad_def, sub_self]

/-- The affine image of `r` in the rectangle $Q_p$ anchored at `p`. -/
noncomputable def clusterAffinePoint (A : ℝ) (p r : ℝ × ℝ) : ℝ × ℝ :=
  (clusterEps A * (r.1 - 1) + p.1, (clusterEps A) ^ 2 * r.2 + p.2)
/-- First coordinate of `clusterAffinePoint`. -/
@[simp] lemma clusterAffinePoint_fst (A : ℝ) (p r : ℝ × ℝ) :
    (clusterAffinePoint A p r).1 = clusterEps A * (r.1 - 1) + p.1 := by rfl
/-- Second coordinate of `clusterAffinePoint`. -/
@[simp] lemma clusterAffinePoint_snd (A : ℝ) (p r : ℝ × ℝ) :
    (clusterAffinePoint A p r).2 = (clusterEps A) ^ 2 * r.2 + p.2 := by rfl

/-- The image of `r` in the cluster $\breve{Q}_p$, obtained by adding $\psi_p$ to $Q_p$. -/
noncomputable def clusterPoint (A : ℝ) (p r : ℝ × ℝ) : ℝ × ℝ :=
  let q := clusterAffinePoint A p r
  (q.1, q.2 + clusterQuad A p.1 q.1)
/-- First coordinate of `clusterPoint`. -/
@[simp] lemma clusterPoint_fst (A : ℝ) (p r : ℝ × ℝ) :
    (clusterPoint A p r).1 = clusterEps A * (r.1 - 1) + p.1 := by rfl
/-- Second coordinate of `clusterPoint`. -/
@[simp] lemma clusterPoint_snd (A : ℝ) (p r : ℝ × ℝ) :
    (clusterPoint A p r).2 =
      (clusterEps A) ^ 2 * r.2 + p.2 + clusterQuad A p.1 (clusterEps A * (r.1 - 1) + p.1) := by rfl

/-- The outer cluster index in `Fin N` of an index in `Fin (N * N)`. -/
def clusterIdx {N : ℕ} (idx : Fin (N * N)) : Fin N := (ofLex ((finProdLexOrderIso N N).symm idx)).1
/-- The inner point index in `Fin N` of an index in `Fin (N * N)`. -/
def innerIdx {N : ℕ} (idx : Fin (N * N)) : Fin N := (ofLex ((finProdLexOrderIso N N).symm idx)).2
/-- Construct an index in `Fin (N * N)` from its cluster index and inner index. -/
def mkClusterIdx {N : ℕ} (i j : Fin N) : Fin (N * N) := finProdLexOrderIso N N (toLex (i, j))
/-- The cluster index of `mkClusterIdx i j` is `i`. -/
@[simp] lemma clusterIdx_mkClusterIdx {N : ℕ} (i j : Fin N) :
    clusterIdx (mkClusterIdx i j) = i := by simp [clusterIdx, mkClusterIdx]
/-- The inner index of `mkClusterIdx i j` is `j`. -/
@[simp] lemma innerIdx_mkClusterIdx {N : ℕ} (i j : Fin N) :
    innerIdx (mkClusterIdx i j) = j := by simp [innerIdx, mkClusterIdx]
/-- Reconstructing an index from its cluster and inner indices is the identity. -/
@[simp] lemma mkClusterIdx_clusterIdx_innerIdx {N : ℕ} (idx : Fin (N * N)) :
    mkClusterIdx (clusterIdx idx) (innerIdx idx) = idx := by
  dsimp only [mkClusterIdx, clusterIdx, innerIdx]
  rw [Prod.mk.eta, toLex_ofLex, OrderIso.apply_symm_apply]
/-- Lexicographic characterization of `<` on `Fin (N * N)` via `clusterIdx` and `innerIdx`. -/
lemma lt_iff_clusterIdx_innerIdx {N : ℕ} {u v : Fin (N * N)} :
    u < v ↔
      clusterIdx u < clusterIdx v ∨ (clusterIdx u = clusterIdx v ∧ innerIdx u < innerIdx v) := by
  rw [← (finProdLexOrderIso N N).symm.lt_iff_lt, Prod.Lex.lt_iff]; rfl
/-- `clusterIdx` is monotone with respect to the order on `Fin (N * N)`. -/
lemma clusterIdx_le_of_le {N : ℕ} {u v : Fin (N * N)} (h : u ≤ v) :
    clusterIdx u ≤ clusterIdx v :=
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦
    (lt_iff_clusterIdx_innerIdx.mp hlt).elim le_of_lt (fun h1 ↦ h1.1.le)
/-- If `u < v` lie in distinct clusters, then `clusterIdx u < clusterIdx v`. -/
lemma clusterIdx_lt_of_lt {N : ℕ} {u v : Fin (N * N)} (h : u < v)
    (hne : clusterIdx u ≠ clusterIdx v) : clusterIdx u < clusterIdx v :=
  lt_of_le_of_ne (clusterIdx_le_of_le h.le) hne
/-- If `u < v` lie in the same cluster, then `innerIdx u < innerIdx v`. -/
lemma innerIdx_lt_of_eq {N : ℕ} {u v : Fin (N * N)} (h : u < v)
    (heq : clusterIdx u = clusterIdx v) : innerIdx u < innerIdx v :=
  (lt_iff_clusterIdx_innerIdx.mp h).elim (fun h1 ↦ absurd heq h1.ne) And.right
/-- Two indices with equal cluster and inner indices are equal. -/
lemma eq_of_clusterIdx_innerIdx_eq {N : ℕ} {u v : Fin (N * N)}
    (hc : clusterIdx u = clusterIdx v) (hi : innerIdx u = innerIdx v) : u = v := by
  rw [← mkClusterIdx_clusterIdx_innerIdx u, ← mkClusterIdx_clusterIdx_innerIdx v, hc, hi]

/-- The inductive point set $P_{n+1} = \bigcup_{p \in P} \breve{Q}_p$ indexed lexicographically
by `Fin (N * N)`. -/
noncomputable def nextPointSet {N : ℕ} (p : Fin N → ℝ × ℝ) (A : ℝ) : Fin (N * N) → ℝ × ℝ :=
  fun idx ↦
    let pair := ofLex ((finProdLexOrderIso N N).symm idx)
    clusterPoint A (p pair.1) (p pair.2)
/-- Evaluation of `nextPointSet` in terms of `clusterIdx` and `innerIdx`. -/
@[simp] lemma nextPointSet_apply {N : ℕ} (p : Fin N → ℝ × ℝ) (A : ℝ) (idx : Fin (N * N)) :
    nextPointSet p A idx = clusterPoint A (p (clusterIdx idx)) (p (innerIdx idx)) := by rfl

/-- The $x$-coordinates of `nextPointSet p A` are strictly increasing whenever `clusterEps A`
is at most the minimum $x$-gap of `p`. -/
theorem strictMono_nextPointSet_fst {N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1))
    (hp : ∀ i, (p i).1 ∈ Set.Icc (1 : ℝ) (19 / 10)) {A : ℝ} (hA : 0 < A)
    (hgap : ∀ i j : Fin N, i < j → clusterEps A ≤ (p j).1 - (p i).1) :
    StrictMono (fun idx ↦ (nextPointSet p A idx).1) := fun u v huv ↦ by
  have hε : 0 < clusterEps A := clusterEps_pos hA
  simp only [nextPointSet_apply, clusterPoint_fst]
  rcases lt_iff_clusterIdx_innerIdx.mp huv with hlt | ⟨heq, hlt⟩
  · nlinarith [(hp (innerIdx u)).2, (hp (innerIdx v)).1, hgap (clusterIdx u) (clusterIdx v) hlt]
  · rw [heq]; nlinarith [hx hlt]

/-- For `A ≥ 4` and points in `[1, 19/10]`, every point of `nextPointSet p A` has
$x$-coordinate in `[1, 2]`. -/
theorem nextPointSet_x_mem_Icc {N : ℕ} {p : Fin N → ℝ × ℝ}
    (hp : ∀ i, (p i).1 ∈ Set.Icc (1 : ℝ) (19 / 10)) {A : ℝ} (hA : 4 ≤ A) (idx : Fin (N * N)) :
    (nextPointSet p A idx).1 ∈ Set.Icc (1 : ℝ) 2 := by
  have hε_pos : 0 < clusterEps A := clusterEps_pos (by linarith)
  have hε_le : clusterEps A ≤ 1 / 16 := by
    rw [clusterEps_def]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  simp only [nextPointSet_apply, clusterPoint_fst, Set.mem_Icc]
  exact ⟨by nlinarith [(hp (clusterIdx idx)).1, (hp (innerIdx idx)).1],
    by nlinarith [(hp (clusterIdx idx)).2, (hp (innerIdx idx)).2]⟩

/-! ### 4. Neighborhood Bound (Lemma 4.1) -/

/-- **Lemma 4.1**: for $A \ge 1$ and $p, r$ with $p_1 \in [1, 19/10]$ and
$r \in [1, 19/10] \times [0, 1]$, the cluster point $\breve{q} \in \breve{Q}_p$ lies within
coordinate distance $6\sqrt{\varepsilon}$ and Euclidean distance $7\sqrt{\varepsilon}$ of $p$. -/
theorem clusterPoint_close {A : ℝ} (hA : 1 ≤ A) {p r : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (1 : ℝ) (19 / 10))
    (hr : r.1 ∈ Set.Icc (1 : ℝ) (19 / 10) ∧ r.2 ∈ Set.Icc (0 : ℝ) 1) :
    |(clusterPoint A p r).1 - p.1| ≤ 6 * Real.sqrt (clusterEps A) ∧
      |(clusterPoint A p r).2 - p.2| ≤ 6 * Real.sqrt (clusterEps A) ∧
      Real.sqrt (((clusterPoint A p r).1 - p.1) ^ 2 + ((clusterPoint A p r).2 - p.2) ^ 2) ≤
        7 * Real.sqrt (clusterEps A) := by
  have hApos : 0 < A := by linarith
  rw [sqrt_clusterEps hApos.le]
  set dx := (clusterPoint A p r).1 - p.1; set dy := (clusterPoint A p r).2 - p.2
  have hdx_eq : dx = (r.1 - 1) / A ^ 2 := by simp only [dx, clusterPoint_fst, clusterEps_def]; ring
  have hdx_nn : 0 ≤ dx := by rw [hdx_eq]; exact div_nonneg (by linarith [hr.1.1]) (by positivity)
  have hdx_sq : dx ≤ 1 / A ^ 2 := by
    rw [hdx_eq]; exact div_le_div_of_nonneg_right (by linarith [hr.1.2]) (by positivity)
  have hdx_le : dx ≤ 1 / A := hdx_sq.trans (one_div_le_one_div_of_le hApos (by nlinarith))
  have hdy_eq : dy = r.2 / A ^ 4 + A * (2 * p.1 * dx + dx ^ 2) := by
    simp only [dy, dx, clusterPoint_snd, clusterPoint_fst, clusterQuad_def, clusterEps_def]; ring
  have hdy_nn : 0 ≤ dy := by rw [hdy_eq]; have := hr.2.1; have := hp.1; positivity
  have hdy_le : dy ≤ 6 * (1 / A) := by
    rw [hdy_eq]
    have ht1 : r.2 / A ^ 4 ≤ 1 / A := (div_le_div_of_nonneg_right hr.2.2 (by positivity)).trans
      (one_div_le_one_div_of_le hApos (by have : 1 ≤ A ^ 3 := one_le_pow₀ hA; nlinarith))
    have ht2 : A * (2 * p.1 * dx) ≤ 4 * (1 / A) :=
      (mul_le_mul_of_nonneg_left (show 2 * p.1 * dx ≤ 4 * (1 / A ^ 2) by nlinarith [hp.1, hp.2])
        hApos.le).trans_eq (by field_simp [hApos.ne'])
    have ht3 : A * dx ^ 2 ≤ 1 / A := calc
      A * dx ^ 2 ≤ A * (1 / A ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hApos.le
      _ = 1 / A ^ 3 := by field_simp [hApos.ne']
      _ ≤ 1 / A := one_div_le_one_div_of_le hApos (by nlinarith)
    linarith
  refine ⟨by rw [abs_of_nonneg hdx_nn]; linarith [div_nonneg zero_le_one hApos.le],
    by rw [abs_of_nonneg hdy_nn]; exact hdy_le,
    (Real.sqrt_le_sqrt (show dx ^ 2 + dy ^ 2 ≤ (7 * (1 / A)) ^ 2 by
      nlinarith [sq_nonneg (1 / A), show dx ^ 2 ≤ (1 / A) ^ 2 by nlinarith,
        show dy ^ 2 ≤ (6 * (1 / A)) ^ 2 by nlinarith])).trans_eq (Real.sqrt_sq (by positivity))⟩

/-! ### 5. Explicit 3-Point Lagrange Helpers and Slope Lemma (Lemma 4.2) -/

private noncomputable def lagTerm (y x₀ x₁ x₂ : ℝ) : Polynomial ℝ :=
  C (y / ((x₀ - x₁) * (x₀ - x₂))) * ((X - C x₁) * (X - C x₂))
private lemma degree_lagTerm_le (y x₀ x₁ x₂ : ℝ) :
    (lagTerm y x₀ x₁ x₂).degree ≤ (2 : WithBot ℕ) :=
  (Polynomial.degree_mul_le _ _).trans <|
    (add_le_add Polynomial.degree_C_le (Polynomial.degree_mul_le _ _)).trans_eq <| by
      rw [Polynomial.degree_X_sub_C, Polynomial.degree_X_sub_C]; rfl
private lemma deriv_lagTerm_eval (y x₀ x₁ x₂ t : ℝ) :
    (Polynomial.derivative (lagTerm y x₀ x₁ x₂)).eval t =
      y * (2 * t - x₁ - x₂) / ((x₀ - x₁) * (x₀ - x₂)) := by
  simp only [lagTerm, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_sub, Polynomial.derivative_X, zero_mul, zero_add, sub_zero, one_mul,
    mul_one, eval_add, eval_mul, eval_C, eval_sub, eval_X]; ring
private lemma lagrange_interpolate_fin3 {x y : Fin 3 → ℝ} (hx : Function.Injective x) :
    Lagrange.interpolate univ x y =
      lagTerm (y 0) (x 0) (x 1) (x 2) + lagTerm (y 1) (x 1) (x 0) (x 2) +
      lagTerm (y 2) (x 2) (x 0) (x 1) := by
  have hself (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      (lagTerm (y i) (x i) (x j) (x k)).eval (x i) = y i := by
    simp only [lagTerm, eval_mul, eval_C, eval_sub, eval_X]
    field_simp [sub_ne_zero.mpr (hx.ne hij), sub_ne_zero.mpr (hx.ne hik)]
  have hdeg : (lagTerm (y 0) (x 0) (x 1) (x 2) + lagTerm (y 1) (x 1) (x 0) (x 2) +
      lagTerm (y 2) (x 2) (x 0) (x 1)).degree < ↑(#(univ : Finset (Fin 3))) := by
    rw [card_univ, Fintype.card_fin]
    exact (Polynomial.degree_add_le_of_degree_le
      (Polynomial.degree_add_le_of_degree_le (degree_lagTerm_le _ _ _ _)
        (degree_lagTerm_le _ _ _ _)) (degree_lagTerm_le _ _ _ _)).trans_lt (by decide)
  refine (Lagrange.eq_interpolate_of_eval_eq y hx.injOn hdeg fun j _ ↦ ?_).symm
  match j with
  | 0 => rw [eval_add, eval_add, hself 0 1 2 (by decide) (by decide)]; simp [lagTerm]
  | 1 => rw [eval_add, eval_add, hself 1 0 2 (by decide) (by decide)]; simp [lagTerm]
  | 2 => rw [eval_add, eval_add, hself 2 0 1 (by decide) (by decide)]; simp [lagTerm]
private lemma abs_div_mul_le {c r s d M : ℝ} (hd : 0 < d) (hc : |c| ≤ M)
    (hr : d ≤ |r|) (hs : d ≤ |s|) : |c / (r * s)| ≤ M / d ^ 2 := by
  rw [abs_div, abs_mul]
  exact div_le_div₀ ((abs_nonneg c).trans hc) hc (by positivity)
    (by rw [sq]; exact mul_le_mul hr hs hd.le (abs_nonneg _))
private lemma abs_lin_Icc_le {t a b : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hb : b ∈ Set.Icc (1 : ℝ) 2) : |2 * t - a - b| ≤ 2 :=
  abs_le.mpr ⟨by linarith [ht.1, ha.2, hb.2], by linarith [ht.2, ha.1, hb.1]⟩

private lemma slope_inter_parabola {N : ℕ} {p : Fin N → ℝ × ℝ} {A g : ℝ} (hg : 0 < g)
    (hstrict : StrictMono (fun idx ↦ (nextPointSet p A idx).1))
    (hxIcc : ∀ idx, (nextPointSet p A idx).1 ∈ Set.Icc (1 : ℝ) 2)
    (hy_abs : ∀ idx, |(nextPointSet p A idx).2| ≤ 2)
    (hsep : ∀ u v : Fin (N * N), clusterIdx u ≠ clusterIdx v →
      g / 2 ≤ |(nextPointSet p A u).1 - (nextPointSet p A v).1|)
    (hA : 48 / g ^ 2 < A) (idx : Fin 3 → Fin (N * N))
    (hinj : Function.Injective (clusterIdx ∘ idx)) (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    (Polynomial.derivative (Lagrange.interpolate univ (fun j ↦ (nextPointSet p A (idx j)).1)
      (fun j ↦ (nextPointSet p A (idx j)).2))).eval t < A := by
  have hqx : Function.Injective (fun j ↦ (nextPointSet p A (idx j)).1) :=
    hstrict.injective.comp fun i j hij ↦ hinj (congrArg clusterIdx hij)
  rw [lagrange_interpolate_fin3 hqx, Polynomial.derivative_add, Polynomial.derivative_add,
    eval_add, eval_add, deriv_lagTerm_eval, deriv_lagTerm_eval, deriv_lagTerm_eval]
  have hterm (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      |(nextPointSet p A (idx i)).2 *
          (2 * t - (nextPointSet p A (idx j)).1 - (nextPointSet p A (idx k)).1) /
          (((nextPointSet p A (idx i)).1 - (nextPointSet p A (idx j)).1) *
            ((nextPointSet p A (idx i)).1 - (nextPointSet p A (idx k)).1))| ≤ 16 / g ^ 2 := by
    have hnum : |(nextPointSet p A (idx i)).2 *
        (2 * t - (nextPointSet p A (idx j)).1 - (nextPointSet p A (idx k)).1)| ≤ 4 := by
      rw [abs_mul]; nlinarith [hy_abs (idx i), abs_lin_Icc_le ht (hxIcc (idx j)) (hxIcc (idx k)),
        abs_nonneg (nextPointSet p A (idx i)).2,
        abs_nonneg (2 * t - (nextPointSet p A (idx j)).1 - (nextPointSet p A (idx k)).1)]
    have h := abs_div_mul_le (half_pos hg) hnum (hsep _ _ (hinj.ne hij)) (hsep _ _ (hinj.ne hik))
    linarith [show (4 : ℝ) / (g / 2) ^ 2 = 16 / g ^ 2 by field_simp [hg.ne']; ring]
  linarith [show 16 / g ^ 2 + 16 / g ^ 2 + 16 / g ^ 2 = 48 / g ^ 2 by ring,
    (le_abs_self _).trans (hterm 0 1 2 (by decide) (by decide)),
    (le_abs_self _).trans (hterm 1 0 2 (by decide) (by decide)),
    (le_abs_self _).trans (hterm 2 0 1 (by decide) (by decide))]

private lemma slope_intra_parabola {N : ℕ} {p : Fin N → ℝ × ℝ} {A g : ℝ}
    (hApos : 0 < A) (hg : 0 < g) (hAg : 6 / g ^ 2 ≤ A)
    (hx : StrictMono (fun i ↦ (p i).1)) (hy : ∀ i, (p i).2 ∈ Set.Icc (0 : ℝ) 1)
    (hgap_abs : ∀ i j : Fin N, i ≠ j → g ≤ |(p i).1 - (p j).1|)
    (hxIcc : ∀ idx, (nextPointSet p A idx).1 ∈ Set.Icc (1 : ℝ) 2)
    (idx : Fin 3 → Fin (N * N)) (hinj : Function.Injective idx)
    (hc01 : clusterIdx (idx 0) = clusterIdx (idx 1))
    (hc12 : clusterIdx (idx 1) = clusterIdx (idx 2))
    (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    A ≤ (Polynomial.derivative (Lagrange.interpolate univ (fun j ↦ (nextPointSet p A (idx j)).1)
      (fun j ↦ (nextPointSet p A (idx j)).2))).eval t := by
  set c := clusterIdx (idx 0); set ε := clusterEps A; have hε : 0 < ε := clusterEps_pos hApos
  have hc_all : ∀ j : Fin 3, clusterIdx (idx j) = c := fun j ↦ by
    match j with | 0 => rfl | 1 => exact hc01.symm | 2 => exact (hc01.trans hc12).symm
  let r : Fin 3 → ℝ × ℝ := fun j ↦ p (innerIdx (idx j))
  have hinner_inj : Function.Injective (fun j ↦ innerIdx (idx j)) := fun j k hjk ↦
    hinj (eq_of_clusterIdx_innerIdx_eq ((hc_all j).trans (hc_all k).symm) hjk)
  have hrx : Function.Injective (fun j ↦ (r j).1) := hx.injective.comp hinner_inj
  set x' : Fin 3 → ℝ := fun j ↦ (nextPointSet p A (idx j)).1
  have hx'_eq : ∀ j, x' j = ε * ((r j).1 - 1) + (p c).1 := fun j ↦ by
    simp [x', nextPointSet_apply, hc_all j, r, ε]
  have hcx : Function.Injective x' := fun i j hij ↦ by
    rw [hx'_eq i, hx'_eq j] at hij
    exact hrx (sub_eq_zero.mp ((mul_eq_zero.mp (show ε * ((r i).1 - (r j).1) = 0 by linarith))
      |>.resolve_left hε.ne'))
  set Qaff := Lagrange.interpolate univ x' (fun j ↦ ε ^ 2 * (r j).2)
  set Q : Polynomial ℝ := Qaff + C A * X ^ 2 + C ((p c).2 - A * (p c).1 ^ 2)
  have hQ_deg : Q.degree < ↑(#(univ : Finset (Fin 3))) := by
    have h2 : (C A * X ^ 2).degree < ↑(#(univ : Finset (Fin 3))) := by
      rw [card_univ, Fintype.card_fin]
      exact ((Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
        (Polynomial.degree_X_pow 2).le).trans_eq rfl)).trans_lt (by decide)
    have h0 : (C ((p c).2 - A * (p c).1 ^ 2)).degree < ↑(#(univ : Finset (Fin 3))) := by
      rw [card_univ, Fintype.card_fin]; exact Polynomial.degree_C_le.trans_lt (by decide)
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt ((Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Lagrange.degree_interpolate_lt _ hcx.injOn) h2)) h0)
  have hLQ : Lagrange.interpolate univ x' (fun j ↦ (nextPointSet p A (idx j)).2) = Q := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ hcx.injOn hQ_deg fun j _ ↦ ?_).symm
    have hj := Lagrange.eval_interpolate_at_node (fun k ↦ ε ^ 2 * (r k).2) hcx.injOn (mem_univ j)
    dsimp only [Q]; rw [eval_add, eval_add, hj]
    simp only [eval_mul, eval_C, eval_pow, eval_X, nextPointSet_apply, clusterPoint_snd,
      clusterQuad_def, hc_all j, hx'_eq j, r, ε]; ring
  have hQderiv : (Polynomial.derivative Q).eval t =
      (Polynomial.derivative Qaff).eval t + 2 * A * t := by
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_pow, Polynomial.derivative_X, zero_mul, zero_add, add_zero, mul_one,
      eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [show Lagrange.interpolate univ (fun j ↦ (nextPointSet p A (idx j)).1)
      (fun j ↦ (nextPointSet p A (idx j)).2) = Q from hLQ, hQderiv]
  dsimp only [Qaff]
  rw [lagrange_interpolate_fin3 hcx, Polynomial.derivative_add, Polynomial.derivative_add,
    eval_add, eval_add, deriv_lagTerm_eval, deriv_lagTerm_eval, deriv_lagTerm_eval]
  have hterm (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) : -(2 / g ^ 2) ≤
      ε ^ 2 * (r i).2 * (2 * t - x' j - x' k) / ((x' i - x' j) * (x' i - x' k)) := by
    rw [show ε ^ 2 * (r i).2 * (2 * t - x' j - x' k) / ((x' i - x' j) * (x' i - x' k)) =
        (r i).2 * (2 * t - x' j - x' k) / (((r i).1 - (r j).1) * ((r i).1 - (r k).1)) by
      have hd1 : x' i - x' j = ε * ((r i).1 - (r j).1) := by rw [hx'_eq i, hx'_eq j]; ring
      have hd2 : x' i - x' k = ε * ((r i).1 - (r k).1) := by rw [hx'_eq i, hx'_eq k]; ring
      rw [hd1, hd2]
      field_simp [hε.ne', sub_ne_zero.mpr (hrx.ne hij), sub_ne_zero.mpr (hrx.ne hik)]]
    have hnum : |(r i).2 * (2 * t - x' j - x' k)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (hy (innerIdx (idx i))).1]
      nlinarith [(hy (innerIdx (idx i))).1, (hy (innerIdx (idx i))).2,
        abs_lin_Icc_le ht (hxIcc (idx j)) (hxIcc (idx k)), abs_nonneg (2 * t - x' j - x' k)]
    exact (abs_le.mp (abs_div_mul_le hg hnum
      (hgap_abs _ _ (hinner_inj.ne hij)) (hgap_abs _ _ (hinner_inj.ne hik)))).1
  nlinarith [ht.1, show 2 / g ^ 2 + 2 / g ^ 2 + 2 / g ^ 2 = 6 / g ^ 2 by ring,
    hterm 0 1 2 (by decide) (by decide), hterm 1 0 2 (by decide) (by decide),
    hterm 2 0 1 (by decide) (by decide)]

private lemma slope_intra_line {N : ℕ} (hN : 3 ≤ N) {p : Fin N → ℝ × ℝ} {A : ℝ}
    (hstrict : StrictMono (fun idx ↦ (nextPointSet p A idx).1))
    (hxIcc : ∀ idx, (nextPointSet p A idx).1 ∈ Set.Icc (1 : ℝ) 2)
    (hpart_c : ∀ (idx : Fin 3 → Fin (N * N)), Function.Injective idx →
      clusterIdx (idx 0) = clusterIdx (idx 1) → clusterIdx (idx 1) = clusterIdx (idx 2) →
      ∀ t ∈ Set.Icc (1 : ℝ) 2, A ≤ (Polynomial.derivative (Lagrange.interpolate univ
        (fun j ↦ (nextPointSet p A (idx j)).1) (fun j ↦ (nextPointSet p A (idx j)).2))).eval t)
    {u v : Fin (N * N)} (huv : u ≠ v) (hceq : clusterIdx u = clusterIdx v) :
    A ≤ ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
      ((nextPointSet p A v).1 - (nextPointSet p A u).1) := by
  have hcard : ({innerIdx u, innerIdx v} : Finset (Fin N)).card < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]; exact card_le_two.trans_lt (by omega)
  obtain ⟨iw, -, hiw⟩ := exists_mem_notMem_of_card_lt_card hcard
  let w : Fin (N * N) := mkClusterIdx (clusterIdx u) iw
  have hwu : w ≠ u := fun h ↦ hiw (by have h' := congrArg innerIdx h; simp [w] at h'; simp [h'])
  have hwv : w ≠ v := fun h ↦ hiw (by have h' := congrArg innerIdx h; simp [w] at h'; simp [h'])
  let idx : Fin 3 → Fin (N * N) := fun j ↦ if j = 0 then u else if j = 1 then v else w
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx, huv.symm, hwu.symm, hwv.symm]
  have hc01 : clusterIdx (idx 0) = clusterIdx (idx 1) := by simpa [idx] using hceq
  have hc12 : clusterIdx (idx 1) = clusterIdx (idx 2) := by simp [idx, w, hceq]
  let μ := Lagrange.interpolate univ
    (fun j ↦ (nextPointSet p A (idx j)).1) (fun j ↦ (nextPointSet p A (idx j)).2)
  have hμ : ∀ j : Fin 3, μ.eval (nextPointSet p A (idx j)).1 = (nextPointSet p A (idx j)).2 :=
    fun j ↦ Lagrange.eval_interpolate_at_node _ (hstrict.injective.comp hidx_inj).injOn (mem_univ j)
  have hμu : μ.eval (nextPointSet p A u).1 = (nextPointSet p A u).2 := by
    rw [show u = idx 0 from rfl]; exact hμ 0
  have hμv : μ.eval (nextPointSet p A v).1 = (nextPointSet p A v).2 := by
    rw [show v = idx 1 from rfl]; exact hμ 1
  have hmvt (a b : Fin (N * N)) (hlt : (nextPointSet p A a).1 < (nextPointSet p A b).1)
      (ha : μ.eval (nextPointSet p A a).1 = (nextPointSet p A a).2)
      (hb : μ.eval (nextPointSet p A b).1 = (nextPointSet p A b).2) :
      A ≤ ((nextPointSet p A b).2 - (nextPointSet p A a).2) /
        ((nextPointSet p A b).1 - (nextPointSet p A a).1) := by
    obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope (fun t ↦ μ.eval t) hlt
      μ.differentiable.continuous.continuousOn μ.differentiable.differentiableOn
    have := hpart_c idx hidx_inj hc01 hc12 ξ ⟨(hxIcc a).1.trans hξ.1.le, hξ.2.le.trans (hxIcc b).2⟩
    rw [ha, hb, (μ.hasDerivAt ξ).deriv] at hderiv; linarith
  rcases lt_or_gt_of_ne (hstrict.injective.ne huv) with hlt | hlt
  · exact hmvt u v hlt hμu hμv
  · linarith [hmvt v u hlt hμv hμu,
      show ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
        ((nextPointSet p A v).1 - (nextPointSet p A u).1) =
        ((nextPointSet p A u).2 - (nextPointSet p A v).2) /
        ((nextPointSet p A u).1 - (nextPointSet p A v).1) by rw [← neg_div_neg_eq]; ring]

/-- **Lemma 4.2 (Slope Lemma)**: for `3 ≤ N` points `p` in `[1, 19/10] × [0, 1]` with
strictly increasing $x$-coordinates and all sufficiently large $A \ge 4$, inter-cluster parabola
and line slopes on `[1, 2]` are strictly less than `A`, while intra-cluster slopes are `≥ A`. -/
theorem slope_lemma {N : ℕ} (hN : 3 ≤ N) {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1))
    (hp : ∀ i, (p i).1 ∈ Set.Icc (1 : ℝ) (19 / 10) ∧ (p i).2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A₀ : ℝ, 4 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      StrictMono (fun idx ↦ (nextPointSet p A idx).1) ∧
      (∀ idx, (nextPointSet p A idx).1 ∈ Set.Icc (1 : ℝ) 2) ∧
      (∀ idx, |(nextPointSet p A idx).1 - (p (clusterIdx idx)).1| ≤ 6 / A ∧
        |(nextPointSet p A idx).2 - (p (clusterIdx idx)).2| ≤ 6 / A) ∧
      (∀ (idx : Fin 3 → Fin (N * N)), Function.Injective (clusterIdx ∘ idx) →
        ∀ t ∈ Set.Icc (1 : ℝ) 2,
          (Polynomial.derivative (Lagrange.interpolate Finset.univ
            (fun j ↦ (nextPointSet p A (idx j)).1)
            (fun j ↦ (nextPointSet p A (idx j)).2))).eval t < A) ∧
      (∀ u v : Fin (N * N), clusterIdx u ≠ clusterIdx v →
        ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
          ((nextPointSet p A v).1 - (nextPointSet p A u).1) < A) ∧
      (∀ (idx : Fin 3 → Fin (N * N)), Function.Injective idx →
        clusterIdx (idx 0) = clusterIdx (idx 1) → clusterIdx (idx 1) = clusterIdx (idx 2) →
        ∀ t ∈ Set.Icc (1 : ℝ) 2,
          A ≤ (Polynomial.derivative (Lagrange.interpolate Finset.univ
            (fun j ↦ (nextPointSet p A (idx j)).1)
            (fun j ↦ (nextPointSet p A (idx j)).2))).eval t) ∧
      (∀ u v : Fin (N * N), u ≠ v → clusterIdx u = clusterIdx v →
        A ≤ ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
          ((nextPointSet p A v).1 - (nextPointSet p A u).1)) := by
  obtain ⟨g, hg, hgap⟩ := exists_min_x_gap hx
  have hgap_abs : ∀ i j : Fin N, i ≠ j → g ≤ |(p i).1 - (p j).1| := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx h))]; exact hgap i j h
    · rw [abs_of_pos (sub_pos.mpr (hx h))]; exact hgap j i h
  refine ⟨max 6 (max (24 / g) (48 / g ^ 2 + 8 / g + 1)),
    le_trans (by norm_num) (le_max_left _ _), fun A hA ↦ ?_⟩
  have hA6 : 6 ≤ A := le_trans (le_max_left _ _) hA
  have hA24 : 24 / g ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hAbig : 48 / g ^ 2 + 8 / g + 1 ≤ A :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  have hApos : 0 < A := by linarith
  have hAg : 24 ≤ g * A := by linarith [(div_le_iff₀ hg).mp hA24]
  have hε_le_g : clusterEps A ≤ g := by rw [clusterEps_def, div_le_iff₀ (by positivity)]; nlinarith
  have hstrict := strictMono_nextPointSet_fst hx (fun i ↦ (hp i).1) hApos
    (fun i j hij ↦ hε_le_g.trans (hgap i j hij))
  have hxIcc := nextPointSet_x_mem_Icc (fun i ↦ (hp i).1) (by linarith : (4 : ℝ) ≤ A)
  have hclose : ∀ idx, |(nextPointSet p A idx).1 - (p (clusterIdx idx)).1| ≤ 6 / A ∧
      |(nextPointSet p A idx).2 - (p (clusterIdx idx)).2| ≤ 6 / A := fun idx ↦ by
    have hcl := clusterPoint_close (A := A) (by linarith) (hp (clusterIdx idx)).1
      (hp (innerIdx idx))
    rw [sqrt_clusterEps hApos.le, mul_one_div] at hcl
    rw [nextPointSet_apply]; exact ⟨hcl.1, hcl.2.1⟩
  have h6A_le1 : 6 / A ≤ 1 := (div_le_one hApos).mpr hA6
  have h6A_leg : 6 / A ≤ g / 4 := by
    rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hy_abs : ∀ idx, |(nextPointSet p A idx).2| ≤ 2 := fun idx ↦ by
    have := abs_le.mp (hclose idx).2
    exact abs_le.mpr ⟨by linarith [(hp (clusterIdx idx)).2.1],
      by linarith [(hp (clusterIdx idx)).2.2]⟩
  have hinter_sep : ∀ u v : Fin (N * N), clusterIdx u ≠ clusterIdx v →
      g / 2 ≤ |(nextPointSet p A u).1 - (nextPointSet p A v).1| := fun u v hne ↦ by
    have hcu : |(p (clusterIdx u)).1 - (nextPointSet p A u).1| ≤ 6 / A := by
      rw [abs_sub_comm]; exact (hclose u).1
    have := abs_sub_le (p (clusterIdx u)).1 (nextPointSet p A u).1 (p (clusterIdx v)).1
    have := abs_sub_le (nextPointSet p A u).1 (nextPointSet p A v).1 (p (clusterIdx v)).1
    linarith [hgap_abs (clusterIdx u) (clusterIdx v) hne, (hclose v).1]
  have h8g : 0 < 8 / g := by positivity
  have h6g : 6 / g ^ 2 ≤ A := by
    have : 0 < 42 / g ^ 2 := by positivity
    linarith [show 6 / g ^ 2 + 42 / g ^ 2 = 48 / g ^ 2 by ring]
  have hpart_c := slope_intra_parabola hApos hg h6g hx (fun i ↦ (hp i).2) hgap_abs hxIcc
  refine ⟨hstrict, hxIcc, hclose,
    slope_inter_parabola hg hstrict hxIcc hy_abs hinter_sep (by linarith),
    fun u v hne ↦ ?_, hpart_c,
    fun _ _ huv hceq ↦ slope_intra_line hN hstrict hxIcc hpart_c huv hceq⟩
  have hnum : |(nextPointSet p A v).2 - (nextPointSet p A u).2| ≤ 4 := by
    linarith [abs_sub (nextPointSet p A v).2 (nextPointSet p A u).2, hy_abs v, hy_abs u]
  have hdiv : |((nextPointSet p A v).2 - (nextPointSet p A u).2) /
      ((nextPointSet p A v).1 - (nextPointSet p A u).1)| ≤ 8 / g := by
    rw [abs_div]; exact (div_le_div₀ (by norm_num) hnum (half_pos hg)
      (hinter_sep v u hne.symm)).trans_eq (by field_simp [hg.ne']; ring)
  have : 0 < 48 / g ^ 2 := by positivity
  linarith [le_abs_self (((nextPointSet p A v).2 - (nextPointSet p A u).2) /
    ((nextPointSet p A v).1 - (nextPointSet p A u).1))]

end Papers.arxiv_1111_3824
