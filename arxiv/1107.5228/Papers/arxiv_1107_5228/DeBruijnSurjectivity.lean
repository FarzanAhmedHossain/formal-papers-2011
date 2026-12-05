module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Dennunzio, Enrico Formenti, Julien
   Provillard, "Non-Uniform Cellular Automata: classes, dynamics, and decidability",
   arXiv:1107.5228 (v1), https://arxiv.org/abs/1107.5228. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1107_5228.HierarchyReductions

/-!
# De Bruijn Graphs and Surjectivity Decidability for Period-One `pν`-CA

This module formalizes the De Bruijn graph construction and the decidability of surjectivity for
spatially periodic non-uniform cellular automata (`pν`-CA) of structural period `1` from Section 5
of *Non-Uniform Cellular Automata: classes, dynamics, and decidability* (`arXiv:1107.5228v1`) by
Alberto Dennunzio, Enrico Formenti, and Julien Provillard under standard Lean axioms.

## Main declarations

* **De Bruijn vertices, overlaps, and block gluing**: `DeBruijnVertex`, `DeBruijnOverlap`,
  `glueWord`, `clampLevel`, `deBruijnGraph_adj_window_clamp`, and `deBruijnGraph_edgeLabel_clamp`.
* **De Bruijn graph and language recognition**: `DeBruijnGraph`, `deBruijnGraph`,
  `DeBruijnGraph.IsValidPath`, and `DeBruijnGraph.Recognizes`.
* **Surjectivity characterizations and constructive decision procedures**:
  `surjective_iff_deBruijnGraph_recognizes`, `surjective_iff_bounded_deBruijnGraph_recognizes`,
  `decidable_surjective_pnuCA_periodOne_of_pos`, `padPeriodOneRadius`, `padPeriodOneNUCA`, and
  `decidable_surjective_pnuCA_periodOne`.

## Source correspondence

Corresponds to Section 5 (lines 787–846) of `latajou.tex`
(`arXiv:1107.5228v1`):

* Definition 5.1 (`\label{def:debrujin}`, lines 793–801): `DeBruijnVertex`, `DeBruijnOverlap`,
  `glueWord`, `DeBruijnGraph`, `deBruijnGraph`.
* Lemma 5.1 (`\label{lem:surj-dec-p-1}`, lines 813–846):
  `surjective_iff_deBruijnGraph_recognizes`, `surjective_iff_bounded_deBruijnGraph_recognizes`,
  `decidable_surjective_pnuCA_periodOne_of_pos`, `decidable_surjective_pnuCA_periodOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

universe u

/-! ### Compactness preimage helper for non-uniform cellular automata -/

section CompactnessHelper

private lemma exists_preimage_of_finite_blocks {A : Type*} [Finite A]
    (H : NonUniformCA A) (y : ℤ → A)
    (hfin : ∀ N : ℕ, ∃ x : ℤ → A, ∀ i : ℤ, |i| ≤ (N : ℤ) → H.globalRule x i = y i) :
    ∃ x : ℤ → A, H.globalRule x = y := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let X : ℕ → Set (ℤ → A) := fun N ↦
    { x : ℤ → A | ∀ i : ℤ, |i| ≤ (N : ℤ) → H.globalRule x i = y i }
  have hX_closed : ∀ N : ℕ, IsClosed (X N) := fun N ↦ by
    have heq : X N = ⋂ i : { i : ℤ // |i| ≤ (N : ℤ) },
        (fun x : ℤ → A ↦ H.globalRule x i.1) ⁻¹' {y i.1} := by ext x; simp [X]
    rw [heq]
    exact isClosed_iInter fun i ↦ (isClosed_discrete _).preimage
      ((continuous_apply i.1).comp H.continuous_globalRule)
  have hX_anti : ∀ N : ℕ, X (N + 1) ⊆ X N := fun N x hx i hi ↦ hx i (by omega)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    X hX_anti hfin (hX_closed 0).isCompact hX_closed
  refine ⟨x, funext fun i ↦ Set.mem_iInter.mp hx i.natAbs i ?_⟩
  rw [abs_le]
  rcases Int.natAbs_eq i with hi | hi <;> omega

end CompactnessHelper

/-! ### De Bruijn vertices, overlaps, and glued windows -/

section DeBruijnGraphDefs

/-- Vertex type `A^{2r} × [-k, k + 1]` of the De Bruijn graph for radius `r` and cutoff `k`. -/
abbrev DeBruijnVertex (A : Type*) (k r : ℕ) : Type _ :=
  (Fin (2 * r) → A) × Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1)

/-- De Bruijn overlap condition `u_{[1, 2r)} = v_{[0, 2r - 1)}` for blocks
`u, v : Fin (2 * r) → A`. -/
def DeBruijnOverlap {A : Type*} {r : ℕ} (u v : Fin (2 * r) → A) : Prop :=
  ∀ j : Fin (2 * r - 1), u ⟨j.1 + 1, by omega⟩ = v ⟨j.1, by omega⟩

/-- Definitional expansion of `DeBruijnOverlap`. -/
theorem deBruijnOverlap_def {A : Type*} {r : ℕ} (u v : Fin (2 * r) → A) :
    DeBruijnOverlap u v = ∀ j : Fin (2 * r - 1), u ⟨j.1 + 1, by omega⟩ = v ⟨j.1, by omega⟩ := rfl

/-- Characterization of `DeBruijnOverlap u v`. -/
@[simp, grind =]
theorem deBruijnOverlap_iff {A : Type*} {r : ℕ} {u v : Fin (2 * r) → A} :
    DeBruijnOverlap u v ↔ ∀ j : Fin (2 * r - 1), u ⟨j.1 + 1, by omega⟩ = v ⟨j.1, by omega⟩ :=
  Iff.rfl

/-- Gluing of two blocks `u, v : Fin (2 * r) → A` (`0 < r`) into a window `u_0 v` of length
`2 * r + 1`. -/
def glueWord {A : Type*} {r : ℕ} (hr : 0 < r) (u v : Fin (2 * r) → A) :
    Fin (2 * r + 1) → A :=
  fun m ↦ if m.1 = 0 then u ⟨0, by omega⟩ else v ⟨m.1 - 1, by omega⟩

/-- Definitional expansion of `glueWord`. -/
theorem glueWord_def {A : Type*} {r : ℕ} (hr : 0 < r) (u v : Fin (2 * r) → A) :
    glueWord hr u v = fun m ↦ if m.1 = 0 then u ⟨0, by omega⟩ else v ⟨m.1 - 1, by omega⟩ := rfl

/-- Pointwise evaluation of `glueWord`. -/
@[simp]
theorem glueWord_apply {A : Type*} {r : ℕ} (hr : 0 < r) (u v : Fin (2 * r) → A)
    (m : Fin (2 * r + 1)) :
    glueWord hr u v m = if m.1 = 0 then u ⟨0, by omega⟩ else v ⟨m.1 - 1, by omega⟩ := rfl

private lemma glueWord_castSucc {A : Type*} {r : ℕ} (hr : 0 < r) {u v : Fin (2 * r) → A}
    (huv : DeBruijnOverlap u v) (j : Fin (2 * r)) :
    glueWord hr u v ⟨j.1, by omega⟩ = u j := by
  by_cases hj : j.1 = 0
  · simp only [glueWord_apply, ite_eq_left hj]
    exact congrArg u (Fin.ext (by dsimp only; omega))
  · simp only [glueWord_apply, ite_eq_right hj]
    exact (huv ⟨j.1 - 1, by omega⟩).symm.trans (congrArg u (Fin.ext (by dsimp only; omega)))

private lemma glueWord_succ {A : Type*} {r : ℕ} (hr : 0 < r) (u v : Fin (2 * r) → A)
    (j : Fin (2 * r)) :
    glueWord hr u v ⟨j.1 + 1, by omega⟩ = v j := by
  simp only [glueWord_apply, ite_eq_right (Nat.succ_ne_zero j.1)]
  exact congrArg v (Fin.ext (by dsimp only; omega))

/-- Gluing consecutive `2 * r`-blocks of a configuration `x : ℤ → A` at sites `i` and `i + 1`
recovers `Dynamics.twoSidedWindow r x i`. -/
theorem glueWord_twoSidedWindow {A : Type*} {r : ℕ} (hr : 0 < r) (x : ℤ → A) (i : ℤ) :
    glueWord hr
      (fun j : Fin (2 * r) ↦ x (i - (r : ℤ) + (j.1 : ℤ)))
      (fun j : Fin (2 * r) ↦ x ((i + 1) - (r : ℤ) + (j.1 : ℤ))) =
      Dynamics.twoSidedWindow r x i := by
  funext m
  simp only [glueWord_apply, Dynamics.twoSidedWindow_apply]
  split_ifs <;> exact congrArg x (by omega)

/-- De Bruijn graph `G = (V, E, ℓ_G)` over alphabet `A`, cutoff `k`, and radius `r`. -/
structure DeBruijnGraph (A : Type*) (k r : ℕ) where
  /-- Directed adjacency relation on `DeBruijnVertex A k r`. -/
  Adj : DeBruijnVertex A k r → DeBruijnVertex A k r → Prop
  /-- Edge labeling `ℓ_G : V × V → A × Fin 2`. -/
  edgeLabel : DeBruijnVertex A k r → DeBruijnVertex A k r → A × Fin 2

/-- Vertex type of a `DeBruijnGraph A k r`. -/
abbrev DeBruijnGraph.Vertex {A : Type*} {k r : ℕ} (_ : DeBruijnGraph A k r) : Type _ :=
  DeBruijnVertex A k r

/-- De Bruijn graph associated to a period-`1` `pν`-CA `H` of uniform radius `0 < r`, cutoff `k`,
right default rule `f`, and left default rule `g`. -/
def deBruijnGraph {A : Type*} (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r) :
    DeBruijnGraph A k r where
  Adj v₁ v₂ :=
    DeBruijnOverlap v₁.1 v₂.1 ∧
      ((v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ)) ∨
        v₁.2.1 + 1 = v₂.2.1 ∨
        (v₁.2.1 = (k : ℤ) + 1 ∧ v₂.2.1 = (k : ℤ) + 1))
  edgeLabel v₁ v₂ :=
    if v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ) then
      (g (glueWord hr v₁.1 v₂.1), 0)
    else if v₁.2.1 + 1 = v₂.2.1 then
      ((H.localRule v₁.2.1).rule
        (fun m ↦ glueWord hr v₁.1 v₂.1
          ⟨m.1, Nat.lt_of_lt_of_eq m.2 (congrArg (fun t ↦ 2 * t + 1) (hH v₁.2.1))⟩), 0)
    else
      (f (glueWord hr v₁.1 v₂.1), 1)

/-- Adjacency characterization for `deBruijnGraph`. -/
@[simp, grind =]
theorem deBruijnGraph_adj {A : Type*} (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (v₁ v₂ : DeBruijnVertex A k r) :
    (deBruijnGraph H k r hr f g hH).Adj v₁ v₂ ↔
      DeBruijnOverlap v₁.1 v₂.1 ∧
        ((v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ)) ∨
          v₁.2.1 + 1 = v₂.2.1 ∨
          (v₁.2.1 = (k : ℤ) + 1 ∧ v₂.2.1 = (k : ℤ) + 1)) := Iff.rfl

/-- Edge-label evaluation for `deBruijnGraph`. -/
theorem deBruijnGraph_edgeLabel {A : Type*} (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (v₁ v₂ : DeBruijnVertex A k r) :
    (deBruijnGraph H k r hr f g hH).edgeLabel v₁ v₂ =
      if v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ) then
        (g (glueWord hr v₁.1 v₂.1), 0)
      else if v₁.2.1 + 1 = v₂.2.1 then
        ((H.localRule v₁.2.1).rule
          (fun m ↦ glueWord hr v₁.1 v₂.1
            ⟨m.1, Nat.lt_of_lt_of_eq m.2 (congrArg (fun t ↦ 2 * t + 1) (hH v₁.2.1))⟩), 0)
      else
        (f (glueWord hr v₁.1 v₂.1), 1) := rfl

/-- Directed path predicate in a `DeBruijnGraph`: every step traverses a valid edge of `G`. -/
def DeBruijnGraph.IsValidPath {A : Type*} {k r : ℕ} (G : DeBruijnGraph A k r)
    {m : ℕ} (p : Fin (m + 1) → G.Vertex) : Prop :=
  ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)

/-- Definitional expansion of `DeBruijnGraph.IsValidPath`. -/
theorem DeBruijnGraph.isValidPath_def {A : Type*} {k r : ℕ} (G : DeBruijnGraph A k r)
    {m : ℕ} (p : Fin (m + 1) → G.Vertex) :
    G.IsValidPath p = ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ) := rfl

/-- Characterization of `DeBruijnGraph.IsValidPath`. -/
@[simp, grind =]
theorem DeBruijnGraph.isValidPath_iff {A : Type*} {k r : ℕ} {G : DeBruijnGraph A k r}
    {m : ℕ} {p : Fin (m + 1) → G.Vertex} :
    G.IsValidPath p ↔ ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ) := Iff.rfl

/-- Recognition of a labeled word `(w, s)` of length `m` by a `DeBruijnGraph` viewed as a finite
automaton in which every vertex may serve as start and end state. -/
def DeBruijnGraph.Recognizes {A : Type*} {k r : ℕ} (G : DeBruijnGraph A k r)
    {m : ℕ} (w : Fin m → A) (s : Fin m → Fin 2) : Prop :=
  ∃ p : Fin (m + 1) → G.Vertex, G.IsValidPath p ∧
    ∀ i : Fin m, G.edgeLabel (p i.castSucc) (p i.succ) = (w i, s i)

/-- Definitional expansion of `DeBruijnGraph.Recognizes`. -/
theorem DeBruijnGraph.recognizes_def {A : Type*} {k r : ℕ} (G : DeBruijnGraph A k r)
    {m : ℕ} (w : Fin m → A) (s : Fin m → Fin 2) :
    G.Recognizes w s =
      (∃ p : Fin (m + 1) → G.Vertex, G.IsValidPath p ∧
        ∀ i : Fin m, G.edgeLabel (p i.castSucc) (p i.succ) = (w i, s i)) := rfl

/-- Characterization of `DeBruijnGraph.Recognizes`. -/
@[simp, grind =]
theorem DeBruijnGraph.recognizes_iff {A : Type*} {k r : ℕ} {G : DeBruijnGraph A k r}
    {m : ℕ} {w : Fin m → A} {s : Fin m → Fin 2} :
    G.Recognizes w s ↔
      ∃ p : Fin (m + 1) → G.Vertex, G.IsValidPath p ∧
        ∀ i : Fin m, G.edgeLabel (p i.castSucc) (p i.succ) = (w i, s i) := Iff.rfl

/-- Clamped integer position in `[-k, k + 1]` associated to site `j : ℤ`. -/
def clampLevel (k : ℕ) (j : ℤ) : Finset.Icc (-(k : ℤ)) ((k : ℤ) + 1) :=
  ⟨max (-(k : ℤ)) (min ((k : ℤ) + 1) j),
    Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩⟩

/-- Underlying integer value of `clampLevel k j`. -/
@[simp]
theorem clampLevel_val (k : ℕ) (j : ℤ) :
    (clampLevel k j).1 = max (-(k : ℤ)) (min ((k : ℤ) + 1) j) := rfl

/-- Consecutive clamped levels `clampLevel k j` and `clampLevel k (j + 1)` satisfy the De Bruijn
level-transition condition. -/
theorem clampLevel_step (k : ℕ) (j : ℤ) :
    ((clampLevel k j).1 = -(k : ℤ) ∧ (clampLevel k (j + 1)).1 = -(k : ℤ)) ∨
      (clampLevel k j).1 + 1 = (clampLevel k (j + 1)).1 ∨
      ((clampLevel k j).1 = (k : ℤ) + 1 ∧ (clampLevel k (j + 1)).1 = (k : ℤ) + 1) := by
  simp only [clampLevel_val]; omega

/-- Consecutive sliding `2 * r`-blocks of any configuration `x : ℤ → A` paired with `clampLevel`
form an edge in `deBruijnGraph`. -/
theorem deBruijnGraph_adj_window_clamp {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (hr : 0 < r) (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (x : ℤ → A) (j : ℤ) :
    (deBruijnGraph H k r hr f g hH).Adj
      ((fun t : Fin (2 * r) ↦ x (j - (r : ℤ) + (t.1 : ℤ))), clampLevel k j)
      ((fun t : Fin (2 * r) ↦ x ((j + 1) - (r : ℤ) + (t.1 : ℤ))), clampLevel k (j + 1)) :=
  ⟨fun _ ↦ congrArg x (by push_cast; omega), clampLevel_step k j⟩

private lemma extractConfig_window {A : Type*} {k r L : ℕ} (hr : 0 < r) (a₀ : A)
    (p : Fin (L + 1) → DeBruijnVertex A k r)
    (hov : ∀ i : Fin L, DeBruijnOverlap (p i.castSucc).1 (p i.succ).1) (s₀ : ℤ) :
    let x : ℤ → A := fun j ↦
      if h0 : 0 ≤ j - s₀ ∧ j - s₀ < 2 * r then (p 0).1 ⟨(j - s₀).natAbs, by omega⟩
      else if h1 : 2 * r ≤ j - s₀ ∧ j - s₀ < L + 2 * r then
        (p ⟨(j - s₀ - (2 * r - 1)).natAbs, by omega⟩).1 ⟨2 * r - 1, by omega⟩
      else a₀
    ∀ i : Fin L,
      Dynamics.twoSidedWindow r x (s₀ + (r : ℤ) + (i.1 : ℤ)) =
        glueWord hr (p i.castSucc).1 (p i.succ).1 := by
  intro x
  have hblock : ∀ i : ℕ, (hi : i ≤ L) → ∀ t : Fin (2 * r),
      x (s₀ + (i : ℤ) + (t.1 : ℤ)) = (p ⟨i, by omega⟩).1 t := by
    intro i; induction i with
    | zero =>
      intro hi t
      have h0 : 0 ≤ (s₀ + ((0 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ ∧
          (s₀ + ((0 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ < 2 * r := by omega
      simp only [x, dite_eq_left h0]; exact congrArg (p 0).1 (Fin.ext (by dsimp only; omega))
    | succ i ih =>
      intro hi t
      by_cases ht : t.1 + 1 < 2 * r
      · have heq : s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ) =
            s₀ + (i : ℤ) + ((⟨t.1 + 1, ht⟩ : Fin (2 * r)).1 : ℤ) := by push_cast; ring
        rw [heq, ih (by omega) ⟨t.1 + 1, ht⟩]; exact hov ⟨i, by omega⟩ ⟨t.1, by omega⟩
      · have h0 : ¬ (0 ≤ (s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ ∧
            (s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ < 2 * r) := by omega
        have h1 : 2 * r ≤ (s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ ∧
            (s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ < L + 2 * r := by omega
        simp only [x, dite_eq_right h0, dite_eq_left h1]
        have hp_eq : (⟨((s₀ + ((i + 1 : ℕ) : ℤ) + (t.1 : ℤ)) - s₀ - (2 * r - 1)).natAbs,
            by omega⟩ : Fin (L + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hp_eq, (Fin.ext (by dsimp only; omega) : (⟨2 * r - 1, by omega⟩ : Fin (2 * r)) = t)]
  intro i; funext m; simp only [Dynamics.twoSidedWindow_apply]
  by_cases hm : m.1 < 2 * r
  · have hcoord : s₀ + (r : ℤ) + (i.1 : ℤ) - (r : ℤ) + (m.1 : ℤ) =
        s₀ + (i.1 : ℤ) + ((⟨m.1, hm⟩ : Fin (2 * r)).1 : ℤ) := by ring
    rw [hcoord, hblock i.1 (by omega) ⟨m.1, hm⟩]
    exact (glueWord_castSucc hr (hov i) ⟨m.1, hm⟩).symm
  · have hcoord : s₀ + (r : ℤ) + (i.1 : ℤ) - (r : ℤ) + (m.1 : ℤ) =
        s₀ + ((i.1 + 1 : ℕ) : ℤ) + ((⟨2 * r - 1, by omega⟩ : Fin (2 * r)).1 : ℤ) := by
      push_cast; omega
    rw [hcoord, hblock (i.1 + 1) (by omega) ⟨2 * r - 1, by omega⟩]
    have hm_fin : m = ⟨(⟨2 * r - 1, by omega⟩ : Fin (2 * r)).1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    exact hm_fin ▸ (glueWord_succ hr (p i.castSucc).1 (p i.succ).1 ⟨2 * r - 1, by omega⟩).symm

private lemma localRule_eq_of_eq {A : Type*} (H : NonUniformCA A) {i j : ℤ} (hij : i = j)
    (w₁ : Fin (2 * (H.localRule i).radius + 1) → A)
    (w₂ : Fin (2 * (H.localRule j).radius + 1) → A)
    (hw : ∀ t : ℕ, (ht₁ : t < 2 * (H.localRule i).radius + 1) →
      (ht₂ : t < 2 * (H.localRule j).radius + 1) → w₁ ⟨t, ht₁⟩ = w₂ ⟨t, ht₂⟩) :
    (H.localRule i).rule w₁ = (H.localRule j).rule w₂ := by
  subst hij; congr 1; funext ⟨t, ht⟩; exact hw t ht ht

/-- Edge-label formula along clamped levels `(u, clampLevel k i) → (v, clampLevel k (i + 1))` when
`glueWord hr u v = Dynamics.twoSidedWindow r x i`. -/
theorem deBruijnGraph_edgeLabel_clamp {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (hr : 0 < r) (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩)
    (x : ℤ → A) (i : ℤ) (u v : Fin (2 * r) → A)
    (huv : glueWord hr u v = Dynamics.twoSidedWindow r x i) :
    (deBruijnGraph H k r hr f g hH).edgeLabel (u, clampLevel k i) (v, clampLevel k (i + 1)) =
      (H.globalRule x i, if i ≤ (k : ℤ) then 0 else 1) := by
  rw [deBruijnGraph_edgeLabel]
  by_cases hlt : i < -(k : ℤ)
  · have hcond : (clampLevel k i).1 = -(k : ℤ) ∧ (clampLevel k (i + 1)).1 = -(k : ℤ) := by
      simp only [clampLevel_val]; omega
    rw [ite_eq_left hcond, ite_eq_left (by omega : i ≤ (k : ℤ)), huv,
      NonUniformCA.globalRule_apply, hg i hlt]
  · by_cases hle : i ≤ (k : ℤ)
    · have hcond1 : ¬ ((clampLevel k i).1 = -(k : ℤ) ∧ (clampLevel k (i + 1)).1 = -(k : ℤ)) := by
        simp only [clampLevel_val]; omega
      have hcond2 : (clampLevel k i).1 + 1 = (clampLevel k (i + 1)).1 := by
        simp only [clampLevel_val]; omega
      rw [ite_eq_right hcond1, ite_eq_left hcond2, ite_eq_left hle, NonUniformCA.globalRule_apply]
      congr 1
      refine localRule_eq_of_eq H (by simp only [clampLevel_val]; omega) _ _ fun t ht₁ ht₂ ↦ ?_
      rw [huv]; simp only [Dynamics.twoSidedWindow_apply, hH i]
    · have hcond1 : ¬ ((clampLevel k i).1 = -(k : ℤ) ∧ (clampLevel k (i + 1)).1 = -(k : ℤ)) := by
        simp only [clampLevel_val]; omega
      have hcond2 : ¬ ((clampLevel k i).1 + 1 = (clampLevel k (i + 1)).1) := by
        simp only [clampLevel_val]; omega
      rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hle, huv,
        NonUniformCA.globalRule_apply, hf i (by omega)]

end DeBruijnGraphDefs

/-! ### Surjectivity characterization and decidability for period-1 `pν`-CA -/

section SurjectivityDecidability

private lemma edgeLabel_snd_eq_one {A : Type*} {H : NonUniformCA A} {k r : ℕ} {hr : 0 < r}
    {f g : (Fin (2 * r + 1) → A) → A} {hH : IsRNUCAWith H r} {v₁ v₂ : DeBruijnVertex A k r}
    (hadj : (deBruijnGraph H k r hr f g hH).Adj v₁ v₂)
    (hbit : ((deBruijnGraph H k r hr f g hH).edgeLabel v₁ v₂).2 = 1) :
    v₁.2.1 = (k : ℤ) + 1 ∧ v₂.2.1 = (k : ℤ) + 1 := by
  rw [deBruijnGraph_edgeLabel] at hbit
  rcases hadj.2 with h1 | h1 | h1
  · rw [ite_eq_left h1] at hbit; exact False.elim (Fin.zero_ne_one hbit)
  · have hlb := (Finset.mem_Icc.mp v₁.2.2).1
    rw [ite_eq_right (by omega), ite_eq_left h1] at hbit
    exact False.elim (Fin.zero_ne_one hbit)
  · exact h1

private lemma edgeLabel_snd_eq_zero {A : Type*} {H : NonUniformCA A} {k r : ℕ} {hr : 0 < r}
    {f g : (Fin (2 * r + 1) → A) → A} {hH : IsRNUCAWith H r} {v₁ v₂ : DeBruijnVertex A k r}
    (hadj : (deBruijnGraph H k r hr f g hH).Adj v₁ v₂)
    (hbit : ((deBruijnGraph H k r hr f g hH).edgeLabel v₁ v₂).2 = 0) :
    (v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ)) ∨ v₁.2.1 + 1 = v₂.2.1 := by
  rw [deBruijnGraph_edgeLabel] at hbit
  rcases hadj.2 with h1 | h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hbit
    exact False.elim (Fin.zero_ne_one hbit.symm)

/-- Characterization of surjectivity for period-`1` `pν`-CA of uniform radius `0 < r` over a
nonempty finite alphabet `A`: `H.globalRule` is surjective if and only if its De Bruijn graph
recognizes the language `(A × {0})^* (A × {1})^*`. -/
theorem surjective_iff_deBruijnGraph_recognizes {A : Type*} [Finite A] [Nonempty A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Function.Surjective H.globalRule ↔
      ∀ n q : ℕ, ∀ w : Fin (n + q) → A,
        (deBruijnGraph H k r hr f g hH).Recognizes w (fun i ↦ if i.1 < n then 0 else 1) := by
  let G := deBruijnGraph H k r hr f g hH
  obtain ⟨a₀⟩ := ‹Nonempty A›
  constructor
  · intro hSurj n q w
    let m : ℤ := (k : ℤ) + 1 - (n : ℤ)
    let y : ℤ → A := fun j ↦
      if h : 0 ≤ j - m ∧ j - m < n + q then w ⟨(j - m).natAbs, by omega⟩ else a₀
    obtain ⟨x, hx⟩ := hSurj y
    let p : Fin (n + q + 1) → G.Vertex := fun i ↦
      (fun t : Fin (2 * r) ↦ x (m + (i.1 : ℤ) - (r : ℤ) + (t.1 : ℤ)),
        clampLevel k (m + (i.1 : ℤ)))
    refine ⟨p, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hplus : m + ((i.1 + 1 : ℕ) : ℤ) = m + (i.1 : ℤ) + 1 := by push_cast; ring
      have hp1 : p i.succ =
          ((fun t : Fin (2 * r) ↦ x ((m + (i.1 : ℤ) + 1) - (r : ℤ) + (t.1 : ℤ))),
            clampLevel k (m + (i.1 : ℤ) + 1)) :=
        Prod.ext (funext fun _ ↦ congrArg x (by dsimp only [Fin.val_succ]; omega))
          (Subtype.ext (by simp only [p, clampLevel_val, Fin.val_succ, hplus]))
      change G.Adj (p i.castSucc) (p i.succ)
      rw [hp1]; exact deBruijnGraph_adj_window_clamp H k r hr f g hH x (m + (i.1 : ℤ))
    · have hplus : m + ((i.1 + 1 : ℕ) : ℤ) = m + (i.1 : ℤ) + 1 := by push_cast; ring
      have hglue : glueWord hr (p i.castSucc).1 (p i.succ).1 =
          Dynamics.twoSidedWindow r x (m + (i.1 : ℤ)) := by
        dsimp only [p, Fin.val_castSucc, Fin.val_succ]
        rw [hplus]; exact glueWord_twoSidedWindow hr x (m + (i.1 : ℤ))
      have hp0 : p i.castSucc = ((p i.castSucc).1, clampLevel k (m + (i.1 : ℤ))) := rfl
      have hp1 : p i.succ = ((p i.succ).1, clampLevel k (m + (i.1 : ℤ) + 1)) :=
        Prod.ext rfl (Subtype.ext (by dsimp only [p, Fin.val_succ]; rw [hplus]))
      have hlab_eq := deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg
        x (m + (i.1 : ℤ)) (p i.castSucc).1 (p i.succ).1 hglue
      change G.edgeLabel (p i.castSucc) (p i.succ) = (w i, if i.1 < n then 0 else 1)
      dsimp only [G]; rw [hp0, hp1, hlab_eq]
      have hy_eq : y (m + (i.1 : ℤ)) = w i := by
        have hrange : 0 ≤ (m + (i.1 : ℤ)) - m ∧ (m + (i.1 : ℤ)) - m < n + q := by omega
        simp only [y, dite_eq_left hrange]
        exact congrArg w (Fin.ext (by dsimp only; omega))
      have hbit : (if m + (i.1 : ℤ) ≤ (k : ℤ) then (0 : Fin 2) else 1) =
          if i.1 < n then 0 else 1 := by
        by_cases hin : i.1 < n
        · rw [ite_eq_left (by omega : m + (i.1 : ℤ) ≤ (k : ℤ)), ite_eq_left hin]
        · rw [ite_eq_right (by omega : ¬ (m + (i.1 : ℤ) ≤ (k : ℤ))), ite_eq_right hin]
      exact Prod.ext ((congrFun hx (m + (i.1 : ℤ))).trans hy_eq) hbit
  · intro hRec y
    refine exists_preimage_of_finite_blocks H y fun N ↦ ?_
    let M : ℕ := max N (k + 1)
    let n : ℕ := M + k + 1
    let q : ℕ := M - k
    let w : Fin (n + q) → A := fun i ↦ y (-(M : ℤ) + (i.1 : ℤ))
    obtain ⟨p, hp_adj, hp_lab⟩ := hRec n q w
    have hov : ∀ i : Fin (n + q), DeBruijnOverlap (p i.castSucc).1 (p i.succ).1 :=
      fun i ↦ (hp_adj i).1
    let x := fun j : ℤ ↦
      if h0 : 0 ≤ j - (-(M : ℤ) - (r : ℤ)) ∧ j - (-(M : ℤ) - (r : ℤ)) < 2 * r then
        (p 0).1 ⟨(j - (-(M : ℤ) - (r : ℤ))).natAbs, by omega⟩
      else if h1 : 2 * r ≤ j - (-(M : ℤ) - (r : ℤ)) ∧
          j - (-(M : ℤ) - (r : ℤ)) < (n + q) + 2 * r then
        (p ⟨(j - (-(M : ℤ) - (r : ℤ)) - (2 * r - 1)).natAbs, by omega⟩).1 ⟨2 * r - 1, by omega⟩
      else a₀
    have hwin : ∀ i : Fin (n + q),
        Dynamics.twoSidedWindow r x (-(M : ℤ) + (i.1 : ℤ)) =
          glueWord hr (p i.castSucc).1 (p i.succ).1 := fun i ↦ by
      have hcoord : (-(M : ℤ) - (r : ℤ)) + (r : ℤ) + (i.1 : ℤ) = -(M : ℤ) + (i.1 : ℤ) := by ring
      rw [← hcoord]; exact extractConfig_window hr a₀ p hov (-(M : ℤ) - (r : ℤ)) i
    have hone_edge : ∀ i : ℕ, n ≤ i → (hil : i < n + q) →
        (p (⟨i, hil⟩ : Fin (n + q)).castSucc).2.1 = (k : ℤ) + 1 ∧
          (p (⟨i, hil⟩ : Fin (n + q)).succ).2.1 = (k : ℤ) + 1 := fun i hn_le hil ↦
      edgeLabel_snd_eq_one (hp_adj ⟨i, hil⟩)
        ((congrArg Prod.snd (hp_lab ⟨i, hil⟩)).trans (ite_eq_right (by omega : ¬ (i < n))))
    have hge_n : ∀ i : ℕ, n ≤ i → (hi' : i ≤ n + q) → (p ⟨i, by omega⟩).2.1 = (k : ℤ) + 1 := by
      intro i hi hi'
      by_cases hitop : i = n + q
      · subst hitop
        have hil : n + q - 1 < n + q := by omega
        have h := (hone_edge (n + q - 1) (by omega) hil).2
        have hsucc : (⟨n + q - 1, hil⟩ : Fin (n + q)).succ = ⟨n + q, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        rwa [hsucc] at h
      · exact (hone_edge i hi (by omega)).1
    have hle_n : ∀ i : ℕ, (hi : i ≤ n) →
        (p ⟨i, by omega⟩).2.1 = max (-(k : ℤ)) (-(M : ℤ) + (i : ℤ)) := by
      suffices ∀ d i : ℕ, (hi : i ≤ n) → n - i = d →
          (p ⟨i, by omega⟩).2.1 = max (-(k : ℤ)) (-(M : ℤ) + (i : ℤ)) from
        fun i hi ↦ this (n - i) i hi rfl
      intro d; induction d with
      | zero =>
        intro i hi hsub
        have hin : i = n := by omega
        subst hin; rw [hge_n n le_rfl (by omega)]; omega
      | succ d ih =>
        intro i hi hsub
        have hi_lt : i < n := by omega
        have hi_lt' : i < n + q := by omega
        have ih_next := ih (i + 1) (by omega) (by omega)
        have hcast : (⟨i, hi_lt'⟩ : Fin (n + q)).castSucc = ⟨i, by omega⟩ := Fin.ext rfl
        have hsucc : (⟨i, hi_lt'⟩ : Fin (n + q)).succ = ⟨i + 1, by omega⟩ := Fin.ext rfl
        rcases edgeLabel_snd_eq_zero (hp_adj ⟨i, hi_lt'⟩)
          ((congrArg Prod.snd (hp_lab ⟨i, hi_lt'⟩)).trans (ite_eq_left hi_lt)) with
            ⟨h1, h2⟩ | h12
        · rw [hcast] at h1; rw [hsucc, ih_next] at h2; rw [h1]; omega
        · rw [hcast, hsucc] at h12
          have hlb := (Finset.mem_Icc.mp (p ⟨i, by omega⟩).2.2).1
          omega
    have hp_lev : ∀ j : ℕ, (hj : j ≤ n + q) →
        (p ⟨j, by omega⟩).2 = clampLevel k (-(M : ℤ) + (j : ℤ)) := fun j hj ↦ by
      apply Subtype.ext; simp only [clampLevel_val]
      by_cases hjn : j ≤ n
      · rw [hle_n j hjn]; omega
      · rw [hge_n j (by omega) hj]; omega
    refine ⟨x, fun s hs ↦ ?_⟩
    rw [abs_le] at hs
    let idx : Fin (n + q) := ⟨(s + (M : ℤ)).natAbs, by omega⟩
    have hs_eq : s = -(M : ℤ) + (idx.1 : ℤ) := by dsimp only [idx]; omega
    rw [hs_eq]
    have hp0 : p idx.castSucc = ((p idx.castSucc).1, clampLevel k (-(M : ℤ) + (idx.1 : ℤ))) :=
      Prod.ext rfl (hp_lev idx.1 (by omega))
    have hp1 : p idx.succ = ((p idx.succ).1, clampLevel k (-(M : ℤ) + (idx.1 : ℤ) + 1)) := by
      refine Prod.ext rfl ?_
      have hplus : -(M : ℤ) + ((idx.1 + 1 : ℕ) : ℤ) = -(M : ℤ) + (idx.1 : ℤ) + 1 := by
        push_cast; ring
      rw [← hplus]; exact hp_lev (idx.1 + 1) (by omega)
    have hlab_eq := deBruijnGraph_edgeLabel_clamp H k r hr f g hH hf hg
      x (-(M : ℤ) + (idx.1 : ℤ)) (p idx.castSucc).1 (p idx.succ).1 (hwin idx).symm
    have hlab := congrArg Prod.fst (hp_lab idx)
    rw [hp0, hp1, hlab_eq] at hlab
    exact hlab

private def stepReachSet {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj]
    (S : Finset G.Vertex) (a : A) (b : Fin 2) : Finset G.Vertex :=
  Finset.univ.filter fun v' ↦ ∃ v ∈ S, G.Adj v v' ∧ G.edgeLabel v v' = (a, b)

private def reachSet {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj]
    (S : Finset G.Vertex) : List (A × Fin 2) → Finset G.Vertex
  | [] => S
  | (a, b) :: rest => reachSet G (stepReachSet G S a b) rest

private lemma reachSet_append {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj]
    (S : Finset G.Vertex) (u₁ u₂ : List (A × Fin 2)) :
    reachSet G S (u₁ ++ u₂) = reachSet G (reachSet G S u₁) u₂ := by
  induction u₁ generalizing S with
  | nil => rfl
  | cons hd tl ih => exact ih (stepReachSet G S hd.1 hd.2)

private lemma mem_reachSet_iff {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj] :
    ∀ (u : List (A × Fin 2)) (S : Finset G.Vertex) (v' : G.Vertex),
      v' ∈ reachSet G S u ↔
        ∃ p : Fin (u.length + 1) → G.Vertex, p 0 ∈ S ∧ p ⟨u.length, Nat.lt_succ_self _⟩ = v' ∧
          ∀ i : Fin u.length, G.Adj (p i.castSucc) (p i.succ) ∧
            G.edgeLabel (p i.castSucc) (p i.succ) = u[i.1]
  | [], S, v' => by
    simp only [reachSet, List.length_nil]
    refine ⟨fun hv' ↦ ⟨fun _ ↦ v', hv', rfl, fun i ↦ Fin.elim0 i⟩, ?_⟩
    rintro ⟨p, hp0, hp1, _⟩
    have h0 : (0 : Fin 1) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
    rwa [← hp1, ← h0]
  | (a, b) :: rest, S, v' => by
    rw [reachSet, mem_reachSet_iff G rest (stepReachSet G S a b) v']
    constructor
    · rintro ⟨p, hp0, hpend, hpstep⟩
      simp only [stepReachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
      obtain ⟨v₀, hv₀, hadj₀, hlab₀⟩ := hp0
      refine ⟨Fin.cons v₀ p, hv₀, hpend, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
      · have hcs : (0 : Fin (rest.length + 1)).castSucc = 0 := rfl
        have hs : (0 : Fin (rest.length + 1)).succ = 1 := rfl
        rw [hcs, hs, Fin.cons_zero, Fin.cons_one]; exact ⟨hadj₀, hlab₀⟩
      · simp only [Fin.castSucc_succ, Fin.cons_succ]; exact hpstep j
    · rintro ⟨q, hq0, hqend, hqstep⟩
      refine ⟨Fin.tail q, ?_, hqend, fun i ↦ hqstep i.succ⟩
      simp only [stepReachSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q 0, hq0, hqstep 0⟩

private lemma recognizes_iff_reachSet {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj]
    {m : ℕ} (w : Fin m → A) (s : Fin m → Fin 2) :
    G.Recognizes w s ↔
      (reachSet G Finset.univ (List.ofFn fun i : Fin m ↦ (w i, s i))).Nonempty := by
  have hu_len : (List.ofFn fun i : Fin m ↦ (w i, s i)).length = m := List.length_ofFn
  constructor
  · rintro ⟨p, hpadj, hplab⟩
    refine ⟨p ⟨m, Nat.lt_succ_self m⟩, (mem_reachSet_iff G _ _ _).mpr ?_⟩
    exact ⟨fun t ↦ p ⟨t.1, by omega⟩, Finset.mem_univ _, congrArg p (Fin.ext hu_len),
      fun i ↦ ⟨hpadj ⟨i.1, by omega⟩, (hplab ⟨i.1, by omega⟩).trans (by simp)⟩⟩
  · rintro ⟨v', hv'⟩
    obtain ⟨p, _, _, hpstep⟩ := (mem_reachSet_iff G _ _ _).mp hv'
    exact ⟨fun t ↦ p ⟨t.1, by omega⟩, fun i ↦ (hpstep ⟨i.1, by omega⟩).1,
      fun i ↦ (hpstep ⟨i.1, by omega⟩).2.trans (by simp)⟩

private lemma reachSet_excise {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj] (b : Fin 2)
    (T : Finset G.Vertex) (u : List (A × Fin 2)) (i j : ℕ) (hij : i < j) (hj : j ≤ u.length)
    (hub : ∀ x ∈ u, x.2 = b) (hQ : reachSet G T (u.take i) = reachSet G T (u.take j)) :
    (u.take i ++ u.drop j).length < u.length ∧
      (∀ x ∈ u.take i ++ u.drop j, x.2 = b) ∧
      reachSet G T (u.take i ++ u.drop j) = reachSet G T u := by
  refine ⟨by simp only [List.length_append, List.length_take, List.length_drop]; omega,
    fun x hx ↦ ?_, by rw [reachSet_append, hQ, ← reachSet_append, List.take_append_drop]⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hub x (List.mem_of_mem_take hx)
  · exact hub x (List.mem_of_mem_drop hx)

private lemma exists_short_uniform_bit_word {A : Type*} [Fintype A] [DecidableEq A] {k r : ℕ}
    (G : DeBruijnGraph A k r) [DecidableRel G.Adj] (b : Fin 2)
    (m : ℕ) (T : Finset G.Vertex) (u : List (A × Fin 2))
    (hum : u.length = m) (hub : ∀ x ∈ u, x.2 = b) :
    ∃ u' : List (A × Fin 2), u'.length ≤ 2 ^ Fintype.card G.Vertex ∧
      (∀ x ∈ u', x.2 = b) ∧ reachSet G T u' = reachSet G T u := by
  by_cases hm : m ≤ 2 ^ Fintype.card G.Vertex
  · exact ⟨u, hum ▸ hm, hub, rfl⟩
  · let Q : Fin (m + 1) → Finset G.Vertex := fun t ↦ reachSet G T (u.take t.1)
    have hcard : Fintype.card (Finset G.Vertex) < Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_finset, Fintype.card_fin]; omega
    obtain ⟨t₁, t₂, hne, hQ⟩ := Fintype.exists_ne_map_eq_of_card_lt Q hcard
    obtain ⟨i, j, hij, hj, hQij⟩ : ∃ i j : ℕ,
        i < j ∧ j ≤ u.length ∧ reachSet G T (u.take i) = reachSet G T (u.take j) :=
      if h12 : t₁.1 < t₂.1 then ⟨t₁.1, t₂.1, h12, by omega, hQ⟩
      else ⟨t₂.1, t₁.1, by omega, by omega, hQ.symm⟩
    obtain ⟨hlen, hbit, hreach⟩ := reachSet_excise G b T u i j hij hj hub hQij
    obtain ⟨u', hu'len, hu'bit, hu'reach⟩ := exists_short_uniform_bit_word G b
      (u.take i ++ u.drop j).length T (u.take i ++ u.drop j) rfl hbit
    exact ⟨u', hu'len, hu'bit, hu'reach.trans hreach⟩
termination_by m

/-- Bounded word-length characterization of surjectivity via the powerset automaton of the
De Bruijn graph, bounding both `0`-run length `n` and `1`-run length `q` by
`2 ^ Fintype.card (DeBruijnVertex A k r)`. -/
theorem surjective_iff_bounded_deBruijnGraph_recognizes {A : Type*} [Fintype A] [Nonempty A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Function.Surjective H.globalRule ↔
      ∀ n ≤ 2 ^ Fintype.card (DeBruijnVertex A k r),
        ∀ q ≤ 2 ^ Fintype.card (DeBruijnVertex A k r),
          ∀ w : Fin (n + q) → A,
            (deBruijnGraph H k r hr f g hH).Recognizes w (fun i ↦ if i.1 < n then 0 else 1) := by
  classical
  let G := deBruijnGraph H k r hr f g hH
  rw [surjective_iff_deBruijnGraph_recognizes H k r hr f g hH hf hg]
  refine ⟨fun h n _ q _ w ↦ h n q w, fun h n q w ↦ ?_⟩
  let u : List (A × Fin 2) := List.ofFn fun i : Fin (n + q) ↦ (w i, if i.1 < n then 0 else 1)
  have hu_zero_bit : ∀ x ∈ u.take n, x.2 = 0 := fun x hx ↦ by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    have hlt_n : j < n := by
      have hj' := hj; simp only [List.length_take, u, List.length_ofFn] at hj'; omega
    exact (congrArg Prod.snd hjeq).symm.trans
      (by simp only [List.getElem_take, u, List.getElem_ofFn, ite_eq_left hlt_n])
  have hu_one_bit : ∀ x ∈ u.drop n, x.2 = 1 := fun x hx ↦ by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    exact (congrArg Prod.snd hjeq).symm.trans (by
      simp only [List.getElem_drop, u, List.getElem_ofFn, ite_eq_right (by omega : ¬ (n + j < n))])
  obtain ⟨u_zero', huz_len, huz_bit, huz_reach⟩ :=
    exists_short_uniform_bit_word G 0 (u.take n).length Finset.univ (u.take n) rfl hu_zero_bit
  obtain ⟨u_one', huo_len, huo_bit, huo_reach⟩ :=
    exists_short_uniform_bit_word G 1 (u.drop n).length (reachSet G Finset.univ u_zero')
      (u.drop n) rfl hu_one_bit
  let n' := u_zero'.length
  let q' := u_one'.length
  let u' := u_zero' ++ u_one'
  have hu'_len : u'.length = n' + q' := List.length_append
  let w' : Fin (n' + q') → A := fun i ↦ (u'[i.1]'(by omega)).1
  have hu'_eq : (List.ofFn fun i : Fin (n' + q') ↦ (w' i, if i.1 < n' then 0 else 1)) = u' := by
    refine List.ext_getElem (by simp [hu'_len]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, w']
    rcases lt_or_ge i n' with hin' | hin'
    · rw [ite_eq_left hin']
      exact Prod.ext rfl (huz_bit _ (List.getElem_append_left hin' ▸ List.getElem_mem _)).symm
    · rw [ite_eq_right (by omega : ¬ (i < n'))]
      exact Prod.ext rfl (huo_bit _ (List.getElem_append_right hin' ▸ List.getElem_mem _)).symm
  have hrec' := h n' huz_len q' huo_len w'
  rw [recognizes_iff_reachSet, hu'_eq] at hrec'
  rw [recognizes_iff_reachSet]
  have hreach_eq : reachSet G Finset.univ u' = reachSet G Finset.univ u := by
    dsimp only [u']; rw [reachSet_append, huo_reach, huz_reach, ← reachSet_append,
      List.take_append_drop]
  rwa [← hreach_eq]

/-- Constructive decision procedure for surjectivity of a period-`1` `pν`-CA of uniform positive
radius `0 < r`. -/
def decidable_surjective_pnuCA_periodOne_of_pos {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r : ℕ) (hr : 0 < r)
    (f g : (Fin (2 * r + 1) → A) → A) (hH : IsRNUCAWith H r)
    (hf : ∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f⟩)
    (hg : ∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g⟩) :
    Decidable (Function.Surjective H.globalRule) :=
  if hne : (Finset.univ : Finset A).Nonempty then
    let G := deBruijnGraph H k r hr f g hH
    let _ : DecidableRel (@DeBruijnOverlap A r) := fun _ _ ↦ Fintype.decidableForallFintype
    let _ : DecidableRel G.Adj := fun v₁ v₂ ↦
      decidable_of_iff
        (DeBruijnOverlap v₁.1 v₂.1 ∧
          ((v₁.2.1 = -(k : ℤ) ∧ v₂.2.1 = -(k : ℤ)) ∨
            v₁.2.1 + 1 = v₂.2.1 ∨
            (v₁.2.1 = (k : ℤ) + 1 ∧ v₂.2.1 = (k : ℤ) + 1)))
        (deBruijnGraph_adj H k r hr f g hH v₁ v₂).symm
    let _ : ∀ {m : ℕ}, DecidablePred (fun p : Fin (m + 1) → G.Vertex ↦ G.IsValidPath p) :=
      fun {m} p ↦
        decidable_of_iff (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) G.isValidPath_iff.symm
    let _ : ∀ {m : ℕ} (w : Fin m → A) (s : Fin m → Fin 2), Decidable (G.Recognizes w s) :=
      fun {m} w s ↦
        decidable_of_iff
          (∃ p : Fin (m + 1) → G.Vertex, G.IsValidPath p ∧
            ∀ i : Fin m, G.edgeLabel (p i.castSucc) (p i.succ) = (w i, s i))
          G.recognizes_iff.symm
    have hneA : Nonempty A := Finset.univ_nonempty_iff.mp hne
    have hiff : Function.Surjective H.globalRule ↔
        ∀ n ∈ Finset.Iic (2 ^ Fintype.card (DeBruijnVertex A k r)),
          ∀ q ∈ Finset.Iic (2 ^ Fintype.card (DeBruijnVertex A k r)),
            ∀ w : Fin (n + q) → A,
              G.Recognizes w (fun i ↦ if i.1 < n then 0 else 1) := by
      rw [@surjective_iff_bounded_deBruijnGraph_recognizes A _ hneA H k r hr f g hH hf hg]
      simp only [Finset.mem_Iic]; rfl
    decidable_of_iff _ hiff.symm
  else
    isTrue fun y ↦ False.elim (hne ⟨y 0, Finset.mem_univ _⟩)

/-- Uniform positive radius `max 1 (max r R₀)` used to pad any period-`1` `pν`-CA `H`. -/
def padPeriodOneRadius {A : Type*} (H : NonUniformCA A) (k r : ℕ) : ℕ :=
  max 1 (max r ((Finset.Icc (-(k : ℤ)) (k : ℤ)).sup fun i ↦ (H.localRule i).radius))

/-- Positivity of `padPeriodOneRadius H k r`. -/
theorem padPeriodOneRadius_pos {A : Type*} (H : NonUniformCA A) (k r : ℕ) :
    0 < padPeriodOneRadius H k r := by dsimp only [padPeriodOneRadius]; omega

/-- Every site radius of a period-`1` `pν`-CA `H` is bounded by `padPeriodOneRadius H k r`. -/
theorem localRule_radius_le_padPeriodOneRadius {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (f g : Fin 1 → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r 1 f g) (i : ℤ) :
    (H.localRule i).radius ≤ padPeriodOneRadius H k r := by
  obtain ⟨_, hf, hg⟩ := hH; dsimp only [padPeriodOneRadius]
  by_cases hi : i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
  · exact (Finset.le_sup (f := fun j ↦ (H.localRule j).radius) hi).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Finset.mem_Icc, not_and, not_le] at hi
    rcases lt_or_ge i (-(k : ℤ)) with hlt | hge
    · rw [hg i hlt]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hf i (hi hge)]; exact (le_max_left _ _).trans (le_max_right _ _)

/-- Equivalent `rν`-CA of uniform positive radius `padPeriodOneRadius H k r` obtained by padding
every local rule of a period-`1` `pν`-CA `H`. -/
def padPeriodOneNUCA {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (f g : Fin 1 → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r 1 f g) :
    NonUniformCA A where
  localRule i := padLocalRule (H.localRule i) (padPeriodOneRadius H k r)
    (localRule_radius_le_padPeriodOneRadius H k r f g hH i)

/-- Padded tail rule at radius `padPeriodOneRadius H k r`. -/
def padPeriodOneDefaultRule {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (τ : Fin 1 → (Fin (2 * r + 1) → A) → A) :
    (Fin (2 * padPeriodOneRadius H k r + 1) → A) → A :=
  (padLocalRule ⟨r, τ 0⟩ (padPeriodOneRadius H k r) (by dsimp [padPeriodOneRadius]; omega)).rule

/-- `padPeriodOneNUCA` has uniform radius `padPeriodOneRadius H k r` and the same global rule as
`H`. -/
theorem padPeriodOneNUCA_spec {A : Type*} (H : NonUniformCA A) (k r : ℕ)
    (f g : Fin 1 → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r 1 f g) :
    IsRNUCAWith (padPeriodOneNUCA H k r f g hH) (padPeriodOneRadius H k r) ∧
      (∀ i : ℤ, (k : ℤ) < i → (padPeriodOneNUCA H k r f g hH).localRule i =
        ⟨padPeriodOneRadius H k r, padPeriodOneDefaultRule H k r f⟩) ∧
      (∀ i : ℤ, i < -(k : ℤ) → (padPeriodOneNUCA H k r f g hH).localRule i =
        ⟨padPeriodOneRadius H k r, padPeriodOneDefaultRule H k r g⟩) ∧
      (padPeriodOneNUCA H k r f g hH).globalRule = H.globalRule := by
  have ⟨hp, hf, hg⟩ := hH
  refine ⟨fun _ ↦ rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, funext fun x ↦ funext fun i ↦
    padLocalRule_apply (H.localRule i) (padPeriodOneRadius H k r)
      (localRule_radius_le_padPeriodOneRadius H k r f g hH i) x i⟩
  · have hloc : H.localRule i = ⟨r, f 0⟩ :=
      (hf i hi).trans (by rw [Subsingleton.elim (intModFin i 1 hp) 0])
    ext; · rfl
    refine heq_of_eq (funext fun w ↦ ?_); dsimp only [padPeriodOneNUCA, padPeriodOneDefaultRule]
    generalize localRule_radius_le_padPeriodOneRadius H k r f g hH i = hr₁
    revert w hr₁; rw [hloc]; intro _ _; rfl
  · have hloc : H.localRule i = ⟨r, g 0⟩ :=
      (hg i hi).trans (by rw [Subsingleton.elim (intModFin i 1 hp) 0])
    ext; · rfl
    refine heq_of_eq (funext fun w ↦ ?_); dsimp only [padPeriodOneNUCA, padPeriodOneDefaultRule]
    generalize localRule_radius_le_padPeriodOneRadius H k r f g hH i = hr₁
    revert w hr₁; rw [hloc]; intro _ _; rfl

/-- Constructive decision procedure for surjectivity of any period-`1` `pν`-CA over a finite
alphabet `A` (allowing arbitrary site radii inside `[-k, k]` and arbitrary `r : ℕ`). -/
def decidable_surjective_pnuCA_periodOne {A : Type u} [Fintype A] [DecidableEq A]
    (H : NonUniformCA A) (k r : ℕ)
    (f g : Fin 1 → (Fin (2 * r + 1) → A) → A) (hH : IsPNUCAWith H k r 1 f g) :
    Decidable (Function.Surjective H.globalRule) :=
  let hspec := padPeriodOneNUCA_spec H k r f g hH
  let _ := decidable_surjective_pnuCA_periodOne_of_pos (padPeriodOneNUCA H k r f g hH) k
    (padPeriodOneRadius H k r) (padPeriodOneRadius_pos H k r)
    (padPeriodOneDefaultRule H k r f) (padPeriodOneDefaultRule H k r g)
    hspec.1 hspec.2.1 hspec.2.2.1
  decidable_of_iff (Function.Surjective (padPeriodOneNUCA H k r f g hH).globalRule)
    (by rw [hspec.2.2.2])

end SurjectivityDecidability

end Papers.arxiv_1107_5228

end
