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

public import Papers.arxiv_1107_5228.Basic
public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Dynamical Definitions for Non-Uniform Cellular Automata

This module defines periodicity, ultimate periodicity, equicontinuity points, equicontinuity,
almost equicontinuity, blocking words, and strongly blocking words for discrete-time dynamical
systems and cellular automata on configuration spaces over discrete alphabets under standard Lean
axioms.

## Main declarations

* **Periodic and ultimately periodic dynamics**: `IsPeriodicPt`, `IsUltimatelyPeriodicPt`, and
  `IsUltimatelyPeriodic`.
* **Equicontinuity, sensitivity, and almost equicontinuity**: `IsEquicontinuityPt`,
  `equicontinuityPts`, `IsEquicontinuous`, `IsAlmostEquicontinuous`,
  `isEquicontinuous_iff_forall_isEquicontinuityPt`, `IsEquicontinuous.isAlmostEquicontinuous`,
  `isSensitive_of_isPositivelyExpansive`, `not_isEquicontinuityPt_of_isSensitive`, and
  `not_isAlmostEquicontinuous_of_isSensitive`.
* **Blocking and strongly blocking words**: `IsBlockingWord` and `IsStronglyBlockingWord`,
  together with `IsStronglyBlockingWord.isBlockingWord`.

## Source correspondence

Corresponds to Section 2 (DTDS definitions) and Section 6 (Definition 6.2) of
`latajou.tex` (`arXiv:1107.5228v1`):

* Periodic and ultimately periodic points: `IsPeriodicPt`, `IsUltimatelyPeriodicPt`,
  `IsUltimatelyPeriodic`.
* Positive expansivity implies sensitivity on perfect spaces, equicontinuity points,
  equicontinuity, and almost equicontinuity: `isSensitive_of_isPositivelyExpansive`,
  `IsEquicontinuityPt`, `equicontinuityPts`, `IsEquicontinuous`, `IsAlmostEquicontinuous`.
* Blocking words and strongly `s`-blocking words: `IsBlockingWord`, `IsStronglyBlockingWord`.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### Periodic and ultimately periodic points and systems -/

section Periodicity

/-- A point `x : α` is periodic for `G : α → α` if `G^[p] x = x` for some positive integer
`p > 0`. -/
def IsPeriodicPt {α : Type*} (G : α → α) (x : α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ G^[p] x = x

/-- Definitional expansion of `IsPeriodicPt`. -/
theorem isPeriodicPt_def {α : Type*} (G : α → α) (x : α) :
    IsPeriodicPt G x = ∃ p : ℕ, 0 < p ∧ G^[p] x = x := rfl

/-- Characterization of `IsPeriodicPt G x`. -/
@[simp, grind =]
theorem isPeriodicPt_iff {α : Type*} {G : α → α} {x : α} :
    IsPeriodicPt G x ↔ ∃ p : ℕ, 0 < p ∧ G^[p] x = x := Iff.rfl

/-- A point `x : α` is ultimately periodic for `G : α → α` if `G^[p + q] x = G^[q] x` for some
positive period `p > 0` and pre-period `q : ℕ`. -/
def IsUltimatelyPeriodicPt {α : Type*} (G : α → α) (x : α) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ G^[p + q] x = G^[q] x

/-- Definitional expansion of `IsUltimatelyPeriodicPt`. -/
theorem isUltimatelyPeriodicPt_def {α : Type*} (G : α → α) (x : α) :
    IsUltimatelyPeriodicPt G x = ∃ p q : ℕ, 0 < p ∧ G^[p + q] x = G^[q] x := rfl

/-- Characterization of `IsUltimatelyPeriodicPt G x`. -/
@[simp, grind =]
theorem isUltimatelyPeriodicPt_iff {α : Type*} {G : α → α} {x : α} :
    IsUltimatelyPeriodicPt G x ↔ ∃ p q : ℕ, 0 < p ∧ G^[p + q] x = G^[q] x := Iff.rfl

/-- A point `x` is ultimately periodic if and only if some forward iterate `G^[q] x` is
periodic. -/
theorem isUltimatelyPeriodicPt_iff_exists_isPeriodicPt {α : Type*} {G : α → α} {x : α} :
    IsUltimatelyPeriodicPt G x ↔ ∃ q : ℕ, IsPeriodicPt G (G^[q] x) := by
  constructor
  · rintro ⟨p, q, hp, hpq⟩
    exact ⟨q, p, hp, by rw [← Function.iterate_add_apply]; exact hpq⟩
  · rintro ⟨q, p, hp, hpq⟩
    exact ⟨p, q, hp, by rw [Function.iterate_add_apply]; exact hpq⟩

/-- A map `G : α → α` is ultimately periodic if `G^[p + q] x = G^[q] x` for all `x : α` with
shared positive period `p > 0` and pre-period `q : ℕ`. -/
def IsUltimatelyPeriodic {α : Type*} (G : α → α) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ ∀ x : α, G^[p + q] x = G^[q] x

/-- Definitional expansion of `IsUltimatelyPeriodic`. -/
theorem isUltimatelyPeriodic_def {α : Type*} (G : α → α) :
    IsUltimatelyPeriodic G = ∃ p q : ℕ, 0 < p ∧ ∀ x : α, G^[p + q] x = G^[q] x := rfl

/-- Characterization of `IsUltimatelyPeriodic G`. -/
@[simp, grind =]
theorem isUltimatelyPeriodic_iff {α : Type*} {G : α → α} :
    IsUltimatelyPeriodic G ↔ ∃ p q : ℕ, 0 < p ∧ ∀ x : α, G^[p + q] x = G^[q] x := Iff.rfl

end Periodicity

/-! ### Equicontinuity points, equicontinuity, and almost equicontinuity -/

section Equicontinuity

/-- A point `x : X` is an equicontinuity point of `G : X → X` on a metric space `X` if forward
orbits starting sufficiently close to `x` stay uniformly close to the orbit of `x`. -/
def IsEquicontinuityPt {X : Type*} [MetricSpace X] (G : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ∀ n : ℕ, dist (G^[n] y) (G^[n] x) < ε

/-- Definitional expansion of `IsEquicontinuityPt`. -/
theorem isEquicontinuityPt_def {X : Type*} [MetricSpace X] (G : X → X) (x : X) :
    IsEquicontinuityPt G x =
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ∀ n : ℕ, dist (G^[n] y) (G^[n] x) < ε := rfl

/-- Characterization of `IsEquicontinuityPt G x`. -/
@[simp, grind =]
theorem isEquicontinuityPt_iff {X : Type*} [MetricSpace X] {G : X → X} {x : X} :
    IsEquicontinuityPt G x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ∀ n : ℕ, dist (G^[n] y) (G^[n] x) < ε := Iff.rfl

/-- The set of all equicontinuity points of `G : X → X`. -/
def equicontinuityPts {X : Type*} [MetricSpace X] (G : X → X) : Set X :=
  { x : X | IsEquicontinuityPt G x }

/-- Definitional expansion of `equicontinuityPts`. -/
theorem equicontinuityPts_def {X : Type*} [MetricSpace X] (G : X → X) :
    equicontinuityPts G = { x : X | IsEquicontinuityPt G x } := rfl

/-- Membership characterization for `equicontinuityPts G`. -/
@[simp, grind =]
theorem mem_equicontinuityPts_iff {X : Type*} [MetricSpace X] {G : X → X} {x : X} :
    x ∈ equicontinuityPts G ↔ IsEquicontinuityPt G x := Iff.rfl

/-- A map `G : X → X` on a metric space `X` is equicontinuous if the family of forward iterates
`{G^[n] | n : ℕ}` is uniformly equicontinuous on `X`. -/
def IsEquicontinuous {X : Type*} [MetricSpace X] (G : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (G^[n] x) (G^[n] y) < ε

/-- Definitional expansion of `IsEquicontinuous`. -/
theorem isEquicontinuous_def {X : Type*} [MetricSpace X] (G : X → X) :
    IsEquicontinuous G =
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (G^[n] x) (G^[n] y) < ε := rfl

/-- Characterization of `IsEquicontinuous G`. -/
@[simp, grind =]
theorem isEquicontinuous_iff {X : Type*} [MetricSpace X] {G : X → X} :
    IsEquicontinuous G ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (G^[n] x) (G^[n] y) < ε := Iff.rfl

/-- A map `G : X → X` on a metric space `X` is almost equicontinuous if the set of its
equicontinuity points is residual in `X`. -/
def IsAlmostEquicontinuous {X : Type*} [MetricSpace X] (G : X → X) : Prop :=
  equicontinuityPts G ∈ residual X

/-- Definitional expansion of `IsAlmostEquicontinuous`. -/
theorem isAlmostEquicontinuous_def {X : Type*} [MetricSpace X] (G : X → X) :
    IsAlmostEquicontinuous G = (equicontinuityPts G ∈ residual X) := rfl

/-- Characterization of `IsAlmostEquicontinuous G`. -/
@[simp, grind =]
theorem isAlmostEquicontinuous_iff {X : Type*} [MetricSpace X] {G : X → X} :
    IsAlmostEquicontinuous G ↔ equicontinuityPts G ∈ residual X := Iff.rfl

/-- Every point of an equicontinuous system is an equicontinuity point. -/
theorem IsEquicontinuous.isEquicontinuityPt {X : Type*} [MetricSpace X] {G : X → X}
    (hG : IsEquicontinuous G) (x : X) : IsEquicontinuityPt G x := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hG ε hε
  exact ⟨δ, hδ, fun y hy n ↦ h y x hy n⟩

/-- On a compact metric space, `G` is equicontinuous if and only if every point is an
equicontinuity point. -/
theorem isEquicontinuous_iff_forall_isEquicontinuityPt {X : Type*} [MetricSpace X]
    [CompactSpace X] {G : X → X} :
    IsEquicontinuous G ↔ ∀ x : X, IsEquicontinuityPt G x := by
  refine ⟨fun hG x ↦ hG.isEquicontinuityPt x, fun h ε hε ↦ ?_⟩
  choose δ hδ_pos hδ using fun x : X ↦ h x (ε / 2) (half_pos hε)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (δ x / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hδ_pos x))⟩)
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · refine ⟨1, one_pos, fun x _ hx _ ↦ ?_⟩
    have hxU := ht (Set.mem_univ x)
    simp at hxU
  · let Δ : ℝ := t.inf' ht_ne fun z ↦ δ z / 2
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hδ_pos z)
    refine ⟨Δ, hΔ_pos, fun x y hxy n ↦ ?_⟩
    have hxU := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hxU
    obtain ⟨z, hzt, hxz⟩ := hxU
    have hΔ_le : Δ ≤ δ z / 2 := Finset.inf'_le (fun w ↦ δ w / 2) hzt
    have hyz : dist y z < δ z := calc
      dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist x y + dist x z := by rw [dist_comm y x]
      _ < Δ + δ z / 2 := add_lt_add hxy hxz
      _ ≤ δ z / 2 + δ z / 2 := add_le_add_left hΔ_le _
      _ = δ z := add_halves (δ z)
    have hxz' : dist x z < δ z := hxz.trans (half_lt_self (hδ_pos z))
    calc
      dist (G^[n] x) (G^[n] y) ≤ dist (G^[n] x) (G^[n] z) + dist (G^[n] z) (G^[n] y) :=
        dist_triangle _ _ _
      _ = dist (G^[n] x) (G^[n] z) + dist (G^[n] y) (G^[n] z) := by rw [dist_comm (G^[n] z)]
      _ < ε / 2 + ε / 2 := add_lt_add (hδ z x hxz' n) (hδ z y hyz n)
      _ = ε := add_halves ε

/-- Every equicontinuous system is almost equicontinuous. -/
theorem IsEquicontinuous.isAlmostEquicontinuous {X : Type*} [MetricSpace X] {G : X → X}
    (hG : IsEquicontinuous G) : IsAlmostEquicontinuous G := by
  have huniv : equicontinuityPts G = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ hG.isEquicontinuityPt x
  rw [isAlmostEquicontinuous_iff, huniv]
  exact Filter.univ_mem

/-- On a perfect metric space, positive expansivity implies sensitivity to initial conditions. -/
theorem isSensitive_of_isPositivelyExpansive {X : Type*} [MetricSpace X] [PerfectSpace X]
    {G : X → X} (hG : Dynamics.IsPositivelyExpansive G) : Dynamics.IsSensitive G := by
  obtain ⟨c, hc⟩ := Dynamics.isPositivelyExpansive_iff.mp hG
  obtain ⟨hc_pos, hexp⟩ := Dynamics.isPositivelyExpansiveWith_iff_exists_gt.mp hc
  refine ⟨c, hc_pos, fun x δ hδ ↦ ?_⟩
  have hacc : AccPt x (Filter.principal Set.univ) := PerfectSpace.univ_preperfect x trivial
  obtain ⟨y, ⟨hy_ball, _⟩, hne⟩ :=
    accPt_iff_nhds.mp hacc (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
  obtain ⟨n, hn⟩ := hexp hne.symm
  exact ⟨y, Metric.mem_ball.mp hy_ball, n, hn⟩

/-- A sensitive system admits no equicontinuity points. -/
theorem not_isEquicontinuityPt_of_isSensitive {X : Type*} [MetricSpace X]
    {G : X → X} (hG : Dynamics.IsSensitive G) (x : X) : ¬ IsEquicontinuityPt G x := by
  obtain ⟨ε, hε, hsens⟩ := hG
  intro hx
  obtain ⟨δ, hδ, hclose⟩ := hx ε hε
  obtain ⟨y, hy, n, hfar⟩ := hsens x δ hδ
  have hlt := hclose y hy n
  rw [dist_comm] at hlt
  exact (hlt.trans hfar).false

/-- On a nonempty compact metric space, a sensitive system is not almost equicontinuous. -/
theorem not_isAlmostEquicontinuous_of_isSensitive {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {G : X → X} (hG : Dynamics.IsSensitive G) :
    ¬ IsAlmostEquicontinuous G := by
  intro hae
  have hempty : equicontinuityPts G = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_isEquicontinuityPt_of_isSensitive hG x hx
  rw [isAlmostEquicontinuous_iff, hempty] at hae
  obtain ⟨x⟩ := ‹Nonempty X›
  have hmem := (dense_of_mem_residual hae).inter_open_nonempty Set.univ isOpen_univ ⟨x, trivial⟩
  obtain ⟨_, _, hcontra⟩ := hmem
  exact hcontra

end Equicontinuity

/-! ### Blocking words and strongly blocking words -/

section BlockingWords

/-- A word `u : Fin l → A` is `s`-blocking (`0 < s ≤ l`) for a map `F : (ℤ → A) → (ℤ → A)` if
there exists an offset `d ≤ l - s` such that all configurations in `cylinder u 0` have identical
forward iterates on `[d, d + s)`. -/
def IsBlockingWord {A : Type*} (F : (ℤ → A) → (ℤ → A)) {l : ℕ} (s : ℕ) (u : Fin l → A) :
    Prop :=
  0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
    ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
      ∀ n : ℕ, ∀ j : Fin s, F^[n] x ((d : ℤ) + (j.1 : ℤ)) = F^[n] y ((d : ℤ) + (j.1 : ℤ))

/-- Definitional expansion of `IsBlockingWord`. -/
theorem isBlockingWord_def {A : Type*} (F : (ℤ → A) → (ℤ → A)) {l : ℕ} (s : ℕ)
    (u : Fin l → A) :
    IsBlockingWord F s u =
      (0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
        ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
          ∀ n : ℕ, ∀ j : Fin s,
            F^[n] x ((d : ℤ) + (j.1 : ℤ)) = F^[n] y ((d : ℤ) + (j.1 : ℤ))) := rfl

/-- Characterization of `IsBlockingWord F s u`. -/
@[simp, grind =]
theorem isBlockingWord_iff {A : Type*} {F : (ℤ → A) → (ℤ → A)} {l : ℕ} {s : ℕ}
    {u : Fin l → A} :
    IsBlockingWord F s u ↔
      0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
        ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
          ∀ n : ℕ, ∀ j : Fin s,
            F^[n] x ((d : ℤ) + (j.1 : ℤ)) = F^[n] y ((d : ℤ) + (j.1 : ℤ)) := Iff.rfl

/-- A word `u : Fin l → A` is strongly `s`-blocking (`0 < s ≤ l`) for a local rule
`f : LocalRule A` if there exists an offset `d ≤ l - s` such that for every non-uniform CA `H`
applying `f` on `[0, l)`, all configurations in `cylinder u 0` have identical `H`-iterates on
`[d, d + s)`. -/
def IsStronglyBlockingWord {A : Type*} (f : LocalRule A) {l : ℕ} (s : ℕ) (u : Fin l → A) :
    Prop :=
  0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
    ∀ H : NonUniformCA A, (∀ i : Fin l, H.localRule (i.1 : ℤ) = f) →
      ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
        ∀ n : ℕ, ∀ j : Fin s,
          H.globalRule^[n] x ((d : ℤ) + (j.1 : ℤ)) =
            H.globalRule^[n] y ((d : ℤ) + (j.1 : ℤ))

/-- Definitional expansion of `IsStronglyBlockingWord`. -/
theorem isStronglyBlockingWord_def {A : Type*} (f : LocalRule A) {l : ℕ} (s : ℕ)
    (u : Fin l → A) :
    IsStronglyBlockingWord f s u =
      (0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
        ∀ H : NonUniformCA A, (∀ i : Fin l, H.localRule (i.1 : ℤ) = f) →
          ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
            ∀ n : ℕ, ∀ j : Fin s,
              H.globalRule^[n] x ((d : ℤ) + (j.1 : ℤ)) =
                H.globalRule^[n] y ((d : ℤ) + (j.1 : ℤ))) := rfl

/-- Characterization of `IsStronglyBlockingWord f s u`. -/
@[simp, grind =]
theorem isStronglyBlockingWord_iff {A : Type*} {f : LocalRule A} {l : ℕ} {s : ℕ}
    {u : Fin l → A} :
    IsStronglyBlockingWord f s u ↔
      0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
        ∀ H : NonUniformCA A, (∀ i : Fin l, H.localRule (i.1 : ℤ) = f) →
          ∀ x y : ℤ → A, x ∈ cylinder u 0 → y ∈ cylinder u 0 →
            ∀ n : ℕ, ∀ j : Fin s,
              H.globalRule^[n] x ((d : ℤ) + (j.1 : ℤ)) =
                H.globalRule^[n] y ((d : ℤ) + (j.1 : ℤ)) := Iff.rfl

/-- Every strongly `s`-blocking word for `f : LocalRule A` is `s`-blocking for `caGlobalRule f`.
-/
theorem IsStronglyBlockingWord.isBlockingWord {A : Type*} {f : LocalRule A} {l : ℕ} {s : ℕ}
    {u : Fin l → A} (hu : IsStronglyBlockingWord f s u) :
    IsBlockingWord (caGlobalRule f) s u := by
  obtain ⟨hs, hsl, d, hdl, hblock⟩ := hu
  refine ⟨hs, hsl, d, hdl, ?_⟩
  have hglob : (⟨fun _ ↦ f⟩ : NonUniformCA A).globalRule = caGlobalRule f := rfl
  rw [← hglob]
  exact hblock ⟨fun _ ↦ f⟩ fun _ ↦ rfl

end BlockingWords

end Papers.arxiv_1107_5228

end
