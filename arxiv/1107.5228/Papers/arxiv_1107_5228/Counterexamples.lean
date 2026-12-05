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
public import Papers.arxiv_1107_5228.DynamicsDefs

/-!
# Dynamical Counterexamples Separating Cellular Automata and Non-Uniform CA

This module formalizes the dynamical properties `P1`–`P6` and the explicit non-uniform cellular
automaton counterexamples separating classical cellular automata from non-uniform cellular automata
in `latajou.tex` (`arXiv:1107.5228v1`, Section `\ref{inj_surj}`,
"CA versus ν-CA", lines 611–777) under standard Lean axioms.

## Main declarations

* **Dynamical properties `P1`–`P6`**: `PropertyP1`, `PropertyP2`, `PropertyP2Weak`, `PropertyP3`,
  `PropertyP4`, `PropertyP5`, and `PropertyP6` (with `_def` and `_iff` APIs) for maps
  `G : (ℤ → A) → (ℤ → A)` equipped with `cantorMetricSpace A`.
* **First `dν-CA` counterexample (`exSec4_1`)**: the binary `dν-CA` with `H(x)_0 = x_0` and
  `H(x)_i = x_{i-1}` for `i ≠ 0` (`exSec4_1_isDNUCA`), shown to be non-surjective
  (`exSec4_1_not_surjective`), to violate `P1` because every ultimately periodic configuration is
  constant on `ℕ` (`exSec4_1_not_propertyP1`), to have `0` or `2` pre-images per configuration
  (`exSec4_1_preimage_finite_and_card`), and hence to violate `P3` (`exSec4_1_not_propertyP3`).
* **Second `dν-CA` counterexample (`exSec4_2`)**: the binary `dν-CA` with `H(x)_0 = 0` and
  `H(x)_i = x_{i-1} + x_{i+1}` for `i ≠ 0` (`exSec4_2_isDNUCA`), shown to be non-surjective
  (`exSec4_2_not_surjective`), injective on `a`-finite configurations for every `a : Fin 2`
  (`exSec4_2_injective_on_isAFinite`), hence violating `P2` and `P2Weak`
  (`exSec4_2_not_propertyP2`, `exSec4_2_not_propertyP2Weak`), positively expansive with separation
  `1 / 2` and strict constant `1 / 4` (`exSec4_2_half_expansive`,
  `exSec4_2_positivelyExpansiveWith`, `exSec4_2_positivelyExpansive`), yet not topologically
  transitive (`exSec4_2_not_topologicallyTransitive`), hence violating `P4` and `P5`
  (`exSec4_2_not_propertyP4`, `exSec4_2_not_propertyP5`).
* **Third counterexample (`exSec2_2`)**: the binary `pν-CA` from `Basic.lean`, shown to be
  injective (`exSec2_2_injective`) yet non-surjective (`exSec2_2_not_surjective`), violating `P6`
  (`exSec2_2_not_propertyP6`).
* **Summary**: `section4_counterexamples_summary`.

## Source correspondence

Corresponds to Section `\ref{inj_surj}` ("CA versus ν-CA", lines 611–777) of
`latajou.tex` (`arXiv:1107.5228v1`). Note that the source paper
defines positive expansivity via the non-strict inequality `1 / 2 ≤ dist (G^[n] x) (G^[n] y)`
(`exSec4_2_half_expansive`), whereas `Dynamics.IsPositivelyExpansiveWith` uses the strict bound
`c < dist (G^[n] x) (G^[n] y)`, which holds for `c = 1 / 4` (`exSec4_2_positivelyExpansiveWith`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### Dynamical properties `P1`–`P6` on configuration spaces -/

section DynamicalProperties

/-- Property `P1`: the set of ultimately periodic configurations for `G : (ℤ → A) → (ℤ → A)` is
dense in `ℤ → A`. -/
def PropertyP1 {A : Type*} [TopologicalSpace A] (G : (ℤ → A) → (ℤ → A)) : Prop :=
  Dense { x : ℤ → A | IsUltimatelyPeriodicPt G x }

/-- Definitional expansion of `PropertyP1`. -/
theorem propertyP1_def {A : Type*} [TopologicalSpace A] (G : (ℤ → A) → (ℤ → A)) :
    PropertyP1 G = Dense { x : ℤ → A | IsUltimatelyPeriodicPt G x } := rfl

/-- Characterization of `PropertyP1 G`. -/
@[simp, grind =]
theorem propertyP1_iff {A : Type*} [TopologicalSpace A] {G : (ℤ → A) → (ℤ → A)} :
    PropertyP1 G ↔ Dense { x : ℤ → A | IsUltimatelyPeriodicPt G x } := Iff.rfl

/-- Property `P2`: `G : (ℤ → A) → (ℤ → A)` is surjective if and only if `G` is injective on
`a`-finite configurations for every `a : A`. -/
def PropertyP2 {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Surjective G ↔
    ∀ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)

/-- Definitional expansion of `PropertyP2`. -/
theorem propertyP2_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    PropertyP2 G =
      (Function.Surjective G ↔
        ∀ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)) := rfl

/-- Characterization of `PropertyP2 G`. -/
@[simp, grind =]
theorem propertyP2_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    PropertyP2 G ↔
      (Function.Surjective G ↔
        ∀ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)) := Iff.rfl

/-- Weak form of Property `P2`: `G : (ℤ → A) → (ℤ → A)` is surjective if and only if there exists
`a : A` such that `G` is injective on `a`-finite configurations. -/
def PropertyP2Weak {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Surjective G ↔
    ∃ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)

/-- Definitional expansion of `PropertyP2Weak`. -/
theorem propertyP2Weak_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    PropertyP2Weak G =
      (Function.Surjective G ↔
        ∃ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)) := rfl

/-- Characterization of `PropertyP2Weak G`. -/
@[simp, grind =]
theorem propertyP2Weak_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    PropertyP2Weak G ↔
      (Function.Surjective G ↔
        ∃ a : A, Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ G x.1)) := Iff.rfl

/-- Property `P3`: `G : (ℤ → A) → (ℤ → A)` is surjective if and only if every configuration
`y : ℤ → A` has finitely many `G`-preimages. -/
def PropertyP3 {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Surjective G ↔ ∀ y : ℤ → A, { x : ℤ → A | G x = y }.Finite

/-- Definitional expansion of `PropertyP3`. -/
theorem propertyP3_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    PropertyP3 G =
      (Function.Surjective G ↔ ∀ y : ℤ → A, { x : ℤ → A | G x = y }.Finite) := rfl

/-- Characterization of `PropertyP3 G`. -/
@[simp, grind =]
theorem propertyP3_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    PropertyP3 G ↔
      (Function.Surjective G ↔ ∀ y : ℤ → A, { x : ℤ → A | G x = y }.Finite) := Iff.rfl

/-- Property `P4`: positive expansivity of `G : (ℤ → A) → (ℤ → A)` with respect to
`cantorMetricSpace A` implies topological transitivity. -/
def PropertyP4 {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (G : (ℤ → A) → (ℤ → A)) : Prop :=
  let _ := cantorMetricSpace A
  Dynamics.IsPositivelyExpansive G → Dynamics.IsTopologicallyTransitive G

/-- Definitional expansion of `PropertyP4`. -/
theorem propertyP4_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (G : (ℤ → A) → (ℤ → A)) :
    PropertyP4 G =
      (let _ := cantorMetricSpace A
      Dynamics.IsPositivelyExpansive G → Dynamics.IsTopologicallyTransitive G) := rfl

/-- Characterization of `PropertyP4 G`. -/
@[simp, grind =]
theorem propertyP4_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {G : (ℤ → A) → (ℤ → A)} :
    PropertyP4 G ↔
      (let _ := cantorMetricSpace A
      Dynamics.IsPositivelyExpansive G → Dynamics.IsTopologicallyTransitive G) := Iff.rfl

/-- Property `P5`: positive expansivity of `G : (ℤ → A) → (ℤ → A)` with respect to
`cantorMetricSpace A` implies surjectivity. -/
def PropertyP5 {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (G : (ℤ → A) → (ℤ → A)) : Prop :=
  let _ := cantorMetricSpace A
  Dynamics.IsPositivelyExpansive G → Function.Surjective G

/-- Definitional expansion of `PropertyP5`. -/
theorem propertyP5_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (G : (ℤ → A) → (ℤ → A)) :
    PropertyP5 G =
      (let _ := cantorMetricSpace A
      Dynamics.IsPositivelyExpansive G → Function.Surjective G) := rfl

/-- Characterization of `PropertyP5 G`. -/
@[simp, grind =]
theorem propertyP5_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {G : (ℤ → A) → (ℤ → A)} :
    PropertyP5 G ↔
      (let _ := cantorMetricSpace A
      Dynamics.IsPositivelyExpansive G → Function.Surjective G) := Iff.rfl

/-- Property `P6`: injectivity of `G : (ℤ → A) → (ℤ → A)` implies surjectivity. -/
def PropertyP6 {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  Function.Injective G → Function.Surjective G

/-- Definitional expansion of `PropertyP6`. -/
theorem propertyP6_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    PropertyP6 G = (Function.Injective G → Function.Surjective G) := rfl

/-- Characterization of `PropertyP6 G`. -/
@[simp, grind =]
theorem propertyP6_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    PropertyP6 G ↔ (Function.Injective G → Function.Surjective G) := Iff.rfl

end DynamicalProperties

/-! ### First Section 4 example: `dν-CA` failing `P1` and `P3` -/

section FirstCounterexample

/-- First Section 4 non-uniform CA on `Fin 2`: `H(x)_0 = x_0` and `H(x)_i = x_{i-1}` for
`i ≠ 0`. -/
def exSec4_1 : NonUniformCA (Fin 2) where
  localRule i := ⟨1, fun w ↦ if i = 0 then w 1 else w 0⟩

private lemma exSec4_1_globalRule_apply (x : ℤ → Fin 2) (i : ℤ) :
    exSec4_1.globalRule x i = if i = 0 then x 0 else x (i - 1) := by
  simp only [exSec4_1, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply]
  split_ifs with hi
  · subst hi
    rfl
  · exact congrArg x (by change i - 1 + 0 = i - 1; omega)

/-- `exSec4_1` is a `dν-CA`. -/
theorem exSec4_1_isDNUCA : IsDNUCA exSec4_1 := by
  refine ⟨0, ⟨1, fun w ↦ w 0⟩, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi
  have hne : i ≠ 0 := by omega
  simp [exSec4_1, hne]

/-- `exSec4_1.globalRule` is not surjective: every output agrees at coordinates `0` and `1`. -/
theorem exSec4_1_not_surjective : ¬ Function.Surjective exSec4_1.globalRule := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (fun i : ℤ ↦ if i = 0 then (1 : Fin 2) else 0)
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  rw [exSec4_1_globalRule_apply] at h0 h1
  simp only [↓reduceIte] at h0
  have h1ne : (1 : ℤ) ≠ 0 := by omega
  simp only [ite_eq_right h1ne] at h1
  have hsub : (1 : ℤ) - 1 = 0 := rfl
  rw [hsub, h0] at h1
  exact absurd h1 (by decide)

private lemma exSec4_1_iterate_eq_zero (y : ℤ → Fin 2) :
    ∀ (n j : ℕ), j ≤ n → exSec4_1.globalRule^[n] y (j : ℤ) = y 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', exSec4_1_globalRule_apply]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, ↓reduceIte]
      exact ih 0 (Nat.zero_le n)
    | succ k =>
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne]
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsub]
      exact ih k (by omega)

private lemma exSec4_1_eq_zero_of_isPeriodicPt {x : ℤ → Fin 2}
    (hx : IsPeriodicPt exSec4_1.globalRule x) (i : ℕ) : x (i : ℤ) = x 0 := by
  obtain ⟨p, hp, hxp⟩ := hx
  have hfix : (exSec4_1.globalRule^[p])^[i] x = x := Function.IsFixedPt.iterate hxp i
  rw [← Function.iterate_mul] at hfix
  calc
    x (i : ℤ) = exSec4_1.globalRule^[p * i] x (i : ℤ) := congrFun hfix.symm (i : ℤ)
    _ = x 0 := exSec4_1_iterate_eq_zero x (p * i) i (Nat.le_mul_of_pos_left i hp)

private lemma exSec4_1_eq_zero_of_map {y : ℤ → Fin 2}
    (hy : ∀ i : ℕ, exSec4_1.globalRule y (i : ℤ) = exSec4_1.globalRule y 0) (i : ℕ) :
    y (i : ℤ) = y 0 := by
  have hsucc := hy (i + 1)
  have h0 : exSec4_1.globalRule y 0 = y 0 := by
    rw [exSec4_1_globalRule_apply]
    rfl
  have h1 : exSec4_1.globalRule y ((i + 1 : ℕ) : ℤ) = y (i : ℤ) := by
    rw [exSec4_1_globalRule_apply]
    have hne : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [ite_eq_right hne]
    exact congrArg y (by omega)
  exact h1.symm.trans (hsucc.trans h0)

private lemma exSec4_1_eq_zero_of_iterate (q : ℕ) :
    ∀ {y : ℤ → Fin 2},
      (∀ i : ℕ, exSec4_1.globalRule^[q] y (i : ℤ) = exSec4_1.globalRule^[q] y 0) →
      ∀ i : ℕ, y (i : ℤ) = y 0 := by
  induction q with
  | zero =>
    intro y hy i
    exact hy i
  | succ q ih =>
    intro y hy i
    have hy' : ∀ j : ℕ,
        exSec4_1.globalRule^[q] (exSec4_1.globalRule y) (j : ℤ) =
          exSec4_1.globalRule^[q] (exSec4_1.globalRule y) 0 := by
      intro j
      simpa only [Function.iterate_succ_apply] using hy j
    exact exSec4_1_eq_zero_of_map (ih hy') i

private lemma exSec4_1_eq_zero_of_isUltimatelyPeriodicPt {x : ℤ → Fin 2}
    (hx : IsUltimatelyPeriodicPt exSec4_1.globalRule x) (i : ℕ) : x (i : ℤ) = x 0 := by
  obtain ⟨q, hq⟩ := isUltimatelyPeriodicPt_iff_exists_isPeriodicPt.mp hx
  exact exSec4_1_eq_zero_of_iterate q (exSec4_1_eq_zero_of_isPeriodicPt hq) i

/-- `exSec4_1.globalRule` fails `PropertyP1`: every ultimately periodic configuration agrees with
its value at `0` on all `i : ℕ`, so the set of ultimately periodic points is disjoint from the
nonempty open cylinder `[1, 0]_0`. -/
theorem exSec4_1_not_propertyP1 : ¬ PropertyP1 exSec4_1.globalRule := by
  rw [propertyP1_iff]
  intro hdense
  let u : Fin 2 → Fin 2 := ![1, 0]
  obtain ⟨x, hxU, hxUP⟩ :=
    hdense.inter_open_nonempty (cylinder u 0) (isOpen_cylinder u 0) (nonempty_cylinder u 0)
  have hx0 : x 0 = 1 := by
    have h := hxU ⟨0, by omega⟩
    simpa [u] using h
  have hx1 : x 1 = 0 := by
    have h := hxU ⟨1, by omega⟩
    simpa [u] using h
  have heq : x ((1 : ℕ) : ℤ) = x 0 := exSec4_1_eq_zero_of_isUltimatelyPeriodicPt hxUP 1
  change x 1 = x 0 at heq
  rw [hx0, hx1] at heq
  exact absurd heq (by decide)

private def exSec4_1Preimage (y : ℤ → Fin 2) (a : Fin 2) (i : ℤ) : Fin 2 :=
  if i = -1 then a else if i = 0 then y 0 else y (i + 1)

private lemma exSec4_1_globalRule_exSec4_1Preimage (y : ℤ → Fin 2) (hy : y 0 = y 1) (a : Fin 2) :
    exSec4_1.globalRule (exSec4_1Preimage y a) = y := by
  funext i
  rw [exSec4_1_globalRule_apply]
  by_cases hi0 : i = 0
  · subst hi0
    simp [exSec4_1Preimage]
  · rw [ite_eq_right hi0]
    by_cases him1 : i - 1 = -1
    · have hi1 : i = 0 := by omega
      exact absurd hi1 hi0
    · by_cases hi10 : i - 1 = 0
      · have hi1 : i = 1 := by omega
        subst hi1
        simp only [exSec4_1Preimage, him1, ↓reduceIte]
        exact hy
      · simp only [exSec4_1Preimage, ite_eq_right him1, ite_eq_right hi10]
        exact congrArg y (by omega)

/-- Every configuration `y : ℤ → Fin 2` has finitely many `exSec4_1.globalRule`-preimages: none
when `y 0 ≠ y 1`, and exactly `2` when `y 0 = y 1`. -/
theorem exSec4_1_preimage_finite_and_card (y : ℤ → Fin 2) :
    { x | exSec4_1.globalRule x = y }.Finite ∧
      (y 0 ≠ y 1 → { x | exSec4_1.globalRule x = y } = ∅) ∧
      (y 0 = y 1 → Nat.card { x | exSec4_1.globalRule x = y } = 2) := by
  by_cases hy : y 0 = y 1
  · let e : Fin 2 ≃ { x | exSec4_1.globalRule x = y } :=
      { toFun := fun a ↦ ⟨exSec4_1Preimage y a, exSec4_1_globalRule_exSec4_1Preimage y hy a⟩
        invFun := fun x ↦ x.1 (-1)
        left_inv := fun a ↦ by simp [exSec4_1Preimage]
        right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
          dsimp only
          by_cases him1 : i = -1
          · subst him1
            simp [exSec4_1Preimage]
          · by_cases hi0 : i = 0
            · subst hi0
              simp only [exSec4_1Preimage, him1, ↓reduceIte]
              have h0 := congrFun x.2 0
              rw [exSec4_1_globalRule_apply] at h0
              simp only [↓reduceIte] at h0
              exact h0.symm
            · simp only [exSec4_1Preimage, ite_eq_right him1, ite_eq_right hi0]
              have hip1 : i + 1 ≠ 0 := by omega
              have hsucc := congrFun x.2 (i + 1)
              rw [exSec4_1_globalRule_apply] at hsucc
              simp only [ite_eq_right hip1] at hsucc
              have hsub : i + 1 - 1 = i := by omega
              rw [hsub] at hsucc
              exact hsucc.symm) }
    have hfinType : Finite { x | exSec4_1.globalRule x = y } := Finite.of_equiv (Fin 2) e
    refine ⟨Set.toFinite _, fun hne ↦ absurd hy hne, fun _ ↦ ?_⟩
    exact (Nat.card_congr e.symm).trans (Nat.card_fin 2)
  · have hempty : { x | exSec4_1.globalRule x = y } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      rw [exSec4_1_globalRule_apply] at h0 h1
      simp only [↓reduceIte] at h0
      have h1ne : (1 : ℤ) ≠ 0 := by omega
      rw [ite_eq_right h1ne] at h1
      have hsub : (1 : ℤ) - 1 = 0 := rfl
      rw [hsub, h0] at h1
      exact hy h1
    refine ⟨by rw [hempty]; exact Set.finite_empty, fun _ ↦ hempty, fun heq ↦ absurd heq hy⟩

/-- `exSec4_1.globalRule` fails `PropertyP3`: every configuration has finitely many preimages, yet
`exSec4_1.globalRule` is not surjective. -/
theorem exSec4_1_not_propertyP3 : ¬ PropertyP3 exSec4_1.globalRule := by
  rw [propertyP3_iff]
  intro h
  exact exSec4_1_not_surjective (h.mpr fun y ↦ (exSec4_1_preimage_finite_and_card y).1)

end FirstCounterexample

/-! ### Second Section 4 example: `dν-CA` failing `P2`, `P4`, and `P5` -/

section SecondCounterexample

/-- Second Section 4 non-uniform CA on `Fin 2`: `H(x)_0 = 0` and `H(x)_i = x_{i-1} + x_{i+1}` for
`i ≠ 0`. -/
def exSec4_2 : NonUniformCA (Fin 2) where
  localRule i := ⟨1, fun w ↦ if i = 0 then 0 else w 0 + w 2⟩

private lemma exSec4_2_globalRule_apply (x : ℤ → Fin 2) (i : ℤ) :
    exSec4_2.globalRule x i = if i = 0 then 0 else x (i - 1) + x (i + 1) := by
  simp only [exSec4_2, NonUniformCA.globalRule_apply, Dynamics.twoSidedWindow_apply]
  split_ifs with hi
  · rfl
  · have h0 : i - (1 : ℕ) + ((0 : Fin (2 * 1 + 1)).1 : ℤ) = i - 1 := by
      change i - 1 + 0 = i - 1; omega
    have h2 : i - (1 : ℕ) + ((2 : Fin (2 * 1 + 1)).1 : ℤ) = i + 1 := by
      change i - 1 + 2 = i + 1; omega
    rw [h0, h2]

/-- `exSec4_2` is a `dν-CA`. -/
theorem exSec4_2_isDNUCA : IsDNUCA exSec4_2 := by
  refine ⟨0, ⟨1, fun w ↦ w 0 + w 2⟩, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi
  have hne : i ≠ 0 := by omega
  simp [exSec4_2, hne]

/-- `exSec4_2.globalRule` is not surjective: coordinate `0` of every output equals `0`. -/
theorem exSec4_2_not_surjective : ¬ Function.Surjective exSec4_2.globalRule := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (fun _ : ℤ ↦ (1 : Fin 2))
  have h0 := congrFun hx 0
  rw [exSec4_2_globalRule_apply] at h0
  simp only [↓reduceIte] at h0
  exact absurd h0 (by decide)

private lemma fin2_add_right_ne {a b c d : Fin 2} (hab : a = b) (hcd : c ≠ d) :
    a + c ≠ b + d := by
  subst hab
  intro h
  exact hcd (add_left_cancel h)

private lemma fin2_add_left_ne {a b c d : Fin 2} (hab : a ≠ b) (hcd : c = d) :
    a + c ≠ b + d := by
  subst hcd
  intro h
  exact hab (add_right_cancel h)

private lemma exSec4_2_prop_nonneg {x y : ℤ → Fin 2}
    (hxy : exSec4_2.globalRule x = exSec4_2.globalRule y) {i : ℤ} (hi : 0 ≤ i)
    (hne : x i ≠ y i) : ∀ j : ℕ, x (i + 2 * (j : ℤ)) ≠ y (i + 2 * (j : ℤ)) := by
  intro j
  induction j with
  | zero => simpa using hne
  | succ j ih =>
    let m : ℤ := i + 2 * (j : ℤ)
    have hm1 : m + 1 ≠ 0 := by omega
    have hstep := congrFun hxy (m + 1)
    rw [exSec4_2_globalRule_apply, exSec4_2_globalRule_apply] at hstep
    simp only [ite_eq_right hm1] at hstep
    have hsub : m + 1 - 1 = m := by omega
    have hadd : m + 1 + 1 = i + 2 * ((j + 1 : ℕ) : ℤ) := by omega
    rw [hsub, hadd] at hstep
    intro heq
    have h2 : x (i + 2 * ((j + 1 : ℕ) : ℤ)) = y (i + 2 * ((j + 1 : ℕ) : ℤ)) := heq
    rw [h2] at hstep
    exact ih (add_right_cancel hstep)

private lemma exSec4_2_prop_neg {x y : ℤ → Fin 2}
    (hxy : exSec4_2.globalRule x = exSec4_2.globalRule y) {i : ℤ} (hi : i < 0)
    (hne : x i ≠ y i) : ∀ j : ℕ, x (i - 2 * (j : ℤ)) ≠ y (i - 2 * (j : ℤ)) := by
  intro j
  induction j with
  | zero => simpa using hne
  | succ j ih =>
    let m : ℤ := i - 2 * (j : ℤ)
    have hm1 : m - 1 ≠ 0 := by omega
    have hstep := congrFun hxy (m - 1)
    rw [exSec4_2_globalRule_apply, exSec4_2_globalRule_apply] at hstep
    simp only [ite_eq_right hm1] at hstep
    have hadd : m - 1 + 1 = m := by omega
    have hsub : m - 1 - 1 = i - 2 * ((j + 1 : ℕ) : ℤ) := by omega
    rw [hadd, hsub] at hstep
    intro heq
    have h2 : x (i - 2 * ((j + 1 : ℕ) : ℤ)) = y (i - 2 * ((j + 1 : ℕ) : ℤ)) := heq
    rw [h2] at hstep
    exact ih (add_left_cancel hstep)

/-- For every `a : Fin 2`, `exSec4_2.globalRule` is injective on `a`-finite configurations. -/
theorem exSec4_2_injective_on_isAFinite :
    ∀ a : Fin 2,
      Function.Injective
        (fun x : { x : ℤ → Fin 2 // IsAFinite a x } ↦ exSec4_2.globalRule x.1) := by
  intro a ⟨x, kx, hkx⟩ ⟨y, ky, hky⟩ hxy
  suffices h : x = y by subst h; rfl
  funext i
  by_contra hne
  let K : ℕ := max kx ky + 1
  rcases le_or_gt 0 i with hi | hi
  · have hdiff := exSec4_2_prop_nonneg hxy hi hne K
    have habs : (max kx ky : ℤ) < |i + 2 * (K : ℤ)| := by
      rw [abs_of_nonneg (by omega)]
      omega
    have hxK : x (i + 2 * (K : ℤ)) = a := hkx _ (by omega)
    have hyK : y (i + 2 * (K : ℤ)) = a := hky _ (by omega)
    exact hdiff (hxK.trans hyK.symm)
  · have hdiff := exSec4_2_prop_neg hxy hi hne K
    have habs : (max kx ky : ℤ) < |i - 2 * (K : ℤ)| := by
      rw [abs_of_neg (by omega)]
      omega
    have hxK : x (i - 2 * (K : ℤ)) = a := hkx _ (by omega)
    have hyK : y (i - 2 * (K : ℤ)) = a := hky _ (by omega)
    exact hdiff (hxK.trans hyK.symm)

/-- `exSec4_2.globalRule` fails `PropertyP2`. -/
theorem exSec4_2_not_propertyP2 : ¬ PropertyP2 exSec4_2.globalRule := by
  rw [propertyP2_iff]
  intro h
  exact exSec4_2_not_surjective (h.mpr exSec4_2_injective_on_isAFinite)

/-- `exSec4_2.globalRule` fails `PropertyP2Weak`. -/
theorem exSec4_2_not_propertyP2Weak : ¬ PropertyP2Weak exSec4_2.globalRule := by
  rw [propertyP2Weak_iff]
  intro h
  exact exSec4_2_not_surjective (h.mpr ⟨0, exSec4_2_injective_on_isAFinite 0⟩)

private lemma exSec4_2_reach_right {x y : ℤ → Fin 2} (k : ℕ)
    (hagree : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) → x i = y i)
    (hdiff : x (k : ℤ) ≠ y (k : ℤ)) :
    ∀ m : ℕ, m < k →
      (∀ i : ℤ, 0 ≤ i → i < (k : ℤ) - (m : ℤ) →
        exSec4_2.globalRule^[m] x i = exSec4_2.globalRule^[m] y i) ∧
      exSec4_2.globalRule^[m] x ((k : ℤ) - (m : ℤ)) ≠
        exSec4_2.globalRule^[m] y ((k : ℤ) - (m : ℤ)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using ⟨hagree, hdiff⟩
  | succ m ih =>
    intro hm1
    obtain ⟨ih_agree, ih_diff⟩ := ih (by omega)
    refine ⟨fun i hi0 hik ↦ ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        exSec4_2_globalRule_apply, exSec4_2_globalRule_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [ite_eq_right hi]
        rw [ih_agree (i - 1) (by omega) (by omega), ih_agree (i + 1) (by omega) (by omega)]
    · let j : ℤ := (k : ℤ) - ((m + 1 : ℕ) : ℤ)
      have hj0 : j ≠ 0 := by omega
      change exSec4_2.globalRule^[m + 1] x j ≠ exSec4_2.globalRule^[m + 1] y j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        exSec4_2_globalRule_apply, exSec4_2_globalRule_apply]
      simp only [ite_eq_right hj0]
      have hj1 : j + 1 = (k : ℤ) - (m : ℤ) := by omega
      rw [hj1]
      exact fin2_add_right_ne (ih_agree (j - 1) (by omega) (by omega)) ih_diff

private lemma exSec4_2_reach_left {x y : ℤ → Fin 2} (k : ℕ)
    (hagree : ∀ i : ℤ, -(k : ℤ) < i → i ≤ 0 → x i = y i)
    (hdiff : x (-(k : ℤ)) ≠ y (-(k : ℤ))) :
    ∀ m : ℕ, m < k →
      (∀ i : ℤ, -(k : ℤ) + (m : ℤ) < i → i ≤ 0 →
        exSec4_2.globalRule^[m] x i = exSec4_2.globalRule^[m] y i) ∧
      exSec4_2.globalRule^[m] x (-(k : ℤ) + (m : ℤ)) ≠
        exSec4_2.globalRule^[m] y (-(k : ℤ) + (m : ℤ)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using ⟨hagree, hdiff⟩
  | succ m ih =>
    intro hm1
    obtain ⟨ih_agree, ih_diff⟩ := ih (by omega)
    refine ⟨fun i hik hi0 ↦ ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        exSec4_2_globalRule_apply, exSec4_2_globalRule_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [ite_eq_right hi]
        rw [ih_agree (i - 1) (by omega) (by omega), ih_agree (i + 1) (by omega) (by omega)]
    · let j : ℤ := -(k : ℤ) + ((m + 1 : ℕ) : ℤ)
      have hj0 : j ≠ 0 := by omega
      change exSec4_2.globalRule^[m + 1] x j ≠ exSec4_2.globalRule^[m + 1] y j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        exSec4_2_globalRule_apply, exSec4_2_globalRule_apply]
      simp only [ite_eq_right hj0]
      have hj1 : j - 1 = -(k : ℤ) + (m : ℤ) := by omega
      rw [hj1]
      exact fin2_add_left_ne ih_diff (ih_agree (j + 1) (by omega) (by omega))

/-- Any two distinct configurations separate to distance at least `1 / 2` under some forward
iterate of `exSec4_2.globalRule` (matching the non-strict expansivity convention in the source
paper). -/
theorem exSec4_2_half_expansive :
    let _ := cantorMetricSpace (Fin 2)
    ∀ ⦃x y : ℤ → Fin 2⦄, x ≠ y →
      ∃ n : ℕ, (1 / 2 : ℝ) ≤ dist (exSec4_2.globalRule^[n] x) (exSec4_2.globalRule^[n] y) := by
  intro _ x y hne
  let k : ℕ := cantorFirstDiff x y
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have h0 : x 0 ≠ y 0 := by
      rcases apply_cantorFirstDiff_ne hne with h | h
      · change x (k : ℤ) ≠ y (k : ℤ) at h
        simpa [hk0] using h
      · change x (-(k : ℤ)) ≠ y (-(k : ℤ)) at h
        simpa [hk0] using h
    refine ⟨0, ?_⟩
    have hle := pow_half_natAbs_le_cantorDist h0
    simp only [Int.natAbs_zero, pow_zero] at hle
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hle
  · have hagree_pos : ∀ i : ℤ, 0 ≤ i → i < (k : ℤ) → x i = y i := fun i hi0 hik ↦
      apply_eq_of_abs_lt_cantorFirstDiff (by rw [abs_of_nonneg hi0]; exact hik)
    have hagree_neg : ∀ i : ℤ, -(k : ℤ) < i → i ≤ 0 → x i = y i := fun i hik hi0 ↦
      apply_eq_of_abs_lt_cantorFirstDiff (by rw [abs_of_nonpos hi0]; omega)
    rcases apply_cantorFirstDiff_ne hne with hdiff | hdiff
    · have hreach := (exSec4_2_reach_right k hagree_pos hdiff (k - 1) (by omega)).2
      have hcoord : (k : ℤ) - ((k - 1 : ℕ) : ℤ) = 1 := by omega
      rw [hcoord] at hreach
      refine ⟨k - 1, ?_⟩
      simpa [cantorMetricSpace_dist] using pow_half_natAbs_le_cantorDist hreach
    · have hreach := (exSec4_2_reach_left k hagree_neg hdiff (k - 1) (by omega)).2
      have hcoord : -(k : ℤ) + ((k - 1 : ℕ) : ℤ) = -1 := by omega
      rw [hcoord] at hreach
      refine ⟨k - 1, ?_⟩
      simpa [cantorMetricSpace_dist] using pow_half_natAbs_le_cantorDist hreach

/-- `exSec4_2.globalRule` is positively expansive with constant `1 / 4`. -/
theorem exSec4_2_positivelyExpansiveWith :
    let _ := cantorMetricSpace (Fin 2)
    Dynamics.IsPositivelyExpansiveWith (1 / 4) exSec4_2.globalRule := by
  intro _
  rw [Dynamics.isPositivelyExpansiveWith_iff_exists_gt]
  refine ⟨by norm_num, fun x y hne ↦ ?_⟩
  obtain ⟨n, hn⟩ := exSec4_2_half_expansive hne
  exact ⟨n, lt_of_lt_of_le (by norm_num) hn⟩

/-- `exSec4_2.globalRule` is positively expansive on `cantorMetricSpace (Fin 2)`. -/
theorem exSec4_2_positivelyExpansive :
    let _ := cantorMetricSpace (Fin 2)
    Dynamics.IsPositivelyExpansive exSec4_2.globalRule :=
  ⟨1 / 4, exSec4_2_positivelyExpansiveWith⟩

/-- `exSec4_2.globalRule` is not topologically transitive: the nonempty open cylinders `[0]_0`
and `[1]_0` never intersect under forward iteration. -/
theorem exSec4_2_not_topologicallyTransitive :
    let _ := cantorMetricSpace (Fin 2)
    ¬ Dynamics.IsTopologicallyTransitive exSec4_2.globalRule := by
  intro _
  rw [Dynamics.isTopologicallyTransitive_iff]
  intro htrans
  let u0 : Fin 1 → Fin 2 := ![0]
  let u1 : Fin 1 → Fin 2 := ![1]
  obtain ⟨n, y, ⟨x, hxU, rfl⟩, hyV⟩ :=
    htrans (cylinder u0 0) (cylinder u1 0)
      (isOpen_cylinder u0 0) (nonempty_cylinder u0 0)
      (isOpen_cylinder u1 0) (nonempty_cylinder u1 0)
  have hx0 : x 0 = 0 := by
    have h := hxU ⟨0, by omega⟩
    simpa [u0] using h
  have hy0 : exSec4_2.globalRule^[n] x 0 = 1 := by
    have h := hyV ⟨0, by omega⟩
    simpa [u1] using h
  cases n with
  | zero =>
    change x 0 = 1 at hy0
    rw [hx0] at hy0
    exact absurd hy0 (by decide)
  | succ m =>
    rw [Function.iterate_succ_apply', exSec4_2_globalRule_apply] at hy0
    simp only [↓reduceIte] at hy0
    exact absurd hy0 (by decide)

/-- `exSec4_2.globalRule` fails `PropertyP4`. -/
theorem exSec4_2_not_propertyP4 : ¬ PropertyP4 exSec4_2.globalRule := by
  rw [propertyP4_iff]
  intro h
  exact exSec4_2_not_topologicallyTransitive (h exSec4_2_positivelyExpansive)

/-- `exSec4_2.globalRule` fails `PropertyP5`. -/
theorem exSec4_2_not_propertyP5 : ¬ PropertyP5 exSec4_2.globalRule := by
  rw [propertyP5_iff]
  intro h
  exact exSec4_2_not_surjective (h exSec4_2_positivelyExpansive)

end SecondCounterexample

/-! ### Third Section 4 example: `pν-CA` `exSec2_2` failing `P6` -/

section ThirdCounterexample

private lemma exSec2_2_globalRule_apply (x : ℤ → Fin 2) (i : ℤ) :
    exSec2_2.globalRule x i =
      if i < 0 then x (i + 1) else if i = 0 then x 0 else x (i - 1) := by
  rw [NonUniformCA.globalRule_apply]
  change (if i < 0 then Dynamics.twoSidedWindow 1 x i 2
    else if i = 0 then Dynamics.twoSidedWindow 1 x i 1
    else Dynamics.twoSidedWindow 1 x i 0) = _
  simp only [Dynamics.twoSidedWindow_apply]
  split_ifs with hlt heq
  · exact congrArg x (by change i - 1 + 2 = i + 1; omega)
  · exact congrArg x (by change i - 1 + 1 = 0; omega)
  · exact congrArg x (by change i - 1 + 0 = i - 1; omega)

/-- `exSec2_2.globalRule` is injective. -/
theorem exSec2_2_injective : Function.Injective exSec2_2.globalRule := by
  intro x y hxy
  funext i
  rcases lt_trichotomy i 0 with hlt | rfl | hgt
  · have h := congrFun hxy (i - 1)
    rw [exSec2_2_globalRule_apply, exSec2_2_globalRule_apply] at h
    have hlt1 : i - 1 < 0 := by omega
    simp only [ite_eq_left hlt1] at h
    exact (congrArg x (by omega)).symm.trans (h.trans (congrArg y (by omega)))
  · have h := congrFun hxy 0
    rw [exSec2_2_globalRule_apply, exSec2_2_globalRule_apply] at h
    simpa using h
  · have h := congrFun hxy (i + 1)
    rw [exSec2_2_globalRule_apply, exSec2_2_globalRule_apply] at h
    have hlt1 : ¬ (i + 1 < 0) := by omega
    have heq1 : i + 1 ≠ 0 := by omega
    simp only [ite_eq_right hlt1, ite_eq_right heq1] at h
    exact (congrArg x (by omega)).symm.trans (h.trans (congrArg y (by omega)))

/-- `exSec2_2.globalRule` is not surjective: every output agrees at coordinates `0` and `1`. -/
theorem exSec2_2_not_surjective : ¬ Function.Surjective exSec2_2.globalRule := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (fun i : ℤ ↦ if i = 0 then (1 : Fin 2) else 0)
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  rw [exSec2_2_globalRule_apply] at h0 h1
  simp only [lt_self_iff_false, ↓reduceIte] at h0
  have h1lt : ¬ ((1 : ℤ) < 0) := by omega
  have h1eq : (1 : ℤ) ≠ 0 := by omega
  simp only [ite_eq_right h1lt, ite_eq_right h1eq] at h1
  have hsub : (1 : ℤ) - 1 = 0 := rfl
  rw [hsub, h0] at h1
  exact absurd h1 (by decide)

/-- `exSec2_2.globalRule` fails `PropertyP6`: it is injective without being surjective. -/
theorem exSec2_2_not_propertyP6 : ¬ PropertyP6 exSec2_2.globalRule := by
  rw [propertyP6_iff]
  intro h
  exact exSec2_2_not_surjective (h exSec2_2_injective)

end ThirdCounterexample

/-! ### Summary of Section 4 counterexamples -/

/-- Combined summary of the Section 4 counterexamples: `exSec4_1` (`dν-CA`) fails `P1` and `P3`,
`exSec4_2` (`dν-CA`) fails `P2`, `P2Weak`, `P4`, and `P5`, and `exSec2_2` (`pν-CA`) fails `P6`. -/
theorem section4_counterexamples_summary :
    (IsDNUCA exSec4_1 ∧ ¬ PropertyP1 exSec4_1.globalRule ∧
      ¬ PropertyP3 exSec4_1.globalRule) ∧
    (IsDNUCA exSec4_2 ∧ ¬ PropertyP2 exSec4_2.globalRule ∧
      ¬ PropertyP2Weak exSec4_2.globalRule ∧ ¬ PropertyP4 exSec4_2.globalRule ∧
      ¬ PropertyP5 exSec4_2.globalRule) ∧
    (IsPNUCA exSec2_2 ∧ ¬ PropertyP6 exSec2_2.globalRule) :=
  ⟨⟨exSec4_1_isDNUCA, exSec4_1_not_propertyP1, exSec4_1_not_propertyP3⟩,
   ⟨exSec4_2_isDNUCA, exSec4_2_not_propertyP2, exSec4_2_not_propertyP2Weak,
     exSec4_2_not_propertyP4, exSec4_2_not_propertyP5⟩,
   ⟨exSec2_2_isPNUCA, exSec2_2_not_propertyP6⟩⟩

end Papers.arxiv_1107_5228

end
