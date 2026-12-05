module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Venkata Subba Reddy, K. Viswanathan
   Iyer, "Conditional and Unique Coloring of Graphs", arXiv:1106.3456 (v1),
   https://arxiv.org/abs/1106.3456v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DynamicColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Definitions and Core API for Conditional and Unique Graph Coloring

Formalizes Definitions 1 and 2 of P. Venkata Subba Reddy and K. Viswanathan Iyer,
"Conditional and Unique Coloring of Graphs" (`arXiv:1106.3456v1`), directly on top of Mathlib's
`SimpleGraph` and `PaperLib`'s `SimpleGraph.IsRDynamicColoring` /
`SimpleGraph.rDynamicChromaticNumber`.

## Main declarations

- `Papers.arxiv_1106_3456.IsConditionalColoring`: surjective proper `k`-coloring satisfying
  `|c(N_G(v))| ≥ min d(v) r` (`k, r > 0`).
- `Papers.arxiv_1106_3456.ConditionalColorable`: existence of a conditional `(k, r)`-coloring.
- `Papers.arxiv_1106_3456.condChromaticNumber`: the `r`-th order conditional chromatic number
  `\chi_r(G)`, shown equal to `G.rDynamicChromaticNumber r` for nonempty finite graphs and `0 < r`.
- `Papers.arxiv_1106_3456.SameColorPartition`: equivalence of induced vertex partitions.
- `Papers.arxiv_1106_3456.IsUniquelyColorable`,
  `Papers.arxiv_1106_3456.IsUniquelyConditionalColorable`: unique `k`-colorability and unique
  `(k, r)`-colorability.

## Source correspondence

- `main.tex` lines 24–31 (Section 1, Definition 1): `IsConditionalColoring`,
  `ConditionalColorable`, `condChromaticNumber`.
- `main.tex` lines 33–34 (Section 2, Definition 2): `SameColorPartition`,
  `IsUniquelyColorable`, `IsUniquelyConditionalColorable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1106_3456

open SimpleGraph

/-! ### Conditional Colorings and Conditional Chromatic Number -/

section ConditionalColoring

variable {V W C₁ C₂ : Type*}

/-- A **conditional `(k, r)`-coloring** of `G : SimpleGraph V`: for `0 < k` and `0 < r`, a
surjective `r`-dynamic coloring `c : V → Fin k` (proper coloring `(C1)` such that every vertex
`v` satisfies `min r (|N_G(v)|) ≤ |c(N_G(v))|`, `(C2)`). -/
def IsConditionalColoring (G : SimpleGraph V) {k : ℕ} (r : ℕ) (c : V → Fin k) : Prop :=
  0 < k ∧ 0 < r ∧ Function.Surjective c ∧ G.IsRDynamicColoring r c

theorem isConditionalColoring_def (G : SimpleGraph V) {k : ℕ} (r : ℕ) (c : V → Fin k) :
    IsConditionalColoring G r c =
      (0 < k ∧ 0 < r ∧ Function.Surjective c ∧ G.IsRDynamicColoring r c) := by
  rw [IsConditionalColoring]

@[simp, grind =]
theorem isConditionalColoring_iff {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k} :
    IsConditionalColoring G r c ↔
      0 < k ∧ 0 < r ∧ Function.Surjective c ∧ G.IsRDynamicColoring r c := by
  rw [IsConditionalColoring]

/-- Finite-graph characterization of `IsConditionalColoring` using vertex degrees and finset image
cardinalities. -/
theorem isConditionalColoring_iff_card_image {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k r : ℕ} {c : V → Fin k} :
    IsConditionalColoring G r c ↔
      0 < k ∧ 0 < r ∧ Function.Surjective c ∧ G.IsProperColoring c ∧
        ∀ v : V, min r (G.degree v) ≤ ((G.neighborFinset v).image c).card := by
  rw [isConditionalColoring_iff, isRDynamicColoring_iff_card_image]

theorem IsConditionalColoring.pos_colors {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : 0 < k := hc.1

theorem IsConditionalColoring.pos_order {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : 0 < r := hc.2.1

theorem IsConditionalColoring.surjective {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : Function.Surjective c := hc.2.2.1

theorem IsConditionalColoring.isRDynamicColoring {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : G.IsRDynamicColoring r c := hc.2.2.2

theorem IsConditionalColoring.isProperColoring {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : G.IsProperColoring c :=
  hc.isRDynamicColoring.isProperColoring

/-- Bundle a conditional coloring as a Mathlib proper `G.Coloring (Fin k)`. -/
def IsConditionalColoring.toColoring {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : G.Coloring (Fin k) :=
  hc.isRDynamicColoring.toColoring

@[simp]
theorem IsConditionalColoring.coe_toColoring {G : SimpleGraph V} {k r : ℕ} {c : V → Fin k}
    (hc : IsConditionalColoring G r c) : ⇑hc.toColoring = c := by
  rw [IsConditionalColoring.toColoring, IsRDynamicColoring.coe_toColoring]

/-- Decidability of `IsConditionalColoring` on finite vertex types. -/
instance instDecidableIsConditionalColoring [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k r : ℕ} (c : V → Fin k) :
    Decidable (IsConditionalColoring G r c) :=
  decidable_of_iff
    (0 < k ∧ 0 < r ∧ (∀ b : Fin k, ∃ a : V, c a = b) ∧
      (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
      ∀ v : V, min r (G.degree v) ≤ ((G.neighborFinset v).image c).card) <| by
    rw [isConditionalColoring_iff_card_image, isProperColoring_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr Iff.rfl <| and_congr ?_ Iff.rfl
    exact ⟨fun h _ _ hadj ↦ h _ _ hadj, fun h _ _ hadj ↦ h hadj⟩

/-- Transport of conditional colorings along a graph isomorphism. -/
theorem isConditionalColoring_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k r : ℕ} {c : W → Fin k} :
    IsConditionalColoring G r (c ∘ e) ↔ IsConditionalColoring H r c := by
  simp only [isConditionalColoring_iff, Iso.isRDynamicColoring_comp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h b ↦ let ⟨v, hv⟩ := h b; ⟨e v, hv⟩,
    fun h b ↦ let ⟨w, hw⟩ := h b; ⟨e.symm w, by simpa using hw⟩⟩

/-- `G` is **conditionally `(k, r)`-colorable** if it admits a conditional `(k, r)`-coloring. -/
def ConditionalColorable (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∃ c : V → Fin k, IsConditionalColoring G r c

theorem conditionalColorable_def (G : SimpleGraph V) (k r : ℕ) :
    ConditionalColorable G k r = ∃ c : V → Fin k, IsConditionalColoring G r c := by
  rw [ConditionalColorable]

@[simp, grind =]
theorem conditionalColorable_iff {G : SimpleGraph V} {k r : ℕ} :
    ConditionalColorable G k r ↔ ∃ c : V → Fin k, IsConditionalColoring G r c := by
  rw [ConditionalColorable]

theorem ConditionalColorable.rDynamicColorable {G : SimpleGraph V} {k r : ℕ}
    (h : ConditionalColorable G k r) : G.RDynamicColorable r k :=
  let ⟨c, hc⟩ := h
  rDynamicColorable_iff.mpr ⟨c, hc.isRDynamicColoring⟩

theorem ConditionalColorable.colorable {G : SimpleGraph V} {k r : ℕ}
    (h : ConditionalColorable G k r) : G.Colorable k :=
  h.rDynamicColorable.colorable

theorem ConditionalColorable.card_le [Fintype V] {G : SimpleGraph V} {k r : ℕ}
    (h : ConditionalColorable G k r) : k ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective c hc.surjective

/-- Transport of `ConditionalColorable` along a graph isomorphism. -/
theorem conditionalColorable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k r : ℕ} :
    ConditionalColorable G k r ↔ ConditionalColorable H k r := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c ∘ e, ?_⟩⟩
  · exact (isConditionalColoring_comp_iso_iff e.symm).mpr hc
  · exact (isConditionalColoring_comp_iso_iff e).mpr hc

/-- The **`r`-th order conditional chromatic number** `χ_r(G)`: the smallest integer `k` (in
`ℕ∞`) for which `G` admits a conditional `(k, r)`-coloring. -/
noncomputable def condChromaticNumber (G : SimpleGraph V) (r : ℕ) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred (fun k ↦ ConditionalColorable G k r), (k : ℕ∞)

theorem condChromaticNumber_def (G : SimpleGraph V) (r : ℕ) :
    condChromaticNumber G r =
      ⨅ k ∈ Set.ofPred (fun k ↦ ConditionalColorable G k r), (k : ℕ∞) := by
  rw [condChromaticNumber]

private lemma exists_smaller_of_not_surjective {G : SimpleGraph V} {k r : ℕ}
    {c : V → Fin k} (hc : G.IsRDynamicColoring r c) (hns : ¬ Function.Surjective c) :
    G.RDynamicColorable r (k - 1) := by
  classical
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨a, ha⟩ := hns
  cases k with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hcard : Fintype.card {x : Fin (m + 1) // x ≠ a} = Fintype.card (Fin m) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
      simp
    let e : {x : Fin (m + 1) // x ≠ a} ≃ Fin m := Fintype.equivOfCardEq hcard
    let c' : V → Fin m := fun v ↦ e ⟨c v, ha v⟩
    refine rDynamicColorable_iff.mpr ⟨c', ?_⟩
    refine isRDynamicColoring_of_comp_injective
      (f := Subtype.val ∘ (e.symm : Fin m → {x : Fin (m + 1) // x ≠ a})) ?_
    have heq : ((Subtype.val ∘ e.symm) ∘ c') = c := by
      ext v
      simp [c']
    rwa [heq]

/-- Every optimal `r`-dynamic coloring of a finite graph is automatically surjective. -/
theorem surjective_of_eq_rDynamicChromaticNumber {G : SimpleGraph V} {k r : ℕ}
    (hk : G.rDynamicChromaticNumber r = k) {c : V → Fin k}
    (hc : G.IsRDynamicColoring r c) : Function.Surjective c := by
  by_contra hns
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    exact hns fun a ↦ Fin.elim0 a
  have hcol := exists_smaller_of_not_surjective hc hns
  have hle := hcol.rDynamicChromaticNumber_le
  rw [hk, Nat.cast_le] at hle
  omega

/-- On any nonempty finite graph with `0 < r`, `condChromaticNumber G r` coincides with
`G.rDynamicChromaticNumber r`. -/
theorem condChromaticNumber_eq_rDynamicChromaticNumber {G : SimpleGraph V} [Finite V]
    [Nonempty V] {r : ℕ} (hr : 0 < r) :
    condChromaticNumber G r = G.rDynamicChromaticNumber r := by
  have hne : G.rDynamicChromaticNumber r ≠ ⊤ := rDynamicChromaticNumber_ne_top_of_finite G r
  set m := (G.rDynamicChromaticNumber r).toNat
  have hm_eq : G.rDynamicChromaticNumber r = m := (ENat.natCast_toNat hne).symm
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp (rDynamicChromaticNumber_spec hne)
  have hsurj : Function.Surjective c := surjective_of_eq_rDynamicChromaticNumber hm_eq hc
  have hm_pos : 0 < m := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Fin.pos_iff_nonempty.mpr ⟨c v⟩
  have hm_cond : ConditionalColorable G m r := ⟨c, hm_pos, hr, hsurj, hc⟩
  refine le_antisymm ?_ ?_
  · rw [condChromaticNumber_def]
    exact (iInf₂_le m hm_cond).trans (le_of_eq hm_eq.symm)
  · rw [condChromaticNumber_def]
    refine le_iInf₂ fun k hk ↦ ?_
    exact hk.rDynamicColorable.rDynamicChromaticNumber_le

/-- Characterization of `condChromaticNumber G r = k` on nonempty finite graphs (`0 < r`). -/
theorem condChromaticNumber_eq_iff {G : SimpleGraph V} [Finite V] [Nonempty V] {k r : ℕ}
    (hr : 0 < r) :
    condChromaticNumber G r = k ↔
      ConditionalColorable G k r ∧ ∀ m < k, ¬ G.RDynamicColorable r m := by
  rw [condChromaticNumber_eq_rDynamicChromaticNumber hr, rDynamicChromaticNumber_eq_iff]
  refine ⟨fun ⟨hcol, hmin⟩ ↦ ⟨?_, hmin⟩, fun ⟨hcol, hmin⟩ ↦ ⟨hcol.rDynamicColorable, hmin⟩⟩
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  have hk_eq : G.rDynamicChromaticNumber r = k :=
    rDynamicChromaticNumber_eq_iff.mpr ⟨hcol, hmin⟩
  have hsurj := surjective_of_eq_rDynamicChromaticNumber hk_eq hc
  obtain ⟨v⟩ := ‹Nonempty V›
  have hkpos : 0 < k := Fin.pos_iff_nonempty.mpr ⟨c v⟩
  exact ⟨c, hkpos, hr, hsurj, hc⟩

/-- Upper bound: on nonempty finite graphs with `0 < r`, `condChromaticNumber G r ≤ k` iff `G`
admits an `r`-dynamic `k`-coloring (not necessarily surjective when `k > χ_r(G)`). -/
theorem condChromaticNumber_le_iff_rDynamic {G : SimpleGraph V} [Finite V] [Nonempty V]
    {k r : ℕ} (hr : 0 < r) :
    condChromaticNumber G r ≤ k ↔ G.RDynamicColorable r k := by
  rw [condChromaticNumber_eq_rDynamicChromaticNumber hr, rDynamicChromaticNumber_le_iff]

/-- Conditional colorability at `k` gives an upper bound `condChromaticNumber G r ≤ k`. -/
theorem ConditionalColorable.condChromaticNumber_le {G : SimpleGraph V} {k r : ℕ}
    (h : ConditionalColorable G k r) : condChromaticNumber G r ≤ k := by
  rw [condChromaticNumber_def]
  exact iInf₂_le k h

/-- Lower bound characterization for `condChromaticNumber` on nonempty finite graphs. -/
theorem le_condChromaticNumber_iff {G : SimpleGraph V} [Finite V] [Nonempty V] {k r : ℕ}
    (hr : 0 < r) :
    (k : ℕ∞) ≤ condChromaticNumber G r ↔ ∀ m < k, ¬ G.RDynamicColorable r m := by
  rw [condChromaticNumber_eq_rDynamicChromaticNumber hr, le_rDynamicChromaticNumber_iff]

/-- Attainment of `condChromaticNumber G r` by a conditional `(k, r)`-coloring on nonempty finite
graphs with `0 < r`. -/
theorem condChromaticNumber_spec {G : SimpleGraph V} [Finite V] [Nonempty V] {r : ℕ}
    (hr : 0 < r) :
    ConditionalColorable G (condChromaticNumber G r).toNat r := by
  have hne : condChromaticNumber G r ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr]
    exact rDynamicChromaticNumber_ne_top_of_finite G r
  have hm : condChromaticNumber G r = ((condChromaticNumber G r).toNat : ℕ) :=
    (ENat.natCast_toNat hne).symm
  exact ((condChromaticNumber_eq_iff hr).mp hm).1

/-- Positive conditional chromatic number on nonempty finite graphs. -/
theorem condChromaticNumber_pos {G : SimpleGraph V} [Finite V] [Nonempty V] {r : ℕ}
    (hr : 0 < r) : 0 < condChromaticNumber G r := by
  have h := (condChromaticNumber_spec (G := G) hr).rDynamicColorable
  obtain ⟨c, _⟩ := rDynamicColorable_iff.mp h
  have hne : condChromaticNumber G r ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr]
    exact rDynamicChromaticNumber_ne_top_of_finite G r
  rw [← ENat.natCast_toNat hne, Nat.cast_pos]
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Fin.pos_iff_nonempty.mpr ⟨c v⟩

/-- Isomorphism invariance of `condChromaticNumber`. -/
theorem condChromaticNumber_iso_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : condChromaticNumber G r = condChromaticNumber H r := by
  refine le_antisymm ?_ ?_ <;> rw [condChromaticNumber_def]
  · refine le_iInf₂ fun k hk ↦ ?_
    exact ((conditionalColorable_iso_iff e).mpr hk).condChromaticNumber_le
  · refine le_iInf₂ fun k hk ↦ ?_
    exact ((conditionalColorable_iso_iff e).mp hk).condChromaticNumber_le

end ConditionalColoring

/-! ### Unique Colorability and Unique Conditional Colorability -/

section UniqueColoring

variable {V W C₁ C₂ : Type*}

/-- Two colorings `c₁` and `c₂` of `V` induce the **same vertex partition** iff any two vertices
have equal colors in `c₁` precisely when they have equal colors in `c₂`. -/
def SameColorPartition (c₁ : V → C₁) (c₂ : V → C₂) : Prop :=
  ∀ u v : V, c₁ u = c₁ v ↔ c₂ u = c₂ v

theorem sameColorPartition_def (c₁ : V → C₁) (c₂ : V → C₂) :
    SameColorPartition c₁ c₂ = (∀ u v : V, c₁ u = c₁ v ↔ c₂ u = c₂ v) := by
  rw [SameColorPartition]

@[simp, grind =]
theorem sameColorPartition_iff {c₁ : V → C₁} {c₂ : V → C₂} :
    SameColorPartition c₁ c₂ ↔ ∀ u v : V, c₁ u = c₁ v ↔ c₂ u = c₂ v := by
  rw [SameColorPartition]

theorem SameColorPartition.symm {c₁ : V → C₁} {c₂ : V → C₂}
    (h : SameColorPartition c₁ c₂) : SameColorPartition c₂ c₁ :=
  fun u v ↦ (h u v).symm

theorem SameColorPartition.trans {C₃ : Type*} {c₁ : V → C₁} {c₂ : V → C₂} {c₃ : V → C₃}
    (h₁₂ : SameColorPartition c₁ c₂) (h₂₃ : SameColorPartition c₂ c₃) :
    SameColorPartition c₁ c₃ :=
  fun u v ↦ (h₁₂ u v).trans (h₂₃ u v)

/-- Post-composition by an injective map preserves the induced color partition. -/
theorem sameColorPartition_comp_injective {c : V → C₁} {f : C₁ → C₂}
    (hf : Function.Injective f) : SameColorPartition c (f ∘ c) :=
  fun _ _ ↦ hf.eq_iff.symm

/-- For a surjective coloring `c₁ : V → Fin k`, another coloring `c₂ : V → Fin k` induces the same
partition iff it differs by a permutation of `Fin k`. -/
theorem sameColorPartition_iff_exists_perm {k : ℕ} {c₁ c₂ : V → Fin k}
    (hc₁ : Function.Surjective c₁) :
    SameColorPartition c₁ c₂ ↔ ∃ σ : Equiv.Perm (Fin k), c₂ = σ ∘ c₁ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ sameColorPartition_comp_injective σ.injective⟩
  choose f hf using hc₁
  let g : Fin k → Fin k := fun a ↦ c₂ (f a)
  have hg_inj : Function.Injective g := by
    intro a b hab
    have := (h (f a) (f b)).mpr hab
    rwa [hf a, hf b] at this
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  refine ⟨σ, funext fun v ↦ ?_⟩
  change c₂ v = g (c₁ v)
  exact ((h v (f (c₁ v))).mp (hf (c₁ v)).symm)

/-- A graph `G` is **uniquely `n`-colorable** if `0 < n`, `χ(G) = n`, and every pair of proper
`n`-colorings induces the same partition of `V`. -/
def IsUniquelyColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  0 < n ∧ G.chromaticNumber = n ∧ ∀ c₁ c₂ : G.Coloring (Fin n), SameColorPartition c₁ c₂

theorem isUniquelyColorable_def (G : SimpleGraph V) (n : ℕ) :
    IsUniquelyColorable G n =
      (0 < n ∧ G.chromaticNumber = n ∧ ∀ c₁ c₂ : G.Coloring (Fin n), SameColorPartition c₁ c₂) :=
  by rw [IsUniquelyColorable]

@[simp, grind =]
theorem isUniquelyColorable_iff {G : SimpleGraph V} {n : ℕ} :
    IsUniquelyColorable G n ↔
      0 < n ∧ G.chromaticNumber = n ∧ ∀ c₁ c₂ : G.Coloring (Fin n), SameColorPartition c₁ c₂ :=
  by rw [IsUniquelyColorable]

/-- Surjective characterization of `IsUniquelyColorable`. -/
theorem isUniquelyColorable_iff_surjective {G : SimpleGraph V} {n : ℕ} :
    IsUniquelyColorable G n ↔
      0 < n ∧ G.chromaticNumber = n ∧
        ∀ c₁ c₂ : G.Coloring (Fin n),
          Function.Surjective c₁ → Function.Surjective c₂ → SameColorPartition c₁ c₂ := by
  refine ⟨fun ⟨hn, hchi, hpart⟩ ↦ ⟨hn, hchi, fun c₁ c₂ _ _ ↦ hpart c₁ c₂⟩,
    fun ⟨hn, hchi, hpart⟩ ↦ ⟨hn, hchi, fun c₁ c₂ ↦ ?_⟩⟩
  have hall : ∀ c : G.Coloring (Fin n), Function.Surjective c :=
    (le_chromaticNumber_iff_forall_surjective).mp (le_of_eq hchi.symm)
  exact hpart c₁ c₂ (hall c₁) (hall c₂)

/-- A graph `G` is **uniquely `(k, r)`-colorable** if `0 < k`, `0 < r`, `χ_r(G) = k`, and every
pair of conditional `(k, r)`-colorings induces the same partition of `V`. -/
def IsUniquelyConditionalColorable (G : SimpleGraph V) (k r : ℕ) : Prop :=
  0 < k ∧ 0 < r ∧ condChromaticNumber G r = k ∧
    ∀ c₁ c₂ : V → Fin k,
      IsConditionalColoring G r c₁ → IsConditionalColoring G r c₂ → SameColorPartition c₁ c₂

theorem isUniquelyConditionalColorable_def (G : SimpleGraph V) (k r : ℕ) :
    IsUniquelyConditionalColorable G k r =
      (0 < k ∧ 0 < r ∧ condChromaticNumber G r = k ∧
        ∀ c₁ c₂ : V → Fin k,
          IsConditionalColoring G r c₁ → IsConditionalColoring G r c₂ →
            SameColorPartition c₁ c₂) := by
  rw [IsUniquelyConditionalColorable]

@[simp, grind =]
theorem isUniquelyConditionalColorable_iff {G : SimpleGraph V} {k r : ℕ} :
    IsUniquelyConditionalColorable G k r ↔
      0 < k ∧ 0 < r ∧ condChromaticNumber G r = k ∧
        ∀ c₁ c₂ : V → Fin k,
          IsConditionalColoring G r c₁ → IsConditionalColoring G r c₂ →
            SameColorPartition c₁ c₂ := by
  rw [IsUniquelyConditionalColorable]

/-- Isomorphism invariance of `IsUniquelyColorable`. -/
theorem isUniquelyColorable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {n : ℕ} :
    IsUniquelyColorable G n ↔ IsUniquelyColorable H n := by
  simp only [isUniquelyColorable_iff, chromaticNumber_congr e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h c₁ c₂ u v ↦ ?_, fun h c₁ c₂ u v ↦ ?_⟩
  · have h' := h (c₁.comap e.toHom) (c₂.comap e.toHom) (e.symm u) (e.symm v)
    simpa [SimpleGraph.Coloring.comap] using h'
  · have h' := h (c₁.comap e.symm.toHom) (c₂.comap e.symm.toHom) (e u) (e v)
    simpa [SimpleGraph.Coloring.comap] using h'

/-- Isomorphism invariance of `IsUniquelyConditionalColorable`. -/
theorem isUniquelyConditionalColorable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k r : ℕ} :
    IsUniquelyConditionalColorable G k r ↔ IsUniquelyConditionalColorable H k r := by
  simp only [isUniquelyConditionalColorable_iff, condChromaticNumber_iso_eq e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h c₁ c₂ hc₁ hc₂ u v ↦ ?_, fun h c₁ c₂ hc₁ hc₂ u v ↦ ?_⟩
  · have hc₁' : IsConditionalColoring G r (c₁ ∘ e) :=
      (isConditionalColoring_comp_iso_iff e).mpr hc₁
    have hc₂' : IsConditionalColoring G r (c₂ ∘ e) :=
      (isConditionalColoring_comp_iso_iff e).mpr hc₂
    have h' := h (c₁ ∘ e) (c₂ ∘ e) hc₁' hc₂' (e.symm u) (e.symm v)
    simpa using h'
  · have hc₁' : IsConditionalColoring H r (c₁ ∘ e.symm) :=
      (isConditionalColoring_comp_iso_iff e.symm).mpr hc₁
    have hc₂' : IsConditionalColoring H r (c₂ ∘ e.symm) :=
      (isConditionalColoring_comp_iso_iff e.symm).mpr hc₂
    have h' := h (c₁ ∘ e.symm) (c₂ ∘ e.symm) hc₁' hc₂' (e u) (e v)
    simpa using h'

end UniqueColoring

end Papers.arxiv_1106_3456
