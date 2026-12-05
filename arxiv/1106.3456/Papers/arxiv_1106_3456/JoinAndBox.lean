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

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_1106_3456.Defs

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Conditional Coloring of Joins, Bipartite Graphs, Trees, and Cartesian Products

Formalizes Theorems 1, 2 (Case-2 refutation and sharp positive regimes), 3, and 4 from Section 3 of
P. Venkata Subba Reddy and K. Viswanathan Iyer, "Conditional and Unique Coloring of Graphs"
(`arXiv:1106.3456v1`).

## Main declarations

- `thm1`: `χ_r(G₁.join G₂) = χ(G₁.join G₂) = k₁ + k₂` (Section 3, Theorem 1).
- `thm2CounterexampleGraph`, `thm2CounterexampleV₁`, `thm2CounterexampleV₂`,
  `thm2CounterexampleV₁_def`, `thm2CounterexampleV₂_def`, `thm2_counterexample_nonvacuous`,
  `thm2_counterexample`, `thm2_disproof`: Case-2 refutation of Section 3, Theorem 2 at `r = 3` on
  `Fin 12` (standard Lean axioms only).
- `thm2_r_eq_one`, `thm2_r_eq_two`, `thm2_completeBipartite`: sharp positive regimes
  of Section 3, Theorem 2.
- `thm3`: `χ_r(T₁.join T₂) = 2 * (r - 1)` for nontrivial finite trees (Section 3, Theorem 3).
- `thm4`: `χ_r(G₁ □ G₂) ≤ χ_{r₁}(G₁) * χ_{r₂}(G₂)` (Section 3, Theorem 4).

## Source correspondence & errata

- `main.tex:94-96` (Theorem 1): `thm1`; `main.tex:101-103` (Theorem 2): `thm2_*`;
  `main.tex:108-110` (Theorem 3): `thm3`; `main.tex:115-117` (Theorem 4): `thm4`.
- Errata: Section 3, Theorem 2 (`main.tex:101-103`, `arXiv:1106.3456v1`) fails for `r ≥ 3`
  (`thm2_disproof`).
-/

public section

namespace Papers.arxiv_1106_3456

open SimpleGraph

/-! ### Helper Lemmas for Joins and Connected Graphs -/

section Helpers

private lemma connected_exists_adj_of_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] (u : V) : ∃ u' : V, G.Adj u u' := by
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

private lemma connected_exists_adj_of_two_le_chromatic {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : G.chromaticNumber = k) (hk₂ : 2 ≤ k) (u : V) :
    ∃ u' : V, G.Adj u u' := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp <| two_le_chromaticNumber_iff_ne_bot.mp
    (by rw [hk, ← Nat.cast_two, Nat.cast_le]; omega)
  exact @connected_exists_adj_of_nontrivial _ G hG ⟨⟨a, b, hab.ne⟩⟩ u

private lemma connected_subsingleton_of_eq_bot {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hbot : G = ⊥) : Subsingleton V :=
  ⟨fun u v ↦ by
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => rfl
    | @cons _ _ _ hadj _ => subst hbot; exact absurd hadj (by simp)⟩

private lemma join_sum_map_proper {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (c₁ : G₁.Coloring (Fin k₁)) (c₂ : G₂.Coloring (Fin k₂)) :
    (G₁.join G₂).IsProperColoring (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x)) := by
  rintro (u | u) (v | v) hadj h
  · exact c₁.valid (join_adj_inl.mp hadj) (Sum.inl.inj (finSumFinEquiv.injective h))
  · exact absurd (finSumFinEquiv.injective h) (by simp)
  · exact absurd (finSumFinEquiv.injective h) (by simp)
  · exact c₂.valid (join_adj_inr.mp hadj) (Sum.inr.inj (finSumFinEquiv.injective h))

private lemma fin_sum_mul_two_card {V₁ V₂ : Type*} {k : ℕ} (c₁ : V₁ → Fin k) (c₂ : V₂ → Fin k)
    (s : Finset (V₁ ⊕ V₂)) :
    (s.image (fun z ↦ finCongr (two_mul k).symm (finSumFinEquiv (Sum.map c₁ c₂ z)))).card =
      (s.image (fun z ↦ finSumFinEquiv (Sum.map c₁ c₂ z))).card := by
  rw [← Finset.card_image_of_injective _ (finCongr (two_mul k).symm).injective,
    Finset.image_image]
  rfl

private lemma join_lr_card_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {m : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {c : V₁ ⊕ V₂ → Fin m}
    (hc : (G₁.join G₂).IsProperColoring c) :
    (Finset.univ.image (fun u : V₁ ↦ c (.inl u))).card +
      (Finset.univ.image (fun v : V₂ ↦ c (.inr v))).card ≤ m := by
  classical
  have hdisj : Disjoint (Finset.univ.image (fun u : V₁ ↦ c (.inl u)))
      (Finset.univ.image (fun v : V₂ ↦ c (.inr v))) :=
    Finset.disjoint_left.mpr fun _ hL hR ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hR
      exact hc (join_adj_inl_inr u v) heq.symm
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private lemma join_inl_img_subset {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) {c₂ : V₂ → Fin k₂} (hc₂ : Function.Surjective c₂) (u : V₁) :
    Finset.univ.image (fun b : Fin k₂ ↦ finSumFinEquiv (m := k₁) (.inr b)) ⊆
      ((G₁.join G₂).neighborFinset (.inl u)).image
        (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x)) := by
  classical
  exact Finset.image_subset_iff.mpr fun b _ ↦ let ⟨v, hv⟩ := hc₂ b
    Finset.mem_image.mpr
      ⟨.inr v, (mem_neighborFinset ..).mpr (join_adj_inl_inr u v), by simp [hv]⟩

private lemma join_inr_img_subset {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} {c₁ : V₁ → Fin k₁} (c₂ : V₂ → Fin k₂) (hc₁ : Function.Surjective c₁) (v : V₂) :
    Finset.univ.image (fun a : Fin k₁ ↦ finSumFinEquiv (n := k₂) (.inl a)) ⊆
      ((G₁.join G₂).neighborFinset (.inr v)).image
        (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x)) := by
  classical
  exact Finset.image_subset_iff.mpr fun a _ ↦ let ⟨u, hu⟩ := hc₁ a
    Finset.mem_image.mpr
      ⟨.inl u, (mem_neighborFinset ..).mpr (join_adj_inr_inl v u), by simp [hu]⟩

private lemma card_image_finset_inl_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) {c₂ : V₂ → Fin k₂} (hc₂ : Function.Surjective c₂) (u : V₁) :
    k₂ ≤ (((G₁.join G₂).neighborFinset (.inl u)).image
      (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x))).card := by
  have hle := Finset.card_le_card (join_inl_img_subset (G₁ := G₁) (G₂ := G₂) c₁ hc₂ u)
  rwa [Finset.card_image_of_injective _
    (fun a b h ↦ Sum.inr.inj (finSumFinEquiv.injective h)), Finset.card_fin] at hle

private lemma card_image_finset_inr_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} {c₁ : V₁ → Fin k₁} (c₂ : V₂ → Fin k₂) (hc₁ : Function.Surjective c₁) (v : V₂) :
    k₁ ≤ (((G₁.join G₂).neighborFinset (.inr v)).image
      (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x))).card := by
  have hle := Finset.card_le_card (join_inr_img_subset (G₁ := G₁) (G₂ := G₂) c₂ hc₁ v)
  rwa [Finset.card_image_of_injective _
    (fun a b h ↦ Sum.inl.inj (finSumFinEquiv.injective h)), Finset.card_fin] at hle

private lemma card_image_finset_inl_sum_add_one {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} (c₁ : V₁ → Fin k₁) {c₂ : V₂ → Fin k₂} (hc₂ : Function.Surjective c₂)
    {u u' : V₁} (hu' : G₁.Adj u u') :
    k₂ + 1 ≤ (((G₁.join G₂).neighborFinset (.inl u)).image
      (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x))).card := by
  classical
  let S := Finset.univ.image (fun b : Fin k₂ ↦ finSumFinEquiv (m := k₁) (.inr b))
  let a₀ : Fin (k₁ + k₂) := finSumFinEquiv (.inl (c₁ u'))
  have ha₀ : a₀ ∉ S := fun h ↦ let ⟨_, _, hb⟩ := Finset.mem_image.mp h
    absurd (finSumFinEquiv.injective hb) (by simp)
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_image.mpr ⟨.inl u',
    (mem_neighborFinset (G₁.join G₂) (.inl u) (.inl u')).mpr (join_adj_inl.mpr hu'), rfl⟩,
    join_inl_img_subset c₁ hc₂ u⟩ : insert a₀ S ⊆ _)
  rwa [Finset.card_insert_of_notMem ha₀, Finset.card_image_of_injective _
    (fun a b h ↦ Sum.inr.inj (finSumFinEquiv.injective h)), Finset.card_fin] at hle

private lemma card_image_finset_inr_sum_add_one {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} {c₁ : V₁ → Fin k₁} (c₂ : V₂ → Fin k₂) (hc₁ : Function.Surjective c₁)
    {v v' : V₂} (hv' : G₂.Adj v v') :
    k₁ + 1 ≤ (((G₁.join G₂).neighborFinset (.inr v)).image
      (fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x))).card := by
  classical
  let S := Finset.univ.image (fun a : Fin k₁ ↦ finSumFinEquiv (n := k₂) (.inl a))
  let b₀ : Fin (k₁ + k₂) := finSumFinEquiv (.inr (c₂ v'))
  have hb₀ : b₀ ∉ S := fun h ↦ let ⟨_, _, ha⟩ := Finset.mem_image.mp h
    absurd (finSumFinEquiv.injective ha) (by simp)
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_image.mpr ⟨.inr v',
    (mem_neighborFinset (G₁.join G₂) (.inr v) (.inr v')).mpr (join_adj_inr.mpr hv'), rfl⟩,
    join_inr_img_subset c₂ hc₁ v⟩ : insert b₀ S ⊆ _)
  rwa [Finset.card_insert_of_notMem hb₀, Finset.card_image_of_injective _
    (fun a b h ↦ Sum.inl.inj (finSumFinEquiv.injective h)), Finset.card_fin] at hle

end Helpers

/-! ### Theorem 3.1: Conditional Chromatic Number of Graph Joins -/

section Theorem1

/-- For finite connected graphs `G₁` and `G₂` with `χ(G₁) = k₁ ≤ k₂ = χ(G₂)` and `0 < r ≤ k₁ + 1`,
we have `χ_r(G₁.join G₂) = χ(G₁.join G₂) = k₁ + k₂`. -/
theorem thm1 {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    {k₁ k₂ r : ℕ} (hk₁ : G₁.chromaticNumber = k₁) (hk₂ : G₂.chromaticNumber = k₂)
    (hk : k₁ ≤ k₂) (hr₀ : 0 < r) (hr : r ≤ k₁ + 1) :
    condChromaticNumber (G₁.join G₂) r = (G₁.join G₂).chromaticNumber ∧
      condChromaticNumber (G₁.join G₂) r = ((k₁ + k₂ : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁; let _ : Fintype V₂ := Fintype.ofFinite V₂
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl hG₁.nonempty.some⟩
  have hchi_join : (G₁.join G₂).chromaticNumber = ((k₁ + k₂ : ℕ) : ℕ∞) := by
    rw [chromaticNumber_join, hk₁, hk₂, Nat.cast_add]
  obtain ⟨c₁⟩ := chromaticNumber_le_iff_colorable.mp hk₁.le
  obtain ⟨c₂⟩ := chromaticNumber_le_iff_colorable.mp hk₂.le
  have hc₁_surj := (chromaticNumber_eq_iff_forall_surjective ⟨c₁⟩).mp hk₁ c₁
  have hc₂_surj := (chromaticNumber_eq_iff_forall_surjective ⟨c₂⟩).mp hk₂ c₂
  have hk₁_pos : 0 < k₁ := Fin.pos_iff_nonempty.mpr ⟨c₁ hG₁.nonempty.some⟩
  let c : V₁ ⊕ V₂ → Fin (k₁ + k₂) := fun x ↦ finSumFinEquiv (Sum.map c₁ c₂ x)
  have hc_cond : IsConditionalColoring (G₁.join G₂) r c := by
    rw [isConditionalColoring_iff_card_image]
    refine ⟨by omega, hr₀, finSumFinEquiv.surjective.comp (hc₁_surj.sumMap hc₂_surj),
      join_sum_map_proper c₁ c₂, fun x ↦ ?_⟩
    by_cases hk₂_one : k₂ = 1
    · have h₁ := connected_subsingleton_of_eq_bot hG₁
        (chromaticNumber_eq_one_iff.mp (by simp [hk₁, (by omega : k₁ = 1)])).1
      have h₂ := connected_subsingleton_of_eq_bot hG₂
        (chromaticNumber_eq_one_iff.mp (by simp [hk₂, hk₂_one])).1
      have hcard2 : Fintype.card (V₁ ⊕ V₂) ≤ 2 := by
        rw [Fintype.card_sum]
        exact Nat.add_le_add (Fintype.card_le_one_iff_subsingleton.mpr h₁)
          (Fintype.card_le_one_iff_subsingleton.mpr h₂)
      have hdeg1 : (G₁.join G₂).degree x ≤ 1 :=
        Nat.lt_succ_iff.mp (((G₁.join G₂).degree_lt_card_verts x).trans_le hcard2)
      rcases x with u | v
      · exact (min_le_right _ _).trans
          (hdeg1.trans ((by omega : 1 ≤ k₂).trans (card_image_finset_inl_sum c₁ hc₂_surj u)))
      · exact (min_le_right _ _).trans
          (hdeg1.trans ((by omega : 1 ≤ k₁).trans (card_image_finset_inr_sum c₂ hc₁_surj v)))
    · rcases x with u | v
      · by_cases hrk₂ : r ≤ k₂
        · exact (min_le_left _ _).trans (hrk₂.trans (card_image_finset_inl_sum c₁ hc₂_surj u))
        · obtain ⟨u', hu'⟩ := connected_exists_adj_of_two_le_chromatic hG₁ hk₁ (by omega) u
          exact (min_le_left _ _).trans <| (by omega : r ≤ k₂ + 1).trans
            (card_image_finset_inl_sum_add_one c₁ hc₂_surj hu')
      · by_cases hrk₁ : r ≤ k₁
        · exact (min_le_left _ _).trans (hrk₁.trans (card_image_finset_inr_sum c₂ hc₁_surj v))
        · obtain ⟨v', hv'⟩ := connected_exists_adj_of_two_le_chromatic hG₂ hk₂ (by omega) v
          exact (min_le_left _ _).trans <| (by omega : r ≤ k₁ + 1).trans
            (card_image_finset_inr_sum_add_one c₂ hc₁_surj hv')
  have hle := (conditionalColorable_iff.mpr ⟨c, hc_cond⟩).condChromaticNumber_le
  have hge : (G₁.join G₂).chromaticNumber ≤ condChromaticNumber (G₁.join G₂) r := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr₀]
    exact chromaticNumber_le_rDynamicChromaticNumber _ r
  have heq := le_antisymm hle (hchi_join ▸ hge)
  exact ⟨heq.trans hchi_join.symm, heq⟩

end Theorem1

/-! ### Theorem 3.2: Counterexample, Case-2 Refutation, and Positive Regimes -/

section Theorem2Counterexample

/-- A `12`-vertex bipartite graph with parts `V₁ = {0..5}` and `V₂ = {6..11}`:
vertices `0, 1, 2` are adjacent to all of `V₂`, vertices `6, 7, 8` are adjacent to all of `V₁`,
and `i + 3` (`i < 3`) is adjacent to `j + 9` (`j < 3`) iff `i ≠ j`. -/
def thm2CounterexampleGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    (u.val < 6 ∧ 6 ≤ v.val ∧ (u.val < 3 ∨ v.val < 9 ∨ u.val + 6 ≠ v.val)) ∨
    (v.val < 6 ∧ 6 ≤ u.val ∧ (v.val < 3 ∨ u.val < 9 ∨ v.val + 6 ≠ u.val))
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

theorem thm2CounterexampleGraph_adj_def (u v : Fin 12) :
    thm2CounterexampleGraph.Adj u v =
      ((u.val < 6 ∧ 6 ≤ v.val ∧ (u.val < 3 ∨ v.val < 9 ∨ u.val + 6 ≠ v.val)) ∨
      (v.val < 6 ∧ 6 ≤ u.val ∧ (v.val < 3 ∨ u.val < 9 ∨ v.val + 6 ≠ u.val))) := by
  rw [thm2CounterexampleGraph]

@[simp]
theorem thm2CounterexampleGraph_adj_iff {u v : Fin 12} :
    thm2CounterexampleGraph.Adj u v ↔
      (u.val < 6 ∧ 6 ≤ v.val ∧ (u.val < 3 ∨ v.val < 9 ∨ u.val + 6 ≠ v.val)) ∨
      (v.val < 6 ∧ 6 ≤ u.val ∧ (v.val < 3 ∨ u.val < 9 ∨ v.val + 6 ≠ u.val)) := by
  rw [thm2CounterexampleGraph_adj_def]

/-- Decidable adjacency on `thm2CounterexampleGraph`. -/
instance instDecidableRelThm2CounterexampleGraphAdj :
    DecidableRel thm2CounterexampleGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ thm2CounterexampleGraph_adj_iff

/-- Left part `V₁ = {0..5}` of `thm2CounterexampleGraph`. -/
def thm2CounterexampleV₁ : Set (Fin 12) := {u : Fin 12 | u.val < 6}

/-- Right part `V₂ = {6..11}` of `thm2CounterexampleGraph`. -/
def thm2CounterexampleV₂ : Set (Fin 12) := {v : Fin 12 | 6 ≤ v.val}

theorem thm2CounterexampleV₁_def :
    thm2CounterexampleV₁ = {u : Fin 12 | u.val < 6} := by rw [thm2CounterexampleV₁]

theorem thm2CounterexampleV₂_def :
    thm2CounterexampleV₂ = {v : Fin 12 | 6 ≤ v.val} := by rw [thm2CounterexampleV₂]

@[simp]
theorem mem_thm2CounterexampleV₁ {u : Fin 12} : u ∈ thm2CounterexampleV₁ ↔ u.val < 6 := by
  rw [thm2CounterexampleV₁_def]; rfl

@[simp]
theorem mem_thm2CounterexampleV₂ {v : Fin 12} : v ∈ thm2CounterexampleV₂ ↔ 6 ≤ v.val := by
  rw [thm2CounterexampleV₂_def]; rfl

/-- Explicit conditional `(5, 3)`-coloring `[0,0,0, 2,3,4, 1,1,1, 2,3,4]` of
`thm2CounterexampleGraph`. -/
def thm2CounterexampleColoring : Fin 12 → Fin 5
  | 0 | 1 | 2 => 0
  | 3 | 9 => 2
  | 4 | 10 => 3
  | 5 | 11 => 4
  | 6 | 7 | 8 => 1

private lemma thm2Counterexample_connected : thm2CounterexampleGraph.Connected :=
  Connected.mk fun x y ↦
    have h0 : ∀ z : Fin 12, thm2CounterexampleGraph.Reachable z 0 := fun z ↦ by
      by_cases hz : z.val < 6
      · exact (Adj.reachable (v := (6 : Fin 12)) (thm2CounterexampleGraph_adj_iff.mpr
          (.inl ⟨hz, by decide, .inr (.inl (by decide))⟩))).trans (Adj.reachable (by decide))
      · exact Adj.reachable (thm2CounterexampleGraph_adj_iff.mpr
          (.inr ⟨by decide, by omega, .inl (by decide)⟩))
    (h0 x).trans (h0 y).symm

/-- Non-vacuity witness: `thm2CounterexampleGraph` is connected and bipartite covering `Set.univ`
with nonempty parts `thm2CounterexampleV₁` and `thm2CounterexampleV₂`, `|S₁| = |S₂| = 3`, and
`0 < 3 ≤ |S₁|`. -/
theorem thm2_counterexample_nonvacuous :
    thm2CounterexampleGraph.Connected ∧
      thm2CounterexampleGraph.IsBipartiteWith thm2CounterexampleV₁ thm2CounterexampleV₂ ∧
      thm2CounterexampleV₁ ∪ thm2CounterexampleV₂ = Set.univ ∧
      thm2CounterexampleV₁.Nonempty ∧
      thm2CounterexampleV₂.Nonempty ∧
      0 < (3 : ℕ) ∧
      (⋂ u ∈ thm2CounterexampleV₁, thm2CounterexampleGraph.neighborSet u).ncard ≤
        (⋂ v ∈ thm2CounterexampleV₂, thm2CounterexampleGraph.neighborSet v).ncard ∧
      3 ≤ (⋂ u ∈ thm2CounterexampleV₁, thm2CounterexampleGraph.neighborSet u).ncard := by
  have hS₁ : (⋂ u ∈ thm2CounterexampleV₁, thm2CounterexampleGraph.neighborSet u).ncard = 3 := by
    have hc₁ : (⋂ u ∈ thm2CounterexampleV₁, thm2CounterexampleGraph.neighborSet u) =
        (({6, 7, 8} : Finset (Fin 12)) : Set (Fin 12)) := Set.ext fun v ↦ by
      simp only [Set.mem_iInter, mem_neighborSet, mem_thm2CounterexampleV₁,
        thm2CounterexampleGraph_adj_iff, Finset.mem_coe]
      fin_cases v <;> decide
    rw [hc₁, Set.ncard_coe_finset]; decide
  have hS₂ : (⋂ v ∈ thm2CounterexampleV₂, thm2CounterexampleGraph.neighborSet v).ncard = 3 := by
    have hc₂ : (⋂ v ∈ thm2CounterexampleV₂, thm2CounterexampleGraph.neighborSet v) =
        (({0, 1, 2} : Finset (Fin 12)) : Set (Fin 12)) := Set.ext fun u ↦ by
      simp only [Set.mem_iInter, mem_neighborSet, mem_thm2CounterexampleV₂,
        thm2CounterexampleGraph_adj_iff, Finset.mem_coe]
      fin_cases u <;> decide
    rw [hc₂, Set.ncard_coe_finset]; decide
  refine ⟨thm2Counterexample_connected,
    ⟨Set.disjoint_left.mpr fun u h₁ h₂ ↦ by simp at h₁ h₂; omega,
     fun u v h ↦ (thm2CounterexampleGraph_adj_iff.mp h).elim
       (fun ⟨hu, hv, _⟩ ↦ .inl ⟨hu, hv⟩) (fun ⟨hv, hu, _⟩ ↦ .inr ⟨hu, hv⟩)⟩,
    Set.ext fun x ↦ by simp; omega, ⟨0, by simp⟩, ⟨6, by simp⟩, by decide, by omega, by omega⟩

/-- Counterexample calculation: `thm2CounterexampleColoring` is a conditional `(5, 3)`-coloring of
`thm2CounterexampleGraph`, so `χ_3(thm2CounterexampleGraph) ≤ 5 < 6 = 2 * 3`. -/
theorem thm2_counterexample :
    ConditionalColorable thm2CounterexampleGraph 5 3 ∧
      condChromaticNumber thm2CounterexampleGraph 3 ≤ 5 ∧
      condChromaticNumber thm2CounterexampleGraph 3 ≠ ((2 * 3 : ℕ) : ℕ∞) := by
  have hcol : ConditionalColorable thm2CounterexampleGraph 5 3 :=
    conditionalColorable_iff.mpr ⟨thm2CounterexampleColoring, by decide⟩
  have hle := hcol.condChromaticNumber_le
  exact ⟨hcol, hle, fun heq ↦ by rw [heq, Nat.cast_le] at hle; omega⟩

/-- Refutation of the bipartite common-neighborhood formula: there exist finite connected bipartite
graphs `G(V₁, V₂)` covering `Set.univ` with `0 < r ≤ |S₁| ≤ |S₂|` and `χ_r(G) ≠ 2r`. -/
theorem thm2_disproof :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (V₁ V₂ : Set V),
        G.Connected → G.IsBipartiteWith V₁ V₂ → V₁ ∪ V₂ = Set.univ →
        V₁.Nonempty → V₂.Nonempty → ∀ r : ℕ, 0 < r →
        (⋂ u ∈ V₁, G.neighborSet u).ncard ≤ (⋂ v ∈ V₂, G.neighborSet v).ncard →
        r ≤ (⋂ u ∈ V₁, G.neighborSet u).ncard →
        condChromaticNumber G r = ((2 * r : ℕ) : ℕ∞) := by
  intro hall
  obtain ⟨hconn, hbip, hcov, hV₁, hV₂, hr0, hSle, hrle⟩ := thm2_counterexample_nonvacuous
  exact thm2_counterexample.2.2
    (hall thm2CounterexampleGraph thm2CounterexampleV₁ thm2CounterexampleV₂
      hconn hbip hcov hV₁ hV₂ 3 hr0 hSle hrle)

end Theorem2Counterexample

section Theorem2Positive

/-- Sharp `r = 1` bipartite regime: for any finite bipartite graph `G(V₁, V₂)` with `V₁`
nonempty and at least one common neighbor of `V₁`, `χ₁(G) = 2 * 1`. -/
theorem thm2_r_eq_one {V : Type*} [Finite V] {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hBip : G.IsBipartiteWith V₁ V₂) (hV₁ : V₁.Nonempty)
    (hS₁ : 1 ≤ (⋂ u ∈ V₁, G.neighborSet u).ncard) :
    condChromaticNumber G 1 = ((2 * 1 : ℕ) : ℕ∞) := by
  obtain ⟨u, hu⟩ := hV₁; have : Nonempty V := ⟨u⟩
  obtain ⟨v, hv⟩ := (Set.nonempty_of_ncard_ne_zero (by omega) :
    (⋂ u ∈ V₁, G.neighborSet u).Nonempty)
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by subst hbot; exact Set.mem_iInter₂.mp hv u hu
  rw [condChromaticNumber_eq_rDynamicChromaticNumber Nat.zero_lt_one, rDynamicChromaticNumber_one,
    chromaticNumber_eq_two_iff.mpr ⟨hBip.isBipartite, hne_bot⟩]; rfl

private lemma fin3_exists_unique_ne (a b : Fin 3) (hab : a ≠ b) :
    ∃ x : Fin 3, x ≠ a ∧ x ≠ b ∧ ∀ y : Fin 3, y ≠ a → y ≠ b → y = x := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma not_two_dynamic_three_of_monochromatic_common {V : Type*} [Finite V]
    {G : SimpleGraph V} {V₁ V₂ : Set V} {S₁ S₂ : Finset V}
    (hBip : G.IsBipartiteWith V₁ V₂)
    (hS₁_sub : (S₁ : Set V) ⊆ V₂) (hS₂_sub : (S₂ : Set V) ⊆ V₁)
    (hadj₁ : ∀ u ∈ V₁, ∀ v ∈ S₁, G.Adj u v) (hadj₂ : ∀ v ∈ V₂, ∀ u ∈ S₂, G.Adj u v)
    (hS₁_two : 2 ≤ S₁.card) (hS₂_two : 2 ≤ S₂.card)
    {c : V → Fin 3} (hc : G.IsRDynamicColoring 2 c) {α : Fin 3} (hmono : ∀ v ∈ S₁, c v = α) :
    False := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have h2_absurd : ∀ {x : V} {δ : Fin 3}, 2 ≤ G.degree x →
      (G.neighborFinset x).image c ⊆ {δ} → False := fun {x δ} hdeg hsub ↦ by
    have hx := (le_min le_rfl hdeg).trans (isRDynamicAt_iff_card_image.mp (hc.at x))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton δ).le; omega
  have hcV₁_ne : ∀ u ∈ V₁, c u ≠ α := fun u hu heq ↦
    hc.isProperColoring (hadj₁ u hu b₀ hb₀) (heq.trans (hmono b₀ hb₀).symm)
  have hdeg_V₁ : ∀ u ∈ V₁, 2 ≤ G.degree u := fun u hu ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact hS₁_two.trans (Finset.card_le_card fun v hv ↦
      (mem_neighborFinset G u v).mpr (hadj₁ u hu v hv))
  obtain ⟨y, hy_nb, hyα⟩ : ∃ y ∈ G.neighborFinset a₀, c y ≠ α := by
    by_contra hno; push Not at hno
    exact h2_absurd (hdeg_V₁ a₀ (hS₂_sub ha₀))
      (Finset.image_subset_iff.mpr fun z hz ↦ Finset.mem_singleton.mpr (hno z hz))
  have hy_V₂ : y ∈ V₂ := hBip.mem_of_mem_adj (hS₂_sub ha₀) ((mem_neighborFinset G a₀ y).mp hy_nb)
  obtain ⟨β, _, _, huniq⟩ := fin3_exists_unique_ne α (c y) hyα.symm
  have hS₂_mono : ∀ w ∈ S₂, c w = β := fun w hw ↦
    huniq (c w) (hcV₁_ne w (hS₂_sub hw)) fun heq ↦ hc.isProperColoring (hadj₂ y hy_V₂ w hw) heq
  have hcV₂_ne : ∀ z ∈ V₂, c z ≠ β := fun z hz heq ↦
    hc.isProperColoring (hadj₂ z hz a₀ ha₀).symm (heq.trans (hS₂_mono a₀ ha₀).symm)
  have hcV₁_eq : ∀ u ∈ V₁, c u = β := fun u hu ↦ by
    by_contra hne
    have hcy_eq : c u = c y := by by_contra hne_y; exact hne (huniq (c u) (hcV₁_ne u hu) hne_y)
    refine h2_absurd (δ := α) (hdeg_V₁ u hu) (Finset.image_subset_iff.mpr fun z hz ↦
      Finset.mem_singleton.mpr <| by_contra fun hzα ↦
        have hadj_uz := (mem_neighborFinset G u z).mp hz
        hcV₂_ne z (hBip.mem_of_mem_adj hu hadj_uz) (huniq (c z) hzα
          fun h ↦ hc.isProperColoring hadj_uz (hcy_eq.trans h.symm)))
  have hdeg_b₀ : 2 ≤ G.degree b₀ := by
    rw [← card_neighborFinset_eq_degree]
    exact hS₂_two.trans (Finset.card_le_card fun u hu ↦
      (mem_neighborFinset G b₀ u).mpr (hadj₂ b₀ (hS₁_sub hb₀) u hu).symm)
  exact h2_absurd hdeg_b₀ <| Finset.image_subset_iff.mpr fun u hu ↦ Finset.mem_singleton.mpr <|
    hcV₁_eq u (hBip.mem_of_mem_adj' (hS₁_sub hb₀) ((mem_neighborFinset G b₀ u).mp hu).symm)

/-- Sharp `r = 2` bipartite regime: for any finite bipartite graph `G(V₁, V₂)` covering `Set.univ`
with `V₁, V₂` nonempty and `2 ≤ |S₁|, |S₂|`, we have `χ₂(G) = 2 * 2`. -/
theorem thm2_r_eq_two {V : Type*} [Finite V] {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hBip : G.IsBipartiteWith V₁ V₂) (hcov : V₁ ∪ V₂ = Set.univ)
    (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hS₁ : 2 ≤ (⋂ u ∈ V₁, G.neighborSet u).ncard)
    (hS₂ : 2 ≤ (⋂ v ∈ V₂, G.neighborSet v).ncard) :
    condChromaticNumber G 2 = ((2 * 2 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S₁ : Finset V := (⋂ u ∈ V₁, G.neighborSet u).toFinset
  let S₂ : Finset V := (⋂ v ∈ V₂, G.neighborSet v).toFinset
  have hS₁_sub : (S₁ : Set V) ⊆ V₂ := fun _ hv ↦
    hBip.mem_of_mem_adj hV₁.some_mem (Set.mem_iInter₂.mp (Set.mem_toFinset.mp hv) _ hV₁.some_mem)
  have hS₂_sub : (S₂ : Set V) ⊆ V₁ := fun _ hu ↦ hBip.mem_of_mem_adj' hV₂.some_mem
    (Set.mem_iInter₂.mp (Set.mem_toFinset.mp hu) _ hV₂.some_mem).symm
  have hadj₁ : ∀ u ∈ V₁, ∀ v ∈ S₁, G.Adj u v :=
    fun u hu _ hv ↦ Set.mem_iInter₂.mp (Set.mem_toFinset.mp hv) u hu
  have hadj₂ : ∀ v ∈ V₂, ∀ u ∈ S₂, G.Adj u v :=
    fun v hv _ hu ↦ (Set.mem_iInter₂.mp (Set.mem_toFinset.mp hu) v hv).symm
  have hS₁_card : 2 ≤ S₁.card := by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hS₂_card : 2 ≤ S₂.card := by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨b₀, hb₀, b₁, hb₁, hb_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S₁.card)
  obtain ⟨a₀, ha₀, a₁, ha₁, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
  have : Nonempty V := ⟨a₀⟩
  let c : V → Fin 4 :=
    fun x ↦ if x = a₁ then 1 else if x ∈ V₁ then 0 else if x = b₁ then 3 else 2
  have hc_cond : IsConditionalColoring G 2 c := by
    rw [isConditionalColoring_iff_card_image]
    have ha₀_V₁ : a₀ ∈ V₁ := hS₂_sub ha₀; have ha₁_V₁ : a₁ ∈ V₁ := hS₂_sub ha₁
    have hb₀_nV₁ : b₀ ∉ V₁ := Set.disjoint_right.mp hBip.disjoint (hS₁_sub hb₀)
    have hb₁_nV₁ : b₁ ∉ V₁ := Set.disjoint_right.mp hBip.disjoint (hS₁_sub hb₁)
    have hba₀ : b₀ ≠ a₁ := fun h ↦ hb₀_nV₁ (h ▸ ha₁_V₁)
    have hba₁ : b₁ ≠ a₁ := fun h ↦ hb₁_nV₁ (h ▸ ha₁_V₁)
    have hcross : ∀ {u v : V}, u ∈ V₁ → v ∈ V₂ → c u ≠ c v := fun {u v} hu hv ↦ by
      have hv' : v ∉ V₁ := Set.disjoint_right.mp hBip.disjoint hv
      have hva : v ≠ a₁ := fun h ↦ hv' (h ▸ ha₁_V₁)
      simp only [c, hu, hv', hva, ↓reduceIte]; split_ifs <;> decide
    have hpair_at : ∀ {x p q : V}, G.Adj x p → G.Adj x q → c p ≠ c q →
        min 2 (G.degree x) ≤ ((G.neighborFinset x).image c).card := fun hp hq hne ↦
      (min_le_left _ _).trans <| by
        simpa [Finset.card_pair hne] using Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_image_of_mem c ((mem_neighborFinset ..).mpr hp),
           Finset.singleton_subset_iff.mpr
             (Finset.mem_image_of_mem c ((mem_neighborFinset ..).mpr hq))⟩)
    refine ⟨by decide, by decide, fun y ↦ ?_, fun x y hadj ↦ ?_, fun x ↦ ?_⟩
    · fin_cases y
      · exact ⟨a₀, by simp [c, ha_ne, ha₀_V₁]⟩
      · exact ⟨a₁, by simp [c]⟩
      · exact ⟨b₀, by simp [c, hba₀, hb₀_nV₁, hb_ne]⟩
      · exact ⟨b₁, by simp [c, hba₁, hb₁_nV₁]⟩
    · exact (hBip.mem_of_adj hadj).elim (fun ⟨hx, hy⟩ ↦ hcross hx hy)
        (fun ⟨hx, hy⟩ ↦ (hcross hy hx).symm)
    · rcases (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ x) with hx₁ | hx₂
      · exact hpair_at (hadj₁ x hx₁ b₀ hb₀) (hadj₁ x hx₁ b₁ hb₁)
          (by simp [c, hba₀, hba₁, hb₀_nV₁, hb₁_nV₁, hb_ne])
      · exact hpair_at (hadj₂ x hx₂ a₀ ha₀).symm (hadj₂ x hx₂ a₁ ha₁).symm
          (by simp [c, ha_ne, ha₀_V₁])
  have hle := (conditionalColorable_iff.mpr ⟨c, hc_cond⟩).condChromaticNumber_le
  have hge : ((4 : ℕ) : ℕ∞) ≤ condChromaticNumber G 2 := by
    rw [le_condChromaticNumber_iff (by decide)]
    intro m hm hcol
    have hdeg_a₀ : 2 ≤ G.degree a₀ := by
      rw [← card_neighborFinset_eq_degree]
      exact hS₁_card.trans (Finset.card_le_card fun v hv ↦
        (mem_neighborFinset G a₀ v).mpr (hadj₁ a₀ (hS₂_sub ha₀) v hv))
    have h3_le : (3 : ℕ∞) ≤ G.rDynamicChromaticNumber 2 := by
      simpa [min_eq_left hdeg_a₀] using
        min_add_one_le_rDynamicChromaticNumber_of_degree (G := G) (v := a₀) 2
    have hm_ge3 : 3 ≤ m := by simpa using h3_le.trans hcol.rDynamicChromaticNumber_le
    obtain rfl : m = 3 := by omega
    obtain ⟨c', hc'⟩ := rDynamicColorable_iff.mp hcol
    have hdisj : Disjoint (S₁.image c') (S₂.image c') := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h₂
      exact hc'.isProperColoring (hadj₁ u (hS₂_sub hu) v hv) heq
    have hpos₁ : 0 < (S₁.image c').card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem c' hb₀⟩
    have hpos₂ : 0 < (S₂.image c').card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem c' ha₀⟩
    have hsum : (S₁.image c').card + (S₂.image c').card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    have hmono : ∀ {A : Finset V} {α : Fin 3}, A.image c' = {α} → ∀ x ∈ A, c' x = α :=
      fun hA x hx ↦ Finset.mem_singleton.mp (hA ▸ Finset.mem_image_of_mem c' hx)
    rcases (by omega : (S₁.image c').card = 1 ∨ (S₂.image c').card = 1) with h | h <;>
      obtain ⟨α, hα⟩ := Finset.card_eq_one.mp h
    · exact not_two_dynamic_three_of_monochromatic_common hBip hS₁_sub hS₂_sub hadj₁ hadj₂
        hS₁_card hS₂_card hc' (hmono hα)
    · exact not_two_dynamic_three_of_monochromatic_common hBip.symm hS₂_sub hS₁_sub
        (fun v hv u hu ↦ (hadj₂ v hv u hu).symm) (fun u hu v hv ↦ (hadj₁ u hu v hv).symm)
        hS₂_card hS₁_card hc' (hmono hα)
  exact le_antisymm hle hge

/-- Complete bipartite regime: for finite vertex types `V₁`, `V₂` and `0 < r ≤ min |V₁| |V₂|`,
`χ_r(completeBipartiteGraph V₁ V₂) = 2 * r`. -/
theorem thm2_completeBipartite {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {r : ℕ}
    (hr₀ : 0 < r) (hr : r ≤ min (Fintype.card V₁) (Fintype.card V₂)) :
    condChromaticNumber (completeBipartiteGraph V₁ V₂) r = ((2 * r : ℕ) : ℕ∞) := by
  classical
  rw [show completeBipartiteGraph V₁ V₂ = (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) by
    ext (u | u) (v | v) <;> simp]
  set J := (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)
  have hr₁ : r ≤ Fintype.card V₁ := hr.trans (min_le_left _ _)
  have hr₂ : r ≤ Fintype.card V₂ := hr.trans (min_le_right _ _)
  let e₁ := Fintype.equivFin V₁; let e₂ := Fintype.equivFin V₂
  let f₁ : V₁ → Fin r := fun u ↦ ⟨min (e₁ u).val (r - 1), by omega⟩
  let f₂ : V₂ → Fin r := fun v ↦ ⟨min (e₂ v).val (r - 1), by omega⟩
  have hf₁ : Function.Surjective f₁ := fun i ↦ ⟨e₁.symm ⟨i.val, by omega⟩,
    Fin.ext (by simp [f₁, Nat.min_eq_left (by omega : i.val ≤ r - 1)])⟩
  have hf₂ : Function.Surjective f₂ := fun i ↦ ⟨e₂.symm ⟨i.val, by omega⟩,
    Fin.ext (by simp [f₂, Nat.min_eq_left (by omega : i.val ≤ r - 1)])⟩
  let c : V₁ ⊕ V₂ → Fin (2 * r) :=
    fun x ↦ finCongr (two_mul r).symm (finSumFinEquiv (Sum.map f₁ f₂ x))
  have hc_cond : IsConditionalColoring J r c := by
    rw [isConditionalColoring_iff_card_image]
    refine ⟨by omega, hr₀, (finCongr (two_mul r).symm).surjective.comp
        (finSumFinEquiv.surjective.comp (hf₁.sumMap hf₂)),
      fun x y hadj heq ↦ join_sum_map_proper (Coloring.mk f₁ (by simp))
        (Coloring.mk f₂ (by simp)) hadj ((finCongr (two_mul r).symm).injective heq), fun x ↦ ?_⟩
    dsimp only [c]; rw [fin_sum_mul_two_card]
    rcases x with u | v
    · exact (min_le_left _ _).trans (card_image_finset_inl_sum (G₁ := ⊥) (G₂ := ⊥) f₁ hf₂ u)
    · exact (min_le_left _ _).trans (card_image_finset_inr_sum (G₁ := ⊥) (G₂ := ⊥) f₂ hf₁ v)
  let a : V₁ := e₁.symm ⟨0, by omega⟩; let b : V₂ := e₂.symm ⟨0, by omega⟩
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl a⟩
  have hle := (conditionalColorable_iff.mpr ⟨c, hc_cond⟩).condChromaticNumber_le
  have hge : ((2 * r : ℕ) : ℕ∞) ≤ condChromaticNumber J r := by
    rw [le_condChromaticNumber_iff hr₀]
    intro m hm hcol
    obtain ⟨c', hc'⟩ := rDynamicColorable_iff.mp hcol
    have hsum := join_lr_card_le hc'.isProperColoring
    have hnb_a : J.neighborFinset (.inl a) = Finset.univ.image Sum.inr := by
      ext (u | v) <;> simp [mem_neighborFinset, J, join_adj_inl, join_adj_inl_inr]
    have hnb_b : J.neighborFinset (.inr b) = Finset.univ.image Sum.inl := by
      ext (u | v) <;> simp [mem_neighborFinset, J, join_adj_inr, join_adj_inr_inl]
    have ha_deg : r ≤ J.degree (.inl a) := by simpa [← card_neighborFinset_eq_degree, hnb_a,
      (Finset.card_image_of_injective _ (Sum.inr_injective (α := V₁)))] using hr₂
    have hb_deg : r ≤ J.degree (.inr b) := by simpa [← card_neighborFinset_eq_degree, hnb_b,
      (Finset.card_image_of_injective _ (Sum.inl_injective (β := V₂)))] using hr₁
    have hR : r ≤ (Finset.univ.image (fun v : V₂ ↦ c' (.inr v))).card := by
      simpa [hnb_a, Finset.image_image, Function.comp_def] using
        (le_min le_rfl ha_deg).trans (isRDynamicAt_iff_card_image.mp (hc'.at (.inl a)))
    have hL : r ≤ (Finset.univ.image (fun u : V₁ ↦ c' (.inl u))).card := by
      simpa [hnb_b, Finset.image_image, Function.comp_def] using
        (le_min le_rfl hb_deg).trans (isRDynamicAt_iff_card_image.mp (hc'.at (.inr b)))
    omega
  exact le_antisymm hle hge

end Theorem2Positive

/-! ### Theorem 3.3: Conditional Chromatic Number of Joins of Trees -/

section Theorem3

private lemma exists_surjective_coloring_of_isTree {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk₂ : 2 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ c : T.Coloring (Fin k), Function.Surjective c := by
  classical
  have : Nonempty V := Nontrivial.to_nonempty
  let u₀ : V := Classical.arbitrary V
  obtain ⟨v₀, hv₀⟩ := connected_exists_adj_of_nontrivial hT.connected u₀
  let c₀ : T.Coloring (Fin 2) := hT.coloringTwo
  have hc₀_ne := c₀.valid hv₀
  let A : Finset V := (Finset.univ.erase u₀).erase v₀
  have hA_card : A.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀.ne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (by omega : k - 2 ≤ A.card)
  let e : S ≃ Fin (k - 2) := S.equivFin.trans (finCongr hS_card)
  let cFun : V → Fin k := fun w ↦
    if hw : w ∈ S then ⟨2 + (e ⟨w, hw⟩).val, by omega⟩ else ⟨(c₀ w).val, by omega⟩
  have hproper : ∀ {x y : V}, T.Adj x y → cFun x ≠ cFun y := fun {x y} hadj hxy ↦ by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp only [cFun, hx, hy, ↓reduceDIte, Fin.ext_iff] at hxy
    · exact T.ne_of_adj hadj
        (congrArg Subtype.val (e.injective (Fin.ext (by omega) : e ⟨x, hx⟩ = e ⟨y, hy⟩)))
    · have := (c₀ y).isLt; omega
    · have := (c₀ x).isLt; omega
    · exact c₀.valid hadj (Fin.ext hxy)
  have hsurj : Function.Surjective cFun := fun j ↦ by
    by_cases hj : j.val < 2
    · have hu₀_not : u₀ ∉ S := fun h ↦ Finset.notMem_erase u₀ _ (Finset.erase_subset v₀ _ (hSA h))
      have hv₀_not : v₀ ∉ S := fun h ↦ Finset.notMem_erase v₀ _ (hSA h)
      by_cases hju : j.val = (c₀ u₀).val
      · exact ⟨u₀, Fin.ext (by dsimp [cFun]; split_ifs; exact hju.symm)⟩
      · have := (c₀ u₀).isLt; have := (c₀ v₀).isLt; have := Fin.val_ne_of_ne hc₀_ne
        exact ⟨v₀, Fin.ext (by dsimp [cFun]; split_ifs; change (c₀ v₀).val = j.val; omega)⟩
    · let w : S := e.symm ⟨j.val - 2, by omega⟩
      refine ⟨w.1, Fin.ext ?_⟩
      dsimp [cFun]; split_ifs with hw
      · change 2 + (e ⟨w.1, hw⟩).val = j.val
        have hw' : (e ⟨w.1, hw⟩).val = j.val - 2 := congrArg Fin.val (e.apply_symm_apply _)
        omega
      · exact (hw w.2).elim
  exact ⟨Coloring.mk cFun hproper, hsurj⟩

private lemma tree_join_leaf_color_bound {A B : Type*} [Finite A] [Fintype B] [Nontrivial A]
    {TA : SimpleGraph A} {TB : SimpleGraph B} (hTA : TA.IsTree) {m r : ℕ}
    {c : A ⊕ B → Fin m} (hc : (TA.join TB).IsRDynamicColoring r c)
    (hr : r ≤ Fintype.card B + 1) :
    r ≤ (Finset.univ.image (fun b : B ↦ c (.inr b))).card + 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨u₀, hu₀⟩ := hTA.exists_vert_degree_one_of_nontrivial
  obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp
    (show (TA.neighborFinset u₀).card = 1 by rw [card_neighborFinset_eq_degree, hu₀])
  have hdeg : r ≤ (TA.join TB).degree (.inl u₀) := by
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨(mem_neighborFinset (TA.join TB) (.inl u₀) _).mpr (join_adj_inl.mpr
         ((mem_neighborFinset TA u₀ u₁).mp (hu₁ ▸ Finset.mem_singleton_self u₁))),
       Finset.image_subset_iff.mpr fun v _ ↦
         (mem_neighborFinset (TA.join TB) (.inl u₀) _).mpr (join_adj_inl_inr u₀ v)⟩ :
      insert (.inl u₁) (Finset.univ.image (Sum.inr : B → A ⊕ B)) ⊆ _)
    rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
      Finset.card_image_of_injective _ (Sum.inr_injective (α := A)), Finset.card_univ] at hle
    omega
  have hsub : ((TA.join TB).neighborFinset (.inl u₀)).image c ⊆
      insert (c (.inl u₁)) (Finset.univ.image (fun b : B ↦ c (.inr b))) :=
    Finset.image_subset_iff.mpr fun z hz ↦ match z with
      | .inl u => by
        have hu : u ∈ TA.neighborFinset u₀ := (mem_neighborFinset TA u₀ u).mpr
          (join_adj_inl.mp ((mem_neighborFinset (TA.join TB) (.inl u₀) _).mp hz))
        rw [hu₁, Finset.mem_singleton] at hu; subst hu; exact Finset.mem_insert_self _ _
      | .inr v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  exact ((le_min le_rfl hdeg).trans (isRDynamicAt_iff_card_image.mp (hc.at (.inl u₀)))).trans
    ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))

/-- Join of nontrivial finite trees: for nontrivial finite trees `T₁` and `T₂` with `|V₁| ≤ |V₂|`
and `4 ≤ r ≤ |V₁| + 1`, we have `χ_r(T₁.join T₂) = 2 * (r - 1)`. -/
theorem thm3 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nontrivial V₁] [Nontrivial V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ ≤ Fintype.card V₂) {r : ℕ} (hr₄ : 4 ≤ r)
    (hr : r ≤ Fintype.card V₁ + 1) :
    condChromaticNumber (T₁.join T₂) r = ((2 * (r - 1) : ℕ) : ℕ∞) := by
  classical
  have hr₀ : 0 < r := by omega
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl (Nontrivial.to_nonempty (α := V₁)).some⟩
  obtain ⟨c₁, hc₁⟩ := exists_surjective_coloring_of_isTree hT₁ (k := r - 1) (by omega) (by omega)
  obtain ⟨c₂, hc₂⟩ := exists_surjective_coloring_of_isTree hT₂ (k := r - 1) (by omega) (by omega)
  let c : V₁ ⊕ V₂ → Fin (2 * (r - 1)) :=
    fun x ↦ finCongr (two_mul (r - 1)).symm (finSumFinEquiv (Sum.map c₁ c₂ x))
  have hc_cond : IsConditionalColoring (T₁.join T₂) r c := by
    rw [isConditionalColoring_iff_card_image]
    refine ⟨by omega, hr₀, (finCongr (two_mul (r - 1)).symm).surjective.comp
        (finSumFinEquiv.surjective.comp (hc₁.sumMap hc₂)),
      fun x y hadj heq ↦ join_sum_map_proper c₁ c₂ hadj
        ((finCongr (two_mul (r - 1)).symm).injective heq), fun x ↦ ?_⟩
    dsimp only [c]; rw [fin_sum_mul_two_card]
    rcases x with u | v
    · obtain ⟨u', hu'⟩ := connected_exists_adj_of_nontrivial hT₁.connected u
      exact (min_le_left _ _).trans <| (by omega : r ≤ (r - 1) + 1).trans
        (card_image_finset_inl_sum_add_one (G₁ := T₁) (G₂ := T₂) c₁ hc₂ hu')
    · obtain ⟨v', hv'⟩ := connected_exists_adj_of_nontrivial hT₂.connected v
      exact (min_le_left _ _).trans <| (by omega : r ≤ (r - 1) + 1).trans
        (card_image_finset_inr_sum_add_one (G₁ := T₁) (G₂ := T₂) c₂ hc₁ hv')
  have hle := (conditionalColorable_iff.mpr ⟨c, hc_cond⟩).condChromaticNumber_le
  have hge : ((2 * (r - 1) : ℕ) : ℕ∞) ≤ condChromaticNumber (T₁.join T₂) r := by
    rw [le_condChromaticNumber_iff hr₀]
    intro m hm hcol
    obtain ⟨c', hc'⟩ := rDynamicColorable_iff.mp hcol
    have hsum := join_lr_card_le hc'.isProperColoring
    have hR := tree_join_leaf_color_bound hT₁ hc' (by omega)
    let eSwap : T₂.join T₁ ≃g T₁.join T₂ := ⟨Equiv.sumComm V₂ V₁, fun {x y} ↦ by
      rcases x with a | a <;> rcases y with b | b <;>
        simp [join_adj_inl, join_adj_inr, join_adj_inl_inr, join_adj_inr_inl]⟩
    have hL := tree_join_leaf_color_bound hT₂ ((Iso.isRDynamicColoring_comp_iff eSwap).mpr hc')
      (by omega)
    change r ≤ (Finset.univ.image (fun u : V₁ ↦ c' (.inl u))).card + 1 at hL
    omega
  exact le_antisymm hle hge

end Theorem3

/-! ### Theorem 3.4: Upper Bound for Box Products of Graphs -/

section Theorem4

/-- Upper bound for Cartesian products: for finite nonempty graphs `G₁` and `G₂` with `0 < r₁`,
`0 < r₂`, `0 < r`, `δ(G₁) ≤ r₁`, `δ(G₂) ≤ r₂`, and `r ≤ δ(G₁) + δ(G₂)`, we have
`χ_r(G₁ □ G₂) ≤ χ_{r₁}(G₁) * χ_{r₂}(G₂)`. -/
theorem thm4 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ r : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : 0 < r)
    (hmin₁ : G₁.minDegree ≤ r₁) (hmin₂ : G₂.minDegree ≤ r₂)
    (hsum : r ≤ G₁.minDegree + G₂.minDegree) :
    condChromaticNumber (G₁ □ G₂) r ≤
      condChromaticNumber G₁ r₁ * condChromaticNumber G₂ r₂ := by
  classical
  have hne₁ : condChromaticNumber G₁ r₁ ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr₁]
    exact rDynamicChromaticNumber_ne_top_of_finite G₁ r₁
  have hne₂ : condChromaticNumber G₂ r₂ ≠ ⊤ := by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber hr₂]
    exact rDynamicChromaticNumber_ne_top_of_finite G₂ r₂
  set g₁ := (condChromaticNumber G₁ r₁).toNat; set g₂ := (condChromaticNumber G₂ r₂).toNat
  obtain ⟨c₁, hc₁⟩ := conditionalColorable_iff.mp (condChromaticNumber_spec (G := G₁) hr₁)
  obtain ⟨c₂, hc₂⟩ := conditionalColorable_iff.mp (condChromaticNumber_spec (G := G₂) hr₂)
  let c : V₁ × V₂ → Fin (g₁ * g₂) := fun p ↦ finProdFinEquiv (c₁ p.1, c₂ p.2)
  have hc_cond : IsConditionalColoring (G₁ □ G₂) r c := by
    rw [isConditionalColoring_iff_card_image]
    refine ⟨Nat.mul_pos hc₁.pos_colors hc₂.pos_colors, hr,
      finProdFinEquiv.surjective.comp (hc₁.surjective.prodMap hc₂.surjective),
      fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hadj heq ↦ ?_, fun ⟨u₁, u₂⟩ ↦ ?_⟩
    · have hpair := Prod.ext_iff.mp (finProdFinEquiv.injective heq)
      exact (boxProd_adj.mp hadj).elim (fun ⟨h, _⟩ ↦ hc₁.isProperColoring h hpair.1)
        (fun ⟨h, _⟩ ↦ hc₂.isProperColoring h hpair.2)
    · let f₁ : Fin g₁ ↪ Fin (g₁ * g₂) := ⟨fun a ↦ finProdFinEquiv (a, c₂ u₂),
        fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1⟩
      let f₂ : Fin g₂ ↪ Fin (g₁ * g₂) := ⟨fun b ↦ finProdFinEquiv (c₁ u₁, b),
        fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
      let L := ((G₁.neighborFinset u₁).image c₁).map f₁
      let R := ((G₂.neighborFinset u₂).image c₂).map f₂
      have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hL hR ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hL
        obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hR
        obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp ha
        exact hc₁.isProperColoring ((mem_neighborFinset G₁ u₁ w).mp hw)
          ((Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1.trans hw_eq.symm)
      have hL_card : G₁.minDegree ≤ L.card := by
        simpa [L, Finset.card_map] using (le_min hmin₁ (G₁.minDegree_le_degree u₁)).trans
          ((isConditionalColoring_iff_card_image.mp hc₁).2.2.2.2 u₁)
      have hR_card : G₂.minDegree ≤ R.card := by
        simpa [R, Finset.card_map] using (le_min hmin₂ (G₂.minDegree_le_degree u₂)).trans
          ((isConditionalColoring_iff_card_image.mp hc₂).2.2.2.2 u₂)
      refine (min_le_left _ _).trans (hsum.trans ((Nat.add_le_add hL_card hR_card).trans ?_))
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · rintro _ hγ; obtain ⟨_, ha, rfl⟩ := Finset.mem_map.mp hγ
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
        refine Finset.mem_image.mpr ⟨(w, u₂), ?_, rfl⟩
        rw [mem_neighborFinset]; exact boxProd_adj_left.mpr ((mem_neighborFinset G₁ u₁ w).mp hw)
      · rintro _ hγ; obtain ⟨_, hb, rfl⟩ := Finset.mem_map.mp hγ
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        refine Finset.mem_image.mpr ⟨(u₁, w), ?_, rfl⟩
        rw [mem_neighborFinset]; exact boxProd_adj_right.mpr ((mem_neighborFinset G₂ u₂ w).mp hw)
  have hle := (conditionalColorable_iff.mpr ⟨c, hc_cond⟩).condChromaticNumber_le
  rwa [Nat.cast_mul, ENat.natCast_toNat hne₁, ENat.natCast_toNat hne₂] at hle

end Theorem4

end Papers.arxiv_1106_3456
