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

public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_1106_3456.Defs

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Unique Conditional Colorability of Graphs and Trees

Formalizes Section 2 of P. Venkata Subba Reddy and K. Viswanathan Iyer, "Conditional and Unique
Coloring of Graphs" (`arXiv:1106.3456v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `prop1`, `cor`: unique `n`-colorability yields `χ_r(G) = n` (`0 < r ≤ n - 1`) and unique
  `(n, n - 1)`-colorability (`2 ≤ n`).
- `inductiveTriangleGraph`, `prop2`: inductive `(3, 2)`-uniquely colorable family on `k + 2`
  vertices (`3 ≤ k`).
- `prop3`: every path `pathGraph n` (`3 ≤ n`) is uniquely `(3, 2)`-colorable.
- `prop4_counterexample_k13`: Case-1 `r = 1` counterexample (`K_{1,3}`) where `k = 2 ≠ 4` yet
  `T` is uniquely `(2, 1)`-colorable.
- `condChromaticNumber_isTree`, `prop4_repaired`: `χ_r(T) = min r Δ(T) + 1` (`1 ≤ r`) and the
  sharp non-uniqueness theorem for non-path finite trees with `2 ≤ r`.

## Source correspondence

- `main.tex:36-46` (`pro1` / Prop. 2.1, `cor`): `prop1`, `cor`.
- `main.tex:48-71` (`pro2`, `pro3`): `inductiveTriangleGraph`, `prop2`, `prop3`.
- `main.tex:73-91` (`pro4` / Prop. 4): `prop4_counterexample_k13`, `condChromaticNumber_isTree`,
  `prop4_repaired`.

## Formalization Notes

- `main.tex:73-91` (`pro4`): requires `2 ≤ r` (assumed in `main.tex:79`); fails at `r = 1` on
  `K_{1,3}` (`prop4_counterexample_k13`).
-/

public section

namespace Papers.arxiv_1106_3456

open SimpleGraph

/-! ### Uniquely Colorable Graphs (`prop1`, `cor`) -/

section UniqueToConditional

variable {V : Type*}

/-- If `G` is uniquely `n`-colorable and `0 < r ≤ n - 1`, then `condChromaticNumber G r = n`. -/
theorem prop1 {G : SimpleGraph V} {n r : ℕ}
    (huniq : IsUniquelyColorable G n) (hr : 0 < r) (hrn : r ≤ n - 1) :
    condChromaticNumber G r = n := by
  classical
  obtain ⟨hn, hchi, hpart⟩ := isUniquelyColorable_iff.mp huniq
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hchi.le
  have hsurj : ∀ c' : G.Coloring (Fin n), Function.Surjective c' :=
    (le_chromaticNumber_iff_forall_surjective).mp hchi.symm.le
  have hall_nb : ∀ (u : V) (j : Fin n), j ≠ c u → ∃ v ∈ G.neighborSet u, c v = j := by
    intro u j hju; by_contra hnone; push Not at hnone
    let c' : G.Coloring (Fin n) := Coloring.mk (Function.update c u j) fun {x y} hxy ↦ by
      by_cases hx : x = u <;> by_cases hy : y = u
      · exact (G.irrefl (hx ▸ hy ▸ hxy)).elim
      · simpa [hx, hy] using fun h ↦ hnone y (hx ▸ hxy) h.symm
      · simpa [hx, hy] using fun h ↦ hnone x (hy ▸ hxy).symm h
      · simpa [hx, hy] using c.valid hxy
    obtain ⟨w, hcw⟩ := hsurj c' (c u); change Function.update c u j w = c u at hcw
    by_cases hwu : w = u
    · rw [hwu, Function.update_self] at hcw; exact hju hcw
    · rw [Function.update_of_ne hwu] at hcw
      have hsame := (sameColorPartition_iff.mp (hpart c c') u w).mp hcw.symm
      change Function.update c u j u = Function.update c u j w at hsame
      rw [Function.update_self, Function.update_of_ne hwu] at hsame; exact hju (hsame.trans hcw)
  have hcond : IsConditionalColoring G r c := isConditionalColoring_iff.mpr
    ⟨hn, hr, hsurj c, isRDynamicColoring_iff.mpr ⟨c.isProperColoring, fun u ↦ by
      rw [isRDynamicAt_iff]
      have hle := Set.encard_mono (show ((Finset.univ.erase (c u) : Finset (Fin n)) :
          Set (Fin n)) ⊆ c '' G.neighborSet u from
        fun j hj ↦ hall_nb u j (Finset.mem_erase.mp (Finset.mem_coe.mp hj)).1)
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (by simp),
        Finset.card_univ, Fintype.card_fin] at hle
      exact (min_le_left _ _).trans ((Nat.cast_le.mpr hrn).trans hle)⟩⟩
  refine le_antisymm
    (ConditionalColorable.condChromaticNumber_le (conditionalColorable_iff.mpr ⟨c, hcond⟩)) ?_
  rw [condChromaticNumber_def]; exact le_iInf₂ fun _ hk ↦ hchi ▸ hk.colorable.chromaticNumber_le

/-- Every uniquely `n`-colorable graph with `2 ≤ n` is uniquely `(n, n - 1)`-colorable. -/
theorem cor {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (huniq : IsUniquelyColorable G n) :
    IsUniquelyConditionalColorable G n (n - 1) := by
  refine isUniquelyConditionalColorable_iff.mpr
    ⟨by omega, by omega, prop1 huniq (by omega) le_rfl, fun c₁ c₂ hc₁ hc₂ ↦
      sameColorPartition_iff.mpr fun u v ↦ by
        simpa only [IsConditionalColoring.coe_toColoring] using sameColorPartition_iff.mp
          ((isUniquelyColorable_iff.mp huniq).2.2 hc₁.toColoring hc₂.toColoring) u v⟩

end UniqueToConditional

/-! ### Recursive Triangle Family (`inductiveTriangleGraph`, `prop2`) -/

section InductiveTriangleGraph

private def addTriangleVertex {n : ℕ} (G : SimpleGraph (Fin (n + 2))) :
    SimpleGraph (Fin (n + 3)) where
  Adj i j := (∃ (hi : i.val < n + 2) (hj : j.val < n + 2), G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩) ∨
    (i = Fin.last (n + 2) ∧ (j.val = 0 ∨ j.val = 1)) ∨
    (j = Fin.last (n + 2) ∧ (i.val = 0 ∨ i.val = 1))
  symm.symm := by
    rintro i j (⟨hi, hj, h⟩ | ⟨hi, hj⟩ | ⟨hj, hi⟩)
    exacts [Or.inl ⟨hj, hi, h.symm⟩, Or.inr (Or.inr ⟨hi, hj⟩), Or.inr (Or.inl ⟨hj, hi⟩)]
  loopless.irrefl := by
    rintro i (⟨_, _, h⟩ | ⟨hi, h0⟩ | ⟨hi, h0⟩)
    exacts [G.irrefl h, by rw [hi, Fin.val_last] at h0; omega,
      by rw [hi, Fin.val_last] at h0; omega]

/-- Recursive family of uniquely `(3, 2)`-colorable graphs on `Fin (k + 2)`: starts from
`cycleGraph 3` at `k = 1` and adjoins `Fin.last (k + 2)` adjacent to `0` and `1` at each step. -/
def inductiveTriangleGraph : (k : ℕ) → SimpleGraph (Fin (k + 2))
  | 0 => pathGraph 2
  | 1 => cycleGraph 3
  | k + 2 => addTriangleVertex (inductiveTriangleGraph (k + 1))

/-- The base graph `inductiveTriangleGraph 1` equals `cycleGraph 3`. -/
theorem inductiveTriangleGraph_one_eq : inductiveTriangleGraph 1 = cycleGraph 3 := by
  rw [inductiveTriangleGraph]

/-- Adjacency on prior vertices embeds into `inductiveTriangleGraph (k + 2)` via `Fin.castSucc`. -/
theorem inductiveTriangleGraph_succ_adj_castSucc {k : ℕ} {i j : Fin (k + 3)} :
    (inductiveTriangleGraph (k + 2)).Adj i.castSucc j.castSucc ↔
      (inductiveTriangleGraph (k + 1)).Adj i j := by
  change (addTriangleVertex (inductiveTriangleGraph (k + 1))).Adj i.castSucc j.castSucc ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨i.isLt, j.isLt, h⟩⟩
  rcases h with ⟨_, _, h⟩ | ⟨hi, _⟩ | ⟨hj, _⟩
  · exact h
  · have := congrArg Fin.val hi; simp at this; omega
  · have := congrArg Fin.val hj; simp at this; omega

/-- The newly added vertex `Fin.last (k + 3)` is adjacent only to `0` and `1`. -/
theorem inductiveTriangleGraph_succ_adj_last {k : ℕ} {j : Fin (k + 4)} :
    (inductiveTriangleGraph (k + 2)).Adj (Fin.last (k + 3)) j ↔ j = 0 ∨ j = 1 := by
  change (addTriangleVertex (inductiveTriangleGraph (k + 1))).Adj (Fin.last (k + 3)) j ↔ _
  refine ⟨?_, ?_⟩
  · rintro (⟨hi, _, _⟩ | ⟨_, h0 | h1⟩ | ⟨_, hi⟩)
    exacts [by simp at hi, Or.inl (Fin.ext h0), Or.inr (Fin.ext h1), by simp at hi]
  · rintro (rfl | rfl)
    exacts [Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inr (Or.inl ⟨rfl, Or.inr (by simp)⟩)]

private def idx3 {n : ℕ} (i : Fin (n + 2)) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else 2

private lemma inductiveTriangleGraph_adj_iff {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 2)} :
    (inductiveTriangleGraph k).Adj i j ↔ i ≠ j ∧ (i.val < 2 ∨ j.val < 2) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [inductiveTriangleGraph_one_eq, cycleGraph_three_eq_top]; fin_cases i <;>
        fin_cases j <;> decide
    | succ m =>
      by_cases hi : i = Fin.last (m + 3) <;> by_cases hj : j = Fin.last (m + 3)
      · subst hi hj; simp
      · subst hi; rw [inductiveTriangleGraph_succ_adj_last]; have := Fin.val_lt_last hj
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_last, ne_eq]
        exact ⟨by omega, by omega⟩
      · subst hj; rw [adj_comm, inductiveTriangleGraph_succ_adj_last]
        have := Fin.val_lt_last hi
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_last, ne_eq]
        exact ⟨by omega, by omega⟩
      · have hi' : (⟨i.val, Fin.val_lt_last hi⟩ : Fin (m + 3)).castSucc = i := Fin.ext rfl
        have hj' : (⟨j.val, Fin.val_lt_last hj⟩ : Fin (m + 3)).castSucc = j := Fin.ext rfl
        rw [← hi', ← hj', inductiveTriangleGraph_succ_adj_castSucc]
        simpa [Fin.ext_iff] using
          ih (by omega) (i := ⟨i.val, Fin.val_lt_last hi⟩) (j := ⟨j.val, Fin.val_lt_last hj⟩)

/-- For every `1 ≤ k`, `inductiveTriangleGraph k` is connected. -/
theorem inductiveTriangleGraph_connected {k : ℕ} (hk : 1 ≤ k) :
    (inductiveTriangleGraph k).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 (x : Fin (k + 2)) : (inductiveTriangleGraph k).Reachable x 0 := by
    by_cases hx : x = 0
    · subst hx; rfl
    · exact ((inductiveTriangleGraph_adj_iff hk).mpr ⟨hx, Or.inr (by simp)⟩).reachable
  exact (h0 u).trans (h0 v).symm

/-- Every graph `inductiveTriangleGraph k` (`1 ≤ k`) is uniquely `(3, 2)`-colorable. -/
theorem inductiveTriangleGraph_isUniquelyConditionalColorable {k : ℕ} (hk : 1 ≤ k) :
    IsUniquelyConditionalColorable (inductiveTriangleGraph k) 3 2 := by
  have hadj (a b : Fin (k + 2)) (hne : a ≠ b) (h : a.val < 2 ∨ b.val < 2) :
      (inductiveTriangleGraph k).Adj a b := (inductiveTriangleGraph_adj_iff hk).mpr ⟨hne, h⟩
  have h01 := hadj 0 1 (by simp) (Or.inl (by simp))
  have h02 := hadj 0 ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (Or.inl (by simp))
  have h12 := hadj 1 ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (Or.inl (by simp))
  have htri {m : ℕ} {c : Fin (k + 2) → Fin m}
      (hc : (inductiveTriangleGraph k).IsProperColoring c) {a b : Fin 3}
      (h : c ⟨a.val, by omega⟩ = c ⟨b.val, by omega⟩) : a = b := by
    fin_cases a <;> fin_cases b <;> dsimp only at h <;> first
      | rfl | exact absurd h (hc h01) | exact absurd h.symm (hc h01)
      | exact absurd h (hc h02) | exact absurd h.symm (hc h02)
      | exact absurd h (hc h12) | exact absurd h.symm (hc h12)
  have hadj0 {v : Fin (k + 2)} (h : v.val ≠ 0) :=
    hadj v 0 (fun e ↦ h (by simp [e])) (Or.inr (by simp))
  have hadj1 {v : Fin (k + 2)} (h : v.val ≠ 1) :=
    hadj v 1 (fun e ↦ h (by simp [e])) (Or.inr (by simp))
  have hc0 : IsConditionalColoring (inductiveTriangleGraph k) 2 (idx3 (n := k)) :=
    isConditionalColoring_iff.mpr ⟨by decide, by decide, fun b ↦ by
      fin_cases b; exacts [⟨0, by simp [idx3]⟩, ⟨1, by simp [idx3]⟩,
        ⟨⟨2, by omega⟩, by simp [idx3]⟩],
      isRDynamicColoring_iff.mpr ⟨fun {u v} huv ↦ by
        obtain ⟨hne, _⟩ := (inductiveTriangleGraph_adj_iff hk).mp huv
        have hne' : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
        simp only [idx3]; split_ifs <;> omega, fun v ↦ by
        rw [isRDynamicAt_iff]
        have hp {v : Fin (k + 2)} (u₁ u₂ : Fin (k + 2)) (h1 : (inductiveTriangleGraph k).Adj v u₁)
            (h2 : (inductiveTriangleGraph k).Adj v u₂) (hne : idx3 u₁ ≠ idx3 u₂) :
            min (2 : ℕ∞) ((inductiveTriangleGraph k).neighborSet v).encard ≤
              (idx3 '' (inductiveTriangleGraph k).neighborSet v).encard :=
          (min_le_left _ _).trans ((Set.encard_pair hne).symm.trans_le (Set.encard_mono
            (by rintro x (rfl | rfl); exacts [⟨u₁, h1, rfl⟩, ⟨u₂, h2, rfl⟩])))
        by_cases hv0 : v.val = 0
        · obtain rfl : v = 0 := Fin.ext hv0; exact hp 1 ⟨2, by omega⟩ h01 h02 (by simp [idx3])
        · by_cases hv1 : v.val = 1
          · obtain rfl : v = 1 := Fin.ext hv1
            exact hp 0 ⟨2, by omega⟩ h01.symm h12 (by simp [idx3])
          · exact hp 0 1 (hadj0 hv0) (hadj1 hv1) (by simp [idx3])⟩⟩
  refine isUniquelyConditionalColorable_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
  · refine le_antisymm (conditionalColorable_iff.mpr ⟨_, hc0⟩ |>.condChromaticNumber_le) ?_
    change ((3 : ℕ) : ℕ∞) ≤ condChromaticNumber (inductiveTriangleGraph k) 2
    rw [le_condChromaticNumber_iff (by decide)]
    intro m hm hcol; obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
    have hle := Fintype.card_le_of_injective (fun x : Fin 3 ↦ c ⟨x.val, by omega⟩)
      fun _ _ h ↦ htri hc.isProperColoring h
    simp at hle; omega
  · intro c₁ c₂ hc₁ hc₂
    have hclass {c : Fin (k + 2) → Fin 3} (hc : (inductiveTriangleGraph k).IsProperColoring c)
        (x y : Fin (k + 2)) : c x = c y ↔ idx3 x = idx3 y := by
      let f : Fin 3 → Fin 3 := fun a ↦ c ⟨a.val, by omega⟩
      have hcf (z : Fin (k + 2)) : c z = f (idx3 z) := by
        by_cases h0 : z.val = 0
        · rw [show z = 0 from Fin.ext h0]; simp [f, idx3]
        · by_cases h1 : z.val = 1
          · rw [show z = 1 from Fin.ext h1]; simp [f, idx3]
          · rw [show idx3 z = 2 by simp [idx3, h0, h1]]
            have hz0 := hc (hadj0 h0); have hz1 := hc (hadj1 h1)
            have h01' := hc h01; have h02' := hc h02; have h12' := hc h12
            have := (c z).isLt; have := (c 0).isLt; have := (c 1).isLt
            have := (c ⟨2, by omega⟩).isLt; change c z = c ⟨2, by omega⟩
            simp only [ne_eq, Fin.ext_iff] at hz0 hz1 h01' h02' h12' ⊢; omega
      rw [hcf x, hcf y, Function.Injective.eq_iff (f := f) fun _ _ h ↦ htri hc h]
    exact sameColorPartition_iff.mpr fun u v ↦ by
      rw [hclass hc₁.isProperColoring u v, hclass hc₂.isProperColoring u v]

/-- For `3 ≤ k`, there exists a connected uniquely `(3, 2)`-colorable graph on `k + 2`
vertices. -/
theorem prop2 (k : ℕ) (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (k + 2)), G.Connected ∧ IsUniquelyConditionalColorable G 3 2 :=
  ⟨inductiveTriangleGraph k, inductiveTriangleGraph_connected (by omega),
    inductiveTriangleGraph_isUniquelyConditionalColorable (by omega)⟩

end InductiveTriangleGraph

/-! ### Unique `(3, 2)`-Colorability of Paths (`prop3`) -/

section PathGraphUnique

private lemma pathGraph_degree_interior {n i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    (pathGraph n).neighborFinset ⟨i, by omega⟩ = {⟨i - 1, by omega⟩, ⟨i + 1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]; omega

/-- Every path graph `pathGraph n` with `3 ≤ n` is uniquely `(3, 2)`-colorable. -/
theorem prop3 {n : ℕ} (hn : 3 ≤ n) :
    IsUniquelyConditionalColorable (pathGraph n) 3 2 := by
  let c₀ : Fin n → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have hleaf (v w : Fin n) (hw : w ∈ (pathGraph n).neighborFinset v)
      (hu : ∀ z, (pathGraph n).Adj v z → z = w) :
      min 2 ((pathGraph n).degree v) ≤ ((pathGraph n).neighborFinset v |>.image c₀).card :=
    (min_le_right 2 _).trans <| (Finset.card_le_card (t := {w}) fun z hz ↦
      Finset.mem_singleton.mpr (hu z ((mem_neighborFinset _ v z).mp hz))).trans <|
        by simpa using Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem c₀ hw⟩
  have hc₀ : IsConditionalColoring (pathGraph n) 2 c₀ := isConditionalColoring_iff.mpr
    ⟨by decide, by decide, fun b ↦ by
      fin_cases b; exacts [⟨⟨0, by omega⟩, by simp [c₀]⟩,
        ⟨⟨1, by omega⟩, by simp [c₀]⟩, ⟨⟨2, by omega⟩, by simp [c₀]⟩],
      isRDynamicColoring_iff_card_image.mpr ⟨fun u v huv ↦ by
        rw [pathGraph_adj] at huv; simp only [c₀, ne_eq, Fin.ext_iff]; omega, fun v ↦ by
        by_cases hv0 : v.val = 0
        · exact hleaf v ⟨1, by omega⟩ ((mem_neighborFinset _ v _).mpr <| by
            rw [pathGraph_adj]; dsimp; omega)
            (fun z hz ↦ by rw [pathGraph_adj] at hz; ext; dsimp only; omega)
        · by_cases hvn : v.val + 1 = n
          · exact hleaf v ⟨v.val - 1, by omega⟩ ((mem_neighborFinset _ v _).mpr <| by
              rw [pathGraph_adj]; dsimp; omega)
              (fun z hz ↦ by rw [pathGraph_adj] at hz; ext; dsimp only; omega)
          · have hnb : (pathGraph n).neighborFinset v =
                {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
              simpa using pathGraph_degree_interior (n := n) (i := v.val) (by omega) (by omega)
            rw [hnb, Finset.image_insert, Finset.image_singleton,
              Finset.card_pair (by simp only [c₀, ne_eq, Fin.ext_iff]; omega)]
            exact min_le_left 2 _⟩⟩
  have hchi : condChromaticNumber (pathGraph n) 2 = 3 := by
    refine le_antisymm
      (ConditionalColorable.condChromaticNumber_le (conditionalColorable_iff.mpr ⟨c₀, hc₀⟩)) ?_
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [condChromaticNumber_eq_rDynamicChromaticNumber (by decide)]
    have hdeg1 : (pathGraph n).degree ⟨1, by omega⟩ = 2 := by
      rw [degree, pathGraph_degree_interior (by decide) (by omega),
        Finset.card_pair (by simp [Fin.ext_iff])]
    simpa [hdeg1] using
      min_add_one_le_rDynamicChromaticNumber_of_degree (G := pathGraph n) (v := ⟨1, by omega⟩) 2
  refine isUniquelyConditionalColorable_iff.mpr ⟨by decide, by decide, hchi, fun c₁ c₂ h1 h2 ↦ ?_⟩
  have hcol_iff (c : Fin n → Fin 3) (hc : IsConditionalColoring (pathGraph n) 2 c) :
      ∀ u v : Fin n, c u = c v ↔ u.val % 3 = v.val % 3 := by
    have hc_rd := (isConditionalColoring_iff_card_image.mp hc).2.2.2
    have hadj (i) (hi : i + 1 < n) : c ⟨i, by omega⟩ ≠ c ⟨i + 1, hi⟩ :=
      hc_rd.1 (by rw [pathGraph_adj]; left; rfl)
    have hdist2 (i) (hi : i + 2 < n) : c ⟨i, by omega⟩ ≠ c ⟨i + 2, hi⟩ := fun heq ↦ by
      have hdyn := hc_rd.2 ⟨i + 1, by omega⟩
      have hnb := pathGraph_degree_interior (n := n) (i := i + 1) (by omega) hi
      rw [degree, hnb, Finset.card_pair (by simp [Fin.ext_iff]; omega), min_self,
        Finset.image_insert, Finset.image_singleton] at hdyn
      have h1 : c ⟨i + 1 - 1, by omega⟩ = c ⟨i + 1 + 1, by omega⟩ := by simpa using heq
      rw [h1, Finset.insert_eq_self.mpr (by simp), Finset.card_singleton] at hdyn; omega
    have hstep (i) (hi : i + 3 < n) : c ⟨i + 3, hi⟩ = c ⟨i, by omega⟩ := by
      have h01 : c ⟨i, by omega⟩ ≠ c ⟨i + 1, by omega⟩ := hadj i (by omega)
      have h12 : c ⟨i + 1, by omega⟩ ≠ c ⟨i + 2, by omega⟩ := hadj (i + 1) (by omega)
      have h23 : c ⟨i + 2, by omega⟩ ≠ c ⟨i + 3, hi⟩ := hadj (i + 2) hi
      have h02 : c ⟨i, by omega⟩ ≠ c ⟨i + 2, by omega⟩ := hdist2 i (by omega)
      have h13 : c ⟨i + 1, by omega⟩ ≠ c ⟨i + 3, hi⟩ := hdist2 (i + 1) hi
      simp only [ne_eq, Fin.ext_iff] at h01 h12 h23 h02 h13 ⊢; omega
    have hreduce (j : ℕ) (hj : j < n) : c ⟨j, hj⟩ = c ⟨j % 3, by omega⟩ := by
      induction j using Nat.strong_induction_on with | ind j ih =>
      by_cases hj3 : j < 3
      · simp [Nat.mod_eq_of_lt hj3]
      · rw [show (⟨j, hj⟩ : Fin n) = ⟨(j - 3) + 3, by omega⟩ from Fin.ext (by dsimp; omega),
          hstep (j - 3) (by omega), ih (j - 3) (by omega) (by omega)]
        simp [show (j - 3) % 3 = j % 3 by omega]
    have hinj3 (a b : Fin 3) (hab : c ⟨a.val, by omega⟩ = c ⟨b.val, by omega⟩) : a = b := by
      have := hadj 0 (by omega); have := hadj 1 (by omega); have := hdist2 0 (by omega)
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
    intro u v; rw [hreduce u.val u.isLt, hreduce v.val v.isLt]
    exact ⟨fun h ↦ congrArg Fin.val (hinj3 ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ h), fun h ↦ by simp [h]⟩
  exact sameColorPartition_iff.mpr fun u v ↦ by rw [hcol_iff c₁ h1 u v, hcol_iff c₂ h2 u v]

end PathGraphUnique

/-! ### `r = 1` Counterexample `K_{1,3}` to Proposition 4 -/

section CounterexampleK13

/-- At `r = 1`, `completeKaryTree 3 4` (`K_{1,3}`) is a finite tree not isomorphic to
`pathGraph 4` with `χ_1(K_{1,3}) = 2 ≠ 4`, yet it is uniquely `(2, 1)`-colorable. -/
theorem prop4_counterexample_k13 :
    (completeKaryTree 3 4).IsTree ∧ IsEmpty (completeKaryTree 3 4 ≃g pathGraph 4) ∧
      condChromaticNumber (completeKaryTree 3 4) 1 = 2 ∧ (2 : ℕ) ≠ Fintype.card (Fin 4) ∧
      IsUniquelyConditionalColorable (completeKaryTree 3 4) 2 1 := by
  let T := completeKaryTree 3 4
  have hnotPath : IsEmpty (T ≃g pathGraph 4) := ⟨fun e ↦ by
    have hle := (by decide : ∀ x : Fin 4, (pathGraph 4).degree x ≤ 2) (e 0)
    rw [e.degree_eq 0, (by decide : T.degree 0 = 3)] at hle; omega⟩
  have hc₀ : IsConditionalColoring T 1 (fun i : Fin 4 ↦ if i = 0 then (0 : Fin 2) else 1) :=
    isConditionalColoring_iff.mpr ⟨by decide, by decide, fun b ↦ by
      fin_cases b; exacts [⟨0, by decide⟩, ⟨1, by decide⟩],
      isRDynamicColoring_one_iff.mpr fun {u v} h ↦ by
        fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  have hchi : condChromaticNumber T 1 = 2 := by
    refine le_antisymm
      (ConditionalColorable.condChromaticNumber_le (conditionalColorable_iff.mpr ⟨_, hc₀⟩)) ?_
    have : Nonempty (Fin 4) := ⟨0⟩
    rw [condChromaticNumber_eq_rDynamicChromaticNumber (by decide)]
    have hle := min_add_one_le_rDynamicChromaticNumber_of_degree (G := T) (v := (0 : Fin 4)) 1
    rwa [(by decide : T.degree 0 = 3)] at hle
  refine ⟨isTree_completeKaryTree (by decide) (by decide), hnotPath, hchi, by simp,
    isUniquelyConditionalColorable_iff.mpr ⟨by decide, by decide, hchi, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩⟩
  have hpart (c : Fin 4 → Fin 2) (hc : IsConditionalColoring T 1 c) (u v : Fin 4) :
      c u = c v ↔ (u = 0 ↔ v = 0) := by
    have hnz (i : Fin 4) (hi : i ≠ 0) : c i ≠ c 0 :=
      (hc.isProperColoring (by fin_cases i <;> first | exact absurd rfl hi | decide)).symm
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · simp [hu, hv]
    · simp [hu, hv, (hnz v hv).symm]
    · simp [hu, hv, hnz u hu]
    · have hnu := hnz u hu; have hnv := hnz v hv; have := (c u).isLt
      have := (c v).isLt; have := (c 0).isLt; simp only [ne_eq, Fin.ext_iff] at hnu hnv
      exact iff_of_true (Fin.ext (by omega)) (by simp [hu, hv])
  exact sameColorPartition_iff.mpr fun u v ↦ by rw [hpart c₁ hc₁ u v, hpart c₂ hc₂ u v]

end CounterexampleK13

/-! ### Conditional Chromatic Number of Trees and Repaired Proposition 4 -/

section RepairedTreeProposition

private lemma tree_neighborFinset_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (o : V) :
    T.neighborFinset o = hT.childrenFinset o o := by
  classical
  ext w; rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd rfl h'.ne_root, Or.inl⟩

private lemma tree_neighborFinset_ne_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    T.neighborFinset u = insert (hT.treeParent o u) (hT.childrenFinset o u) := by
  ext w; rw [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff,
    hT.adj_iff_isChild_or_isChild (o := o)]
  refine ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl ((hT.treeParent_eq_iff hu).mpr h').symm,
    fun h ↦ h.elim (fun h' ↦ h' ▸ Or.inr (hT.isChild_treeParent hu)) Or.inl⟩

private lemma tree_degree_ne_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {o u : V} (hu : u ≠ o) :
    T.degree u = (hT.childrenFinset o u).card + 1 := by
  classical
  rw [degree, tree_neighborFinset_ne_root hT hu, Finset.card_insert_of_notMem fun hc ↦ by
    rw [IsTree.mem_childrenFinset_iff] at hc
    have := hc.vertexLength_eq; have := hT.vertexLength_treeParent_add_one hu; omega]

private lemma vertexLength_lt_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o v : V) : T.vertexLength o v < Fintype.card V := by
  classical
  rw [vertexLength_def, ← hT.uniquePath_length_eq_dist o v]
  have hlen : (hT.uniquePath o v).support.length ≤ Fintype.card V :=
    (List.toFinset_card_of_nodup (hT.uniquePath_isPath o v).support_nodup).symm ▸
      Finset.card_le_univ _
  rw [Walk.length_support] at hlen; omega

private lemma exists_map_finset_card {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (hB : 0 < B.card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ min B.card A.card ≤ (A.image f).card := by
  classical
  let eA := A.equivFin; let eB := B.equivFin
  let f : α → β := fun a ↦ if ha : a ∈ A then
    (eB.symm ⟨min (eA ⟨a, ha⟩).val (B.card - 1), by omega⟩).1 else (eB.symm ⟨0, hB⟩).1
  have hfa (a) (ha : a ∈ A) :
      f a = (eB.symm ⟨min (eA ⟨a, ha⟩).val (B.card - 1), by omega⟩).1 := by
    dsimp only [f]; split_ifs; rfl
  refine ⟨f, fun a ha ↦ by rw [hfa a ha]; exact (eB.symm _).2, ?_⟩
  by_cases hle : A.card ≤ B.card
  · refine (min_le_right _ _).trans_eq <|
      (Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ ?_).symm
    rw [hfa a₁ ha₁, hfa a₂ ha₂] at heq
    have h' : min (eA ⟨a₁, ha₁⟩).val (B.card - 1) = min (eA ⟨a₂, ha₂⟩).val (B.card - 1) :=
      congrArg Fin.val (eB.symm.injective (Subtype.ext heq))
    have := (eA ⟨a₁, ha₁⟩).isLt; have := (eA ⟨a₂, ha₂⟩).isLt
    have he : eA ⟨a₁, ha₁⟩ = eA ⟨a₂, ha₂⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (eA.injective he)
  · refine (min_le_left _ _).trans (Finset.card_le_card fun b hb ↦ ?_)
    have hlt := (eB ⟨b, hb⟩).isLt; let a := eA.symm ⟨(eB ⟨b, hb⟩).val, by omega⟩
    have heqa : (eA a).val = (eB ⟨b, hb⟩).val := by simp [a]
    have hidx : (⟨min (eA a).val (B.card - 1), by omega⟩ : Fin B.card) = eB ⟨b, hb⟩ :=
      Fin.ext (by dsimp only; omega)
    exact Finset.mem_image.mpr ⟨a.1, a.2, by
      rw [hfa a.1 a.2]; exact (congrArg (fun x ↦ (eB.symm x).1) hidx).trans (by simp)⟩

private lemma exists_rDynamicColoring_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (o : V) {r : ℕ} (hr : 2 ≤ r)
    (hM : 1 ≤ min r T.maxDegree) :
    ∃ c : V → Fin (min r T.maxDegree + 1), T.IsRDynamicColoring r c := by
  classical
  let forb (c : V → Fin (min r T.maxDegree + 1)) (u : V) : Finset (Fin (min r T.maxDegree + 1)) :=
    if u = o then {c o} else {c u, c (hT.treeParent o u)}
  have hinv : ∀ k : ℕ, ∃ c : V → Fin (min r T.maxDegree + 1),
      (∀ v, 0 < T.vertexLength o v → T.vertexLength o v ≤ k → c v ≠ c (hT.treeParent o v)) ∧
      (∀ v, T.vertexLength o v < k → T.IsRDynamicAt r c v) := by
    intro k; induction k with
    | zero => exact ⟨fun _ ↦ 0, fun _ h1 h2 ↦ by omega, fun _ h ↦ by omega⟩
    | succ k ih =>
      obtain ⟨c, ihp, ihd⟩ := ih
      have hstep (u : V) : ∃ f : V → Fin (min r T.maxDegree + 1),
          (∀ w ∈ hT.childrenFinset o u, f w ∈ (forb c u)ᶜ) ∧
          min ((forb c u)ᶜ).card (hT.childrenFinset o u).card ≤
            ((hT.childrenFinset o u).image f).card := by
        by_cases hne : (hT.childrenFinset o u).Nonempty
        · refine exists_map_finset_card (hT.childrenFinset o u) (forb c u)ᶜ ?_
          rw [Finset.card_compl, Fintype.card_fin]
          by_cases huo : u = o
          · have : (forb c u).card ≤ 1 := by simp [forb, huo]
            omega
          · obtain ⟨w, hw⟩ := hne
            have h2 : 2 ≤ T.degree u := by
              rw [tree_degree_ne_root hT huo]
              exact Nat.succ_le_succ (Finset.card_pos.mpr ⟨w, hw⟩)
            have := le_min hr (h2.trans (T.degree_le_maxDegree u))
            have hfc : (forb c u).card ≤ 2 := by
              simp only [forb, huo, ↓reduceIte]; exact (Finset.card_insert_le _ _).trans (by simp)
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨fun _ ↦ 0, fun w hw ↦ by simp [hne] at hw, by simp [hne]⟩
      choose g hg_mem hg_card using hstep
      let c' : V → Fin (min r T.maxDegree + 1) :=
        fun v ↦ if T.vertexLength o v = k + 1 then g (hT.treeParent o v) v else c v
      have hc'_le (v) (hv : T.vertexLength o v ≤ k) : c' v = c v := by
        simp [c', show T.vertexLength o v ≠ k + 1 by omega]
      have hc'_eq (v) (hv : T.vertexLength o v = k + 1) : c' v = g (hT.treeParent o v) v := by
        simp [c', hv]
      refine ⟨c', fun v hvpos hvle ↦ ?_, fun u huk ↦ ?_⟩
      · have hvne : v ≠ o := by rintro rfl; simp at hvpos
        have := hT.vertexLength_treeParent_add_one hvne
        rw [hc'_le (hT.treeParent o v) (by omega)]
        by_cases hvk : T.vertexLength o v = k + 1
        · rw [hc'_eq v hvk]; intro heq
          refine Finset.mem_compl.mp (hg_mem (hT.treeParent o v) v
            ((IsTree.mem_childrenFinset_iff hT).mpr (hT.isChild_treeParent hvne))) ?_
          rw [heq]; by_cases huo : hT.treeParent o v = o <;> simp [forb, huo]
        · rw [hc'_le v (by omega)]; exact ihp v hvpos (by omega)
      · by_cases huk' : T.vertexLength o u < k
        · have hsame : c' '' T.neighborSet u = c '' T.neighborSet u := Set.image_congr fun w hw ↦
            hc'_le w (by rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hw with h | h <;>
              have := h.vertexLength_eq <;> omega)
          have hdyn := ihd u huk'; rwa [isRDynamicAt_iff, hsame, ← isRDynamicAt_iff]
        · have hu_eq : T.vertexLength o u = k := by omega
          rw [isRDynamicAt_iff_card_image]
          have himg_eq : (hT.childrenFinset o u).image c' = (hT.childrenFinset o u).image (g u) :=
            Finset.image_congr fun w hw ↦ by
              have hch := (IsTree.mem_childrenFinset_iff hT).mp hw
              rw [hc'_eq w (by rw [hch.vertexLength_eq, hu_eq]),
                hT.isAncestor_treeParent_of_isChild hch]
          by_cases huo : u = o
          · have hnb : T.neighborFinset u = hT.childrenFinset o u := by
              rw [huo, tree_neighborFinset_root]
            have hfc : ((forb c u)ᶜ).card = min r T.maxDegree := by
              rw [Finset.card_compl, Fintype.card_fin]; simp [forb, huo]
            have hcard := hg_card u
            rw [← himg_eq, hfc, ← hnb, ← degree, min_assoc,
              min_eq_right (T.degree_le_maxDegree u)] at hcard; exact hcard
          · have := hT.vertexLength_treeParent_add_one huo
            have hcu := ihp u (hT.vertexLength_pos_of_ne huo) (by omega)
            have hfc : ((forb c u)ᶜ).card = min r T.maxDegree - 1 := by
              rw [Finset.card_compl, Fintype.card_fin]
              simp only [forb, huo, ↓reduceIte, Finset.card_pair hcu]; omega
            have hcp : c' (hT.treeParent o u) ∉ (hT.childrenFinset o u).image c' := fun h ↦ by
              rw [himg_eq, Finset.mem_image] at h; obtain ⟨w, hw, heq⟩ := h
              refine Finset.mem_compl.mp (hg_mem u w hw) ?_
              rw [heq, hc'_le (hT.treeParent o u) (by omega)]; simp [forb, huo]
            rw [tree_neighborFinset_ne_root hT huo, Finset.image_insert,
              Finset.card_insert_of_notMem hcp, himg_eq]
            have := tree_degree_ne_root hT huo; have := T.degree_le_maxDegree u
            have hcard := hg_card u; rw [hfc] at hcard; omega
  obtain ⟨c, hpropN, hdynN⟩ := hinv (Fintype.card V)
  refine ⟨c, isRDynamicColoring_iff.mpr
    ⟨fun u v huv ↦ ?_, fun v ↦ hdynN v (vertexLength_lt_card hT o v)⟩⟩
  have := vertexLength_lt_card hT o u; have := vertexLength_lt_card hT o v
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp huv with h | h <;> have := h.vertexLength_eq
  · exact (hT.isAncestor_treeParent_of_isChild h ▸ hpropN v (by omega) (by omega)).symm
  · exact hT.isAncestor_treeParent_of_isChild h ▸ hpropN u (by omega) (by omega)

/-- For every finite tree `T` and `1 ≤ r`, `condChromaticNumber T r = min r T.maxDegree + 1`. -/
theorem condChromaticNumber_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {r : ℕ} (hr : 1 ≤ r) :
    condChromaticNumber T r = ((min r T.maxDegree + 1 : ℕ) : ℕ∞) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  refine le_antisymm ?_ <| by
    rw [condChromaticNumber_eq_rDynamicChromaticNumber (by omega)]
    exact min_maxDegree_add_one_le_rDynamicChromaticNumber T r
  rw [condChromaticNumber_le_iff_rDynamic (by omega), rDynamicColorable_iff]
  by_cases hdeg0 : T.maxDegree = 0
  · have hno : ∀ u v : V, ¬ T.Adj u v := fun u v h ↦ by
      simp [T.maxDegree_eq_zero_iff.mp hdeg0] at h
    refine ⟨fun _ ↦ 0, isRDynamicColoring_iff.mpr ⟨fun u v h ↦ absurd h (hno u v), fun v ↦ ?_⟩⟩
    have hdegv : T.degree v = 0 := by have := T.degree_le_maxDegree v; omega
    rw [isRDynamicAt_iff_card_image, hdegv, min_zero]; exact Nat.zero_le _
  · have hdeg1 : 1 ≤ T.maxDegree := Nat.pos_of_ne_zero hdeg0
    by_cases hr1 : r = 1
    · subst hr1; have hmin : min 1 T.maxDegree + 1 = 2 := by omega
      obtain ⟨col⟩ := hT.colorable_two
      exact ⟨Fin.cast hmin.symm ∘ col,
        isRDynamicColoring_one_iff.mpr fun _ _ h heq ↦ col.valid h (Fin.cast_injective _ heq)⟩
    · exact exists_rDynamicColoring_isTree hT (Classical.arbitrary V) (by omega) (le_min hr hdeg1)

private lemma sector_boundary_child_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root w₀ x y : V} (hw₀ : hT.IsChild root root w₀) (hx : hT.IsAncestor root w₀ x)
    (hy : ¬ hT.IsAncestor root w₀ y) (hxy : T.Adj x y) : x = w₀ ∧ y = root := by
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hxy with hch | hpar
  · exact absurd (hT.isAncestor_trans hx hch.isAncestor) hy
  · have hxne : x ≠ root := fun h ↦ by subst h; exact hw₀.ne.symm (hT.isAncestor_root_iff.mp hx)
    have hy_par := ((hT.treeParent_eq_iff hxne).mpr hpar).symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxne).mp hx with rfl | hanc
    exacts [⟨rfl, hy_par.trans (hT.isAncestor_treeParent_of_isChild hw₀)⟩,
      absurd (hy_par ▸ hanc) hy]

private lemma strict_sector_boundary_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {root v₀ x y : V} (hx_anc : hT.IsAncestor root v₀ x) (hx_ne : x ≠ v₀)
    (hy_not : ¬ (hT.IsAncestor root v₀ y ∧ y ≠ v₀)) (hxy : T.Adj x y) : y = v₀ := by
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hxy with hch | hpar
  · exact absurd ⟨hT.isAncestor_trans hx_anc hch.isAncestor, fun h ↦ by
      subst h; have := hT.vertexLength_le_of_isAncestor hx_anc
      have := hch.vertexLength_eq; omega⟩ hy_not
  · have hx_root : x ≠ root := fun h ↦ by
      subst h; exact hx_ne (hT.isAncestor_root_iff.mp hx_anc).symm
    have hy_par := ((hT.treeParent_eq_iff hx_root).mpr hpar).symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hx_root).mp hx_anc with hxv | hanc
    exacts [absurd hxv.symm hx_ne, by_contra fun hyn ↦ hy_not ⟨hy_par ▸ hanc, hyn⟩]

private lemma isProper_sector_swap {V : Type*} {T : SimpleGraph V} {k : ℕ}
    {c₁ : V → Fin k} (hc₁ : T.IsProperColoring c₁) (S : V → Prop) [DecidablePred S]
    (σ : Equiv.Perm (Fin k)) (hbdry : ∀ x y, T.Adj x y → S x → ¬ S y → σ (c₁ x) ≠ c₁ y) :
    T.IsProperColoring (fun v ↦ if S v then σ (c₁ v) else c₁ v) := fun x y hxy ↦ by
  by_cases hx : S x <;> by_cases hy : S y
  · simpa [hx, hy, σ.apply_eq_iff_eq] using hc₁ hxy
  · simpa [hx, hy] using hbdry x y hxy hx hy
  · simpa [hx, hy] using (hbdry y x hxy.symm hy hx).symm
  · simpa [hx, hy] using hc₁ hxy

private lemma isRDynamicAt_of_eq_or_perm {V : Type*} {T : SimpleGraph V} {r k : ℕ} {w : V}
    {c₁ c₂ : V → Fin k} (hc₁ : T.IsRDynamicAt r c₁ w)
    (h : (∀ z, T.Adj w z → c₂ z = c₁ z) ∨
         ∃ σ : Equiv.Perm (Fin k), ∀ z, T.Adj w z → c₂ z = σ (c₁ z)) :
    T.IsRDynamicAt r c₂ w := by
  rcases h with heq | ⟨σ, hσ⟩
  · rwa [isRDynamicAt_iff, Set.image_congr fun z hz ↦ heq z hz, ← isRDynamicAt_iff]
  · have himg : c₂ '' T.neighborSet w = σ '' (c₁ '' T.neighborSet w) := by
      rw [← Set.image_comp]; exact Set.image_congr fun z hz ↦ hσ z hz
    rw [isRDynamicAt_iff, himg, σ.injective.encard_image, ← isRDynamicAt_iff]; exact hc₁

private lemma exists_child_of_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (root : V)
    (hlt : (T.neighborFinset root).card + 1 < Fintype.card V) :
    ∃ v₀ u₁ : V, hT.IsChild root root v₀ ∧ hT.IsChild root v₀ u₁ := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ insert root (T.neighborFinset root) := by
    by_contra hno; push Not at hno
    have := (Finset.card_le_card (s := Finset.univ) fun v _ ↦ hno v).trans
      (Finset.card_insert_le root _)
    rw [Finset.card_univ] at this; omega
  have hx2 : 2 ≤ T.vertexLength root x := by
    by_contra hxlt
    have hxne : x ≠ root := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
    have := hT.vertexLength_pos_of_ne hxne; have := hT.vertexLength_treeParent_add_one hxne
    have hp0 : T.vertexLength root (hT.treeParent root x) = 0 := by omega
    exact hx (Finset.mem_insert_of_mem ((mem_neighborFinset T root x).mpr
      (hT.vertexLength_eq_zero_iff.mp hp0 ▸ hT.adj_treeParent hxne)))
  have hstep (d : ℕ) (hd : 2 ≤ d) : ∀ y : V, T.vertexLength root y = d →
      ∃ u₁ : V, T.vertexLength root u₁ = 2 := by
    induction hd with
    | refl => exact fun y hy ↦ ⟨y, hy⟩
    | step _ ih =>
      intro y hdy; have hy : y ≠ root := by rintro rfl; simp at hdy
      exact ih (hT.treeParent root y) (by have := hT.vertexLength_treeParent_add_one hy; omega)
  obtain ⟨u₁, hu₁⟩ := hstep (T.vertexLength root x) hx2 x rfl
  have hu₁_ne : u₁ ≠ root := by rintro rfl; simp at hu₁
  have hv₀_ne : hT.treeParent root u₁ ≠ root := by
    rintro h; have := hT.vertexLength_treeParent_add_one hu₁_ne
    rw [h] at this; simp at this; omega
  have hp0 : T.vertexLength root (hT.treeParent root (hT.treeParent root u₁)) = 0 := by
    have := hT.vertexLength_treeParent_add_one hu₁_ne
    have := hT.vertexLength_treeParent_add_one hv₀_ne; omega
  have hv₀_ch := hT.isChild_treeParent hv₀_ne
  rw [hT.vertexLength_eq_zero_iff.mp hp0] at hv₀_ch
  exact ⟨hT.treeParent root u₁, u₁, hv₀_ch, hT.isChild_treeParent hu₁_ne⟩

/-- For `2 ≤ r`, a finite tree `T` not isomorphic to a path graph is never uniquely
`(k, r)`-colorable when `k = χ_r(T) ≠ |V|`. -/
theorem prop4_repaired {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnp : IsEmpty (T ≃g pathGraph (Fintype.card V))) {r : ℕ} (hr : 2 ≤ r)
    {k : ℕ} (hk : k = (condChromaticNumber T r).toNat) (hne : k ≠ Fintype.card V) :
    ¬ IsUniquelyConditionalColorable T k r := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨root, hroot_deg⟩ := T.exists_maximal_degree_vertex
  have h3Δ : 3 ≤ T.maxDegree := by
    by_contra hno; push Not at hno
    exact hnp.false (hT.nonempty_iso_pathGraph_of_degree_le_two
      fun x ↦ Nat.lt_succ_iff.mp ((T.degree_le_maxDegree x).trans_lt (by omega))).some
  have hk_eq : k = min r T.maxDegree + 1 := by
    rw [hk, condChromaticNumber_isTree hT (by omega), ENat.toNat_natCast]
  have hspec := condChromaticNumber_spec (G := T) (r := r) (by omega)
  rw [← hk, hk_eq] at hspec; obtain ⟨c₁, hc₁⟩ := conditionalColorable_iff.mp hspec
  subst hk_eq; intro huniq
  have hpart := (isUniquelyConditionalColorable_iff.mp huniq).2.2.2
  have hc₁_rd := (isConditionalColoring_iff_card_image.mp hc₁).2.2.2
  have hdyn_root := hc₁_rd.2 root; rw [← hroot_deg] at hdyn_root
  have himg_eq : (T.neighborFinset root).image c₁ = Finset.univ.erase (c₁ root) :=
    Finset.eq_of_subset_of_card_le (fun a ha ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr
        ⟨(hc₁.isProperColoring ((mem_neighborFinset T root w).mp hw)).symm, Finset.mem_univ _⟩)
      (by rw [Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin]; omega)
  have pick_col (S : Finset (Fin (min r T.maxDegree + 1)))
      (hS : S.card < min r T.maxDegree + 1) : ∃ γ, γ ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (s := Finset.univ) (t := S) fun x _ ↦ h x
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  have contra_swap (S : V → Prop) [DecidablePred S] (α γ : Fin (min r T.maxDegree + 1))
      (hαγ : α ≠ γ) (hSroot : ¬ S root)
      (hbdry : ∀ x y, T.Adj x y → S x → ¬ S y → Equiv.swap α γ (c₁ x) ≠ c₁ y)
      (hi2 : Finset.univ.erase (c₁ root) ⊆
        (T.neighborFinset root).image (fun v ↦ if S v then Equiv.swap α γ (c₁ v) else c₁ v))
      (hd2 : ∀ w ≠ root,
        (∀ z, T.Adj w z → (if S z then Equiv.swap α γ (c₁ z) else c₁ z) = c₁ z) ∨
        ∃ τ : Equiv.Perm (Fin (min r T.maxDegree + 1)),
          ∀ z, T.Adj w z → (if S z then Equiv.swap α γ (c₁ z) else c₁ z) = τ (c₁ z))
      {a b : V} (hab : c₁ a = c₁ b) (hSa : S a) (hc1a : c₁ a = α) (hSb : ¬ S b) : False := by
    let σ := Equiv.swap α γ
    let c₂ : V → Fin (min r T.maxDegree + 1) := fun v ↦ if S v then σ (c₁ v) else c₁ v
    have hcond₂ : IsConditionalColoring T r c₂ := isConditionalColoring_iff.mpr
      ⟨by omega, by omega, fun x ↦ if hxr : x = c₁ root then ⟨root, by simp [c₂, hSroot, hxr]⟩
        else let ⟨z, _, hz⟩ := Finset.mem_image.mp (hi2 (Finset.mem_erase.mpr ⟨hxr, by simp⟩))
          ⟨z, hz⟩,
        isRDynamicColoring_iff.mpr
          ⟨isProper_sector_swap hc₁.isProperColoring S σ hbdry, fun w ↦ by
            by_cases hw : w = root
            · rw [hw, isRDynamicAt_iff_card_image]
              have hle := Finset.card_le_card hi2
              rw [Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin] at hle
              rw [← hroot_deg]; exact hle.trans' (by omega)
            · exact isRDynamicAt_of_eq_or_perm (hc₁.isRDynamicColoring.at w) (hd2 w hw)⟩⟩
    have hsame := (sameColorPartition_iff.mp (hpart c₁ c₂ hc₁ hcond₂) a b).mp hab
    rw [show c₂ a = γ by simp [c₂, hSa, hc1a, σ], show c₂ b = c₁ b by simp [c₂, hSb],
      ← hab, hc1a] at hsame; exact hαγ hsame.symm
  by_cases hlt : r < T.maxDegree
  · obtain ⟨w₀, hw₀, wr, hwr, hc1_eq, hw_ne⟩ : ∃ w₀ ∈ T.neighborFinset root,
        ∃ wr ∈ T.neighborFinset root, c₁ w₀ = c₁ wr ∧ w₀ ≠ wr := by
      by_contra h; push Not at h
      have hcard := Finset.card_image_of_injOn (s := T.neighborFinset root) h
      rw [himg_eq, Finset.card_erase_of_mem (by simp), Finset.card_univ,
        Fintype.card_fin, ← degree, ← hroot_deg] at hcard; omega
    obtain ⟨γ, hγ⟩ := pick_col {c₁ root, c₁ wr}
      ((Finset.card_insert_le _ _).trans_lt (by simp; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
    let σ := Equiv.swap (c₁ wr) γ
    have hσ_root : σ (c₁ root) = c₁ root := Equiv.swap_apply_of_ne_of_ne
      (hc₁.isProperColoring ((mem_neighborFinset T root wr).mp hwr)) (Ne.symm hγ.1)
    have hwr_ch := (IsTree.mem_childrenFinset_iff hT).mp (tree_neighborFinset_root hT root ▸ hwr)
    have hdisj {z} (hz : z ∈ (T.neighborFinset root).erase wr) : ¬ hT.IsAncestor root wr z :=
      let ⟨hz_ne, hz_nb⟩ := Finset.mem_erase.mp hz
      fun hanc ↦ Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hwr_ch
        ((IsTree.mem_childrenFinset_iff hT).mp (tree_neighborFinset_root hT root ▸ hz_nb))
        hz_ne.symm) hanc (hT.self_mem_sector _ _)
    refine contra_swap (hT.IsAncestor root wr) (c₁ wr) γ (Ne.symm hγ.2)
      (fun h ↦ hwr_ch.ne (hT.isAncestor_root_iff.mp h).symm)
      (fun x y hxy hx hy ↦ by
        obtain ⟨rfl, rfl⟩ := sector_boundary_child_of_adj hT hwr_ch hx hy hxy; simpa using hγ.1)
      (fun a ha ↦ by
        rw [← himg_eq, Finset.mem_image] at ha; obtain ⟨z, hz, rfl⟩ := ha
        exact Finset.mem_image.mpr <| if hzw : z = wr then
          ⟨w₀, hw₀, by simp [hdisj (Finset.mem_erase.mpr ⟨hw_ne, hw₀⟩), hzw, hc1_eq]⟩ else
          ⟨z, hz, by simp [hdisj (Finset.mem_erase.mpr ⟨hzw, hz⟩)]⟩)
      (fun v hv_root ↦ by
        by_cases hv_sec : hT.IsAncestor root wr v
        · exact Or.inr ⟨σ, fun z hz ↦ if hz_sec : hT.IsAncestor root wr z then by simp [hz_sec, σ]
            else by
              obtain ⟨_, rfl⟩ := sector_boundary_child_of_adj hT hwr_ch hv_sec hz_sec hz
              simp [hz_sec, hσ_root]⟩
        · exact Or.inl fun z hz ↦ by simp [show ¬ hT.IsAncestor root wr z from fun hs ↦
            hv_root (sector_boundary_child_of_adj hT hwr_ch hs hv_sec hz.symm).2])
      hc1_eq.symm (hT.isAncestor_refl root wr) rfl (hdisj (Finset.mem_erase.mpr ⟨hw_ne, hw₀⟩))
  · have hmin : min r T.maxDegree = T.maxDegree := min_eq_right (le_of_not_gt hlt)
    have hcard_lt := T.maxDegree_lt_card_verts (V := V)
    obtain ⟨v₀, u₁, hv₀, hu₁⟩ :=
      exists_child_of_child hT root (by rw [← degree, ← hroot_deg]; omega)
    have hu₁_ne : u₁ ≠ root := by rintro rfl; have := hu₁.vertexLength_eq; simp at this
    have hu1_ne_root : c₁ u₁ ≠ c₁ root := fun heq ↦ by
      have hdyn_v0 := hc₁_rd.2 v₀
      rw [min_eq_right ((T.degree_le_maxDegree v₀).trans (by omega))] at hdyn_v0
      have hinj : Set.InjOn c₁ (T.neighborFinset v₀ : Set V) := Finset.injOn_of_card_image_eq
        (le_antisymm Finset.card_image_le (by rw [← degree]; exact hdyn_v0))
      exact hu₁_ne (hinj ((mem_neighborFinset T v₀ u₁).mpr hu₁.adj)
        ((mem_neighborFinset T v₀ root).mpr hv₀.adj.symm) heq)
    obtain ⟨γ, hγ⟩ := pick_col {c₁ root, c₁ v₀, c₁ u₁} <| (Finset.card_insert_le _ _).trans_lt
      (Nat.succ_lt_succ ((Finset.card_insert_le _ _).trans_lt (by simp; omega)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
    obtain ⟨v₁, hv₁_nb, hv₁_col⟩ := Finset.mem_image.mp
      (himg_eq.symm ▸ Finset.mem_erase.mpr ⟨hu1_ne_root, Finset.mem_univ _⟩)
    let σ := Equiv.swap (c₁ u₁) γ
    have hσ_root : σ (c₁ root) = c₁ root :=
      Equiv.swap_apply_of_ne_of_ne hu1_ne_root.symm (Ne.symm hγ.1)
    have hσ_v0 : σ (c₁ v₀) = c₁ v₀ :=
      Equiv.swap_apply_of_ne_of_ne (hc₁.isProperColoring hu₁.adj) (Ne.symm hγ.2.1)
    let S (v : V) : Prop := hT.IsAncestor root v₀ v ∧ v ≠ v₀
    have hball_notS : ∀ v ∈ insert root (T.neighborFinset root), ¬ S v := by
      intro v hv ⟨hanc, hne⟩; have hv2 := hT.vertexLength_lt_of_isAncestor_ne hanc hne.symm
      rcases Finset.mem_insert.mp hv with rfl | hv_nb
      · simp at hv2
      · have hch := ((hT.adj_iff_isChild_or_isChild (o := root)).mp
          ((mem_neighborFinset T root v).mp hv_nb)).resolve_right (fun h ↦ absurd rfl h.ne_root)
        have := hv₀.vertexLength_eq; have := hch.vertexLength_eq
        simp only [vertexLength_self] at *; omega
    refine contra_swap S (c₁ u₁) γ (Ne.symm hγ.2.2)
      (hball_notS root (Finset.mem_insert_self _ _))
      (fun x y hxy hx hy ↦ by
        obtain rfl := strict_sector_boundary_of_adj hT hx.1 hx.2 hy hxy
        rw [← hσ_v0, ne_eq, σ.apply_eq_iff_eq]; exact hc₁.isProperColoring hxy)
      (fun a ha ↦ by
        rw [← himg_eq, Finset.mem_image] at ha; obtain ⟨w, hw_nb, rfl⟩ := ha
        exact Finset.mem_image.mpr ⟨w, hw_nb,
          by simp [hball_notS w (Finset.mem_insert_of_mem hw_nb)]⟩)
      (fun w _ ↦ by
        by_cases hw : S w ∨ w = v₀
        · refine Or.inr ⟨σ, fun z hz ↦ if hzS : S z then by simp [hzS, σ] else by
            rcases hw with hwS | rfl
            · obtain rfl := strict_sector_boundary_of_adj hT hwS.1 hwS.2 hzS hz
              simp [hzS, hσ_v0]
            · rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hz with hch | hpar
              · exact absurd ⟨hch.isAncestor, hch.ne.symm⟩ hzS
              · obtain rfl := ((hT.treeParent_eq_iff hv₀.ne.symm).mpr hpar).symm.trans
                  (hT.isAncestor_treeParent_of_isChild hv₀)
                simp [hzS, hσ_root]⟩
        · exact Or.inl fun z hz ↦ by simp [show ¬ S z from fun h ↦ hw (Or.inr
            (strict_sector_boundary_of_adj hT h.1 h.2 (fun h' ↦ hw (Or.inl h')) hz.symm))])
      hv₁_col.symm ⟨hu₁.isAncestor, hu₁.ne.symm⟩ rfl
      (hball_notS v₁ (Finset.mem_insert_of_mem hv₁_nb))

end RepairedTreeProposition

end Papers.arxiv_1106_3456
