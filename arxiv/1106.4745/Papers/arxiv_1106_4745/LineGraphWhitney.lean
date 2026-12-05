module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Satyanarayana Reddy, Shashank K Mehta,
   "Pattern polynomial graphs", arXiv:1106.4745 (v1), https://arxiv.org/abs/1106.4745. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Distance-Transitivity and Whitney Rigidity for `L(K_n)` (`arXiv:1106.4745`, §4 Part 2)

Structural results supporting Godsil's `L(K_n)` (`n ≥ 7`) counterexample in Section 4
of A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs*
(`arXiv:1106.4745v1`), under standard Lean axioms:

* `isDistanceTransitive_lineGraph_top`: `(⊤ : SimpleGraph V).lineGraph` is distance-transitive on
  every nontrivial vertex type.
* `godsilSubgraph`, `godsilSubgraph_degree`, `lineGraph_top_neighbor_equiv`: the `2`-regular
  `C_3 ⊔ C_{n-3}` subgraph on `Fin n` (`n ≥ 7`) and neighbor enumeration in `L(K_n)`.
* `whitney_clique_star`, `triangle_free_tail_godsilSubgraph`: Whitney's clique-star rigidity lemma
  for cliques of size `≥ 4` in `L(K_n)` and triangle-freeness of the `C_{n-3}` tail.

## Source correspondence & errata

* `main.tex` lines 637.
* Note on `isDistanceTransitive_lineGraph_top`: `SimpleGraph.Connected` requires nonempty vertex
  sets, so `[Nontrivial V]` (`|V| ≥ 2`) is included so `(⊤ : SimpleGraph V).edgeSet` is nonempty.
  Errata: None.
-/

public section

namespace Papers.arxiv_1106_4745

section LineGraphWhitney

private lemma exists_perm_pair {V : Type*} {a b a' b' : V}
    (hab : a ≠ b) (hab' : a' ≠ b') : ∃ σ : Equiv.Perm V, σ a = a' ∧ σ b = b' := by
  classical
  let σ₁ := Equiv.swap a a'
  let σ₂ := Equiv.swap (σ₁ b) b'
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · have hne : σ₁ b ≠ a' := fun h ↦ hab (σ₁.injective (by simp [σ₁, h]))
    simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hne.symm hab']
  · simp [σ₂]

private lemma exists_perm_extend {V : Type*} [DecidableEq V] {s : Finset V} {σ₀ : Equiv.Perm V}
    {c c' : V} (hc : c ∉ s) (hc' : c' ∉ s.image σ₀) :
    ∃ σ : Equiv.Perm V, (∀ x ∈ s, σ x = σ₀ x) ∧ σ c = c' := by
  let τ := Equiv.swap (σ₀ c) c'
  refine ⟨σ₀.trans τ, fun x hx ↦ ?_, by simp [τ]⟩
  have h1 : σ₀ x ≠ σ₀ c := σ₀.injective.ne (fun h ↦ hc (h ▸ hx))
  have h2 : σ₀ x ≠ c' := fun h ↦ hc' (Finset.mem_image.mpr ⟨x, hx, h⟩)
  simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The line graph of `⊤ : SimpleGraph V` on any nontrivial vertex type is distance-transitive
(`main.tex:637`). -/
theorem isDistanceTransitive_lineGraph_top {V : Type*} [Nontrivial V] :
    (⊤ : SimpleGraph V).lineGraph.IsDistanceTransitive := by
  classical
  let K : SimpleGraph V := ⊤
  let L : SimpleGraph K.edgeSet := K.lineGraph
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne V
  have hne_e : Nonempty K.edgeSet := ⟨⟨s(a₀, b₀), hab₀⟩⟩
  have hcon_aux : ∀ e₁ e₂ : K.edgeSet, L.Reachable e₁ e₂ := fun e₁ e₂ ↦ by
    rcases e₁ with ⟨⟨a, b⟩, hab⟩
    rcases e₂ with ⟨⟨c, d⟩, hcd⟩
    by_cases heq : (⟨s(a, b), hab⟩ : K.edgeSet) = ⟨s(c, d), hcd⟩
    · rw [heq]
    · by_cases hac : a = c
      · subst hac
        exact SimpleGraph.Adj.reachable ⟨heq, a, by simp⟩
      · let e₀ : K.edgeSet := ⟨s(a, c), hac⟩
        have h1 : L.Reachable ⟨s(a, b), hab⟩ e₀ := by
          by_cases hbe : (⟨s(a, b), hab⟩ : K.edgeSet) = e₀
          · rw [hbe]
          · exact SimpleGraph.Adj.reachable ⟨hbe, a, by simp [e₀]⟩
        have h2 : L.Reachable e₀ ⟨s(c, d), hcd⟩ := by
          by_cases hec : e₀ = ⟨s(c, d), hcd⟩
          · rw [hec]
          · exact SimpleGraph.Adj.reachable ⟨hec, c, by simp [e₀]⟩
        exact h1.trans h2
  have hconn : L.Connected := ⟨hcon_aux⟩
  refine ⟨hconn, fun e₁ e₂ e₁' e₂' hed ↦ ?_⟩
  let liftIso (σ : Equiv.Perm V) : L ≃g L :=
    SimpleGraph.Iso.lineGraph ⟨σ, by simp [K]⟩
  have hlift_apply : ∀ (σ : Equiv.Perm V) (e : K.edgeSet),
      (liftIso σ e).val = Sym2.map σ e.val := fun _ _ ↦ rfl
  by_cases h0 : e₁ = e₂
  · subst h0
    have hed' : L.edist e₁' e₂' = 0 := by simpa using hed.symm
    have h0' : e₁' = e₂' := SimpleGraph.edist_eq_zero_iff.mp hed'
    subst h0'
    rcases e₁ with ⟨⟨a, b⟩, hab⟩
    rcases e₁' with ⟨⟨a', b'⟩, hab'⟩
    obtain ⟨σ, ha, hb⟩ := exists_perm_pair (by simpa [K] using hab) (by simpa [K] using hab')
    refine ⟨liftIso σ, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [hlift_apply, ha, hb]
  · have h0' : e₁' ≠ e₂' := fun eq ↦
      h0 (SimpleGraph.edist_eq_zero_iff.mp (hed.trans (by subst eq; simp)))
    by_cases h1 : L.Adj e₁ e₂
    · have hed1 : L.edist e₁' e₂' = 1 := hed.symm.trans (SimpleGraph.edist_eq_one_iff_adj.mpr h1)
      have h1' := SimpleGraph.edist_eq_one_iff_adj.mp hed1
      obtain ⟨x, hx1, hx2⟩ := h1.2
      obtain ⟨x', hx1', hx2'⟩ := h1'.2
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx1
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx2
      obtain ⟨y', hy'⟩ := Sym2.mem_iff_exists.mp hx1'
      obtain ⟨z', hz'⟩ := Sym2.mem_iff_exists.mp hx2'
      have hxy : x ≠ y := fun eq ↦ by
        have hdiag := K.not_isDiag_of_mem_edgeSet e₁.2
        rw [hy, eq] at hdiag; exact hdiag rfl
      have hxz : x ≠ z := fun eq ↦ by
        have hdiag := K.not_isDiag_of_mem_edgeSet e₂.2
        rw [hz, eq] at hdiag; exact hdiag rfl
      have hyz : y ≠ z := fun eq ↦ h0 (Subtype.ext (hy.trans (eq ▸ hz.symm)))
      have hx'y' : x' ≠ y' := fun eq ↦ by
        have hdiag := K.not_isDiag_of_mem_edgeSet e₁'.2
        rw [hy', eq] at hdiag; exact hdiag rfl
      have hx'z' : x' ≠ z' := fun eq ↦ by
        have hdiag := K.not_isDiag_of_mem_edgeSet e₂'.2
        rw [hz', eq] at hdiag; exact hdiag rfl
      have hy'z' : y' ≠ z' := fun eq ↦ h0' (Subtype.ext (hy'.trans (eq ▸ hz'.symm)))
      obtain ⟨σ₀, hσx, hσy⟩ := exists_perm_pair hxy hx'y'
      obtain ⟨σ, hσs, hσz⟩ := exists_perm_extend (s := {x, y}) (σ₀ := σ₀) (c := z) (c' := z')
        (by simp [hxz.symm, hyz.symm]) (by simp [hσx, hσy, hx'z'.symm, hy'z'.symm])
      refine ⟨liftIso σ, Subtype.ext ?_, Subtype.ext ?_⟩
      · change (liftIso σ e₁).val = e₁'.val
        rw [hlift_apply, hy, Sym2.map_mk, hσs x (by simp), hσs y (by simp), hσx, hσy, hy']
      · change (liftIso σ e₂).val = e₂'.val
        rw [hlift_apply, hz, Sym2.map_mk, hσs x (by simp), hσz, hσx, hz']
    · have hn1' : ¬ L.Adj e₁' e₂' := fun h1' ↦ by
        have hed1 := hed.trans (SimpleGraph.edist_eq_one_iff_adj.mpr h1')
        exact h1 (SimpleGraph.edist_eq_one_iff_adj.mp hed1)
      rcases e₁ with ⟨⟨a, b⟩, hab⟩
      rcases e₂ with ⟨⟨c, d⟩, hcd⟩
      rcases e₁' with ⟨⟨a', b'⟩, hab'⟩
      rcases e₂' with ⟨⟨c', d'⟩, hcd'⟩
      have hab_ne : a ≠ b := by simpa [K] using hab
      have hcd_ne : c ≠ d := by simpa [K] using hcd
      have hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
        ⟨fun eq ↦ h1 ⟨h0, a, by simp [eq]⟩, fun eq ↦ h1 ⟨h0, a, by simp [eq]⟩,
         fun eq ↦ h1 ⟨h0, b, by simp [eq]⟩, fun eq ↦ h1 ⟨h0, b, by simp [eq]⟩⟩
      have hab'_ne : a' ≠ b' := by simpa [K] using hab'
      have hcd'_ne : c' ≠ d' := by simpa [K] using hcd'
      have hdisj' : a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' :=
        ⟨fun eq ↦ hn1' ⟨h0', a', by simp [eq]⟩, fun eq ↦ hn1' ⟨h0', a', by simp [eq]⟩,
         fun eq ↦ hn1' ⟨h0', b', by simp [eq]⟩, fun eq ↦ hn1' ⟨h0', b', by simp [eq]⟩⟩
      obtain ⟨σ₀, hσa, hσb⟩ := exists_perm_pair hab_ne hab'_ne
      obtain ⟨σ₁, hσ1, hσc⟩ := exists_perm_extend (s := {a, b}) (σ₀ := σ₀) (c := c) (c' := c')
        (by simp [hdisj.1.symm, hdisj.2.2.1.symm])
        (by simp [hσa, hσb, hdisj'.1.symm, hdisj'.2.2.1.symm])
      obtain ⟨σ, hσ2, hσd⟩ := exists_perm_extend (s := {a, b, c}) (σ₀ := σ₁) (c := d) (c' := d')
        (by simp [hdisj.2.1.symm, hdisj.2.2.2.symm, hcd_ne.symm])
        (by simp [hσ1 a (by simp), hσ1 b (by simp), hσa, hσb, hσc,
          hdisj'.2.1.symm, hdisj'.2.2.2.symm, hcd'_ne.symm])
      have ha' : σ a = a' := by rw [hσ2 a (by simp), hσ1 a (by simp), hσa]
      have hb' : σ b = b' := by rw [hσ2 b (by simp), hσ1 b (by simp), hσb]
      have hc' : σ c = c' := by rw [hσ2 c (by simp), hσc]
      refine ⟨liftIso σ, Subtype.ext ?_, Subtype.ext ?_⟩
      · change (liftIso σ ⟨s(a, b), hab⟩).val = s(a', b')
        rw [hlift_apply]; simp [ha', hb']
      · change (liftIso σ ⟨s(c, d), hcd⟩).val = s(c', d')
        rw [hlift_apply]; simp [hc', hσd]

/-- Disjoint `C_3 ⊔ C_{n-3}` `2`-regular subgraph on `Fin n` (`n ≥ 7`) used in Godsil's
non-compactness proof for `L(K_n)`. -/
def godsilSubgraph (n : ℕ) (hn : 7 ≤ n) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧
        ((u.val - 3 + 1) % (n - 3) = v.val - 3 ∨
          (v.val - 3 + 1) % (n - 3) = u.val - 3))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, hne⟩ | ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h2, h1, hne.symm⟩
    · exact Or.inr ⟨h2, h1, Or.inr h3⟩
    · exact Or.inr ⟨h2, h1, Or.inl h3⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨h1, _, h3 | h3⟩
    · exact hne rfl
    · have : (u.val - 3 + 1) % (n - 3) ≠ u.val - 3 := by
        have hm : 4 ≤ n - 3 := by omega
        have ha : u.val - 3 < n - 3 := by omega
        by_cases htop : u.val - 3 + 1 < n - 3
        · rw [Nat.mod_eq_of_lt htop]; omega
        · have heq : u.val - 3 + 1 = n - 3 := by omega
          rw [heq, Nat.mod_self]; omega
      exact this h3
    · have : (u.val - 3 + 1) % (n - 3) ≠ u.val - 3 := by
        have hm : 4 ≤ n - 3 := by omega
        have ha : u.val - 3 < n - 3 := by omega
        by_cases htop : u.val - 3 + 1 < n - 3
        · rw [Nat.mod_eq_of_lt htop]; omega
        · have heq : u.val - 3 + 1 = n - 3 := by omega
          rw [heq, Nat.mod_self]; omega
      exact this h3⟩

/-- Adjacency characterization of `godsilSubgraph n hn`. -/
@[simp] theorem godsilSubgraph_adj {n : ℕ} (hn : 7 ≤ n) (u v : Fin n) :
    (godsilSubgraph n hn).Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
        (3 ≤ u.val ∧ 3 ≤ v.val ∧
          ((u.val - 3 + 1) % (n - 3) = v.val - 3 ∨
            (v.val - 3 + 1) % (n - 3) = u.val - 3)) := by rfl

/-- Every vertex of `godsilSubgraph n hn` has degree `2`. -/
theorem godsilSubgraph_degree {n : ℕ} (hn : 7 ≤ n) (v : Fin n)
    [Fintype ((godsilSubgraph n hn).neighborSet v)] :
    (godsilSubgraph n hn).degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v.val < 3
  · let w₁ : Fin n := ⟨(v.val + 1) % 3, by omega⟩
    let w₂ : Fin n := ⟨(v.val + 2) % 3, by omega⟩
    have hne : w₁ ≠ w₂ := fun h ↦ by
      have hv1 := congrArg Fin.val h; dsimp [w₁, w₂] at hv1; omega
    have hnf : (godsilSubgraph n hn).neighborFinset v = {w₁, w₂} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        godsilSubgraph_adj]
      constructor
      · rintro (⟨_, hw3, hvw⟩ | ⟨hv3, _⟩)
        · have hvw' : v.val ≠ w.val := Fin.val_ne_of_ne hvw
          have hfin : w.val = (v.val + 1) % 3 ∨ w.val = (v.val + 2) % 3 := by omega
          rcases hfin with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        · omega
      · rintro (rfl | rfl)
        · refine Or.inl ⟨hv, by dsimp [w₁]; omega, fun h ↦ ?_⟩
          have hval := congrArg Fin.val h; dsimp [w₁] at hval; omega
        · refine Or.inl ⟨hv, by dsimp [w₂]; omega, fun h ↦ ?_⟩
          have hval := congrArg Fin.val h; dsimp [w₂] at hval; omega
    rw [hnf, Finset.card_pair hne]
  · have hv3 : 3 ≤ v.val := Nat.not_lt.mp hv
    let m := n - 3
    let a := v.val - 3
    have hm : 4 ≤ m := by omega
    have ha : a < m := by omega
    have hmod1 : (a + 1) % m < m := Nat.mod_lt _ (by omega)
    have hmod2 : (a + m - 1) % m < m := Nat.mod_lt _ (by omega)
    let w₁ : Fin n := ⟨3 + (a + 1) % m, by omega⟩
    let w₂ : Fin n := ⟨3 + (a + m - 1) % m, by omega⟩
    have hne : w₁ ≠ w₂ := fun h ↦ by
      have hv1 := congrArg Fin.val h; dsimp [w₁, w₂] at hv1
      have h1 : (a + 1) % m = (a + m - 1) % m := by omega
      have hmod2' : (a + m - 1) % m = if a = 0 then m - 1 else a - 1 := by
        by_cases ha0 : a = 0
        · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; simp
        · have heq : a + m - 1 = (a - 1) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [ha0]
      rw [hmod2'] at h1
      split_ifs at h1 with ha0
      · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · by_cases htop : a + 1 < m
        · rw [Nat.mod_eq_of_lt htop] at h1; omega
        · have ham : a + 1 = m := by omega
          rw [ham, Nat.mod_self] at h1; omega
    have hnf : (godsilSubgraph n hn).neighborFinset v = {w₁, w₂} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        godsilSubgraph_adj]
      constructor
      · rintro (⟨hvlt, _⟩ | ⟨_, hw3, hmod | hmod⟩)
        · omega
        · exact Or.inl (Fin.ext (by dsimp [w₁, a, m]; omega))
        · have hb : w.val - 3 < m := by omega
          have hbw : w.val - 3 = (a + m - 1) % m := by
            by_cases htop : w.val - 3 + 1 < m
            · rw [Nat.mod_eq_of_lt htop] at hmod
              have heq : a + m - 1 = (a - 1) + m := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · have heq : w.val - 3 + 1 = m := by omega
              rw [heq, Nat.mod_self] at hmod
              have ha0 : a = 0 := hmod.symm
              rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          exact Or.inr (Fin.ext (by dsimp [w₂]; omega))
      · rintro (rfl | rfl)
        · exact Or.inr ⟨hv3, by dsimp [w₁]; omega, Or.inl (by dsimp [w₁, a, m]; omega)⟩
        · refine Or.inr ⟨hv3, by dsimp [w₂]; omega, Or.inr ?_⟩
          dsimp [w₂]
          have hsub : 3 + (a + m - 1) % m - 3 = (a + m - 1) % m := by omega
          rw [hsub]
          by_cases ha0 : a = 0
          · calc ((a + m - 1) % m + 1) % m
                = ((0 + m - 1) % m + 1) % m := by rw [ha0]
              _ = ((m - 1) % m + 1) % m := by simp
              _ = ((m - 1) + 1) % m := by
                  rw [show (m - 1) % m = m - 1 from Nat.mod_eq_of_lt (by omega)]
              _ = m % m := by rw [Nat.sub_add_cancel (by omega)]
              _ = 0 := Nat.mod_self m
              _ = v.val - 3 := ha0.symm
          · have hmod : (a + m - 1) % m = a - 1 := by
              have heq : a + m - 1 = (a - 1) + m := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0), Nat.mod_eq_of_lt ha]
    rw [hnf, Finset.card_pair hne]

/-- Equivalence between neighbors of an edge `e` in `L(K_n)` and two disjoint copies of the other
`n - 2` vertices. -/
theorem lineGraph_top_neighbor_equiv {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet)
    (u v : Fin n) (huv : u ≠ v) (he : e.val = s(u, v))
    [Fintype ((⊤ : SimpleGraph (Fin n)).lineGraph.neighborSet e)] :
    ∃ (N : Type) (_ : Fintype N) (f : N ≃ (⊤ : SimpleGraph (Fin n)).lineGraph.neighborFinset e),
      Fintype.card N = 2 * n - 4 ∧
      (∀ x : N, (f x).1.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) := by
  let K : SimpleGraph (Fin n) := ⊤
  let L := K.lineGraph
  let W := {w : Fin n // w ≠ u ∧ w ≠ v}
  let toE (x : W ⊕ W) : K.edgeSet := match x with
    | Sum.inl w => ⟨s(u, w.1), by simp [K, w.2.1.symm]⟩
    | Sum.inr w => ⟨s(v, w.1), by simp [K, w.2.2.symm]⟩
  have hmem : ∀ x : W ⊕ W, toE x ∈ L.neighborFinset e := fun x ↦ by
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with w | w
    · refine ⟨fun eq ↦ ?_, u, by simp [he], by simp [toE]⟩
      have hseq := he.symm.trans (Subtype.ext_iff.mp eq)
      dsimp only [toE] at hseq
      rw [Sym2.eq_iff] at hseq
      rcases hseq with ⟨_, hvw⟩ | ⟨huw, _⟩
      · exact w.2.2 hvw.symm
      · exact w.2.1 huw.symm
    · refine ⟨fun eq ↦ ?_, v, by simp [he], by simp [toE]⟩
      have hseq := he.symm.trans (Subtype.ext_iff.mp eq)
      dsimp only [toE] at hseq
      rw [Sym2.eq_iff] at hseq
      rcases hseq with ⟨huv', _⟩ | ⟨huw, _⟩
      · exact huv huv'
      · exact w.2.1 huw.symm
  let fFun (x : W ⊕ W) : L.neighborFinset e := ⟨toE x, hmem x⟩
  have hinj : Function.Injective fFun := fun x₁ x₂ h ↦ by
    have hval := congrArg (fun z : L.neighborFinset e ↦ z.1.val) h
    rcases x₁ with w₁ | w₁ <;> rcases x₂ with w₂ | w₂ <;> dsimp [fFun, toE] at hval <;>
      rw [Sym2.eq_iff] at hval
    · rcases hval with ⟨_, h12⟩ | ⟨hu2, _⟩
      · exact congrArg Sum.inl (Subtype.ext h12)
      · exact absurd hu2.symm w₂.2.1
    · rcases hval with ⟨huv', _⟩ | ⟨hu2, _⟩
      · exact absurd huv' huv
      · exact absurd hu2.symm w₂.2.1
    · rcases hval with ⟨hvu, _⟩ | ⟨hv2, _⟩
      · exact absurd hvu.symm huv
      · exact absurd hv2.symm w₂.2.2
    · rcases hval with ⟨_, h12⟩ | ⟨hv2, _⟩
      · exact congrArg Sum.inr (Subtype.ext h12)
      · exact absurd hv2.symm w₂.2.2
  have hsurj : Function.Surjective fFun := fun ⟨e', he'⟩ ↦ by
    rw [SimpleGraph.mem_neighborFinset] at he'
    obtain ⟨x, hx1, hx2⟩ := he'.2
    simp only [he] at hx1
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hx2
    have hne_xw : x ≠ w := fun eq ↦ by
      have hd := K.not_isDiag_of_mem_edgeSet e'.2; rw [hw, eq] at hd; exact hd rfl
    rcases Sym2.mem_iff.mp hx1 with hxu | hxv
    · rw [hxu] at hw hne_xw
      have hwv : w ≠ v := fun eq ↦ he'.1 (Subtype.ext (he.trans (eq ▸ hw.symm)))
      exact ⟨Sum.inl ⟨w, hne_xw.symm, hwv⟩, Subtype.ext (Subtype.ext hw.symm)⟩
    · rw [hxv] at hw hne_xw
      have hwu : w ≠ u := fun eq ↦ by
        have hw' : s(u, v) = e'.val := by rw [hw, eq, Sym2.eq_swap]
        exact he'.1 (Subtype.ext (he.trans hw'))
      exact ⟨Sum.inr ⟨w, hwu, hne_xw.symm⟩, Subtype.ext (Subtype.ext hw.symm)⟩
  have hcardW : Fintype.card W = n - 2 := by
    have heq : W ≃ {w : Fin n // w ∉ ({u, v} : Finset (Fin n))} :=
      { toFun := fun ⟨w, h1, h2⟩ ↦ ⟨w, by simp [h1, h2]⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          exact hw⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, Finset.card_pair huv]
  refine ⟨W ⊕ W, inferInstance, Equiv.ofBijective fFun ⟨hinj, hsurj⟩, ?_, fun x ↦ (fFun x).1.2⟩
  rw [Fintype.card_sum, hcardW]; omega

/-- **Whitney's Clique-Star Rigidity Lemma**: every clique of size `≥ 4` in `L(K_n)`
consists of edges incident to a unique vertex `v : Fin n`. -/
theorem whitney_clique_star {n : ℕ}
    (C : Finset (⊤ : SimpleGraph (Fin n)).edgeSet)
    (hC_card : 4 ≤ C.card)
    (hC_clique : ∀ e₁ ∈ C, ∀ e₂ ∈ C, e₁ ≠ e₂ → (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e₁ e₂) :
    ∃! v : Fin n, ∀ e ∈ C, v ∈ e.val := by
  classical
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := hC_ne
  rcases e₀ with ⟨⟨u, v⟩, huv⟩
  have huv_ne : u ≠ v := by simpa using huv
  have hex : ∃ w : Fin n, ∀ e ∈ C, w ∈ e.val := by
    by_contra! hnot
    obtain ⟨⟨e₁, he₁C, hu1⟩, ⟨e₂, he₂C, hv2⟩⟩ := hnot u, hnot v
    have he₁₀ : e₁ ≠ ⟨s(u, v), huv⟩ := fun eq ↦ hu1 (by rw [eq]; simp)
    have he₂₀ : e₂ ≠ ⟨s(u, v), huv⟩ := fun eq ↦ hv2 (by rw [eq]; simp)
    obtain ⟨x₁, hx10, hx11⟩ := (hC_clique _ he₀ _ he₁C he₁₀.symm).2
    have hv1 : v ∈ e₁.val := by
      have : x₁ = u ∨ x₁ = v := by simpa [Sym2.mem_iff] using hx10
      rcases this with rfl | rfl
      · exact absurd hx11 hu1
      · exact hx11
    obtain ⟨x₂, hx20, hx22⟩ := (hC_clique _ he₀ _ he₂C he₂₀.symm).2
    have hu2 : u ∈ e₂.val := by
      have : x₂ = u ∨ x₂ = v := by simpa [Sym2.mem_iff] using hx20
      rcases this with rfl | rfl
      · exact hx22
      · exact absurd hx22 hv2
    have he₁₂ : e₁ ≠ e₂ := fun eq ↦ hv2 (eq ▸ hv1)
    obtain ⟨w, hw1, hw2⟩ := (hC_clique _ he₁C _ he₂C he₁₂).2
    have hwu : w ≠ u := fun eq ↦ hu1 (eq ▸ hw1)
    have hwv : w ≠ v := fun eq ↦ hv2 (eq ▸ hw2)
    have he₁_eq : e₁.val = s(v, w) := by
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hv1
      have hwy : w = v ∨ w = y := by simpa [hy, Sym2.mem_iff] using hw1
      rcases hwy with h | rfl
      · exact absurd h hwv
      · exact hy
    have he₂_eq : e₂.val = s(u, w) := by
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hu2
      have hwy : w = u ∨ w = y := by simpa [hy, Sym2.mem_iff] using hw2
      rcases hwy with h | rfl
      · exact absurd h hwu
      · exact hy
    let T : Finset (⊤ : SimpleGraph (Fin n)).edgeSet := {⟨s(u, v), huv⟩, e₁, e₂}
    have hT_card : T.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hdiff : (C \ T).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_le_card_sdiff_add_card (s := C) (t := T)
      omega)
    obtain ⟨e₃, he₃⟩ := hdiff
    obtain ⟨he₃C, he₃T⟩ := Finset.mem_sdiff.mp he₃
    have h30 : e₃ ≠ ⟨s(u, v), huv⟩ := fun eq ↦ he₃T (by simp [T, eq])
    have h31 : e₃ ≠ e₁ := fun eq ↦ he₃T (by simp [T, eq])
    have h32 : e₃ ≠ e₂ := fun eq ↦ he₃T (by simp [T, eq])
    obtain ⟨a, ha0, ha3⟩ := (hC_clique _ he₀ _ he₃C h30.symm).2
    obtain ⟨b, hb1, hb3⟩ := (hC_clique _ he₁C _ he₃C h31.symm).2
    obtain ⟨c, hc2, hc3⟩ := (hC_clique _ he₂C _ he₃C h32.symm).2
    have ha' : a = u ∨ a = v := by simpa [Sym2.mem_iff] using ha0
    have hb' : b = v ∨ b = w := by simpa [he₁_eq, Sym2.mem_iff] using hb1
    have hc' : c = u ∨ c = w := by simpa [he₂_eq, Sym2.mem_iff] using hc2
    have edge_eq_of_mem : ∀ x y : Fin n, x ≠ y → x ∈ e₃.val → y ∈ e₃.val →
        e₃.val = s(x, y) := fun x y hxy hx hy ↦ by
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx
      have hy' : y = x ∨ y = z := by simpa [hz, Sym2.mem_iff] using hy
      rcases hy' with h | rfl
      · exact absurd h hxy.symm
      · exact hz
    rcases ha' with ha_eq | ha_eq
    · rw [ha_eq] at ha3
      rcases hb' with hb_eq | hb_eq
      · rw [hb_eq] at hb3; exact h30 (Subtype.ext (edge_eq_of_mem u v huv_ne ha3 hb3))
      · rw [hb_eq] at hb3
        exact h32 (Subtype.ext ((edge_eq_of_mem u w hwu.symm ha3 hb3).trans he₂_eq.symm))
    · rw [ha_eq] at ha3
      rcases hc' with hc_eq | hc_eq
      · rw [hc_eq] at hc3; exact h30 (Subtype.ext (edge_eq_of_mem u v huv_ne hc3 ha3))
      · rw [hc_eq] at hc3
        exact h31 (Subtype.ext ((edge_eq_of_mem v w hwv.symm ha3 hc3).trans he₁_eq.symm))
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv, fun w hw ↦ ?_⟩
  by_contra hvw
  have hsub : C ⊆ {⟨s(v, w), by simp [Ne.symm hvw]⟩} := fun e heC ↦ by
    rw [Finset.mem_singleton]; apply Subtype.ext
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp (hv e heC)
    have hwz : w = v ∨ w = z := by simpa [hz, Sym2.mem_iff] using hw e heC
    rcases hwz with h | rfl
    · exact absurd h hvw
    · exact hz
  have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  omega

/-- The `C_{n-3}` component (`3 ≤ v.val`) of `godsilSubgraph n hn` (`n ≥ 7`) contains no
triangles. -/
theorem triangle_free_tail_godsilSubgraph {n : ℕ} (hn : 7 ≤ n) {u v w : Fin n}
    (hu : 3 ≤ u.val) (hv : 3 ≤ v.val) (hw : 3 ≤ w.val)
    (huv : (godsilSubgraph n hn).Adj u v) (hvw : (godsilSubgraph n hn).Adj v w)
    (huw : (godsilSubgraph n hn).Adj u w) : False := by
  let m := n - 3
  have hm : 4 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hstep : ∀ x y : Fin n, 3 ≤ x.val → 3 ≤ y.val → (godsilSubgraph n hn).Adj x y →
      ((y.val - 3 : ZMod m) - (x.val - 3 : ZMod m) = 1 ∨
        (y.val - 3 : ZMod m) - (x.val - 3 : ZMod m) = -1) := by
    intro x y hx hy hadj
    rw [godsilSubgraph_adj] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨_, _, h1 | h2⟩
    · omega
    · left
      have hc := congrArg (Nat.cast : ℕ → ZMod m) h1
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hx, Nat.cast_sub hy, Nat.cast_one,
        Nat.cast_ofNat] at hc
      calc ((y.val : ZMod m) - 3) - ((x.val : ZMod m) - 3)
          = (((x.val : ZMod m) - 3) + 1) - ((x.val : ZMod m) - 3) := by rw [← hc]
        _ = 1 := by ring
    · right
      have hc := congrArg (Nat.cast : ℕ → ZMod m) h2
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hx, Nat.cast_sub hy, Nat.cast_one,
        Nat.cast_ofNat] at hc
      calc ((y.val : ZMod m) - 3) - ((x.val : ZMod m) - 3)
          = ((y.val : ZMod m) - 3) - (((y.val : ZMod m) - 3) + 1) := by rw [← hc]
        _ = -1 := by ring
  have h1 := hstep u v hu hv huv
  have h2 := hstep v w hv hw hvw
  have h3 := hstep w u hw hu huw.symm
  have hsum : ((v.val - 3 : ZMod m) - (u.val - 3 : ZMod m)) +
      ((w.val - 3 : ZMod m) - (v.val - 3 : ZMod m)) +
      ((u.val - 3 : ZMod m) - (w.val - 3 : ZMod m)) = 0 := by ring
  have hdvd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (k : ZMod m) ≠ 0 := fun k hk1 hk3 h0 ↦ by
    have hd := (ZMod.natCast_eq_zero_iff k m).mp h0
    have hle := Nat.le_of_dvd hk1 hd
    omega
  have h1_ne : (1 : ZMod m) ≠ 0 := by simpa using hdvd 1 (by decide) (by decide)
  have h3_ne : (3 : ZMod m) ≠ 0 := by simpa using hdvd 3 (by decide) (by decide)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1, h2, h3] at hsum
  · exact h3_ne (by rw [← hsum]; ring)
  · exact h1_ne (by rw [← hsum]; ring)
  · exact h1_ne (by rw [← hsum]; ring)
  · exact h1_ne (by rw [← neg_zero, ← hsum]; ring)
  · exact h1_ne (by rw [← hsum]; ring)
  · exact h1_ne (by rw [← neg_zero, ← hsum]; ring)
  · exact h1_ne (by rw [← neg_zero, ← hsum]; ring)
  · exact h3_ne (by rw [← neg_zero, ← hsum]; ring)

end LineGraphWhitney

end Papers.arxiv_1106_4745
