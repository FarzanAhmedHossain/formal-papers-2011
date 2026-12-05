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

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.DistanceRegular
public import Papers.arxiv_1106_4745.Properties

import Papers.arxiv_1106_4745.PatternMatrices

/-!
# DRG Complement Separations, Shrikhande Graph, and Class Hierarchy (`arXiv:1106.4745`, §4 Part 4)

Formalizes the complement separations, the Shrikhande graph counterexample, and the Figure 1
graph-class hierarchy in Section 4 of A. Satyanarayana Reddy and
Shashank K. Mehta, *Pattern polynomial graphs* (`arXiv:1106.4745v1`), under standard Lean axioms:

* Complements and trivial-automorphism consequences:
  `not_isDistanceRegular_compl_of_diam_ge_three`, `isPatternPolynomial_compl_of_isDistanceRegular`,
  `not_isDistanceRegular_compl_cycleGraph_six`, `not_isOrbitPolynomial_of_subsingleton_aut`, and
  `trivial_aut_drg_compl_consequences`.
* The Shrikhande graph (`shrikhandeGraph`, `shrikhande_isDistanceRegular_not_isOrbitPolynomial`)
  and the Figure 1 class-inclusion summary (`fig_one_hierarchy_inclusions`).

## Source correspondence & errata

* `main.tex` lines 664–673, 679–722 (Figure 1).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### DRG Complements and Trivial-Automorphism Consequences (`main.tex:664–672`) -/

section DRGComplements
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma graphDistMatrix_apply_eq_one_iff' {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (u v : V) : graphDistMatrix G k u v = 1 ↔ G.dist u v = k := by
  rw [graphDistMatrix_apply_of_connected hconn]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hd ↦ absurd hd h⟩

/-- If `G` is a distance-regular graph with `3 ≤ G.diam`, then `Gᶜ` is not distance-regular
(`main.tex:664–665`). -/
theorem not_isDistanceRegular_compl_of_diam_ge_three {G : SimpleGraph V}
    (hG : G.IsDistanceRegularGraph) (hd : 3 ≤ G.diam) : ¬ Gᶜ.IsDistanceRegularGraph := by
  classical
  intro hGc
  have hconnG := hG.connected
  have hconnGc := hGc.connected
  have _ : Nonempty V := hGc.connected.nonempty
  obtain ⟨u₂, v₂, huv₂⟩ := hconnG.exists_dist_eq_of_le_diam (by omega : 2 ≤ G.diam)
  obtain ⟨u₃, v₃, huv₃⟩ := hconnG.exists_dist_eq_of_le_diam hd
  have hne₃ : u₃ ≠ v₃ := fun h ↦ by subst h; simp at huv₃
  have hd1_c : 1 ≤ Gᶜ.diam := by
    have hpos : 0 < Gᶜ.dist u₃ v₃ :=
      Nat.pos_of_ne_zero fun h0 ↦ hne₃ (hconnGc.dist_eq_zero_iff.mp h0)
    have hle := SimpleGraph.dist_le_diam
      (SimpleGraph.connected_iff_ediam_ne_top.mp hconnGc) (u := u₃) (v := v₃)
    omega
  obtain ⟨hppG, _, hPM_G, _⟩ := cor_A_eq_CC_of_isDistanceRegular hG
  have hAc_mem : Gᶜ.adjMatrix ℂ ∈ graphPatternMatrices Gᶜ :=
    adjMatrix_mem_graphPatternMatrices_of_isDistanceRegular hGc hd1_c
  have hPM_eq : graphPatternMatrices Gᶜ = graphPatternMatrices G := by
    have hppGc := (cor_A_eq_CC_of_isDistanceRegular hGc).1
    rw [graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial Gᶜ hppGc,
      graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial G hppG,
      graphCoherentClosure_compl]
  rw [hPM_eq, hPM_G, Finset.mem_image] at hAc_mem
  obtain ⟨k, _, hk⟩ := hAc_mem
  have hadj2 : Gᶜ.Adj u₂ v₂ :=
    ⟨fun h ↦ by subst h; simp at huv₂, fun ha ↦ by
      have := SimpleGraph.dist_eq_one_iff_adj.mpr ha; omega⟩
  have hadj3 : Gᶜ.Adj u₃ v₃ :=
    ⟨hne₃, fun ha ↦ by have := SimpleGraph.dist_eq_one_iff_adj.mpr ha; omega⟩
  have hk2 : k.val = 2 := by
    have h1 : (Gᶜ.adjMatrix ℂ) u₂ v₂ = 1 := by simp [SimpleGraph.adjMatrix_apply, hadj2]
    rw [← hk, graphDistMatrix_apply_eq_one_iff' hconnG] at h1; exact h1.symm.trans huv₂
  have hk3 : k.val = 3 := by
    have h1 : (Gᶜ.adjMatrix ℂ) u₃ v₃ = 1 := by simp [SimpleGraph.adjMatrix_apply, hadj3]
    rw [← hk, graphDistMatrix_apply_eq_one_iff' hconnG] at h1; exact h1.symm.trans huv₃
  omega

/-- If `G` is distance-regular and `Gᶜ` is connected, then `Gᶜ` is pattern polynomial and
`A(G) = A(Gᶜ) = CC(G) = CC(Gᶜ)` (`main.tex:665–667`). -/
theorem isPatternPolynomial_compl_of_isDistanceRegular [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsDistanceRegularGraph) (hGc : Gᶜ.Connected) :
    IsPatternPolynomial Gᶜ ∧
    G.adjacencyAlgebra ℂ = (Gᶜ).adjacencyAlgebra ℂ ∧
    G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra ∧
    (Gᶜ).adjacencyAlgebra ℂ = (graphCoherentClosure Gᶜ).toSubalgebra := by
  have hcomp := cor_comp_patternPolynomial_compl (cor_A_eq_CC_of_isDistanceRegular hG).1 hGc
  exact ⟨hcomp.1, hcomp.2.1⟩

private def cycleSixShift (c : Fin 6) : SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj]

private def cycleSixNeg : SimpleGraph.cycleGraph 6 ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := Equiv.neg (Fin 6)
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

private lemma cycle6_edist_eq_of_bounds {k : Fin 6} {m : ℕ}
    (hle : (SimpleGraph.cycleGraph 6).edist 0 k ≤ m)
    (hgt : ((m - 1 : ℕ) : ℕ∞) < (SimpleGraph.cycleGraph 6).edist 0 k) :
    (SimpleGraph.cycleGraph 6).edist 0 k = m := by
  cases hd : (SimpleGraph.cycleGraph 6).edist 0 k with
  | top => rw [hd] at hle; simp at hle
  | coe n =>
    rw [hd] at hle hgt
    have hn1 : m - 1 < n := by exact_mod_cast hgt
    have hn2 : n ≤ m := by exact_mod_cast hle
    have : n = m := by omega
    subst this; rfl

private lemma cycleGraph_six_edist_zero (k : Fin 6) :
    (SimpleGraph.cycleGraph 6).edist 0 k =
      if k = 0 then 0 else if k = 1 ∨ k = 5 then 1 else if k = 2 ∨ k = 4 then 2 else 3 := by
  fin_cases k
  · simp
  · simpa using SimpleGraph.edist_eq_one_iff_adj.mpr
      (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
  · have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons
      (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2) .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    refine (cycle6_edist_eq_of_bounds (m := 2) hle ?_).trans (by decide)
    by_contra! h
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp h with ha | he
    · exact absurd ha (by decide)
    · exact absurd he (by decide)
  · have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons
      (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3) .nil)))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    refine (cycle6_edist_eq_of_bounds (m := 3) hle ?_).trans (by decide)
    by_contra! h
    rcases eq_or_lt_of_le h with h2 | hlt
    · have hdist : (SimpleGraph.cycleGraph 6).dist 0 3 = 2 := by
        have := (SimpleGraph.connected_cycleGraph_add_one (0 : Fin 6) 3).coe_dist_eq_edist
        rw [h2] at this; exact_mod_cast this
      obtain ⟨p, hp⟩ :=
        (SimpleGraph.connected_cycleGraph_add_one (n := 5)).exists_walk_length_eq_dist
          (0 : Fin 6) 3
      rw [hdist] at hp
      cases p with
      | cons h1 p1 =>
        cases p1 with
        | nil => simp at hp
        | cons h2' p2 =>
          cases p2 with
          | nil =>
            have hw : ∃ w : Fin 6, (SimpleGraph.cycleGraph 6).Adj 0 w ∧
                (SimpleGraph.cycleGraph 6).Adj w 3 := ⟨_, h1, h2'⟩
            revert hw; decide
          | cons _ _ => simp at hp
    · rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with ha | he
      · exact absurd ha (by decide)
      · exact absurd he (by decide)
  · have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons
      (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4) .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    refine (cycle6_edist_eq_of_bounds (m := 2) hle ?_).trans (by decide)
    by_contra! h
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp h with ha | he
    · exact absurd ha (by decide)
    · exact absurd he (by decide)
  · simpa using SimpleGraph.edist_eq_one_iff_adj.mpr
      (by decide : (SimpleGraph.cycleGraph 6).Adj 0 5)

private lemma isDistanceTransitive_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).IsDistanceTransitive := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, fun u v u' v' hdist ↦ ?_⟩
  by_cases hdiff : v - u = v' - u'
  · refine ⟨cycleSixShift (u' - u), ?_, ?_⟩
    · change u + (u' - u) = u'; rw [add_comm, sub_add_cancel]
    · change v + (u' - u) = v'
      rw [sub_eq_add_neg, add_comm u' (-u), ← add_assoc, ← sub_eq_add_neg, hdiff, sub_add_cancel]
  · have h1 := (cycleSixShift (-u)).edist_eq u v
    have h2 := (cycleSixShift (-u')).edist_eq u' v'
    simp only [cycleSixShift, RelIso.coe_fn_mk, Equiv.coe_addRight, add_neg_cancel,
      ← sub_eq_add_neg] at h1 h2
    have h0 : (SimpleGraph.cycleGraph 6).edist 0 (v - u) =
        (SimpleGraph.cycleGraph 6).edist 0 (v' - u') := h1.trans (hdist.trans h2.symm)
    rw [cycleGraph_six_edist_zero, cycleGraph_six_edist_zero] at h0
    have hneg : -(v - u) = v' - u' := by
      generalize v - u = d at hdiff h0 ⊢; generalize v' - u' = d' at hdiff h0 ⊢
      fin_cases d <;> fin_cases d' <;> revert hdiff h0 <;> decide
    refine ⟨(cycleSixShift (-u)).trans (cycleSixNeg.trans (cycleSixShift u')), ?_, ?_⟩
    · change -(u + (-u)) + u' = u'; rw [add_neg_cancel, neg_zero, zero_add]
    · change -(v + (-u)) + u' = v'; rw [← sub_eq_add_neg v u, hneg, sub_add_cancel]

/-- Complement of `cycleGraph 6` (`main.tex:667`): `(SimpleGraph.cycleGraph 6)ᶜ` is connected,
orbit polynomial, and pattern polynomial, yet not distance-regular. -/
theorem not_isDistanceRegular_compl_cycleGraph_six :
    (SimpleGraph.cycleGraph 6)ᶜ.Connected ∧
    IsOrbitPolynomial (SimpleGraph.cycleGraph 6)ᶜ ∧
    IsPatternPolynomial (SimpleGraph.cycleGraph 6)ᶜ ∧
    ¬ (SimpleGraph.cycleGraph 6)ᶜ.IsDistanceRegularGraph := by
  have hdr3 : (SimpleGraph.cycleGraph 6).IsDistanceRegularGraph :=
    SimpleGraph.isDistanceRegularOfDiam_cycleGraph_six.isDistanceRegularGraph
  have hdiam : (SimpleGraph.cycleGraph 6).diam = 3 :=
    SimpleGraph.isDistanceRegularOfDiam_cycleGraph_six.diam_eq
  have hGc : (SimpleGraph.cycleGraph 6)ᶜ.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 6, (SimpleGraph.cycleGraph 6)ᶜ.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 3)).trans
          (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 3 1))
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 2)
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 3)
      · exact SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 4)
      · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 0 3)).trans
          (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 6)ᶜ.Adj 3 5))
    exact (h0 u).symm.trans (h0 v)
  have hop6 : IsOrbitPolynomial (SimpleGraph.cycleGraph 6) :=
    isOrbitPolynomial_of_isDistanceTransitive isDistanceTransitive_cycleGraph_six
  have hopc : IsOrbitPolynomial (SimpleGraph.cycleGraph 6)ᶜ := isOrbitPolynomial_compl hop6 hGc
  exact ⟨hGc, hopc, isPatternPolynomial_of_isOrbitPolynomial hopc,
    not_isDistanceRegular_compl_of_diam_ge_three hdr3 (by rw [hdiam])⟩

/-- Any graph on at least `2` vertices with trivial automorphism group is not orbit polynomial
(`main.tex:668–669`). -/
theorem not_isOrbitPolynomial_of_subsingleton_aut [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hsub : Subsingleton (G ≃g G)) :
    ¬ IsOrbitPolynomial G := by
  intro hop
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have heq := (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mp hop
  have hle : Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ Fintype.card V :=
    G.finrank_adjacencyAlgebra_le_card ℂ
  have hequiv : Orbital (G ≃g G) V ≃ V × V :=
    { toFun := Quotient.lift id fun p q h ↦ by
        obtain ⟨φ, hφ⟩ := h
        change φ • q = p at hφ
        rw [Subsingleton.elim φ 1, one_smul] at hφ
        exact hφ.symm
      invFun := Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V))
      left_inv := fun ω ↦ Quotient.inductionOn ω fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpr : permRank (G ≃g G) V = Fintype.card V * Fintype.card V := by
    rw [permRank_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_prod]
  have hfr : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = Fintype.card V * Fintype.card V := by
    rw [heq, finrank_graphCentralizerAlgebra_eq_permRank, hpr]
  have hgt : Fintype.card V < Fintype.card V * Fintype.card V := by nlinarith
  omega

/-- Trivial-automorphism DRG complement consequences (`main.tex:669–672`): if `G` is a
distance-regular graph of diameter `≥ 3` on at least `2` vertices with trivial automorphism group
and connected complement `Gᶜ`, then `Gᶜ` is pattern polynomial, not distance-regular, and not
orbit polynomial. -/
theorem trivial_aut_drg_compl_consequences [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (hsub : Subsingleton (G ≃g G))
    (hG : G.IsDistanceRegularGraph) (hd : 3 ≤ G.diam) (hGc : Gᶜ.Connected) :
    IsPatternPolynomial Gᶜ ∧ ¬ Gᶜ.IsDistanceRegularGraph ∧ ¬ IsOrbitPolynomial Gᶜ := by
  have hsub_c : Subsingleton (Gᶜ ≃g Gᶜ) := (autEquivCompl G).symm.injective.subsingleton
  exact ⟨(isPatternPolynomial_compl_of_isDistanceRegular hG hGc).1,
    not_isDistanceRegular_compl_of_diam_ge_three hG hd,
    not_isOrbitPolynomial_of_subsingleton_aut hcard hsub_c⟩

end DRGComplements

/-! ### Shrikhande Graph and Figure 1 Class Hierarchy (`main.tex:679–721`) -/

section ShrikhandeAndHierarchy

/-- The Shrikhande graph on `ZMod 4 × ZMod 4`: the circulant graph with connection set
`{(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}`, strongly regular with parameters
`(16, 6, 2, 2)`. -/
def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) :=
  SimpleGraph.circulantGraph {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

/-- Definitional unfolding of `shrikhandeGraph`. -/
theorem shrikhandeGraph_def :
    shrikhandeGraph =
      SimpleGraph.circulantGraph
        ({(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} : Set (ZMod 4 × ZMod 4)) := by
  rfl

private def shrikhandeAdjBool (u v : ZMod 4 × ZMod 4) : Bool :=
  u != v &&
    (let d := v - u
     d == (1, 0) || d == (3, 0) || d == (0, 1) ||
       d == (0, 3) || d == (1, 1) || d == (3, 3))

private lemma shrikhandeGraph_adj_iff (u v : ZMod 4 × ZMod 4) :
    shrikhandeGraph.Adj u v ↔ shrikhandeAdjBool u v = true := by
  rw [shrikhandeGraph_def, SimpleGraph.circulantGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;> decide

/-- Adjacency characterization of `shrikhandeGraph`. -/
@[simp] theorem shrikhandeGraph_adj (u v : ZMod 4 × ZMod 4) :
    shrikhandeGraph.Adj u v ↔
      u ≠ v ∧ (v - u = (1, 0) ∨ v - u = (3, 0) ∨ v - u = (0, 1) ∨
        v - u = (0, 3) ∨ v - u = (1, 1) ∨ v - u = (3, 3)) := by
  rw [shrikhandeGraph_adj_iff]
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;> decide

/-- Computable adjacency decidability for `shrikhandeGraph`. -/
instance instDecidableRelShrikhandeGraphAdj : DecidableRel shrikhandeGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (shrikhandeGraph_adj u v).symm

private def shrikhandeShift (a : ZMod 4 × ZMod 4) : shrikhandeGraph ≃g shrikhandeGraph where
  toEquiv := Equiv.addRight a
  map_rel_iff' := SimpleGraph.circulantGraph_adj_translate

private lemma shrikhande_two_step (x : ZMod 4 × ZMod 4) (hx : x ≠ 0)
    (hn : ¬ shrikhandeAdjBool 0 x = true) :
    ∃ w : ZMod 4 × ZMod 4, shrikhandeAdjBool 0 w = true ∧ shrikhandeAdjBool w x = true := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> revert hx hn <;> decide

private lemma shrikhande_edist_zero (x : ZMod 4 × ZMod 4) :
    shrikhandeGraph.edist 0 x =
      if x = 0 then 0 else if shrikhandeAdjBool 0 x = true then 1 else 2 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : shrikhandeAdjBool 0 x = true
    · simp [h0, h1, SimpleGraph.edist_eq_one_iff_adj.mpr ((shrikhandeGraph_adj_iff _ _).mpr h1)]
    · simp only [h0, ↓reduceIte, h1]
      obtain ⟨w, hw1, hw2⟩ := shrikhande_two_step x h0 h1
      have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons
        ((shrikhandeGraph_adj_iff _ _).mpr hw1)
        (SimpleGraph.Walk.cons ((shrikhandeGraph_adj_iff _ _).mpr hw2) .nil))
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      have hgt : (1 : ℕ∞) < shrikhandeGraph.edist 0 x := by
        by_contra! h
        rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp h with ha | heq
        · exact h1 ((shrikhandeGraph_adj_iff _ _).mp ha)
        · exact h0 heq.symm
      cases hd : shrikhandeGraph.edist 0 x with
      | top => rw [hd] at hle; simp at hle
      | coe m =>
        rw [hd] at hle hgt
        have hm1 : 1 < m := by exact_mod_cast hgt
        have hm2 : m ≤ 2 := by exact_mod_cast hle
        have : m = 2 := by omega
        subst this; rfl

private lemma shrikhande_edist_eq (u v : ZMod 4 × ZMod 4) :
    shrikhandeGraph.edist u v = shrikhandeGraph.edist 0 (v - u) := by
  have h1 : shrikhandeShift (-u) u = 0 := add_neg_cancel u
  have h2 : shrikhandeShift (-u) v = v - u := (sub_eq_add_neg v u).symm
  rw [← (shrikhandeShift (-u)).edist_eq u v, h1, h2]

private lemma shrikhande_connected : shrikhandeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rw [← SimpleGraph.edist_ne_top_iff_reachable, shrikhande_edist_eq, shrikhande_edist_zero]
  split_ifs <;> simp

private lemma shrikhande_diam : shrikhandeGraph.diam = 2 := by
  have hed : shrikhandeGraph.ediam = 2 := by
    refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [shrikhande_edist_eq, shrikhande_edist_zero]; split_ifs <;> decide
    · have h02 : shrikhandeGraph.edist 0 (2, 0) = 2 := by
        rw [shrikhande_edist_zero]; decide
      exact h02 ▸ SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, hed, ENat.toNat_ofNat]

private def shrikhandeArray : SimpleGraph.IntersectionArray 2 where
  b i := if i.val = 0 then 6 else 3
  c i := if i.val = 0 then 1 else 2

private lemma shrikhande_isDistanceRegular_array :
    shrikhandeGraph.IsDistanceRegular 6 2 shrikhandeArray := by
  have hdeg0 : (shrikhandeGraph.neighborSet 0).ncard = 6 := by
    have hset : shrikhandeGraph.neighborSet 0 =
        ((Finset.univ.filter fun w : ZMod 4 × ZMod 4 ↦ shrikhandeAdjBool 0 w = true :
          Finset _) : Set _) := by
      ext w
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborSet, Finset.mem_filter, Finset.mem_univ,
        true_and, shrikhandeGraph_adj_iff]
    rw [hset, Set.ncard_coe_finset]; decide
  have hdist0 : ∀ w : ZMod 4 × ZMod 4, shrikhandeGraph.dist 0 w =
      if w = 0 then 0 else if shrikhandeAdjBool 0 w = true then 1 else 2 := fun w ↦ by
    rw [← Nat.cast_inj (R := ℕ∞),
      (shrikhande_connected 0 w).coe_dist_eq_edist, shrikhande_edist_zero]
    split_ifs <;> rfl
  have hshift_dist : ∀ u v : ZMod 4 × ZMod 4,
      shrikhandeGraph.dist u v = shrikhandeGraph.dist 0 (v - u) := fun u v ↦ by
    have h1 : shrikhandeShift (-u) u = 0 := add_neg_cancel u
    have h2 : shrikhandeShift (-u) v = v - u := (sub_eq_add_neg v u).symm
    rw [← (shrikhandeShift (-u)).dist_eq u v, h1, h2]
  have hshift_cnt : ∀ u v : ZMod 4 × ZMod 4, ∀ m : ℕ,
      shrikhandeGraph.neighborSphereCount u v m =
        (Finset.univ.filter fun w : ZMod 4 × ZMod 4 ↦ shrikhandeAdjBool (v - u) w = true ∧
          (if w = 0 then 0 else if shrikhandeAdjBool 0 w = true then 1 else 2) = m).card := by
    intro u v m
    have h1 : shrikhandeShift (-u) u = 0 := add_neg_cancel u
    have h2 : shrikhandeShift (-u) v = v - u := (sub_eq_add_neg v u).symm
    have hcnt' : shrikhandeGraph.neighborSphereCount u v m =
        shrikhandeGraph.neighborSphereCount 0 (v - u) m := by
      rw [← (shrikhandeShift (-u)).neighborSphereCount_eq u v m, h1, h2]
    rw [hcnt', SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1; ext w
    simp only [shrikhande_connected.mem_neighborSphereFinset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, shrikhandeGraph_adj_iff, hdist0]
  refine ⟨shrikhande_connected, fun v ↦ ?_, shrikhande_diam, ?_, ?_⟩
  · have hv0 : shrikhandeShift v 0 = v := zero_add v
    have hmap : shrikhandeGraph.neighborSet v =
        (shrikhandeShift v) '' shrikhandeGraph.neighborSet 0 := by
      rw [(shrikhandeShift v).image_neighborSet, hv0]
    rw [hmap, Set.ncard_image_of_injective _ (shrikhandeShift v).injective, hdeg0]
  · intro u v i huv
    rw [hshift_dist, hdist0] at huv
    rw [hshift_cnt]
    generalize (v - u : ZMod 4 × ZMod 4) = x at huv ⊢
    rcases x with ⟨a, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> revert huv <;> decide
  · intro u v i huv
    rw [hshift_dist, hdist0] at huv
    rw [hshift_cnt]
    generalize (v - u : ZMod 4 × ZMod 4) = x at huv ⊢
    rcases x with ⟨a, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> revert huv <;> decide

/-- **Shrikhande graph separation (`main.tex:679–721`)**: `shrikhandeGraph` is distance-regular
of diameter `2` and hence pattern polynomial, yet is neither orbit polynomial nor
distance-transitive (distinguishing `((0, 0), (2, 0))` from `((0, 0), (1, 2))` via the adjacency
of their common neighbors). -/
theorem shrikhande_isDistanceRegular_not_isOrbitPolynomial :
    shrikhandeGraph.IsDistanceRegularGraph ∧
    shrikhandeGraph.diam = 2 ∧
    IsPatternPolynomial shrikhandeGraph ∧
    ¬ IsOrbitPolynomial shrikhandeGraph ∧
    ¬ shrikhandeGraph.IsDistanceTransitive := by
  have hdr3 : shrikhandeGraph.IsDistanceRegularGraph :=
    isDistanceRegularGraph_iff_exists_intersectionArray.mpr
      ⟨6, shrikhandeArray.cast shrikhande_diam.symm,
        shrikhande_isDistanceRegular_array.cast shrikhande_diam.symm⟩
  obtain ⟨hpp, hCC_eq, hPM_eq, _⟩ := cor_A_eq_CC_of_isDistanceRegular hdr3
  have hnotOP : ¬ IsOrbitPolynomial shrikhandeGraph := by
    classical
    let _ : Fintype (Orbital (shrikhandeGraph ≃g shrikhandeGraph) (ZMod 4 × ZMod 4)) :=
      Fintype.ofFinite _
    intro hop
    have hcent_eq : (graphCoherentClosure shrikhandeGraph).toSubalgebra =
        graphCentralizerAlgebra shrikhandeGraph := by
      rw [← hCC_eq, (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer shrikhandeGraph).mp hop]
    have hmem2 : graphDistMatrix shrikhandeGraph 2 ∈
        Finset.univ.image (orbitalAdjMatrix (shrikhandeGraph ≃g shrikhandeGraph)
          (ZMod 4 × ZMod 4)) := by
      rw [← coherentStdBasis_graphCentralizerAlgebra shrikhandeGraph hcent_eq,
        ← graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial shrikhandeGraph hpp,
        hPM_eq, shrikhande_diam]
      exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    obtain ⟨ω, _, hω⟩ := Finset.mem_image.mp hmem2
    have hed20 : shrikhandeGraph.edist 0 (2, 0) = 2 := by rw [shrikhande_edist_zero]; decide
    have hed12 : shrikhandeGraph.edist 0 (1, 2) = 2 := by rw [shrikhande_edist_zero]; decide
    have h1a : orbitalAdjMatrix (shrikhandeGraph ≃g shrikhandeGraph) (ZMod 4 × ZMod 4) ω
        0 (2, 0) = 1 := by rw [hω, graphDistMatrix_apply, hed20]; simp
    have h1b : orbitalAdjMatrix (shrikhandeGraph ≃g shrikhandeGraph) (ZMod 4 × ZMod 4) ω
        0 (1, 2) = 1 := by rw [hω, graphDistMatrix_apply, hed12]; simp
    have hmem_a : ((0 : ZMod 4 × ZMod 4), (2, 0)) ∈ MulAction.orbitRel.Quotient.orbit ω := by
      by_contra hn
      rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem hn] at h1a
      exact zero_ne_one h1a
    have hmem_b : ((0 : ZMod 4 × ZMod 4), (1, 2)) ∈ MulAction.orbitRel.Quotient.orbit ω := by
      by_contra hn
      rw [orbitalAdjMatrix_def, relAdjMatrix_apply_of_notMem hn] at h1b
      exact zero_ne_one h1b
    obtain ⟨φ, hφ⟩ := Quotient.exact ((MulAction.orbitRel.Quotient.mem_orbit.mp hmem_b).trans
      (MulAction.orbitRel.Quotient.mem_orbit.mp hmem_a).symm)
    change φ • ((0 : ZMod 4 × ZMod 4), (2, 0)) = (0, (1, 2)) at hφ
    have hφ0 : φ 0 = 0 := congrArg Prod.fst hφ
    have hφ2 : φ (2, 0) = (1, 2) := congrArg Prod.snd hφ
    have hcn_mem : ∀ w : ZMod 4 × ZMod 4,
        shrikhandeGraph.Adj 0 w → shrikhandeGraph.Adj (2, 0) w →
        φ w = (0, 1) ∨ φ w = (1, 1) := fun w hw0 hw2 ↦ by
      have ha : shrikhandeGraph.Adj 0 (φ w) := by rwa [← hφ0, φ.map_adj_iff]
      have hb : shrikhandeGraph.Adj (1, 2) (φ w) := by rwa [← hφ2, φ.map_adj_iff]
      generalize φ w = y at ha hb
      rw [shrikhandeGraph_adj_iff] at ha hb
      rcases y with ⟨y1, y2⟩
      fin_cases y1 <;> fin_cases y2 <;> revert ha hb <;> decide
    have h10_0 : shrikhandeGraph.Adj 0 (1, 0) := (shrikhandeGraph_adj_iff _ _).mpr (by decide)
    have h10_2 : shrikhandeGraph.Adj (2, 0) (1, 0) := (shrikhandeGraph_adj_iff _ _).mpr (by decide)
    have h30_0 : shrikhandeGraph.Adj 0 (3, 0) := (shrikhandeGraph_adj_iff _ _).mpr (by decide)
    have h30_2 : shrikhandeGraph.Adj (2, 0) (3, 0) := (shrikhandeGraph_adj_iff _ _).mpr (by decide)
    have hne : φ (1, 0) ≠ φ (3, 0) := fun h ↦ by
      have := φ.injective h; revert this; decide
    have hadj_img : shrikhandeGraph.Adj (φ (1, 0)) (φ (3, 0)) := by
      rcases hcn_mem (1, 0) h10_0 h10_2 with h1 | h1 <;>
        rcases hcn_mem (3, 0) h30_0 h30_2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, shrikhandeGraph_adj_iff]; decide
      · rw [h1, h2, shrikhandeGraph_adj_iff]; decide
      · exact absurd (h1.trans h2.symm) hne
    have hadj_pre : shrikhandeGraph.Adj (1, 0) (3, 0) := φ.map_adj_iff.mp hadj_img
    rw [shrikhandeGraph_adj_iff] at hadj_pre
    revert hadj_pre; decide
  exact ⟨hdr3, shrikhande_diam, hpp, hnotOP,
    fun hdt ↦ hnotOP (isOrbitPolynomial_of_isDistanceTransitive hdt)⟩

/-- **Figure 1 Hierarchy Inclusions (`main.tex:679–721`)**: summary of all inclusions among the
graph classes studied in Sections 3–4 (distance-transitive, distance-regular, orbit polynomial,
pattern polynomial, distance polynomial, and connected regular). -/
theorem fig_one_hierarchy_inclusions {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (G.IsDistanceTransitive → G.IsDistanceRegularGraph) ∧
    (G.IsDistanceTransitive → IsOrbitPolynomial G) ∧
    (G.IsDistanceRegularGraph → IsPatternPolynomial G) ∧
    (IsOrbitPolynomial G → IsPatternPolynomial G) ∧
    (IsPatternPolynomial G → IsDistancePolynomial G) ∧
    (IsDistancePolynomial G → G.Connected ∧ ∃ k : ℕ, G.IsRegularOfDegree k) :=
  ⟨isDistanceRegularGraph_of_isDistanceTransitive,
    isOrbitPolynomial_of_isDistanceTransitive,
    fun h ↦ (cor_A_eq_CC_of_isDistanceRegular h).1,
    isPatternPolynomial_of_isOrbitPolynomial,
    cor_ppdp_isDistancePolynomial_of_isPatternPolynomial G,
    obs_dp_connected_regular⟩

end ShrikhandeAndHierarchy

end Papers.arxiv_1106_4745
