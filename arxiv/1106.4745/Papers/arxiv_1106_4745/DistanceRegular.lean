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
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.Properties

import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
import Papers.arxiv_1106_4745.PatternMatrices

/-!
# Distance-Transitive and Distance-Regular Graphs (`arXiv:1106.4745`, §4 Part 3)

Formalizes the distance-transitive and distance-regular theory in Section 4
of A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs* (`arXiv:1106.4745v1`),
under standard Lean axioms on canonical `SimpleGraph.IsDistanceRegularGraph`:

* Distance-transitive graphs: Remark 4.7 (`rem_orb`), Lemma 4.8
  (`isOrbitPolynomial_of_isDistanceTransitive`), the hierarchy chain
  (`isDistanceTransitive_implies_chain`), and the prime-order vertex-transitive non-DRG
  circulant witness on `ZMod 7` (`exists_prime_isVertexTransitive_not_isDistanceTransitive`).
* Distance-regular graphs: distance and intersection-array equivalences
  (`isDistanceRegularGraph_iff_dist`, `isDistanceRegularGraph_iff_exists_intersectionArray`),
  distance-transitivity implication (`isDistanceRegularGraph_of_isDistanceTransitive`), the
  three-term recurrence (`distMatrix_one_mul_distMatrix_of_isDistanceRegular`), Damerell's Theorem
  4.11 (`thm_dis_damerell`), and Corollary 4.12
  (`cor_A_eq_CC_of_isDistanceRegular`, `adjMatrix_mem_graphPatternMatrices_of_isDistanceRegular`).

Complements, the Shrikhande graph separation, and Figure 1 hierarchy inclusions are formalized in
`Papers/arxiv-1106.4745/DistanceRegularSeparations.lean`.

## Source correspondence

* `main.tex` lines 588–618, 641–663 (Remark 4.7, Lemma 4.8,
  Theorem 4.11, Corollary 4.12).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Shared Distance-Matrix Helpers and Distance-Transitivity -/

section DistanceTransitive
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma graphDistMatrix_apply_eq_one_iff {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (u v : V) : graphDistMatrix G k u v = 1 ↔ G.dist u v = k := by
  rw [graphDistMatrix_apply_of_connected hconn]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hd ↦ absurd hd h⟩

omit [Fintype V] in
private lemma isZeroOneMatrix_graphDistMatrix (G : SimpleGraph V) (k : ℕ) :
    IsZeroOneMatrix (graphDistMatrix G k) := fun u v ↦ by
  rw [graphDistMatrix_apply]; split_ifs <;> simp

omit [Fintype V] in
private lemma graphDistMatrix_ne_zero_of_le_diam {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (hk : k ≤ G.diam) : graphDistMatrix G k ≠ 0 := fun h0 ↦ by
  obtain ⟨u, v, huv⟩ := hconn.exists_dist_eq_of_le_diam hk
  exact one_ne_zero
    (((graphDistMatrix_apply_eq_one_iff hconn k u v).mpr huv).symm.trans
      (congr_fun (congr_fun h0 u) v))

omit [Fintype V] in
private lemma areHadamardDisjoint_graphDistMatrix (G : SimpleGraph V) {i j : ℕ} (hij : i ≠ j) :
    AreHadamardDisjoint (graphDistMatrix G i) (graphDistMatrix G j) := by
  rw [areHadamardDisjoint_iff]; ext u v
  rw [Matrix.hadamard_apply, Matrix.zero_apply, graphDistMatrix_apply, graphDistMatrix_apply]
  split_ifs with h1 h2
  · exact absurd (Nat.cast_injective (h1.symm.trans h2)) hij
  · simp only [mul_zero]
  · simp only [zero_mul]
  · simp only [mul_zero]

omit [Fintype V] in
private lemma sum_graphDistMatrix_eq_allOnes [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∑ i : Fin (G.diam + 1), graphDistMatrix G i.val = allOnes V ℂ := by
  have hsum := hconn.sum_distMatrix rfl
  ext u v
  have huv := congrArg (algebraMap ℝ ℂ) (congr_fun (congr_fun hsum u) v)
  rw [Matrix.sum_apply, map_sum, Matrix.of_apply, map_one] at huv
  rw [Matrix.sum_apply, allOnes_apply, ← huv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [graphDistMatrix_def, Matrix.map_apply]

omit [Fintype V] in
private lemma graphDistMatrix_injective_on_fin {G : SimpleGraph V} (hconn : G.Connected) :
    Function.Injective (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) := fun i j heq ↦ by
  obtain ⟨u, v, huv⟩ := hconn.exists_dist_eq_of_le_diam (Nat.lt_succ_iff.mp i.isLt)
  have hi := (graphDistMatrix_apply_eq_one_iff hconn i.val u v).mpr huv
  have hj := (graphDistMatrix_apply_eq_one_iff hconn j.val u v).mp
    ((congr_fun (congr_fun heq u) v).symm.trans hi)
  exact Fin.ext (huv.symm.trans hj)

omit [Fintype V] in
private lemma graphDistMatrix_eq_zero_of_diam_lt [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : G.diam < k) : graphDistMatrix G k = 0 := by
  have _ : Nonempty V := hconn.nonempty
  ext x y; rw [graphDistMatrix_apply_of_connected hconn, Matrix.zero_apply]
  have hle := SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp hconn) (u := x) (v := y)
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hle) (not_le_of_gt hk)

/-- Every finite distance-transitive graph satisfies `G.IsDistanceRegularGraph`
(`main.tex:650`). -/
theorem isDistanceRegularGraph_of_isDistanceTransitive {G : SimpleGraph V}
    (hdt : G.IsDistanceTransitive) : G.IsDistanceRegularGraph := by
  classical
  rw [SimpleGraph.isDistanceRegularGraph_iff]
  refine ⟨hdt.connected.nonempty, hdt.connected, fun i j d ↦ ?_⟩
  by_cases hex : ∃ x₀ y₀ : V, G.edist x₀ y₀ = d
  · obtain ⟨x₀, y₀, hxy₀⟩ := hex
    refine ⟨(G.distSphereFinset x₀ i ∩ G.distSphereFinset y₀ j).card, fun x y hxy ↦ ?_⟩
    obtain ⟨φ, hφx, hφy⟩ := hdt.2 (hxy₀.trans hxy.symm)
    rw [← hφx, ← hφy, ← φ.distSphereFinset_map, ← φ.distSphereFinset_map, ← Finset.map_inter,
      Finset.card_map]
  · refine ⟨0, fun x y hxy ↦ absurd ⟨x, y, hxy⟩ hex⟩

omit [Fintype V] in
private lemma orbitalAdjMatrix_eq_graphDistMatrix_of_pair {G : SimpleGraph V}
    (hdt : G.IsDistanceTransitive) (x y : V) :
    orbitalAdjMatrix (G ≃g G) V
        (Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y)) =
      graphDistMatrix G (G.dist x y) := by
  classical
  ext u v
  rw [orbitalAdjMatrix_def, relAdjMatrix_apply, graphDistMatrix_apply_of_connected hdt.connected]
  have hiff : (u, v) ∈ MulAction.orbitRel.Quotient.orbit
      (Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y)) ↔
      G.dist u v = G.dist x y := by
    rw [MulAction.orbitRel.Quotient.mem_orbit]
    constructor
    · intro h; obtain ⟨φ, hφ⟩ := Quotient.exact h
      have h1 : φ x = u := congrArg Prod.fst hφ
      have h2 : φ y = v := congrArg Prod.snd hφ
      rw [← h1, ← h2, φ.dist_eq x y]
    · intro h
      have hed : G.edist x y = G.edist u v := by
        rw [← (hdt.connected x y).coe_dist_eq_edist, ← (hdt.connected u v).coe_dist_eq_edist, h]
      obtain ⟨φ, hx, hy⟩ := hdt.2 hed
      exact Quotient.sound ⟨φ, Prod.ext hx hy⟩
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.mp h1) h2 |
    exact absurd (hiff.mpr h2) h1

omit [Fintype V] in
private lemma orbitalAdjMatrix_eq_graphDistMatrix_of_dt [Finite V] {G : SimpleGraph V}
    (hdt : G.IsDistanceTransitive) (ω : Orbital (G ≃g G) V) :
    ∃! k : ℕ, k ≤ G.diam ∧ orbitalAdjMatrix (G ≃g G) V ω = graphDistMatrix G k := by
  classical
  have _ : Nonempty V := hdt.connected.nonempty
  obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
  have hmk : Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y) = ω :=
    MulAction.orbitRel.Quotient.mem_orbit.mp hxy
  refine ⟨G.dist x y, ⟨SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp hdt.connected), ?_⟩, ?_⟩
  · rw [← hmk]; exact orbitalAdjMatrix_eq_graphDistMatrix_of_pair hdt x y
  · rintro k ⟨_, hk⟩
    have h1 : orbitalAdjMatrix (G ≃g G) V ω x y = 1 := by
      rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
    rw [hk, graphDistMatrix_apply_eq_one_iff hdt.connected] at h1
    exact h1.symm

omit [Fintype V] in
private lemma graphDistMatrix_eq_orbitalAdjMatrix_of_dt {G : SimpleGraph V}
    (hdt : G.IsDistanceTransitive) {k : ℕ} (hk : k ≤ G.diam) :
    ∃ ω : Orbital (G ≃g G) V, graphDistMatrix G k = orbitalAdjMatrix (G ≃g G) V ω := by
  obtain ⟨u, v, huv⟩ := hdt.connected.exists_dist_eq_of_le_diam hk
  exact ⟨Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (u, v),
    by rw [orbitalAdjMatrix_eq_graphDistMatrix_of_pair hdt u v, huv]⟩

omit [Fintype V] in
private lemma permRank_eq_diam_add_one_of_dt [Finite V] {G : SimpleGraph V}
    (hdt : G.IsDistanceTransitive) : permRank (G ≃g G) V = G.diam + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  have himg : Finset.univ.image (orbitalAdjMatrix (G ≃g G) V) =
      Finset.univ.image (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) := by
    ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ω, rfl⟩
      obtain ⟨k, hk, _⟩ := orbitalAdjMatrix_eq_graphDistMatrix_of_dt hdt ω
      exact ⟨⟨k, Nat.lt_succ_of_le hk.1⟩, hk.2.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨ω, hω⟩ := graphDistMatrix_eq_orbitalAdjMatrix_of_dt hdt (Nat.lt_succ_iff.mp i.isLt)
      exact ⟨ω, hω.symm⟩
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (orbitalAdjMatrix_injective G),
    Finset.card_image_of_injective _ (graphDistMatrix_injective_on_fin hdt.connected),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin] at hc
  rw [permRank_def, Nat.card_eq_fintype_card, hc]

section WithDecidableEq
variable [DecidableEq V]

private lemma adjacencyAlgebra_eq_centralizer_of_dt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdt : G.IsDistanceTransitive) :
    G.adjacencyAlgebra ℂ = graphCentralizerAlgebra G := by
  have _ : Nonempty V := hdt.connected.nonempty
  have hle : (G.adjacencyAlgebra ℂ).toSubmodule ≤ (graphCentralizerAlgebra G).toSubmodule := by
    change G.adjacencyAlgebra ℂ ≤ graphCentralizerAlgebra G
    rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact adjMatrix_mem_graphCentralizerAlgebra G
  have hdiam_le : G.diam + 1 ≤ Module.finrank ℂ (G.adjacencyAlgebra ℂ) :=
    (eq_ell_diam_add_one_le_finrank_le_card hdt.connected).1
  have hle_rank := Submodule.finrank_mono hle
  rw [Subalgebra.finrank_toSubmodule, Subalgebra.finrank_toSubmodule,
    finrank_graphCentralizerAlgebra_eq_permRank, permRank_eq_diam_add_one_of_dt hdt] at hle_rank
  have hfr : Module.finrank ℂ (G.adjacencyAlgebra ℂ).toSubmodule =
      Module.finrank ℂ (graphCentralizerAlgebra G).toSubmodule := by
    rw [Subalgebra.finrank_toSubmodule, Subalgebra.finrank_toSubmodule,
      finrank_graphCentralizerAlgebra_eq_permRank, permRank_eq_diam_add_one_of_dt hdt]
    omega
  exact Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfr)

/-- **Remark `rem:orb` (`main.tex:596–603`)**: for a finite distance-transitive graph `G`,
(a) orbital adjacency matrices and distance matrices coincide,
`permRank (G ≃g G) V = G.diam + 1`;
(b) `dim_ℂ A(G) = G.diam + 1` and the orbital adjacency matrices form a basis of `A(G)`. -/
theorem rem_orb {G : SimpleGraph V} [DecidableRel G.Adj] (hdt : G.IsDistanceTransitive) :
    (∀ ω : Orbital (G ≃g G) V,
      ∃! k : ℕ, k ≤ G.diam ∧ orbitalAdjMatrix (G ≃g G) V ω = graphDistMatrix G k) ∧
    (∀ k ≤ G.diam,
      ∃ ω : Orbital (G ≃g G) V, graphDistMatrix G k = orbitalAdjMatrix (G ≃g G) V ω) ∧
    permRank (G ≃g G) V = G.diam + 1 ∧
    Module.finrank ℂ (G.adjacencyAlgebra ℂ) = G.diam + 1 ∧
    LinearIndependent ℂ (orbitalAdjMatrix (G ≃g G) V) ∧
    Submodule.span ℂ (Set.range (orbitalAdjMatrix (G ≃g G) V)) =
      (G.adjacencyAlgebra ℂ).toSubmodule := by
  classical
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  have heq := adjacencyAlgebra_eq_centralizer_of_dt hdt
  have hpr := permRank_eq_diam_add_one_of_dt hdt
  have hli : LinearIndependent ℂ (orbitalAdjMatrix (G ≃g G) V) := by
    refine linearIndependent_of_sum_allOnes (fun ω ↦ ?_) (fun ω h0 ↦ ?_)
      (sum_orbitalAdjMatrix_eq_allOnes G)
    · rw [orbitalAdjMatrix_def]; exact isZeroOneMatrix_relAdjMatrix _
    · obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
      have h1 : orbitalAdjMatrix (G ≃g G) V ω x y = 1 := by
        rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
      exact one_ne_zero (h1.symm.trans (congr_fun (congr_fun h0 x) y))
  have hsub : Submodule.span ℂ (Set.range (orbitalAdjMatrix (G ≃g G) V)) ≤
      (G.adjacencyAlgebra ℂ).toSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨ω, rfl⟩
    change orbitalAdjMatrix (G ≃g G) V ω ∈ G.adjacencyAlgebra ℂ
    rw [heq]
    exact orbitalAdjMatrix_mem_graphCentralizerAlgebra G ω
  have hfin_span : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (orbitalAdjMatrix (G ≃g G) V))) = G.diam + 1 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.span hli), ← Nat.card_eq_fintype_card,
      ← permRank_def, hpr]
  have hfin_alg : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = G.diam + 1 := by
    rw [heq, finrank_graphCentralizerAlgebra_eq_permRank, hpr]
  exact ⟨orbitalAdjMatrix_eq_graphDistMatrix_of_dt hdt,
    fun _ hk ↦ graphDistMatrix_eq_orbitalAdjMatrix_of_dt hdt hk,
    hpr, hfin_alg, hli, Submodule.eq_of_le_of_finrank_eq hsub (hfin_span.trans hfin_alg.symm)⟩

/-- **Lemma `lem:dis` (`main.tex:608–610`)**: every finite distance-transitive graph is orbit
polynomial. -/
theorem isOrbitPolynomial_of_isDistanceTransitive {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdt : G.IsDistanceTransitive) : IsOrbitPolynomial G :=
  (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mpr
    (adjacencyAlgebra_eq_centralizer_of_dt hdt)

/-- Hierarchy chain (`main.tex:615–617`): every finite distance-transitive graph is orbit
polynomial, pattern polynomial, and distance polynomial. -/
theorem isDistanceTransitive_implies_chain {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdt : G.IsDistanceTransitive) :
    IsOrbitPolynomial G ∧ IsPatternPolynomial G ∧ IsDistancePolynomial G := by
  have _ : Nonempty V := hdt.connected.nonempty
  have hop := isOrbitPolynomial_of_isDistanceTransitive hdt
  have hpp := isPatternPolynomial_of_isOrbitPolynomial hop
  exact ⟨hop, hpp, cor_ppdp_isDistancePolynomial_of_isPatternPolynomial G hpp⟩

end WithDecidableEq

private def circ7AdjBool (u v : ZMod 7) : Bool :=
  u != v && (let d := v - u; d == 1 || d == 2 || d == 5 || d == 6)

private lemma circ7_adj_iff (u v : ZMod 7) :
    (SimpleGraph.circulantGraph ({(1 : ZMod 7), 2, 5, 6} : Set (ZMod 7))).Adj u v ↔
      circ7AdjBool u v = true := by
  rw [SimpleGraph.circulantGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, circ7AdjBool, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  have hneg : ∀ d : ZMod 7, (-d = 1 ∨ -d = 2 ∨ -d = 5 ∨ -d = 6) ↔
      (d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6) := by decide
  rw [show u - v = -(v - u) from (neg_sub v u).symm, hneg (v - u), or_self]
  simp only [or_assoc]

/-- Converse failure (`main.tex:612–614`): the connected circulant graph on `ZMod 7` with
connection set `{1, 2, 5, 6}` has prime order `7`, is vertex-transitive and hence orbit
polynomial, yet is neither distance-regular nor distance-transitive. -/
theorem exists_prime_isVertexTransitive_not_isDistanceTransitive :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fact (Fintype.card V).Prime)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsVertexTransitive ∧ IsOrbitPolynomial G ∧
        ¬ G.IsDistanceRegularGraph ∧ ¬ G.IsDistanceTransitive := by
  let G : SimpleGraph (ZMod 7) := SimpleGraph.circulantGraph ({1, 2, 5, 6} : Set (ZMod 7))
  let _ : DecidableRel G.Adj :=
    fun u v ↦ decidable_of_iff (circ7AdjBool u v = true) (circ7_adj_iff u v).symm
  have hprime : (Fintype.card (ZMod 7)).Prime := by rw [ZMod.card]; decide
  let _ : Fact (Fintype.card (ZMod 7)).Prime := ⟨hprime⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : ZMod 7, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ((circ7_adj_iff 0 1).mpr (by decide))
      · exact SimpleGraph.Adj.reachable ((circ7_adj_iff 0 2).mpr (by decide))
      · exact (SimpleGraph.Adj.reachable ((circ7_adj_iff 0 2).mpr (by decide))).trans
          (SimpleGraph.Adj.reachable ((circ7_adj_iff 2 3).mpr (by decide)))
      · exact (SimpleGraph.Adj.reachable ((circ7_adj_iff 0 5).mpr (by decide))).trans
          (SimpleGraph.Adj.reachable ((circ7_adj_iff 5 4).mpr (by decide)))
      · exact SimpleGraph.Adj.reachable ((circ7_adj_iff 0 5).mpr (by decide))
      · exact SimpleGraph.Adj.reachable ((circ7_adj_iff 0 6).mpr (by decide))
    exact (h0 u).symm.trans (h0 v)
  have hvt : G.IsVertexTransitive := SimpleGraph.circulantGraph_isVertexTransitive _
  have hop : IsOrbitPolynomial G :=
    isOrbitPolynomial_of_connected_isVertexTransitive_prime_card G hprime hconn hvt
  have hed01 : G.edist 0 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr ((circ7_adj_iff 0 1).mpr (by decide))
  have hed02 : G.edist 0 2 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr ((circ7_adj_iff 0 2).mpr (by decide))
  have hcard1 : (G.distSphereFinset 0 1 ∩ G.distSphereFinset 1 1).card = 2 := by
    have hfilt : G.distSphereFinset 0 1 ∩ G.distSphereFinset 1 1 =
        Finset.univ.filter fun w : ZMod 7 ↦ circ7AdjBool 0 w && circ7AdjBool 1 w := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_distSphereFinset, Nat.cast_one,
        SimpleGraph.edist_eq_one_iff_adj, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true]
      rw [circ7_adj_iff 0 w, circ7_adj_iff 1 w]
    rw [hfilt]; decide
  have hcard2 : (G.distSphereFinset 0 1 ∩ G.distSphereFinset 2 1).card = 1 := by
    have hfilt : G.distSphereFinset 0 1 ∩ G.distSphereFinset 2 1 =
        Finset.univ.filter fun w : ZMod 7 ↦ circ7AdjBool 0 w && circ7AdjBool 2 w := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_distSphereFinset, Nat.cast_one,
        SimpleGraph.edist_eq_one_iff_adj, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true]
      rw [circ7_adj_iff 0 w, circ7_adj_iff 2 w]
    rw [hfilt]; decide
  have hndrg : ¬ G.IsDistanceRegularGraph := fun hdr ↦ by
    obtain ⟨p, hp⟩ := hdr.exists_card_inter_distSphereFinset_eq 1 1 1
    have hp1 := hp 0 1 hed01
    have hp2 := hp 0 2 hed02
    omega
  exact ⟨ZMod 7, inferInstance, inferInstance, inferInstance, G, inferInstance,
    hconn, hvt, hop, hndrg, fun hdt ↦ hndrg (isDistanceRegularGraph_of_isDistanceTransitive hdt)⟩

end DistanceTransitive

/-! ### Distance-Regular Graphs, 3-Term Recurrence, Damerell's Theorem, and `cor:A=CC` -/

section DistanceRegularAndDamerell
variable {V : Type*} [Fintype V]

/-- Equivalence between `G.IsDistanceRegularGraph` and the `G.dist` sphere-intersection
characterization. -/
theorem isDistanceRegularGraph_iff_dist {G : SimpleGraph V} :
    G.IsDistanceRegularGraph ↔
      G.Connected ∧ ∀ i j k : ℕ, ∃ p : ℕ, ∀ u v : V, G.dist u v = k →
        (Finset.univ.filter fun w : V ↦ G.dist u w = i ∧ G.dist v w = j).card = p := by
  classical
  rw [SimpleGraph.isDistanceRegularGraph_iff]
  constructor
  · rintro ⟨_, hconn, hparam⟩
    refine ⟨hconn, fun i j k ↦ ?_⟩
    obtain ⟨p, hp⟩ := hparam i j k
    refine ⟨p, fun u v huv ↦ ?_⟩
    have hed : G.edist u v = (k : ℕ∞) := by
      rw [← (hconn u v).coe_dist_eq_edist, huv]
    have hfilt : (Finset.univ.filter fun w : V ↦ G.dist u w = i ∧ G.dist v w = j) =
        G.distSphereFinset u i ∩ G.distSphereFinset v j := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        hconn.mem_distSphereFinset_iff]
    rw [hfilt]; exact hp u v hed
  · rintro ⟨hconn, hparam⟩
    refine ⟨hconn.nonempty, hconn, fun i j d ↦ ?_⟩
    obtain ⟨p, hp⟩ := hparam i j d
    refine ⟨p, fun x y hxy ↦ ?_⟩
    have hd : G.dist x y = d := by
      have h' := (hconn x y).coe_dist_eq_edist.trans hxy
      exact_mod_cast h'
    have hfilt : G.distSphereFinset x i ∩ G.distSphereFinset y j =
        Finset.univ.filter fun w : V ↦ G.dist x w = i ∧ G.dist y w = j := by
      ext w
      simp only [Finset.mem_inter, hconn.mem_distSphereFinset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [hfilt]; exact hp x y hd

/-- **Three-term recurrence (`main.tex:655–659`)**: in a distance-regular graph
`G.IsDistanceRegular k G.diam arr`, for all `1 ≤ i`,
`A_1 * A_i = b_{i-1} A_{i-1} + a_i A_i + c_{i+1} A_{i+1}`. -/
theorem distMatrix_one_mul_distMatrix_of_isDistanceRegular {G : SimpleGraph V}
    {k : ℕ} {arr : SimpleGraph.IntersectionArray G.diam}
    (hG : G.IsDistanceRegular k G.diam arr) {i : ℕ} (hi : 1 ≤ i) :
    graphDistMatrix G 1 * graphDistMatrix G i =
      (arr.bVal (i - 1) : ℂ) • graphDistMatrix G (i - 1) +
        (arr.aVal k i : ℂ) • graphDistMatrix G i +
        (arr.cVal (i + 1) : ℂ) • graphDistMatrix G (i + 1) := by
  classical
  ext u v
  have hmul : (graphDistMatrix G 1 * graphDistMatrix G i) u v =
      (G.neighborSphereCount v u i : ℂ) := by
    have hre := congrArg (algebraMap ℝ ℂ) (G.distMatrix_one_mul_apply i u v)
    simp only [Matrix.mul_apply, map_sum, map_mul] at hre
    simp only [Matrix.mul_apply, graphDistMatrix_def, Matrix.map_apply]
    exact hre
  rw [hmul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    graphDistMatrix_apply_of_connected hG.connected (i - 1),
    graphDistMatrix_apply_of_connected hG.connected i,
    graphDistMatrix_apply_of_connected hG.connected (i + 1)]
  have hduv : G.dist v u = G.dist u v := G.dist_comm (u := v) (v := u)
  by_cases h1 : G.dist u v = i - 1
  · have hb := hG.bVal_spec (u := v) (v := u) (l := i - 1) (hduv.trans h1)
    rw [Nat.sub_add_cancel hi] at hb
    simp only [h1, ↓reduceIte, mul_one, show i - 1 ≠ i by omega, show i - 1 ≠ i + 1 by omega,
      mul_zero, add_zero, hb]
  · by_cases h2 : G.dist u v = i
    · have ha := hG.aVal_spec (u := v) (v := u) (l := i) (hduv.trans h2)
      simp only [h2, ↓reduceIte, show i ≠ i - 1 by omega, mul_zero, zero_add, mul_one,
        show i ≠ i + 1 by omega, add_zero, ha]
    · by_cases h3 : G.dist u v = i + 1
      · have hc := hG.cVal_spec (u := v) (v := u) (l := i + 1) (by omega) (hduv.trans h3)
        simp only [Nat.add_sub_cancel] at hc
        simp only [h3, ↓reduceIte, show i + 1 ≠ i - 1 by omega, show i + 1 ≠ i by omega,
          mul_zero, zero_add, mul_one, hc]
      · have hzero : G.neighborSphereCount v u i = 0 := by
          rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [hG.connected.mem_neighborSphereFinset_iff] at hw
          rcases hw.1.diff_dist_adj (u := v) with hd | hd | hd <;> rw [hd, hduv] at hw <;> omega
        simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero, hzero, Nat.cast_zero]

private lemma cVal_pos_of_isDistanceRegular {G : SimpleGraph V} {k : ℕ}
    {arr : SimpleGraph.IntersectionArray G.diam} (hG : G.IsDistanceRegular k G.diam arr)
    {i : ℕ} (hi : i < G.diam) : 0 < arr.cVal (i + 1) := by
  obtain ⟨u, v, huv⟩ := hG.connected.exists_dist_eq_of_le_diam hi
  rw [← hG.cVal_spec (u := u) (v := v) (l := i + 1) (by omega) huv, Nat.add_sub_cancel]
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  have hlen : p.reverse.length = i + 1 := by rw [SimpleGraph.Walk.length_reverse, hp, huv]
  cases hr : p.reverse with
  | nil => rw [hr] at hlen; simp at hlen
  | @cons _ w _ hadj q =>
    have hq_len : q.length = i := by
      have := congrArg SimpleGraph.Walk.length hr
      rw [SimpleGraph.Walk.length_cons, hlen] at this; omega
    have hle1 : G.dist u w ≤ i := by
      have hd := SimpleGraph.dist_le q.reverse
      rwa [SimpleGraph.Walk.length_reverse, hq_len] at hd
    have htri : G.edist u v ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
    rw [← (hG.connected u v).coe_dist_eq_edist, ← (hG.connected u w).coe_dist_eq_edist,
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm, huv] at htri
    have hle2 : i + 1 ≤ G.dist u w + 1 := by exact_mod_cast htri
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨w, hadj, (hG.connected.mem_distSphere_iff).mpr (by omega)⟩

private lemma graphDistMatrix_mem_adjacencyAlgebra_of_isDistanceRegular [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {arr : SimpleGraph.IntersectionArray G.diam}
    (hG : G.IsDistanceRegular k G.diam arr) :
    ∀ i ≤ G.diam, graphDistMatrix G i ∈ G.adjacencyAlgebra ℂ := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases i with _ | _ | i
    · rw [graphDistMatrix_zero]; exact (G.adjacencyAlgebra ℂ).one_mem
    · rw [graphDistMatrix_one]; exact G.adjMatrix_mem_adjacencyAlgebra ℂ
    · have hrec := distMatrix_one_mul_distMatrix_of_isDistanceRegular hG (by omega : 1 ≤ i + 1)
      have hcne : (arr.cVal (i + 2) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (cVal_pos_of_isDistanceRegular hG (by omega : i + 1 < G.diam)).ne'
      have hmul : (arr.cVal (i + 2) : ℂ) • graphDistMatrix G (i + 2) =
          graphDistMatrix G 1 * graphDistMatrix G (i + 1) -
            (arr.bVal i : ℂ) • graphDistMatrix G i -
            (arr.aVal k (i + 1) : ℂ) • graphDistMatrix G (i + 1) := by
        rw [hrec]; simp only [Nat.add_sub_cancel]; abel
      have hmem : (arr.cVal (i + 2) : ℂ) • graphDistMatrix G (i + 2) ∈
          G.adjacencyAlgebra ℂ := by
        rw [hmul]
        refine (G.adjacencyAlgebra ℂ).sub_mem ((G.adjacencyAlgebra ℂ).sub_mem ?_ ?_) ?_
        · exact (G.adjacencyAlgebra ℂ).mul_mem
            (by rw [graphDistMatrix_one]; exact G.adjMatrix_mem_adjacencyAlgebra ℂ)
            (ih (i + 1) (by omega) (by omega))
        · exact (G.adjacencyAlgebra ℂ).smul_mem (ih i (by omega) (by omega)) _
        · exact (G.adjacencyAlgebra ℂ).smul_mem (ih (i + 1) (by omega) (by omega)) _
      have heq : graphDistMatrix G (i + 2) = ((arr.cVal (i + 2) : ℂ)⁻¹) •
          ((arr.cVal (i + 2) : ℂ) • graphDistMatrix G (i + 2)) := by
        rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [heq]; exact (G.adjacencyAlgebra ℂ).smul_mem hmem _

private lemma span_graphDistMatrix_eq_adjacencyAlgebra_of_dr [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {arr : SimpleGraph.IntersectionArray G.diam}
    (hG : G.IsDistanceRegular k G.diam arr) :
    Submodule.span ℂ (Set.range fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) =
      (G.adjacencyAlgebra ℂ).toSubmodule := by
  have _ : Nonempty V := hG.connected.nonempty
  let S := Submodule.span ℂ (Set.range fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val)
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact graphDistMatrix_mem_adjacencyAlgebra_of_isDistanceRegular hG i.val
      (Nat.lt_succ_iff.mp i.isLt)
  · have hmem_S : ∀ i ≤ G.diam, graphDistMatrix G i ∈ S := fun i hi ↦
      Submodule.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    have hA1_mem : G.adjMatrix ℂ ∈ S := by
      rcases Nat.eq_zero_or_pos G.diam with hd0 | hdpos
      · have h0 : G.adjMatrix ℂ = 0 := by
          ext u v; rw [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]
          have hle := SimpleGraph.dist_le_diam
            (SimpleGraph.connected_iff_ediam_ne_top.mp hG.connected) (u := u) (v := v)
          have huv : u = v := hG.connected.dist_eq_zero_iff.mp (by omega)
          subst huv; simp
        rw [h0]; exact S.zero_mem
      · rw [← graphDistMatrix_one]; exact hmem_S 1 hdpos
    have hmul_S : ∀ M ∈ S, G.adjMatrix ℂ * M ∈ S := fun M hM ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_)
        (fun c x _ hx ↦ ?_) hM
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · rw [hi0, graphDistMatrix_zero, Matrix.mul_one]; exact hA1_mem
        · rw [← graphDistMatrix_one, distMatrix_one_mul_distMatrix_of_isDistanceRegular hG hipos]
          refine S.add_mem (S.add_mem (S.smul_mem _ (hmem_S _ (by omega)))
            (S.smul_mem _ (hmem_S _ (Nat.lt_succ_iff.mp i.isLt)))) ?_
          by_cases hlt : i.val < G.diam
          · exact S.smul_mem _ (hmem_S _ hlt)
          · rw [arr.cVal_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]; exact S.zero_mem
      · rw [Matrix.mul_add]; exact S.add_mem hx hy
      · rw [Matrix.mul_smul]; exact S.smul_mem c hx
    have hpow_S : ∀ m : ℕ, (G.adjMatrix ℂ) ^ m ∈ S := fun m ↦ by
      induction m with
      | zero => rw [pow_zero, ← graphDistMatrix_zero G]; exact hmem_S 0 (Nat.zero_le _)
      | succ m ih => rw [pow_succ']; exact hmul_S _ ih
    intro M hM
    rw [Subalgebra.mem_toSubmodule, G.mem_adjacencyAlgebra_iff_exists_polynomial] at hM
    obtain ⟨p, rfl⟩ := hM
    rw [Polynomial.aeval_eq_sum_range]
    exact S.sum_mem fun m _ ↦ S.smul_mem _ (hpow_S m)

/-- **Damerell's Theorem 4.11 (`main.tex:655–659`, intersection-array form)**: for a
finite distance-regular graph `G.IsDistanceRegular k G.diam arr`, the distance matrices
`A_0, ..., A_d` form a `ℂ`-linear basis of `G.adjacencyAlgebra ℂ`, so
`dim_ℂ A(G) = G.diam + 1`. -/
theorem thm_dis_damerell_of_intersectionArray [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {arr : SimpleGraph.IntersectionArray G.diam}
    (hG : G.IsDistanceRegular k G.diam arr) :
    (∀ i ≤ G.diam, graphDistMatrix G i ∈ G.adjacencyAlgebra ℂ) ∧
    LinearIndependent ℂ (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) ∧
    Submodule.span ℂ (Set.range fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) =
      (G.adjacencyAlgebra ℂ).toSubmodule ∧
    Module.finrank ℂ (G.adjacencyAlgebra ℂ) = G.diam + 1 := by
  have hli : LinearIndependent ℂ (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) :=
    linearIndependent_of_sum_allOnes (fun i ↦ isZeroOneMatrix_graphDistMatrix G i.val)
      (fun i ↦ graphDistMatrix_ne_zero_of_le_diam hG.connected (Nat.lt_succ_iff.mp i.isLt))
      (sum_graphDistMatrix_eq_allOnes hG.connected)
  have hspan := span_graphDistMatrix_eq_adjacencyAlgebra_of_dr hG
  have hfin : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = G.diam + 1 := by
    rw [← Subalgebra.finrank_toSubmodule, ← hspan,
      Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]
  exact ⟨graphDistMatrix_mem_adjacencyAlgebra_of_isDistanceRegular hG, hli, hspan, hfin⟩

/-- Equivalence between `G.IsDistanceRegularGraph` and
`∃ k arr, G.IsDistanceRegular k G.diam arr` (`main.tex:643–648`). -/
theorem isDistanceRegularGraph_iff_exists_intersectionArray {G : SimpleGraph V} :
    G.IsDistanceRegularGraph ↔ ∃ k arr, G.IsDistanceRegular k G.diam arr := by
  classical
  rw [isDistanceRegularGraph_iff_dist]
  constructor
  · rintro ⟨hconn, hparam⟩
    obtain ⟨k, hk⟩ := hparam 1 1 0
    let hb := fun i : Fin G.diam ↦ hparam (i.val + 1) 1 i.val
    let hc := fun i : Fin G.diam ↦ hparam i.val 1 (i.val + 1)
    refine ⟨k, ⟨fun i ↦ (hb i).choose, fun i ↦ (hc i).choose⟩,
      ⟨hconn, fun v ↦ ?_, rfl, ?_, ?_⟩⟩
    · have hset : G.neighborSet v = ((Finset.univ.filter fun w : V ↦
          G.dist v w = 1 ∧ G.dist v w = 1 : Finset V) : Set V) := by
        ext w; simp [SimpleGraph.dist_eq_one_iff_adj]
      rw [hset, Set.ncard_coe_finset]; exact hk v v SimpleGraph.dist_self
    · intro u v i huv
      rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset]
      have hfilt : G.neighborSphereFinset u v i.val =
          Finset.univ.filter fun w : V ↦ G.dist u w = i.val ∧ G.dist v w = 1 := by
        ext w; simp only [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj, and_comm]
      rw [hfilt]; exact (hc i).choose_spec u v huv
    · intro u v i huv
      rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset]
      have hfilt : G.neighborSphereFinset u v (i.val + 1) =
          Finset.univ.filter fun w : V ↦ G.dist u w = i.val + 1 ∧ G.dist v w = 1 := by
        ext w; simp only [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj, and_comm]
      rw [hfilt]; exact (hb i).choose_spec u v huv
  · rintro ⟨k, arr, hG⟩
    have _ : Nonempty V := hG.connected.nonempty
    refine ⟨hG.connected, fun i j l ↦ ?_⟩
    by_cases hl : l ≤ G.diam
    · obtain ⟨u₀, v₀, huv₀⟩ := hG.connected.exists_dist_eq_of_le_diam hl
      have hspan := span_graphDistMatrix_eq_adjacencyAlgebra_of_dr hG
      have hprod_mem : graphDistMatrix G i * graphDistMatrix G j ∈
          (G.adjacencyAlgebra ℂ).toSubmodule := by
        by_cases hi : i ≤ G.diam
        · by_cases hj : j ≤ G.diam
          · exact (G.adjacencyAlgebra ℂ).mul_mem
              (graphDistMatrix_mem_adjacencyAlgebra_of_isDistanceRegular hG i hi)
              (graphDistMatrix_mem_adjacencyAlgebra_of_isDistanceRegular hG j hj)
          · rw [graphDistMatrix_eq_zero_of_diam_lt hG.connected (not_le.mp hj), Matrix.mul_zero]
            exact (G.adjacencyAlgebra ℂ).zero_mem
        · rw [graphDistMatrix_eq_zero_of_diam_lt hG.connected (not_le.mp hi), Matrix.zero_mul]
          exact (G.adjacencyAlgebra ℂ).zero_mem
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hprod_mem
      obtain ⟨c, hc⟩ := hprod_mem
      have hmul_entry : ∀ u v : V, (graphDistMatrix G i * graphDistMatrix G j) u v =
          ((Finset.univ.filter fun w : V ↦ G.dist u w = i ∧ G.dist v w = j).card : ℂ) := by
        intro u v; rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [graphDistMatrix_apply_of_connected hG.connected,
          graphDistMatrix_apply_of_connected hG.connected, G.dist_comm (u := w) (v := v)]
        by_cases hu : G.dist u w = i <;> by_cases hv : G.dist v w = j <;> simp [hu, hv]
      have hc_entry : ∀ u v : V, G.dist u v = l →
          (∑ m : Fin (G.diam + 1), c m • graphDistMatrix G m.val) u v =
            c ⟨l, Nat.lt_succ_of_le hl⟩ := fun u v huv ↦ by
        rw [Matrix.sum_apply, Finset.sum_eq_single ⟨l, Nat.lt_succ_of_le hl⟩]
        · rw [Matrix.smul_apply, smul_eq_mul,
            (graphDistMatrix_apply_eq_one_iff hG.connected l u v).mpr huv, mul_one]
        · intro m _ hm
          rw [Matrix.smul_apply, smul_eq_mul, graphDistMatrix_apply_of_connected hG.connected]
          simp [huv, show l ≠ m.val from fun h ↦ hm (Fin.ext h.symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      refine ⟨(Finset.univ.filter fun w : V ↦ G.dist u₀ w = i ∧ G.dist v₀ w = j).card,
        fun u v huv ↦ ?_⟩
      have h0 :
          ((Finset.univ.filter fun w : V ↦ G.dist u₀ w = i ∧ G.dist v₀ w = j).card : ℂ) =
            c ⟨l, Nat.lt_succ_of_le hl⟩ := by
        rw [← hmul_entry u₀ v₀, ← hc, hc_entry u₀ v₀ huv₀]
      have h1 :
          ((Finset.univ.filter fun w : V ↦ G.dist u w = i ∧ G.dist v w = j).card : ℂ) =
            c ⟨l, Nat.lt_succ_of_le hl⟩ := by
        rw [← hmul_entry u v, ← hc, hc_entry u v huv]
      exact_mod_cast h1.trans h0.symm
    · refine ⟨0, fun u v huv ↦ ?_⟩
      have hle := SimpleGraph.dist_le_diam
        (SimpleGraph.connected_iff_ediam_ne_top.mp hG.connected) (u := u) (v := v)
      omega

/-- **Damerell's Theorem 4.11 (`main.tex:655–659`)**: for any distance-regular graph
`G.IsDistanceRegularGraph`, the distance matrices `A_0, ..., A_d` form a `ℂ`-linear basis of
`G.adjacencyAlgebra ℂ`, so `dim_ℂ A(G) = G.diam + 1`. -/
theorem thm_dis_damerell [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDistanceRegularGraph) :
    (∀ i ≤ G.diam, graphDistMatrix G i ∈ G.adjacencyAlgebra ℂ) ∧
    LinearIndependent ℂ (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) ∧
    Submodule.span ℂ (Set.range fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) =
      (G.adjacencyAlgebra ℂ).toSubmodule ∧
    Module.finrank ℂ (G.adjacencyAlgebra ℂ) = G.diam + 1 := by
  obtain ⟨_, _, hdr⟩ := isDistanceRegularGraph_iff_exists_intersectionArray.mp hG
  exact thm_dis_damerell_of_intersectionArray hdr

/-- **Corollary `cor:A=CC` (`main.tex:661–663`)**: every distance-regular graph is pattern
polynomial, has `A(G) = CC(G)`, and its pattern matrices are precisely the distance matrices
`graphDistMatrix G i` (`0 ≤ i ≤ G.diam`). -/
theorem cor_A_eq_CC_of_isDistanceRegular [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDistanceRegularGraph) :
    IsPatternPolynomial G ∧
    G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra ∧
    graphPatternMatrices G =
      Finset.univ.image (fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val) ∧
    (1 ≤ G.diam → G.adjMatrix ℂ ∈ graphPatternMatrices G) := by
  obtain ⟨hmem, _, hspan, _⟩ := thm_dis_damerell hG
  have hconn := hG.connected
  have hcoh : IsComplexCoherentSubalgebra (G.adjacencyAlgebra ℂ) := by
    rw [isComplexCoherentSubalgebra_iff]
    refine ⟨?_, fun M hM ↦ ?_, fun M hM N hN ↦ ?_⟩
    · rw [← sum_graphDistMatrix_eq_allOnes hconn]
      exact (G.adjacencyAlgebra ℂ).sum_mem fun i _ ↦ hmem i.val (Nat.lt_succ_iff.mp i.isLt)
    · rw [← Subalgebra.mem_toSubmodule, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hM
      obtain ⟨c, rfl⟩ := hM
      rw [Matrix.conjTranspose_sum]
      refine (G.adjacencyAlgebra ℂ).sum_mem fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul]
      have hsym : (graphDistMatrix G i.val)ᴴ = graphDistMatrix G i.val := by
        rw [(isZeroOneMatrix_graphDistMatrix G i.val).conjTranspose_eq_transpose,
          graphDistMatrix_def]
        ext u v
        simp only [Matrix.transpose_apply, Matrix.map_apply, SimpleGraph.distMatrix_apply,
          SimpleGraph.edist_comm]
      rw [hsym]
      exact (G.adjacencyAlgebra ℂ).smul_mem (hmem i.val (Nat.lt_succ_iff.mp i.isLt)) _
    · rw [← Subalgebra.mem_toSubmodule, ← hspan, Submodule.mem_span_range_iff_exists_fun] at hM hN
      obtain ⟨c, rfl⟩ := hM
      obtain ⟨d, rfl⟩ := hN
      have heq : Matrix.hadamard (∑ i : Fin (G.diam + 1), c i • graphDistMatrix G i.val)
          (∑ j : Fin (G.diam + 1), d j • graphDistMatrix G j.val) =
          ∑ i : Fin (G.diam + 1), (c i * d i) • graphDistMatrix G i.val := by
        ext u v
        simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · calc c i * graphDistMatrix G i.val u v * (d i * graphDistMatrix G i.val u v)
              = (c i * d i) * (graphDistMatrix G i.val u v * graphDistMatrix G i.val u v) := by
                ring
            _ = (c i * d i) * graphDistMatrix G i.val u v := by
                rw [(isZeroOneMatrix_graphDistMatrix G i.val).mul_self_entry u v]
        · intro j _ hji
          have hd := areHadamardDisjoint_graphDistMatrix G (Fin.val_ne_of_ne hji.symm)
          rw [areHadamardDisjoint_iff] at hd
          have h0 : graphDistMatrix G i.val u v * graphDistMatrix G j.val u v = 0 := by
            simpa [Matrix.hadamard_apply] using congr_fun (congr_fun hd u) v
          calc c i * graphDistMatrix G i.val u v * (d j * graphDistMatrix G j.val u v)
              = (c i * d j) * (graphDistMatrix G i.val u v * graphDistMatrix G j.val u v) := by
                  ring
            _ = 0 := by rw [h0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [heq]
      exact (G.adjacencyAlgebra ℂ).sum_mem fun i _ ↦
        (G.adjacencyAlgebra ℂ).smul_mem (hmem i.val (Nat.lt_succ_iff.mp i.isLt)) _
  obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp hcoh
  have hleW : graphCoherentClosure G ≤ W := by
    rw [graphCoherentClosure_def, matCoherentClosure_le_iff, ← CoherentAlgebra.mem_toSubalgebra, hW]
    exact G.adjMatrix_mem_adjacencyAlgebra ℂ
  have hCC_eq : G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra := by
    refine le_antisymm ?_ (fun M hM ↦ by rw [← hW]; exact hleW hM)
    rw [adjacencyAlgebra_eq_matPolyAlgebra, graphCoherentClosure_def]
    exact matPolyAlgebra_le_matCoherentClosure _
  have hpp : IsPatternPolynomial G :=
    (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mpr hCC_eq
  let S : Finset (Matrix V V ℂ) :=
    Finset.univ.image fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val
  have hS_li : LinearIndependent ℂ (fun M : S ↦ (M : Matrix V V ℂ)) := by
    refine linearIndependent_of_sum_allOnes (fun M ↦ ?_) (fun M ↦ ?_) ?_
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp M.2
      rw [← hi]; exact isZeroOneMatrix_graphDistMatrix G i.val
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp M.2
      rw [← hi]; exact graphDistMatrix_ne_zero_of_le_diam hconn (Nat.lt_succ_iff.mp i.isLt)
    · rw [Finset.univ_eq_attach, Finset.sum_attach S fun x ↦ x,
        Finset.sum_image (fun i _ j _ hij ↦ graphDistMatrix_injective_on_fin hconn hij),
        sum_graphDistMatrix_eq_allOnes hconn]
  have hS_span :
      Submodule.span ℂ (S : Set (Matrix V V ℂ)) = (graphCoherentClosure G).toSubmodule := by
    have hcoe : (S : Set (Matrix V V ℂ)) =
        Set.range fun i : Fin (G.diam + 1) ↦ graphDistMatrix G i.val := by ext M; simp [S]
    rw [hcoe, hspan, hCC_eq]
    rfl
  have hPM : graphPatternMatrices G = S := by
    rw [graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial G hpp]
    refine ((thm_unique_stdBasis (graphCoherentClosure G) S).mp
      ⟨hS_li, hS_span, fun M hM ↦ ?_, fun M hM N hN hne ↦ ?_⟩).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
      exact isZeroOneMatrix_graphDistMatrix G i.val
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hN
      exact areHadamardDisjoint_graphDistMatrix G fun hij ↦ hne (congrArg _ hij)
  refine ⟨hpp, hCC_eq, hPM, fun hd1 ↦ ?_⟩
  rw [hPM, Finset.mem_image]
  exact ⟨⟨1, Nat.succ_le_iff.mp (Nat.succ_le_succ hd1)⟩, Finset.mem_univ _, graphDistMatrix_one G⟩

/-- For any distance-regular graph with `1 ≤ G.diam`, `G.adjMatrix ℂ ∈ graphPatternMatrices G`. -/
theorem adjMatrix_mem_graphPatternMatrices_of_isDistanceRegular [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDistanceRegularGraph)
    (hdiam : 1 ≤ G.diam) : G.adjMatrix ℂ ∈ graphPatternMatrices G :=
  (cor_A_eq_CC_of_isDistanceRegular hG).2.2.2 hdiam

end DistanceRegularAndDamerell

end Papers.arxiv_1106_4745
