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

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Properties of Pattern Polynomial Graphs (`arXiv:1106.4745`, §3.1, Part I)

Formalizes the structural properties of pattern polynomial graphs in Subsection 3.1 of
A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs*
(`arXiv:1106.4745v1`), under standard Lean axioms. Eigenvalue multiplicities (Biggs's
Lemma 3.16 and its dimension corollaries) and Weichsel's `A_4` counterexample are
in `Papers/arxiv-1106.4745/PropertiesExtra.lean`.

## Main declarations

* `lem_pp_connected_and_regular`, `not_isPatternPolynomial_of_not_connected_or_not_regular`
* `obs_dp_connected_regular`, `isDistancePolynomial_of_connected_regular_diam_two`,
  `exists_connected_regular_not_isDistancePolynomial`
* `lem_dp_distMatrix_mem_patternSubspace`, `cor_ppdp_isDistancePolynomial_of_isPatternPolynomial`,
  `exists_isDistancePolynomial_not_isPatternPolynomial`
* `isSuperRegular_of_distMatrix_comm`, `isSuperRegular_of_isDistancePolynomial`,
  `isSuperRegular_of_isPatternPolynomial`, `isSuperRegular_of_isVertexTransitive`
* `thm_walk_isWalkRegular_iff`, `isWalkRegular_of_isPatternPolynomial`
* `graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial`,
  `one_mem_graphPatternMatrices_of_isPatternPolynomial`, `cor_regular_patternGraph`,
  `permInAdjacencyAlgebraSubgroup`, `permMatrix_in_adjacencyAlgebra_mem_patternMatrices`
* `isEdgeRegular_of_isPatternPolynomial_adjMatrix_mem`

## Source correspondence

* `main.tex` lines 304–404, 467–478.
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

section ConnectedRegularAndDistancePoly
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every pattern polynomial graph on nonempty finite vertices is connected and regular
(`main.tex:318–320`). -/
theorem lem_pp_connected_and_regular [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsPatternPolynomial G) :
    G.Connected ∧ ∃ k : ℕ, G.IsRegularOfDegree k := by
  rw [← lem_J_allOnes_mem_adjacencyAlgebra_iff, ← Subalgebra.mem_toSubmodule,
    hG.adjacencyAlgebra_eq_patternSubspace, graphPatternSubspace_def]
  exact allOnes_mem_patternSubspace (G.adjMatrix ℂ)

/-- If `G` is not connected or not regular, then `G` is not pattern polynomial and
`A(G) ⊂neq L(G)` (`main.tex:322–323`). -/
theorem not_isPatternPolynomial_of_not_connected_or_not_regular [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ G.Connected ∨ ¬ ∃ k : ℕ, G.IsRegularOfDegree k) :
    ¬ IsPatternPolynomial G ∧
      (G.adjacencyAlgebra ℂ).toSubmodule < graphPatternSubspace G := by
  have hnot : ¬ IsPatternPolynomial G := fun hpp ↦ by
    have hcr := lem_pp_connected_and_regular G hpp
    rcases h with hnc | hnr
    · exact hnc hcr.1
    · exact hnr hcr.2
  refine ⟨hnot, lt_of_le_of_ne ?_ fun heq ↦ hnot (isPatternPolynomial_iff.mpr fun P hP ↦ ?_)⟩
  · rw [adjacencyAlgebra_eq_matPolyAlgebra, graphPatternSubspace_def]
    exact matPolyAlgebra_le_patternSubspace _
  · rw [← Subalgebra.mem_toSubmodule, heq, graphPatternSubspace_def, patternSubspace_def,
      ← graphPatternMatrices_def]
    exact Submodule.subset_span hP

omit [Fintype V] [DecidableEq V] in
private lemma sum_graphDistMatrix_eq_allOnes [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∑ i : Fin (G.diam + 1), graphDistMatrix G i.val = allOnes V ℂ := by
  have hsum := hconn.sum_distMatrix rfl
  ext u v
  have huv := congrArg (algebraMap ℝ ℂ) (congr_fun (congr_fun hsum u) v)
  rw [Matrix.sum_apply, map_sum, Matrix.of_apply, map_one] at huv
  rw [Matrix.sum_apply, allOnes_apply, ← huv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [graphDistMatrix_def, Matrix.map_apply]

/-- **Observation `obs:dp` (part 1, `main.tex:338–339`)**: every distance polynomial graph is
connected and regular. -/
theorem obs_dp_connected_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsDistancePolynomial G) : G.Connected ∧ ∃ k : ℕ, G.IsRegularOfDegree k := by
  rw [isDistancePolynomial_iff] at hG
  have : Nonempty V := hG.1.nonempty
  rw [← lem_J_allOnes_mem_adjacencyAlgebra_iff, ← sum_graphDistMatrix_eq_allOnes hG.1]
  exact (G.adjacencyAlgebra ℂ).sum_mem fun i _ ↦ hG.2 i.val (Nat.lt_succ_iff.mp i.isLt)

/-- **Observation `obs:dp` (part 2, `main.tex:339–340`)**: every connected regular graph of
diameter `2` is distance polynomial. -/
theorem isDistancePolynomial_of_connected_regular_diam_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) (hdiam : G.diam = 2) :
    IsDistancePolynomial G := by
  have : Nonempty V := hconn.nonempty
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr ⟨hconn, hreg⟩
  rw [isDistancePolynomial_iff]
  refine ⟨hconn, fun k hk ↦ ?_⟩
  rw [hdiam] at hk
  have hsum := sum_graphDistMatrix_eq_allOnes hconn
  rw [hdiam, Fin.sum_univ_three] at hsum
  interval_cases k
  · rw [graphDistMatrix_zero]; exact (G.adjacencyAlgebra ℂ).one_mem
  · rw [graphDistMatrix_one]; exact G.adjMatrix_mem_adjacencyAlgebra ℂ
  · have hA2 : graphDistMatrix G 2 = allOnes V ℂ - 1 - G.adjMatrix ℂ := by
      rw [← hsum]; simp [graphDistMatrix_zero, graphDistMatrix_one]; abel
    rw [hA2]
    exact (G.adjacencyAlgebra ℂ).sub_mem
      ((G.adjacencyAlgebra ℂ).sub_mem hJ (G.adjacencyAlgebra ℂ).one_mem)
      (G.adjMatrix_mem_adjacencyAlgebra ℂ)

omit [Fintype V] [DecidableEq V] in
private lemma edist_eq_two_iff {G : SimpleGraph V} {u v : V} :
    G.edist u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h
    have hne : u ≠ v := fun huv ↦ by subst huv; simp at h
    have hnadj : ¬ G.Adj u v := fun hadj ↦ by
      have h1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      rw [h] at h1; exact absurd h1 (by decide)
    have hreach : G.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [h]; exact by decide)
    have hd : G.dist u v = 2 := by
      have h' := hreach.coe_dist_eq_edist
      rw [h] at h'; exact_mod_cast h'
    obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (by rw [hd]; decide)
    rw [hd] at hp
    cases p with
    | nil => simp at hp
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at hp
      | cons h2 p2 =>
        cases p2 with
        | nil => exact ⟨hne, hnadj, _, h1, h2⟩
        | cons _ _ => simp at hp
  · rintro ⟨hne, hnadj, w, h1, h2⟩
    have hle : G.edist u v ≤ 2 := by
      simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    have h0 : G.edist u v ≠ 0 := fun h ↦ hne (SimpleGraph.edist_eq_zero_iff.mp h)
    have h1' : G.edist u v ≠ 1 := fun h ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h)
    have hlt : ¬ G.edist u v < 2 := by
      intro hlt
      have : G.edist u v = 0 ∨ G.edist u v = 1 := by
        rcases eq_or_ne (G.edist u v) ⊤ with htop | hnt
        · rw [htop] at hlt; simp at hlt
        · lift G.edist u v to ℕ using hnt with n
          norm_cast at hlt ⊢; omega
      rcases this with h | h <;> contradiction
    exact le_antisymm hle (not_lt.mp hlt)

omit [DecidableEq V] in
private lemma card_distSphereFinset_eq_of_comm_allOnes {G : SimpleGraph V} {i : ℕ}
    (hcomm : graphDistMatrix G i * allOnes V ℂ = allOnes V ℂ * graphDistMatrix G i) (u v : V) :
    (G.distSphereFinset u i).card = (G.distSphereFinset v i).card := by
  classical
  have hev := congr_fun (congr_fun hcomm u) v
  have hrow : ∀ x : V, (graphDistMatrix G i * allOnes V ℂ) x v =
      ((G.distSphereFinset x i).card : ℂ) := fun x ↦ by
    rw [Matrix.mul_apply, SimpleGraph.distSphereFinset_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [graphDistMatrix_apply, allOnes_apply, mul_one]
    split_ifs <;> simp
  have hcol : (allOnes V ℂ * graphDistMatrix G i) u v =
      ((G.distSphereFinset v i).card : ℂ) := by
    rw [Matrix.mul_apply, SimpleGraph.distSphereFinset_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [allOnes_apply, one_mul, graphDistMatrix_apply, SimpleGraph.edist_comm]
    split_ifs <;> simp
  rw [hrow u, hcol] at hev
  exact_mod_cast hev

/-- Every distance polynomial graph is super-regular (`main.tex:376`, via constant row sums of
distance matrices in `G.adjacencyAlgebra ℂ`). -/
theorem isSuperRegular_of_isDistancePolynomial {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsDistancePolynomial G) : IsSuperRegular G := by
  rw [isDistancePolynomial_iff] at hG
  have : Nonempty V := hG.1.nonempty
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr
      (obs_dp_connected_regular (isDistancePolynomial_iff.mpr hG))
  rw [isSuperRegular_iff]
  refine ⟨hG.1, fun i hi u v ↦ ?_⟩
  exact card_distSphereFinset_eq_of_comm_allOnes
    (G.mul_comm_of_mem_adjacencyAlgebra (hG.2 i hi) hJ) u v

omit [DecidableEq V] in
/-- Every connected vertex-transitive graph is super-regular (`main.tex:371–374` context). -/
theorem isSuperRegular_of_isVertexTransitive {G : SimpleGraph V} (hconn : G.Connected)
    (hvt : G.IsVertexTransitive) : IsSuperRegular G := by
  rw [isSuperRegular_iff]
  refine ⟨hconn, fun i _ u v ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (SimpleGraph.isVertexTransitive_iff.mp hvt) u v
  simpa [hφ] using (φ.card_distSphereFinset u i).symm

/-- Counterexample to the converse of `obs:dp`: two `K_4 - e` joined by two edges form a
connected `3`-regular graph on `Fin 8` that is not distance polynomial (`main.tex:339`). -/
theorem exists_connected_regular_not_isDistancePolynomial :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ ¬ IsDistancePolynomial G := by
  let adjRel (u v : Fin 8) : Bool :=
    (u ≠ v) &&
      (((u < 4 && v < 4) && !((u == 0 && v == 1) || (u == 1 && v == 0))) ||
       ((4 ≤ u && 4 ≤ v) && !((u == 4 && v == 5) || (u == 5 && v == 4))) ||
       ((u == 0 && v == 4) || (u == 4 && v == 0) ||
        (u == 1 && v == 5) || (u == 5 && v == 1)))
  let G : SimpleGraph (Fin 8) :=
    { Adj := fun u v ↦ adjRel u v = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel fun u v ↦ adjRel u v = true)
  have hreach0 : ∀ v : Fin 8, G.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 2 1))
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)).trans
        ((SimpleGraph.Adj.reachable (by decide : G.Adj 4 6)).trans
          (SimpleGraph.Adj.reachable (by decide : G.Adj 6 5)))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 4 6))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 4 7))
  have hconn : G.Connected := ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hreg : G.IsRegularOfDegree 3 := by
    intro v; rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = Finset.univ.filter fun w ↦ adjRel v w = true := by
      ext w; simp [SimpleGraph.mem_neighborFinset, G]
    rw [hnf]; fin_cases v <;> decide
  have hnot : ¬ IsDistancePolynomial G := fun hdp ↦ by
    have hsup := (isSuperRegular_iff.mp (isSuperRegular_of_isDistancePolynomial hdp)).2
    have hed01 : G.edist 0 1 = 2 := edist_eq_two_iff.mpr (by decide)
    have hdist01 : G.dist 0 1 = 2 := by
      have h' := (hconn.preconnected 0 1).coe_dist_eq_edist
      rw [hed01] at h'; exact_mod_cast h'
    have h2le : 2 ≤ G.diam :=
      hdist01 ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
    have hcard := hsup 2 h2le 0 2
    have hs0 : G.distSphereFinset 0 2 = {1, 6, 7} := by
      ext w; rw [SimpleGraph.mem_distSphereFinset, Nat.cast_ofNat, edist_eq_two_iff]
      fin_cases w <;> decide
    have hs2 : G.distSphereFinset 2 2 = {4, 5} := by
      ext w; rw [SimpleGraph.mem_distSphereFinset, Nat.cast_ofNat, edist_eq_two_iff]
      fin_cases w <;> decide
    rw [hs0, hs2] at hcard; norm_num at hcard
  exact ⟨G, inferInstance, hconn, hreg, hnot⟩

private lemma graphDistMatrix_mem_and_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∀ s : ℕ, graphDistMatrix G s ∈ graphPatternSubspace G ∧
      ∃ S ⊆ graphPatternMatrices G, graphDistMatrix G s = ∑ P ∈ S, P := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    let B : Matrix V V ℂ := allOnes V ℂ - ∑ i ∈ Finset.range s, graphDistMatrix G i
    have hB_mem : B ∈ graphPatternSubspace G := by
      rw [graphPatternSubspace_def]
      refine (patternSubspace _).sub_mem (allOnes_mem_patternSubspace _) ?_
      exact Submodule.sum_mem _ fun i hi ↦ by
        have hi' := (ih i (Finset.mem_range.mp hi)).1
        rwa [graphPatternSubspace_def] at hi'
    have hpow_mem : (G.adjMatrix ℂ) ^ s ∈ graphPatternSubspace G := by
      rw [graphPatternSubspace_def]
      refine matPolyAlgebra_le_patternSubspace _ ?_
      rw [← adjacencyAlgebra_eq_matPolyAlgebra]
      exact pow_mem (G.adjMatrix_mem_adjacencyAlgebra ℂ) s
    let M : Matrix V V ℂ := Matrix.hadamard ((G.adjMatrix ℂ) ^ s) B
    have hM_mem : M ∈ graphPatternSubspace G := by
      rw [graphPatternSubspace_def] at hpow_mem hB_mem ⊢
      exact hadamard_mem_patternSubspace hpow_mem hB_mem
    have hB_apply : ∀ u v : V, B u v = if s ≤ G.dist u v then 1 else 0 := fun u v ↦ by
      simp only [B, Matrix.sub_apply, Matrix.sum_apply, allOnes_apply]
      have hsum : ∑ i ∈ Finset.range s, graphDistMatrix G i u v =
          if G.dist u v < s then 1 else 0 := by
        by_cases hlt : G.dist u v < s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Finset.sum_eq_single (G.dist u v)]
          · rw [graphDistMatrix_apply_of_connected hconn]; simp
          · intro i _ hne
            rw [graphDistMatrix_apply_of_connected hconn]; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [graphDistMatrix_apply_of_connected hconn]
            exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ Finset.mem_range.mp hi) hlt
      rw [hsum]; split_ifs with h1 h2 h2 <;> try omega
      · norm_num
      · norm_num
    have hM_nz : ∀ u v : V, M u v ≠ 0 ↔ G.dist u v = s := fun u v ↦ by
      simp only [M, Matrix.hadamard_apply, hB_apply]
      rcases lt_trichotomy (G.dist u v) s with hlt | heq | hgt
      · simp [not_le.mpr hlt, hlt.ne]
      · obtain ⟨N, hN1, hN⟩ := G.exists_pos_natCast_adjMatrix_pow_dist ℂ (hconn.preconnected u v)
        rw [heq] at hN
        simp [heq, hN, Nat.ne_of_gt hN1]
      · have h0 := G.adjMatrix_pow_apply_eq_zero_of_lt_dist ℂ (hconn.preconnected u v) hgt
        simp [h0, hgt.ne']
    rw [graphPatternSubspace_def, mem_patternSubspace_iff, ← graphPatternMatrices_def] at hM_mem
    obtain ⟨c, hc⟩ := hM_mem
    let S := (graphPatternMatrices G).filter fun P ↦ c P ≠ 0
    have hc_eq : ∀ P ∈ graphPatternMatrices G, ∀ u v : V, P u v = 1 → M u v = c P := by
      intro P hP u v huv
      rw [hc, Matrix.sum_apply, Finset.sum_eq_single P]
      · simp [huv]
      · intro Q hQ hQP
        have hd := areHadamardDisjoint_of_mem_patternMatrixFinset
          (graphPatternMatrices_def G ▸ hQ) (graphPatternMatrices_def G ▸ hP) hQP
        rw [areHadamardDisjoint_iff] at hd
        have h0 : Q u v * P u v = 0 := by
          simpa [Matrix.hadamard_apply] using congr_fun (congr_fun hd u) v
        simp only [huv, mul_one] at h0
        simp [h0]
      · intro hmem; exact absurd hP hmem
    have hAs : graphDistMatrix G s = ∑ P ∈ S, P := by
      ext u v
      rw [graphDistMatrix_apply_of_connected hconn, Matrix.sum_apply]
      have hzo : ∀ P ∈ graphPatternMatrices G, IsZeroOneMatrix P := fun P hP ↦
        isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hP)
      have hall : ∑ P ∈ graphPatternMatrices G, P = allOnes V ℂ := by
        rw [graphPatternMatrices_def, sum_patternMatrixFinset_eq_allOnes]
      obtain ⟨P₀, hP₀_one, hP₀_uniq⟩ :=
        existsUnique_apply_eq_one_of_sum_allOnes (fun P : graphPatternMatrices G ↦ hzo P.1 P.2)
          (by rw [Finset.univ_eq_attach,
            Finset.sum_attach (graphPatternMatrices G) fun x ↦ x, hall]) u v
      have hP₀_eq : M u v = c P₀.1 := hc_eq P₀.1 P₀.2 u v hP₀_one
      by_cases hdist : G.dist u v = s
      · have hc0 : c P₀.1 ≠ 0 := by rw [← hP₀_eq]; exact (hM_nz u v).mpr hdist
        have hP₀S : P₀.1 ∈ S := Finset.mem_filter.mpr ⟨P₀.2, hc0⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdist h, Finset.sum_eq_single P₀.1]
        · exact hP₀_one.symm
        · intro Q hQ hQP
          have hQ' := (Finset.mem_filter.mp hQ).1
          rcases hzo Q hQ' u v with h0 | h1
          · exact h0
          · exact absurd (congrArg Subtype.val (hP₀_uniq ⟨Q, hQ'⟩ h1)) hQP
        · intro hmem; exact absurd hP₀S hmem
      · have hc0 : c P₀.1 = 0 := by
          rw [← hP₀_eq]; exact not_not.mp fun h ↦ hdist ((hM_nz u v).mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdist]
        symm; refine Finset.sum_eq_zero fun Q hQ ↦ ?_
        have hQf := Finset.mem_filter.mp hQ
        rcases hzo Q hQf.1 u v with h0 | h1
        · exact h0
        · have hQP : Q = P₀.1 := congrArg Subtype.val (hP₀_uniq ⟨Q, hQf.1⟩ h1)
          exact absurd (hQP ▸ hc0) hQf.2
    refine ⟨?_, S, Finset.filter_subset _ _, hAs⟩
    rw [hAs, graphPatternSubspace_def, patternSubspace_def, ← graphPatternMatrices_def]
    exact Submodule.sum_mem _ fun P hP ↦ Submodule.subset_span (Finset.mem_filter.mp hP).1

/-- **Lemma `lem:dp` (`main.tex:343–355`)**: for any connected graph `G`, every distance matrix
`graphDistMatrix G k` (`k ≤ G.diam`) lies in `graphPatternSubspace G` and is a nonempty sum of
pattern matrices. -/
theorem lem_dp_distMatrix_mem_patternSubspace {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∀ k ≤ G.diam, graphDistMatrix G k ∈ graphPatternSubspace G ∧
      ∃ S ⊆ graphPatternMatrices G, S.Nonempty ∧ graphDistMatrix G k = ∑ P ∈ S, P := by
  intro k hk
  obtain ⟨hmem, S, hSsub, hsum⟩ := graphDistMatrix_mem_and_sum hconn k
  refine ⟨hmem, S, hSsub, ?_, hsum⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  rw [h0, Finset.sum_empty] at hsum
  obtain ⟨u, v, huv⟩ := hconn.exists_dist_eq_of_le_diam hk
  have h1 : graphDistMatrix G k u v = 1 := by
    rw [graphDistMatrix_apply_of_connected hconn, huv]; simp
  rw [hsum, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- **Corollary `cor:ppdp` (`main.tex:359–361`)**: every pattern polynomial graph on nonempty
finite vertices is distance polynomial. -/
theorem cor_ppdp_isDistancePolynomial_of_isPatternPolynomial [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsPatternPolynomial G) :
    IsDistancePolynomial G := by
  have hconn := (lem_pp_connected_and_regular G hG).1
  rw [isDistancePolynomial_iff]
  refine ⟨hconn, fun k hk ↦ ?_⟩
  rw [← Subalgebra.mem_toSubmodule, hG.adjacencyAlgebra_eq_patternSubspace]
  exact (lem_dp_distMatrix_mem_patternSubspace hconn k hk).1

omit [DecidableEq V] in
/-- **Weichsel's theorem (`⇐` direction, `main.tex:371–374`)**: if `G` is connected and its
distance matrices `graphDistMatrix G i` (`i ≤ G.diam`) pairwise commute, then `G` is
super-regular. -/
theorem isSuperRegular_of_distMatrix_comm {G : SimpleGraph V} (hconn : G.Connected)
    (hcomm : ∀ i j, i ≤ G.diam → j ≤ G.diam →
      graphDistMatrix G i * graphDistMatrix G j = graphDistMatrix G j * graphDistMatrix G i) :
    IsSuperRegular G := by
  rw [isSuperRegular_iff]
  refine ⟨hconn, fun i hi u v ↦ card_distSphereFinset_eq_of_comm_allOnes ?_ u v⟩
  rw [← sum_graphDistMatrix_eq_allOnes hconn, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ hcomm i j.val hi (Nat.lt_succ_iff.mp j.isLt)

/-- Every pattern polynomial graph on nonempty finite vertices is super-regular
(`main.tex:376`). -/
theorem isSuperRegular_of_isPatternPolynomial [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsPatternPolynomial G) : IsSuperRegular G :=
  isSuperRegular_of_isDistancePolynomial (cor_ppdp_isDistancePolynomial_of_isPatternPolynomial G hG)

/-- **Theorem `thm:walk` (Godsil–McKay, `main.tex:386–389`)**: `G` is walk-regular iff for every
`s : ℕ`, the diagonal entries of `(G.adjMatrix ℂ) ^ s` are all equal. -/
theorem thm_walk_isWalkRegular_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsWalkRegular ↔ ∀ (s : ℕ) (u v : V),
      ((G.adjMatrix ℂ) ^ s) u u = ((G.adjMatrix ℂ) ^ s) v v := by
  rw [G.isWalkRegular_iff_adjMatrix_pow_diag_eq]
  refine forall₃_congr fun s u v ↦ ?_
  simp_rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, Nat.cast_inj]

private lemma diag_eq_of_isPatternPolynomial [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsPatternPolynomial G) {M : Matrix V V ℂ}
    (hM : M ∈ G.adjacencyAlgebra ℂ) (u v : V) : M u u = M v v := by
  let W := graphCoherentClosure G
  have heq : G.adjacencyAlgebra ℂ = W.toSubalgebra :=
    (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mp hG
  have hcomm : ∀ A ∈ W, ∀ B ∈ W, A * B = B * A := fun A hA B hB ↦ by
    rw [← W.mem_toSubalgebra, ← heq] at hA hB
    exact G.mul_comm_of_mem_adjacencyAlgebra hA hB
  obtain ⟨c₀, hc₀⟩ := mem_coherentStdBasis_iff.mp (one_mem_coherentStdBasis_of_comm W hcomm)
  have hmk : ∀ x : V, Quotient.mk W.pairSetoid (x, x) = c₀ := fun x ↦ by
    by_contra hne
    have h0 : W.basisAdj c₀ x x = 0 := by
      rw [W.basisAdj_def]; exact relAdjMatrix_apply_of_notMem (by simpa using hne)
    rw [hc₀, Matrix.one_apply_eq] at h0
    exact one_ne_zero h0
  have hr : W.pairSetoid.r (u, u) (v, v) := Quotient.exact ((hmk u).trans (hmk v).symm)
  rw [heq, W.mem_toSubalgebra] at hM
  exact hr M hM

/-- Every pattern polynomial graph on nonempty finite vertices is walk-regular
(`main.tex:393–395`). -/
theorem isWalkRegular_of_isPatternPolynomial [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsPatternPolynomial G) : G.IsWalkRegular :=
  (thm_walk_isWalkRegular_iff G).mpr fun s u v ↦
    diag_eq_of_isPatternPolynomial hG (pow_mem (G.adjMatrix_mem_adjacencyAlgebra ℂ) s) u v

/-- Connected regular diameter-`2` counterexample to the converse of `cor:ppdp` (`main.tex:362`):
`(cycleGraph 3 ⊕g cycleGraph 4)ᶜ` on `Fin 3 ⊕ Fin 4` is distance polynomial yet not pattern
polynomial (not walk-regular at `s = 3`). -/
theorem exists_isDistancePolynomial_not_isPatternPolynomial :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 4)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∃ k : ℕ, G.IsRegularOfDegree k) ∧ G.diam = 2 ∧
        IsDistancePolynomial G ∧ ¬ IsPatternPolynomial G := by
  let G : SimpleGraph (Fin 3 ⊕ Fin 4) := (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 4)ᶜ
  let adjRel : Fin 3 ⊕ Fin 4 → Fin 3 ⊕ Fin 4 → Bool := fun u v ↦
    match u, v with
    | Sum.inl i, Sum.inl i' => decide (i ≠ i' ∧ ¬ (i - i' = 1 ∨ i' - i = 1))
    | Sum.inr j, Sum.inr j' => decide (j ≠ j' ∧ ¬ (j - j' = 1 ∨ j' - j = 1))
    | _, _ => true
  have hadj : ∀ u v, G.Adj u v ↔ adjRel u v = true := fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [G, SimpleGraph.compl_adj, SimpleGraph.sum_adj_inl, SimpleGraph.cycleGraph_adj,
        adjRel, decide_eq_true_eq, Sum.inl.injEq, ne_eq]
    · simp [G, adjRel]
    · simp [G, adjRel]
    · simp only [G, SimpleGraph.compl_adj, SimpleGraph.sum_adj_inr, SimpleGraph.cycleGraph_adj,
        adjRel, decide_eq_true_eq, Sum.inr.injEq, ne_eq]
  let _ : DecidableRel G.Adj := fun u v ↦ decidable_of_iff (adjRel u v = true) (hadj u v).symm
  have hreg : G.IsRegularOfDegree 4 := by
    intro v; rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = Finset.univ.filter fun w ↦ adjRel v w = true := by
      ext w; simp [SimpleGraph.mem_neighborFinset, hadj]
    rw [hnf]
    rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
  have h12 : ∀ u v : Fin 3 ⊕ Fin 4, G.edist u v ≤ 2 := fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · have h0 : G.Adj (Sum.inl i) (Sum.inr 0) ∧ G.Adj (Sum.inr 0) (Sum.inl i') :=
        ⟨(hadj _ _).mpr rfl, (hadj _ _).mpr rfl⟩
      simpa using SimpleGraph.edist_le
        (SimpleGraph.Walk.cons h0.1 (SimpleGraph.Walk.cons h0.2 .nil))
    · have h0 : G.Adj (Sum.inl i) (Sum.inr j') := (hadj _ _).mpr rfl
      exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr h0).le (by decide)
    · have h0 : G.Adj (Sum.inr j) (Sum.inl i') := (hadj _ _).mpr rfl
      exact le_trans (SimpleGraph.edist_eq_one_iff_adj.mpr h0).le (by decide)
    · have h0 : G.Adj (Sum.inr j) (Sum.inl 0) ∧ G.Adj (Sum.inl 0) (Sum.inr j') :=
        ⟨(hadj _ _).mpr rfl, (hadj _ _).mpr rfl⟩
      simpa using SimpleGraph.edist_le
        (SimpleGraph.Walk.cons h0.1 (SimpleGraph.Walk.cons h0.2 .nil))
  have hconn : G.Connected := ⟨fun u v ↦
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by decide) (h12 u v))⟩
  have hed01 : G.edist (Sum.inl 0) (Sum.inl 1) = 2 := by
    refine edist_eq_two_iff.mpr ⟨by decide, ?_, Sum.inr 0, (hadj _ _).mpr rfl, (hadj _ _).mpr rfl⟩
    rw [hadj]; decide
  have hdiam_le : G.diam ≤ 2 := by
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    have hcoe : (G.diam : ℕ∞) ≤ 2 := by
      rw [← huv, (hconn.preconnected u v).coe_dist_eq_edist]
      exact h12 u v
    exact_mod_cast hcoe
  have hdist01 : G.dist (Sum.inl 0) (Sum.inl 1) = 2 := by
    have h' := (hconn.preconnected (Sum.inl 0) (Sum.inl 1)).coe_dist_eq_edist
    rw [hed01] at h'; exact_mod_cast h'
  have hdiam : G.diam = 2 := le_antisymm hdiam_le
    (hdist01 ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn))
  have hdp := isDistancePolynomial_of_connected_regular_diam_two hconn ⟨4, hreg⟩ hdiam
  have hnpp : ¬ IsPatternPolynomial G := fun hpp ↦ by
    have hw := (thm_walk_isWalkRegular_iff G).mp (isWalkRegular_of_isPatternPolynomial G hpp)
      3 (Sum.inl 0) (Sum.inr 0)
    have hmat : G.adjMatrix ℕ = Matrix.of fun u v ↦ if adjRel u v = true then 1 else 0 := by
      ext x y; simp [SimpleGraph.adjMatrix_apply, hadj]
    have hpow : ∀ u : Fin 3 ⊕ Fin 4,
        ((G.adjMatrix ℂ) ^ 3) u u = (((G.adjMatrix ℕ) ^ 3) u u : ℂ) := fun u ↦ by
      have hmap : G.adjMatrix ℂ = (G.adjMatrix ℕ).map (Nat.castRingHom ℂ) := by
        ext x y; rw [SimpleGraph.adjMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
        split_ifs <;> simp
      rw [hmap, ← Matrix.map_pow]; rfl
    rw [hpow, hpow, hmat] at hw
    have hnat : ((Matrix.of fun u v ↦ if adjRel u v = true then (1 : ℕ) else 0) ^ 3)
        (Sum.inl 0) (Sum.inl 0) =
        ((Matrix.of fun u v ↦ if adjRel u v = true then (1 : ℕ) else 0) ^ 3)
        (Sum.inr 0) (Sum.inr 0) := by exact_mod_cast hw
    have h4 : ((Matrix.of fun u v ↦ if adjRel u v = true then (1 : ℕ) else 0) ^ 3)
        (Sum.inl 0) (Sum.inl 0) = 4 := by decide
    have h6 : ((Matrix.of fun u v ↦ if adjRel u v = true then (1 : ℕ) else 0) ^ 3)
        (Sum.inr 0) (Sum.inr 0) = 6 := by decide
    omega
  exact ⟨G, inferInstance, hconn, ⟨4, hreg⟩, hdiam, hdp, hnpp⟩

end ConnectedRegularAndDistancePoly

section PatternGraphsPermMatricesAndEdgeRegular
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `G` is pattern polynomial, `graphPatternMatrices G` coincides with
`coherentStdBasis (graphCoherentClosure G)`. -/
theorem graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsPatternPolynomial G) :
    graphPatternMatrices G = coherentStdBasis (graphCoherentClosure G) := by
  have hmem : ∀ P ∈ graphPatternMatrices G, P ∈ patternMatrixFinset (G.adjMatrix ℂ) := by
    intro P hP; rwa [← graphPatternMatrices_def]
  refine (thm_unique_stdBasis (graphCoherentClosure G) (graphPatternMatrices G)).mp
    ⟨?_, ?_, ?_, ?_⟩
  · refine linearIndependent_of_sum_allOnes
      (fun P ↦ isZeroOneMatrix_of_mem_patternMatrixFinset (hmem P.1 P.2))
      (fun P ↦ ne_zero_of_mem_patternMatrixFinset (hmem P.1 P.2)) ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach (graphPatternMatrices G) fun x ↦ x,
      graphPatternMatrices_def, sum_patternMatrixFinset_eq_allOnes]
  · rw [graphPatternMatrices_def, ← patternSubspace_def, ← graphPatternSubspace_def,
      ← hG.adjacencyAlgebra_eq_patternSubspace]
    ext M
    rw [Subalgebra.mem_toSubmodule, (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mp hG,
      CoherentAlgebra.mem_toSubalgebra, CoherentAlgebra.mem_toSubmodule]
  · exact fun P hP ↦ isZeroOneMatrix_of_mem_patternMatrixFinset (hmem P hP)
  · exact fun P hP Q hQ ↦ areHadamardDisjoint_of_mem_patternMatrixFinset (hmem P hP) (hmem Q hQ)

/-- In a pattern polynomial graph on nonempty finite vertices, `1 ∈ graphPatternMatrices G`. -/
theorem one_mem_graphPatternMatrices_of_isPatternPolynomial [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsPatternPolynomial G) :
    (1 : Matrix V V ℂ) ∈ graphPatternMatrices G := by
  rw [graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial G hG]
  have heq := (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mp hG
  refine one_mem_coherentStdBasis_of_comm (graphCoherentClosure G) fun A hA B hB ↦ ?_
  rw [← CoherentAlgebra.mem_toSubalgebra, ← heq] at hA hB
  exact G.mul_comm_of_mem_adjacencyAlgebra hA hB

private lemma row_sum_eq_of_mem_adjacencyAlgebra_of_isPP [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsPatternPolynomial G) {M : Matrix V V ℂ}
    (hM : M ∈ G.adjacencyAlgebra ℂ) (hsym : M.IsSymm) (u v : V) :
    ∑ w : V, M u w = ∑ w : V, M v w := by
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr (lem_pp_connected_and_regular G hG)
  have hcomm := congr_fun (congr_fun (G.mul_comm_of_mem_adjacencyAlgebra hM hJ) u) v
  simp only [Matrix.mul_apply, allOnes_apply, mul_one, one_mul] at hcomm
  refine hcomm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  exact hsym.apply v w

/-- **Corollary `cor:regular` (`main.tex:397–399`)**: in a pattern polynomial graph on nonempty
finite vertices, every pattern matrix `P ≠ 1` is symmetric, zero-diagonal, and the adjacency
matrix of a regular graph. -/
theorem cor_regular_patternGraph [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsPatternPolynomial G) {P : Matrix V V ℂ} (hP : P ∈ graphPatternMatrices G)
    (hne : P ≠ 1) :
    ∃ (hsym : P.IsSymm) (hdiag : ∀ v : V, P v v = 0)
      (_ : DecidableRel (patternGraph P hsym hdiag).Adj),
      ∃ k : ℕ, (patternGraph P hsym hdiag).IsRegularOfDegree k := by
  classical
  have hP_alg : P ∈ G.adjacencyAlgebra ℂ := by
    rw [← Subalgebra.mem_toSubmodule, hG.adjacencyAlgebra_eq_patternSubspace,
      graphPatternSubspace_def, patternSubspace_def, ← graphPatternMatrices_def]
    exact Submodule.subset_span hP
  have hsym : P.IsSymm := G.isSymm_of_mem_adjacencyAlgebra hP_alg
  have h1 : (1 : Matrix V V ℂ) ∈ graphPatternMatrices G :=
    one_mem_graphPatternMatrices_of_isPatternPolynomial G hG
  have hd := areHadamardDisjoint_of_mem_patternMatrixFinset
    (graphPatternMatrices_def G ▸ hP) (graphPatternMatrices_def G ▸ h1) hne
  rw [areHadamardDisjoint_iff] at hd
  have hdiag : ∀ v : V, P v v = 0 := fun v ↦ by
    have hv := congr_fun (congr_fun hd v) v
    simpa [Matrix.hadamard_apply] using hv
  let H := patternGraph P hsym hdiag
  have hzo : IsZeroOneMatrix P :=
    isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hP)
  have hA_eq : H.adjMatrix ℂ = P := adjMatrix_patternGraph hsym hdiag hzo
  have hdeg_eq : ∀ u : V, ∑ w : V, P u w = (H.degree u : ℂ) := fun u ↦ by
    have hnf : H.neighborFinset u = Finset.univ.filter fun w ↦ H.Adj u w := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hPw : P u w = H.adjMatrix ℂ u w := (congr_fun (congr_fun hA_eq u) w).symm
    rw [hPw, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  let u₀ := Classical.arbitrary V
  refine ⟨hsym, hdiag, inferInstance, H.degree u₀, fun v ↦ ?_⟩
  have hrow := row_sum_eq_of_mem_adjacencyAlgebra_of_isPP hG hP_alg hsym v u₀
  rw [hdeg_eq v, hdeg_eq u₀] at hrow
  exact_mod_cast hrow

omit [Fintype V] in
private lemma autPermMatrix_inv (g : Equiv.Perm V) :
    autPermMatrix g⁻¹ = (autPermMatrix g)ᵀ := by
  ext u v; rw [Matrix.transpose_apply, autPermMatrix_apply, autPermMatrix_apply]
  have hiff : g⁻¹ v = u ↔ g u = v :=
    ⟨fun h ↦ by rw [← h]; change (g * g⁻¹) v = v; simp,
     fun h ↦ by rw [← h]; change (g⁻¹ * g) u = u; simp⟩
  by_cases h : g u = v
  · simp [h, hiff.mpr h]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hiff.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

omit [Fintype V] in
private lemma autPermMatrix_injective : Function.Injective (autPermMatrix : Equiv.Perm V → _) := by
  intro g₁ g₂ heq
  ext v
  have h1 : autPermMatrix g₁ (g₁ v) v = 1 := by simp [autPermMatrix_apply]
  rw [heq, autPermMatrix_apply] at h1
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne] at h1
  exact zero_ne_one h1

/-- The subgroup `{g : Equiv.Perm V | autPermMatrix g ∈ G.adjacencyAlgebra ℂ}` (`main.tex:401–403`),
which is an abelian subgroup of exponent `2`. -/
def permInAdjacencyAlgebraSubgroup (G : SimpleGraph V) [DecidableRel G.Adj] :
    Subgroup (Equiv.Perm V) where
  carrier := {g : Equiv.Perm V | autPermMatrix g ∈ G.adjacencyAlgebra ℂ}
  one_mem' := by simp [(G.adjacencyAlgebra ℂ).one_mem]
  mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
    change autPermMatrix (g₁ * g₂) ∈ G.adjacencyAlgebra ℂ
    rw [autPermMatrix_mul]
    exact (G.adjacencyAlgebra ℂ).mul_mem hg₁ hg₂
  inv_mem' := fun {g} hg ↦ by
    change autPermMatrix g⁻¹ ∈ G.adjacencyAlgebra ℂ
    rw [autPermMatrix_inv, (G.isSymm_of_mem_adjacencyAlgebra hg).eq]
    exact hg

/-- Every element of `permInAdjacencyAlgebraSubgroup G` has order dividing `2` (`g * g = 1`). -/
theorem permInAdjacencyAlgebraSubgroup_mul_self (G : SimpleGraph V) [DecidableRel G.Adj]
    {g : Equiv.Perm V} (hg : g ∈ permInAdjacencyAlgebraSubgroup G) : g * g = 1 := by
  have hmem : autPermMatrix g ∈ G.adjacencyAlgebra ℂ := hg
  have hsym := G.isSymm_of_mem_adjacencyAlgebra hmem
  apply autPermMatrix_injective
  rw [autPermMatrix_mul, autPermMatrix_one]
  calc autPermMatrix g * autPermMatrix g
      = autPermMatrix g * (autPermMatrix g)ᵀ := by rw [hsym.eq]
    _ = autPermMatrix g * autPermMatrix g⁻¹ := by rw [autPermMatrix_inv]
    _ = autPermMatrix (g * g⁻¹) := (autPermMatrix_mul g g⁻¹).symm
    _ = 1 := by simp

/-- Any two elements of `permInAdjacencyAlgebraSubgroup G` commute. -/
theorem permInAdjacencyAlgebraSubgroup_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    {g₁ g₂ : Equiv.Perm V} (h₁ : g₁ ∈ permInAdjacencyAlgebraSubgroup G)
    (h₂ : g₂ ∈ permInAdjacencyAlgebraSubgroup G) : g₁ * g₂ = g₂ * g₁ := by
  apply autPermMatrix_injective
  rw [autPermMatrix_mul, autPermMatrix_mul]
  exact G.mul_comm_of_mem_adjacencyAlgebra h₁ h₂

/-- **Remark (`main.tex:401–403`)**: in a pattern polynomial graph on nonempty finite vertices,
any permutation matrix `autPermMatrix g ∈ G.adjacencyAlgebra ℂ` belongs to `graphPatternMatrices G`,
satisfies `(autPermMatrix g) ^ 2 = 1`, and has `g * g = 1`. -/
theorem permMatrix_in_adjacencyAlgebra_mem_patternMatrices [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsPatternPolynomial G)
    {g : Equiv.Perm V} (hg : autPermMatrix g ∈ G.adjacencyAlgebra ℂ) :
    autPermMatrix g ∈ graphPatternMatrices G ∧ (autPermMatrix g) ^ 2 = 1 ∧ g * g = 1 := by
  have hsq_g : g * g = 1 := permInAdjacencyAlgebraSubgroup_mul_self G hg
  have hsq_mat : (autPermMatrix g) ^ 2 = 1 := by
    rw [sq, ← autPermMatrix_mul, hsq_g, autPermMatrix_one]
  refine ⟨?_, hsq_mat, hsq_g⟩
  let W := graphCoherentClosure G
  have hzo : IsZeroOneMatrix (autPermMatrix g) := fun u v ↦ by
    rw [autPermMatrix_apply]; split_ifs <;> simp
  have hne0 : autPermMatrix g ≠ 0 := fun h0 ↦ by
    let v₀ := Classical.arbitrary V
    have hv := congr_fun (congr_fun h0 (g v₀)) v₀
    simp [autPermMatrix_apply] at hv
  have hmemW : autPermMatrix g ∈ W := by
    rw [← CoherentAlgebra.mem_toSubalgebra,
      ← (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mp hG]
    exact hg
  obtain ⟨S, hSsub, hSne, hsum⟩ := cor_sb hmemW hzo hne0
  rw [← graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial G hG] at hSsub
  let rowCard (P : Matrix V V ℂ) (u : V) : ℕ := (Finset.univ.filter fun v ↦ P u v = 1).card
  have hrow_nat : ∀ P ∈ S, ∀ u : V, ∑ v : V, P u v = (rowCard P u : ℂ) := fun P hP u ↦ by
    have hPzo := isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hSsub hP)
    rw [isZeroOneMatrix_iff] at hPzo
    dsimp only [rowCard]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases hPzo u v with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpos_row : ∀ P ∈ S, ∀ u : V, 1 ≤ rowCard P u := fun P hP u ↦ by
    have hPm := hSsub hP
    have hP_alg : P ∈ G.adjacencyAlgebra ℂ := by
      rw [← Subalgebra.mem_toSubmodule, hG.adjacencyAlgebra_eq_patternSubspace,
        graphPatternSubspace_def, patternSubspace_def, ← graphPatternMatrices_def]
      exact Submodule.subset_span hPm
    have hPsym := G.isSymm_of_mem_adjacencyAlgebra hP_alg
    obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero
      (isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hPm))
      (ne_zero_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hPm))
    have hrow := row_sum_eq_of_mem_adjacencyAlgebra_of_isPP hG hP_alg hPsym u x
    rw [hrow_nat P hP u, hrow_nat P hP x] at hrow
    have hceq : rowCard P u = rowCard P x := by exact_mod_cast hrow
    rw [hceq]
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
  let u₀ := Classical.arbitrary V
  have hsum_row : ∑ v : V, autPermMatrix g u₀ v = 1 := by
    rw [Finset.sum_eq_single (g⁻¹ u₀)]
    · simp [autPermMatrix_apply]
    · intro w _ hne
      have hw : g w ≠ u₀ := fun h ↦ hne (by rw [← h, Equiv.Perm.inv_def, g.symm_apply_apply])
      simp [autPermMatrix_apply, hw]
    · simp
  have hsum_card : ((∑ P ∈ S, rowCard P u₀ : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_sum]
    calc ∑ P ∈ S, (rowCard P u₀ : ℂ)
        = ∑ P ∈ S, ∑ v : V, P u₀ v := Finset.sum_congr rfl fun P hP ↦ (hrow_nat P hP u₀).symm
      _ = ∑ v : V, (∑ P ∈ S, P) u₀ v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.sum_apply]
      _ = 1 := by rw [← hsum, hsum_row]
  have hsum_nat : ∑ P ∈ S, rowCard P u₀ = 1 := by exact_mod_cast hsum_card
  have hS_nat : S.card ≤ 1 := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ P ∈ S, rowCard P u₀ := Finset.sum_le_sum fun P hP ↦ hpos_row P hP u₀
      _ = 1 := hsum_nat
  have hS_eq : S.card = 1 := le_antisymm hS_nat (Finset.card_pos.mpr hSne)
  obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp hS_eq
  rw [hP₀, Finset.sum_singleton] at hsum
  rw [hsum]
  exact hSsub (hP₀ ▸ Finset.mem_singleton_self P₀)

/-- **Edge-regular lemma (`main.tex:470–478`)**: if `G` is a pattern polynomial graph on nonempty
finite vertices and `G.adjMatrix ℂ ∈ graphPatternMatrices G`, then `G.IsEdgeRegular`. -/
theorem isEdgeRegular_of_isPatternPolynomial_adjMatrix_mem [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsPatternPolynomial G)
    (hA : G.adjMatrix ℂ ∈ graphPatternMatrices G) : G.IsEdgeRegular := by
  obtain ⟨k, hreg⟩ := (lem_pp_connected_and_regular G hG).2
  have hA2_sub : (G.adjMatrix ℂ) ^ 2 ∈ graphPatternSubspace G := by
    rw [← hG.adjacencyAlgebra_eq_patternSubspace, Subalgebra.mem_toSubmodule]
    exact pow_mem (G.adjMatrix_mem_adjacencyAlgebra ℂ) 2
  rw [graphPatternSubspace_def, mem_patternSubspace_iff, ← graphPatternMatrices_def] at hA2_sub
  obtain ⟨c, hc⟩ := hA2_sub
  have hcn : ∀ x y : V, G.Adj x y →
      (Fintype.card (G.commonNeighbors x y) : ℂ) = c (G.adjMatrix ℂ) := fun x y hxy ↦ by
    have hnf : G.neighborFinset x ∩ G.neighborFinset y =
        Finset.univ.filter fun w ↦ G.Adj x w ∧ G.Adj w y := by
      ext w; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    have hsq : ((G.adjMatrix ℂ) ^ 2) x y = (Fintype.card (G.commonNeighbors x y) : ℂ) := by
      rw [sq, Matrix.mul_apply, ← G.card_neighborFinset_inter_eq_card_commonNeighbors x y, hnf,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hx : G.Adj x w <;> by_cases hy : G.Adj w y <;>
        simp [SimpleGraph.adjMatrix_apply, hx, hy]
    have hrhs : (∑ P ∈ graphPatternMatrices G, c P • P) x y = c (G.adjMatrix ℂ) := by
      rw [Matrix.sum_apply, Finset.sum_eq_single (G.adjMatrix ℂ)]
      · simp [SimpleGraph.adjMatrix_apply, hxy]
      · intro P hP hne
        have hd := areHadamardDisjoint_of_mem_patternMatrixFinset
          (graphPatternMatrices_def G ▸ hP) (graphPatternMatrices_def G ▸ hA) hne
        rw [areHadamardDisjoint_iff] at hd
        have h0 : P x y * (G.adjMatrix ℂ) x y = 0 := by
          simpa [Matrix.hadamard_apply] using congr_fun (congr_fun hd x) y
        simp only [SimpleGraph.adjMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
          mul_one] at h0
        simp [h0]
      · intro hmem; exact absurd hA hmem
    rw [← hsq, hc, hrhs]
  rw [SimpleGraph.isEdgeRegular_iff]
  by_cases hex : ∃ x₀ y₀ : V, G.Adj x₀ y₀
  · obtain ⟨x₀, y₀, hxy₀⟩ := hex
    refine ⟨Fintype.card V, k, Fintype.card (G.commonNeighbors x₀ y₀),
      SimpleGraph.isEdgeRegularWith_iff.mpr ⟨rfl, Fintype.card_pos, hreg, fun x y hxy ↦ ?_⟩⟩
    have hcx := (hcn x y hxy).trans (hcn x₀ y₀ hxy₀).symm
    exact_mod_cast hcx
  · push Not at hex
    exact ⟨Fintype.card V, k, 0, SimpleGraph.isEdgeRegularWith_iff.mpr
      ⟨rfl, Fintype.card_pos, hreg, fun x y hxy ↦ absurd hxy (hex x y)⟩⟩

end PatternGraphsPermMatricesAndEdgeRegular

end Papers.arxiv_1106_4745
