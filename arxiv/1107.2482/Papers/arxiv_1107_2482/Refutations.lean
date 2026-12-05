module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Jindal, Gazal Kochar, Manjish Pal,
   "Maximum Matchings via Glauber Dynamics", arXiv:1107.2482, https://arxiv.org/abs/1107.2482.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Coupling
public import Papers.arxiv_1107_2482.Conductance
import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analysis and Refutations of Section 5 Coupling, Mixing, and Algorithm Claims

This module formalizes the exact mathematical status of Section 5 of Anant Jindal, Gazal Kochar,
and Manjish Pal, *Maximum Matchings via Glauber Dynamics* (`arXiv:1107.2482`), matching the
authors' own Important Remark (`main.tex:141-145`):

* **Literal contraction of Definition 1's joint chain (`main.tex:414-422`, `461-486`)**:
  `proposedJointChain` is sticky (`proposedJointChain_isSticky`) and satisfies Lemma 2's exact
  expected-distance contraction `E[Φ(σ_{t+1}, η_{t+1})] = Φ(σ_t, η_t) * (1 - 1 / m)`
  (`lemma_expected_distance_proposedJointChain`).
* **Refutation of the coupling claim (`main.tex:424`, `main.tex:141-145`)**:
  On every star graph `K_{1, d}` (`d ≥ 2`, including the 3-vertex path `P_3 = K_{1, 2}`) and for
  every fugacity `λ > 0`, `proposedJointChain` does **not** have the right marginals and is not a
  Markovian coupling of `glauberChain` (`proposedJointChain_not_isMarkovianCoupling`).
* **Refutation of Lemma 2 for any valid coupling (`main.tex:461-463`)**:
  Via Kantorovich duality on `K_{1, d}`, every valid one-step coupling of `glauberChain` started
  at `(∅, {e₀})` has expected symmetric-difference distance at least
  `(d - 1)(1 + 2λ) / (d (1 + λ))` (`starGraph_valid_coupling_expected_symmDiff_ge`). In
  particular, on `P_3` (`m = 2`) no valid coupling achieves `(1 - 1 / m) Φ` for any `λ > 0`
  (`lemma_expected_distance_refuted_for_valid_coupling`), and on `K_{1, 3}` (`m = 3`) every valid
  coupling strictly expands `Φ` whenever `λ > 1`
  (`starGraph3_no_contractive_coupling_of_one_lt_lam`).
* **Refutation of Lemma 3 (`main.tex:491-493`, `505`)**:
  An explicit eigenfunction of `glauberChain` on `K_{1, d}` (`d ≥ 2`) with eigenvalue
  `1 - 1 / (d (1 + λ))` yields `T_{mix} ≥ d (1 + λ) - 1` (`starGraph_mixingTime_ge`) via
  `Cslib.Probability.MarkovChain.IsStationary.inv_one_sub_abs_sub_one_mul_log_le`. Consequently,
  `T_{mix}` cannot be bounded independently of `λ` even on `P_3`
  (`lemma_mixingTime_not_lambda_independent`), violates `m log(4en)` at `λ = 2^m` on `P_3`
  (`lemma_mixingTime_explicit_bound_refuted`), and violates `C * m * log n` for every constant `C`
  at `λ = 2^m` (`lemma_mixingTime_upper_bound_refuted`).
* **Refutation of Theorem 3 (`\label{prob}`, `main.tex:528-531`)**:
  On the 11-vertex, 10-edge tree `broomGraph 8` started from the valid non-maximum matching
  `bridgeMatching 8` (a suboptimal maximal matching of size `1 < 2`), Algorithm 1 (`RandMatching`,
  `λ = 2^10`) ends on a maximum matching with probability `< 20 / 189` for every step count
  `steps ≤ 10 m log n + 1` (`theorem_prob_refuted`). More generally, on `broomGraph d` the success
  probability after `steps` steps is at most `steps / ((d + 2)(1 + λ))`
  (`broomGraph_probMaxMatching_le`).
* **Joint non-vacuity (`nonvacuity_standing_hypotheses`)**:
  Concrete verification that all standing hypotheses and positive theorems apply jointly on
  non-degenerate finite graphs (`starGraph 2` and `broomGraph 8`).
-/

public section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability Cslib.Probability.PMF SimpleGraph

namespace Papers.arxiv_1107_2482

/-! ### Part 1: Literal Contraction of Definition 1's Proposed Joint Chain -/

section ProposedChainContraction

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The proposed joint chain of Definition 1 is sticky on the diagonal (`main.tex:383`). -/
theorem proposedJointChain_isSticky {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    (proposedJointChain G lam hlam hE).IsSticky := by
  intro σ w hw
  have hw_pos : 0 < ((proposedJointChain G lam hlam hE) (σ, σ) w).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw) (PMF.apply_ne_top _ _)
  rw [proposedJointChain_apply_toReal] at hw_pos
  have hsum_pos : 0 < ∑ e ∈ G.edgeFinset, ((proposedEdgeStep G lam hlam (σ, σ) e) w).toReal :=
    pos_of_mul_pos_right hw_pos (inv_nonneg.mpr (Nat.cast_nonneg _))
  obtain ⟨e, _, he_pos⟩ :
      ∃ e ∈ G.edgeFinset, 0 < ((proposedEdgeStep G lam hlam (σ, σ) e) w).toReal := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  by_cases hcan : σ.CanInsert e
  · classical
    rw [proposedEdgeStep_apply_toReal_of_both G hlam ⟨hcan, hcan⟩] at he_pos
    by_cases h1 : w = (σ.tryInsert e, σ.tryInsert e)
    · rw [h1]
    · by_cases h2 : w = (σ.erase e, σ.erase e)
      · rw [h2]
      · simp [h1, h2] at he_pos
  · rw [proposedEdgeStep_of_neither_canInsert G hlam hcan hcan] at he_pos
    by_cases hw_eq : w = (σ, σ)
    · rw [hw_eq]
    · simp [PMF.pure_apply_of_ne _ _ hw_eq] at he_pos

/-- **Literal Lemma 2 on Definition 1's joint chain (`main.tex:461-486`)**: Under the proposed
joint chain `proposedJointChain` (which is **not** a valid coupling of `glauberChain`), the
one-step expected symmetric-difference distance satisfies
`E[Φ(σ_{t+1}, η_{t+1})] = Φ(σ_t, η_t) * (1 - 1 / m)`. -/
theorem lemma_expected_distance_proposedJointChain {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (p : Matching G × Matching G) :
    ∑ q, ((proposedJointChain G lam hlam hE) p q).toReal *
        (Matching.symmDiffCard q.1 q.2 : ℝ) =
      (Matching.symmDiffCard p.1 p.2 : ℝ) * (1 - 1 / (G.edgeFinset.card : ℝ)) := by
  classical
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  set D : Finset (Sym2 V) := symmDiff p.1.edges p.2.edges
  have hD_sub : D ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (G.mem_edgeFinset).mpr (p.1.mem_edgeSet h1)
    · exact (G.mem_edgeFinset).mpr (p.2.mem_edgeSet h2)
  have h_erase_sd : ∀ e : Sym2 V,
      symmDiff (p.1.erase e).edges (p.2.erase e).edges = D.erase e := by
    intro e
    ext e'
    simp only [D, Finset.mem_symmDiff, Matching.mem_erase_edges, Finset.mem_erase]
    by_cases h' : e' = e
    · subst h'; simp
    · simp [h']
  have h_ins_sd : ∀ e : Sym2 V, p.1.CanInsert e → p.2.CanInsert e →
      symmDiff (p.1.tryInsert e).edges (p.2.tryInsert e).edges = D.erase e := by
    intro e h1 h2
    ext e'
    simp only [D, Finset.mem_symmDiff, Matching.mem_tryInsert_edges_of_canInsert h1,
      Matching.mem_tryInsert_edges_of_canInsert h2, Finset.mem_erase]
    by_cases h' : e' = e
    · subst h'; simp
    · simp [h']
  have h_erase_card : ∀ e : Sym2 V,
      ((D.erase e).card : ℝ) = (D.card : ℝ) - if e ∈ D then 1 else 0 := by
    intro e
    by_cases he : e ∈ D
    · have hc : (D.erase e).card + 1 = D.card := Finset.card_erase_add_one he
      have hcR : ((D.erase e).card : ℝ) + 1 = (D.card : ℝ) := by exact_mod_cast hc
      rw [ite_eq_left he]
      linarith
    · rw [ite_eq_right he, Finset.erase_eq_of_notMem he, sub_zero]
  have h_edge_exp : ∀ e ∈ G.edgeFinset,
      ∑ q, ((proposedEdgeStep G lam hlam p e) q).toReal *
          (Matching.symmDiffCard q.1 q.2 : ℝ) =
        (D.card : ℝ) - if e ∈ D then 1 else 0 := by
    intro e _
    by_cases hboth : p.1.CanInsert e ∧ p.2.CanInsert e
    · rw [proposedEdgeStep_of_both_canInsert_expect G hlam hboth]
      rw [Matching.symmDiffCard_eq, Matching.symmDiffCard_eq,
        h_ins_sd e hboth.1 hboth.2, h_erase_sd e, h_erase_card e]
      have h1 : lam / (1 + lam) + 1 / (1 + lam) = 1 := by field_simp [hden]; ring
      calc (lam / (1 + lam)) * ((D.card : ℝ) - if e ∈ D then 1 else 0) +
            (1 / (1 + lam)) * ((D.card : ℝ) - if e ∈ D then 1 else 0)
          = (lam / (1 + lam) + 1 / (1 + lam)) * ((D.card : ℝ) - if e ∈ D then 1 else 0) := by ring
        _ = (D.card : ℝ) - if e ∈ D then 1 else 0 := by rw [h1, one_mul]
    · by_cases hor : p.1.CanInsert e ∨ p.2.CanInsert e
      · rw [proposedEdgeStep_of_xor_canInsert G hlam hboth hor]
        have hpure : ∑ q, ((PMF.pure (p.1.erase e, p.2.erase e)) q).toReal *
            (Matching.symmDiffCard q.1 q.2 : ℝ) =
            (Matching.symmDiffCard (p.1.erase e) (p.2.erase e) : ℝ) := by
          simp [apply_ite ENNReal.toReal]
        rw [hpure, Matching.symmDiffCard_eq, h_erase_sd e, h_erase_card e]
      · push Not at hor
        rw [proposedEdgeStep_of_neither_canInsert G hlam hor.1 hor.2]
        have hnotD : e ∉ D := by
          intro hmem
          rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hor.1 (Matching.canInsert_of_mem h1)
          · exact hor.2 (Matching.canInsert_of_mem h2)
        have hpure : ∑ q, ((PMF.pure p) q).toReal *
            (Matching.symmDiffCard q.1 q.2 : ℝ) =
            (Matching.symmDiffCard p.1 p.2 : ℝ) := by
          simp [apply_ite ENNReal.toReal]
        rw [hpure, Matching.symmDiffCard_eq, ite_eq_right hnotD, sub_zero]
  rw [proposedJointChain_expect, Finset.sum_congr rfl h_edge_exp, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
  have hf : G.edgeFinset.filter (· ∈ D) = D :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hD_sub)
  rw [hf, Matching.symmDiffCard_eq]
  field_simp [hm_ne]
  ring

end ProposedChainContraction

/-! ### Part 2: Star Graphs `K_{1, d}` (Including `P_3 = K_{1, 2}` and `K_{1, 3}`) -/

section StarGraphs

/-- The star graph `K_{1, d}` on `Fin (d + 1)` with hub `0` and leaves `1, ..., d`.
Note that `starGraph 2` is the 3-vertex, 2-edge path `P_3`, and `starGraph 3` is `K_{1, 3}`. -/
def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Adjacency characterization for `starGraph d`. -/
theorem starGraph_adj_iff {d : ℕ} {u v : Fin (d + 1)} :
    (starGraph d).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

instance (d : ℕ) : DecidableRel (starGraph d).Adj := fun _ _ =>
  decidable_of_iff _ starGraph_adj_iff.symm

/-- The `i`-th spoke edge `s(0, i.succ)` of `starGraph d`. -/
def starEdge (d : ℕ) (i : Fin d) : Sym2 (Fin (d + 1)) := s(0, i.succ)

theorem starEdge_mem_edgeSet (d : ℕ) (i : Fin d) : starEdge d i ∈ (starGraph d).edgeSet := by
  exact Or.inl ⟨rfl, Fin.succ_ne_zero i⟩

theorem starEdge_mem_edgeFinset (d : ℕ) (i : Fin d) : starEdge d i ∈ (starGraph d).edgeFinset :=
  ((starGraph d).mem_edgeFinset).mpr (starEdge_mem_edgeSet d i)

theorem starEdge_injective (d : ℕ) : Function.Injective (starEdge d) := by
  intro i j hij
  unfold starEdge at hij
  have hmem : i.succ ∈ s((0 : Fin (d + 1)), j.succ) := hij ▸ Sym2.mem_mk_right 0 i.succ
  rcases Sym2.mem_iff.mp hmem with h0 | heq
  · exact absurd h0 (Fin.succ_ne_zero i)
  · exact Fin.succ_inj.mp heq

theorem starGraph_edgeFinset_eq (d : ℕ) :
    (starGraph d).edgeFinset = Finset.univ.image (starEdge d) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro hadj
      rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv
        exact ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hu
        exact ⟨i, Sym2.eq_swap⟩
    · rintro ⟨i, heq⟩
      rw [← heq]
      exact starEdge_mem_edgeSet d i

theorem starGraph_edgeFinset_card (d : ℕ) : (starGraph d).edgeFinset.card = d := by
  rw [starGraph_edgeFinset_eq, Finset.card_image_of_injective _ (starEdge_injective d),
    Finset.card_univ, Fintype.card_fin]

theorem starGraph_edgeFinset_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (starGraph d).edgeFinset.Nonempty := by
  rw [← Finset.card_pos, starGraph_edgeFinset_card]
  omega

/-- The singleton matching `{starEdge d i}` in `starGraph d`. -/
def starSingleton (d : ℕ) (i : Fin d) : Matching (starGraph d) :=
  Matching.singleton (starEdge_mem_edgeSet d i)

theorem starSingleton_injective (d : ℕ) : Function.Injective (starSingleton d) := by
  intro i j hij
  have h := congrArg Matching.edges hij
  simp only [starSingleton, Matching.singleton_edges, Finset.singleton_inj] at h
  exact starEdge_injective d h

theorem starSingleton_ne_empty (d : ℕ) (i : Fin d) :
    starSingleton d i ≠ Matching.empty (starGraph d) := by
  intro heq
  have h := congrArg Matching.card heq
  simp [starSingleton] at h

/-- Every edge of `starGraph d` is incident to the hub `0`. -/
private theorem zero_mem_of_mem_starGraph_edgeSet {d : ℕ} {e : Sym2 (Fin (d + 1))}
    (he : e ∈ (starGraph d).edgeSet) : (0 : Fin (d + 1)) ∈ e := by
  have he' : e ∈ (starGraph d).edgeFinset := ((starGraph d).mem_edgeFinset).mpr he
  rw [starGraph_edgeFinset_eq, Finset.mem_image] at he'
  obtain ⟨i, -, rfl⟩ := he'
  exact Sym2.mem_mk_left 0 i.succ

/-- Every matching in `starGraph d` is either empty or a singleton `{starEdge d i}`. -/
theorem starGraph_matching_cases {d : ℕ} (M : Matching (starGraph d)) :
    M = Matching.empty (starGraph d) ∨ ∃ i : Fin d, M = starSingleton d i := by
  by_cases hemp : M.edges = ∅
  · exact Or.inl (Matching.ext (hemp.trans Matching.empty_edges.symm))
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have heG : e ∈ (starGraph d).edgeFinset := ((starGraph d).mem_edgeFinset).mpr (M.mem_edgeSet he)
    rw [starGraph_edgeFinset_eq, Finset.mem_image] at heG
    obtain ⟨i, -, rfl⟩ := heG
    refine Or.inr ⟨i, Matching.ext ?_⟩
    ext e'
    simp only [starSingleton, Matching.singleton_edges, Finset.mem_singleton]
    constructor
    · intro he'
      by_contra hne
      exact M.disjoint_endpoints he' he hne 0
        (zero_mem_of_mem_starGraph_edgeSet (M.mem_edgeSet he'))
        (zero_mem_of_mem_starGraph_edgeSet (M.mem_edgeSet he))
    · rintro rfl
      exact he

theorem starSingleton_not_canInsert_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ¬ (starSingleton d i).CanInsert (starEdge d j) := by
  intro hcan
  have hdisj := (Matching.canInsert_iff.mp hcan).2 (starEdge d i)
    (by simp [starSingleton]) (fun h => hij (starEdge_injective d h)) 0
    (Sym2.mem_mk_left 0 j.succ)
  exact hdisj (Sym2.mem_mk_left 0 i.succ)

/-- Exact transition probabilities of `glauberChain` from `empty` on `starGraph d`. -/
private theorem glauberChain_star_empty_apply {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (M : Matching (starGraph d)) :
    ((glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty hd))
      (Matching.empty (starGraph d)) M).toReal =
      if M = Matching.empty (starGraph d) then 1 / (1 + lam)
      else lam / ((d : ℝ) * (1 + lam)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  rcases starGraph_matching_cases M with rfl | ⟨i, rfl⟩
  · rw [ite_eq_left rfl, glauberChain_apply_toReal, starGraph_edgeFinset_card]
    have hterm : ∀ e ∈ (starGraph d).edgeFinset,
        ((glauberEdgeStep (starGraph d) lam hlam (Matching.empty (starGraph d)) e)
          (Matching.empty (starGraph d))).toReal = 1 / (1 + lam) := by
      intro e he
      have heS : e ∈ (starGraph d).edgeSet := ((starGraph d).mem_edgeFinset).mp he
      have hins : (Matching.empty (starGraph d)).CanInsert e := Matching.canInsert_empty heS
      have hne : Matching.empty (starGraph d) ≠ (Matching.empty (starGraph d)).tryInsert e := by
        intro heq
        have hc := Matching.card_tryInsert_of_notMem (by simp) hins
        rw [← heq, Matching.card_empty] at hc
        omega
      have her : Matching.empty (starGraph d) = (Matching.empty (starGraph d)).erase e :=
        (Matching.erase_of_notMem (by simp)).symm
      rw [glauberEdgeStep_apply_toReal, ite_eq_right hne, ite_eq_left her, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, starGraph_edgeFinset_card, nsmul_eq_mul]
    field_simp [hd_ne, hden]
  · rw [ite_eq_right (starSingleton_ne_empty d i)]
    have hins : (Matching.empty (starGraph d)).CanInsert (starEdge d i) :=
      Matching.canInsert_empty (starEdge_mem_edgeSet d i)
    have htry : (Matching.empty (starGraph d)).tryInsert (starEdge d i) = starSingleton d i := by
      ext e
      simp [Matching.mem_tryInsert_edges_of_canInsert hins, starSingleton]
    rw [← htry, glauberChain_apply_tryInsert_of_notMem (starGraph d) hlam
      (starGraph_edgeFinset_nonempty hd) (by simp) hins, starGraph_edgeFinset_card]

/-- Exact transition probabilities of `glauberChain` from `starSingleton d i` on `starGraph d`. -/
private theorem glauberChain_star_singleton_apply {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin d) (M : Matching (starGraph d)) :
    ((glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty hd))
      (starSingleton d i) M).toReal =
      if M = starSingleton d i then 1 - 1 / ((d : ℝ) * (1 + lam))
      else if M = Matching.empty (starGraph d) then 1 / ((d : ℝ) * (1 + lam))
      else 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  have hmax : (starSingleton d i).IsMaxMatching := by
    rw [Matching.isMaxMatching_iff]
    intro M'
    rcases starGraph_matching_cases M' with rfl | ⟨j, rfl⟩
    · simp [starSingleton]
    · simp [starSingleton]
  rcases starGraph_matching_cases M with rfl | ⟨j, rfl⟩
  · rw [ite_eq_right (starSingleton_ne_empty d i).symm, ite_eq_left rfl]
    have her : (starSingleton d i).erase (starEdge d i) = Matching.empty (starGraph d) := by
      ext e
      simp [starSingleton]
    rw [← her, glauberChain_apply_erase_of_mem (starGraph d) hlam
      (starGraph_edgeFinset_nonempty hd) (by simp [starSingleton]), starGraph_edgeFinset_card]
  · by_cases hij : j = i
    · subst hij
      rw [ite_eq_left rfl,
        glauberChain_self_of_isMaxMatching (starGraph d) hlam (starGraph_edgeFinset_nonempty hd)
          hmax, starGraph_edgeFinset_card]
      simp [starSingleton]
    · rw [ite_eq_right (fun h => hij (starSingleton_injective d h)),
        ite_eq_right (starSingleton_ne_empty d j), glauberChain_apply_toReal]
      have hzero : ∀ e ∈ (starGraph d).edgeFinset,
          ((glauberEdgeStep (starGraph d) lam hlam (starSingleton d i) e)
            (starSingleton d j)).toReal = 0 := by
        intro e he
        rw [starGraph_edgeFinset_eq, Finset.mem_image] at he
        obtain ⟨k, -, rfl⟩ := he
        rw [glauberEdgeStep_apply_toReal]
        have h1 : starSingleton d j ≠ (starSingleton d i).tryInsert (starEdge d k) := by
          by_cases hki : k = i
          · subst hki
            rw [Matching.tryInsert_of_mem (by simp [starSingleton])]
            exact fun h => hij (starSingleton_injective d h)
          · rw [Matching.tryInsert_of_not_canInsert
              (starSingleton_not_canInsert_of_ne (Ne.symm hki))]
            exact fun h => hij (starSingleton_injective d h)
        have h2 : starSingleton d j ≠ (starSingleton d i).erase (starEdge d k) := by
          by_cases hki : k = i
          · rw [hki]
            have her : (starSingleton d i).erase (starEdge d i) = Matching.empty (starGraph d) := by
              ext e'; simp [starSingleton]
            rw [her]
            exact starSingleton_ne_empty d j
          · have hne_e : starEdge d k ≠ starEdge d i := fun h => hki (starEdge_injective d h)
            rw [Matching.erase_of_notMem (by simp [starSingleton, hne_e])]
            exact fun h => hij (starSingleton_injective d h)
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]

/-! ### Part 3: Refutation of Definition 1's Coupling Claim (`main.tex:424`) -/

/-- **Refutation of Definition 1's coupling claim (`main.tex:424`, `main.tex:141-145`)**:
On every star graph `K_{1, d}` with `d ≥ 2` (in particular on the 3-vertex path `P_3 = K_{1, 2}`)
and for every fugacity `λ > 0`, the proposed joint chain `proposedJointChain` of Definition 1 does
**not** have the right marginals to be a Markovian coupling of `glauberChain`. -/
theorem proposedJointChain_not_isMarkovianCoupling {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ (glauberChain (starGraph d) lam hlam
        (starGraph_edgeFinset_nonempty (by omega))).IsMarkovianCoupling
      (proposedJointChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega))) := by
  intro hc
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have h01 : e0 ≠ e1 := by simp [e0, e1]
  let σ : Matching (starGraph d) := Matching.empty (starGraph d)
  let η : Matching (starGraph d) := starSingleton d e0
  let τ : Matching (starGraph d) := starSingleton d e1
  have hE := starGraph_edgeFinset_nonempty (d := d) (by omega)
  have hfst := congrArg (fun μ : PMF (Matching (starGraph d)) => (μ τ).toReal) (hc.map_fst (σ, η))
  -- RHS: Under `glauberChain`, `σ = ∅` moves to `τ = {e1}` w.p. `λ / (d(1 + λ)) > 0`.
  have hrhs : ((glauberChain (starGraph d) lam hlam hE) σ τ).toReal =
      lam / ((d : ℝ) * (1 + lam)) := by
    have h := glauberChain_star_empty_apply (by omega : 1 ≤ d) hlam τ
    rw [ite_eq_right (starSingleton_ne_empty d e1)] at h
    exact h
  -- LHS: Under `proposedJointChain (σ, η)`, the first coordinate never moves to `τ = {e1}`.
  have hlhs :
      (((proposedJointChain (starGraph d) lam hlam hE) (σ, η)).map Prod.fst τ).toReal = 0 := by
    have hsum : (((proposedJointChain (starGraph d) lam hlam hE) (σ, η)).map Prod.fst τ).toReal =
        ∑ q : Matching (starGraph d) × Matching (starGraph d),
          ((proposedJointChain (starGraph d) lam hlam hE) (σ, η) q).toReal *
            if q.1 = τ then (1 : ℝ) else 0 := by
      have hm := Cslib.Probability.PMF.sum_map_mul
        ((proposedJointChain (starGraph d) lam hlam hE) (σ, η)) Prod.fst
        (fun x : Matching (starGraph d) => if x = τ then (1 : ℝ) else 0)
      simpa using hm
    rw [hsum, proposedJointChain_expect]
    have hzero : ∀ e ∈ (starGraph d).edgeFinset,
        ∑ q : Matching (starGraph d) × Matching (starGraph d),
          ((proposedEdgeStep (starGraph d) lam hlam (σ, η) e) q).toReal *
            (if q.1 = τ then (1 : ℝ) else 0) = 0 := by
      intro e he
      rw [starGraph_edgeFinset_eq, Finset.mem_image] at he
      obtain ⟨k, -, rfl⟩ := he
      by_cases hk : k = e0
      · subst hk
        have h1 : σ.CanInsert (starEdge d e0) :=
          Matching.canInsert_empty (starEdge_mem_edgeSet d e0)
        have h2 : η.CanInsert (starEdge d e0) :=
          Matching.canInsert_of_mem (by simp [η, starSingleton])
        rw [proposedEdgeStep_of_both_canInsert_expect (starGraph d) hlam ⟨h1, h2⟩]
        have htry : σ.tryInsert (starEdge d e0) = starSingleton d e0 := by
          ext e'; simp [σ, Matching.mem_tryInsert_edges_of_canInsert h1, starSingleton]
        have her : σ.erase (starEdge d e0) = σ := Matching.erase_of_notMem (by simp [σ])
        have hne1 : σ.tryInsert (starEdge d e0) ≠ τ := by
          rw [htry]; exact fun h => h01 (starSingleton_injective d h)
        have hne2 : σ.erase (starEdge d e0) ≠ τ := by
          rw [her]; exact (starSingleton_ne_empty d e1).symm
        simp [hne1, hne2]
      · have h1 : σ.CanInsert (starEdge d k) := Matching.canInsert_empty (starEdge_mem_edgeSet d k)
        have h2 : ¬ η.CanInsert (starEdge d k) :=
          starSingleton_not_canInsert_of_ne (Ne.symm hk)
        rw [proposedEdgeStep_of_xor_canInsert (starGraph d) hlam (fun h => h2 h.2) (Or.inl h1)]
        have hpure : ∑ q : Matching (starGraph d) × Matching (starGraph d),
            ((PMF.pure (σ.erase (starEdge d k), η.erase (starEdge d k))) q).toReal *
              (if q.1 = τ then (1 : ℝ) else 0) =
            if σ.erase (starEdge d k) = τ then (1 : ℝ) else 0 := by
          rw [Finset.sum_eq_single (σ.erase (starEdge d k), η.erase (starEdge d k))]
          · simp
          · intro q _ hq
            simp [PMF.pure_apply_of_ne _ _ hq]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hpure, Matching.erase_of_notMem (by simp [σ]),
          ite_eq_right (starSingleton_ne_empty d e1).symm]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hpos : 0 < lam / ((d : ℝ) * (1 + lam)) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  linarith

/-! ### Part 4: Refutation of Lemma 2 for Any Valid Coupling (`main.tex:461-463`) -/

/-- **Kantorovich lower bound on `K_{1, d}` (`d ≥ 2`)**: For every valid one-step coupling `ω` of
`glauberChain` from `∅` and `{e₀}`, the expected symmetric-difference distance is at least
`(d - 1)(1 + 2λ) / (d (1 + λ))`. -/
theorem starGraph_valid_coupling_expected_symmDiff_ge {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : 0 < lam)
    (ω : PMF (Matching (starGraph d) × Matching (starGraph d)))
    (h1 : ω.map Prod.fst =
      (glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega)))
        (Matching.empty (starGraph d)))
    (h2 : ω.map Prod.snd =
      (glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega)))
        (starSingleton d ⟨0, by omega⟩)) :
    ((d - 1 : ℝ) * (1 + 2 * lam)) / ((d : ℝ) * (1 + lam)) ≤
      ∑ p, (ω p).toReal * (Matching.symmDiffCard p.1 p.2 : ℝ) := by
  let e0 : Fin d := ⟨0, by omega⟩
  let g : Matching (starGraph d) → ℝ := fun M =>
    if M = starSingleton d e0 then 0
    else if M = Matching.empty (starGraph d) then 1
    else 2
  have hlip : ∀ a b : Matching (starGraph d), g a - g b ≤ (Matching.symmDiffCard a b : ℝ) := by
    intro a b
    rcases starGraph_matching_cases a with rfl | ⟨i, rfl⟩ <;>
      rcases starGraph_matching_cases b with rfl | ⟨j, rfl⟩
    · simp [g, Matching.symmDiffCard_self]
    · by_cases hj : j = e0
      · subst hj
        have hsd :
            Matching.symmDiffCard (Matching.empty (starGraph d)) (starSingleton d e0) = 1 := by
          rw [Matching.symmDiffCard_eq]
          simp [starSingleton, symmDiff_def]
        simp [g, (starSingleton_ne_empty d e0).symm, hsd]
      · have hne : starSingleton d j ≠ starSingleton d e0 := fun h =>
          hj (starSingleton_injective d h)
        simp only [g, ite_eq_right (starSingleton_ne_empty d e0).symm, ↓reduceIte,
          ite_eq_right hne, ite_eq_right (starSingleton_ne_empty d j)]
        linarith [Nat.cast_nonneg (α := ℝ)
          (Matching.symmDiffCard (Matching.empty (starGraph d)) (starSingleton d j))]
    · by_cases hi : i = e0
      · subst hi
        simp only [g, ↓reduceIte, ite_eq_right (starSingleton_ne_empty d e0).symm]
        linarith [Nat.cast_nonneg (α := ℝ)
          (Matching.symmDiffCard (starSingleton d e0) (Matching.empty (starGraph d)))]
      · have hne : starSingleton d i ≠ starSingleton d e0 := fun h =>
          hi (starSingleton_injective d h)
        have hsd :
            Matching.symmDiffCard (starSingleton d i) (Matching.empty (starGraph d)) = 1 := by
          rw [Matching.symmDiffCard_eq]
          simp [starSingleton, symmDiff_def]
        simp [g, hne, starSingleton_ne_empty d i, (starSingleton_ne_empty d e0).symm, hsd]
        norm_num
    · by_cases hi : i = e0 <;> by_cases hj : j = e0
      · subst hi; subst hj; simp [g, Matching.symmDiffCard_self]
      · subst hi
        have hne : starSingleton d j ≠ starSingleton d e0 := fun h =>
          hj (starSingleton_injective d h)
        simp only [g, ite_eq_left rfl, ite_eq_right hne,
          ite_eq_right (starSingleton_ne_empty d j)]
        linarith [Nat.cast_nonneg (α := ℝ)
          (Matching.symmDiffCard (starSingleton d e0) (starSingleton d j))]
      · subst hj
        have hne : starSingleton d i ≠ starSingleton d e0 := fun h =>
          hi (starSingleton_injective d h)
        have hsd : Matching.symmDiffCard (starSingleton d i) (starSingleton d e0) = 2 := by
          rw [Matching.symmDiffCard_eq]
          have hpair : symmDiff (starSingleton d i).edges (starSingleton d e0).edges =
              {starEdge d i, starEdge d e0} := by
            ext e
            simp only [starSingleton, Matching.singleton_edges, Finset.mem_symmDiff,
              Finset.mem_singleton, Finset.mem_insert]
            have hne_e : starEdge d i ≠ starEdge d e0 := fun h => hi (starEdge_injective d h)
            constructor
            · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, hne_e⟩
              · exact Or.inr ⟨rfl, hne_e.symm⟩
          rw [hpair, Finset.card_pair (fun h => hi (starEdge_injective d h))]
        simp [g, hne, starSingleton_ne_empty d i, hsd]
      · have hnei : starSingleton d i ≠ starSingleton d e0 := fun h =>
          hi (starSingleton_injective d h)
        have hnej : starSingleton d j ≠ starSingleton d e0 := fun h =>
          hj (starSingleton_injective d h)
        simp only [g, ite_eq_right hnei, ite_eq_right hnej,
          ite_eq_right (starSingleton_ne_empty d i), ite_eq_right (starSingleton_ne_empty d j)]
        linarith [Nat.cast_nonneg (α := ℝ)
          (Matching.symmDiffCard (starSingleton d i) (starSingleton d j))]
  have hdual : (∑ x, ((ω.map Prod.fst) x).toReal * g x) -
      (∑ y, ((ω.map Prod.snd) y).toReal * g y) ≤
      ∑ p, (ω p).toReal * (Matching.symmDiffCard p.1 p.2 : ℝ) := by
    rw [Cslib.Probability.PMF.sum_map_mul, Cslib.Probability.PMF.sum_map_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hlip p.1 p.2) ENNReal.toReal_nonneg
  have hE1 : ∑ x, ((ω.map Prod.fst) x).toReal * g x =
      1 / (1 + lam) + 2 * (d - 1 : ℝ) * (lam / ((d : ℝ) * (1 + lam))) := by
    rw [h1]
    have hsplit : ∑ x : Matching (starGraph d),
        ((glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega)))
          (Matching.empty (starGraph d)) x).toReal * g x =
        ∑ x : Matching (starGraph d),
          if x = Matching.empty (starGraph d) then 1 / (1 + lam)
          else if x = starSingleton d e0 then 0
          else 2 * (lam / ((d : ℝ) * (1 + lam))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [glauberChain_star_empty_apply (by omega : 1 ≤ d) hlam x]
      by_cases hx1 : x = Matching.empty (starGraph d)
      · subst hx1
        simp [g, (starSingleton_ne_empty d e0).symm]
      · by_cases hx2 : x = starSingleton d e0
        · subst hx2
          simp [g, starSingleton_ne_empty d e0]
        · simp [g, hx1, hx2, mul_comm]
    rw [hsplit]
    have hcard_all : Fintype.card (Matching (starGraph d)) = d + 1 := by
      let f : Option (Fin d) → Matching (starGraph d) := fun o =>
        match o with
        | none => Matching.empty (starGraph d)
        | some i => starSingleton d i
      have hbij : Function.Bijective f := by
        constructor
        · rintro (_ | i) (_ | j) h
          · rfl
          · exact absurd h (starSingleton_ne_empty d j).symm
          · exact absurd h (starSingleton_ne_empty d i)
          · exact congrArg some (starSingleton_injective d h)
        · intro M
          rcases starGraph_matching_cases M with rfl | ⟨i, rfl⟩
          · exact ⟨none, rfl⟩
          · exact ⟨some i, rfl⟩
      rw [← Fintype.card_of_bijective hbij, Fintype.card_option, Fintype.card_fin]
    have hrest_card :
        (Finset.univ.filter fun x : Matching (starGraph d) =>
          x ≠ Matching.empty (starGraph d) ∧ x ≠ starSingleton d e0).card = d - 1 := by
      have hcomp : (Finset.univ.filter fun x : Matching (starGraph d) =>
          x ≠ Matching.empty (starGraph d) ∧ x ≠ starSingleton d e0) =
          Finset.univ \ {Matching.empty (starGraph d), starSingleton d e0} := by
        ext x; simp [Finset.mem_sdiff]
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_all,
        Finset.card_pair (starSingleton_ne_empty d e0).symm]
      omega
    have hrew : ∑ x : Matching (starGraph d),
        (if x = Matching.empty (starGraph d) then 1 / (1 + lam)
         else if x = starSingleton d e0 then 0
         else 2 * (lam / ((d : ℝ) * (1 + lam)))) =
        1 / (1 + lam) +
          ∑ x ∈ Finset.univ.filter (fun x : Matching (starGraph d) =>
            x ≠ Matching.empty (starGraph d) ∧ x ≠ starSingleton d e0),
            2 * (lam / ((d : ℝ) * (1 + lam))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Matching.empty (starGraph d)))]
      simp only [↓reduceIte]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨starSingleton_ne_empty d e0, Finset.mem_univ _⟩)]
      simp only [ite_eq_right (starSingleton_ne_empty d e0), ↓reduceIte, zero_add]
      have hfilt : (Finset.univ.erase (Matching.empty (starGraph d))).erase (starSingleton d e0) =
          Finset.univ.filter (fun x : Matching (starGraph d) =>
            x ≠ Matching.empty (starGraph d) ∧ x ≠ starSingleton d e0) := by
        ext x; simp [and_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right hx'.1, ite_eq_right hx'.2]
    rw [hrew, Finset.sum_const, hrest_card, nsmul_eq_mul]
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
    rw [hd_sub]
    ring
  have hE2 : ∑ y, ((ω.map Prod.snd) y).toReal * g y = 1 / ((d : ℝ) * (1 + lam)) := by
    rw [h2]
    have hrew : ∀ y : Matching (starGraph d),
        ((glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega)))
          (starSingleton d e0) y).toReal * g y =
        if y = Matching.empty (starGraph d) then 1 / ((d : ℝ) * (1 + lam)) else 0 := by
      intro y
      rw [glauberChain_star_singleton_apply (by omega : 1 ≤ d) hlam e0 y]
      by_cases hy1 : y = starSingleton d e0
      · subst hy1
        simp [g, starSingleton_ne_empty d e0]
      · by_cases hy2 : y = Matching.empty (starGraph d)
        · subst hy2
          simp [g, (starSingleton_ne_empty d e0).symm]
        · simp [hy1, hy2]
    rw [Finset.sum_congr rfl fun y _ => hrew y]
    simp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  have halg : (1 / (1 + lam) + 2 * (d - 1 : ℝ) * (lam / ((d : ℝ) * (1 + lam)))) -
      1 / ((d : ℝ) * (1 + lam)) = ((d - 1 : ℝ) * (1 + 2 * lam)) / ((d : ℝ) * (1 + lam)) := by
    field_simp [hd_ne, hden]
    ring
  linarith

/-- **Refutation of Lemma 2 (`main.tex:461-463`) for any valid coupling**:
On the 3-vertex, 2-edge path `starGraph 2` (`m = 2`) and for every fugacity `λ > 0`, **no** valid
Markovian coupling `Q` of `glauberChain` can satisfy Lemma 2's contraction
`E_Q[Φ(σ', η')] ≤ (1 - 1 / m) Φ(σ, η)` (in fact, at `(∅, {e₀})` with `Φ = 1`, every valid coupling
satisfies `E_Q[Φ'] ≥ (1 + 2λ) / (2(1 + λ)) > 1 / 2 = (1 - 1 / 2) * 1`). -/
theorem lemma_expected_distance_refuted_for_valid_coupling {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ Q : MarkovChain (Matching (starGraph 2) × Matching (starGraph 2)),
      (glauberChain (starGraph 2) lam hlam
        (starGraph_edgeFinset_nonempty (by decide))).IsMarkovianCoupling Q ∧
      ∀ p : Matching (starGraph 2) × Matching (starGraph 2),
        ∑ q, (Q p q).toReal * (Matching.symmDiffCard q.1 q.2 : ℝ) ≤
          (Matching.symmDiffCard p.1 p.2 : ℝ) * (1 - 1 / ((starGraph 2).edgeFinset.card : ℝ)) := by
  rintro ⟨Q, hQ, hcontr⟩
  let p0 : Matching (starGraph 2) × Matching (starGraph 2) :=
    (Matching.empty (starGraph 2), starSingleton 2 ⟨0, by decide⟩)
  have hlb := starGraph_valid_coupling_expected_symmDiff_ge (d := 2) (by decide) hlam
    (Q p0) (hQ.map_fst p0) (hQ.map_snd p0)
  have hub := hcontr p0
  have hsd : Matching.symmDiffCard p0.1 p0.2 = 1 := by
    rw [Matching.symmDiffCard_eq]
    simp [p0, starSingleton, symmDiff_def]
  rw [hsd, starGraph_edgeFinset_card] at hub
  have hden : 0 < (2 : ℝ) * (1 + lam) := by positivity
  have hstrict : (1 / 2 : ℝ) < ((2 - 1 : ℝ) * (1 + 2 * lam)) / ((2 : ℝ) * (1 + lam)) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  norm_num at hub hstrict hlb
  linarith

/-- Stronger refutation on `K_{1, 3}` (`m = 3`): whenever `λ > 1`, **every** valid coupling of
`glauberChain` strictly **increases** expected symmetric-difference distance from `(∅, {e₀})`. -/
theorem starGraph3_no_contractive_coupling_of_one_lt_lam {lam : ℝ} (hlam1 : 1 < lam) :
    ∀ ω : PMF (Matching (starGraph 3) × Matching (starGraph 3)),
      ω.map Prod.fst =
        (glauberChain (starGraph 3) lam (by linarith)
          (starGraph_edgeFinset_nonempty (by decide))) (Matching.empty (starGraph 3)) →
      ω.map Prod.snd =
        (glauberChain (starGraph 3) lam (by linarith)
          (starGraph_edgeFinset_nonempty (by decide))) (starSingleton 3 ⟨0, by decide⟩) →
      (Matching.symmDiffCard (Matching.empty (starGraph 3))
        (starSingleton 3 ⟨0, by decide⟩) : ℝ) <
        ∑ p, (ω p).toReal * (Matching.symmDiffCard p.1 p.2 : ℝ) := by
  intro ω h1 h2
  have hlb := starGraph_valid_coupling_expected_symmDiff_ge (d := 3) (by decide)
    (by linarith) ω h1 h2
  have hsd : Matching.symmDiffCard (Matching.empty (starGraph 3))
      (starSingleton 3 ⟨0, by decide⟩) = 1 := by
    rw [Matching.symmDiffCard_eq]
    simp [starSingleton, symmDiff_def]
  rw [hsd]
  have hstrict : (1 : ℝ) < ((3 - 1 : ℝ) * (1 + 2 * lam)) / ((3 : ℝ) * (1 + lam)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  norm_num at hstrict hlb ⊢
  linarith

/-! ### Part 5: Refutation of Lemma 3 (`T_{mix} = O(m log n)`, `main.tex:491-493`) -/

/-- Exact eigenfunction of `glauberChain` on `K_{1, d}` (`d ≥ 2`) with eigenvalue
`1 - 1 / (d (1 + λ))`. -/
private theorem starGraph_eigenfunction {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ f : Matching (starGraph d) → ℝ, f ≠ 0 ∧
      (glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega))).stepOp f =
        (1 - 1 / ((d : ℝ) * (1 + lam))) • f := by
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have h01 : e0 ≠ e1 := by simp [e0, e1]
  have hs01 : starSingleton d e0 ≠ starSingleton d e1 := fun h =>
    h01 (starSingleton_injective d h)
  let f : Matching (starGraph d) → ℝ := fun M =>
    if M = starSingleton d e0 then 1 else if M = starSingleton d e1 then -1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hval := congrFun hf0 (starSingleton d e0)
    simp [f] at hval
  · ext M
    rw [MarkovChain.stepOp_apply, Pi.smul_apply, smul_eq_mul]
    have hE := starGraph_edgeFinset_nonempty (d := d) (by omega)
    rcases starGraph_matching_cases M with rfl | ⟨i, rfl⟩
    · have hsum : ∑ y : Matching (starGraph d),
          ((glauberChain (starGraph d) lam hlam hE) (Matching.empty (starGraph d)) y).toReal *
            f y =
          ((glauberChain (starGraph d) lam hlam hE) (Matching.empty (starGraph d))
            (starSingleton d e0)).toReal * 1 +
          ((glauberChain (starGraph d) lam hlam hE) (Matching.empty (starGraph d))
            (starSingleton d e1)).toReal * (-1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (starSingleton d e0))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase (starSingleton d e0)).erase (starSingleton d e1),
            ((glauberChain (starGraph d) lam hlam hE) (Matching.empty (starGraph d)) y).toReal *
              f y = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have h1 : y ≠ starSingleton d e1 := (Finset.mem_erase.mp hy).1
          have h0 : y ≠ starSingleton d e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          simp [f, h0, h1]
        rw [hrest, add_zero]
        simp [f, hs01.symm]
      rw [hsum, glauberChain_star_empty_apply (by omega : 1 ≤ d) hlam (starSingleton d e0),
        glauberChain_star_empty_apply (by omega : 1 ≤ d) hlam (starSingleton d e1),
        ite_eq_right (starSingleton_ne_empty d e0), ite_eq_right (starSingleton_ne_empty d e1)]
      simp [f, (starSingleton_ne_empty d e0).symm, (starSingleton_ne_empty d e1).symm]
    · have hsum : ∑ y : Matching (starGraph d),
          ((glauberChain (starGraph d) lam hlam hE) (starSingleton d i) y).toReal * f y =
          (1 - 1 / ((d : ℝ) * (1 + lam))) * f (starSingleton d i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (starSingleton d i))]
        have hrest : ∑ y ∈ Finset.univ.erase (starSingleton d i),
            ((glauberChain (starGraph d) lam hlam hE) (starSingleton d i) y).toReal * f y = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y ≠ starSingleton d i := (Finset.mem_erase.mp hy).1
          rw [glauberChain_star_singleton_apply (by omega : 1 ≤ d) hlam i y, ite_eq_right hne]
          by_cases hemp : y = Matching.empty (starGraph d)
          · subst hemp
            simp [f, (starSingleton_ne_empty d e0).symm, (starSingleton_ne_empty d e1).symm]
          · simp [hemp]
        rw [hrest, add_zero,
          glauberChain_star_singleton_apply (by omega : 1 ≤ d) hlam i (starSingleton d i),
          ite_eq_left rfl]
      exact hsum

/-- **Exact mixing-time lower bound on `K_{1, d}` (`d ≥ 2`)**: For every `d ≥ 2`, every `λ > 0`,
and every `t : ℕ` with `T_{mix}(K_{1, d}, λ) ≤ t`, we have `d (1 + λ) - 1 ≤ t`. -/
theorem starGraph_mixingTime_ge {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {t : ℕ}
    (ht : paperMixingTime
      (glauberChain (starGraph d) lam hlam (starGraph_edgeFinset_nonempty (by omega)))
      (gibbsPMF (starGraph d) lam hlam) ≤ t) :
    (d : ℝ) * (1 + lam) - 1 ≤ (t : ℝ) := by
  have hE := starGraph_edgeFinset_nonempty (d := d) (by omega)
  obtain ⟨f, hf0, hf⟩ := starGraph_eigenfunction hd hlam
  set μ : ℝ := 1 - 1 / ((d : ℝ) * (1 + lam))
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdenom : 1 < (d : ℝ) * (1 + lam) := by nlinarith
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    rw [sub_pos, div_lt_one (by linarith)]
    exact hdenom
  have hμ_lt1 : μ < 1 := by
    dsimp only [μ]
    have : 0 < 1 / ((d : ℝ) * (1 + lam)) := div_pos zero_lt_one (by linarith)
    linarith
  have habs_μ : |μ| = μ := abs_of_pos hμ_pos
  have habs_lt1 : |μ| < 1 := by rwa [habs_μ]
  rw [paperMixingTime_eq] at ht
  have hspec := (glauberChain_isStationary (starGraph d) hlam hE).inv_one_sub_abs_sub_one_mul_log_le
    habs_lt1 hf0 hf paperMixThreshold_pos ht
  have hlog : Real.log (1 / (2 * paperMixThreshold)) = 1 := by
    rw [paperMixThreshold_eq]
    have hexp : 1 / (2 * (1 / (2 * Real.exp 1))) = Real.exp 1 := by
      field_simp [(Real.exp_pos 1).ne']
    rw [hexp, Real.log_exp]
  rw [habs_μ, hlog, mul_one] at hspec
  have hinv : (1 - μ)⁻¹ = (d : ℝ) * (1 + lam) := by
    dsimp only [μ]
    field_simp [(by linarith : (d : ℝ) * (1 + lam) ≠ 0)]
    ring
  linarith

/-- **Refutation 3a of Lemma 3 (`main.tex:63-64, 203, 491-493`)**:
Even on the fixed 3-vertex, 2-edge graph `P_3 = starGraph 2`, `T_{mix}` is **not** bounded
independently of `λ`: for every `B : ℝ`, there exists `λ > 0` such that `T_{mix}(P_3, λ) > B`. -/
theorem lemma_mixingTime_not_lambda_independent (B : ℝ) :
    ∃ (lam : ℝ) (hlam : 0 < lam),
      ∀ t : ℕ, paperMixingTime
        (glauberChain (starGraph 2) lam hlam (starGraph_edgeFinset_nonempty (by decide)))
        (gibbsPMF (starGraph 2) lam hlam) ≤ t → B < (t : ℝ) := by
  refine ⟨max B 0 + 1, by positivity, fun t ht => ?_⟩
  have hge := starGraph_mixingTime_ge (d := 2) (by decide) (lam := max B 0 + 1) (by positivity) ht
  have hB : B ≤ max B 0 := le_max_left B 0
  have h0 : 0 ≤ max B 0 := le_max_right B 0
  norm_num at hge
  linarith

/-- **Refutation 3b of Lemma 3's explicit bound (`main.tex:505, 514`)**:
At the paper's chosen fugacity `λ = 2 ^ m`, the explicit mixing-time bound `T_{mix} ≤ m log(4en)`
from `main.tex:505` already fails on the 3-vertex, 2-edge path `starGraph 2` (`n = 3, m = 2,
λ = 4`), where `T_{mix} ≥ 9 > 2 log(12 e)`. -/
theorem lemma_mixingTime_explicit_bound_refuted :
    ∀ t : ℕ, paperMixingTime
      (glauberChain (starGraph 2) ((2 : ℝ) ^ (starGraph 2).edgeFinset.card) (by positivity)
        (starGraph_edgeFinset_nonempty (by decide)))
      (gibbsPMF (starGraph 2) ((2 : ℝ) ^ (starGraph 2).edgeFinset.card) (by positivity)) ≤ t →
      ((starGraph 2).edgeFinset.card : ℝ) *
        Real.log (4 * Real.exp 1 * (Fintype.card (Fin 3) : ℝ)) < (t : ℝ) := by
  intro t ht
  have hge := starGraph_mixingTime_ge (d := 2) (by decide)
    (lam := (2 : ℝ) ^ (starGraph 2).edgeFinset.card) (by positivity) ht
  rw [starGraph_edgeFinset_card] at hge ⊢
  have h9 : (9 : ℝ) ≤ (t : ℝ) := by
    norm_num at hge
    exact_mod_cast hge
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have h12e : 4 * Real.exp 1 * (Fintype.card (Fin 3) : ℝ) < Real.exp 4 := by
    have h4 : (2.7 : ℝ) ^ 4 < Real.exp 4 := by
      have hpow := pow_lt_pow_left₀ he_gt (by norm_num) (by decide : 4 ≠ 0)
      rwa [← Real.exp_nat_mul, mul_one] at hpow
    have hc3 : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    rw [hc3]
    norm_num at h4 ⊢
    linarith
  have hlog : Real.log (4 * Real.exp 1 * (Fintype.card (Fin 3) : ℝ)) < 4 := by
    have h := Real.log_lt_log (by positivity) h12e
    rwa [Real.log_exp] at h
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast2]
  linarith

private theorem sq_lt_two_pow_of_five_le : ∀ k : ℕ, 5 ≤ k → k * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 : 2 * n + 1 < n * n := by nlinarith
    calc (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
      _ < n * n + n * n := by omega
      _ < 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- **Refutation 3c of Lemma 3 (`T_{mix} = O(m log n)`, `main.tex:491-493`) at `λ = 2 ^ m`**:
For every constant `C : ℝ`, there exists a bipartite graph `G = starGraph d` (`n = d + 1`
vertices, `m = d` edges, `m ≥ 2`) such that at `λ = 2 ^ m` every `t` with `T_{mix}(G, 2 ^ m) ≤ t`
satisfies `C * (m * log n) < t`. Thus `T_{mix} ≠ O(m log n)` even when `λ = 2 ^ m`. -/
theorem lemma_mixingTime_upper_bound_refuted (C : ℝ) :
    ∃ (d : ℕ) (hd : 2 ≤ d),
      ∀ t : ℕ, paperMixingTime
        (glauberChain (starGraph d) ((2 : ℝ) ^ (starGraph d).edgeFinset.card) (by positivity)
          (starGraph_edgeFinset_nonempty (by omega)))
        (gibbsPMF (starGraph d) ((2 : ℝ) ^ (starGraph d).edgeFinset.card) (by positivity)) ≤ t →
        C * (((starGraph d).edgeFinset.card : ℝ) * Real.log (Fintype.card (Fin (d + 1)) : ℝ)) <
          (t : ℝ) := by
  let d : ℕ := max 5 (⌈max C 0⌉₊ + 1)
  have hd5 : 5 ≤ d := le_max_left _ _
  have hd2 : 2 ≤ d := by omega
  refine ⟨d, hd2, fun t ht => ?_⟩
  have hge := starGraph_mixingTime_ge hd2
    (lam := (2 : ℝ) ^ (starGraph d).edgeFinset.card) (by positivity) ht
  rw [starGraph_edgeFinset_card] at hge ⊢
  have hCd : C ≤ (d : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max C 0⌉₊ : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 5 (⌈max C 0⌉₊ + 1)))
    linarith
  have hlog : Real.log (Fintype.card (Fin (d + 1)) : ℝ) ≤ (d : ℝ) := by
    have hcard : (Fintype.card (Fin (d + 1)) : ℝ) = (d : ℝ) + 1 := by simp
    rw [hcard]
    have hexp : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp (d : ℝ)
    have h := Real.log_le_log (by positivity) hexp
    rwa [Real.log_exp] at h
  have hsq : ((d : ℝ) * (d : ℝ)) < (2 : ℝ) ^ d := by
    have := sq_lt_two_pow_of_five_le d hd5
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (Fintype.card (Fin (d + 1)) : ℝ) :=
    Real.log_nonneg (by simp)
  have h1 : C * ((d : ℝ) * Real.log (Fintype.card (Fin (d + 1)) : ℝ)) ≤
      (d : ℝ) * ((d : ℝ) * (d : ℝ)) := by
    calc C * ((d : ℝ) * Real.log (Fintype.card (Fin (d + 1)) : ℝ))
        ≤ (d : ℝ) * ((d : ℝ) * Real.log (Fintype.card (Fin (d + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_right hCd (mul_nonneg hd_pos.le hlog_nn)
      _ ≤ (d : ℝ) * ((d : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hd_pos.le) hd_pos.le
  have h2 : (d : ℝ) * ((d : ℝ) * (d : ℝ)) < (d : ℝ) * (2 : ℝ) ^ d :=
    mul_lt_mul_of_pos_left hsq hd_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  linarith

end StarGraphs

/-! ### Part 6: Broom Graphs and Refutation of Theorem 3 (`\label{prob}`, `main.tex:528-531`) -/

section BroomRefutation

/-- The broom tree `broomGraph d` on `Fin (d + 3)`: hub `0` adjacent to `1` and leaves
`3, ..., d + 2`, plus tip edge `{1, 2}`. For `d ≥ 1`, `broomGraph d` has `n = d + 3` vertices,
`m = d + 2` edges, maximum matching size `2`, and a suboptimal maximal matching `{s(0, 1)}` of
size `1`. -/
def broomGraph (d : ℕ) : SimpleGraph (Fin (d + 3)) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ 3 ≤ v.val)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ 3 ≤ u.val)) ∨
    (u.val = 1 ∧ v.val = 2) ∨
    (v.val = 1 ∧ u.val = 2)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Adjacency characterization for `broomGraph d`. -/
theorem broomGraph_adj_iff {d : ℕ} {u v : Fin (d + 3)} :
    (broomGraph d).Adj u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ 3 ≤ v.val)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ 3 ≤ u.val)) ∨
      (u.val = 1 ∧ v.val = 2) ∨
      (v.val = 1 ∧ u.val = 2) := Iff.rfl

instance (d : ℕ) : DecidableRel (broomGraph d).Adj := fun _ _ =>
  decidable_of_iff _ broomGraph_adj_iff.symm

/-- The bridge edge `s(0, 1)` of `broomGraph d`. -/
def broomBridgeEdge (d : ℕ) : Sym2 (Fin (d + 3)) := s(⟨0, by omega⟩, ⟨1, by omega⟩)

/-- The tip edge `s(1, 2)` of `broomGraph d`. -/
def broomTipEdge (d : ℕ) : Sym2 (Fin (d + 3)) := s(⟨1, by omega⟩, ⟨2, by omega⟩)

/-- The `i`-th leaf edge `s(0, i + 3)` of `broomGraph d`. -/
def broomLeafEdge (d : ℕ) (i : Fin d) : Sym2 (Fin (d + 3)) :=
  s(⟨0, by omega⟩, ⟨i.val + 3, by omega⟩)

theorem broomBridgeEdge_mem_edgeSet (d : ℕ) :
    broomBridgeEdge d ∈ (broomGraph d).edgeSet := by
  exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem broomTipEdge_mem_edgeSet (d : ℕ) :
    broomTipEdge d ∈ (broomGraph d).edgeSet := by
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem broomLeafEdge_mem_edgeSet (d : ℕ) (i : Fin d) :
    broomLeafEdge d i ∈ (broomGraph d).edgeSet := by
  exact Or.inl ⟨rfl, Or.inr (by simp)⟩

/-- Every edge of `broomGraph d` is either the bridge, the tip, or a leaf edge. -/
private theorem broomGraph_edge_cases {d : ℕ} {e : Sym2 (Fin (d + 3))}
    (he : e ∈ (broomGraph d).edgeSet) :
    e = broomBridgeEdge d ∨ e = broomTipEdge d ∨ ∃ i : Fin d, e = broomLeafEdge d i := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases he with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · refine Or.inl ?_
      have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
      have hv' : v = ⟨1, by omega⟩ := Fin.ext hv
      rw [hu', hv']; rfl
    · dsimp only at hu hv
      refine Or.inr (Or.inr ⟨⟨v.val - 3, by omega⟩, ?_⟩)
      have hv' : v = ⟨(v.val - 3) + 3, by omega⟩ := Fin.ext (by simp; omega)
      have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
      exact congrArg₂ (fun x y => s(x, y)) hu' hv'
    · refine Or.inl ?_
      have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
      have hu' : u = ⟨1, by omega⟩ := Fin.ext hu
      rw [hu', hv', Sym2.eq_swap]; rfl
    · dsimp only at hu hv
      refine Or.inr (Or.inr ⟨⟨u.val - 3, by omega⟩, ?_⟩)
      have hu' : u = ⟨(u.val - 3) + 3, by omega⟩ := Fin.ext (by simp; omega)
      have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun x y => s(x, y)) hv' hu'
    · refine Or.inr (Or.inl ?_)
      have hu' : u = ⟨1, by omega⟩ := Fin.ext hu
      have hv' : v = ⟨2, by omega⟩ := Fin.ext hv
      rw [hu', hv']; rfl
    · refine Or.inr (Or.inl ?_)
      have hv' : v = ⟨1, by omega⟩ := Fin.ext hv
      have hu' : u = ⟨2, by omega⟩ := Fin.ext hu
      rw [hu', hv', Sym2.eq_swap]; rfl

theorem broomGraph_edgeFinset_card (d : ℕ) : (broomGraph d).edgeFinset.card = d + 2 := by
  let f : Fin (d + 2) → Sym2 (Fin (d + 3)) := fun k =>
    if h0 : k.val = 0 then broomBridgeEdge d
    else if h1 : k.val = 1 then broomTipEdge d
    else broomLeafEdge d ⟨k.val - 2, by omega⟩
  have hmem : ∀ k : Fin (d + 2), f k ∈ (broomGraph d).edgeFinset := by
    intro k
    simp only [f, SimpleGraph.mem_edgeFinset]
    split_ifs
    · exact broomBridgeEdge_mem_edgeSet d
    · exact broomTipEdge_mem_edgeSet d
    · exact broomLeafEdge_mem_edgeSet d _
  have h1_not_leaf : ∀ i : Fin d, (⟨1, by omega⟩ : Fin (d + 3)) ∉ broomLeafEdge d i := by
    intro i hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have h2_not_bridge : (⟨2, by omega⟩ : Fin (d + 3)) ∉ broomBridgeEdge d := by
    intro hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have h2_not_leaf : ∀ i : Fin d, (⟨2, by omega⟩ : Fin (d + 3)) ∉ broomLeafEdge d i := by
    intro i hmem
    rcases Sym2.mem_iff.mp hmem with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hleaf_inj : ∀ i j : Fin d, broomLeafEdge d i = broomLeafEdge d j → i = j := by
    intro i j heq
    have hm0 : (⟨i.val + 3, by omega⟩ : Fin (d + 3)) ∈ broomLeafEdge d i := Sym2.mem_mk_right _ _
    have hm : (⟨i.val + 3, by omega⟩ : Fin (d + 3)) ∈ broomLeafEdge d j := heq ▸ hm0
    rcases Sym2.mem_iff.mp hm with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv
    · omega
    · exact Fin.ext (by omega)
  have h1_in_bridge : (⟨1, by omega⟩ : Fin (d + 3)) ∈ broomBridgeEdge d := Sym2.mem_mk_right _ _
  have h2_in_tip : (⟨2, by omega⟩ : Fin (d + 3)) ∈ broomTipEdge d := Sym2.mem_mk_right _ _
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1' ha1' hb0''
    · exact Fin.ext (by omega)
    · exfalso; exact h2_not_bridge (hab.symm ▸ h2_in_tip)
    · exfalso; exact h1_not_leaf _ (hab ▸ h1_in_bridge)
    · exfalso; exact h2_not_bridge (hab ▸ h2_in_tip)
    · exact Fin.ext (by omega)
    · exfalso; exact h2_not_leaf _ (hab ▸ h2_in_tip)
    · exfalso; exact h1_not_leaf _ (hab.symm ▸ h1_in_bridge)
    · exfalso; exact h2_not_leaf _ (hab.symm ▸ h2_in_tip)
    · have hij := hleaf_inj _ _ hab
      have hv := congrArg Fin.val hij
      dsimp only at hv
      exact Fin.ext (by omega)
  have hsurj : (broomGraph d).edgeFinset = Finset.univ.image f := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      rcases broomGraph_edge_cases he with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨⟨0, by omega⟩, by simp [f]⟩
      · exact ⟨⟨1, by omega⟩, by simp [f]⟩
      · refine ⟨⟨i.val + 2, by omega⟩, ?_⟩
        have hne1 : i.val + 2 ≠ 1 := by omega
        simp [f, hne1]
    · rintro ⟨k, rfl⟩
      exact ((broomGraph d).mem_edgeFinset).mp (hmem k)
  rw [hsurj, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem broomGraph_edgeFinset_nonempty (d : ℕ) : (broomGraph d).edgeFinset.Nonempty := by
  rw [← Finset.card_pos, broomGraph_edgeFinset_card]
  omega

/-- Every matching in `broomGraph d` has cardinality at most `2` (every edge hits vertex `0` or
vertex `1`). -/
theorem broomGraph_matching_card_le_two (d : ℕ) (M : Matching (broomGraph d)) : M.card ≤ 2 := by
  have hcover : ∀ e ∈ M.edges,
      (⟨0, by omega⟩ : Fin (d + 3)) ∈ e ∨ (⟨1, by omega⟩ : Fin (d + 3)) ∈ e := by
    intro e he
    rcases broomGraph_edge_cases (M.mem_edgeSet he) with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Sym2.mem_mk_left _ _)
    · exact Or.inr (Sym2.mem_mk_left _ _)
    · exact Or.inl (Sym2.mem_mk_left _ _)
  let s0 := M.edges.filter fun e => (⟨0, by omega⟩ : Fin (d + 3)) ∈ e
  let s1 := M.edges.filter fun e => (⟨1, by omega⟩ : Fin (d + 3)) ∈ e
  have hs0 : s0.card ≤ 1 := Finset.card_le_one.mpr fun e1 he1 e2 he2 => by
    by_contra hne
    exact M.disjoint_endpoints (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 hne
      ⟨0, by omega⟩ (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
  have hs1 : s1.card ≤ 1 := Finset.card_le_one.mpr fun e1 he1 e2 he2 => by
    by_contra hne
    exact M.disjoint_endpoints (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 hne
      ⟨1, by omega⟩ (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
  have hsub : M.edges ⊆ s0 ∪ s1 := fun e he => by
    rw [Finset.mem_union]
    rcases hcover e he with h0 | h1
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, h1⟩)
  have hle : M.edges.card ≤ s0.card + s1.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Matching.card_eq_edges_card]
  omega

theorem broomGraph_maxMatchingSize {d : ℕ} (hd : 1 ≤ d) :
    Matching.maxMatchingSize (broomGraph d) = 2 := by
  let eL := broomLeafEdge d ⟨0, by omega⟩
  let eT := broomTipEdge d
  have hdisj_LT : ∀ v : Fin (d + 3), v ∈ eL → v ∉ eT := by
    intro v h1 h2
    rcases Sym2.mem_iff.mp h1 with rfl | rfl <;>
      rcases Sym2.mem_iff.mp h2 with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hne : eL ≠ eT := by
    intro heq
    have h0L : (⟨0, by omega⟩ : Fin (d + 3)) ∈ eL := Sym2.mem_mk_left _ _
    exact hdisj_LT _ h0L (heq ▸ h0L)
  let M2 : Matching (broomGraph d) :=
    { edges := {eL, eT}
      mem_edgeSet := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact broomLeafEdge_mem_edgeSet d ⟨0, by omega⟩
        · rw [Finset.mem_singleton.mp he']
          exact broomTipEdge_mem_edgeSet d
      disjoint_endpoints := by
        intro e1 h1 e2 h2 hne' v hv1 hv2
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact hne' rfl
        · rw [Finset.mem_singleton.mp h2'] at hv2
          exact hdisj_LT v hv1 hv2
        · rw [Finset.mem_singleton.mp h1'] at hv1
          exact hdisj_LT v hv2 hv1
        · exact hne' ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm) }
  have hM2_card : M2.card = 2 := by
    rw [Matching.card_eq_edges_card]
    exact Finset.card_pair hne
  have hle : Matching.maxMatchingSize (broomGraph d) ≤ 2 := by
    obtain ⟨Mmax, hMmax⟩ := Matching.exists_isMaxMatching (broomGraph d)
    rw [← hMmax.eq_card]
    exact broomGraph_matching_card_le_two d Mmax
  have hge : 2 ≤ Matching.maxMatchingSize (broomGraph d) := by
    rw [← hM2_card]
    exact Matching.card_le_maxMatchingSize M2
  omega

/-- The suboptimal maximal matching `{s(0, 1)}` of size `1` in `broomGraph d`. -/
def bridgeMatching (d : ℕ) : Matching (broomGraph d) :=
  Matching.singleton (broomBridgeEdge_mem_edgeSet d)

theorem bridgeMatching_not_isMaxMatching {d : ℕ} (hd : 1 ≤ d) :
    ¬ (bridgeMatching d).IsMaxMatching := by
  intro hmax
  have hc := hmax.eq_card
  rw [broomGraph_maxMatchingSize hd] at hc
  simp [bridgeMatching] at hc

/-- Exact self-loop probability at the suboptimal maximal matching `bridgeMatching d`. -/
theorem glauberChain_broom_bridge_self (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ((glauberChain (broomGraph d) lam hlam (broomGraph_edgeFinset_nonempty d))
      (bridgeMatching d) (bridgeMatching d)).toReal =
      1 - 1 / (((d + 2 : ℕ) : ℝ) * (1 + lam)) := by
  have hm : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (1 + lam : ℝ) ≠ 0 := by linarith
  have hBmem : broomBridgeEdge d ∈ (broomGraph d).edgeFinset :=
    ((broomGraph d).mem_edgeFinset).mpr (broomBridgeEdge_mem_edgeSet d)
  rw [glauberChain_apply_toReal, broomGraph_edgeFinset_card]
  have hterm : ∀ e ∈ (broomGraph d).edgeFinset,
      ((glauberEdgeStep (broomGraph d) lam hlam (bridgeMatching d) e)
        (bridgeMatching d)).toReal =
        if e = broomBridgeEdge d then lam / (1 + lam) else 1 := by
    intro e he
    rw [glauberEdgeStep_apply_toReal]
    by_cases hbe : e = broomBridgeEdge d
    · subst hbe
      have ht : bridgeMatching d = (bridgeMatching d).tryInsert (broomBridgeEdge d) :=
        (Matching.tryInsert_of_mem (by simp [bridgeMatching])).symm
      have hr : bridgeMatching d ≠ (bridgeMatching d).erase (broomBridgeEdge d) := by
        intro heq
        have hc := Matching.card_erase_of_mem (M := bridgeMatching d)
          (e := broomBridgeEdge d) (by simp [bridgeMatching])
        rw [← heq] at hc
        omega
      rw [ite_eq_left rfl, ite_eq_left ht, ite_eq_right hr, add_zero]
    · have hnot : ¬ (bridgeMatching d).CanInsert e := by
        intro hcan
        have hdisj := (Matching.canInsert_iff.mp hcan).2 (broomBridgeEdge d)
          (by simp [bridgeMatching]) (Ne.symm hbe)
        rcases broomGraph_edge_cases (((broomGraph d).mem_edgeFinset).mp he) with
          rfl | rfl | ⟨i, rfl⟩
        · exact hbe rfl
        · exact hdisj ⟨1, by omega⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        · exact hdisj ⟨0, by omega⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have ht : bridgeMatching d = (bridgeMatching d).tryInsert e :=
        (Matching.tryInsert_of_not_canInsert hnot).symm
      have hr : bridgeMatching d = (bridgeMatching d).erase e :=
        (Matching.erase_of_notMem (by simp [bridgeMatching, hbe])).symm
      rw [ite_eq_right hbe, ite_eq_left ht, ite_eq_left hr]
      field_simp [hden]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hBmem]
  simp only [↓reduceIte]
  have hrest : ∑ e ∈ (broomGraph d).edgeFinset.erase (broomBridgeEdge d),
      (if e = broomBridgeEdge d then lam / (1 + lam) else (1 : ℝ)) =
      ((broomGraph d).edgeFinset.erase (broomBridgeEdge d)).card := by
    have h1 : ∀ e ∈ (broomGraph d).edgeFinset.erase (broomBridgeEdge d),
        (if e = broomBridgeEdge d then lam / (1 + lam) else (1 : ℝ)) = 1 := fun e he =>
      ite_eq_right (Finset.mem_erase.mp he).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrest]
  have hcard : ((broomGraph d).edgeFinset.erase (broomBridgeEdge d)).card = d + 1 := by
    have h := Finset.card_erase_add_one hBmem
    rw [broomGraph_edgeFinset_card] at h
    omega
  rw [hcard]
  have hc1 : ((d + 1 : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [hc1]
  field_simp [hm, hden]
  ring

/-- Staying at a state `x` for `t` consecutive steps occurs with probability at least `P(x, x)^t`.
-/
private theorem pow_self_toReal_ge {Ω : Type*} [Finite Ω] (P : MarkovChain Ω) (x : Ω) :
    ∀ t : ℕ, ((P x x).toReal) ^ t ≤ ((P ^ t) x x).toReal := by
  have : Fintype Ω := Fintype.ofFinite Ω
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [MarkovChain.pow_succ_apply, Cslib.Probability.PMF.bind_apply_toReal, pow_succ]
    have hsingle : ((P ^ t) x x).toReal * (P x x).toReal ≤
        ∑ y : Ω, ((P ^ t) x y).toReal * (P y x).toReal :=
      Finset.single_le_sum (f := fun y : Ω => ((P ^ t) x y).toReal * (P y x).toReal)
        (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
    exact (mul_le_mul_of_nonneg_right ih ENNReal.toReal_nonneg).trans hsingle

/-- **General failure bound for Algorithm 1 on `broomGraph d`**: Starting from the valid matching
`bridgeMatching d` (`d ≥ 1`), the probability of ending on a maximum matching after `steps`
Glauber steps with fugacity `λ > 0` is at most `steps / ((d + 2)(1 + λ))`. -/
theorem broomGraph_probMaxMatching_le {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (steps : ℕ) :
    probMaxMatching (broomGraph d)
      (((glauberChain (broomGraph d) lam hlam (broomGraph_edgeFinset_nonempty d)) ^ steps)
        (bridgeMatching d)) ≤
      (steps : ℝ) / (((d + 2 : ℕ) : ℝ) * (1 + lam)) := by
  set P := glauberChain (broomGraph d) lam hlam (broomGraph_edgeFinset_nonempty d)
  set x0 := bridgeMatching d
  have hstay : 1 - (steps : ℝ) / (((d + 2 : ℕ) : ℝ) * (1 + lam)) ≤ ((P ^ steps) x0 x0).toReal := by
    have hself := glauberChain_broom_bridge_self d hlam
    have hp := pow_self_toReal_ge P x0 steps
    rw [hself] at hp
    have hq_le : (1 : ℝ) / (((d + 2 : ℕ) : ℝ) * (1 + lam)) ≤ 1 := by
      have hd_ge : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
      have hden_ge : 1 ≤ ((d + 2 : ℕ) : ℝ) * (1 + lam) := by nlinarith
      exact (div_le_one (by linarith)).mpr hden_ge
    have hbern := one_add_mul_le_pow (a := -(1 / (((d + 2 : ℕ) : ℝ) * (1 + lam))))
      (by linarith) steps
    have hbern' : 1 - (steps : ℝ) / (((d + 2 : ℕ) : ℝ) * (1 + lam)) ≤
        (1 - 1 / (((d + 2 : ℕ) : ℝ) * (1 + lam))) ^ steps := by
      have hl : 1 + (steps : ℝ) * -(1 / (((d + 2 : ℕ) : ℝ) * (1 + lam))) =
          1 - (steps : ℝ) / (((d + 2 : ℕ) : ℝ) * (1 + lam)) := by ring
      have hr : 1 + -(1 / (((d + 2 : ℕ) : ℝ) * (1 + lam))) =
          1 - 1 / (((d + 2 : ℕ) : ℝ) * (1 + lam)) := by ring
      rwa [hl, hr] at hbern
    exact hbern'.trans hp
  have hle := probMaxMatching_le_one_sub_of_not_isMaxMatching (broomGraph d)
    ((P ^ steps) x0) (bridgeMatching_not_isMaxMatching hd)
  linarith

/-- **Quantitative counterexample to Theorem 3 (`\label{prob}`, `main.tex:528-531`)**:
On the concrete 11-vertex, 10-edge tree `G = broomGraph 8`, starting Algorithm 1 (`RandMatching`,
`λ = 2^m = 1024`) from the valid matching `bridgeMatching 8` (`main.tex:513`: `σ₀ ← anymatching`),
for **every** step count `steps : ℕ` with `steps ≤ 10 m log n + 1` (covering `⌊10 m log n⌋`,
`⌈10 m log n⌉`, and `⌊10 m log n⌋ + 1`), the probability of ending on a maximum matching is
strictly less than `20 / 189`. -/
theorem broomGraph8_randMatching_prob_lt (steps : ℕ)
    (hsteps : (steps : ℝ) ≤
      10 * ((broomGraph 8).edgeFinset.card : ℝ) * Real.log (Fintype.card (Fin 11) : ℝ) + 1) :
    probMaxMatching (broomGraph 8)
      (randMatchingDist (broomGraph 8) (broomGraph_edgeFinset_nonempty 8) steps
        (bridgeMatching 8)) < (20 / 189 : ℝ) := by
  rw [randMatchingDist_eq]
  have hbound := broomGraph_probMaxMatching_le (d := 8) (by decide)
    (lam := (2 : ℝ) ^ (broomGraph 8).edgeFinset.card) (by positivity) steps
  rw [broomGraph_edgeFinset_card] at hsteps
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11_lt : (Fintype.card (Fin 11) : ℝ) < Real.exp 3 := by
    have h3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
      have hpow := pow_lt_pow_left₀ he_gt (by norm_num) (by decide : 3 ≠ 0)
      rwa [← Real.exp_nat_mul, mul_one] at hpow
    have hc11 : (Fintype.card (Fin 11) : ℝ) = 11 := by norm_num
    rw [hc11]
    norm_num at h3 ⊢
    linarith
  have hlog : Real.log (Fintype.card (Fin 11) : ℝ) < 3 := by
    have h := Real.log_lt_log (by norm_num) h11_lt
    rwa [Real.log_exp] at h
  have hc11 : (Fintype.card (Fin 11) : ℝ) = 11 := by norm_num
  rw [hc11] at hlog hsteps
  have hsteps_lt : (steps : ℝ) < 301 := by norm_num at hsteps; linarith
  have hfrac : (steps : ℝ) / (((8 + 2 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ (broomGraph 8).edgeFinset.card)) <
      20 / 189 := by
    rw [broomGraph_edgeFinset_card, div_lt_iff₀ (by norm_num)]
    norm_num
    linarith
  exact lt_of_le_of_lt hbound hfrac

/-- **Refutation of Theorem 3 (`\label{prob}`, `main.tex:528-531`)**:
It is false that for every finite graph `G` with `m = |E| ≥ 1`, every valid initial matching `σ₀`,
and `steps = ⌈10 m log n⌉₊` (or any `steps ≤ 10 m log n + 1`), Algorithm 1 (`RandMatching`) ends
on a maximum matching with probability at least `20 / 189`. -/
theorem theorem_prob_refuted :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
        (σ₀ : Matching G) (steps : ℕ),
        (steps : ℝ) ≤ 10 * (G.edgeFinset.card : ℝ) * Real.log (n : ℝ) + 1 →
        (20 / 189 : ℝ) ≤ probMaxMatching G (randMatchingDist G hE steps σ₀) := by
  intro hall
  let steps : ℕ := ⌈10 * ((broomGraph 8).edgeFinset.card : ℝ) * Real.log (11 : ℝ)⌉₊
  have hsteps_le :
      (steps : ℝ) ≤ 10 * ((broomGraph 8).edgeFinset.card : ℝ) * Real.log (11 : ℝ) + 1 := by
    have hnn : 0 ≤ 10 * ((broomGraph 8).edgeFinset.card : ℝ) * Real.log (11 : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    exact (Nat.ceil_lt_add_one hnn).le
  have hge := hall 11 (broomGraph 8) (broomGraph_edgeFinset_nonempty 8) (bridgeMatching 8) steps
    (by simpa using hsteps_le)
  have hlt := broomGraph8_randMatching_prob_lt steps (by simpa using hsteps_le)
  linarith

end BroomRefutation

/-! ### Part 7: Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint non-vacuity witness**: Demonstrates on concrete non-degenerate graphs (`starGraph 2`
with 3 vertices / 2 edges and `broomGraph 8` with 11 vertices / 10 edges) that all standing
hypotheses (`G.edgeFinset.Nonempty`, `0 < λ`, nontrivial state space, valid Mathlib matching
subgraphs, positive maximum matching size) are jointly inhabited and that Lemma 1, Lemma 4,
Lemma 5, and the stationary Gibbs bound hold simultaneously on these instances. -/
theorem nonvacuity_standing_hypotheses :
    (starGraph 2).edgeFinset.Nonempty ∧
    (broomGraph 8).edgeFinset.Nonempty ∧
    Matching.maxMatchingSize (broomGraph 8) = 2 ∧
    (bridgeMatching 8).toSubgraph.IsMatching ∧
    IsErgodic (glauberChain (broomGraph 8) ((2 : ℝ) ^ 10) (by positivity)
      (broomGraph_edgeFinset_nonempty 8)) ∧
    conductance
      (glauberChain (broomGraph 8) ((2 : ℝ) ^ 10) (by positivity)
        (broomGraph_edgeFinset_nonempty 8))
      (gibbsPMF (broomGraph 8) ((2 : ℝ) ^ 10) (by positivity)) ≤ 2 / 10 ∧
    (1 / 2 : ℝ) < probMaxMatching (broomGraph 8)
      (gibbsPMF (broomGraph 8) ((2 : ℝ) ^ 10) (by positivity)) := by
  refine ⟨starGraph_edgeFinset_nonempty (by decide),
    broomGraph_edgeFinset_nonempty 8,
    broomGraph_maxMatchingSize (by decide),
    (bridgeMatching 8).toSubgraph_isMatching,
    (lemma_ergodic_stationary (broomGraph 8) (by positivity)
      (broomGraph_edgeFinset_nonempty 8)).1,
    ?_, ?_⟩
  · have hc := lemma_conductance_upper_bound (broomGraph 8) (lam := (2 : ℝ) ^ 10)
      (by positivity) (broomGraph_edgeFinset_nonempty 8)
    rw [broomGraph_maxMatchingSize (by decide), broomGraph_edgeFinset_card] at hc
    simpa using hc
  · have hg := gibbs_probMaxMatching_gt_half (broomGraph 8)
      (broomGraph_edgeFinset_nonempty 8) (lam := (2 : ℝ) ^ 10)
      (by rw [broomGraph_edgeFinset_card])
    exact hg

end NonVacuity

end Papers.arxiv_1107_2482
