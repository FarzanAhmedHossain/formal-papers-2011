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

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Definitions for Maximum Matchings via Glauber Dynamics

This module defines the combinatorial and probabilistic objects from Anant Jindal, Gazal Kochar,
and Manjish Pal, *Maximum Matchings via Glauber Dynamics* (`arXiv:1107.2482`):

* Partial matchings of a finite simple graph `G` (`Matching G`), linked 1-to-1 with Mathlib's
  `SimpleGraph.Subgraph.IsMatching` (`Matching.toSubgraph_isMatching`), together with matching
  size, maximum matchings, edge erasure/insertion, and the symmetric-difference distance `Φ`.
* The Gibbs distribution `gibbsPMF` on matchings with fugacity `λ > 0` (Section 4, `main.tex:347`).
* The matching Glauber dynamics Markov chain `glauberChain` on `Cslib.Probability.MarkovChain`
  (Section 4, `main.tex:335-342`), its mixing time at threshold `1 / (2e)` (Section 3.2,
  `main.tex:272-276`), ergodicity predicates (Section 3.1, `main.tex:249-256`), and conductance
  (Section 3.3, `main.tex:280-284`).
* The proposed joint Markov chain `proposedJointChain` from Definition 1 (`main.tex:414-422`).
* Algorithm 1 (`RandMatching`, `main.tex:511-526`) as a finite-horizon walk of `glauberChain`.
-/

public section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability Cslib.Probability.PMF SimpleGraph

namespace Papers.arxiv_1107_2482

/-! ### Partial Matchings -/

/-- A partial matching of a simple graph `G` is a finite set of edges of `G` such that no two
distinct edges share an endpoint (`main.tex:78-79`). -/
@[ext]
structure Matching {V : Type*} (G : SimpleGraph V) where
  /-- The finite set of edges in the matching. -/
  edges : Finset (Sym2 V)
  /-- Every edge in the matching belongs to the edge set of `G`. -/
  mem_edgeSet : ∀ ⦃e⦄, e ∈ edges → e ∈ G.edgeSet
  /-- Distinct edges in the matching are vertex-disjoint. -/
  disjoint_endpoints :
    ∀ ⦃e₁⦄, e₁ ∈ edges → ∀ ⦃e₂⦄, e₂ ∈ edges → e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

namespace Matching

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- The empty matching of `G`. -/
def empty (G : SimpleGraph V) : Matching G where
  edges := ∅
  mem_edgeSet := by simp
  disjoint_endpoints := by simp

instance : Inhabited (Matching G) := ⟨empty G⟩

@[simp]
theorem empty_edges : (empty G).edges = ∅ := by rfl

/-- The cardinality (number of edges) of a matching. -/
def card (M : Matching G) : ℕ := M.edges.card

theorem card_eq_edges_card (M : Matching G) : M.card = M.edges.card := by rfl

@[simp]
theorem card_empty : (empty G).card = 0 := by rfl

theorem card_eq_zero_iff {M : Matching G} : M.card = 0 ↔ M = empty G := by
  constructor
  · intro h
    ext e
    simp [Finset.card_eq_zero.mp h]
  · rintro rfl
    rfl

/-- A singleton matching consisting of a single edge `e ∈ G.edgeSet`. -/
def singleton {e : Sym2 V} (he : e ∈ G.edgeSet) : Matching G where
  edges := {e}
  mem_edgeSet := by
    intro e' he'
    simp only [Finset.mem_singleton] at he'
    rwa [he']
  disjoint_endpoints := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_singleton] at he₁ he₂
    exact absurd (he₁.trans he₂.symm) hne

@[simp]
theorem singleton_edges {e : Sym2 V} (he : e ∈ G.edgeSet) : (singleton he).edges = {e} := by rfl

@[simp]
theorem card_singleton {e : Sym2 V} (he : e ∈ G.edgeSet) : (singleton he).card = 1 :=
  Finset.card_singleton e

/-- Removing an edge `e` from a matching always yields a valid matching. -/
noncomputable def erase (M : Matching G) (e : Sym2 V) : Matching G := by
  classical
  exact
    { edges := M.edges.erase e
      mem_edgeSet := fun _ he' => M.mem_edgeSet (Finset.mem_of_mem_erase he')
      disjoint_endpoints := fun _ he₁ _ he₂ =>
        M.disjoint_endpoints (Finset.mem_of_mem_erase he₁) (Finset.mem_of_mem_erase he₂) }

@[simp]
theorem mem_erase_edges {M : Matching G} {e e' : Sym2 V} :
    e' ∈ (M.erase e).edges ↔ e' ≠ e ∧ e' ∈ M.edges := by
  classical
  change e' ∈ M.edges.erase e ↔ _
  exact Finset.mem_erase

theorem erase_edges [DecidableEq V] (M : Matching G) (e : Sym2 V) :
    (M.erase e).edges = M.edges.erase e := by
  ext e'
  simp [Finset.mem_erase]

theorem erase_of_notMem {M : Matching G} {e : Sym2 V} (he : e ∉ M.edges) :
    M.erase e = M := by
  classical
  ext e'
  simp only [mem_erase_edges, and_iff_right_iff_imp]
  rintro h rfl
  exact he h

theorem card_erase_of_mem {M : Matching G} {e : Sym2 V} (he : e ∈ M.edges) :
    (M.erase e).card + 1 = M.card := by
  classical
  simpa [card, erase_edges] using Finset.card_erase_add_one he

theorem card_erase_le (M : Matching G) (e : Sym2 V) :
    (M.erase e).card ≤ M.card := by
  classical
  simpa [card, erase_edges] using Finset.card_erase_le (s := M.edges) (a := e)

/-- Whether an edge `e` can be inserted into `M` to form a valid matching (`main.tex:341, 417-423`).
Note that if `e ∈ M.edges`, insertion is possible and leaves `M` unchanged (`main.tex:423`). -/
def CanInsert (M : Matching G) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ e' ∈ M.edges, e' ≠ e → ∀ v, v ∈ e → v ∉ e'

theorem canInsert_iff {M : Matching G} {e : Sym2 V} :
    M.CanInsert e ↔ e ∈ G.edgeSet ∧ ∀ e' ∈ M.edges, e' ≠ e → ∀ v, v ∈ e → v ∉ e' :=
  Iff.rfl

theorem canInsert_of_mem {M : Matching G} {e : Sym2 V} (he : e ∈ M.edges) : M.CanInsert e :=
  ⟨M.mem_edgeSet he, fun _ he' hne v hv hv' => M.disjoint_endpoints he he' hne.symm v hv hv'⟩

theorem canInsert_empty {e : Sym2 V} (he : e ∈ G.edgeSet) : (empty G).CanInsert e :=
  ⟨he, by simp⟩

theorem canInsert_erase {M : Matching G} {e : Sym2 V} (he : e ∈ M.edges) :
    (M.erase e).CanInsert e :=
  ⟨M.mem_edgeSet he, fun _ he' hne v hv hv' =>
    M.disjoint_endpoints he (mem_erase_edges.mp he').2 hne.symm v hv hv'⟩

/-- Insert `e` into `M` if the resulting edge set is a valid matching; otherwise keep `M`. -/
noncomputable def tryInsert (M : Matching G) (e : Sym2 V) : Matching G := by
  classical
  exact if h : M.CanInsert e then
    { edges := insert e M.edges
      mem_edgeSet := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | hmem
        · exact h.1
        · exact M.mem_edgeSet hmem
      disjoint_endpoints := by
        intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact hne rfl
        · exact h.2 _ h2 hne.symm v hv₁ hv₂
        · exact h.2 _ h1 hne v hv₂ hv₁
        · exact M.disjoint_endpoints h1 h2 hne v hv₁ hv₂ }
  else M

theorem mem_tryInsert_edges_of_canInsert {M : Matching G} {e e' : Sym2 V}
    (h : M.CanInsert e) : e' ∈ (M.tryInsert e).edges ↔ e' = e ∨ e' ∈ M.edges := by
  classical
  simp [tryInsert, h]

theorem tryInsert_edges_of_canInsert [DecidableEq V] {M : Matching G} {e : Sym2 V}
    (h : M.CanInsert e) : (M.tryInsert e).edges = insert e M.edges := by
  ext e'
  simp [mem_tryInsert_edges_of_canInsert h]

theorem tryInsert_of_not_canInsert {M : Matching G} {e : Sym2 V}
    (h : ¬ M.CanInsert e) : M.tryInsert e = M := by
  classical
  simp [tryInsert, h]

theorem tryInsert_of_mem {M : Matching G} {e : Sym2 V} (he : e ∈ M.edges) :
    M.tryInsert e = M := by
  ext e'
  simp only [mem_tryInsert_edges_of_canInsert (canInsert_of_mem he), or_iff_right_iff_imp]
  rintro rfl
  exact he

theorem erase_tryInsert_of_notMem {M : Matching G} {e : Sym2 V}
    (he : e ∉ M.edges) (h : M.CanInsert e) : (M.tryInsert e).erase e = M := by
  ext e'
  simp only [mem_erase_edges, mem_tryInsert_edges_of_canInsert h]
  constructor
  · rintro ⟨hne, rfl | hmem⟩
    · exact absurd rfl hne
    · exact hmem
  · intro hmem
    refine ⟨fun heq => he (heq ▸ hmem), Or.inr hmem⟩

theorem tryInsert_erase_of_mem {M : Matching G} {e : Sym2 V} (he : e ∈ M.edges) :
    (M.erase e).tryInsert e = M := by
  ext e'
  simp only [mem_tryInsert_edges_of_canInsert (canInsert_erase he), mem_erase_edges]
  constructor
  · rintro (rfl | ⟨_, hmem⟩)
    · exact he
    · exact hmem
  · intro hmem
    by_cases heq : e' = e
    · exact Or.inl heq
    · exact Or.inr ⟨heq, hmem⟩

theorem card_tryInsert_of_notMem {M : Matching G} {e : Sym2 V}
    (he : e ∉ M.edges) (h : M.CanInsert e) : (M.tryInsert e).card = M.card + 1 := by
  classical
  rw [card, tryInsert_edges_of_canInsert h, Finset.card_insert_of_notMem he, card]

theorem card_le_tryInsert (M : Matching G) (e : Sym2 V) :
    M.card ≤ (M.tryInsert e).card := by
  classical
  by_cases h : M.CanInsert e
  · rw [card, card, tryInsert_edges_of_canInsert h]
    exact Finset.card_le_card (Finset.subset_insert e M.edges)
  · rw [tryInsert_of_not_canInsert h]

/-- Canonical subgraph associated to a matching `M`, bridging to Mathlib's
`SimpleGraph.Subgraph.IsMatching`. -/
def toSubgraph (M : Matching G) : G.Subgraph where
  verts := {v | ∃ e ∈ M.edges, v ∈ e}
  Adj u v := s(u, v) ∈ M.edges
  adj_sub huv := M.mem_edgeSet huv
  edge_vert huv := ⟨s(_, _), huv, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ huv => by rwa [Sym2.eq_swap]⟩

theorem toSubgraph_edgeSet (M : Matching G) : M.toSubgraph.edgeSet = (M.edges : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v => rfl

/-- Every `Matching G` gives a Mathlib `SimpleGraph.Subgraph.IsMatching`. -/
theorem toSubgraph_isMatching (M : Matching G) : M.toSubgraph.IsMatching := by
  intro v ⟨e, he, hve⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  refine ⟨w, he, fun u hu => ?_⟩
  by_contra hne
  have hene : s(v, u) ≠ s(v, w) := by
    intro heq
    have huw : u ∈ s(v, w) := heq ▸ Sym2.mem_mk_right v u
    rcases Sym2.mem_iff.mp huw with rfl | rfl
    · exact G.loopless.irrefl _ (M.mem_edgeSet hu)
    · exact hne rfl
  exact M.disjoint_endpoints hu he hene v (Sym2.mem_mk_left v u) (Sym2.mem_mk_left v w)

/-- The symmetric-difference distance `Φ(σ, η) = |σ ⊕ η|` between two matchings
(`main.tex:428-430`). -/
noncomputable def symmDiffCard (σ η : Matching G) : ℕ := by
  classical
  exact (symmDiff σ.edges η.edges).card

theorem symmDiffCard_eq [DecidableEq V] (σ η : Matching G) :
    symmDiffCard σ η = (symmDiff σ.edges η.edges).card := by
  unfold symmDiffCard
  congr 1
  ext e
  simp [Finset.mem_symmDiff]

theorem symmDiffCard_self (σ : Matching G) : symmDiffCard σ σ = 0 := by
  classical
  simp [symmDiffCard]

theorem symmDiffCard_comm (σ η : Matching G) :
    symmDiffCard σ η = symmDiffCard η σ := by
  classical
  simp [symmDiffCard, symmDiff_comm]

theorem symmDiffCard_eq_zero_iff {σ η : Matching G} :
    symmDiffCard σ η = 0 ↔ σ = η := by
  classical
  simp [symmDiffCard, Matching.ext_iff]

theorem symmDiffCard_triangle (σ τ η : Matching G) :
    symmDiffCard σ η ≤ symmDiffCard σ τ + symmDiffCard τ η := by
  classical
  have hsub : symmDiff σ.edges η.edges ⊆ symmDiff σ.edges τ.edges ∪ symmDiff τ.edges η.edges := by
    intro e he
    simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    by_cases hτ : e ∈ τ.edges <;> tauto
  simpa [symmDiffCard_eq] using (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Basic

section Finite

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

instance [DecidableEq V] : DecidableEq (Matching G) := fun M₁ M₂ =>
  decidable_of_iff (M₁.edges = M₂.edges) Matching.ext_iff.symm

/-- Finite enumeration of all partial matchings of a finite graph `G`. -/
noncomputable instance : Fintype (Matching G) := by
  classical
  exact Fintype.ofInjective (fun M : Matching G => M.edges) (fun _ _ h => Matching.ext h)

/-- The size `k` of a maximum matching in `G`. -/
noncomputable def maxMatchingSize (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun M : Matching G => M.card)

/-- A matching is a *maximum matching* if its cardinality equals `maxMatchingSize G`. -/
def IsMaxMatching {G : SimpleGraph V} (M : Matching G) : Prop :=
  M.card = maxMatchingSize G

theorem IsMaxMatching.eq_card {G : SimpleGraph V} {M : Matching G} (h : M.IsMaxMatching) :
    M.card = maxMatchingSize G := h

theorem card_le_maxMatchingSize {G : SimpleGraph V} (M : Matching G) :
    M.card ≤ maxMatchingSize G :=
  Finset.le_sup (f := fun M : Matching G => M.card) (Finset.mem_univ M)

theorem exists_isMaxMatching (G : SimpleGraph V) :
    ∃ M : Matching G, M.IsMaxMatching := by
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_max_image Finset.univ (fun M : Matching G => M.card) Finset.univ_nonempty
  refine ⟨M, le_antisymm (card_le_maxMatchingSize M) ?_⟩
  exact Finset.sup_le fun M' _ => hM M' (Finset.mem_univ M')

theorem isMaxMatching_iff {G : SimpleGraph V} {M : Matching G} :
    M.IsMaxMatching ↔ ∀ M' : Matching G, M'.card ≤ M.card :=
  ⟨fun h M' => h ▸ card_le_maxMatchingSize M',
    fun h => le_antisymm (card_le_maxMatchingSize M) (Finset.sup_le fun M' _ => h M')⟩

theorem not_canInsert_of_isMaxMatching {G : SimpleGraph V}
    {M : Matching G} (hM : M.IsMaxMatching) {e : Sym2 V} (he : e ∉ M.edges) :
    ¬ M.CanInsert e := by
  intro hins
  have hle := card_le_maxMatchingSize (M.tryInsert e)
  rw [card_tryInsert_of_notMem he hins, hM] at hle
  omega

theorem maxMatchingSize_pos_of_edgeFinset_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) : 0 < maxMatchingSize G := by
  obtain ⟨e, he⟩ := hE
  have h1 : (singleton ((G.mem_edgeFinset).mp he)).card ≤ maxMatchingSize G :=
    card_le_maxMatchingSize _
  rw [card_singleton] at h1
  omega

theorem card_le_edgeFinset_card {G : SimpleGraph V} [DecidableRel G.Adj] (M : Matching G) :
    M.card ≤ G.edgeFinset.card :=
  Finset.card_le_card fun _ he => (G.mem_edgeFinset).mpr (M.mem_edgeSet he)

theorem two_mul_card_le_card_verts {G : SimpleGraph V} (M : Matching G) :
    2 * M.card ≤ Fintype.card V := by
  classical
  have hdisj : (M.edges : Set (Sym2 V)).PairwiseDisjoint fun e => e.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact M.disjoint_endpoints he₁ he₂ hne v (Sym2.mem_toFinset.mp hv₁)
      (Sym2.mem_toFinset.mp hv₂)
  have hcard : ∀ e ∈ M.edges, e.toFinset.card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (M.mem_edgeSet he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]
  calc 2 * M.card = ∑ _e ∈ M.edges, 2 := by simp [card, mul_comm]
    _ = ∑ e ∈ M.edges, e.toFinset.card := Finset.sum_congr rfl fun e he => (hcard e he).symm
    _ = (M.edges.biUnion fun e => e.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem symmDiffCard_le_card_verts {G : SimpleGraph V} (σ η : Matching G) :
    symmDiffCard σ η ≤ Fintype.card V := by
  classical
  have hsub : symmDiff σ.edges η.edges ⊆ σ.edges ∪ η.edges := fun e he => by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    tauto
  have hle : symmDiffCard σ η ≤ σ.card + η.card := by
    simpa [symmDiffCard_eq, card] using (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := two_mul_card_le_card_verts σ
  have h2 := two_mul_card_le_card_verts η
  omega

end Finite

end Matching

/-! ### Gibbs Distribution and Glauber Dynamics -/

section Chain

/-- Bernoulli coin on `Bool` with heads probability `λ / (1 + λ)` for `λ > 0`. -/
private noncomputable def fugacityCoin (lam : ℝ) (hlam : 0 < lam) : PMF Bool :=
  PMF.ofFintype (fun b : Bool =>
    if b then ENNReal.ofReal (lam / (1 + lam)) else ENNReal.ofReal (1 / (1 + lam))) <| by
    have hden : 0 < 1 + lam := by linarith
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (div_nonneg hlam.le hden.le) (div_nonneg zero_le_one hden.le)]
    have hsum : lam / (1 + lam) + 1 / (1 + lam) = 1 := by
      field_simp [hden.ne']
      ring
    rw [hsum, ENNReal.ofReal_one]

private theorem fugacityCoin_true (lam : ℝ) (hlam : 0 < lam) :
    fugacityCoin lam hlam true = ENNReal.ofReal (lam / (1 + lam)) := by
  simp [fugacityCoin]

private theorem fugacityCoin_false (lam : ℝ) (hlam : 0 < lam) :
    fugacityCoin lam hlam false = ENNReal.ofReal (1 / (1 + lam)) := by
  simp [fugacityCoin]

variable {V : Type*}

/-- Single-edge Glauber update at edge `e`: propose insertion with probability `λ / (1 + λ)` and
removal with probability `1 / (1 + λ)`, rejecting invalid matchings (`main.tex:335-342`). -/
noncomputable def glauberEdgeStep (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam)
    (σ : Matching G) (e : Sym2 V) : PMF (Matching G) :=
  (fugacityCoin lam hlam).map (fun b => if b then σ.tryInsert e else σ.erase e)

theorem glauberEdgeStep_apply_toReal (G : SimpleGraph V) [DecidableEq V] {lam : ℝ}
    (hlam : 0 < lam) (σ τ : Matching G) (e : Sym2 V) :
    ((glauberEdgeStep G lam hlam σ e) τ).toReal =
      (if τ = σ.tryInsert e then lam / (1 + lam) else 0) +
      (if τ = σ.erase e then 1 / (1 + lam) else 0) := by
  have hden : 0 < 1 + lam := by linarith
  have hp_nn : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le hden.le
  have hsum :
      (glauberEdgeStep G lam hlam σ e) τ =
        (if τ = σ.tryInsert e then ENNReal.ofReal (lam / (1 + lam)) else 0) +
        (if τ = σ.erase e then ENNReal.ofReal (1 / (1 + lam)) else 0) := by
    unfold glauberEdgeStep
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [fugacityCoin_true, fugacityCoin_false, ↓reduceIte, Bool.false_eq_true,
      eq_comm (a := τ)]
  rw [hsum, ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  congr 1 <;> split_ifs <;> simp [ENNReal.toReal_ofReal, hp_nn, hden.le]

/-- Single-edge update of the proposed joint process from Definition 1 (`main.tex:414-422`).
1. If `e` can be inserted into both `σ` and `η`, add to both w.p. `λ / (1 + λ)` and remove from
   both w.p. `1 / (1 + λ)`.
2. If `e` can be inserted into exactly one of `σ, η`, remove `e` from whichever matching contains
   it.
3. Otherwise remain at `(σ, η)`. -/
noncomputable def proposedEdgeStep (G : SimpleGraph V) (lam : ℝ) (hlam : 0 < lam)
    (p : Matching G × Matching G) (e : Sym2 V) : PMF (Matching G × Matching G) := by
  classical
  exact if p.1.CanInsert e ∧ p.2.CanInsert e then
    (fugacityCoin lam hlam).map
      (fun b => if b then (p.1.tryInsert e, p.2.tryInsert e) else (p.1.erase e, p.2.erase e))
  else if p.1.CanInsert e ∨ p.2.CanInsert e then
    PMF.pure (p.1.erase e, p.2.erase e)
  else
    PMF.pure p

private theorem proposedEdgeStep_of_both_canInsert (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) {p : Matching G × Matching G} {e : Sym2 V}
    (h : p.1.CanInsert e ∧ p.2.CanInsert e) :
    proposedEdgeStep G lam hlam p e =
      (fugacityCoin lam hlam).map
        (fun b => if b then (p.1.tryInsert e, p.2.tryInsert e)
          else (p.1.erase e, p.2.erase e)) := by
  classical
  simp [proposedEdgeStep, h]

theorem proposedEdgeStep_of_both_canInsert_expect (G : SimpleGraph V) [Fintype V] {lam : ℝ}
    (hlam : 0 < lam) {p : Matching G × Matching G} {e : Sym2 V}
    (h : p.1.CanInsert e ∧ p.2.CanInsert e) (f : Matching G × Matching G → ℝ) :
    ∑ q, ((proposedEdgeStep G lam hlam p e) q).toReal * f q =
      (lam / (1 + lam)) * f (p.1.tryInsert e, p.2.tryInsert e) +
      (1 / (1 + lam)) * f (p.1.erase e, p.2.erase e) := by
  have hden : 0 < 1 + lam := by linarith
  rw [proposedEdgeStep_of_both_canInsert G hlam h, Cslib.Probability.PMF.sum_map_mul,
    Fintype.sum_bool]
  simp only [fugacityCoin_true, fugacityCoin_false, ↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_ofReal (div_nonneg hlam.le hden.le),
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hden.le)]

theorem proposedEdgeStep_of_xor_canInsert (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam)
    {p : Matching G × Matching G} {e : Sym2 V}
    (hnot : ¬ (p.1.CanInsert e ∧ p.2.CanInsert e)) (hor : p.1.CanInsert e ∨ p.2.CanInsert e) :
    proposedEdgeStep G lam hlam p e = PMF.pure (p.1.erase e, p.2.erase e) := by
  classical
  simp [proposedEdgeStep, hnot, hor]

theorem proposedEdgeStep_of_neither_canInsert (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam)
    {p : Matching G × Matching G} {e : Sym2 V}
    (h1 : ¬ p.1.CanInsert e) (h2 : ¬ p.2.CanInsert e) :
    proposedEdgeStep G lam hlam p e = PMF.pure p := by
  classical
  simp [proposedEdgeStep, h1, h2]

theorem proposedEdgeStep_apply_toReal_of_both (G : SimpleGraph V) [DecidableEq V] {lam : ℝ}
    (hlam : 0 < lam) {p q : Matching G × Matching G} {e : Sym2 V}
    (h : p.1.CanInsert e ∧ p.2.CanInsert e) :
    ((proposedEdgeStep G lam hlam p e) q).toReal =
      (if q = (p.1.tryInsert e, p.2.tryInsert e) then lam / (1 + lam) else 0) +
      (if q = (p.1.erase e, p.2.erase e) then 1 / (1 + lam) else 0) := by
  have hden : 0 < 1 + lam := by linarith
  have hp_nn : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le hden.le
  have hsum :
      (proposedEdgeStep G lam hlam p e) q =
        (if q = (p.1.tryInsert e, p.2.tryInsert e) then ENNReal.ofReal (lam / (1 + lam)) else 0) +
        (if q = (p.1.erase e, p.2.erase e) then ENNReal.ofReal (1 / (1 + lam)) else 0) := by
    rw [proposedEdgeStep_of_both_canInsert G hlam h, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [fugacityCoin_true, fugacityCoin_false, ↓reduceIte, Bool.false_eq_true,
      eq_comm (a := q)]
  rw [hsum, ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  congr 1 <;> split_ifs <;> simp [ENNReal.toReal_ofReal, hp_nn, hden.le]

section FiniteChain

variable [Fintype V] (G : SimpleGraph V)

/-- The matching partition function `Z = ∑_{M ∈ Ω} λ^{|M|}` (`main.tex:349`). -/
noncomputable def partitionFn (lam : ℝ) : ℝ :=
  ∑ M : Matching G, lam ^ M.card

theorem partitionFn_eq_sum (lam : ℝ) : partitionFn G lam = ∑ M : Matching G, lam ^ M.card := by rfl

theorem partitionFn_pos {lam : ℝ} (hlam : 0 < lam) : 0 < partitionFn G lam :=
  Finset.sum_pos (fun M _ => pow_pos hlam M.card) Finset.univ_nonempty

/-- The Gibbs distribution `𝒢(M) = λ^{|M|} / Z` over all partial matchings (`main.tex:347`). -/
noncomputable def gibbsPMF (lam : ℝ) (hlam : 0 < lam) : PMF (Matching G) :=
  PMF.ofFintype (fun M : Matching G => ENNReal.ofReal (lam ^ M.card / partitionFn G lam)) <| by
    have hZ : 0 < partitionFn G lam := partitionFn_pos G hlam
    rw [← ENNReal.ofReal_sum_of_nonneg fun M _ => div_nonneg (pow_nonneg hlam.le _) hZ.le]
    rw [← Finset.sum_div, ← partitionFn, div_self hZ.ne', ENNReal.ofReal_one]

theorem gibbsPMF_apply_toReal {lam : ℝ} (hlam : 0 < lam) (M : Matching G) :
    ((gibbsPMF G lam hlam) M).toReal = lam ^ M.card / partitionFn G lam := by
  have hZ : 0 < partitionFn G lam := partitionFn_pos G hlam
  simp [gibbsPMF, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hlam.le _) hZ.le)]

theorem gibbsPMF_apply_pos {lam : ℝ} (hlam : 0 < lam) (M : Matching G) :
    0 < (gibbsPMF G lam hlam) M := by
  have hZ : 0 < partitionFn G lam := partitionFn_pos G hlam
  simp [gibbsPMF, ENNReal.ofReal_pos.mpr (div_pos (pow_pos hlam _) hZ)]

theorem gibbsPMF_apply_ne_zero {lam : ℝ} (hlam : 0 < lam) (M : Matching G) :
    (gibbsPMF G lam hlam) M ≠ 0 :=
  (gibbsPMF_apply_pos G hlam M).ne'

/-- Probability that a distribution `μ` on `Matching G` lands on a maximum matching. -/
noncomputable def probMaxMatching (μ : PMF (Matching G)) : ℝ :=
  ∑ M : Matching G, if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0

theorem probMaxMatching_eq_sum (μ : PMF (Matching G)) :
    probMaxMatching G μ =
      ∑ M : Matching G, if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0 := by rfl

theorem probMaxMatching_le_one_sub_of_not_isMaxMatching (μ : PMF (Matching G))
    {M₀ : Matching G} (hM₀ : ¬ M₀.IsMaxMatching) :
    probMaxMatching G μ ≤ 1 - (μ M₀).toReal := by
  classical
  rw [probMaxMatching_eq_sum]
  have htot : ∑ M : Matching G, (μ M).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
  have hle : (∑ M : Matching G, if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0) +
      (μ M₀).toReal ≤ ∑ M : Matching G, (μ M).toReal := by
    have hsplit : ∑ M : Matching G,
        ((if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0) +
         (if M = M₀ then (μ M).toReal else 0)) ≤ ∑ M : Matching G, (μ M).toReal := by
      refine Finset.sum_le_sum fun M _ => ?_
      by_cases h1 : M.card = Matching.maxMatchingSize G <;> by_cases h2 : M = M₀
      · exact absurd (h2 ▸ h1) hM₀
      · simp [h1, h2]
      · subst h2
        simp [h1]
      · simp [h1, h2, ENNReal.toReal_nonneg]
    simpa [Finset.sum_add_distrib] using hsplit
  linarith

theorem abs_probMaxMatching_sub_le_dist (μ ν : PMF (Matching G)) :
    |probMaxMatching G μ - probMaxMatching G ν| ≤ 2 * dist μ ν := by
  rw [probMaxMatching_eq_sum, probMaxMatching_eq_sum, ← Finset.sum_sub_distrib,
    Cslib.Probability.PMF.dist_eq]
  calc |∑ M : Matching G, ((if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0) -
          (if M.card = Matching.maxMatchingSize G then (ν M).toReal else 0))|
      ≤ ∑ M : Matching G, |(if M.card = Matching.maxMatchingSize G then (μ M).toReal else 0) -
          (if M.card = Matching.maxMatchingSize G then (ν M).toReal else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ M : Matching G, |(μ M).toReal - (ν M).toReal| := by
        refine Finset.sum_le_sum fun M _ => ?_
        by_cases hM : M.card = Matching.maxMatchingSize G <;> simp [hM]
    _ = 2 * ((∑ M : Matching G, |(μ M).toReal - (ν M).toReal|) / 2) := by ring

/-- The matching Glauber dynamics Markov chain `X_t` on `Matching G` (`main.tex:335-342`). -/
noncomputable def glauberChain [DecidableRel G.Adj] (lam : ℝ) (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) : MarkovChain (Matching G) where
  step σ := (uniformOfFinset G.edgeFinset hE).bind (glauberEdgeStep G lam hlam σ)

theorem glauberChain_apply_toReal [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (σ τ : Matching G) :
    ((glauberChain G lam hlam hE) σ τ).toReal =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e ∈ G.edgeFinset, ((glauberEdgeStep G lam hlam σ e) τ).toReal := by
  change (((uniformOfFinset G.edgeFinset hE).bind (glauberEdgeStep G lam hlam σ)) τ).toReal = _
  rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [uniformOfFinset_apply, ite_eq_left he, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro e _ he
    rw [uniformOfFinset_apply, ite_eq_right he]
    simp

/-- The joint Markov chain on `Ω × Ω` described in Definition 1 (`main.tex:414-422`).
As noted in `main.tex:141-145` and proved in `Refutations.lean`, this chain does **not** have the
right marginals to be a Markovian coupling of `glauberChain`. -/
noncomputable def proposedJointChain [DecidableRel G.Adj] (lam : ℝ) (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) : MarkovChain (Matching G × Matching G) where
  step p := (uniformOfFinset G.edgeFinset hE).bind (proposedEdgeStep G lam hlam p)

theorem proposedJointChain_apply_toReal [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (p q : Matching G × Matching G) :
    ((proposedJointChain G lam hlam hE) p q).toReal =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e ∈ G.edgeFinset, ((proposedEdgeStep G lam hlam p e) q).toReal := by
  change (((uniformOfFinset G.edgeFinset hE).bind (proposedEdgeStep G lam hlam p)) q).toReal = _
  rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [uniformOfFinset_apply, ite_eq_left he, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro e _ he
    rw [uniformOfFinset_apply, ite_eq_right he]
    simp

theorem proposedJointChain_expect [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (p : Matching G × Matching G)
    (f : Matching G × Matching G → ℝ) :
    ∑ q, ((proposedJointChain G lam hlam hE) p q).toReal * f q =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e ∈ G.edgeFinset, ∑ q, ((proposedEdgeStep G lam hlam p e) q).toReal * f q := by
  change ∑ q, (((uniformOfFinset G.edgeFinset hE).bind (proposedEdgeStep G lam hlam p)) q).toReal *
    f q = _
  rw [Cslib.Probability.PMF.sum_bind_mul, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [uniformOfFinset_apply, ite_eq_left he, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro e _ he
    rw [uniformOfFinset_apply, ite_eq_right he]
    simp

/-- Distribution of the final state of Algorithm 1 (`RandMatching`, `main.tex:511-526`) run for
`steps` iterations from initial matching `σ₀` with fugacity `λ = 2 ^ |E|`. -/
noncomputable def randMatchingDist [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (steps : ℕ) (σ₀ : Matching G) : PMF (Matching G) :=
  ((glauberChain G ((2 : ℝ) ^ G.edgeFinset.card) (by positivity) hE) ^ steps) σ₀

theorem randMatchingDist_eq [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (steps : ℕ) (σ₀ : Matching G) :
    randMatchingDist G hE steps σ₀ =
      ((glauberChain G ((2 : ℝ) ^ G.edgeFinset.card) (by positivity) hE) ^ steps) σ₀ := by rfl

end FiniteChain

/-! ### Mixing Time, Ergodicity, and Conductance Predicates -/

/-- The mixing-time threshold `1 / (2e)` used in Section 3.2 (`main.tex:275`). -/
noncomputable def paperMixThreshold : ℝ := 1 / (2 * Real.exp 1)

theorem paperMixThreshold_eq : paperMixThreshold = 1 / (2 * Real.exp 1) := by rfl

theorem paperMixThreshold_pos : 0 < paperMixThreshold := by
  unfold paperMixThreshold
  positivity

theorem paperMixThreshold_lt_half : paperMixThreshold < 1 / 2 := by
  unfold paperMixThreshold
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The paper's mixing time `T_{mix}` at total-variation threshold `1 / (2e)` (`main.tex:272-276`).
-/
noncomputable def paperMixingTime {S : Type*} [Fintype S] (P : MarkovChain S) (π : PMF S) : ℕ∞ :=
  P.mixingTime π paperMixThreshold

theorem paperMixingTime_eq {S : Type*} [Fintype S] (P : MarkovChain S) (π : PMF S) :
    paperMixingTime P π = P.mixingTime π paperMixThreshold := by rfl

/-- A Markov chain is *irreducible* if every state can reach every other state in finitely many
steps with positive probability (`main.tex:251`). -/
def IsIrreducible {S : Type*} (P : MarkovChain S) : Prop :=
  ∀ x y : S, ∃ t : ℕ, 0 < (P ^ t) x y

theorem isIrreducible_iff {S : Type*} {P : MarkovChain S} :
    IsIrreducible P ↔ ∀ x y : S, ∃ t : ℕ, 0 < (P ^ t) x y := Iff.rfl

/-- A Markov chain is *aperiodic* if for every state `x`, the GCD of positive return times
`{t > 0 | P^t(x, x) > 0}` is `1` (`main.tex:252`). -/
def IsAperiodic {S : Type*} (P : MarkovChain S) : Prop :=
  ∀ x : S, ∀ d : ℕ, (∀ t : ℕ, 0 < t → 0 < (P ^ t) x x → d ∣ t) → d = 1

theorem isAperiodic_iff {S : Type*} {P : MarkovChain S} :
    IsAperiodic P ↔ ∀ x : S, ∀ d : ℕ, (∀ t : ℕ, 0 < t → 0 < (P ^ t) x x → d ∣ t) → d = 1 :=
  Iff.rfl

/-- A Markov chain is *ergodic* if it is both irreducible and aperiodic (`main.tex:256`). -/
def IsErgodic {S : Type*} (P : MarkovChain S) : Prop :=
  IsIrreducible P ∧ IsAperiodic P

theorem isErgodic_iff {S : Type*} {P : MarkovChain S} :
    IsErgodic P ↔ IsIrreducible P ∧ IsAperiodic P := Iff.rfl

/-- Stationary probability of a finite set `S` of states. -/
noncomputable def subsetMass {Ω : Type*} (π : PMF Ω) (S : Finset Ω) : ℝ :=
  ∑ x ∈ S, (π x).toReal

theorem subsetMass_eq_sum {Ω : Type*} (π : PMF Ω) (S : Finset Ω) :
    subsetMass π S = ∑ x ∈ S, (π x).toReal := by rfl

theorem subsetMass_nonneg {Ω : Type*} (π : PMF Ω) (S : Finset Ω) :
    0 ≤ subsetMass π S :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem subsetMass_add_compl {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π : PMF Ω) (S : Finset Ω) :
    subsetMass π S + subsetMass π Sᶜ = 1 := by
  rw [subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_add_sum_compl,
    Cslib.Probability.PMF.sum_toReal]

theorem subsetMass_pos_of_nonempty {Ω : Type*} {π : PMF Ω}
    (hπ : ∀ x, 0 < π x) {S : Finset Ω} (hS : S.Nonempty) : 0 < subsetMass π S :=
  Finset.sum_pos (fun x _ => ENNReal.toReal_pos (hπ x).ne' (PMF.apply_ne_top π x)) hS

/-- Ergodic flow `Q(S, Sᶜ) = ∑_{i ∈ S, j ∉ S} π_i P_{ij}` across the cut `(S, Sᶜ)`. -/
noncomputable def cutFlow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, (π i).toReal * (P i j).toReal

theorem cutFlow_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) :
    cutFlow P π S = ∑ i ∈ S, ∑ j ∈ Sᶜ, (π i).toReal * (P i j).toReal := by rfl

theorem cutFlow_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) : 0 ≤ cutFlow P π S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Cut conductance ratio `Q(S, Sᶜ) / (π(S) π(Sᶜ))` from Section 3.3 (`main.tex:283`). -/
noncomputable def cutConductance {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) : ℝ :=
  cutFlow P π S / (subsetMass π S * subsetMass π Sᶜ)

theorem cutConductance_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) :
    cutConductance P π S = cutFlow P π S / (subsetMass π S * subsetMass π Sᶜ) := by rfl

theorem cutConductance_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) (S : Finset Ω) : 0 ≤ cutConductance P π S :=
  div_nonneg (cutFlow_nonneg P π S)
    (mul_nonneg (subsetMass_nonneg π S) (subsetMass_nonneg π Sᶜ))

/-- The paper's conductance `ϕ = min_{∅ ≠ S ⊂neq Ω} Q(S, Sᶜ) / (π(S) π(Sᶜ))`
(`main.tex:283`). -/
noncomputable def conductance {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset Ω, S.Nonempty ∧ Sᶜ.Nonempty ∧ r = cutConductance P π S}

theorem conductance_le_cutConductance {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) {S : Finset Ω} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    conductance P π ≤ cutConductance P π S := by
  refine csInf_le ⟨0, ?_⟩ ⟨S, hS, hSc, rfl⟩
  rintro r ⟨T, -, -, rfl⟩
  exact cutConductance_nonneg P π T

theorem exists_cutConductance_eq_conductance {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nontrivial Ω] (P : MarkovChain Ω) (π : PMF Ω) :
    ∃ S : Finset Ω, S.Nonempty ∧ Sᶜ.Nonempty ∧ cutConductance P π S = conductance P π := by
  let A : Finset (Finset Ω) := Finset.univ.filter fun S : Finset Ω => S.Nonempty ∧ Sᶜ.Nonempty
  have hAne : A.Nonempty := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
    refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty x, ?_⟩⟩
    exact ⟨y, Finset.mem_compl.mpr (by simp [hxy.symm])⟩
  obtain ⟨S, hSA, hSmin⟩ := Finset.exists_min_image A (cutConductance P π) hAne
  have hS : S.Nonempty ∧ Sᶜ.Nonempty := (Finset.mem_filter.mp hSA).2
  refine ⟨S, hS.1, hS.2, le_antisymm ?_ (conductance_le_cutConductance P π hS.1 hS.2)⟩
  refine le_csInf ⟨cutConductance P π S, S, hS.1, hS.2, rfl⟩ ?_
  rintro r ⟨T, hT1, hT2, rfl⟩
  exact hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT1, hT2⟩)

/-- Standard bottleneck ratio `min_{∅ ≠ S, π(S) ≤ 1/2} Q(S, Sᶜ) / π(S)`. -/
noncomputable def bottleneckRatio {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset Ω, S.Nonempty ∧ subsetMass π S ≤ 1 / 2 ∧
    r = cutFlow P π S / subsetMass π S}

theorem bottleneckRatio_le_of_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : MarkovChain Ω) (π : PMF Ω) {S : Finset Ω} (hS : S.Nonempty)
    (hHalf : subsetMass π S ≤ 1 / 2) :
    bottleneckRatio P π ≤ cutFlow P π S / subsetMass π S := by
  refine csInf_le ⟨0, ?_⟩ ⟨S, hS, hHalf, rfl⟩
  rintro r ⟨T, -, -, rfl⟩
  exact div_nonneg (cutFlow_nonneg P π T) (subsetMass_nonneg π T)

end Chain

end Papers.arxiv_1107_2482
