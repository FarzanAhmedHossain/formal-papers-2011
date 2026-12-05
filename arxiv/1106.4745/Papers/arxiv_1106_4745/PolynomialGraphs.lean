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

public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs
public import Papers.arxiv_1106_4745.Properties
public import Papers.arxiv_1106_4745.PropertiesExtra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomials in Pattern Polynomial Graphs (`arXiv:1106.4745`, §6)

Formalizes Section 6 of A. Satyanarayana Reddy and Shashank K. Mehta,
*Pattern polynomial graphs* (`arXiv:1106.4745v1`), under standard Lean axioms:

## Main declarations

* `isGraphPolynomialIn_iff_exists_subset_erase_one`,
  `exists_isGraphPolynomialIn_top_fin_two_erratum`: characterization of graphs polynomial in a
  pattern polynomial graph via subsets of `(graphPatternMatrices X).erase 1`, with a `K_2` witness
  for the upper-index typo `∑_{i=2}^{r-1}` at `main.tex:876`.
* `graphPolynomialInEquiv`, `card_graphPolynomialIn_eq`, `natCard_graphPolynomialIn_eq`: exact
  count `2 ^ (r - 1)` of graphs in `X.adjacencyAlgebra ℂ`.
* `graphCoherentClosure_le_of_isGraphPolynomialIn`, `isWalkRegular_of_isGraphPolynomialIn`,
  `isSuperRegular_of_isGraphPolynomialIn`, `hasMultipleEigenvalue_of_isGraphPolynomialIn`,
  `finrank_graphCoherentClosure_le_of_isGraphPolynomialIn`,
  `two_mul_finrank_graphCoherentClosure_le_of_isGraphPolynomialIn_odd`: coherent closure inclusion
  and its four structural consequences, with witnesses on `⊥ : SimpleGraph (Fin 4)`, `K_1`, `K_2`.
* `aeval_chebyshev_C_cycleGraph`, `isGraphPolynomialIn_circulantGraph_cycleGraph`,
  `isGraphPolynomialIn_circulantGraph_zmod_comap_cycleGraph`,
  `isGraphPolynomialIn_circulantGraph_zmod`, `isPatternPolynomial_cycleGraph`: circulant graphs as
  polynomials in `SimpleGraph.cycleGraph n` and pattern-polynomiality of `cycleGraph n`.
* `polyOfMatrix`, `representorPoly`, `representorPoly_spec`, `representorPoly_unique`,
  `representorPoly_sum_pattern`, `representorPoly_eigenvector`,
  `hasEigenvalue_iff_of_isGraphPolynomialIn`,
  `isSingular_iff_one_le_natDegree_gcd_of_isGraphPolynomialIn`,
  `cycleGraph_four_singularity_witness`: representor polynomials, eigenvalue mapping, Singularity
  Lemma, and joint singular/non-singular witness on `SimpleGraph.cycleGraph 4`.

## Source correspondence & errata

* `main.tex` lines 866–930 (Section 6, Lemma 6.1–Lemma 6.4).
* Erratum (`main.tex:876`): writes `∑_{i=2}^{r-1} a_i P_i` instead of `∑_{i=2}^r a_i P_i`; on
  `X = K_2` (`r = 2`), `Finset.Icc 2 (r - 1) = ∅` cannot represent `Y = K_2`.
* Errata (`main.tex:902–904`): super-regularity requires connected `Y` (witness `⊥` on `Fin 4`),
  multiple eigenvalues exclude `K_1` as well as `K_2`, and `dim CC(Y) ≤ n - 1` requires `2 < n`
  (witness `K_2` with `dim CC(K_2) = 2`).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Characterization and Count of Graphs Polynomial in a Pattern Polynomial Graph -/

section PolynomialGraphCharacterization
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma isZeroOneMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsZeroOneMatrix (G.adjMatrix ℂ) := fun u v ↦ by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp

private lemma hadamardDisjoint_entry_zero {X : SimpleGraph V} [DecidableRel X.Adj]
    {P Q : Matrix V V ℂ} (hP : P ∈ graphPatternMatrices X) (hQ : Q ∈ graphPatternMatrices X)
    (hne : P ≠ Q) {u v : V} (h1 : Q u v = 1) : P u v = 0 := by
  have hd := areHadamardDisjoint_of_mem_patternMatrixFinset
    (graphPatternMatrices_def X ▸ hP) (graphPatternMatrices_def X ▸ hQ) hne
  rw [areHadamardDisjoint_iff] at hd
  have h0 := congr_fun (congr_fun hd u) v
  simp only [Matrix.hadamard_apply, Matrix.zero_apply, h1, mul_one] at h0; exact h0

private lemma sum_erase_one_props [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X) {S : Finset (Matrix V V ℂ)}
    (hS : S ⊆ (graphPatternMatrices X).erase 1) :
    (∑ P ∈ S, P).IsSymm ∧ (∀ v : V, (∑ P ∈ S, P) v v = 0) ∧
      IsZeroOneMatrix (∑ P ∈ S, P) := by
  have hmem : ∀ P ∈ S, P ∈ graphPatternMatrices X ∧ P ≠ 1 :=
    fun P hP ↦ let h := Finset.mem_erase.mp (hS hP); ⟨h.2, h.1⟩
  refine ⟨?_, ?_, fun u v ↦ ?_⟩
  · ext u v; rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun P hP ↦
      (cor_regular_patternGraph X hX (hmem P hP).1 (hmem P hP).2).1.apply u v
  · intro v; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun P hP ↦
      (cor_regular_patternGraph X hX (hmem P hP).1 (hmem P hP).2).2.1 v
  · by_cases hex : ∃ P ∈ S, P u v = 1
    · obtain ⟨P₀, hP₀, h1⟩ := hex; right; rw [Matrix.sum_apply, Finset.sum_eq_single P₀]
      · exact h1
      · exact fun P hP hne ↦ hadamardDisjoint_entry_zero (hmem P hP).1 (hmem P₀ hP₀).1 hne h1
      · exact fun h ↦ absurd hP₀ h
    · push Not at hex; left; rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun P hP ↦
        (isZeroOneMatrix_of_mem_patternMatrixFinset
          (graphPatternMatrices_def X ▸ (hmem P hP).1) u v).resolve_right (hex P hP)

/-- Independence of `IsGraphPolynomialIn` from the choice of `DecidableRel Y.Adj`. -/
theorem isGraphPolynomialIn_congr_decidable (Y X : SimpleGraph V)
    (d₁ d₂ : DecidableRel Y.Adj) [DecidableRel X.Adj] :
    @IsGraphPolynomialIn V _ _ Y X d₁ _ ↔ @IsGraphPolynomialIn V _ _ Y X d₂ _ := by
  have : d₁ = d₂ := Subsingleton.elim _ _; subst this; rfl

/-- Characterization of graphs polynomial in a pattern polynomial graph (`main.tex:873–882`,
repaired upper index `r` instead of `r - 1`). -/
theorem isGraphPolynomialIn_iff_exists_subset_erase_one [Nonempty V] (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X) :
    IsGraphPolynomialIn Y X ↔
      ∃ S ⊆ (graphPatternMatrices X).erase 1, Y.adjMatrix ℂ = ∑ P ∈ S, P := by
  constructor
  · intro hYX
    have hmemW : Y.adjMatrix ℂ ∈ graphCoherentClosure X := by
      rw [← CoherentAlgebra.mem_toSubalgebra,
        ← (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure X).mp hX]
      exact isGraphPolynomialIn_iff.mp hYX
    obtain ⟨S, hSsub, hsum⟩ := (cor_sb_subset hmemW).mp (isZeroOneMatrix_adjMatrix Y)
    rw [← graphPatternMatrices_eq_coherentStdBasis_of_isPatternPolynomial X hX] at hSsub
    have h1_notMem : (1 : Matrix V V ℂ) ∉ S := fun h1 ↦ by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hdiag : (∑ P ∈ S, P) v₀ v₀ = 1 := by
        rw [Matrix.sum_apply, Finset.sum_eq_single (1 : Matrix V V ℂ)]
        · simp
        · exact fun P hP hne ↦
            hadamardDisjoint_entry_zero (hSsub hP) (hSsub h1) hne (Matrix.one_apply_eq v₀)
        · exact fun h ↦ absurd h1 h
      have h0 : (Y.adjMatrix ℂ) v₀ v₀ = 0 := by simp [SimpleGraph.adjMatrix_apply]
      rw [hsum] at h0; exact zero_ne_one (h0.symm.trans hdiag)
    exact ⟨S, fun P hP ↦ Finset.mem_erase.mpr ⟨fun h1 ↦ h1_notMem (h1 ▸ hP), hSsub hP⟩, hsum⟩
  · rintro ⟨S, hS, hsum⟩; rw [isGraphPolynomialIn_iff, hsum]
    exact (X.adjacencyAlgebra ℂ).sum_mem fun P hP ↦
      (isPatternPolynomial_iff.mp hX) P (Finset.mem_erase.mp (hS hP)).2

private lemma isPatternPolynomial_complete (U : Type*) [Fintype U] [DecidableEq U] :
    IsPatternPolynomial (⊤ : SimpleGraph U) := by
  rw [isPatternPolynomial_iff]; intro P hP
  obtain ⟨q, hq, hPq⟩ := mem_patternMatrixFinset_iff.mp
    (graphPatternMatrices_def (⊤ : SimpleGraph U) ▸ hP)
  subst hPq; obtain ⟨s, t, rfl⟩ := mem_distinctParamPolys_iff.mp hq
  let _ : Nonempty U := ⟨s⟩; let A := (⊤ : SimpleGraph U).adjMatrix ℂ
  have hpat_eq : ∀ (Q : Matrix U U ℂ),
      (∀ u v : U, paramPolyMatrix A u v = paramPolyMatrix A s t ↔ Q u v = 1) →
      IsZeroOneMatrix Q → patternMatrixOfPoly A (paramPolyMatrix A s t) = Q :=
    fun Q hiff hzo ↦ Matrix.ext fun u v ↦ by
      rw [patternMatrixOfPoly_apply]; split_ifs with h
      · exact ((hiff u v).mp h).symm
      · exact ((hzo u v).resolve_right fun hq ↦ h ((hiff u v).mpr hq)).symm
  have hdeg_le : matMinpolyDeg A ≤ 2 := by
    rw [← finrank_matPolyAlgebra_eq_natDegree_minpoly, ← adjacencyAlgebra_eq_matPolyAlgebra]
    rcases subsingleton_or_nontrivial U with hsub | _
    · have hc := Fintype.card_le_one_iff_subsingleton.mpr hsub
      exact (SimpleGraph.finrank_adjacencyAlgebra_le_card (⊤ : SimpleGraph U) ℂ).trans (by omega)
    · exact (SimpleGraph.finrank_adjacencyAlgebra_top ℂ).le
  by_cases hst : s = t
  · rw [hpat_eq 1 (fun u v ↦ by
      rw [paramPolyMatrix_eq_iff, Matrix.one_apply]; split_ifs with huv
      · refine iff_of_true (fun k ↦ ?_) rfl
        have hk : (k : ℕ) < 2 := lt_of_lt_of_le k.isLt hdeg_le
        rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with hk0 | hk1
        · rw [hk0, pow_zero, huv, hst, Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [hk1, pow_one]; dsimp only [A]; simp [SimpleGraph.adjMatrix_apply, huv, hst]
      · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h zero_ne_one⟩
        have hpos : 0 < matMinpolyDeg A := by
          rw [← finrank_matPolyAlgebra_eq_natDegree_minpoly, ← adjacencyAlgebra_eq_matPolyAlgebra]
          exact Module.finrank_pos
        have h0 := h ⟨0, hpos⟩; change (A ^ 0) u v = (A ^ 0) s t at h0
        rw [pow_zero, hst, Matrix.one_apply_eq, Matrix.one_apply_ne huv] at h0
        exact zero_ne_one h0) (fun u v ↦ by rw [Matrix.one_apply]; split_ifs <;> simp)]
    exact ((⊤ : SimpleGraph U).adjacencyAlgebra ℂ).one_mem
  · have _ : Nontrivial U := ⟨⟨s, t, hst⟩⟩
    have hdeg : matMinpolyDeg A = 2 := by
      rw [← finrank_matPolyAlgebra_eq_natDegree_minpoly, ← adjacencyAlgebra_eq_matPolyAlgebra]
      exact SimpleGraph.finrank_adjacencyAlgebra_top ℂ
    rw [hpat_eq A (fun u v ↦ by
      dsimp only [A]; rw [paramPolyMatrix_eq_iff, SimpleGraph.adjMatrix_apply]
      refine ⟨fun h ↦ ?_, fun huv k ↦ ?_⟩
      · have hk1 := h ⟨1, hdeg ▸ by decide⟩; change (A ^ 1) u v = (A ^ 1) s t at hk1
        rw [pow_one] at hk1; dsimp only [A] at hk1
        by_cases h1 : (⊤ : SimpleGraph U).Adj u v
        · simp [h1]
        · rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply] at hk1
          simp [h1, hst] at hk1
      · have hne : u ≠ v := fun h ↦ by subst h; simp at huv
        have hk : (k : ℕ) < 2 := hdeg ▸ k.isLt
        rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with hk0 | hk1
        · rw [hk0, pow_zero, Matrix.one_apply_ne hne, Matrix.one_apply_ne hst]
        · rw [hk1, pow_one]; simp [SimpleGraph.adjMatrix_apply, hne, hst])
      (isZeroOneMatrix_adjMatrix (⊤ : SimpleGraph U))]
    exact (⊤ : SimpleGraph U).adjMatrix_mem_adjacencyAlgebra ℂ

/-- **Erratum witness (`main.tex:876`)**: `K_2 = (⊤ : SimpleGraph (Fin 2))` is pattern polynomial
and polynomial in itself with `r = matMinpolyDeg (K_2.adjMatrix ℂ) = 2`, so `Finset.Icc 2 (r - 1)`
is empty and cannot represent `A(K_2)`. -/
theorem exists_isGraphPolynomialIn_top_fin_two_erratum :
    IsPatternPolynomial (⊤ : SimpleGraph (Fin 2)) ∧
      IsGraphPolynomialIn (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ∧
      matMinpolyDeg ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) = 2 ∧
      Finset.Icc 2 (matMinpolyDeg ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) - 1) = ∅ ∧
      ∀ (P : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℕ → ℂ),
        (∑ i ∈ Finset.Icc 2 (matMinpolyDeg ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) - 1),
          a i • P i) ≠ (⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  have hdeg : matMinpolyDeg (K2.adjMatrix ℂ) = 2 := by
    rw [← finrank_matPolyAlgebra_eq_natDegree_minpoly, ← adjacencyAlgebra_eq_matPolyAlgebra]
    exact SimpleGraph.finrank_adjacencyAlgebra_top ℂ
  have hIcc : Finset.Icc 2 (matMinpolyDeg (K2.adjMatrix ℂ) - 1) = ∅ := by rw [hdeg]; decide
  refine ⟨isPatternPolynomial_complete (Fin 2),
    isGraphPolynomialIn_iff.mpr (K2.adjMatrix_mem_adjacencyAlgebra ℂ), hdeg, hIcc, fun P a heq ↦ ?_⟩
  rw [hIcc, Finset.sum_empty] at heq
  exact zero_ne_one ((congr_fun (congr_fun heq 0) 1).trans (by simp [SimpleGraph.adjMatrix_apply]))

private lemma sum_subset_patternMatrices_inj (X : SimpleGraph V) [DecidableRel X.Adj]
    {S₁ S₂ : Finset (Matrix V V ℂ)} (hS₁ : S₁ ⊆ graphPatternMatrices X)
    (hS₂ : S₂ ⊆ graphPatternMatrices X) (heq : ∑ P ∈ S₁, P = ∑ P ∈ S₂, P) : S₁ = S₂ := by
  classical
  rw [graphPatternMatrices_def] at hS₁ hS₂
  have hsum_eq : ∀ S ⊆ patternMatrixFinset (X.adjMatrix ℂ),
      ∑ P : patternMatrixFinset (X.adjMatrix ℂ),
        (if P.1 ∈ S then (1 : ℂ) else 0) • (P : Matrix V V ℂ) = ∑ P ∈ S, P := fun S hS ↦ by
    rw [Finset.univ_eq_attach, Finset.sum_attach (patternMatrixFinset (X.adjMatrix ℂ))
      (fun P ↦ (if P ∈ S then (1 : ℂ) else 0) • P)]
    simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  have hc := Fintype.linearIndependent_iff.mp
    (linearIndependent_patternMatrixFinset (X.adjMatrix ℂ))
    (fun P ↦ (if P.1 ∈ S₁ then 1 else 0) - (if P.1 ∈ S₂ then 1 else 0)) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum_eq S₁ hS₁, hsum_eq S₂ hS₂, heq, sub_self])
  ext P; constructor <;> intro hP <;>
    [have h0 := hc ⟨P, hS₁ hP⟩; have h0 := hc ⟨P, hS₂ hP⟩] <;>
    simp only [hP, ↓reduceIte, sub_eq_zero] at h0 <;> by_contra hnot <;> simp [hnot] at h0

private noncomputable def graphOfPatternSubset [Nonempty V] (X : SimpleGraph V)
    [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (S : ↥(((graphPatternMatrices X).erase 1).powerset)) : SimpleGraph V :=
  let hp := sum_erase_one_props X hX (Finset.mem_powerset.mp S.2)
  patternGraph (∑ P ∈ S.1, P) hp.1 hp.2.1

private lemma adjMatrix_graphOfPatternSubset [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X) (S : ↥(((graphPatternMatrices X).erase 1).powerset))
    [DecidableRel (graphOfPatternSubset X hX S).Adj] :
    (graphOfPatternSubset X hX S).adjMatrix ℂ = ∑ P ∈ S.1, P := by
  classical
  let hp := sum_erase_one_props X hX (Finset.mem_powerset.mp S.2)
  have heq : (graphOfPatternSubset X hX S).adjMatrix ℂ =
      (patternGraph (∑ P ∈ S.1, P) hp.1 hp.2.1).adjMatrix ℂ :=
    Matrix.ext fun u v ↦ by
      change (if (graphOfPatternSubset X hX S).Adj u v then (1 : ℂ) else 0) =
        if (patternGraph (∑ P ∈ S.1, P) hp.1 hp.2.1).Adj u v then 1 else 0
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  exact heq.trans (adjMatrix_patternGraph hp.1 hp.2.1 hp.2.2)

/-- Explicit bijection between graphs polynomial in a pattern polynomial graph `X` and subsets of
`(graphPatternMatrices X).erase 1`. -/
noncomputable def graphPolynomialInEquiv [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X) :
    {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X} ≃
      ↥(((graphPatternMatrices X).erase 1).powerset) := by
  classical
  let toFun : {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X} →
      ↥(((graphPatternMatrices X).erase 1).powerset) := fun Y ↦
    let h := (isGraphPolynomialIn_iff_exists_subset_erase_one Y.1 X hX).mp
      ((isGraphPolynomialIn_congr_decidable Y.1 X _ Y.2.choose).mpr Y.2.choose_spec)
    ⟨h.choose, Finset.mem_powerset.mpr h.choose_spec.1⟩
  let invFun : ↥(((graphPatternMatrices X).erase 1).powerset) →
      {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X} := fun S ↦
    ⟨graphOfPatternSubset X hX S, inferInstance,
      (isGraphPolynomialIn_iff_exists_subset_erase_one (graphOfPatternSubset X hX S) X hX).mpr
        ⟨S.1, Finset.mem_powerset.mp S.2, adjMatrix_graphOfPatternSubset X hX S⟩⟩
  refine ⟨toFun, invFun, fun Y ↦ Subtype.ext ?_, fun S ↦ Subtype.ext ?_⟩
  · have hadj_eq : (graphOfPatternSubset X hX (toFun Y)).adjMatrix ℂ = Y.1.adjMatrix ℂ := by
      rw [adjMatrix_graphOfPatternSubset]
      exact ((isGraphPolynomialIn_iff_exists_subset_erase_one Y.1 X hX).mp
        ((isGraphPolynomialIn_congr_decidable Y.1 X _ Y.2.choose).mpr
          Y.2.choose_spec)).choose_spec.2.symm
    ext u v; have huv := congr_fun (congr_fun hadj_eq u) v
    simp only [SimpleGraph.adjMatrix_apply] at huv
    split_ifs at huv with h1 h2 h2 <;>
      first | exact iff_of_true h1 h2 | exact iff_of_false h1 h2 |
        exact absurd huv one_ne_zero | exact absurd huv zero_ne_one
  · have hspec := ((isGraphPolynomialIn_iff_exists_subset_erase_one
      (graphOfPatternSubset X hX S) X hX).mp
      ((isGraphPolynomialIn_congr_decidable _ X _ _).mpr (invFun S).2.choose_spec)).choose_spec
    have heq : ∑ P ∈ S.1, P = ∑ P ∈ (toFun (invFun S)).1, P := by
      rw [← adjMatrix_graphOfPatternSubset X hX S]; convert hspec.2
    exact sum_subset_patternMatrices_inj X
      (Finset.Subset.trans hspec.1 (Finset.erase_subset _ _))
      (Finset.Subset.trans (Finset.mem_powerset.mp S.2) (Finset.erase_subset _ _)) heq.symm

/-- **Corollary (`main.tex:884–888`)**: the number of graphs in the adjacency algebra of a pattern
polynomial graph `X` is `2 ^ (r - 1)`, where `r = deg(minpoly ℂ (X.adjMatrix ℂ))`. -/
theorem card_graphPolynomialIn_eq [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X)
    [Fintype {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X}] :
    Fintype.card {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X} =
      2 ^ (matMinpolyDeg (X.adjMatrix ℂ) - 1) := by
  rw [Fintype.card_congr (graphPolynomialInEquiv X hX), Fintype.card_coe, Finset.card_powerset,
    Finset.card_erase_of_mem (one_mem_graphPatternMatrices_of_isPatternPolynomial X hX),
    ← (isPatternPolynomial_iff_minpolyDeg_eq_card X).mp hX]

/-- `Nat.card` form of `card_graphPolynomialIn_eq` requiring no `Fintype` instance. -/
theorem natCard_graphPolynomialIn_eq [Nonempty V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X) :
    Nat.card {Y : SimpleGraph V // ∃ _ : DecidableRel Y.Adj, IsGraphPolynomialIn Y X} =
      2 ^ (matMinpolyDeg (X.adjMatrix ℂ) - 1) := by
  classical exact Nat.card_eq_fintype_card.trans (card_graphPolynomialIn_eq X hX)

end PolynomialGraphCharacterization

/-! ### Coherent Closure Inclusion and Four Structural Consequences -/

section StructuralConsequences
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma (`main.tex:890–893`)**: if `Y` is a polynomial in a pattern polynomial graph `X`, then
`CC(Y) ≤ CC(X)`. -/
theorem graphCoherentClosure_le_of_isGraphPolynomialIn (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) :
    graphCoherentClosure Y ≤ graphCoherentClosure X := by
  rw [graphCoherentClosure_def, matCoherentClosure_le_iff, ← CoherentAlgebra.mem_toSubalgebra,
    ← (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure X).mp hX]
  exact isGraphPolynomialIn_iff.mp hYX

private lemma graphCoherentClosure_le_adjacencyAlgebra {Y X : SimpleGraph V}
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) :
    (graphCoherentClosure Y).toSubmodule ≤ (X.adjacencyAlgebra ℂ).toSubmodule := by
  rw [(lem_pp_iff_adjacencyAlgebra_eq_coherentClosure X).mp hX]
  exact graphCoherentClosure_le_of_isGraphPolynomialIn Y X hX hYX

private lemma graphCoherentClosure_comm_of_isGraphPolynomialIn {Y X : SimpleGraph V}
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) :
    ∀ M ∈ graphCoherentClosure Y, ∀ N ∈ graphCoherentClosure Y, M * N = N * M := fun _ hM _ hN ↦
  X.mul_comm_of_mem_adjacencyAlgebra
    (graphCoherentClosure_le_adjacencyAlgebra hX hYX hM)
    (graphCoherentClosure_le_adjacencyAlgebra hX hYX hN)

/-- Every matrix in `graphCoherentClosure Y` is symmetric when `Y` is a polynomial in a pattern
polynomial graph `X` (`main.tex:897`). -/
theorem isSymm_of_mem_graphCoherentClosure_of_isGraphPolynomialIn {Y X : SimpleGraph V}
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) {M : Matrix V V ℂ} (hM : M ∈ graphCoherentClosure Y) :
    M.IsSymm :=
  X.isSymm_of_mem_adjacencyAlgebra (graphCoherentClosure_le_adjacencyAlgebra hX hYX hM)

/-- **Consequence 1 (`main.tex:901`)**: every graph `Y` polynomial in a pattern polynomial graph
`X` on nonempty finite vertices is walk-regular. -/
theorem isWalkRegular_of_isGraphPolynomialIn [Nonempty V] (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) : Y.IsWalkRegular := by
  rw [thm_walk_isWalkRegular_iff]; let W := graphCoherentClosure Y
  obtain ⟨c₀, hc₀⟩ := mem_coherentStdBasis_iff.mp
    (one_mem_coherentStdBasis_of_comm W (graphCoherentClosure_comm_of_isGraphPolynomialIn hX hYX))
  have hmk : ∀ x : V, Quotient.mk W.pairSetoid (x, x) = c₀ := fun x ↦ by
    by_contra hne
    have h0 : W.basisAdj c₀ x x = 0 := by
      rw [W.basisAdj_def]; exact relAdjMatrix_apply_of_notMem (by simpa using hne)
    rw [hc₀, Matrix.one_apply_eq] at h0; exact one_ne_zero h0
  intro s u v
  have hself : Y.adjMatrix ℂ ∈ W := by
    change Y.adjMatrix ℂ ∈ graphCoherentClosure Y; rw [graphCoherentClosure_def]
    exact self_mem_matCoherentClosure _
  exact Quotient.exact ((hmk u).trans (hmk v).symm) _
    ((W.toSubalgebra).pow_mem (CoherentAlgebra.mem_toSubalgebra.mpr hself) s)

/-- **Consequence 2 (`main.tex:902`)**: every *connected* graph `Y` polynomial in a pattern
polynomial graph `X` is super-regular (via Lemma 3.9 and `CC(Y)` commutativity). -/
theorem isSuperRegular_of_isGraphPolynomialIn (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) (hconn : Y.Connected) : IsSuperRegular Y := by
  refine isSuperRegular_of_distMatrix_comm hconn fun i j hi hj ↦ ?_
  have hle : graphPatternSubspace Y ≤ (graphCoherentClosure Y).toSubmodule := by
    rw [graphPatternSubspace_def, graphCoherentClosure_def]
    exact patternSubspace_le_matCoherentClosure _
  exact graphCoherentClosure_comm_of_isGraphPolynomialIn hX hYX
    _ (hle (lem_dp_distMatrix_mem_patternSubspace hconn i hi).1)
    _ (hle (lem_dp_distMatrix_mem_patternSubspace hconn j hj).1)

/-- **Erratum witness (`main.tex:902`)**: `(⊥ : SimpleGraph (Fin 4))` is a polynomial in the
pattern polynomial graph `(⊤ : SimpleGraph (Fin 4))`, yet is disconnected and hence not
super-regular. -/
theorem bot_fin_four_isGraphPolynomialIn_top_not_isSuperRegular :
    IsPatternPolynomial (⊤ : SimpleGraph (Fin 4)) ∧
      IsGraphPolynomialIn (⊥ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ IsSuperRegular (⊥ : SimpleGraph (Fin 4)) := by
  refine ⟨isPatternPolynomial_complete (Fin 4), ?_, ?_⟩
  · rw [isGraphPolynomialIn_iff, SimpleGraph.adjMatrix_bot]
    exact ((⊤ : SimpleGraph (Fin 4)).adjacencyAlgebra ℂ).zero_mem
  · intro hsup; obtain ⟨w⟩ := (isSuperRegular_iff.mp hsup).1 0 1
    cases w with | cons hadj _ => exact hadj

/-- **Consequence 3 (`main.tex:903`, repaired to exclude `K_1` as well as `K_2`)**: if `|V| ≥ 2`,
`Y` is a polynomial in a pattern polynomial graph `X`, and `Y` is not isomorphic to `K_2`, then `Y`
has a multiple eigenvalue. -/
theorem hasMultipleEigenvalue_of_isGraphPolynomialIn (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hcard : 2 ≤ Fintype.card V)
    (hX : IsPatternPolynomial X) (hYX : IsGraphPolynomialIn Y X)
    (hnK2 : ¬ Nonempty (Y ≃g (⊤ : SimpleGraph (Fin 2)))) : HasMultipleEigenvalue Y := by
  rcases eq_or_lt_of_le hcard with hc2 | hgt
  · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hc2.symm
    have hpair : ∀ x : V, x = e.symm 0 ∨ x = e.symm 1 := fun x ↦ by
      have hx := (e x).isLt
      rcases (by omega : (e x).val = 0 ∨ (e x).val = 1) with h | h <;>
        [left; right] <;> exact e.eq_symm_apply.mpr (Fin.ext h)
    have hbotA : Y.adjMatrix ℂ = 0 := by
      by_cases h01 : Y.Adj (e.symm 0) (e.symm 1)
      · exfalso; refine hnK2 ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
        rcases hpair u with rfl | rfl <;> rcases hpair v with rfl | rfl <;> simp [h01, h01.symm]
      · ext u v; rw [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]
        rcases hpair u with rfl | rfl <;> rcases hpair v with rfl | rfl <;>
          simp [h01, show ¬ Y.Adj (e.symm 1) (e.symm 0) from fun h ↦ h01 h.symm]
    rw [hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt, SimpleGraph.adjacencyAlgebra_def,
      hbotA, Algebra.adjoin_singleton_zero, Subalgebra.finrank_bot, ← hc2]
    decide
  · rw [hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt]
    have hle := (cor_mul_finrank_le_of_comm Y hgt
      (graphCoherentClosure_comm_of_isGraphPolynomialIn hX hYX)).1
    omega

/-- **Erratum witness (`main.tex:903`)**: `K_1 = (⊤ : SimpleGraph (Fin 1))` is a polynomial in
itself and not isomorphic to `K_2`, yet has no multiple eigenvalue. -/
theorem top_fin_one_isGraphPolynomialIn_not_hasMultipleEigenvalue :
    IsPatternPolynomial (⊤ : SimpleGraph (Fin 1)) ∧
      IsGraphPolynomialIn (⊤ : SimpleGraph (Fin 1)) (⊤ : SimpleGraph (Fin 1)) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ HasMultipleEigenvalue (⊤ : SimpleGraph (Fin 1)) :=
  let h1 := hasSimpleEigenvalue_top_fin_one
  ⟨h1.2.1, isGraphPolynomialIn_iff.mpr ((⊤ : SimpleGraph (Fin 1)).adjMatrix_mem_adjacencyAlgebra ℂ),
    h1.2.2.1, h1.2.2.2.2.1⟩

/-- **Consequence 4 (`main.tex:904`, repaired to `2 < |V|`)**: if `2 < |V|` and `Y` is a polynomial
in a pattern polynomial graph `X`, then `dim_ℂ CC(Y) ≤ |V| - 1`. -/
theorem finrank_graphCoherentClosure_le_of_isGraphPolynomialIn (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hcard : 2 < Fintype.card V)
    (hX : IsPatternPolynomial X) (hYX : IsGraphPolynomialIn Y X) :
    Module.finrank ℂ (graphCoherentClosure Y).toSubmodule ≤ Fintype.card V - 1 := by
  have hcommX : ∀ M ∈ graphCoherentClosure X, ∀ N ∈ graphCoherentClosure X, M * N = N * M := by
    intro M hM N hN
    rw [← CoherentAlgebra.mem_toSubalgebra,
      ← (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure X).mp hX] at hM hN
    exact X.mul_comm_of_mem_adjacencyAlgebra hM hN
  exact (Submodule.finrank_mono (graphCoherentClosure_le_adjacencyAlgebra hX hYX)).trans
    (by simpa [Subalgebra.finrank_toSubmodule] using (cor_mul_finrank_le_of_comm X hcard hcommX).1)

/-- **Consequence 4 (`main.tex:904`, odd-order bound, multiplicative form)**: if `|V|` is odd and
`Y` is a polynomial in a pattern polynomial graph `X`, then `2 * dim_ℂ CC(Y) ≤ |V| + 1`. -/
theorem two_mul_finrank_graphCoherentClosure_le_of_isGraphPolynomialIn_odd (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) (hodd : Odd (Fintype.card V)) :
    2 * Module.finrank ℂ (graphCoherentClosure Y).toSubmodule ≤ Fintype.card V + 1 := by
  have hfr := Submodule.finrank_mono (graphCoherentClosure_le_adjacencyAlgebra hX hYX)
  rw [Subalgebra.finrank_toSubmodule] at hfr
  have h2 := two_mul_finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd X hX hodd; omega

/-- **Consequence 4 (`main.tex:904`, odd-order bound)**: if `|V|` is odd and `Y` is a polynomial in
a pattern polynomial graph `X`, then `dim_ℂ CC(Y) ≤ (|V| + 1) / 2`. -/
theorem finrank_graphCoherentClosure_le_of_isGraphPolynomialIn_odd (Y X : SimpleGraph V)
    [DecidableRel Y.Adj] [DecidableRel X.Adj] (hX : IsPatternPolynomial X)
    (hYX : IsGraphPolynomialIn Y X) (hodd : Odd (Fintype.card V)) :
    Module.finrank ℂ (graphCoherentClosure Y).toSubmodule ≤ (Fintype.card V + 1) / 2 := by
  have h2 := two_mul_finrank_graphCoherentClosure_le_of_isGraphPolynomialIn_odd Y X hX hYX hodd
  omega

/-- **Erratum witness (`main.tex:904`)**: on `K_2 = (⊤ : SimpleGraph (Fin 2))`,
`IsGraphPolynomialIn K_2 K_2` holds yet `dim_ℂ CC(K_2) = 2 > |Fin 2| - 1`. -/
theorem finrank_graphCoherentClosure_top_fin_two_erratum :
    IsPatternPolynomial (⊤ : SimpleGraph (Fin 2)) ∧
      IsGraphPolynomialIn (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ∧
      Module.finrank ℂ (graphCoherentClosure (⊤ : SimpleGraph (Fin 2))).toSubmodule = 2 ∧
      Fintype.card (Fin 2) - 1 <
        Module.finrank ℂ (graphCoherentClosure (⊤ : SimpleGraph (Fin 2))).toSubmodule := by
  let K2 : SimpleGraph (Fin 2) := ⊤; have hPP := isPatternPolynomial_complete (Fin 2)
  have hdim : Module.finrank ℂ (graphCoherentClosure K2).toSubmodule = 2 := by
    change Module.finrank ℂ ((graphCoherentClosure K2).toSubalgebra.toSubmodule) = 2
    rw [← (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure K2).mp hPP,
      Subalgebra.finrank_toSubmodule]
    exact SimpleGraph.finrank_adjacencyAlgebra_top ℂ
  refine ⟨hPP, isGraphPolynomialIn_iff.mpr (K2.adjMatrix_mem_adjacencyAlgebra ℂ), hdim, ?_⟩
  rw [hdim, Fintype.card_fin]; decide

end StructuralConsequences

/-! ### Circulant Graphs as Polynomials in `cycleGraph n` -/

section CirculantAndCycle

private def cyclicShiftMat (m : ℕ) (k : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun u v ↦ if v - u = k then 1 else 0

private lemma cyclicShiftMat_zero (m : ℕ) : cyclicShiftMat m 0 = 1 := Matrix.ext fun u v ↦ by
  simp only [cyclicShiftMat, Matrix.of_apply, sub_eq_zero, Matrix.one_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

private lemma cyclicShiftMat_mul (m : ℕ) (a b : Fin (m + 1)) :
    cyclicShiftMat m a * cyclicShiftMat m b = cyclicShiftMat m (a + b) := Matrix.ext fun u v ↦ by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u + a)]
  · simp only [cyclicShiftMat, Matrix.of_apply, add_sub_cancel_left, ↓reduceIte, one_mul]
    have hiff : v - (u + a) = b ↔ v - u = a + b := by
      constructor <;> intro h <;> rw [sub_eq_iff_eq_add] at h ⊢ <;> rw [h] <;> abel
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1
  · intro w _ hne; have hw : w - u ≠ a := fun h ↦ hne (by rw [← h]; abel)
    simp [cyclicShiftMat, hw]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma cycleGraph_adjMatrix_eq_shifts (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).adjMatrix ℂ =
      cyclicShiftMat (m + 2) 1 + cyclicShiftMat (m + 2) (-1) := by
  have h1ne : (1 : Fin (m + 3)) ≠ (-1 : Fin (m + 3)) := fun h ↦ by
    have h2 : (1 : Fin (m + 3)) + 1 = 0 := by nth_rw 2 [h]; exact add_neg_cancel _
    have hval := congrArg Fin.val h2
    have h2v : ((1 : Fin (m + 3)) + 1).val = 2 := by
      change (1 + 1) % (m + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
    rw [h2v, Fin.val_zero] at hval; omega
  ext u v
  simp only [Matrix.add_apply, cyclicShiftMat, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj u v ↔ v - u = 1 ∨ v - u = -1 := by
    rw [SimpleGraph.cycleGraph_adj]; constructor <;> rintro (h | h) <;>
      [exact Or.inr (by rw [← h]; abel); exact Or.inl h; exact Or.inr h;
       exact Or.inl (by rw [← neg_eq_iff_eq_neg.mpr h]; abel)]
  by_cases h1 : v - u = (1 : Fin (m + 3)) <;> by_cases hm1 : v - u = (-1 : Fin (m + 3))
  · exact absurd (h1.symm.trans hm1) h1ne
  · simp [hadj.mpr (Or.inl h1), h1, h1ne]
  · simp [hadj.mpr (Or.inr hm1), hm1, h1ne.symm]
  · have ha : ¬ (SimpleGraph.cycleGraph (m + 3)).Adj u v :=
      fun h ↦ by rcases hadj.mp h with h' | h' <;> contradiction
    simp [ha, h1, hm1]

/-- Evaluating the Chebyshev polynomial `Polynomial.Chebyshev.C ℂ k` at the adjacency matrix of
`SimpleGraph.cycleGraph n` (`3 ≤ n`) yields the sum of cyclic shifts `S^k + S^{-k}`
(`main.tex:913–915`). -/
theorem aeval_chebyshev_C_cycleGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    Polynomial.aeval ((SimpleGraph.cycleGraph n).adjMatrix ℂ)
        (Polynomial.Chebyshev.C ℂ (k : ℤ)) =
      Matrix.of (fun u v : Fin n ↦
        if v - u = ⟨k % n, Nat.mod_lt k (by omega)⟩ then (1 : ℂ) else 0) +
      Matrix.of (fun u v : Fin n ↦
        if v - u = -⟨k % n, Nat.mod_lt k (by omega)⟩ then (1 : ℂ) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let A := (SimpleGraph.cycleGraph (m + 3)).adjMatrix ℂ
  have hsucc : ∀ t : ℕ, Fin.ofNat (m + 3) (t + 1) = (1 : Fin (m + 3)) + Fin.ofNat (m + 3) t :=
    fun t ↦ Fin.ext (by simp [Fin.val_add, show 1 + t = t + 1 by omega])
  have hbase : ∀ t : ℕ, Polynomial.aeval A (Polynomial.Chebyshev.C ℂ (t : ℤ)) =
      cyclicShiftMat (m + 2) (Fin.ofNat (m + 3) t) +
        cyclicShiftMat (m + 2) (-Fin.ofNat (m + 3) t) := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | _ | t
      · simp only [Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat, Fin.ofNat_zero,
          neg_zero, cyclicShiftMat_zero]; norm_num
      · rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, Polynomial.Chebyshev.C_one, Polynomial.aeval_X,
          show Fin.ofNat (m + 3) (0 + 1) = (1 : Fin (m + 3)) from rfl]
        exact cycleGraph_adjMatrix_eq_shifts m
      · have hrec := congrArg (Polynomial.aeval A) (Polynomial.Chebyshev.C_add_two ℂ (t : ℤ))
        have ih1 := ih (t + 1) (by omega); have ih0 := ih t (by omega)
        rw [show ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 by push_cast; rfl, hrec, map_sub, map_mul,
          Polynomial.aeval_X, show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; rfl, ih1, ih0,
          show A = cyclicShiftMat (m + 2) 1 + cyclicShiftMat (m + 2) (-1) from
            cycleGraph_adjMatrix_eq_shifts m]
        simp only [Matrix.add_mul, Matrix.mul_add, cyclicShiftMat_mul]
        rw [← hsucc (t + 1), show (-1 : Fin (m + 3)) + -Fin.ofNat (m + 3) (t + 1) =
            -Fin.ofNat (m + 3) (t + 2) by rw [hsucc (t + 1)]; abel,
          show (1 : Fin (m + 3)) + -Fin.ofNat (m + 3) (t + 1) = -Fin.ofNat (m + 3) t by
            rw [hsucc t]; abel,
          show (-1 : Fin (m + 3)) + Fin.ofNat (m + 3) (t + 1) = Fin.ofNat (m + 3) t by
            rw [hsucc t]; abel]
        abel
  exact hbase k

/-- Every circulant graph on `Fin n` (`n ≥ 1`) is a polynomial in `SimpleGraph.cycleGraph n`
(`main.tex:913–915`). -/
theorem isGraphPolynomialIn_circulantGraph_cycleGraph {n : ℕ} [NeZero n] (S : Set (Fin n))
    [DecidableRel (SimpleGraph.circulantGraph S).Adj] :
    IsGraphPolynomialIn (SimpleGraph.circulantGraph S) (SimpleGraph.cycleGraph n) := by
  classical
  rw [isGraphPolynomialIn_iff, SimpleGraph.mem_adjacencyAlgebra_iff_exists_polynomial]
  rcases lt_or_ge n 3 with hlt | hge
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    interval_cases n
    · exact ⟨0, by ext u v; simp [SimpleGraph.adjMatrix_apply, Subsingleton.elim u v]⟩
    · by_cases h1 : (1 : Fin 2) ∈ S
      · refine ⟨Polynomial.X, by ext u v; rw [Polynomial.aeval_X, SimpleGraph.adjMatrix_apply,
          SimpleGraph.adjMatrix_apply]; fin_cases u <;> fin_cases v <;>
          simp [SimpleGraph.circulantGraph_adj, SimpleGraph.cycleGraph_adj, h1]⟩
      · have hm1 : (-1 : Fin 2) ∉ S := by simpa [show (-1 : Fin 2) = 1 from rfl] using h1
        refine ⟨0, by ext u v; simp only [map_zero, Matrix.zero_apply, SimpleGraph.adjMatrix_apply,
          SimpleGraph.circulantGraph_adj]; fin_cases u <;> fin_cases v <;> simp [h1, hm1]⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    let T : Finset (Fin (m + 3)) := Finset.univ.filter fun d ↦ d ≠ 0 ∧ (d ∈ S ∨ -d ∈ S)
    have hY_sum : (SimpleGraph.circulantGraph S).adjMatrix ℂ =
        ∑ d ∈ T, cyclicShiftMat (m + 2) d := by
      ext u v; rw [SimpleGraph.adjMatrix_apply, Matrix.sum_apply]
      have hadj : (SimpleGraph.circulantGraph S).Adj u v ↔ v - u ∈ T := by
        simp only [T, SimpleGraph.circulantGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hne, h⟩ ↦ ⟨sub_ne_zero.mpr (Ne.symm hne), ?_⟩,
          fun ⟨hne, h⟩ ↦ ⟨Ne.symm (sub_ne_zero.mp hne), ?_⟩⟩
        · rcases h with h | h <;> [exact Or.inr (by convert h using 1; abel); exact Or.inl h]
        · rcases h with h | h <;> [exact Or.inr h; exact Or.inl (by convert h using 1; abel)]
      by_cases hvu : v - u ∈ T
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hadj.mpr hvu) h, Finset.sum_eq_single (v - u)]
        · simp [cyclicShiftMat]
        · intro d _ hne; simp [cyclicShiftMat, Ne.symm hne]
        · exact fun h ↦ absurd hvu h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hadj.mp h) hvu]
        exact (Finset.sum_eq_zero fun d hd ↦ by
          have hne : v - u ≠ d := fun h ↦ hvu (h ▸ hd); simp [cyclicShiftMat, hne]).symm
    have hT_neg : ∀ d ∈ T, -d ∈ T := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨_, hne, hmem⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr hne,
        by rcases hmem with h | h <;> [exact Or.inr (by simpa using h); exact Or.inl h]⟩
    have hsum_neg : ∑ d ∈ T, cyclicShiftMat (m + 2) (-d) = ∑ d ∈ T, cyclicShiftMat (m + 2) d :=
      Finset.sum_bij (fun d _ ↦ -d) hT_neg (fun _ _ _ _ h ↦ neg_injective h)
        (fun b hb ↦ ⟨-b, hT_neg b hb, neg_neg b⟩) fun _ _ ↦ rfl
    refine ⟨∑ d ∈ T, Polynomial.C (1 / 2 : ℂ) * Polynomial.Chebyshev.C ℂ (d.val : ℤ), ?_⟩
    rw [map_sum]
    have hterm : ∀ d ∈ T, Polynomial.aeval ((SimpleGraph.cycleGraph (m + 3)).adjMatrix ℂ)
        (Polynomial.C (1 / 2 : ℂ) * Polynomial.Chebyshev.C ℂ (d.val : ℤ)) =
        (1 / 2 : ℂ) • (cyclicShiftMat (m + 2) d + cyclicShiftMat (m + 2) (-d)) := fun d _ ↦ by
      rw [map_mul, Polynomial.aeval_C, Algebra.smul_def]; congr 1
      have hval : (⟨d.val % (m + 3), Nat.mod_lt d.val (Nat.succ_pos _)⟩ : Fin (m + 3)) = d :=
        Fin.ext (Nat.mod_eq_of_lt d.isLt)
      simpa [cyclicShiftMat, hval] using aeval_chebyshev_C_cycleGraph hge d.val
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_add_distrib, hsum_neg,
      ← two_smul ℂ, smul_smul, hY_sum]
    norm_num

/-- Any circulant graph on `ZMod n`, pulled back to `Fin n` along `ZMod.finEquiv n`, is a
polynomial in `SimpleGraph.cycleGraph n`. -/
theorem isGraphPolynomialIn_circulantGraph_zmod_comap_cycleGraph {n : ℕ} [NeZero n]
    (S : Set (ZMod n))
    [DecidableRel ((SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n)).Adj] :
    IsGraphPolynomialIn ((SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n))
      (SimpleGraph.cycleGraph n) := by
  let S' : Set (Fin n) := (ZMod.finEquiv n) ⁻¹' S
  let _ : DecidableRel (SimpleGraph.circulantGraph S').Adj := Classical.decRel _
  have heq : (SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n) =
      SimpleGraph.circulantGraph S' := by
    ext u v; simp only [SimpleGraph.comap_adj, SimpleGraph.circulantGraph_adj, S',
      Set.mem_preimage, (ZMod.finEquiv n).injective.ne_iff, map_sub]
  have hmat : ((SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n)).adjMatrix ℂ =
      (SimpleGraph.circulantGraph S').adjMatrix ℂ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply, heq]
  rw [isGraphPolynomialIn_iff, hmat]
  exact isGraphPolynomialIn_iff.mp (isGraphPolynomialIn_circulantGraph_cycleGraph S')

/-- Any circulant graph on `ZMod n` is a polynomial in `cycleGraph n` transported to `ZMod n`
along `(ZMod.finEquiv n).symm`. -/
theorem isGraphPolynomialIn_circulantGraph_zmod {n : ℕ} [NeZero n] (S : Set (ZMod n))
    [DecidableRel (SimpleGraph.circulantGraph S).Adj]
    [DecidableRel ((SimpleGraph.cycleGraph n).comap (ZMod.finEquiv n).symm).Adj] :
    IsGraphPolynomialIn (SimpleGraph.circulantGraph S)
      ((SimpleGraph.cycleGraph n).comap (ZMod.finEquiv n).symm) := by
  let X' := (SimpleGraph.cycleGraph n).comap (ZMod.finEquiv n).symm
  let φ : SimpleGraph.cycleGraph n ≃g X' :=
    { toEquiv := ZMod.finEquiv n, map_rel_iff' := by intro u v; simp [X', SimpleGraph.comap_adj] }
  let _ : DecidableRel ((SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n)).Adj :=
    Classical.decRel _
  have hfin :=
    isGraphPolynomialIn_iff.mp (isGraphPolynomialIn_circulantGraph_zmod_comap_cycleGraph S)
  let Yf := (SimpleGraph.circulantGraph S).comap (ZMod.finEquiv n)
  have hcoe : ((φ.adjacencyAlgebraAlgEquiv ℂ ⟨Yf.adjMatrix ℂ, hfin⟩ :
      Matrix (ZMod n) (ZMod n) ℂ)) = (SimpleGraph.circulantGraph S).adjMatrix ℂ := by
    rw [SimpleGraph.Iso.coe_adjacencyAlgebraAlgEquiv]; ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, Yf, φ,
      SimpleGraph.comap_adj]
    have hx : (ZMod.finEquiv n) ((ZMod.finEquiv n : Fin n ≃ ZMod n).symm x) = x :=
      (ZMod.finEquiv n : Fin n ≃ ZMod n).apply_symm_apply x
    have hy : (ZMod.finEquiv n) ((ZMod.finEquiv n : Fin n ≃ ZMod n).symm y) = y :=
      (ZMod.finEquiv n : Fin n ≃ ZMod n).apply_symm_apply y
    rw [hx, hy]
  rw [isGraphPolynomialIn_iff, ← hcoe]
  exact (φ.adjacencyAlgebraAlgEquiv ℂ ⟨Yf.adjMatrix ℂ, hfin⟩).2

/-- Every cycle graph `SimpleGraph.cycleGraph n` is pattern polynomial (`main.tex:914–915`). -/
theorem isPatternPolynomial_cycleGraph (n : ℕ) :
    IsPatternPolynomial (SimpleGraph.cycleGraph n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isPatternPolynomial_iff]; intro P hP
    obtain ⟨q, hq, _⟩ := mem_patternMatrixFinset_iff.mp
      (graphPatternMatrices_def (SimpleGraph.cycleGraph 0) ▸ hP)
    obtain ⟨s, _, _⟩ := mem_distinctParamPolys_iff.mp hq; exact Fin.elim0 s
  · rcases lt_or_ge n 3 with hlt | hge
    · have htop : SimpleGraph.cycleGraph n = ⊤ := by
        interval_cases n
        · decide
        · ext u v; fin_cases u <;> fin_cases v <;> decide
      have hA : (SimpleGraph.cycleGraph n).adjMatrix ℂ =
          (⊤ : SimpleGraph (Fin n)).adjMatrix ℂ := by
        ext u v; simp [SimpleGraph.adjMatrix_apply, htop]
      have hPP := isPatternPolynomial_complete (Fin n)
      rw [isPatternPolynomial_iff] at hPP ⊢
      intro P hP; rw [SimpleGraph.adjacencyAlgebra_def, hA]
      exact hPP P (by simpa only [graphPatternMatrices_def, hA] using hP)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      let G := SimpleGraph.cycleGraph (m + 3)
      let D (d : Fin (m + 3)) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℂ :=
        cyclicShiftMat (m + 2) d + cyclicShiftMat (m + 2) (-d)
      have hD_mem : ∀ d : Fin (m + 3), D d ∈ G.adjacencyAlgebra ℂ := fun d ↦ by
        rw [G.mem_adjacencyAlgebra_iff_exists_polynomial]
        refine ⟨Polynomial.Chebyshev.C ℂ (d.val : ℤ), ?_⟩
        have hval : (⟨d.val % (m + 3), Nat.mod_lt d.val (Nat.succ_pos _)⟩ : Fin (m + 3)) = d :=
          Fin.ext (Nat.mod_eq_of_lt d.isLt)
        simpa [D, cyclicShiftMat, hval] using aeval_chebyshev_C_cycleGraph hge d.val
      have hrecon : ∀ B : Matrix (Fin (m + 3)) (Fin (m + 3)) ℂ,
          (∀ u v : Fin (m + 3), B u v = B 0 (v - u)) → (∀ d : Fin (m + 3), B 0 (-d) = B 0 d) →
          B ∈ G.adjacencyAlgebra ℂ := fun B hinv hsym ↦ by
        have hB_eq : B = ∑ d : Fin (m + 3), ((1 / 2 : ℂ) * B 0 d) • D d := by
          ext u v
          simp only [D, smul_add, Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, cyclicShiftMat, Matrix.of_apply, mul_ite, mul_zero]
          rw [Finset.sum_eq_single (v - u) (fun d _ hne ↦ by simp [Ne.symm hne])
              (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single (-(v - u)) (fun d _ hne ↦ by
              split_ifs with h
              · exact absurd (by rw [h, neg_neg]) hne
              · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, neg_neg, hsym (v - u), ← hinv u v]; ring
        rw [hB_eq]
        exact (G.adjacencyAlgebra ℂ).sum_mem fun d _ ↦ (G.adjacencyAlgebra ℂ).smul_mem (hD_mem d) _
      let symCirc : Subalgebra ℂ (Matrix (Fin (m + 3)) (Fin (m + 3)) ℂ) :=
        { carrier := {M | (∀ u v c : Fin (m + 3), M (u + c) (v + c) = M u v) ∧
            (∀ u v : Fin (m + 3), M (-u) (-v) = M u v)}
          mul_mem' := fun {M N} hM hN ↦ ⟨fun u v c ↦ by
            simp only [Matrix.mul_apply]
            refine (Equiv.sum_comp (Equiv.addRight c) _).symm.trans (Finset.sum_congr rfl fun w _ ↦
              by change M (u + c) (w + c) * N (w + c) (v + c) = _; rw [hM.1 u w c, hN.1 w v c]),
            fun u v ↦ by
            simp only [Matrix.mul_apply]
            refine (Equiv.sum_comp (Equiv.neg _) _).symm.trans (Finset.sum_congr rfl fun w _ ↦
              by change M (-u) (-w) * N (-w) (-v) = _; rw [hM.2 u w, hN.2 w v])⟩
          one_mem' := ⟨fun _ _ _ ↦ by simp [Matrix.one_apply], fun _ _ ↦ by simp [Matrix.one_apply]⟩
          add_mem' := fun {M N} hM hN ↦ ⟨fun u v c ↦ by simp [hM.1 u v c, hN.1 u v c],
            fun u v ↦ by simp [hM.2 u v, hN.2 u v]⟩
          zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
          algebraMap_mem' := fun _ ↦
            ⟨fun _ _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply],
             fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]⟩ }
      have hA_symCirc : G.adjMatrix ℂ ∈ symCirc := ⟨fun u v c ↦ by
        simp only [SimpleGraph.adjMatrix_apply]
        have hiff : G.Adj (u + c) (v + c) ↔ G.Adj u v := by
          simp [G, SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]
        split_ifs with h1 h2 h2 <;>
          first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1,
        fun u v ↦ by
        simp only [SimpleGraph.adjMatrix_apply]
        have hiff : G.Adj (-u) (-v) ↔ G.Adj u v := by
          simp only [G, SimpleGraph.cycleGraph_adj']
          rw [show -u - -v = v - u by abel, show -v - -u = u - v by abel, or_comm]
        split_ifs with h1 h2 h2 <;>
          first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1⟩
      have hle_symCirc : G.adjacencyAlgebra ℂ ≤ symCirc := by
        rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hA_symCirc
      have hinv_of_mem : ∀ M ∈ G.adjacencyAlgebra ℂ,
          (∀ u v : Fin (m + 3), M u v = M 0 (v - u)) ∧ (∀ d : Fin (m + 3), M 0 (-d) = M 0 d) :=
        fun M hM ↦ have hMc := hle_symCirc hM
          ⟨fun u v ↦ by simpa [zero_add, sub_add_cancel] using hMc.1 0 (v - u) u,
            fun d ↦ by simpa using hMc.2 0 d⟩
      have hcoh : IsComplexCoherentSubalgebra (G.adjacencyAlgebra ℂ) := by
        rw [isComplexCoherentSubalgebra_iff]
        refine ⟨hrecon (allOnes (Fin (m + 3)) ℂ) (fun _ _ ↦ rfl) (fun _ ↦ rfl), ?_, ?_⟩
        · intro M hM; obtain ⟨h1, h2⟩ := hinv_of_mem M hM
          refine hrecon Mᴴ (fun u v ↦ ?_) (fun d ↦ ?_)
          · simp only [Matrix.conjTranspose_apply]
            rw [h1 v u, h1 (v - u) 0, show u - v = -(v - u) by abel,
              show (0 : Fin (m + 3)) - (v - u) = -(v - u) by abel]
          · simp only [Matrix.conjTranspose_apply]
            rw [h1 (-d) 0, h1 d 0, zero_sub, neg_neg, zero_sub, h2 d]
        · intro M hM N hN
          obtain ⟨hM1, hM2⟩ := hinv_of_mem M hM; obtain ⟨hN1, hN2⟩ := hinv_of_mem N hN
          exact hrecon (Matrix.hadamard M N) (fun u v ↦ by simp [hM1 u v, hN1 u v])
            (fun d ↦ by simp [hM2 d, hN2 d])
      obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp hcoh
      have hleW : graphCoherentClosure G ≤ W := by
        rw [graphCoherentClosure_def, matCoherentClosure_le_iff, ← CoherentAlgebra.mem_toSubalgebra,
          hW]
        exact G.adjMatrix_mem_adjacencyAlgebra ℂ
      have hcc : G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra := by
        refine le_antisymm ?_ (fun M hM ↦ by rw [← hW]; exact hleW hM)
        rw [adjacencyAlgebra_eq_matPolyAlgebra, graphCoherentClosure_def]
        exact matPolyAlgebra_le_matCoherentClosure _
      exact (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mpr hcc

end CirculantAndCycle

/-! ### Representor Polynomials and the Singularity Lemma -/

section RepresentorAndSingularity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical polynomial `p_M(x) ∈ ℂ[X]` of degree `< matMinpolyDeg (X.adjMatrix ℂ)` representing
`M ∈ X.adjacencyAlgebra ℂ` (`main.tex:919–920`). -/
noncomputable def polyOfMatrix (X : SimpleGraph V) [DecidableRel X.Adj]
    (M : Matrix V V ℂ) : ℂ[X] :=
  @dite ℂ[X] (M ∈ X.adjacencyAlgebra ℂ) (Classical.propDecidable _)
    (fun hM ↦ ∑ i : Fin (matMinpolyDeg (X.adjMatrix ℂ)),
      Polynomial.C ((matPolyBasis (X.adjMatrix ℂ)).repr
        ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩ i) * Polynomial.X ^ (i : ℕ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `polyOfMatrix`. -/
theorem polyOfMatrix_def (X : SimpleGraph V) [DecidableRel X.Adj] (M : Matrix V V ℂ) :
    polyOfMatrix X M =
      @dite ℂ[X] (M ∈ X.adjacencyAlgebra ℂ) (Classical.propDecidable _)
        (fun hM ↦ ∑ i : Fin (matMinpolyDeg (X.adjMatrix ℂ)),
          Polynomial.C ((matPolyBasis (X.adjMatrix ℂ)).repr
            ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩ i) * Polynomial.X ^ (i : ℕ))
        (fun _ ↦ 0) := by rfl

/-- The representor polynomial `p_Y(x) ∈ ℂ[X]` of a graph `Y` polynomial in `X` (`main.tex:919`). -/
noncomputable def representorPoly (Y X : SimpleGraph V) [DecidableRel Y.Adj]
    [DecidableRel X.Adj] : ℂ[X] :=
  polyOfMatrix X (Y.adjMatrix ℂ)

/-- Definitional unfolding of `representorPoly`. -/
theorem representorPoly_def (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj] :
    representorPoly Y X = polyOfMatrix X (Y.adjMatrix ℂ) := by rfl

private lemma polyOfMatrix_eq_of_mem {X : SimpleGraph V} [DecidableRel X.Adj] {M : Matrix V V ℂ}
    (hM : M ∈ X.adjacencyAlgebra ℂ) :
    polyOfMatrix X M = ∑ i : Fin (matMinpolyDeg (X.adjMatrix ℂ)),
      Polynomial.C ((matPolyBasis (X.adjMatrix ℂ)).repr
        ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩ i) * Polynomial.X ^ (i : ℕ) := by
  rw [polyOfMatrix_def]; split_ifs; rfl

private lemma polyOfMatrix_aeval {X : SimpleGraph V} [DecidableRel X.Adj] {M : Matrix V V ℂ}
    (hM : M ∈ X.adjacencyAlgebra ℂ) :
    Polynomial.aeval (X.adjMatrix ℂ) (polyOfMatrix X M) = M := by
  rw [polyOfMatrix_eq_of_mem hM, map_sum]
  have hsum := congrArg (matPolyAlgebra (X.adjMatrix ℂ)).toSubmodule.subtype
    ((matPolyBasis (X.adjMatrix ℂ)).sum_repr ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩)
  rw [map_sum] at hsum
  calc ∑ i : Fin (matMinpolyDeg (X.adjMatrix ℂ)),
        Polynomial.aeval (X.adjMatrix ℂ)
          (Polynomial.C ((matPolyBasis (X.adjMatrix ℂ)).repr
            ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩ i) * Polynomial.X ^ (i : ℕ))
      = ∑ i : Fin (matMinpolyDeg (X.adjMatrix ℂ)),
          (matPolyBasis (X.adjMatrix ℂ)).repr
            ⟨M, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hM⟩ i • (X.adjMatrix ℂ) ^ (i : ℕ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    _ = M := by
          simpa only [Submodule.subtype_apply, SetLike.val_smul, coe_matPolyBasis_apply] using hsum

private lemma polyOfMatrix_natDegree_lt [Nonempty V] {X : SimpleGraph V} [DecidableRel X.Adj]
    (M : Matrix V V ℂ) : (polyOfMatrix X M).natDegree < matMinpolyDeg (X.adjMatrix ℂ) := by
  have hpos : 0 < matMinpolyDeg (X.adjMatrix ℂ) := by
    rw [← finrank_matPolyAlgebra_eq_natDegree_minpoly, ← adjacencyAlgebra_eq_matPolyAlgebra]
    exact Module.finrank_pos
  by_cases hM : M ∈ X.adjacencyAlgebra ℂ
  · rw [polyOfMatrix_eq_of_mem hM]
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hpos, fun i _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans_lt i.isLt⟩
  · have h0 : polyOfMatrix X M = 0 := by rw [polyOfMatrix_def]; split_ifs; rfl
    simpa [h0] using hpos

/-- `Polynomial.aeval (X.adjMatrix ℂ) (representorPoly Y X) = Y.adjMatrix ℂ` whenever `Y` is a
polynomial in `X`. -/
theorem representorPoly_aeval (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hYX : IsGraphPolynomialIn Y X) :
    Polynomial.aeval (X.adjMatrix ℂ) (representorPoly Y X) = Y.adjMatrix ℂ :=
  polyOfMatrix_aeval (isGraphPolynomialIn_iff.mp hYX)

/-- **Representor polynomial existence and degree bound (`main.tex:919`)**: when `[Nonempty V]`
and `IsGraphPolynomialIn Y X`, `representorPoly Y X` evaluates at `X.adjMatrix ℂ` to `Y.adjMatrix ℂ`
and has degree strictly less than `matMinpolyDeg (X.adjMatrix ℂ)`. -/
theorem representorPoly_spec [Nonempty V] (Y X : SimpleGraph V) [DecidableRel Y.Adj]
    [DecidableRel X.Adj] (hYX : IsGraphPolynomialIn Y X) :
    Polynomial.aeval (X.adjMatrix ℂ) (representorPoly Y X) = Y.adjMatrix ℂ ∧
      (representorPoly Y X).natDegree < matMinpolyDeg (X.adjMatrix ℂ) :=
  ⟨representorPoly_aeval Y X hYX, polyOfMatrix_natDegree_lt _⟩

/-- **Representor polynomial uniqueness (`main.tex:919`)**: `representorPoly Y X` is the unique
polynomial of degree `< matMinpolyDeg (X.adjMatrix ℂ)` evaluating to `Y.adjMatrix ℂ`. -/
theorem representorPoly_unique [Nonempty V] (Y X : SimpleGraph V) [DecidableRel Y.Adj]
    [DecidableRel X.Adj] (hYX : IsGraphPolynomialIn Y X) {p : ℂ[X]}
    (ha : Polynomial.aeval (X.adjMatrix ℂ) p = Y.adjMatrix ℂ)
    (hd : p.natDegree < matMinpolyDeg (X.adjMatrix ℂ)) :
    p = representorPoly Y X := by
  have hspec := representorPoly_spec Y X hYX
  have hzero : Polynomial.aeval (X.adjMatrix ℂ) (p - representorPoly Y X) = 0 := by
    rw [map_sub, ha, hspec.1, sub_self]
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ (X.adjMatrix ℂ) hzero)
    (sub_ne_zero.mpr hne)
  have hmax := Polynomial.natDegree_sub_le p (representorPoly Y X)
  have hlt := max_lt hd hspec.2
  rw [← matMinpolyDeg_def] at hle; omega

/-- **Pattern-decomposition linearity (`main.tex:920`)**: if `X` is pattern polynomial and
`Y.adjMatrix ℂ = ∑ P ∈ S, P` with `S ⊆ graphPatternMatrices X`, then
`representorPoly Y X = ∑ P ∈ S, polyOfMatrix X P`. -/
theorem representorPoly_sum_pattern (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hX : IsPatternPolynomial X) {S : Finset (Matrix V V ℂ)} (hS : S ⊆ graphPatternMatrices X)
    (hsum : Y.adjMatrix ℂ = ∑ P ∈ S, P) :
    representorPoly Y X = ∑ P ∈ S, polyOfMatrix X P := by
  have hmem : ∀ P ∈ S, P ∈ X.adjacencyAlgebra ℂ :=
    fun P hP ↦ (isPatternPolynomial_iff.mp hX) P (hS hP)
  have hYmem : Y.adjMatrix ℂ ∈ X.adjacencyAlgebra ℂ := by
    rw [hsum]; exact (X.adjacencyAlgebra ℂ).sum_mem hmem
  rw [representorPoly_def, polyOfMatrix_eq_of_mem hYmem]
  have helem : (⟨Y.adjMatrix ℂ, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hYmem⟩ :
      matPolyAlgebra (X.adjMatrix ℂ)) =
      ∑ P ∈ S.attach, ⟨P.1, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hmem P.1 P.2⟩ := by
    apply Subtype.ext
    calc Y.adjMatrix ℂ = ∑ P ∈ S, P := hsum
      _ = ∑ P ∈ S.attach, P.1 := (Finset.sum_attach S (fun P : Matrix V V ℂ ↦ P)).symm
      _ = (matPolyAlgebra (X.adjMatrix ℂ)).val
            (∑ P ∈ S.attach, ⟨P.1, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hmem P.1 P.2⟩) := by
            rw [map_sum]; rfl
      _ = ↑(∑ P ∈ S.attach, (⟨P.1, (adjacencyAlgebra_eq_matPolyAlgebra X) ▸ hmem P.1 P.2⟩ :
            matPolyAlgebra (X.adjMatrix ℂ))) := (matPolyAlgebra (X.adjMatrix ℂ)).val_apply _
  rw [helem, map_sum]
  simp only [Finset.sum_apply', map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_attach S (fun P ↦ polyOfMatrix X P)]
  exact Finset.sum_congr rfl fun P _ ↦ (polyOfMatrix_eq_of_mem (hmem P.1 P.2)).symm

private lemma toLin'_representorPoly {Y X : SimpleGraph V} [DecidableRel Y.Adj]
    [DecidableRel X.Adj] (hYX : IsGraphPolynomialIn Y X) :
    Matrix.toLin' (Y.adjMatrix ℂ) =
      Polynomial.aeval (Matrix.toLin' (X.adjMatrix ℂ)) (representorPoly Y X) := by
  rw [← representorPoly_aeval Y X hYX]
  exact (Polynomial.aeval_algHom_apply
    (Matrix.toLinAlgEquiv' : Matrix V V ℂ ≃ₐ[ℂ] _).toAlgHom
    (X.adjMatrix ℂ) (representorPoly Y X)).symm

/-- Every eigenvector of `X.adjMatrix ℂ` with eigenvalue `μ` is an eigenvector of `Y.adjMatrix ℂ`
with eigenvalue `(representorPoly Y X).eval μ` (`main.tex:920–923`). -/
theorem representorPoly_eigenvector (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hYX : IsGraphPolynomialIn Y X) {μ : ℂ} {v : V → ℂ}
    (hv : (X.adjMatrix ℂ) *ᵥ v = μ • v) :
    (Y.adjMatrix ℂ) *ᵥ v = ((representorPoly Y X).eval μ) • v := by
  have hmv : Matrix.toLin' (X.adjMatrix ℂ) v = μ • v := by rw [Matrix.toLin'_apply]; exact hv
  have hres := congrArg (fun T : Module.End ℂ (V → ℂ) ↦ T v) (toLin'_representorPoly hYX)
  rw [Matrix.toLin'_apply, Module.End.aeval_apply_of_mem_apply_eq_smul hmv] at hres
  exact hres

private lemma exists_common_root_of_one_le_natDegree_gcd {p q : ℂ[X]}
    (hdeg : 1 ≤ (EuclideanDomain.gcd p q).natDegree) :
    ∃ μ : ℂ, p.IsRoot μ ∧ q.IsRoot μ := by
  have hpos : (EuclideanDomain.gcd p q).degree ≠ 0 := fun h0 ↦ by
    have hn := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root _ hpos
  exact ⟨μ, Polynomial.dvd_iff_isRoot.mp
    ((Polynomial.dvd_iff_isRoot.mpr hμ).trans (EuclideanDomain.gcd_dvd_left _ _)),
    Polynomial.dvd_iff_isRoot.mp
      ((Polynomial.dvd_iff_isRoot.mpr hμ).trans (EuclideanDomain.gcd_dvd_right _ _))⟩

/-- **Eigenvalue mapping (`main.tex:921–923`)**: `lam` is a complex eigenvalue of `Y.adjMatrix ℂ`
iff `lam = (representorPoly Y X).eval μ` for some complex eigenvalue `μ` of `X.adjMatrix ℂ`. -/
theorem hasEigenvalue_iff_of_isGraphPolynomialIn (Y X : SimpleGraph V) [DecidableRel Y.Adj]
    [DecidableRel X.Adj] (hYX : IsGraphPolynomialIn Y X) (lam : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (Y.adjMatrix ℂ)) lam ↔
      ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) μ ∧
        (representorPoly Y X).eval μ = lam := by
  constructor
  · intro hlam
    obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
    rcases isEmpty_or_nonempty V with _ | _
    · exact absurd (Subsingleton.elim v 0) hv_ne
    · let A := X.adjMatrix ℂ; let T_X := Matrix.toLin' A; let p := representorPoly Y X
      let g := EuclideanDomain.gcd (minpoly ℂ A) (p - Polynomial.C lam)
      have hmin_ne : minpoly ℂ A ≠ 0 := (minpoly.monic (IsIntegral.of_finite ℂ A)).ne_zero
      have hg_ne : g ≠ 0 :=
        fun h0 ↦ hmin_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hminT : minpoly ℂ T_X = minpoly ℂ A := minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
      by_cases hdeg : g.natDegree = 0
      · exfalso
        have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hg_ne (by rw [hconst, hc, map_zero])
        have hbez : g =
            EuclideanDomain.gcdA (minpoly ℂ A) (p - Polynomial.C lam) * minpoly ℂ A +
            EuclideanDomain.gcdB (minpoly ℂ A) (p - Polynomial.C lam) *
              (p - Polynomial.C lam) := by
          rw [mul_comm _ (minpoly ℂ A), mul_comm _ (p - Polynomial.C lam)]
          exact EuclideanDomain.gcd_eq_gcd_ab (minpoly ℂ A) (p - Polynomial.C lam)
        have hv_ker : (Polynomial.aeval T_X (p - Polynomial.C lam)) v = 0 := by
          rw [map_sub, LinearMap.sub_apply, ← toLin'_representorPoly hYX, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
          rw [Module.End.mem_eigenspace_iff] at hv_eig; rw [hv_eig, sub_self]
        have hmin_ker : (Polynomial.aeval T_X (minpoly ℂ A)) v = 0 := by
          rw [← hminT, minpoly.aeval]; rfl
        have hsmul : g.coeff 0 • v = 0 := by
          have hev := congrArg (fun q : ℂ[X] ↦ (Polynomial.aeval T_X q) v) hbez
          rw [hconst, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
            one_apply_eq_self] at hev
          rw [hev, map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
            mul_apply_eq_comp, hmin_ker, hv_ker, map_zero, map_zero, add_zero]
        exact hv_ne ((smul_eq_zero.mp hsmul).resolve_left hc0)
      · obtain ⟨μ, hμ_min, hμ_p⟩ := exists_common_root_of_one_le_natDegree_gcd
          (by change 1 ≤ g.natDegree; omega)
        refine ⟨μ, (Module.End.hasEigenvalue_iff_isRoot).mpr (hminT ▸ hμ_min), ?_⟩
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hμ_p
        exact hμ_p
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact representorPoly_eigenvector Y X hYX hv_eig

/-- **Singularity Lemma (`main.tex:927–930`)**: when `IsGraphPolynomialIn Y X`,
`Y.adjMatrix ℂ` is singular iff `deg(gcd(minpoly ℂ (X.adjMatrix ℂ), representorPoly Y X)) ≥ 1`. -/
theorem isSingular_iff_one_le_natDegree_gcd_of_isGraphPolynomialIn
    (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hYX : IsGraphPolynomialIn Y X) :
    (Y.adjMatrix ℂ).det = 0 ↔
      1 ≤ (EuclideanDomain.gcd (minpoly ℂ (X.adjMatrix ℂ)) (representorPoly Y X)).natDegree := by
  let A := X.adjMatrix ℂ; let p := representorPoly Y X
  let g := EuclideanDomain.gcd (minpoly ℂ A) p
  have hmin_ne : minpoly ℂ A ≠ 0 := (minpoly.monic (IsIntegral.of_finite ℂ A)).ne_zero
  have hg_ne : g ≠ 0 := fun h0 ↦ hmin_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hdet_iff : (Y.adjMatrix ℂ).det = 0 ↔
      Module.End.HasEigenvalue (Matrix.toLin' (Y.adjMatrix ℂ)) 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun ⟨v, hne, hv⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, zero_smul]; exact hv, hne⟩,
      fun h0 ↦ let ⟨v, hv, hne⟩ := h0.exists_hasEigenvector
        ⟨v, hne, by
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, zero_smul] at hv; exact hv⟩⟩
  rw [hdet_iff, hasEigenvalue_iff_of_isGraphPolynomialIn Y X hYX 0]
  have hminT : minpoly ℂ (Matrix.toLin' A) = minpoly ℂ A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  constructor
  · rintro ⟨μ, hμ, hpμ⟩
    have hμ_min : (minpoly ℂ A).IsRoot μ := hminT ▸ (Module.End.hasEigenvalue_iff_isRoot).mp hμ
    have hdvd : Polynomial.X - Polynomial.C μ ∣ g := EuclideanDomain.dvd_gcd
      (Polynomial.dvd_iff_isRoot.mpr hμ_min) (Polynomial.dvd_iff_isRoot.mpr hpμ)
    simpa [Polynomial.natDegree_X_sub_C] using Polynomial.natDegree_le_of_dvd hdvd hg_ne
  · intro hdeg
    obtain ⟨μ, hμ_min, hμ_p⟩ := exists_common_root_of_one_le_natDegree_gcd hdeg
    exact ⟨μ, (Module.End.hasEigenvalue_iff_isRoot).mpr (hminT ▸ hμ_min), hμ_p⟩

private def c4AdjBool (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 0 | 3, 2 => true
  | _, _ => false

/-- **Joint singular / non-singular witness on `cycleGraph 4`**: `SimpleGraph.cycleGraph 4` is
pattern polynomial; `Y₁ = cycleGraph 4` is polynomial in `cycleGraph 4` and singular (`det = 0`,
`gcd` degree `≥ 1`), while `Y₂ = (cycleGraph 4)ᶜ` is polynomial in `cycleGraph 4` and non-singular
(`det ≠ 0`, `gcd` degree `0`). -/
theorem cycleGraph_four_singularity_witness :
    let X := SimpleGraph.cycleGraph 4
    let Y₁ := SimpleGraph.cycleGraph 4
    let Y₂ := (SimpleGraph.cycleGraph 4)ᶜ
    IsPatternPolynomial X ∧
      IsGraphPolynomialIn Y₁ X ∧ (Y₁.adjMatrix ℂ).det = 0 ∧
      1 ≤ (EuclideanDomain.gcd (minpoly ℂ (X.adjMatrix ℂ)) (representorPoly Y₁ X)).natDegree ∧
      IsGraphPolynomialIn Y₂ X ∧ (Y₂.adjMatrix ℂ).det ≠ 0 ∧
      (EuclideanDomain.gcd (minpoly ℂ (X.adjMatrix ℂ)) (representorPoly Y₂ X)).natDegree = 0 := by
  let X := SimpleGraph.cycleGraph 4; let Y₁ := SimpleGraph.cycleGraph 4
  let Y₂ := (SimpleGraph.cycleGraph 4)ᶜ
  have hc4 : ∀ u v : Fin 4, Y₁.Adj u v ↔ c4AdjBool u v = true := by decide
  have hc4c : ∀ u v : Fin 4, Y₂.Adj u v ↔ (u != v && !c4AdjBool u v) = true := by decide
  have hYX₁ : IsGraphPolynomialIn Y₁ X :=
    isGraphPolynomialIn_iff.mpr (X.adjMatrix_mem_adjacencyAlgebra ℂ)
  have hdet₁ : (Y₁.adjMatrix ℂ).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![1, 0, -1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
      hc4, Pi.zero_apply]; fin_cases i <;> simp [c4AdjBool]
  have hY₂_eq : Y₂ = SimpleGraph.circulantGraph ({2} : Set (Fin 4)) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  have hYX₂ : IsGraphPolynomialIn Y₂ X := by
    let _ : DecidableRel (SimpleGraph.circulantGraph ({2} : Set (Fin 4))).Adj := Classical.decRel _
    have hmat : Y₂.adjMatrix ℂ = (SimpleGraph.circulantGraph ({2} : Set (Fin 4))).adjMatrix ℂ := by
      ext u v; simp [SimpleGraph.adjMatrix_apply, hY₂_eq]
    rw [isGraphPolynomialIn_iff, hmat]
    exact isGraphPolynomialIn_iff.mp (isGraphPolynomialIn_circulantGraph_cycleGraph {2})
  have hsq : Y₂.adjMatrix ℂ * Y₂.adjMatrix ℂ = 1 := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply, hc4c,
      Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp [c4AdjBool]
  have hdet₂ : (Y₂.adjMatrix ℂ).det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd; exact zero_ne_one hd
  have hgcd₂ :
      (EuclideanDomain.gcd (minpoly ℂ (X.adjMatrix ℂ)) (representorPoly Y₂ X)).natDegree = 0 := by
    by_contra hne
    exact hdet₂ ((isSingular_iff_one_le_natDegree_gcd_of_isGraphPolynomialIn Y₂ X hYX₂).mpr
      (Nat.pos_of_ne_zero hne))
  exact ⟨isPatternPolynomial_cycleGraph 4, hYX₁, hdet₁,
    (isSingular_iff_one_le_natDegree_gcd_of_isGraphPolynomialIn Y₁ X hYX₁).mp hdet₁,
    hYX₂, hdet₂, hgcd₂⟩

end RepresentorAndSingularity

end Papers.arxiv_1106_4745
