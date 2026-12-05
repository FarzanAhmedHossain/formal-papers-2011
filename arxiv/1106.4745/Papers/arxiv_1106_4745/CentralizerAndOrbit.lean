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

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Centralizer Algebras, Orbitals, and Orbit Polynomial Graphs (`arXiv:1106.4745`, §4 Part 1)

Formalizes the first part of Section 4 of A. Satyanarayana Reddy and
Shashank K. Mehta, *Pattern polynomial graphs* (`arXiv:1106.4745v1`), under standard Lean axioms:

* `permCentralizerAlgebra`, `graphCentralizerAlgebra`, `autToPermHom`, `autPermSubgroup`:
  complex centralizer algebras of permutation groups and graph automorphism groups.
* `IsDiagOrbital`, `orbitalAdjMatrix_diag_or_offdiag`,
  `isComplexCoherentSubalgebra_graphCentralizerAlgebra`, `coherentStdBasis_graphCentralizerAlgebra`,
  `graphCentralizerAlgebra_compl`,
  `adjacencyAlgebra_le_patternSubspace_le_coherentClosure_le_centralizer`: K–R–R–T theorem
  (no vertex-transitivity assumed), complement invariance, and `𝒜(G) ≤ L(G) ≤ CC(G) ≤ V(G)`.
* `IsOrbitPolynomial`, `isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer`,
  `isPatternPolynomial_of_isOrbitPolynomial`, `isOrbitPolynomial_compl`, `patternSimpleGraph`,
  `autPatternSimpleGraphHom`, `autPatternGraphHom`, `aut_le_patternSimpleGraph_aut`,
  `aut_le_patternGraph_aut`: orbit polynomial graphs and pattern-matrix automorphisms.
* `isOrbitPolynomial_of_connected_isVertexTransitive_prime_card`,
  `isOrbitPolynomial_iff_comm_of_connected_prime_card`,
  `isPatternPolynomial_of_connected_prime_card_comm`: Beezer's prime-order theorem and
  prime-order commutativity equivalence.

## Source correspondence & errata

* `main.tex` lines 493–585 (Section 4, Observation 4.1–Lemma 4.6).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Centralizer Algebras, Orbitals, and the K–R–R–T Theorem -/

section AutPerm
variable {V : Type*}

/-- Canonical embedding `(G ≃g G) →* Equiv.Perm V` viewing graph automorphisms as vertex
permutations. -/
def autToPermHom (G : SimpleGraph V) : (G ≃g G) →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `autToPermHom G`. -/
@[simp] theorem autToPermHom_apply (G : SimpleGraph V) (φ : G ≃g G) :
    autToPermHom G φ = φ.toEquiv := by rfl

/-- `autToPermHom G` is injective. -/
theorem injective_autToPermHom (G : SimpleGraph V) : Function.Injective (autToPermHom G) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- The automorphism group `Aut(G)` realized as a subgroup of `Equiv.Perm V`. -/
def autPermSubgroup (G : SimpleGraph V) : Subgroup (Equiv.Perm V) := (autToPermHom G).range

/-- Definitional unfolding of `autPermSubgroup`. -/
theorem autPermSubgroup_def (G : SimpleGraph V) :
    autPermSubgroup G = (autToPermHom G).range := by rfl

/-- Membership characterization of `autPermSubgroup G`. -/
@[simp] theorem mem_autPermSubgroup_iff {G : SimpleGraph V} {g : Equiv.Perm V} :
    g ∈ autPermSubgroup G ↔ ∃ φ : G ≃g G, φ.toEquiv = g := by rfl

end AutPerm

section CentralizerAlgebra
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex centralizer algebra `V_ℂ(Γ)` of a permutation subgroup `Γ ≤ Equiv.Perm V`. -/
def permCentralizerAlgebra (Γ : Subgroup (Equiv.Perm V)) : Subalgebra ℂ (Matrix V V ℂ) where
  carrier := {M | ∀ g ∈ Γ, autPermMatrix g * M = M * autPermMatrix g}
  mul_mem' hM hN g hg := by rw [← Matrix.mul_assoc, hM g hg, Matrix.mul_assoc, hN g hg,
    ← Matrix.mul_assoc]
  one_mem' _ _ := by simp
  add_mem' hM hN g hg := by simp [Matrix.mul_add, Matrix.add_mul, hM g hg, hN g hg]
  zero_mem' _ _ := by simp
  algebraMap_mem' r _ _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional unfolding of `permCentralizerAlgebra`. -/
theorem permCentralizerAlgebra_def (Γ : Subgroup (Equiv.Perm V)) :
    (permCentralizerAlgebra Γ : Set (Matrix V V ℂ)) =
      {M | ∀ g ∈ Γ, autPermMatrix g * M = M * autPermMatrix g} := by rfl

/-- Membership characterization of `permCentralizerAlgebra`. -/
@[simp] theorem mem_permCentralizerAlgebra_iff {Γ : Subgroup (Equiv.Perm V)} {M : Matrix V V ℂ} :
    M ∈ permCentralizerAlgebra Γ ↔ ∀ g ∈ Γ, autPermMatrix g * M = M * autPermMatrix g := by rfl

/-- Entrywise invariance characterization of `permCentralizerAlgebra`. -/
theorem mem_permCentralizerAlgebra_iff_entry_eq {Γ : Subgroup (Equiv.Perm V)}
    {M : Matrix V V ℂ} :
    M ∈ permCentralizerAlgebra Γ ↔ ∀ g ∈ Γ, ∀ u v : V, M (g u) (g v) = M u v :=
  forall₂_congr fun _ _ ↦ autPermMatrix_mul_eq_mul_autPermMatrix_iff

/-- `permCentralizerAlgebra Γ` is a complex coherent subalgebra. -/
theorem isComplexCoherentSubalgebra_permCentralizerAlgebra (Γ : Subgroup (Equiv.Perm V)) :
    IsComplexCoherentSubalgebra (permCentralizerAlgebra Γ) := by
  rw [isComplexCoherentSubalgebra_iff]
  refine ⟨mem_permCentralizerAlgebra_iff_entry_eq.mpr fun _ _ _ _ ↦ rfl, fun M hM ↦ ?_,
    fun M hM N hN ↦ ?_⟩ <;> rw [mem_permCentralizerAlgebra_iff_entry_eq] at *
  · intro g hg u v; simp [Matrix.conjTranspose_apply, hM g hg v u]
  · intro g hg u v; simp [Matrix.hadamard_apply, hM g hg u v, hN g hg u v]

/-- The complex centralizer algebra `V(G)` of a simple graph `G`. -/
def graphCentralizerAlgebra (G : SimpleGraph V) : Subalgebra ℂ (Matrix V V ℂ) where
  carrier := {M | ∀ φ : G ≃g G, autPermMatrix φ.toEquiv * M = M * autPermMatrix φ.toEquiv}
  mul_mem' hM hN φ := by rw [← Matrix.mul_assoc, hM φ, Matrix.mul_assoc, hN φ, ← Matrix.mul_assoc]
  one_mem' _ := by simp
  add_mem' hM hN φ := by simp [Matrix.mul_add, Matrix.add_mul, hM φ, hN φ]
  zero_mem' _ := by simp
  algebraMap_mem' r _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional unfolding of `graphCentralizerAlgebra`. -/
theorem graphCentralizerAlgebra_def (G : SimpleGraph V) :
    (graphCentralizerAlgebra G : Set (Matrix V V ℂ)) =
      {M | ∀ φ : G ≃g G, autPermMatrix φ.toEquiv * M = M * autPermMatrix φ.toEquiv} := by rfl

/-- Membership characterization of `graphCentralizerAlgebra G`. -/
@[simp] theorem mem_graphCentralizerAlgebra_iff {G : SimpleGraph V} {M : Matrix V V ℂ} :
    M ∈ graphCentralizerAlgebra G ↔
      ∀ φ : G ≃g G, autPermMatrix φ.toEquiv * M = M * autPermMatrix φ.toEquiv := by rfl

/-- Entrywise invariance characterization of `graphCentralizerAlgebra G`. -/
theorem mem_graphCentralizerAlgebra_iff_entry_eq {G : SimpleGraph V} {M : Matrix V V ℂ} :
    M ∈ graphCentralizerAlgebra G ↔ ∀ φ : G ≃g G, ∀ u v : V, M (φ u) (φ v) = M u v :=
  forall_congr' fun _ ↦ autPermMatrix_mul_eq_mul_autPermMatrix_iff

/-- `graphCentralizerAlgebra G` coincides with `permCentralizerAlgebra (autPermSubgroup G)`. -/
theorem graphCentralizerAlgebra_eq_permCentralizerAlgebra (G : SimpleGraph V) :
    graphCentralizerAlgebra G = permCentralizerAlgebra (autPermSubgroup G) := by
  ext M; simp only [mem_graphCentralizerAlgebra_iff, mem_permCentralizerAlgebra_iff,
    mem_autPermSubgroup_iff]
  exact ⟨fun h g ⟨φ, hφ⟩ ↦ hφ ▸ h φ, fun h φ ↦ h φ.toEquiv ⟨φ, rfl⟩⟩

/-- `allOnes V ℂ` lies in `graphCentralizerAlgebra G`. -/
theorem allOnes_mem_graphCentralizerAlgebra (G : SimpleGraph V) :
    allOnes V ℂ ∈ graphCentralizerAlgebra G :=
  mem_graphCentralizerAlgebra_iff_entry_eq.mpr fun _ _ _ ↦ rfl

/-- The adjacency matrix `G.adjMatrix ℂ` lies in `graphCentralizerAlgebra G`. -/
theorem adjMatrix_mem_graphCentralizerAlgebra (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℂ ∈ graphCentralizerAlgebra G :=
  mem_graphCentralizerAlgebra_iff_entry_eq.mpr fun φ u v ↦ by
    simp [SimpleGraph.adjMatrix_apply, φ.map_adj_iff]

end CentralizerAlgebra

section Orbitals
variable {V : Type*}

/-- Predicate expressing that an orbital `ω : Orbital (G ≃g G) V` is diagonal. -/
def IsDiagOrbital (G : SimpleGraph V) (ω : Orbital (G ≃g G) V) : Prop :=
  ∀ x y : V, orbitalAdjMatrix (G ≃g G) V ω x y = 1 → x = y

/-- Definitional unfolding of `IsDiagOrbital`. -/
theorem isDiagOrbital_def (G : SimpleGraph V) (ω : Orbital (G ≃g G) V) :
    IsDiagOrbital G ω ↔ ∀ x y : V, orbitalAdjMatrix (G ≃g G) V ω x y = 1 → x = y := by rfl

/-- Characterization of `IsDiagOrbital`. -/
@[simp] theorem isDiagOrbital_iff {G : SimpleGraph V} {ω : Orbital (G ≃g G) V} :
    IsDiagOrbital G ω ↔ ∀ x y : V, orbitalAdjMatrix (G ≃g G) V ω x y = 1 → x = y := by rfl

private lemma orbitalAdjMatrix_eq_one_iff {G : SimpleGraph V} {ω : Orbital (G ≃g G) V} {x y : V} :
    orbitalAdjMatrix (G ≃g G) V ω x y = 1 ↔
      Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y) = ω := by
  rw [orbitalAdjMatrix_def, relAdjMatrix_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit.mp h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one,
      fun heq ↦ absurd (MulAction.orbitRel.Quotient.mem_orbit.mpr heq) h⟩

/-- Every orbital matrix of `G ≃g G` has all its `1`-entries on the diagonal or all off the
diagonal. -/
theorem orbitalAdjMatrix_diag_or_offdiag (G : SimpleGraph V) (ω : Orbital (G ≃g G) V) :
    (∀ x y : V, orbitalAdjMatrix (G ≃g G) V ω x y = 1 → x = y) ∨
      (∀ x y : V, orbitalAdjMatrix (G ≃g G) V ω x y = 1 → x ≠ y) := by
  rcases eq_or_ne ω.out.1 ω.out.2 with hdiag | hoff
  · left; intro x y hxy
    obtain ⟨φ, hφ⟩ := Quotient.exact
      ((orbitalAdjMatrix_eq_one_iff.mp hxy).trans (Quotient.out_eq ω).symm)
    exact (congrArg Prod.fst hφ : φ ω.out.1 = x).symm.trans
      ((congrArg φ hdiag).trans (congrArg Prod.snd hφ : φ ω.out.2 = y))
  · right; intro x y hxy heq
    obtain ⟨φ, hφ⟩ := Quotient.exact
      ((orbitalAdjMatrix_eq_one_iff.mp hxy).trans (Quotient.out_eq ω).symm)
    exact hoff (φ.injective ((congrArg Prod.fst hφ : φ ω.out.1 = x).trans
      (heq.trans (congrArg Prod.snd hφ : φ ω.out.2 = y).symm)))

/-- An orbital is diagonal if and only if its matrix has at least one `1` on the diagonal. -/
theorem isDiagOrbital_iff_exists_diag (G : SimpleGraph V) (ω : Orbital (G ≃g G) V) :
    IsDiagOrbital G ω ↔ ∃ x : V, orbitalAdjMatrix (G ≃g G) V ω x x = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦
    (orbitalAdjMatrix_diag_or_offdiag G ω).resolve_right fun hoff ↦ hoff x x hx rfl⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
  have h1 : orbitalAdjMatrix (G ≃g G) V ω x y = 1 := by
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
  rcases h x y h1 with rfl; exact ⟨x, h1⟩

private lemma orbitalAdjMatrix_ne_zero (G : SimpleGraph V) (ω : Orbital (G ≃g G) V) :
    orbitalAdjMatrix (G ≃g G) V ω ≠ 0 := fun h0 ↦ by
  obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
  have h1 : orbitalAdjMatrix (G ≃g G) V ω x y = 1 := by
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
  exact one_ne_zero (h1.symm.trans (congr_fun (congr_fun h0 x) y))

/-- Distinct orbitals of `G ≃g G` produce distinct orbital adjacency matrices. -/
theorem orbitalAdjMatrix_injective (G : SimpleGraph V) :
    Function.Injective (orbitalAdjMatrix (G ≃g G) V) := fun ω₁ ω₂ heq ↦ by
  obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω₁
  have h1 : orbitalAdjMatrix (G ≃g G) V ω₁ x y = 1 := by
    rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_mem hxy
  exact (MulAction.orbitRel.Quotient.mem_orbit.mp hxy).symm.trans
    (orbitalAdjMatrix_eq_one_iff.mp ((congr_fun (congr_fun heq x) y).symm.trans h1))

/-- The orbital adjacency matrices of `G ≃g G` sum to `allOnes V ℂ`. -/
theorem sum_orbitalAdjMatrix_eq_allOnes (G : SimpleGraph V) [Fintype (Orbital (G ≃g G) V)] :
    ∑ ω : Orbital (G ≃g G) V, orbitalAdjMatrix (G ≃g G) V ω = allOnes V ℂ := by
  ext x y
  rw [Matrix.sum_apply, allOnes_apply,
    Finset.sum_eq_single (Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y))]
  · exact orbitalAdjMatrix_eq_one_iff.mpr rfl
  · intro ω _ hne; rw [orbitalAdjMatrix_def]
    exact relAdjMatrix_apply_of_notMem fun hm ↦
      hne (MulAction.orbitRel.Quotient.mem_orbit.mp hm).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

end Orbitals

section KRRT
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every orbital adjacency matrix `orbitalAdjMatrix (G ≃g G) V ω` belongs to
`graphCentralizerAlgebra G`. -/
theorem orbitalAdjMatrix_mem_graphCentralizerAlgebra (G : SimpleGraph V)
    (ω : Orbital (G ≃g G) V) :
    orbitalAdjMatrix (G ≃g G) V ω ∈ graphCentralizerAlgebra G := by
  rw [mem_graphCentralizerAlgebra_iff_entry_eq]; intro φ u v
  rw [orbitalAdjMatrix_def, relAdjMatrix_apply, relAdjMatrix_apply]
  have hiff : (φ u, φ v) ∈ MulAction.orbitRel.Quotient.orbit ω ↔
      (u, v) ∈ MulAction.orbitRel.Quotient.orbit ω := by
    simp only [MulAction.orbitRel.Quotient.mem_orbit]
    exact ⟨fun h ↦ (MulAction.orbitRel.Quotient.quotient_smul_eq (g := φ) (a := (u, v))).symm.trans
      h, fun h ↦ (MulAction.orbitRel.Quotient.quotient_smul_eq (g := φ) (a := (u, v))).trans h⟩
  by_cases huv : (u, v) ∈ MulAction.orbitRel.Quotient.orbit ω
  · simp [huv, hiff.mpr huv]
  · simp [huv, mt hiff.mp huv]

/-- **Klin–Rücker–Rücker–Tinhofer Theorem (`\cite{K:R:R:T}`, part 1)**: the graph centralizer
algebra `graphCentralizerAlgebra G` is a complex coherent subalgebra for every finite graph `G`. -/
theorem isComplexCoherentSubalgebra_graphCentralizerAlgebra (G : SimpleGraph V) :
    IsComplexCoherentSubalgebra (graphCentralizerAlgebra G) := by
  rw [graphCentralizerAlgebra_eq_permCentralizerAlgebra]
  exact isComplexCoherentSubalgebra_permCentralizerAlgebra _

private lemma span_orbitalAdjMatrix_eq_centralizer (G : SimpleGraph V) :
    Submodule.span ℂ (Set.range (orbitalAdjMatrix (G ≃g G) V)) =
      (graphCentralizerAlgebra G).toSubmodule := by
  classical
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  refine le_antisymm (Submodule.span_le.mpr fun M ⟨ω, hω⟩ ↦
    hω ▸ orbitalAdjMatrix_mem_graphCentralizerAlgebra G ω) fun M hM ↦ ?_
  rw [Subalgebra.mem_toSubmodule, mem_graphCentralizerAlgebra_iff_entry_eq] at hM
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ω ↦ M ω.out.1 ω.out.2, Matrix.ext fun x y ↦ ?_⟩
  let ω₀ := Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (x, y)
  rw [Matrix.sum_apply, Finset.sum_eq_single ω₀]
  · obtain ⟨φ, hφ⟩ := Quotient.exact (Quotient.out_eq ω₀).symm
    have h1 : orbitalAdjMatrix (G ≃g G) V ω₀ x y = 1 := orbitalAdjMatrix_eq_one_iff.mpr rfl
    have hx : φ ω₀.out.1 = x := congrArg Prod.fst hφ
    have hy : φ ω₀.out.2 = y := congrArg Prod.snd hφ
    rw [Matrix.smul_apply, smul_eq_mul, h1, mul_one, ← hx, ← hy, hM φ]
  · intro ω _ hne
    have h0 : orbitalAdjMatrix (G ≃g G) V ω x y = 0 := by
      rw [orbitalAdjMatrix_def]
      exact relAdjMatrix_apply_of_notMem fun hm ↦
        hne (MulAction.orbitRel.Quotient.mem_orbit.mp hm).symm
    simp [h0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Klin–Rücker–Rücker–Tinhofer Theorem (`\cite{K:R:R:T}`, part 2)**: for any finite graph `G`
(not necessarily vertex-transitive), the standard `(0, 1)`-matrix basis of the coherent algebra
`graphCentralizerAlgebra G` consists precisely of the orbital adjacency matrices of `G ≃g G`. -/
theorem coherentStdBasis_graphCentralizerAlgebra (G : SimpleGraph V)
    [Fintype (Orbital (G ≃g G) V)] {W : CoherentAlgebra V}
    (hW : W.toSubalgebra = graphCentralizerAlgebra G) :
    coherentStdBasis W = Finset.univ.image (orbitalAdjMatrix (G ≃g G) V) := by
  classical
  let S : Finset (Matrix V V ℂ) := Finset.univ.image (orbitalAdjMatrix (G ≃g G) V)
  have hS_zo : ∀ M ∈ S, IsZeroOneMatrix M := fun M hM ↦ by
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hM
    rw [orbitalAdjMatrix_def]; exact isZeroOneMatrix_relAdjMatrix _
  have hS_ne : ∀ M ∈ S, M ≠ 0 := fun M hM ↦ by
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hM; exact orbitalAdjMatrix_ne_zero G ω
  have hS_li : LinearIndependent ℂ (fun M : S ↦ (M : Matrix V V ℂ)) := by
    refine linearIndependent_of_sum_allOnes (fun M ↦ hS_zo M.1 M.2) (fun M ↦ hS_ne M.1 M.2) ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach S fun x ↦ x,
      Finset.sum_image (fun ω₁ _ ω₂ _ h ↦ orbitalAdjMatrix_injective G h),
      sum_orbitalAdjMatrix_eq_allOnes G]
  have hS_span : Submodule.span ℂ (S : Set (Matrix V V ℂ)) = W.toSubmodule := by
    have hcoe : (S : Set (Matrix V V ℂ)) = Set.range (orbitalAdjMatrix (G ≃g G) V) := by
      ext M; simp [S]
    rw [hcoe, span_orbitalAdjMatrix_eq_centralizer, CoherentAlgebra.toSubmodule_def, hW]
  have hS_disj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → AreHadamardDisjoint M N := by
    rintro M hM N hN hne
    obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp hM; obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.mp hN
    rw [areHadamardDisjoint_iff]; ext x y; rw [Matrix.hadamard_apply, Matrix.zero_apply]
    by_cases h1 : orbitalAdjMatrix (G ≃g G) V ω₁ x y = 1
    · have hnot : (x, y) ∉ MulAction.orbitRel.Quotient.orbit ω₂ := fun h2 ↦
        hne (congrArg _ ((orbitalAdjMatrix_eq_one_iff.mp h1).symm.trans
          (MulAction.orbitRel.Quotient.mem_orbit.mp h2)))
      have h0 : orbitalAdjMatrix (G ≃g G) V ω₂ x y = 0 := by
        rw [orbitalAdjMatrix_def]; exact relAdjMatrix_apply_of_notMem hnot
      simp [h0]
    · simp [(hS_zo _ hM x y).resolve_right h1]
  exact ((thm_unique_stdBasis W S).mp ⟨hS_li, hS_span, hS_zo, hS_disj⟩).symm

/-- Membership characterization of `coherentStdBasis W` when
`W.toSubalgebra = graphCentralizerAlgebra G`. -/
theorem mem_coherentStdBasis_graphCentralizerAlgebra_iff (G : SimpleGraph V)
    {W : CoherentAlgebra V} (hW : W.toSubalgebra = graphCentralizerAlgebra G)
    {M : Matrix V V ℂ} :
    M ∈ coherentStdBasis W ↔ ∃ ω : Orbital (G ≃g G) V, orbitalAdjMatrix (G ≃g G) V ω = M := by
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  rw [coherentStdBasis_graphCentralizerAlgebra G hW]; simp

/-- The complex dimension of `graphCentralizerAlgebra G` equals the permutation rank of `G ≃g G`
on `V` (the number of orbitals). -/
theorem finrank_graphCentralizerAlgebra_eq_permRank (G : SimpleGraph V) :
    Module.finrank ℂ (graphCentralizerAlgebra G) = permRank (G ≃g G) V := by
  classical
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp
    (isComplexCoherentSubalgebra_graphCentralizerAlgebra G)
  rw [← hW, CoherentAlgebra.toSubalgebra, ← Subalgebra.finrank_toSubmodule]
  change Module.finrank ℂ W.toSubmodule = _
  rw [← card_coherentStdBasis_eq_finrank, coherentStdBasis_graphCentralizerAlgebra G hW,
    Finset.card_image_of_injective _ (orbitalAdjMatrix_injective G), Finset.card_univ,
    permRank_def, Nat.card_eq_fintype_card]

private def isoComplEquiv (G : SimpleGraph V) : (G ≃g G) ≃ (Gᶜ ≃g Gᶜ) where
  toFun φ := ⟨φ.toEquiv, by simp [SimpleGraph.compl_adj, φ.injective.ne_iff, φ.map_adj_iff]⟩
  invFun ψ := ⟨ψ.toEquiv, fun {u v} ↦ by
    have h := ψ.map_rel_iff (a := u) (b := v)
    simp only [SimpleGraph.compl_adj, ψ.injective.ne_iff] at h
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_eq, not_false_eq_true, true_and] at h
      simp [not_iff_not.mp h]⟩
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl

/-- `graphCentralizerAlgebra Gᶜ = graphCentralizerAlgebra G`. -/
theorem graphCentralizerAlgebra_compl (G : SimpleGraph V) :
    graphCentralizerAlgebra Gᶜ = graphCentralizerAlgebra G := by
  ext M; simp only [mem_graphCentralizerAlgebra_iff]
  exact ⟨fun h φ ↦ h (isoComplEquiv G φ), fun h ψ ↦ h ((isoComplEquiv G).symm ψ)⟩

/-- The coherent closure of `G.adjMatrix ℂ` is contained in `graphCentralizerAlgebra G`. -/
theorem graphCoherentClosure_le_graphCentralizerAlgebra (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphCoherentClosure G).toSubalgebra ≤ graphCentralizerAlgebra G := by
  obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp
    (isComplexCoherentSubalgebra_graphCentralizerAlgebra G)
  have hle : graphCoherentClosure G ≤ W := by
    rw [graphCoherentClosure_def, matCoherentClosure_le_iff, ← CoherentAlgebra.mem_toSubalgebra, hW]
    exact adjMatrix_mem_graphCentralizerAlgebra G
  intro M hM; rw [← hW]; exact hle hM

/-- The inclusion chain `𝒜(G) ≤ L(G) ≤ CC(G) ≤ V(G)`. -/
theorem adjacencyAlgebra_le_patternSubspace_le_coherentClosure_le_centralizer (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjacencyAlgebra ℂ).toSubmodule ≤ graphPatternSubspace G ∧
      graphPatternSubspace G ≤ (graphCoherentClosure G).toSubmodule ∧
      (graphCoherentClosure G).toSubalgebra ≤ graphCentralizerAlgebra G :=
  ⟨by rw [adjacencyAlgebra_eq_matPolyAlgebra, graphPatternSubspace_def]
      exact matPolyAlgebra_le_patternSubspace _,
    by rw [graphPatternSubspace_def, graphCoherentClosure_def]
       exact patternSubspace_le_matCoherentClosure _,
    graphCoherentClosure_le_graphCentralizerAlgebra G⟩

end KRRT

/-! ### Orbit Polynomial Graphs and Pattern-Graph Automorphisms -/

section PatternSimpleGraph
variable {V : Type*}

/-- The simple graph associated to any symmetric matrix `P` by dropping diagonal entries. -/
def patternSimpleGraph (P : Matrix V V ℂ) (hsym : P.IsSymm) : SimpleGraph V where
  Adj u v := u ≠ v ∧ P u v = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hsym.apply _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `patternSimpleGraph`. -/
theorem patternSimpleGraph_def (P : Matrix V V ℂ) (hsym : P.IsSymm) :
    patternSimpleGraph P hsym =
      ⟨fun u v ↦ u ≠ v ∧ P u v = 1,
        ⟨fun _ _ h ↦ ⟨h.1.symm, (hsym.apply _ _).trans h.2⟩⟩,
        ⟨fun _ h ↦ h.1 rfl⟩⟩ := by rfl

/-- Adjacency characterization of `patternSimpleGraph`. -/
@[simp] theorem patternSimpleGraph_adj (P : Matrix V V ℂ) (hsym : P.IsSymm) (u v : V) :
    (patternSimpleGraph P hsym).Adj u v ↔ u ≠ v ∧ P u v = 1 := by rfl

end PatternSimpleGraph

section OrbitPolynomial
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is *orbit polynomial* if every orbital adjacency matrix of `G ≃g G`
belongs to `G.adjacencyAlgebra ℂ`. -/
def IsOrbitPolynomial (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ω : Orbital (G ≃g G) V, orbitalAdjMatrix (G ≃g G) V ω ∈ G.adjacencyAlgebra ℂ

/-- Definitional unfolding of `IsOrbitPolynomial`. -/
theorem isOrbitPolynomial_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsOrbitPolynomial G ↔
      ∀ ω : Orbital (G ≃g G) V, orbitalAdjMatrix (G ≃g G) V ω ∈ G.adjacencyAlgebra ℂ := by rfl

/-- Characterization of `IsOrbitPolynomial`. -/
@[simp] theorem isOrbitPolynomial_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsOrbitPolynomial G ↔
      ∀ ω : Orbital (G ≃g G) V, orbitalAdjMatrix (G ≃g G) V ω ∈ G.adjacencyAlgebra ℂ := by rfl

/-- `G` is orbit polynomial iff `G.adjacencyAlgebra ℂ = graphCentralizerAlgebra G`. -/
theorem isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsOrbitPolynomial G ↔ G.adjacencyAlgebra ℂ = graphCentralizerAlgebra G := by
  let _ : Fintype (Orbital (G ≃g G) V) := Fintype.ofFinite _
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun heq ω ↦
    heq ▸ orbitalAdjMatrix_mem_graphCentralizerAlgebra G ω⟩
  · rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact adjMatrix_mem_graphCentralizerAlgebra G
  · intro M hM
    rw [← Subalgebra.mem_toSubmodule, ← span_orbitalAdjMatrix_eq_centralizer,
      Submodule.mem_span_range_iff_exists_fun] at hM
    obtain ⟨c, rfl⟩ := hM
    exact (G.adjacencyAlgebra ℂ).sum_mem fun ω _ ↦ (G.adjacencyAlgebra ℂ).smul_mem (h ω) (c ω)

/-- Every orbit polynomial graph is pattern polynomial. -/
theorem isPatternPolynomial_of_isOrbitPolynomial {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsOrbitPolynomial G) : IsPatternPolynomial G := by
  rw [lem_pp_iff_adjacencyAlgebra_eq_coherentClosure]
  have heq := (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mp h
  exact le_antisymm (by
    rw [adjacencyAlgebra_eq_matPolyAlgebra, graphCoherentClosure_def]
    exact matPolyAlgebra_le_matCoherentClosure _)
    ((graphCoherentClosure_le_graphCentralizerAlgebra G).trans heq.symm.le)

private lemma adjMatrix_compl_eq {U : Type*} [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    Gᶜ.adjMatrix ℂ = allOnes U ℂ - 1 - G.adjMatrix ℂ := by
  ext u v
  rw [Matrix.sub_apply, Matrix.sub_apply, allOnes_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne huv]; by_cases hadj : G.Adj u v
    · simp [hadj]
    · simp [hadj, show Gᶜ.Adj u v from ⟨huv, hadj⟩]

/-- If `G` is orbit polynomial and `Gᶜ` is connected, then `Gᶜ` is also orbit polynomial. -/
theorem isOrbitPolynomial_compl {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (h : IsOrbitPolynomial G) (hc : Gᶜ.Connected) : IsOrbitPolynomial Gᶜ := by
  have _ : Nonempty V := hc.nonempty
  have hAG := (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mp h
  have hJG : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    hAG ▸ allOnes_mem_graphCentralizerAlgebra G
  obtain ⟨_, k, hreg⟩ := (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mp hJG
  have hJc : allOnes V ℂ ∈ Gᶜ.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff Gᶜ).mpr ⟨hc, _, by convert hreg.compl⟩
  have hle₁ : Gᶜ.adjacencyAlgebra ℂ ≤ G.adjacencyAlgebra ℂ := by
    rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      adjMatrix_compl_eq]
    exact (G.adjacencyAlgebra ℂ).sub_mem ((G.adjacencyAlgebra ℂ).sub_mem hJG
      (G.adjacencyAlgebra ℂ).one_mem) (G.adjMatrix_mem_adjacencyAlgebra ℂ)
  have hle₂ : G.adjacencyAlgebra ℂ ≤ Gᶜ.adjacencyAlgebra ℂ := by
    rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      show G.adjMatrix ℂ = allOnes V ℂ - 1 - Gᶜ.adjMatrix ℂ by rw [adjMatrix_compl_eq]; abel]
    exact (Gᶜ.adjacencyAlgebra ℂ).sub_mem ((Gᶜ.adjacencyAlgebra ℂ).sub_mem hJc
      (Gᶜ.adjacencyAlgebra ℂ).one_mem) (Gᶜ.adjMatrix_mem_adjacencyAlgebra ℂ)
  rw [isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer, le_antisymm hle₁ hle₂, hAG,
    graphCentralizerAlgebra_compl]

private lemma isOrbitPolynomial_map {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
    (φ : H ≃g G) (hH : IsOrbitPolynomial H) : IsOrbitPolynomial G := by
  classical
  intro ω; refine Quotient.inductionOn ω fun ⟨a, b⟩ ↦ ?_
  let ω' : Orbital (H ≃g H) V := Quotient.mk _ (φ.symm a, φ.symm b)
  have hreidx : Matrix.reindex φ.toEquiv φ.toEquiv (orbitalAdjMatrix (H ≃g H) V ω') =
      orbitalAdjMatrix (G ≃g G) W (Quotient.mk _ (a, b)) := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, orbitalAdjMatrix_def, orbitalAdjMatrix_def,
      relAdjMatrix_apply, relAdjMatrix_apply]
    have hiff : (φ.symm x, φ.symm y) ∈ MulAction.orbitRel.Quotient.orbit ω' ↔
        (x, y) ∈ MulAction.orbitRel.Quotient.orbit
          (Quotient.mk (MulAction.orbitRel (G ≃g G) (W × W)) (a, b)) := by
      simp only [MulAction.orbitRel.Quotient.mem_orbit, ω']
      refine ⟨fun h ↦ Quotient.sound ?_, fun h ↦ Quotient.sound ?_⟩
      · obtain ⟨ψ, hψ⟩ := Quotient.exact h
        exact ⟨(φ.comp ψ).comp φ.symm, Prod.ext
          (by have h1 : ψ (φ.symm a) = φ.symm x := congrArg Prod.fst hψ; simp [h1])
          (by have h2 : ψ (φ.symm b) = φ.symm y := congrArg Prod.snd hψ; simp [h2])⟩
      · obtain ⟨σ, hσ⟩ := Quotient.exact h
        exact ⟨(φ.symm.comp σ).comp φ, Prod.ext
          (by have h1 : σ a = x := congrArg Prod.fst hσ; simp [h1])
          (by have h2 : σ b = y := congrArg Prod.snd hσ; simp [h2])⟩
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.mp h1) h2 |
      exact absurd (hiff.mpr h2) h1
  have hmem := hH ω'
  have hcoe : (φ.adjacencyAlgebraAlgEquiv ℂ ⟨_, hmem⟩ : Matrix W W ℂ) =
      orbitalAdjMatrix (G ≃g G) W (Quotient.mk _ (a, b)) := hreidx
  exact hcoe ▸ (φ.adjacencyAlgebraAlgEquiv ℂ ⟨_, hmem⟩).2

/-- Graph isomorphisms preserve the `IsOrbitPolynomial` property. -/
theorem Iso.isOrbitPolynomial_iff {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} [DecidableRel H.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]
    (φ : H ≃g G) : IsOrbitPolynomial H ↔ IsOrbitPolynomial G :=
  ⟨isOrbitPolynomial_map φ, isOrbitPolynomial_map φ.symm⟩

/-- Every pattern matrix of `G` is symmetric. -/
theorem isSymm_of_mem_graphPatternMatrices {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Matrix V V ℂ} (hP : P ∈ graphPatternMatrices G) : P.IsSymm := by
  rw [graphPatternMatrices_def] at hP
  have hPsub : P ∈ patternSubspace (G.adjMatrix ℂ) := by
    rw [patternSubspace_def]; exact Submodule.subset_span hP
  ext u v; rw [Matrix.transpose_apply]
  exact mem_patternSubspace_iff_entry_eq.mp hPsub v u u v
    (paramPolyMatrix_eq_iff.mpr fun k ↦ (G.isSymm_adjMatrix.pow k).apply u v)

/-- Every pattern matrix of `G` belongs to `graphCentralizerAlgebra G`. -/
theorem mem_graphCentralizerAlgebra_of_mem_graphPatternMatrices {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Matrix V V ℂ} (hP : P ∈ graphPatternMatrices G) :
    P ∈ graphCentralizerAlgebra G := by
  have hchain := adjacencyAlgebra_le_patternSubspace_le_coherentClosure_le_centralizer G
  rw [graphPatternMatrices_def] at hP
  exact hchain.2.2 (hchain.2.1 (by
    rw [graphPatternSubspace_def, patternSubspace_def]
    exact Submodule.subset_span hP))

/-- Canonical group homomorphism `Aut(G) →* Aut(patternSimpleGraph P)` for any pattern matrix `P`
of `G`. -/
def autPatternSimpleGraphHom {G : SimpleGraph V} [DecidableRel G.Adj] {P : Matrix V V ℂ}
    (hP : P ∈ graphPatternMatrices G) :
    (G ≃g G) →*
      (patternSimpleGraph P (isSymm_of_mem_graphPatternMatrices hP) ≃g
        patternSimpleGraph P (isSymm_of_mem_graphPatternMatrices hP)) where
  toFun φ := ⟨φ.toEquiv, fun {u v} ↦ by
    have hinv := mem_graphCentralizerAlgebra_iff_entry_eq.mp
      (mem_graphCentralizerAlgebra_of_mem_graphPatternMatrices hP) φ u v
    simp [φ.injective.ne_iff, hinv]⟩
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- `autPatternSimpleGraphHom hP` is injective. -/
theorem injective_autPatternSimpleGraphHom {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Matrix V V ℂ} (hP : P ∈ graphPatternMatrices G) :
    Function.Injective (autPatternSimpleGraphHom hP) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- Canonical group homomorphism `Aut(G) →* Aut(patternGraph P)` for any zero-diagonal pattern
matrix `P` of `G`. -/
def autPatternGraphHom {G : SimpleGraph V} [DecidableRel G.Adj] {P : Matrix V V ℂ}
    (hP : P ∈ graphPatternMatrices G) (hdiag : ∀ v, P v v = 0) :
    (G ≃g G) →*
      (patternGraph P (isSymm_of_mem_graphPatternMatrices hP) hdiag ≃g
        patternGraph P (isSymm_of_mem_graphPatternMatrices hP) hdiag) where
  toFun φ := ⟨φ.toEquiv, fun {u v} ↦ by
    have hinv := mem_graphCentralizerAlgebra_iff_entry_eq.mp
      (mem_graphCentralizerAlgebra_of_mem_graphPatternMatrices hP) φ u v
    simp [patternGraph_adj, hinv]⟩
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- `autPatternGraphHom hP hdiag` is injective. -/
theorem injective_autPatternGraphHom {G : SimpleGraph V} [DecidableRel G.Adj] {P : Matrix V V ℂ}
    (hP : P ∈ graphPatternMatrices G) (hdiag : ∀ v, P v v = 0) :
    Function.Injective (autPatternGraphHom hP hdiag) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- For every pattern matrix `P` of an arbitrary graph `G`, `Aut(G) ≤ Aut(patternSimpleGraph P)`.
-/
theorem aut_le_patternSimpleGraph_aut {G : SimpleGraph V} [DecidableRel G.Adj] {P : Matrix V V ℂ}
    (hP : P ∈ graphPatternMatrices G) :
    autPermSubgroup G ≤
      autPermSubgroup (patternSimpleGraph P (isSymm_of_mem_graphPatternMatrices hP)) := by
  rintro g ⟨φ, rfl⟩; exact ⟨autPatternSimpleGraphHom hP φ, rfl⟩

/-- For every zero-diagonal pattern matrix `P` of an arbitrary graph `G`,
`Aut(G) ≤ Aut(patternGraph P)`. -/
theorem aut_le_patternGraph_aut {G : SimpleGraph V} [DecidableRel G.Adj] {P : Matrix V V ℂ}
    (hP : P ∈ graphPatternMatrices G) (hdiag : ∀ v, P v v = 0) :
    autPermSubgroup G ≤
      autPermSubgroup (patternGraph P (isSymm_of_mem_graphPatternMatrices hP) hdiag) := by
  rintro g ⟨φ, rfl⟩; exact ⟨autPatternGraphHom hP hdiag φ, rfl⟩

end OrbitPolynomial

/-! ### Beezer's Prime-Order Theorem and Prime-Order Commutativity -/

section PrimeOrder
open Complex

private lemma exists_circulant_iso_of_isVertexTransitive_prime
    {V : Type*} [Fintype V] [hp : Fact (Fintype.card V).Prime]
    (G : SimpleGraph V) (hvt : G.IsVertexTransitive) :
    ∃ (S : Set (ZMod (Fintype.card V))),
      Nonempty (SimpleGraph.circulantGraph S ≃g G) := by
  classical
  let p := Fintype.card V
  let _ : Finite (G ≃g G) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (G ≃g G) := Fintype.ofFinite _
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hp.out.pos
  have horb : Fintype.card (MulAction.orbit (G ≃g G) v₀) = p := by
    have huniv : MulAction.orbit (G ≃g G) v₀ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun v ↦ hvt v₀ v
    rw [huniv, Fintype.card_setUniv]
  have hdvd : p ∣ Fintype.card (G ≃g G) := by
    rw [← MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G ≃g G) v₀, horb]
    exact dvd_mul_right p _
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let H := Subgroup.zpowers g
  have hH_card : Fintype.card H = p := by rw [Fintype.card_zpowers, hg_ord]
  have htrans_g : MulAction.orbit H v₀ = Set.univ := by
    by_cases hex : ∃ u : V, Fintype.card (MulAction.orbit H u) = p
    · obtain ⟨u, hu⟩ := hex
      have hfin := Set.toFinite (MulAction.orbit H u)
      have hu_univ : MulAction.orbit H u = Set.univ := hfin.toFinset_eq_univ.mp
        (Finset.eq_univ_of_card _ (by rw [Set.Finite.card_toFinset]; exact hu))
      exact (MulAction.orbit_eq_iff.mpr (hu_univ ▸ Set.mem_univ v₀)).trans hu_univ
    · exfalso
      have hfix : ∀ u : V, g u = u := fun u ↦ by
        have hdvd_u : Fintype.card (MulAction.orbit H u) ∣ p := by
          rw [← hH_card, ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group H u]
          exact dvd_mul_right _ _
        rcases hp.out.eq_one_or_self_of_dvd _ hdvd_u with h1 | hp_u
        · let _ : Subsingleton (MulAction.orbit H u) :=
            Fintype.card_le_one_iff_subsingleton.mp h1.le
          exact congrArg Subtype.val (Subsingleton.elim
            (⟨g • u, ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩⟩ : MulAction.orbit H u)
            ⟨u, MulAction.mem_orbit_self u⟩)
        · exact absurd hp_u fun h ↦ hex ⟨u, h⟩
      rw [show g = 1 from RelIso.ext hfix, orderOf_one] at hg_ord
      exact hp.out.ne_one hg_ord.symm
  let eFun (k : ZMod p) : V := (g ^ k.val) v₀
  have heFun_add : ∀ k₁ k₂ : ZMod p, eFun (k₁ + k₂) = (g ^ k₁.val) (eFun k₂) := fun k₁ k₂ ↦ by
    have hmod : g ^ ((k₁.val + k₂.val) % p) = g ^ ((k₁.val + k₂.val) % orderOf g) :=
      congrArg (fun n ↦ g ^ ((k₁.val + k₂.val) % n)) hg_ord.symm
    have hpow : g ^ (k₁ + k₂).val = g ^ (k₁.val + k₂.val) := by
      rw [ZMod.val_add, hmod, pow_mod_orderOf]
    simp only [eFun, hpow, pow_add, RelIso.mul_apply]
  have heFun_surj : Function.Surjective eFun := fun v ↦ by
    obtain ⟨⟨_, hh⟩, rfl⟩ := (htrans_g ▸ Set.mem_univ v : v ∈ MulAction.orbit H v₀)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    refine ⟨(m : ZMod p), ?_⟩
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    have h1 : g ^ (m - ((m : ZMod p).val : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp
      (by rw [hg_ord, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp)
    have hz : g ^ m = g ^ (m : ZMod p).val := by
      rw [← zpow_natCast]; exact mul_inv_eq_one.mp (by rw [← zpow_sub]; exact h1)
    exact congrArg (fun φ : G ≃g G ↦ φ v₀) hz.symm
  let e : ZMod p ≃ V := Equiv.ofBijective eFun
    ((Fintype.bijective_iff_surjective_and_card eFun).mpr ⟨heFun_surj, ZMod.card p⟩)
  let G' : SimpleGraph (ZMod p) := G.comap e
  let S : Set (ZMod p) := {s : ZMod p | G'.Adj 0 s}
  have hG'_trans : ∀ x y d : ZMod p, G'.Adj (x + d) (y + d) ↔ G'.Adj x y := fun x y d ↦ by
    simp only [G', SimpleGraph.comap_adj, e, Equiv.ofBijective_apply]
    rw [add_comm x d, add_comm y d, heFun_add d x, heFun_add d y]
    exact (g ^ d.val).map_adj_iff
  have hG'_eq : G' = SimpleGraph.circulantGraph S := by
    ext x y; rw [SimpleGraph.circulantGraph_adj]; constructor
    · intro hxy; refine ⟨G'.ne_of_adj hxy, Or.inr ?_⟩
      change G'.Adj 0 (y - x)
      exact (hG'_trans 0 (y - x) x).mp (by simpa [zero_add, sub_add_cancel] using hxy)
    · rintro ⟨_, hxy | hyx⟩
      · exact (show G'.Adj y x by
          simpa [zero_add, sub_add_cancel] using (hG'_trans 0 (x - y) y).mpr hxy).symm
      · simpa [zero_add, sub_add_cancel] using (hG'_trans 0 (y - x) x).mpr hyx
  exact ⟨S, ⟨hG'_eq ▸ SimpleGraph.Iso.comap e G⟩⟩

private lemma isOrbitPolynomial_circulant_of_connected_prime
    {p : ℕ} [hp : Fact p.Prime] {S₀ : Set (ZMod p)}
    (hconn : (SimpleGraph.circulantGraph S₀).Connected)
    [DecidableRel (SimpleGraph.circulantGraph S₀).Adj] :
    IsOrbitPolynomial (SimpleGraph.circulantGraph S₀) := by
  classical
  let G : SimpleGraph (ZMod p) := SimpleGraph.circulantGraph S₀
  let S : Finset (ZMod p) := Finset.univ.filter fun s ↦ G.Adj 0 s
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Nontrivial (ZMod p) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [ZMod.card]; exact hp.out.one_lt)
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : ZMod p)
    obtain ⟨w⟩ := hconn 0 v
    cases w with
    | nil => exact absurd rfl hv
    | cons hadj _ => exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have h0_nmem : (0 : ZMod p) ∉ S := fun h0 ↦ G.loopless.irrefl 0 (Finset.mem_filter.mp h0).2
  have hG_adj : ∀ x y : ZMod p, G.Adj x y ↔ y - x ∈ S := fun x y ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have htr : G.Adj (0 + x) ((y - x) + x) ↔ G.Adj 0 (y - x) :=
      SimpleGraph.circulantGraph_adj_translate
    simpa [zero_add, sub_add_cancel] using htr
  let transInv (M : Matrix (ZMod p) (ZMod p) ℂ) : Prop :=
    ∀ x y d : ZMod p, M (x + d) (y + d) = M x y
  let eigval (M : Matrix (ZMod p) (ZMod p) ℂ) (k : ZMod p) : ℂ :=
    ∑ t : ZMod p, M 0 t * ZMod.stdAddChar (k * t)
  have hmul_trans : ∀ M N : Matrix (ZMod p) (ZMod p) ℂ, transInv M → transInv N →
      transInv (M * N) ∧ ∀ k : ZMod p, eigval (M * N) k = eigval M k * eigval N k := by
    intro M N hM hN; refine ⟨fun x y d ↦ ?_, fun k ↦ ?_⟩
    · simp only [Matrix.mul_apply]
      refine (Equiv.sum_comp (Equiv.addRight d)
        (fun z ↦ M (x + d) z * N z (y + d))).symm.trans ?_
      exact Finset.sum_congr rfl fun z _ ↦ by
        change M (x + d) (z + d) * N (z + d) (y + d) = _
        rw [hM x z d, hN z y d]
    · have hN0 : ∀ z t : ZMod p, N z (z + t) = N 0 t := fun z t ↦ by
        simpa [zero_add, add_comm] using hN 0 t z
      calc eigval (M * N) k
          = ∑ z : ZMod p, ∑ t : ZMod p, (M 0 z * N z t) * ZMod.stdAddChar (k * t) := by
              simp only [eigval, Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
        _ = ∑ z : ZMod p, ∑ s : ZMod p,
              (M 0 z * N z (z + s)) * ZMod.stdAddChar (k * (z + s)) :=
              Finset.sum_congr rfl fun z _ ↦ (Equiv.sum_comp (Equiv.addLeft z) _).symm
        _ = ∑ z : ZMod p, (M 0 z * ZMod.stdAddChar (k * z)) *
              ∑ s : ZMod p, N 0 s * ZMod.stdAddChar (k * s) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hN0 z s, mul_add, AddChar.map_add_eq_mul]; ring
        _ = eigval M k * eigval N k := (Finset.sum_mul ..).symm
  have haeval_prop : ∀ M : Matrix (ZMod p) (ZMod p) ℂ, transInv M → ∀ P : ℂ[X],
      transInv (Polynomial.aeval M P) ∧
        ∀ k : ZMod p, eigval (Polynomial.aeval M P) k = P.eval (eigval M k) := by
    intro M hM P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      refine ⟨fun x y d ↦ by simp [map_add, ih₁.1 x y d, ih₂.1 x y d], fun k ↦ ?_⟩
      simp [map_add, eigval, add_mul, Finset.sum_add_distrib, ih₁.2 k, ih₂.2 k]
    | monomial n c =>
      have hpow : ∀ m : ℕ, transInv (M ^ m) ∧
          ∀ k : ZMod p, eigval (M ^ m) k = eigval M k ^ m := fun m ↦ by
        induction m with
        | zero => exact ⟨fun x y d ↦ by simp [Matrix.one_apply],
            fun k ↦ by simp [eigval, Matrix.one_apply]⟩
        | succ m ihm =>
          rw [pow_succ]; have hm := hmul_trans (M ^ m) M ihm.1 hM
          exact ⟨hm.1, fun k ↦ by rw [hm.2 k, ihm.2 k, pow_succ]⟩
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def]
      refine ⟨fun x y d ↦ by simp [(hpow n).1 x y d], fun k ↦ ?_⟩
      simp [eigval, mul_assoc, ← Finset.mul_sum, ← (hpow n).2 k]
  have heq_of_eigval : ∀ M N : Matrix (ZMod p) (ZMod p) ℂ, transInv M → transInv N →
      (∀ k : ZMod p, eigval M k = eigval N k) → M = N := fun M N hM hN hkv ↦ by
    have hdft : ZMod.dft (fun t ↦ M 0 t) = ZMod.dft (fun t ↦ N 0 t) := by
      ext k; simpa only [eigval, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, mul_comm]
        using hkv (-k)
    have hrow := ZMod.dft.injective hdft
    ext x y
    have hMx : M x y = M 0 (y - x) := by simpa [zero_add, sub_add_cancel] using hM 0 (y - x) x
    have hNx : N x y = N 0 (y - x) := by simpa [zero_add, sub_add_cancel] using hN 0 (y - x) x
    rw [hMx, hNx, congrFun hrow (y - x)]
  let A := G.adjMatrix ℂ
  have hA_trans : transInv A := fun x y d ↦ by
    simp only [A, SimpleGraph.adjMatrix_apply, G, SimpleGraph.circulantGraph_adj,
      add_sub_add_right_eq_sub, add_right_cancel_iff]
  have hA_eig : ∀ k : ZMod p, eigval A k = ∑ t ∈ S, ZMod.stdAddChar (k * t) := fun k ↦ by
    simp only [eigval, A, SimpleGraph.adjMatrix_apply, hG_adj, sub_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  let ζ : ℂ := ZMod.stdAddChar (1 : ZMod p)
  have hζ_prim : IsPrimitiveRoot ζ p := by
    have h1 : ζ = Complex.exp (2 * Real.pi * Complex.I / p) := by
      dsimp only [ζ]; rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by norm_cast, ZMod.stdAddChar_coe]
      push_cast; ring_nf
    exact h1 ▸ Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have hstd_pow : ∀ x : ZMod p, ZMod.stdAddChar x = ζ ^ x.val := fun x ↦ by
    have hx : x = x.val • (1 : ZMod p) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx, AddChar.map_nsmul_eq_pow]
  let gfin (k t : ZMod p) : Fin p := ⟨(k * t).val, ZMod.val_lt _⟩
  let mult (k : ZMod p) (i : Fin p) : ℤ := (S.filter fun t ↦ gfin k t = i).card
  have heig_fib : ∀ k : ZMod p,
      eigval A k = ∑ i : Fin p, ((mult k i : ℤ) : ℂ) * ζ ^ i.val := fun k ↦ by
    rw [hA_eig]
    calc ∑ t ∈ S, ZMod.stdAddChar (k * t)
        = ∑ t ∈ S, ζ ^ (gfin k t).val := Finset.sum_congr rfl fun t _ ↦ hstd_pow (k * t)
      _ = ∑ i ∈ (Finset.univ : Finset (Fin p)),
            ∑ t ∈ S.filter (fun t ↦ gfin k t = i), ζ ^ (gfin k t).val :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ i : Fin p, ((mult k i : ℤ) : ℂ) * ζ ^ i.val :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
              Finset.sum_const, nsmul_eq_mul, Int.cast_natCast]
  have hgfin_eq : ∀ k t : ZMod p, ∀ i : Fin p, gfin k t = i ↔ k * t = (i : ZMod p) := fun k t i ↦
    ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val (k * t), show (k * t).val = i.val from
        congrArg Fin.val h],
      fun h ↦ Fin.ext (by change (k * t).val = i.val; rw [h, ZMod.val_natCast_of_lt i.isLt])⟩
  have hA_eq_imp : ∀ k₁ k₂ : ZMod p, eigval A k₁ = eigval A k₂ →
      (k₁ = 0 ∧ k₂ = 0) ∨
        (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ Finset.image (k₁ * ·) S = Finset.image (k₂ * ·) S) := by
    have hmult_zero : ∀ {k : ZMod p}, k ≠ 0 → mult k 0 = 0 := fun {k} hk ↦ by
      simp only [mult, hgfin_eq, Fin.val_zero, Nat.cast_zero, mul_eq_zero, hk, false_or]
      simp [Finset.filter_eq_empty_iff.mpr fun t ht ↦ ne_of_mem_of_not_mem ht h0_nmem]
    have hconst_of_eq : ∀ k₁ k₂ : ZMod p, eigval A k₁ = eigval A k₂ →
        ∀ i j : Fin p, mult k₁ i - mult k₂ i = mult k₁ j - mult k₂ j := fun k₁ k₂ heq ↦ by
      have hdiff : ∑ i : Fin p, ((mult k₁ i - mult k₂ i : ℤ) : ℂ) * ζ ^ i.val = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [heig_fib k₁, heig_fib k₂, ← Finset.sum_sub_distrib] at hsub
        simpa only [mult, Int.cast_sub, sub_mul] using hsub
      exact (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp.out hζ_prim _).mp hdiff
    have hzero_ne : ∀ {k : ZMod p}, k ≠ 0 → eigval A 0 ≠ eigval A k := fun {k} hk heq ↦ by
      have hconst := hconst_of_eq 0 k heq
      obtain ⟨t₁, ht₁⟩ := hS_ne
      let j₀ : Fin p := gfin k t₁
      have hj₀_ne : j₀ ≠ 0 := fun h ↦
        (mul_eq_zero.mp (((hgfin_eq k t₁ 0).mp h).trans (by simp))).elim hk
          (ne_of_mem_of_not_mem ht₁ h0_nmem)
      have hm1_0 : mult 0 0 = S.card := by simp [mult, gfin]
      have hm1_j : mult 0 j₀ = 0 := by simp [mult, gfin, hj₀_ne.symm]
      have hm2_j : (1 : ℤ) ≤ mult k j₀ :=
        Int.ofNat_le.mpr (Finset.card_pos.mpr ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, rfl⟩⟩)
      have heqc := hconst 0 j₀
      rw [hm1_0, hmult_zero hk, hm1_j] at heqc
      have hnonneg : (0 : ℤ) ≤ S.card := Int.natCast_nonneg _
      omega
    intro k₁ k₂ heq
    by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0
    · exact Or.inl ⟨hk₁, hk₂⟩
    · exact absurd (hk₁ ▸ heq) (hzero_ne hk₂)
    · exact absurd (hk₂ ▸ heq.symm) (hzero_ne hk₁)
    · refine Or.inr ⟨hk₁, hk₂, ?_⟩
      have hconst := hconst_of_eq k₁ k₂ heq
      have hall : ∀ i : Fin p, mult k₁ i = mult k₂ i := fun i ↦ by
        have hc := hconst i 0; rw [hmult_zero hk₁, hmult_zero hk₂, sub_zero] at hc
        exact sub_eq_zero.mp hc
      have hmem_fib : ∀ a b : ZMod p,
          (∀ i : Fin p, mult a i = mult b i) →
          ∀ {t}, t ∈ S → ∃ t' ∈ S, b * t' = a * t := fun a b heqt {t} ht ↦ by
        have hc := heqt (gfin a t)
        simp only [mult, Int.ofNat_inj] at hc
        have hpos : 0 < (S.filter fun t' ↦ gfin b t' = gfin a t).card := by
          rw [← hc, Finset.card_pos]; exact ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
        obtain ⟨t', ht'⟩ := Finset.card_pos.mp hpos
        refine ⟨t', (Finset.mem_filter.mp ht').1, ?_⟩
        have hval := (hgfin_eq b t' (gfin a t)).mp (Finset.mem_filter.mp ht').2
        exact hval.trans ((hgfin_eq a t (gfin a t)).mp rfl).symm
      ext x; simp only [Finset.mem_image]; constructor
      · rintro ⟨t, ht, rfl⟩; obtain ⟨t', ht', heqt⟩ := hmem_fib k₁ k₂ hall ht; exact ⟨t', ht', heqt⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨t', ht', heqt⟩ := hmem_fib k₂ k₁ (fun i ↦ (hall i).symm) ht; exact ⟨t', ht', heqt⟩
  intro ω
  let O := orbitalAdjMatrix (G ≃g G) (ZMod p) ω
  have hO_cent := orbitalAdjMatrix_mem_graphCentralizerAlgebra G ω
  have hO_trans : transInv O := fun x y d ↦ by
    let τ : G ≃g G :=
      { toEquiv := Equiv.addRight d
        map_rel_iff' := SimpleGraph.circulantGraph_adj_translate }
    exact mem_graphCentralizerAlgebra_iff_entry_eq.mp hO_cent τ x y
  have hO_imp : ∀ k₁ k₂ : ZMod p, eigval A k₁ = eigval A k₂ → eigval O k₁ = eigval O k₂ := by
    intro k₁ k₂ heq
    rcases hA_eq_imp k₁ k₂ heq with ⟨rfl, rfl⟩ | ⟨hk₁, hk₂, himg⟩
    · rfl
    · let u : ZMod p := k₁ * k₂⁻¹
      have hu : u ≠ 0 := mul_ne_zero hk₁ (inv_ne_zero hk₂)
      have hmul_k₂ : ∀ s : ZMod p, k₂ * (u * s) = k₁ * s := fun s ↦ by
        calc k₂ * (u * s) = (k₂ * k₂⁻¹) * (k₁ * s) := by dsimp only [u]; ring
          _ = k₁ * s := by rw [mul_inv_cancel₀ hk₂, one_mul]
      have hu_inv : ∀ t : ZMod p, u * t ∈ S ↔ t ∈ S := fun t ↦ by
        have hmem_im : ∀ c : ZMod p, c ≠ 0 → ∀ a : ZMod p,
            a ∈ S ↔ c * a ∈ Finset.image (c * ·) S := fun c hc a ↦
          ⟨fun h ↦ Finset.mem_image.mpr ⟨a, h, rfl⟩,
            fun h ↦ let ⟨s, hs, hsq⟩ := Finset.mem_image.mp h
            (mul_left_cancel₀ hc hsq).symm ▸ hs⟩
        rw [hmem_im k₂ hk₂ (u * t), hmul_k₂ t, ← himg, ← hmem_im k₁ hk₁ t]
      let σ : G ≃g G :=
        { toEquiv := Equiv.mulLeft₀ u hu
          map_rel_iff' := fun {x y} ↦ by
            simp only [Equiv.mulLeft₀_apply, hG_adj, ← mul_sub, hu_inv] }
      have hOσ : ∀ s : ZMod p, O 0 (u * s) = O 0 s := fun s ↦ by
        simpa [σ] using mem_graphCentralizerAlgebra_iff_entry_eq.mp hO_cent σ 0 s
      symm; calc eigval O k₂
          = ∑ s : ZMod p, O 0 (u * s) * ZMod.stdAddChar (k₂ * (u * s)) :=
            (Equiv.sum_comp (Equiv.mulLeft₀ u hu)
              (fun t ↦ O 0 t * ZMod.stdAddChar (k₂ * t))).symm
        _ = ∑ s : ZMod p, O 0 s * ZMod.stdAddChar (k₁ * s) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hOσ s, hmul_k₂ s]
        _ = eigval O k₁ := rfl
  let imA : Finset ℂ := Finset.univ.image (eigval A)
  let r : ℂ → ℂ := fun lam ↦
    if h : ∃ k : ZMod p, eigval A k = lam then eigval O h.choose else 0
  let P : ℂ[X] := Lagrange.interpolate imA id r
  rw [G.mem_adjacencyAlgebra_iff_exists_polynomial]
  refine ⟨P, heq_of_eigval (Polynomial.aeval A P) O (haeval_prop A hA_trans P).1 hO_trans
    fun k ↦ ?_⟩
  rw [(haeval_prop A hA_trans P).2 k]
  have hk_mem : eigval A k ∈ imA := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [show eigval A k = id (eigval A k) from rfl,
    Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) hk_mem]
  dsimp only [r]
  split_ifs with hex
  · exact hO_imp hex.choose k hex.choose_spec
  · exact absurd ⟨k, rfl⟩ hex

/-- **Beezer's Prime-Order Theorem (`\cite{R:B1}`)**: every connected vertex-transitive graph of
prime order is orbit polynomial. -/
theorem isOrbitPolynomial_of_connected_isVertexTransitive_prime_card
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : (Fintype.card V).Prime) (hconn : G.Connected) (hvt : G.IsVertexTransitive) :
    IsOrbitPolynomial G := by
  classical
  let _ : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨S, ⟨φ⟩⟩ := exists_circulant_iso_of_isVertexTransitive_prime G hvt
  have hconn' : (SimpleGraph.circulantGraph S).Connected := φ.symm.connected_iff.mp hconn
  exact (Iso.isOrbitPolynomial_iff φ).mp (isOrbitPolynomial_circulant_of_connected_prime hconn')

/-- **Prime-Order Commutativity Lemma**: a connected graph of prime order is orbit polynomial if
and only if its centralizer algebra `graphCentralizerAlgebra G` is commutative. -/
theorem isOrbitPolynomial_iff_comm_of_connected_prime_card
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : (Fintype.card V).Prime) (hconn : G.Connected) :
    IsOrbitPolynomial G ↔
      ∀ M ∈ graphCentralizerAlgebra G, ∀ N ∈ graphCentralizerAlgebra G, M * N = N * M := by
  constructor
  · intro h M hM N hN
    rw [← (isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mp h] at hM hN
    exact SimpleGraph.mul_comm_of_mem_adjacencyAlgebra hM hN
  · intro hcomm
    have _ : Nonempty V := hconn.nonempty
    obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp
      (isComplexCoherentSubalgebra_graphCentralizerAlgebra G)
    have hcommW : ∀ A ∈ W, ∀ B ∈ W, A * B = B * A := fun A hA B hB ↦
      hcomm A (by rw [← hW]; exact hA) B (by rw [← hW]; exact hB)
    have h1 := one_mem_coherentStdBasis_of_comm W hcommW
    obtain ⟨ω, hω⟩ := (mem_coherentStdBasis_graphCentralizerAlgebra_iff G hW).mp h1
    have hvt : G.IsVertexTransitive := fun u v ↦ by
      have hu : orbitalAdjMatrix (G ≃g G) V ω u u = 1 := by rw [hω, Matrix.one_apply_eq]
      have hv : orbitalAdjMatrix (G ≃g G) V ω v v = 1 := by rw [hω, Matrix.one_apply_eq]
      obtain ⟨φ, hφ⟩ := Quotient.exact
        ((orbitalAdjMatrix_eq_one_iff.mp hv).trans (orbitalAdjMatrix_eq_one_iff.mp hu).symm)
      exact ⟨φ, congrArg Prod.fst hφ⟩
    exact isOrbitPolynomial_of_connected_isVertexTransitive_prime_card G hp hconn hvt

/-- Every connected graph of prime order whose centralizer algebra is commutative is pattern
polynomial. -/
theorem isPatternPolynomial_of_connected_prime_card_comm
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : (Fintype.card V).Prime) (hconn : G.Connected)
    (hcomm : ∀ M ∈ graphCentralizerAlgebra G, ∀ N ∈ graphCentralizerAlgebra G, M * N = N * M) :
    IsPatternPolynomial G :=
  isPatternPolynomial_of_isOrbitPolynomial
    ((isOrbitPolynomial_iff_comm_of_connected_prime_card G hp hconn).mpr hcomm)

end PrimeOrder

end Papers.arxiv_1106_4745
