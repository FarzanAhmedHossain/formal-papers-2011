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

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_1106_4745.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pattern Matrices, Graph Pattern Algebra, and Core Predicates (`arXiv:1106.4745`, §§2–3)

Formalizes Section 2 and the foundational graph-algebra definitions, Biggs's
all-ones characterization (Lemma 3.2), the pattern-polynomial equivalence (Lemma 3.5),
and shared graph-class predicates of A. Satyanarayana Reddy and Shashank K. Mehta,
*Pattern polynomial graphs* (`arXiv:1106.4745v1`), under standard Lean axioms. Walk-regularity
(`SimpleGraph.IsWalkRegular`) and distance-regularity (`SimpleGraph.IsDistanceRegularGraph`) use
the canonical upstream carriers directly.

## Main declarations

* `paramPolyMatrix`, `distinctParamPolys`, `patternMatrixOfPoly`, `patternMatrixFinset`,
  `patternSubspace`, `sec_one_matPolyAlgebra_eq_coherentClosure_iff`.
* `IsGenerouslyTransitive`, `patternGraph`, `graphDistMatrix`, `autPermMatrix`,
  `IsSuperRegular`, `graphPatternMatrices`, `graphPatternSubspace`, `graphCoherentClosure`,
  `lem_J_allOnes_mem_adjacencyAlgebra_iff`, `IsPatternPolynomial`,
  `lem_pp_iff_adjacencyAlgebra_eq_coherentClosure`, `IsDistancePolynomial`, `IsGraphPolynomialIn`.

## Source correspondence

* `main.tex` lines 166–295, 330–900 (Section 2,
  Theorem 2.2, Lemma 3.2, Lemma 3.5).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Section 2: Pattern Matrices, `L(A)`, and `ℂ[A] = CC(A) ↔ ℓ = r` -/

section PatternMatrices
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The parametrized multivariate matrix `B(y) = ∑_{k < ℓ} y_k A^k` (`main.tex:175–182`). -/
noncomputable def paramPolyMatrix (A : Matrix V V ℂ) :
    Matrix V V (MvPolynomial (Fin (matMinpolyDeg A)) ℂ) :=
  Matrix.of fun s t ↦
    ∑ k : Fin (matMinpolyDeg A), MvPolynomial.C ((A ^ (k : ℕ)) s t) * MvPolynomial.X k
/-- Definitional unfolding of `paramPolyMatrix`. -/
theorem paramPolyMatrix_def (A : Matrix V V ℂ) :
    paramPolyMatrix A = Matrix.of fun s t ↦
      ∑ k : Fin (matMinpolyDeg A), MvPolynomial.C ((A ^ (k : ℕ)) s t) * MvPolynomial.X k := by rfl
/-- Entrywise evaluation of `paramPolyMatrix`. -/
@[simp] theorem paramPolyMatrix_apply (A : Matrix V V ℂ) (s t : V) :
    paramPolyMatrix A s t =
      ∑ k : Fin (matMinpolyDeg A), MvPolynomial.C ((A ^ (k : ℕ)) s t) * MvPolynomial.X k := by rfl

/-- Two entries of `paramPolyMatrix A` agree iff all basis powers `A^k` (`k < ℓ`) agree there. -/
theorem paramPolyMatrix_eq_iff {A : Matrix V V ℂ} {s t s' t' : V} :
    paramPolyMatrix A s t = paramPolyMatrix A s' t' ↔
      ∀ k : Fin (matMinpolyDeg A), (A ^ (k : ℕ)) s t = (A ^ (k : ℕ)) s' t' := by
  refine ⟨fun h k ↦ ?_, fun h ↦ by
    rw [paramPolyMatrix_apply, paramPolyMatrix_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]⟩
  have hc := congrArg (MvPolynomial.lcoeff ℂ (Finsupp.single k 1)) h
  have eval_coeff : ∀ u v : V,
      MvPolynomial.lcoeff ℂ (Finsupp.single k 1) (paramPolyMatrix A u v) =
        (A ^ (k : ℕ)) u v := fun u v ↦ by
    rw [paramPolyMatrix_apply, map_sum, Finset.sum_eq_single k]
    · change (MvPolynomial.C ((A ^ (k : ℕ)) u v) * MvPolynomial.X k).coeff (Finsupp.single k 1) = _
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro j _ hjk
      have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun heq ↦
        hjk (Finsupp.single_left_injective one_ne_zero heq)
      change (MvPolynomial.C ((A ^ (j : ℕ)) u v) * MvPolynomial.X j).coeff (Finsupp.single k 1) = 0
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · simp
  rwa [eval_coeff, eval_coeff] at hc

/-- Two entries of `paramPolyMatrix A` agree iff all `M ∈ ℂ[A]` agree on `(s, t)` and `(s', t')`. -/
theorem paramPolyMatrix_eq_iff_forall_mem_matPolyAlgebra {A : Matrix V V ℂ} {s t s' t' : V} :
    paramPolyMatrix A s t = paramPolyMatrix A s' t' ↔
      ∀ M ∈ matPolyAlgebra A, M s t = M s' t' := by
  rw [paramPolyMatrix_eq_iff]
  refine ⟨fun h M hM ↦ ?_, fun h k ↦ h _ (pow_mem (self_mem_matPolyAlgebra A) k)⟩
  have hrepr : ∑ k : Fin (matMinpolyDeg A),
      (matPolyBasis A).repr ⟨M, hM⟩ k • A ^ (k : ℕ) = M := by
    have hsum := congrArg (matPolyAlgebra A).toSubmodule.subtype
      ((matPolyBasis A).sum_repr ⟨M, hM⟩)
    rw [map_sum] at hsum
    simpa only [Submodule.subtype_apply, SetLike.val_smul, coe_matPolyBasis_apply] using hsum
  rw [← hrepr]
  simp only [Matrix.sum_apply, Matrix.smul_apply, h]

/-- The finite set `{q_1(y), ..., q_r(y)}` of distinct polynomials in `paramPolyMatrix A`. -/
noncomputable def distinctParamPolys (A : Matrix V V ℂ) :
    Finset (MvPolynomial (Fin (matMinpolyDeg A)) ℂ) :=
  (Set.finite_range fun p : V × V ↦ paramPolyMatrix A p.1 p.2).toFinset
/-- Definitional unfolding of `distinctParamPolys`. -/
theorem distinctParamPolys_def (A : Matrix V V ℂ) :
    distinctParamPolys A =
      (Set.finite_range fun p : V × V ↦ paramPolyMatrix A p.1 p.2).toFinset := by rfl
/-- Membership characterization of `distinctParamPolys A`. -/
@[simp] theorem mem_distinctParamPolys_iff {A : Matrix V V ℂ}
    {q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ} :
    q ∈ distinctParamPolys A ↔ ∃ s t : V, paramPolyMatrix A s t = q := by
  simp only [distinctParamPolys_def, Set.Finite.mem_toFinset, Set.mem_range, Prod.exists]

/-- The pattern `(0, 1)`-matrix associated with `q` in `paramPolyMatrix A` (`main.tex:184–187`). -/
noncomputable def patternMatrixOfPoly (A : Matrix V V ℂ)
    (q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ) : Matrix V V ℂ :=
  relAdjMatrix ℂ {p : V × V | paramPolyMatrix A p.1 p.2 = q}
/-- Definitional unfolding of `patternMatrixOfPoly`. -/
theorem patternMatrixOfPoly_def (A : Matrix V V ℂ)
    (q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ) :
    patternMatrixOfPoly A q = relAdjMatrix ℂ {p : V × V | paramPolyMatrix A p.1 p.2 = q} := by rfl
/-- Entrywise formula for `patternMatrixOfPoly`. -/
@[simp] theorem patternMatrixOfPoly_apply (A : Matrix V V ℂ)
    (q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ) (s t : V) :
    patternMatrixOfPoly A q s t =
      @ite ℂ (paramPolyMatrix A s t = q) (Classical.propDecidable _) 1 0 := by
  rw [patternMatrixOfPoly_def, relAdjMatrix_apply]; rfl
/-- Characterization of `1`-entries of `patternMatrixOfPoly A q`. -/
theorem patternMatrixOfPoly_eq_one_iff {A : Matrix V V ℂ}
    {q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ} {s t : V} :
    patternMatrixOfPoly A q s t = 1 ↔ paramPolyMatrix A s t = q := by
  rw [patternMatrixOfPoly_apply]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun hq ↦ absurd hq h⟩
/-- Characterization of `0`-entries of `patternMatrixOfPoly A q`. -/
theorem patternMatrixOfPoly_eq_zero_iff {A : Matrix V V ℂ}
    {q : MvPolynomial (Fin (matMinpolyDeg A)) ℂ} {s t : V} :
    patternMatrixOfPoly A q s t = 0 ↔ paramPolyMatrix A s t ≠ q := by
  rw [patternMatrixOfPoly_apply]; split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 one_ne_zero, fun hne ↦ absurd h hne⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- The finite set `{P_1, ..., P_r}` of pattern matrices of `A` (`main.tex:184–188`). -/
noncomputable def patternMatrixFinset (A : Matrix V V ℂ) : Finset (Matrix V V ℂ) :=
  ((distinctParamPolys A : Set _).toFinite.image (patternMatrixOfPoly A)).toFinset
/-- Definitional unfolding of `patternMatrixFinset`. -/
theorem patternMatrixFinset_def (A : Matrix V V ℂ) :
    patternMatrixFinset A =
      ((distinctParamPolys A : Set _).toFinite.image (patternMatrixOfPoly A)).toFinset := by rfl
/-- Membership characterization of `patternMatrixFinset A`. -/
@[simp] theorem mem_patternMatrixFinset_iff {A P : Matrix V V ℂ} :
    P ∈ patternMatrixFinset A ↔ ∃ q ∈ distinctParamPolys A, patternMatrixOfPoly A q = P := by
  simp only [patternMatrixFinset_def, Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_coe]

private lemma injOn_patternMatrixOfPoly (A : Matrix V V ℂ) :
    Set.InjOn (patternMatrixOfPoly A) (distinctParamPolys A) := by
  intro q₁ hq₁ q₂ _ heq
  obtain ⟨s, t, rfl⟩ := mem_distinctParamPolys_iff.mp hq₁
  exact patternMatrixOfPoly_eq_one_iff.mp ((congr_fun (congr_fun heq s) t).symm.trans
    (patternMatrixOfPoly_eq_one_iff.mpr rfl))

private lemma image_distinctParamPolys_eq (A : Matrix V V ℂ)
    [DecidableEq (Matrix V V ℂ)] :
    (distinctParamPolys A).image (patternMatrixOfPoly A) = patternMatrixFinset A := by
  ext P; simp only [Finset.mem_image, mem_patternMatrixFinset_iff]

/-- The number `r` of pattern matrices equals `|distinctParamPolys A|`. -/
theorem card_patternMatrixFinset_eq (A : Matrix V V ℂ) :
    (patternMatrixFinset A).card = (distinctParamPolys A).card := by
  classical
  rw [← image_distinctParamPolys_eq, Finset.card_image_of_injOn (injOn_patternMatrixOfPoly A)]

/-- Every pattern matrix of `A` is a `(0, 1)`-matrix. -/
theorem isZeroOneMatrix_of_mem_patternMatrixFinset {A P : Matrix V V ℂ}
    (hP : P ∈ patternMatrixFinset A) : IsZeroOneMatrix P := by
  obtain ⟨q, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
  rw [patternMatrixOfPoly_def]; exact isZeroOneMatrix_relAdjMatrix _

/-- Every pattern matrix of `A` is nonzero. -/
theorem ne_zero_of_mem_patternMatrixFinset {A P : Matrix V V ℂ}
    (hP : P ∈ patternMatrixFinset A) : P ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
  obtain ⟨s, t, rfl⟩ := mem_distinctParamPolys_iff.mp hq
  exact fun h0 ↦ one_ne_zero ((patternMatrixOfPoly_eq_one_iff.mpr rfl).symm.trans
    (congr_fun (congr_fun h0 s) t))

/-- Distinct pattern matrices of `A` are Hadamard-disjoint (`main.tex:194`). -/
theorem areHadamardDisjoint_of_mem_patternMatrixFinset {A P Q : Matrix V V ℂ}
    (hP : P ∈ patternMatrixFinset A) (hQ : Q ∈ patternMatrixFinset A) (hne : P ≠ Q) :
    AreHadamardDisjoint P Q := by
  obtain ⟨q₁, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
  obtain ⟨q₂, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hQ
  rw [areHadamardDisjoint_iff]; ext s t
  rw [Matrix.hadamard_apply, Matrix.zero_apply, patternMatrixOfPoly_apply,
    patternMatrixOfPoly_apply]
  split_ifs with h1 h2
  · exact absurd (congrArg (patternMatrixOfPoly A) (h1.symm.trans h2)) hne
  · simp
  · simp
  · simp

/-- The pattern matrices of `A` sum to `allOnes V ℂ` (`main.tex:194`). -/
theorem sum_patternMatrixFinset_eq_allOnes (A : Matrix V V ℂ) :
    ∑ P ∈ patternMatrixFinset A, P = allOnes V ℂ := by
  classical
  rw [← image_distinctParamPolys_eq, Finset.sum_image (injOn_patternMatrixOfPoly A)]
  ext s t; rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (paramPolyMatrix A s t)]
  · exact patternMatrixOfPoly_eq_one_iff.mpr rfl
  · intro q _ hne; exact patternMatrixOfPoly_eq_zero_iff.mpr (Ne.symm hne)
  · intro h; exact absurd (mem_distinctParamPolys_iff.mpr ⟨s, t, rfl⟩) h

/-- The pattern matrices of `A` are `ℂ`-linearly independent. -/
theorem linearIndependent_patternMatrixFinset (A : Matrix V V ℂ) :
    LinearIndependent ℂ (fun P : patternMatrixFinset A ↦ (P : Matrix V V ℂ)) := by
  refine linearIndependent_of_sum_allOnes
    (fun P ↦ isZeroOneMatrix_of_mem_patternMatrixFinset P.2)
    (fun P ↦ ne_zero_of_mem_patternMatrixFinset P.2) ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach (patternMatrixFinset A) fun x ↦ x,
    sum_patternMatrixFinset_eq_allOnes]

/-- The pattern subspace `L(A) = span_ℂ(patternMatrixFinset A)` (`main.tex:188`). -/
noncomputable def patternSubspace (A : Matrix V V ℂ) : Submodule ℂ (Matrix V V ℂ) :=
  Submodule.span ℂ (patternMatrixFinset A : Set (Matrix V V ℂ))
/-- Definitional unfolding of `patternSubspace`. -/
theorem patternSubspace_def (A : Matrix V V ℂ) :
    patternSubspace A = Submodule.span ℂ (patternMatrixFinset A : Set (Matrix V V ℂ)) := by rfl

/-- Membership characterization of `patternSubspace A` via pattern-matrix linear combinations. -/
theorem mem_patternSubspace_iff {A M : Matrix V V ℂ} :
    M ∈ patternSubspace A ↔
      ∃ c : Matrix V V ℂ → ℂ, M = ∑ P ∈ patternMatrixFinset A, c P • P := by
  classical
  have hrng : Set.range (fun P : patternMatrixFinset A ↦ (P : Matrix V V ℂ)) =
      (patternMatrixFinset A : Set (Matrix V V ℂ)) := Subtype.range_val
  rw [patternSubspace_def, ← hrng, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun P ↦ if hP : P ∈ patternMatrixFinset A then c ⟨P, hP⟩ else 0, ?_⟩
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (patternMatrixFinset A) fun P ↦
      (if hP : P ∈ patternMatrixFinset A then c ⟨P, hP⟩ else 0) • P]
    exact Finset.sum_congr rfl fun P _ ↦ by simp [P.2]
  · rintro ⟨c, rfl⟩
    refine ⟨fun P ↦ c P.1, ?_⟩
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (patternMatrixFinset A) fun P ↦ c P • P]

/-- `M ∈ patternSubspace A` iff `M` is constant on fibers of `paramPolyMatrix A`. -/
theorem mem_patternSubspace_iff_entry_eq {A M : Matrix V V ℂ} :
    M ∈ patternSubspace A ↔
      ∀ s t s' t' : V, paramPolyMatrix A s t = paramPolyMatrix A s' t' → M s t = M s' t' := by
  classical
  rw [mem_patternSubspace_iff]
  constructor
  · rintro ⟨c, rfl⟩ s t s' t' heq
    have hP : ∀ P ∈ patternMatrixFinset A, P s t = P s' t' := fun P hP ↦ by
      obtain ⟨q, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
      by_cases hq : paramPolyMatrix A s' t' = q
      · rw [patternMatrixOfPoly_eq_one_iff.mpr (heq.trans hq),
          patternMatrixOfPoly_eq_one_iff.mpr hq]
      · rw [patternMatrixOfPoly_eq_zero_iff.mpr fun h ↦ hq (heq.symm.trans h),
          patternMatrixOfPoly_eq_zero_iff.mpr hq]
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun P hPm ↦ by rw [hP P hPm]
  · intro hfib
    have hex : ∀ P : Matrix V V ℂ, P ∈ patternMatrixFinset A → ∃ s t : V, P s t = 1 :=
      fun P hP ↦ exists_apply_eq_one_of_ne_zero (isZeroOneMatrix_of_mem_patternMatrixFinset hP)
        (ne_zero_of_mem_patternMatrixFinset hP)
    let coeff (P : Matrix V V ℂ) : ℂ :=
      if hP : P ∈ patternMatrixFinset A then
        M (hex P hP).choose (hex P hP).choose_spec.choose else 0
    refine ⟨coeff, Matrix.ext fun s t ↦ ?_⟩
    let P₀ := patternMatrixOfPoly A (paramPolyMatrix A s t)
    have hP₀ : P₀ ∈ patternMatrixFinset A := mem_patternMatrixFinset_iff.mpr
      ⟨_, mem_distinctParamPolys_iff.mpr ⟨s, t, rfl⟩, rfl⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single P₀]
    · have h1 : P₀ (hex P₀ hP₀).choose (hex P₀ hP₀).choose_spec.choose = 1 :=
        (hex P₀ hP₀).choose_spec.choose_spec
      have heq := (patternMatrixOfPoly_eq_one_iff.mp h1).symm
      have hp01 : P₀ s t = 1 := patternMatrixOfPoly_eq_one_iff.mpr rfl
      have hcoeff : coeff P₀ = M (hex P₀ hP₀).choose (hex P₀ hP₀).choose_spec.choose := by
        change (if hP : P₀ ∈ patternMatrixFinset A then
            M (hex P₀ hP).choose (hex P₀ hP).choose_spec.choose else 0) = _
        split_ifs
        rfl
      rw [Matrix.smul_apply, hcoeff, hp01, smul_eq_mul, mul_one, hfib _ _ _ _ heq]
    · intro P hP hne
      obtain ⟨q, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
      have hne_q : paramPolyMatrix A s t ≠ q := fun hq ↦
        hne (congrArg (patternMatrixOfPoly A) hq.symm)
      rw [Matrix.smul_apply, patternMatrixOfPoly_eq_zero_iff.mpr hne_q, smul_zero]
    · exact fun h ↦ absurd hP₀ h

/-- `dim_ℂ L(A)` equals the number `r` of pattern matrices of `A`. -/
theorem finrank_patternSubspace_eq_card (A : Matrix V V ℂ) :
    Module.finrank ℂ (patternSubspace A) = (patternMatrixFinset A).card := by
  have hrng : Set.range (fun P : patternMatrixFinset A ↦ (P : Matrix V V ℂ)) =
      (patternMatrixFinset A : Set (Matrix V V ℂ)) := Subtype.range_val
  rw [patternSubspace_def, ← hrng,
    Module.finrank_eq_card_basis (Module.Basis.span (linearIndependent_patternMatrixFinset A)),
    Fintype.card_coe]

/-- `ℂ[A] ⊆ L(A)` (`main.tex:199`). -/
theorem matPolyAlgebra_le_patternSubspace (A : Matrix V V ℂ) :
    (matPolyAlgebra A).toSubmodule ≤ patternSubspace A :=
  fun _ hM ↦ mem_patternSubspace_iff_entry_eq.mpr fun _ _ _ _ heq ↦
    paramPolyMatrix_eq_iff_forall_mem_matPolyAlgebra.mp heq _ hM

/-- `L(A) ⊆ CC(A)` (`main.tex:199`). -/
theorem patternSubspace_le_matCoherentClosure (A : Matrix V V ℂ) :
    patternSubspace A ≤ (matCoherentClosure A).toSubmodule := by
  classical
  let W := matCoherentClosure A
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  intro M hM
  have hconst : ∀ s t s' t' : V, W.pairSetoid.r (s, t) (s', t') → M s t = M s' t' :=
    fun s t s' t' hr ↦ mem_patternSubspace_iff_entry_eq.mp hM s t s' t'
      (paramPolyMatrix_eq_iff.mpr fun k ↦
        hr (A ^ (k : ℕ)) (matPolyAlgebra_le_matCoherentClosure A
          (pow_mem (self_mem_matPolyAlgebra A) k)))
  change M ∈ W.toSubmodule
  rw [← W.span_basisAdj, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun c ↦ M c.out.1 c.out.2, Matrix.ext fun x y ↦ ?_⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (Quotient.mk W.pairSetoid (x, y))]
  · have h1 : W.basisAdj (Quotient.mk W.pairSetoid (x, y)) x y = 1 := by
      rw [W.basisAdj_def]; exact relAdjMatrix_apply_of_mem (show (x, y) ∈ _ from rfl)
    simp only [Matrix.smul_apply, smul_eq_mul, h1, mul_one]
    exact hconst _ _ _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk W.pairSetoid (x, y))))
  · intro c _ hne
    have h0 : W.basisAdj c x y = 0 := by
      rw [W.basisAdj_def]; exact relAdjMatrix_apply_of_notMem (Ne.symm hne)
    simp [h0]
  · simp

/-- `L(A)` is closed under Hadamard multiplication (`main.tex:195`). -/
theorem hadamard_mem_patternSubspace {A M N : Matrix V V ℂ} (hM : M ∈ patternSubspace A)
    (hN : N ∈ patternSubspace A) : Matrix.hadamard M N ∈ patternSubspace A :=
  mem_patternSubspace_iff_entry_eq.mpr fun s t s' t' heq ↦ by
    simp [Matrix.hadamard_apply, mem_patternSubspace_iff_entry_eq.mp hM s t s' t' heq,
      mem_patternSubspace_iff_entry_eq.mp hN s t s' t' heq]

/-- `J = allOnes V ℂ ∈ L(A)` (`main.tex:194`). -/
theorem allOnes_mem_patternSubspace (A : Matrix V V ℂ) : allOnes V ℂ ∈ patternSubspace A :=
  mem_patternSubspace_iff_entry_eq.mpr fun _ _ _ _ _ ↦ rfl

/-- `I = 1 ∈ L(A)` (`main.tex:194`). -/
theorem one_mem_patternSubspace (A : Matrix V V ℂ) : (1 : Matrix V V ℂ) ∈ patternSubspace A :=
  matPolyAlgebra_le_patternSubspace A (matPolyAlgebra A).one_mem

/-- When `A` is symmetric, `L(A)` is closed under conjugate transposition (`main.tex:200`). -/
theorem conjTranspose_mem_patternSubspace_of_isSymm {A : Matrix V V ℂ} (hA : A.IsSymm)
    {M : Matrix V V ℂ} (hM : M ∈ patternSubspace A) : Mᴴ ∈ patternSubspace A := by
  have hsym_pow : ∀ k : ℕ, (A ^ k).IsSymm := fun k ↦ hA.pow k
  refine mem_patternSubspace_iff_entry_eq.mpr fun s t s' t' heq ↦ ?_
  have heq' : paramPolyMatrix A t s = paramPolyMatrix A t' s' :=
    paramPolyMatrix_eq_iff.mpr fun k ↦ by
      have hk := paramPolyMatrix_eq_iff.mp heq k
      exact ((hsym_pow k).apply s t).trans (hk.trans ((hsym_pow k).apply t' s'))
  simp [Matrix.conjTranspose_apply, mem_patternSubspace_iff_entry_eq.mp hM t s t' s' heq']

/-- **Section 2 Main Theorem (`main.tex:206–208`)**: for symmetric `A : Matrix V V ℂ`,
`ℂ[A] = CC(A)` iff `deg(minpoly ℂ A) = |patternMatrixFinset A|` (`ℓ = r`). -/
theorem sec_one_matPolyAlgebra_eq_coherentClosure_iff {A : Matrix V V ℂ} (hA : A.IsSymm) :
    matPolyAlgebra A = (matCoherentClosure A).toSubalgebra ↔
      matMinpolyDeg A = (patternMatrixFinset A).card := by
  constructor
  · intro heq
    have hsub : (matPolyAlgebra A).toSubmodule = patternSubspace A :=
      le_antisymm (matPolyAlgebra_le_patternSubspace A)
        (by rw [heq]; exact patternSubspace_le_matCoherentClosure A)
    have hfr := congrArg (fun S : Submodule ℂ (Matrix V V ℂ) ↦ Module.finrank ℂ S) hsub
    rwa [Subalgebra.finrank_toSubmodule, finrank_matPolyAlgebra_eq_natDegree_minpoly,
      finrank_patternSubspace_eq_card] at hfr
  · intro hdeg
    have hfr : Module.finrank ℂ (matPolyAlgebra A).toSubmodule =
        Module.finrank ℂ (patternSubspace A) := by
      rw [Subalgebra.finrank_toSubmodule, finrank_matPolyAlgebra_eq_natDegree_minpoly,
        finrank_patternSubspace_eq_card, hdeg]
    have hsub : (matPolyAlgebra A).toSubmodule = patternSubspace A :=
      Submodule.eq_of_le_of_finrank_eq (matPolyAlgebra_le_patternSubspace A) hfr
    have hmem : ∀ M : Matrix V V ℂ, M ∈ matPolyAlgebra A ↔ M ∈ patternSubspace A := fun M ↦ by
      rw [← Subalgebra.mem_toSubmodule, hsub]
    have hcoh : IsComplexCoherentSubalgebra (matPolyAlgebra A) :=
      isComplexCoherentSubalgebra_iff.mpr
        ⟨(hmem _).mpr (allOnes_mem_patternSubspace A),
          fun M hM ↦ (hmem _).mpr
            (conjTranspose_mem_patternSubspace_of_isSymm hA ((hmem _).mp hM)),
          fun M hM N hN ↦ (hmem _).mpr
            (hadamard_mem_patternSubspace ((hmem _).mp hM) ((hmem _).mp hN))⟩
    obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra _).mp hcoh
    have hle : matCoherentClosure A ≤ W := matCoherentClosure_le_iff.mpr
      (by rw [← W.mem_toSubalgebra, hW]; exact self_mem_matPolyAlgebra A)
    exact le_antisymm (matPolyAlgebra_le_matCoherentClosure A)
      (fun M hM ↦ by rw [← hW]; exact hle hM)

end PatternMatrices

/-! ### Section 3: Graph Pattern Algebra, Biggs's `J`-Lemma, and Shared Graph Predicates -/

section GenerouslyTransitive

/-- A group `Γ` acting on `X` is *generously transitive* if every pair `u, v : X` is swapped by
some `g : Γ` (`main.tex:625–626`). -/
def IsGenerouslyTransitive (Γ : Type*) [Group Γ] (X : Type*) [MulAction Γ X] : Prop :=
  ∀ u v : X, ∃ g : Γ, g • u = v ∧ g • v = u
/-- Definitional unfolding of `IsGenerouslyTransitive`. -/
theorem isGenerouslyTransitive_def (Γ : Type*) [Group Γ] (X : Type*) [MulAction Γ X] :
    IsGenerouslyTransitive Γ X ↔ ∀ u v : X, ∃ g : Γ, g • u = v ∧ g • v = u := by rfl
/-- Characterization of `IsGenerouslyTransitive`. -/
@[simp] theorem isGenerouslyTransitive_iff {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X] :
    IsGenerouslyTransitive Γ X ↔ ∀ u v : X, ∃ g : Γ, g • u = v ∧ g • v = u := by rfl

end GenerouslyTransitive

section PatternAndDistNoFintype
variable {V : Type*}

/-- The undirected simple graph `X_P` of a symmetric zero-diagonal matrix `P` (`main.tex:407`). -/
def patternGraph (P : Matrix V V ℂ) (hsym : P.IsSymm) (hdiag : ∀ v, P v v = 0) :
    SimpleGraph V where
  Adj u v := P u v = 1
  symm := ⟨fun u v h ↦ (hsym.apply u v).trans h⟩
  loopless := ⟨fun v h ↦ one_ne_zero (h.symm.trans (hdiag v))⟩
/-- Definitional unfolding of `patternGraph`. -/
theorem patternGraph_def (P : Matrix V V ℂ) (hsym : P.IsSymm) (hdiag : ∀ v, P v v = 0) :
    patternGraph P hsym hdiag =
      ⟨fun u v ↦ P u v = 1, ⟨fun u v h ↦ (hsym.apply u v).trans h⟩,
        ⟨fun v h ↦ one_ne_zero (h.symm.trans (hdiag v))⟩⟩ := by rfl
/-- Adjacency characterization of `patternGraph P hsym hdiag`. -/
@[simp] theorem patternGraph_adj {P : Matrix V V ℂ} (hsym : P.IsSymm) (hdiag : ∀ v, P v v = 0)
    (u v : V) : (patternGraph P hsym hdiag).Adj u v ↔ P u v = 1 := by rfl
/-- For symmetric zero-diagonal `(0, 1)` `P`, `(patternGraph P hsym hdiag).adjMatrix ℂ = P`. -/
theorem adjMatrix_patternGraph {P : Matrix V V ℂ} (hsym : P.IsSymm) (hdiag : ∀ v, P v v = 0)
    (hzo : IsZeroOneMatrix P) [DecidableRel (patternGraph P hsym hdiag).Adj] :
    (patternGraph P hsym hdiag).adjMatrix ℂ = P := by
  ext u v; rw [SimpleGraph.adjMatrix_apply]
  by_cases hadj : (patternGraph P hsym hdiag).Adj u v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, (patternGraph_adj hsym hdiag u v).mp hadj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
    exact ((hzo u v).resolve_right fun h1 ↦ hadj ((patternGraph_adj hsym hdiag u v).mpr h1)).symm

/-- The `k`-th complex distance matrix `A_k` of `G` (`main.tex:331–333`). -/
noncomputable def graphDistMatrix (G : SimpleGraph V) (k : ℕ) : Matrix V V ℂ :=
  (G.distMatrix k).map (algebraMap ℝ ℂ)
/-- Definitional unfolding of `graphDistMatrix`. -/
theorem graphDistMatrix_def (G : SimpleGraph V) (k : ℕ) :
    graphDistMatrix G k = (G.distMatrix k).map (algebraMap ℝ ℂ) := by rfl
/-- Entrywise formula for `graphDistMatrix G k`. -/
@[simp] theorem graphDistMatrix_apply (G : SimpleGraph V) (k : ℕ) (u v : V) :
    graphDistMatrix G k u v = if G.edist u v = (k : ℕ∞) then 1 else 0 := by
  rw [graphDistMatrix_def, Matrix.map_apply, G.distMatrix_apply]; split_ifs <;> simp
/-- On a connected graph `G`, `(graphDistMatrix G k) u v = if G.dist u v = k then 1 else 0`. -/
theorem graphDistMatrix_apply_of_connected {G : SimpleGraph V} (hG : G.Connected) (k : ℕ)
    (u v : V) : graphDistMatrix G k u v = if G.dist u v = k then 1 else 0 := by
  have heq : G.edist u v = (k : ℕ∞) ↔ G.dist u v = k := by
    rw [← G.mem_distSphere, hG.mem_distSphere_iff]
  rw [graphDistMatrix_apply]; by_cases hk : G.dist u v = k
  · simp [hk, heq.mpr hk]
  · simp [hk, mt heq.mp hk]
/-- `A_1 = G.adjMatrix ℂ` (`main.tex:335`). -/
@[simp] theorem graphDistMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphDistMatrix G 1 = G.adjMatrix ℂ := by
  ext u v; rw [graphDistMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj u v
  · simp [h, SimpleGraph.edist_eq_one_iff_adj.mpr h]
  · simp [h, mt SimpleGraph.edist_eq_one_iff_adj.mp h]

end PatternAndDistNoFintype

section PermAndZeroMatrix
variable {V : Type*} [DecidableEq V]

/-- `A_0 = I` (`main.tex:335`). -/
@[simp] theorem graphDistMatrix_zero (G : SimpleGraph V) : graphDistMatrix G 0 = 1 := by
  ext u v; rw [graphDistMatrix_apply, Matrix.one_apply]; simp

/-- Left-action permutation matrix `P(g) = g⁻¹.permMatrix ℂ` (`main.tex:254`). -/
def autPermMatrix (g : Equiv.Perm V) : Matrix V V ℂ := g⁻¹.permMatrix ℂ
/-- Definitional unfolding of `autPermMatrix`. -/
theorem autPermMatrix_def (g : Equiv.Perm V) : autPermMatrix g = g⁻¹.permMatrix ℂ := by rfl
/-- Entrywise formula for `autPermMatrix g`: `(P(g))_{u, v} = 1` iff `g v = u`. -/
@[simp] theorem autPermMatrix_apply (g : Equiv.Perm V) (u v : V) :
    autPermMatrix g u v = if g v = u then 1 else 0 := by
  rw [autPermMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  change (if some (g.symm u) = some v then (1 : ℂ) else 0) = if g v = u then 1 else 0
  by_cases h : g v = u
  · subst h; simp
  · have h' : g.symm u ≠ v := fun hv ↦ h (by rw [← hv, g.apply_symm_apply])
    simp [h, h']
/-- `P(1) = I`. -/
@[simp] theorem autPermMatrix_one : autPermMatrix (1 : Equiv.Perm V) = 1 := by
  ext u v; simp [Matrix.one_apply, eq_comm]

end PermAndZeroMatrix

section SuperRegularFintype
variable {V : Type*} [Fintype V]

/-- A graph `G` is *super-regular* (distance-degree regular) if `G` is connected and every vertex
has the same distance-sphere cardinalities `|Γ_i(u)|` for `i ≤ G.diam` (`main.tex:365–369`). -/
def IsSuperRegular (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ i ≤ G.diam, ∀ u v : V,
    (G.distSphereFinset u i).card = (G.distSphereFinset v i).card
/-- Definitional unfolding of `IsSuperRegular`. -/
theorem isSuperRegular_def (G : SimpleGraph V) :
    IsSuperRegular G ↔ G.Connected ∧ ∀ i ≤ G.diam, ∀ u v : V,
      (G.distSphereFinset u i).card = (G.distSphereFinset v i).card := by rfl
/-- Characterization of `IsSuperRegular`. -/
@[simp] theorem isSuperRegular_iff {G : SimpleGraph V} :
    IsSuperRegular G ↔ G.Connected ∧ ∀ i ≤ G.diam, ∀ u v : V,
      (G.distSphereFinset u i).card = (G.distSphereFinset v i).card := by rfl

end SuperRegularFintype

section GraphDefs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P(g₁ * g₂) = P(g₁) * P(g₂)` (`g ↦ P(g)` is a group homomorphism). -/
@[simp] theorem autPermMatrix_mul (g₁ g₂ : Equiv.Perm V) :
    autPermMatrix (g₁ * g₂) = autPermMatrix g₁ * autPermMatrix g₂ := by
  rw [autPermMatrix_def, autPermMatrix_def, autPermMatrix_def, mul_inv_rev,
    show g₂⁻¹ * g₁⁻¹ = g₁⁻¹.trans g₂⁻¹ from rfl, Equiv.Perm.permMatrix, Equiv.toPEquiv_trans,
    PEquiv.toMatrix_trans]

/-- Left multiplication by `P(g)` permutes rows by `g⁻¹`. -/
theorem autPermMatrix_mul_apply (g : Equiv.Perm V) (M : Matrix V V ℂ) (u v : V) :
    (autPermMatrix g * M) u v = M (g⁻¹ u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ u)]
  · simp
  · intro w _ hw
    have hne : g w ≠ u := fun h ↦ hw (by rw [← h]; exact (g.symm_apply_apply w).symm)
    simp [hne]
  · simp

/-- Right multiplication by `P(g)` permutes columns by `g`. -/
theorem mul_autPermMatrix_apply (M : Matrix V V ℂ) (g : Equiv.Perm V) (u v : V) :
    (M * autPermMatrix g) u v = M u (g v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g v)]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

/-- `P(g) * M = M * P(g)` iff `∀ u v, M (g u) (g v) = M u v`. -/
theorem autPermMatrix_mul_eq_mul_autPermMatrix_iff {g : Equiv.Perm V} {M : Matrix V V ℂ} :
    autPermMatrix g * M = M * autPermMatrix g ↔ ∀ u v : V, M (g u) (g v) = M u v := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ Matrix.ext fun u v ↦ ?_⟩
  · have hev := congr_fun (congr_fun h (g u)) v
    rw [autPermMatrix_mul_apply, mul_autPermMatrix_apply] at hev
    have hgu : g⁻¹ (g u) = u := g.symm_apply_apply u
    rwa [hgu, eq_comm] at hev
  · rw [autPermMatrix_mul_apply, mul_autPermMatrix_apply, ← h (g⁻¹ u) v]
    have hgu : g (g⁻¹ u) = u := g.apply_symm_apply u
    rw [hgu]

/-- `G.adjacencyAlgebra ℂ` coincides with `matPolyAlgebra (G.adjMatrix ℂ)`. -/
theorem adjacencyAlgebra_eq_matPolyAlgebra (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjacencyAlgebra ℂ = matPolyAlgebra (G.adjMatrix ℂ) := by
  rw [SimpleGraph.adjacencyAlgebra_def ℂ G, matPolyAlgebra_def]

/-- The finite set of pattern matrices of `G.adjMatrix ℂ` (`main.tex:224`). -/
noncomputable def graphPatternMatrices (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Matrix V V ℂ) := patternMatrixFinset (G.adjMatrix ℂ)
/-- Definitional unfolding of `graphPatternMatrices`. -/
theorem graphPatternMatrices_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphPatternMatrices G = patternMatrixFinset (G.adjMatrix ℂ) := by rfl

/-- The pattern subspace `L(G) = L(G.adjMatrix ℂ)` (`main.tex:224`). -/
noncomputable def graphPatternSubspace (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℂ (Matrix V V ℂ) := patternSubspace (G.adjMatrix ℂ)
/-- Definitional unfolding of `graphPatternSubspace`. -/
theorem graphPatternSubspace_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphPatternSubspace G = patternSubspace (G.adjMatrix ℂ) := by rfl

/-- The coherent closure `CC(G) = CC(G.adjMatrix ℂ)` (`main.tex:224`). -/
def graphCoherentClosure (G : SimpleGraph V) [DecidableRel G.Adj] : CoherentAlgebra V :=
  matCoherentClosure (G.adjMatrix ℂ)
/-- Definitional unfolding of `graphCoherentClosure`. -/
theorem graphCoherentClosure_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCoherentClosure G = matCoherentClosure (G.adjMatrix ℂ) := by rfl

/-- **Lemma `lem:J` (Biggs / Hoffman)**: on nonempty finite `V`, `G` is connected and regular iff
`allOnes V ℂ ∈ G.adjacencyAlgebra ℂ`. -/
theorem lem_J_allOnes_mem_adjacencyAlgebra_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    allOnes V ℂ ∈ G.adjacencyAlgebra ℂ ↔ G.Connected ∧ ∃ k : ℕ, G.IsRegularOfDegree k := by
  rw [← G.allOnesMatrix_mem_adjacencyAlgebra_iff]
  have hpow : ∀ (m : ℕ) (u v : V), ((G.adjMatrix ℂ) ^ m) u v = (((G.adjMatrix ℝ) ^ m) u v : ℂ) := by
    intro m u v
    have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) := by
      ext i j; rw [SimpleGraph.adjMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
    rw [hmap, ← Matrix.map_pow]; rfl
  rw [G.mem_adjacencyAlgebra_iff_exists_polynomial, G.mem_adjacencyAlgebra_iff_exists_polynomial]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (q.coeff i).re,
      Matrix.ext fun u v ↦ ?_⟩
    have hquv := congr_fun (congr_fun hq u) v
    rw [Polynomial.aeval_eq_sum_range, allOnes_apply] at hquv
    have hre := congrArg Complex.re hquv
    have hmul_re : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r ↦ by
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hpow, Complex.re_sum,
      hmul_re, Complex.one_re] at hre
    rw [map_sum, Matrix.sum_apply, SimpleGraph.allOnesMatrix_apply, ← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]
  · rintro ⟨p, hp⟩
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff i : ℂ),
      Matrix.ext fun u v ↦ ?_⟩
    have hpuv := congr_fun (congr_fun hp u) v
    rw [Polynomial.aeval_eq_sum_range, SimpleGraph.allOnesMatrix_apply] at hpuv
    have hc := congrArg (algebraMap ℝ ℂ) hpuv
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_one] at hc
    rw [map_sum, Matrix.sum_apply, allOnes_apply, ← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, hpow]; rfl

/-- A graph `G` is *pattern polynomial* if every pattern matrix lies in `G.adjacencyAlgebra ℂ`. -/
def IsPatternPolynomial (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ P ∈ graphPatternMatrices G, P ∈ G.adjacencyAlgebra ℂ
/-- Definitional unfolding of `IsPatternPolynomial`. -/
theorem isPatternPolynomial_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPatternPolynomial G ↔ ∀ P ∈ graphPatternMatrices G, P ∈ G.adjacencyAlgebra ℂ := by rfl
/-- Characterization of `IsPatternPolynomial`. -/
@[simp] theorem isPatternPolynomial_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsPatternPolynomial G ↔ ∀ P ∈ graphPatternMatrices G, P ∈ G.adjacencyAlgebra ℂ := by rfl

/-- If `G` is pattern polynomial, `(G.adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace G`. -/
theorem IsPatternPolynomial.adjacencyAlgebra_eq_patternSubspace {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsPatternPolynomial G) :
    (G.adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace G := by
  refine le_antisymm ?_ ?_
  · rw [adjacencyAlgebra_eq_matPolyAlgebra, graphPatternSubspace_def]
    exact matPolyAlgebra_le_patternSubspace _
  · rw [graphPatternSubspace_def, patternSubspace_def, Submodule.span_le]
    intro P hP; exact h P hP

/-- `G` is pattern polynomial iff `deg(minpoly ℂ (G.adjMatrix ℂ)) = |graphPatternMatrices G|`. -/
theorem isPatternPolynomial_iff_minpolyDeg_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPatternPolynomial G ↔ matMinpolyDeg (G.adjMatrix ℂ) = (graphPatternMatrices G).card := by
  constructor
  · intro h
    have hfr := congrArg (fun S : Submodule ℂ (Matrix V V ℂ) ↦ Module.finrank ℂ S)
      h.adjacencyAlgebra_eq_patternSubspace
    rwa [Subalgebra.finrank_toSubmodule, adjacencyAlgebra_eq_matPolyAlgebra,
      finrank_matPolyAlgebra_eq_natDegree_minpoly, graphPatternSubspace_def,
      finrank_patternSubspace_eq_card, ← graphPatternMatrices_def] at hfr
  · intro hdeg P hP
    have hfr : Module.finrank ℂ (matPolyAlgebra (G.adjMatrix ℂ)).toSubmodule =
        Module.finrank ℂ (patternSubspace (G.adjMatrix ℂ)) := by
      rw [Subalgebra.finrank_toSubmodule, finrank_matPolyAlgebra_eq_natDegree_minpoly,
        finrank_patternSubspace_eq_card, ← graphPatternMatrices_def, hdeg]
    have hsub := Submodule.eq_of_le_of_finrank_eq
      (matPolyAlgebra_le_patternSubspace (G.adjMatrix ℂ)) hfr
    rw [adjacencyAlgebra_eq_matPolyAlgebra, ← Subalgebra.mem_toSubmodule, hsub,
      patternSubspace_def]
    exact Submodule.subset_span hP

/-- **Lemma `lem:pp` (`main.tex:290–293`)**: `G` is pattern polynomial iff
`G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra`. -/
theorem lem_pp_iff_adjacencyAlgebra_eq_coherentClosure (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsPatternPolynomial G ↔ G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra := by
  rw [isPatternPolynomial_iff_minpolyDeg_eq_card, adjacencyAlgebra_eq_matPolyAlgebra,
    graphCoherentClosure_def, sec_one_matPolyAlgebra_eq_coherentClosure_iff G.isSymm_adjMatrix,
    graphPatternMatrices_def]

/-- A graph `G` is *distance polynomial* if `G` is connected and `A_k ∈ G.adjacencyAlgebra ℂ` for
all `0 ≤ k ≤ G.diam` (`main.tex:336`). -/
def IsDistancePolynomial (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ k ≤ G.diam, graphDistMatrix G k ∈ G.adjacencyAlgebra ℂ
/-- Definitional unfolding of `IsDistancePolynomial`. -/
theorem isDistancePolynomial_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDistancePolynomial G ↔
      G.Connected ∧ ∀ k ≤ G.diam, graphDistMatrix G k ∈ G.adjacencyAlgebra ℂ := by rfl
/-- Characterization of `IsDistancePolynomial`. -/
@[simp] theorem isDistancePolynomial_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsDistancePolynomial G ↔
      G.Connected ∧ ∀ k ≤ G.diam, graphDistMatrix G k ∈ G.adjacencyAlgebra ℂ := by rfl

/-- A graph `Y` is a *polynomial in `X`* if `Y.adjMatrix ℂ ∈ X.adjacencyAlgebra ℂ`. -/
def IsGraphPolynomialIn (Y X : SimpleGraph V) [DecidableRel Y.Adj] [DecidableRel X.Adj] : Prop :=
  Y.adjMatrix ℂ ∈ X.adjacencyAlgebra ℂ
/-- Definitional unfolding of `IsGraphPolynomialIn`. -/
theorem isGraphPolynomialIn_def (Y X : SimpleGraph V) [DecidableRel Y.Adj]
    [DecidableRel X.Adj] : IsGraphPolynomialIn Y X ↔ Y.adjMatrix ℂ ∈ X.adjacencyAlgebra ℂ := by rfl
/-- Characterization of `IsGraphPolynomialIn`. -/
@[simp] theorem isGraphPolynomialIn_iff {Y X : SimpleGraph V} [DecidableRel Y.Adj]
    [DecidableRel X.Adj] : IsGraphPolynomialIn Y X ↔ Y.adjMatrix ℂ ∈ X.adjacencyAlgebra ℂ := by rfl

end GraphDefs

end Papers.arxiv_1106_4745
