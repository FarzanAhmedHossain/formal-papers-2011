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

public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs
public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Basic

/-!
# Pattern Matrices, Subspace Minimality, and Complement Algebras (`arXiv:1106.4745`, §§2–3)

Formalizes Observation 2.1 (Section 2) and the introductory results on
adjacency algebras, automorphisms, complements, and pattern polynomial graphs in Section 3
(`main.tex:192–299`) of A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs*
(`arXiv:1106.4745v1`), under standard Lean axioms.

## Main declarations

* Observation 2.1: `patternMatrixFinset_hadamard_disjoint`,
  `hadamard_self_of_mem_patternMatrixFinset`, `obs_smallest_diag_hadamard_counterexample`,
  `sum_patternMatrixFinset_eq_allOnes_mem`, `isHadamardClosed_patternSubspace`,
  `hadamard_sum_patternMatrixFinset`, `patternSubspace_le_of_allOnes_pow_hadamard`,
  `matMinpolyDeg_le_card_patternMatrixFinset`, `obs_smallest_subspace_with_allOnes`,
  `obs_smallest_hadamard_subspace_counterexample`,
  `conjTranspose_mem_patternSubspace_of_transpose_mem`, `patternMatrix_isSymm_of_isSymm`.
* Section 3 intro: `eq_ell_diam_add_one_le_finrank_le_card`, `autEquivCompl`,
  `lem_aut_iff_commute`, `autPermMatrix_comm_adjMatrix_of_iso`, `adjMatrix_compl_eq`,
  `cor_J_allOnes_mem_adjAlgebra_or_compl`, `compl_connected_iff_adjacencyAlgebra_eq`,
  `graphCoherentClosure_compl`, `adjMatrix_mul_allOnes_of_regular`,
  `allOnes_mul_adjMatrix_of_regular`, `graphPatternSubspace_compl_of_regular`,
  `graphPatternSubspace_compl_counterexample`, `cor_comp_patternPolynomial_compl`.

## Source correspondence

* `main.tex` lines 192–299 (Observation 2.1, Equation (1),
  Lemma 3.1, Corollary 3.3, Corollary 3.4, Lemma 3.5, Corollary 3.6).

## Formalization notes

* Observation 2.1 (1) (`main.tex:194`): `P_i ⊙ P_j = 0` requires `i ≠ j`; every
  pattern matrix satisfies `P ⊙ P = P ≠ 0` (`obs_smallest_diag_hadamard_counterexample`).
* Observation 2.1 (3) (`main.tex:199`): `L(A)` is the least Hadamard-closed
  subspace containing `{A ^ k | k : ℕ}` *and* `J = allOnes V ℂ`
  (`obs_smallest_subspace_with_allOnes`); without `J ∈ W`, `L(A) ≤ W` fails on `Fin 3` for
  `A = (fromEdgeSet {s(0, 1)}).adjMatrix ℂ` (`obs_smallest_hadamard_subspace_counterexample`).
* Section 3 (`main.tex:295`): `L(G) = L(Gᶜ)` holds for regular graphs
  (`graphPatternSubspace_compl_of_regular`), but fails for non-regular graphs such as
  `K_2 ⊔ 2 K_1` on `Fin 4` (`graphPatternSubspace_compl_counterexample`).
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Section 2: Observation 2.1 (`main.tex:192–202`) -/

section ObservationSmallest
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct pattern matrices of `A` are Hadamard-disjoint (`main.tex:194`). -/
theorem patternMatrixFinset_hadamard_disjoint {A P Q : Matrix V V ℂ}
    (hP : P ∈ patternMatrixFinset A) (hQ : Q ∈ patternMatrixFinset A) (hne : P ≠ Q) :
    AreHadamardDisjoint P Q :=
  areHadamardDisjoint_of_mem_patternMatrixFinset hP hQ hne

/-- Every pattern matrix `P` of `A` is Hadamard-idempotent and nonzero (`P ⊙ P = P ≠ 0`). -/
theorem hadamard_self_of_mem_patternMatrixFinset {A P : Matrix V V ℂ}
    (hP : P ∈ patternMatrixFinset A) : Matrix.hadamard P P = P ∧ P ≠ 0 :=
  ⟨Matrix.ext fun s t ↦ (isZeroOneMatrix_of_mem_patternMatrixFinset hP).mul_self_entry s t,
    ne_zero_of_mem_patternMatrixFinset hP⟩

/-- Erratum witness for `main.tex:194`: `P ⊙ P ≠ 0` for every pattern matrix, so `i ≠ j` is
essential in `P_i ⊙ P_j = 0`. -/
theorem obs_smallest_diag_hadamard_counterexample :
    ∃ P ∈ patternMatrixFinset (0 : Matrix (Fin 1) (Fin 1) ℂ), ¬ AreHadamardDisjoint P P := by
  let P := patternMatrixOfPoly (0 : Matrix (Fin 1) (Fin 1) ℂ) (paramPolyMatrix 0 0 0)
  have hP : P ∈ patternMatrixFinset (0 : Matrix (Fin 1) (Fin 1) ℂ) :=
    mem_patternMatrixFinset_iff.mpr ⟨_, mem_distinctParamPolys_iff.mpr ⟨0, 0, rfl⟩, rfl⟩
  have h := hadamard_self_of_mem_patternMatrixFinset hP
  exact ⟨P, hP, fun hd ↦ h.2 (h.1.symm.trans (areHadamardDisjoint_iff.mp hd))⟩

/-- The pattern matrices of `A` sum to `allOnes V ℂ`, and `allOnes V ℂ ∈ patternSubspace A`
(`main.tex:194`). -/
theorem sum_patternMatrixFinset_eq_allOnes_mem (A : Matrix V V ℂ) :
    ∑ P ∈ patternMatrixFinset A, P = allOnes V ℂ ∧ allOnes V ℂ ∈ patternSubspace A :=
  ⟨sum_patternMatrixFinset_eq_allOnes A, allOnes_mem_patternSubspace A⟩

/-- `patternSubspace A` is closed under Hadamard multiplication (`main.tex:195`). -/
theorem isHadamardClosed_patternSubspace (A : Matrix V V ℂ) :
    ∀ M ∈ patternSubspace A, ∀ N ∈ patternSubspace A,
      Matrix.hadamard M N ∈ patternSubspace A :=
  fun _ hM _ hN ↦ hadamard_mem_patternSubspace hM hN

/-- Explicit Hadamard product of pattern-matrix linear combinations (`main.tex:197`). -/
theorem hadamard_sum_patternMatrixFinset (A : Matrix V V ℂ) (a b : Matrix V V ℂ → ℂ) :
    Matrix.hadamard (∑ P ∈ patternMatrixFinset A, a P • P)
        (∑ P ∈ patternMatrixFinset A, b P • P) =
      ∑ P ∈ patternMatrixFinset A, (a P * b P) • P := by
  ext s t
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Finset.sum_eq_single P]
  · rw [mul_mul_mul_comm, (isZeroOneMatrix_of_mem_patternMatrixFinset hP).mul_self_entry s t]
  · intro Q hQ hQP
    have hd := areHadamardDisjoint_of_mem_patternMatrixFinset hP hQ hQP.symm
    rw [areHadamardDisjoint_iff] at hd
    have h0 : P s t * Q s t = 0 := by
      simpa [Matrix.hadamard_apply] using congr_fun (congr_fun hd s) t
    calc a P * P s t * (b Q * Q s t) = (a P * b Q) * (P s t * Q s t) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · intro h; exact absurd hP h

omit [Fintype V] [DecidableEq V] in
private lemma hadamard_foldr_mem_submodule {W : Submodule ℂ (Matrix V V ℂ)}
    (hJ : allOnes V ℂ ∈ W) (hhad : ∀ M ∈ W, ∀ N ∈ W, Matrix.hadamard M N ∈ W)
    (L : List (Matrix V V ℂ)) (hL : ∀ B ∈ L, B ∈ W) :
    L.foldr Matrix.hadamard (allOnes V ℂ) ∈ W := by
  induction L with
  | nil => exact hJ
  | cons B t ih =>
    exact hhad B (hL B List.mem_cons_self) _ (ih fun C hC ↦ hL C (List.mem_cons_of_mem B hC))

omit [Fintype V] [DecidableEq V] in
private lemma hadamard_foldr_apply (L : List (Matrix V V ℂ)) (s t : V) :
    (L.foldr Matrix.hadamard (allOnes V ℂ)) s t = (L.map fun B ↦ B s t).prod := by
  induction L with | nil => simp | cons B t ih => simp [Matrix.hadamard_apply, ih]

/-- `patternSubspace A` is contained in any Hadamard-closed subspace containing `allOnes V ℂ` and
all powers `A ^ k` (`main.tex:199` repaired). -/
theorem patternSubspace_le_of_allOnes_pow_hadamard {A : Matrix V V ℂ}
    {W : Submodule ℂ (Matrix V V ℂ)} (hJ : allOnes V ℂ ∈ W) (hpow : ∀ k : ℕ, A ^ k ∈ W)
    (hhad : ∀ M ∈ W, ∀ N ∈ W, Matrix.hadamard M N ∈ W) :
    patternSubspace A ≤ W := by
  classical
  rw [patternSubspace_def, Submodule.span_le]
  intro P hP
  obtain ⟨q, hq, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
  obtain ⟨s₀, t₀, rfl⟩ := mem_distinctParamPolys_iff.mp hq
  let E (k : Fin (matMinpolyDeg A)) : Matrix V V ℂ :=
    let M := A ^ (k : ℕ)
    let c := M s₀ t₀
    let vals : Finset ℂ := Finset.univ.image (fun p : V × V ↦ M p.1 p.2)
    ((vals.erase c).toList.map fun d ↦ (c - d)⁻¹ • (M - d • allOnes V ℂ)).foldr
      Matrix.hadamard (allOnes V ℂ)
  have hE_mem : ∀ k : Fin (matMinpolyDeg A), E k ∈ W := fun k ↦
    hadamard_foldr_mem_submodule hJ hhad _ fun B hB ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hB
      exact W.smul_mem _ (W.sub_mem (hpow k) (W.smul_mem d hJ))
  have hE_apply : ∀ (k : Fin (matMinpolyDeg A)) (s t : V),
      E k s t = if (A ^ (k : ℕ)) s t = (A ^ (k : ℕ)) s₀ t₀ then 1 else 0 := by
    intro k s t
    dsimp only [E]
    rw [hadamard_foldr_apply, List.map_map]
    split_ifs with hst
    · refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
      have hdc : (A ^ (k : ℕ)) s₀ t₀ - d ≠ 0 :=
        sub_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_toList.mp hd)).symm
      simp [hst, inv_mul_cancel₀ hdc]
    · have hmem : (A ^ (k : ℕ)) s t ∈
          ((Finset.univ.image (fun p : V × V ↦ (A ^ (k : ℕ)) p.1 p.2)).erase
            ((A ^ (k : ℕ)) s₀ t₀)).toList :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr
          ⟨hst, Finset.mem_image.mpr ⟨(s, t), Finset.mem_univ _, rfl⟩⟩)
      exact List.prod_eq_zero (List.mem_map.mpr ⟨(A ^ (k : ℕ)) s t, hmem, by simp⟩)
  let P' : Matrix V V ℂ :=
    ((List.finRange (matMinpolyDeg A)).map E).foldr Matrix.hadamard (allOnes V ℂ)
  have hP'_mem : P' ∈ W := hadamard_foldr_mem_submodule hJ hhad _ fun B hB ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB; exact hE_mem k
  have hP'_eq : P' = patternMatrixOfPoly A (paramPolyMatrix A s₀ t₀) := by
    ext s t
    dsimp only [P']
    by_cases heq : paramPolyMatrix A s t = paramPolyMatrix A s₀ t₀
    · rw [patternMatrixOfPoly_eq_one_iff.mpr heq, hadamard_foldr_apply]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hB
      rw [hE_apply k s t, ite_eq_left_iff.mpr fun h ↦ absurd (paramPolyMatrix_eq_iff.mp heq k) h]
    · rw [patternMatrixOfPoly_eq_zero_iff.mpr heq, hadamard_foldr_apply]
      have hex : ∃ k : Fin (matMinpolyDeg A), (A ^ (k : ℕ)) s t ≠ (A ^ (k : ℕ)) s₀ t₀ := by
        by_contra! hall; exact heq (paramPolyMatrix_eq_iff.mpr hall)
      obtain ⟨k, hk⟩ := hex
      refine List.prod_eq_zero (List.mem_map.mpr
        ⟨E k, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩)
      rw [hE_apply k s t, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  exact hP'_eq ▸ hP'_mem

/-- Dimension inequality `ℓ ≤ r` between `matMinpolyDeg A` and `|patternMatrixFinset A|`
(`main.tex:199`). -/
theorem matMinpolyDeg_le_card_patternMatrixFinset (A : Matrix V V ℂ) :
    matMinpolyDeg A ≤ (patternMatrixFinset A).card := by
  have hfr := Submodule.finrank_mono (matPolyAlgebra_le_patternSubspace A)
  rwa [Subalgebra.finrank_toSubmodule, finrank_matPolyAlgebra_eq_natDegree_minpoly,
    finrank_patternSubspace_eq_card] at hfr

/-- **Observation `obs:smallest` (3) (`main.tex:199` repaired)**: `patternSubspace A` is the
least Hadamard-closed subspace containing `allOnes V ℂ` and all powers `A ^ k`, giving
`ℂ[A] ≤ L(A) ≤ CC(A)` and `ℓ ≤ r`. -/
theorem obs_smallest_subspace_with_allOnes (A : Matrix V V ℂ) :
    (allOnes V ℂ ∈ patternSubspace A ∧
      (∀ k : ℕ, A ^ k ∈ patternSubspace A) ∧
      (∀ M ∈ patternSubspace A, ∀ N ∈ patternSubspace A,
        Matrix.hadamard M N ∈ patternSubspace A) ∧
      ∀ W : Submodule ℂ (Matrix V V ℂ),
        allOnes V ℂ ∈ W → (∀ k : ℕ, A ^ k ∈ W) →
        (∀ M ∈ W, ∀ N ∈ W, Matrix.hadamard M N ∈ W) → patternSubspace A ≤ W) ∧
    ((matPolyAlgebra A).toSubmodule ≤ patternSubspace A ∧
      patternSubspace A ≤ (matCoherentClosure A).toSubmodule) ∧
    matMinpolyDeg A ≤ (patternMatrixFinset A).card :=
  ⟨⟨allOnes_mem_patternSubspace A,
    fun k ↦ matPolyAlgebra_le_patternSubspace A (pow_mem (self_mem_matPolyAlgebra A) k),
    fun _ hM _ hN ↦ hadamard_mem_patternSubspace hM hN,
    fun _ hJ hpow hhad ↦ patternSubspace_le_of_allOnes_pow_hadamard hJ hpow hhad⟩,
    ⟨matPolyAlgebra_le_patternSubspace A, patternSubspace_le_matCoherentClosure A⟩,
    matMinpolyDeg_le_card_patternMatrixFinset A⟩

/-- Erratum witness for `main.tex:199`: on `Fin 3`, for `A = (fromEdgeSet {s(0, 1)}).adjMatrix ℂ`,
`W = {M | M 0 2 = 0}` is a Hadamard-closed subspace containing all powers `A ^ k`, yet
`allOnes (Fin 3) ℂ ∈ patternSubspace A` and `allOnes (Fin 3) ℂ ∉ W`. -/
theorem obs_smallest_hadamard_subspace_counterexample :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet (({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))
    let A : Matrix (Fin 3) (Fin 3) ℂ := G.adjMatrix ℂ
    let W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      { carrier := {M | M 0 2 = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a 0 2 = 0 at ha; change b 0 2 = 0 at hb
          change (a + b) 0 2 = 0; simp [ha, hb]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx ↦ by
          change x 0 2 = 0 at hx; change (c • x) 0 2 = 0; simp [hx] }
    (∀ k : ℕ, A ^ k ∈ W) ∧
      (∀ M ∈ W, ∀ N ∈ W, Matrix.hadamard M N ∈ W) ∧
      allOnes (Fin 3) ℂ ∈ patternSubspace A ∧
      allOnes (Fin 3) ℂ ∉ W ∧
      ¬ patternSubspace A ≤ W := by
  intro G A W
  have hcol2 : ∀ r : Fin 3, A r 2 = 0 := fun r ↦ by
    have hn : ¬ G.Adj r 2 := by
      simp only [G, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_singleton,
        Sym2.eq_iff, ne_eq, not_and]
      intro h; rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd h2 (by decide)
    simp [A, SimpleGraph.adjMatrix_apply, hn]
  have hpow : ∀ k : ℕ, A ^ k ∈ W := fun k ↦ by
    change (A ^ k) 0 2 = 0
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hcol2 r, mul_zero]
  have hhad : ∀ M ∈ W, ∀ N ∈ W, Matrix.hadamard M N ∈ W := fun M hM N hN ↦ by
    change Matrix.hadamard M N 0 2 = 0
    change M 0 2 = 0 at hM; change N 0 2 = 0 at hN
    rw [Matrix.hadamard_apply, hM, zero_mul]
  have hJ_mem : allOnes (Fin 3) ℂ ∈ patternSubspace A := allOnes_mem_patternSubspace A
  have hJ_not : allOnes (Fin 3) ℂ ∉ W := fun h ↦ by
    change allOnes (Fin 3) ℂ 0 2 = 0 at h
    rw [allOnes_apply] at h; exact one_ne_zero h
  exact ⟨hpow, hhad, hJ_mem, hJ_not, fun hle ↦ hJ_not (hle hJ_mem)⟩

/-- If `patternMatrixFinset A` is closed under transpose, then `patternSubspace A` is closed under
conjugate transpose (`main.tex:200`). -/
theorem conjTranspose_mem_patternSubspace_of_transpose_mem {A : Matrix V V ℂ}
    (ht : ∀ P ∈ patternMatrixFinset A, Pᵀ ∈ patternMatrixFinset A)
    {M : Matrix V V ℂ} (hM : M ∈ patternSubspace A) : Mᴴ ∈ patternSubspace A := by
  obtain ⟨c, rfl⟩ := mem_patternSubspace_iff.mp hM
  rw [Matrix.conjTranspose_sum]
  refine Submodule.sum_mem _ fun P hP ↦ ?_
  have hPm : P ∈ patternMatrixFinset A := Finset.mem_coe.mp hP
  rw [Matrix.conjTranspose_smul,
    (isZeroOneMatrix_of_mem_patternMatrixFinset hPm).conjTranspose_eq_transpose]
  exact Submodule.smul_mem _ _
    (by rw [patternSubspace_def]; exact Submodule.subset_span (ht P hPm))

/-- If `A` is symmetric, then every pattern matrix of `A` is symmetric (`main.tex:200`). -/
theorem patternMatrix_isSymm_of_isSymm {A : Matrix V V ℂ} (hA : A.IsSymm)
    {P : Matrix V V ℂ} (hP : P ∈ patternMatrixFinset A) : P.IsSymm := by
  obtain ⟨q, _, rfl⟩ := mem_patternMatrixFinset_iff.mp hP
  ext s t
  have heq : paramPolyMatrix A t s = paramPolyMatrix A s t :=
    paramPolyMatrix_eq_iff.mpr fun k ↦ (hA.pow (k : ℕ)).apply s t
  rw [Matrix.transpose_apply, patternMatrixOfPoly_apply, patternMatrixOfPoly_apply, heq]

end ObservationSmallest

/-! ### Section 3 Intro: Diameter Bound, Automorphisms, Complements, and Pattern Algebras -/

section GraphIntro
variable {V : Type*}

/-- Equation (1) (`main.tex:234–236`): for connected `G` on nonempty finite `V`,
`G.diam + 1 ≤ dim_ℂ A(G) ≤ |V|`. -/
theorem eq_ell_diam_add_one_le_finrank_le_card [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.diam + 1 ≤ Module.finrank ℂ (G.adjacencyAlgebra ℂ) ∧
      Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ Fintype.card V :=
  G.diam_add_one_le_finrank_adjacencyAlgebra_and_le_card ℂ hG

/-- Canonical group isomorphism `(G ≃g G) ≃* (Gᶜ ≃g Gᶜ)` (`main.tex:249`). -/
def autEquivCompl (G : SimpleGraph V) : (G ≃g G) ≃* (Gᶜ ≃g Gᶜ) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, φ.injective.ne_iff,
          φ.map_rel_iff] }
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := by
        intro a b
        by_cases hab : a = b
        · subst hab; simp
        · have hne : ψ a ≠ ψ b := ψ.injective.ne hab
          have hiff := ψ.map_rel_iff (a := a) (b := b)
          simp only [SimpleGraph.compl_adj, hab, ne_eq, not_false_eq_true, true_and, hne] at hiff
          exact not_iff_not.mp hiff }
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- Pointwise evaluation of `autEquivCompl`. -/
@[simp] theorem autEquivCompl_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    autEquivCompl G φ v = φ v := by rfl
/-- Pointwise evaluation of `(autEquivCompl G).symm`. -/
@[simp] theorem autEquivCompl_symm_apply (G : SimpleGraph V) (ψ : Gᶜ ≃g Gᶜ) (v : V) :
    (autEquivCompl G).symm ψ v = ψ v := by rfl
/-- Underlying vertex permutation of `autEquivCompl G φ`. -/
@[simp] theorem autEquivCompl_toEquiv (G : SimpleGraph V) (φ : G ≃g G) :
    (autEquivCompl G φ).toEquiv = φ.toEquiv := by rfl

/-- Adjacency matrix of the complement graph: `(Gᶜ).adjMatrix ℂ = allOnes V ℂ - 1 - G.adjMatrix ℂ`
(`main.tex:278`). -/
theorem adjMatrix_compl_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Gᶜ).adjMatrix ℂ = allOnes V ℂ - 1 - G.adjMatrix ℂ := by
  ext u v
  simp only [Matrix.sub_apply, SimpleGraph.adjMatrix_apply, allOnes_apply, Matrix.one_apply,
    SimpleGraph.compl_adj]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

section FiniteGraph
variable [Fintype V] [DecidableEq V]

/-- **Lemma `lem:aut` (`main.tex:259–263`)**: `g : Equiv.Perm V` lies in the image of `Aut(G)` iff
`autPermMatrix g` commutes with `G.adjMatrix ℂ`. -/
theorem lem_aut_iff_commute (G : SimpleGraph V) [DecidableRel G.Adj] (g : Equiv.Perm V) :
    (∃ φ : G ≃g G, φ.toEquiv = g) ↔
      autPermMatrix g * G.adjMatrix ℂ = G.adjMatrix ℂ * autPermMatrix g := by
  rw [autPermMatrix_mul_eq_mul_autPermMatrix_iff]
  constructor
  · rintro ⟨φ, rfl⟩ u v
    simp [SimpleGraph.adjMatrix_apply, φ.map_rel_iff]
  · intro h
    refine ⟨⟨g, fun {u v} ↦ ?_⟩, rfl⟩
    have huv := h u v
    simp only [SimpleGraph.adjMatrix_apply] at huv
    change (if G.Adj (g u) (g v) then (1 : ℂ) else 0) = if G.Adj u v then 1 else 0 at huv
    by_cases h1 : G.Adj (g u) (g v) <;> by_cases h2 : G.Adj u v <;> simp_all

/-- Every automorphism `φ : G ≃g G` commutes with `G.adjMatrix ℂ` via `autPermMatrix`. -/
theorem autPermMatrix_comm_adjMatrix_of_iso (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : G ≃g G) :
    autPermMatrix φ.toEquiv * G.adjMatrix ℂ = G.adjMatrix ℂ * autPermMatrix φ.toEquiv :=
  (lem_aut_iff_commute G φ.toEquiv).mp ⟨φ, rfl⟩

/-- Set-membership form of `lem:aut`: `g` belongs to the commutator set of `G.adjMatrix ℂ` iff `g`
comes from `G ≃g G`. -/
theorem mem_autPermSet_iff_commute (G : SimpleGraph V) [DecidableRel G.Adj] (g : Equiv.Perm V) :
    (∃ φ : G ≃g G, φ.toEquiv = g) ↔
      g ∈ {h : Equiv.Perm V |
        autPermMatrix h * G.adjMatrix ℂ = G.adjMatrix ℂ * autPermMatrix h} :=
  lem_aut_iff_commute G g

/-- **Corollary `cor:J` (`main.tex:271–273`)**: if `G` is regular on nonempty finite `V`, then
`allOnes V ℂ ∈ G.adjacencyAlgebra ℂ` or `allOnes V ℂ ∈ (Gᶜ).adjacencyAlgebra ℂ`. -/
theorem cor_J_allOnes_mem_adjAlgebra_or_compl [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    allOnes V ℂ ∈ G.adjacencyAlgebra ℂ ∨ allOnes V ℂ ∈ (Gᶜ).adjacencyAlgebra ℂ := by
  obtain ⟨k, hk⟩ := hreg
  rcases SimpleGraph.connected_or_connected_compl (G := G) with hG | hGc
  · exact Or.inl ((lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr ⟨hG, k, hk⟩)
  · exact Or.inr ((lem_J_allOnes_mem_adjacencyAlgebra_iff Gᶜ).mpr ⟨hGc, _, hk.compl⟩)

/-- For connected regular `G` on nonempty finite `V`, `Gᶜ` is connected iff
`G.adjacencyAlgebra ℂ = (Gᶜ).adjacencyAlgebra ℂ` (`main.tex:280–283`). -/
theorem compl_connected_iff_adjacencyAlgebra_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    (Gᶜ).Connected ↔ G.adjacencyAlgebra ℂ = (Gᶜ).adjacencyAlgebra ℂ := by
  obtain ⟨k, hk⟩ := hreg
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr ⟨hG, k, hk⟩
  have hcompl_le : (Gᶜ).adjacencyAlgebra ℂ ≤ G.adjacencyAlgebra ℂ := by
    rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      adjMatrix_compl_eq G]
    exact (G.adjacencyAlgebra ℂ).sub_mem
      ((G.adjacencyAlgebra ℂ).sub_mem hJ (G.adjacencyAlgebra ℂ).one_mem)
      (G.adjMatrix_mem_adjacencyAlgebra ℂ)
  constructor
  · intro hGc
    have hJc : allOnes V ℂ ∈ (Gᶜ).adjacencyAlgebra ℂ :=
      (lem_J_allOnes_mem_adjacencyAlgebra_iff Gᶜ).mpr ⟨hGc, _, hk.compl⟩
    have hle : G.adjacencyAlgebra ℂ ≤ (Gᶜ).adjacencyAlgebra ℂ := by
      rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      have hA : G.adjMatrix ℂ = allOnes V ℂ - 1 - (Gᶜ).adjMatrix ℂ := by
        rw [adjMatrix_compl_eq G]; abel
      rw [hA]
      exact ((Gᶜ).adjacencyAlgebra ℂ).sub_mem
        (((Gᶜ).adjacencyAlgebra ℂ).sub_mem hJc ((Gᶜ).adjacencyAlgebra ℂ).one_mem)
        ((Gᶜ).adjMatrix_mem_adjacencyAlgebra ℂ)
    exact le_antisymm hle hcompl_le
  · intro heq
    have hJc : allOnes V ℂ ∈ (Gᶜ).adjacencyAlgebra ℂ := heq ▸ hJ
    exact ((lem_J_allOnes_mem_adjacencyAlgebra_iff Gᶜ).mp hJc).1

/-- For every finite simple graph `G`, `graphCoherentClosure Gᶜ = graphCoherentClosure G`
(`main.tex:295`). -/
theorem graphCoherentClosure_compl (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCoherentClosure Gᶜ = graphCoherentClosure G := by
  refine le_antisymm ?_ ?_
  · rw [graphCoherentClosure_def, matCoherentClosure_le_iff, adjMatrix_compl_eq G]
    exact (graphCoherentClosure G).sub_mem
      ((graphCoherentClosure G).sub_mem (graphCoherentClosure G).allOnes_mem
        (graphCoherentClosure G).one_mem)
      (by rw [graphCoherentClosure_def]; exact self_mem_matCoherentClosure _)
  · rw [graphCoherentClosure_def, matCoherentClosure_le_iff]
    have hA : G.adjMatrix ℂ = allOnes V ℂ - 1 - (Gᶜ).adjMatrix ℂ := by
      rw [adjMatrix_compl_eq G]; abel
    rw [hA]
    exact (graphCoherentClosure Gᶜ).sub_mem
      ((graphCoherentClosure Gᶜ).sub_mem (graphCoherentClosure Gᶜ).allOnes_mem
        (graphCoherentClosure Gᶜ).one_mem)
      (by rw [graphCoherentClosure_def]; exact self_mem_matCoherentClosure _)

omit [DecidableEq V] in
/-- For `k`-regular `G`, `G.adjMatrix ℂ * allOnes V ℂ = (k : ℂ) • allOnes V ℂ`. -/
theorem adjMatrix_mul_allOnes_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℂ * allOnes V ℂ = (k : ℂ) • allOnes V ℂ := by
  ext u v
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, allOnes_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree,
    hreg.degree_eq u]

omit [DecidableEq V] in
/-- For `k`-regular `G`, `allOnes V ℂ * G.adjMatrix ℂ = (k : ℂ) • allOnes V ℂ`. -/
theorem allOnes_mul_adjMatrix_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    allOnes V ℂ * G.adjMatrix ℂ = (k : ℂ) • allOnes V ℂ := by
  ext u v
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, allOnes_apply, one_mul, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  have hfilter : Finset.univ.filter (fun w ↦ G.Adj w v) = G.neighborFinset v := by
    ext w; simp [G.mem_neighborFinset, G.adj_comm]
  rw [Finset.sum_boole, hfilter, G.card_neighborFinset_eq_degree, hreg.degree_eq v]

private lemma graphPatternSubspace_compl_le_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    graphPatternSubspace Gᶜ ≤ graphPatternSubspace G := by
  obtain ⟨k, hk⟩ := hreg
  have hAJ : G.adjMatrix ℂ * allOnes V ℂ = (k : ℂ) • allOnes V ℂ :=
    adjMatrix_mul_allOnes_of_regular hk
  have hJA : allOnes V ℂ * G.adjMatrix ℂ = (k : ℂ) • allOnes V ℂ :=
    allOnes_mul_adjMatrix_of_regular hk
  have hJJ : allOnes V ℂ * allOnes V ℂ = (Fintype.card V : ℂ) • allOnes V ℂ := by
    ext u v; simp [Matrix.mul_apply]
  have hpoly_mul : ∀ M ∈ matPolyAlgebra (G.adjMatrix ℂ),
      ∃ α : ℂ, M * allOnes V ℂ = α • allOnes V ℂ := by
    intro M hM
    rw [matPolyAlgebra_def] at hM
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hM
    · intro X hX; rcases Set.mem_singleton_iff.mp hX with rfl; exact ⟨k, hAJ⟩
    · intro r; refine ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · rintro _ _ _ _ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩; exact ⟨α₁ + α₂, by rw [add_mul, h₁, h₂, add_smul]⟩
    · rintro M₁ M₂ _ _ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩
      exact ⟨α₁ * α₂, by rw [Matrix.mul_assoc, h₂, Matrix.mul_smul, h₁, smul_smul, mul_comm]⟩
  have hpow_compl : ∀ m : ℕ, ∃ (c : ℂ) (M : Matrix V V ℂ),
      M ∈ matPolyAlgebra (G.adjMatrix ℂ) ∧ (Gᶜ.adjMatrix ℂ) ^ m = c • allOnes V ℂ + M := by
    intro m
    induction m with
    | zero => exact ⟨0, 1, (matPolyAlgebra _).one_mem, by simp⟩
    | succ m ih =>
      obtain ⟨c, M, hM, hm⟩ := ih
      obtain ⟨α, hMJ⟩ := hpoly_mul M hM
      let B : Matrix V V ℂ := (-1 : Matrix V V ℂ) - G.adjMatrix ℂ
      have hB : B ∈ matPolyAlgebra (G.adjMatrix ℂ) := by
        dsimp only [B]
        exact (matPolyAlgebra (G.adjMatrix ℂ)).sub_mem
          ((matPolyAlgebra (G.adjMatrix ℂ)).neg_mem (matPolyAlgebra (G.adjMatrix ℂ)).one_mem)
          (self_mem_matPolyAlgebra (G.adjMatrix ℂ))
      have hAc : Gᶜ.adjMatrix ℂ = allOnes V ℂ + B := by
        rw [adjMatrix_compl_eq G]; dsimp only [B]; abel
      have hJB : allOnes V ℂ * B = (-1 - (k : ℂ)) • allOnes V ℂ := by
        dsimp only [B]
        rw [mul_sub, mul_neg, Matrix.mul_one, hJA]
        ext u v; simp
      refine ⟨c * (Fintype.card V : ℂ) + c * (-1 - (k : ℂ)) + α, M * B,
        (matPolyAlgebra _).mul_mem hM hB, ?_⟩
      rw [pow_succ, hm, hAc, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, hJJ, hJB,
        hMJ]
      ext u v; simp; ring
  rw [graphPatternSubspace_def, graphPatternSubspace_def]
  refine patternSubspace_le_of_allOnes_pow_hadamard (allOnes_mem_patternSubspace _) (fun m ↦ ?_)
    (fun _ hM _ hN ↦ hadamard_mem_patternSubspace hM hN)
  obtain ⟨c, M, hM, hm⟩ := hpow_compl m
  rw [hm]
  exact (patternSubspace _).add_mem
    ((patternSubspace _).smul_mem c (allOnes_mem_patternSubspace _))
    (matPolyAlgebra_le_patternSubspace _ hM)

/-- For regular finite graphs `G`, `graphPatternSubspace Gᶜ = graphPatternSubspace G`
(`main.tex:295` repaired). -/
theorem graphPatternSubspace_compl_of_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    graphPatternSubspace Gᶜ = graphPatternSubspace G := by
  obtain ⟨k, hk⟩ := hreg
  refine le_antisymm (graphPatternSubspace_compl_le_of_regular ⟨k, hk⟩) ?_
  have hle := graphPatternSubspace_compl_le_of_regular (G := Gᶜ) ⟨_, hk.compl⟩
  have heq : (Gᶜ)ᶜ.adjMatrix ℂ = G.adjMatrix ℂ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply]
  rwa [graphPatternSubspace_def, heq, ← graphPatternSubspace_def] at hle

/-- Erratum witness for `main.tex:295`: on `Fin 4`, for `G = K_2 ⊔ 2 K_1` (single edge `{0, 1}`),
`(Gᶜ).adjMatrix ℂ ^ 2 ∈ graphPatternSubspace Gᶜ` yet
`(Gᶜ).adjMatrix ℂ ^ 2 ∉ graphPatternSubspace G`, so
`graphPatternSubspace Gᶜ ≠ graphPatternSubspace G`. -/
theorem graphPatternSubspace_compl_counterexample :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromEdgeSet (({s((0 : Fin 4), 1)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))
    ((Gᶜ).adjMatrix ℂ ^ 2 ∈ graphPatternSubspace Gᶜ ∧
      (Gᶜ).adjMatrix ℂ ^ 2 ∉ graphPatternSubspace G) ∧
      graphPatternSubspace Gᶜ ≠ graphPatternSubspace G := by
  intro G
  have hmem : (Gᶜ).adjMatrix ℂ ^ 2 ∈ graphPatternSubspace Gᶜ := by
    rw [graphPatternSubspace_def]
    exact matPolyAlgebra_le_patternSubspace _ (pow_mem (self_mem_matPolyAlgebra _) 2)
  have hzero_col2 : ∀ r : Fin 4, G.adjMatrix ℂ r 2 = 0 := fun r ↦ by
    have hn : ¬ G.Adj r 2 := by
      simp only [G, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_singleton,
        Sym2.eq_iff, ne_eq, not_and]
      intro h; rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd h2 (by decide)
    simp [SimpleGraph.adjMatrix_apply, hn]
  have hzero_col3 : ∀ r : Fin 4, G.adjMatrix ℂ r 3 = 0 := fun r ↦ by
    have hn : ¬ G.Adj r 3 := by
      simp only [G, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_singleton,
        Sym2.eq_iff, ne_eq, not_and]
      intro h; rcases h with ⟨_, h3⟩ | ⟨_, h3⟩ <;> exact absurd h3 (by decide)
    simp [SimpleGraph.adjMatrix_apply, hn]
  have hpow_eq : ∀ k : ℕ, (G.adjMatrix ℂ ^ k) 0 2 = (G.adjMatrix ℂ ^ k) 2 3 := fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hs1 : ∑ r : Fin 4, (G.adjMatrix ℂ ^ m) 0 r * G.adjMatrix ℂ r 2 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hzero_col2 r, mul_zero]
      have hs2 : ∑ r : Fin 4, (G.adjMatrix ℂ ^ m) 2 r * G.adjMatrix ℂ r 3 = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hzero_col3 r, mul_zero]
      rw [hs1, hs2]
  have hfib : paramPolyMatrix (G.adjMatrix ℂ) 0 2 = paramPolyMatrix (G.adjMatrix ℂ) 2 3 :=
    paramPolyMatrix_eq_iff.mpr fun k ↦ hpow_eq (k : ℕ)
  have hGc_adj : ∀ u v : Fin 4,
      (Gᶜ).adjMatrix ℂ u v = if u ≠ v ∧ s(u, v) ≠ s((0 : Fin 4), 1) then 1 else 0 := fun u v ↦ by
    simp only [G, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe, Finset.mem_singleton, not_and]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hs : s(u, v) = s((0 : Fin 4), 1) <;> simp [huv, hs]
  have h02 : ((Gᶜ).adjMatrix ℂ ^ 2) 0 2 = 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [hGc_adj]
    norm_num
  have h23 : ((Gᶜ).adjMatrix ℂ ^ 2) 2 3 = 2 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [hGc_adj]
    norm_num
  have hnot : (Gᶜ).adjMatrix ℂ ^ 2 ∉ graphPatternSubspace G := fun hm ↦ by
    rw [graphPatternSubspace_def, mem_patternSubspace_iff_entry_eq] at hm
    have heq := hm 0 2 2 3 hfib
    rw [h02, h23] at heq
    norm_num at heq
  exact ⟨⟨hmem, hnot⟩, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- **Corollary `cor:comp` (`main.tex:297–299`)**: if `G` is pattern polynomial and `Gᶜ` is
connected, then `Gᶜ` is pattern polynomial and all six algebras and subspaces coincide:
`A(G) = L(G) = CC(G) = A(Gᶜ) = L(Gᶜ) = CC(Gᶜ)`. -/
theorem cor_comp_patternPolynomial_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsPatternPolynomial G) (hGc : Gᶜ.Connected) :
    IsPatternPolynomial Gᶜ ∧
      (G.adjacencyAlgebra ℂ = (Gᶜ).adjacencyAlgebra ℂ ∧
        G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra ∧
        (Gᶜ).adjacencyAlgebra ℂ = (graphCoherentClosure Gᶜ).toSubalgebra) ∧
      ((G.adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace G ∧
        graphPatternSubspace G = (graphCoherentClosure G).toSubmodule ∧
        (graphCoherentClosure G).toSubmodule = ((Gᶜ).adjacencyAlgebra ℂ).toSubmodule ∧
        ((Gᶜ).adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace Gᶜ ∧
        graphPatternSubspace Gᶜ = (graphCoherentClosure Gᶜ).toSubmodule) := by
  have : Nonempty V := hGc.nonempty
  have hAcc : G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra :=
    (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mp hG
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ := by
    rw [hAcc, CoherentAlgebra.mem_toSubalgebra]; exact (graphCoherentClosure G).allOnes_mem
  obtain ⟨hconn, hreg⟩ := (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mp hJ
  have hAA : G.adjacencyAlgebra ℂ = (Gᶜ).adjacencyAlgebra ℂ :=
    (compl_connected_iff_adjacencyAlgebra_eq hconn hreg).mp hGc
  have hCC : graphCoherentClosure Gᶜ = graphCoherentClosure G := graphCoherentClosure_compl G
  have hLL : graphPatternSubspace Gᶜ = graphPatternSubspace G :=
    graphPatternSubspace_compl_of_regular hreg
  have hAcc_c : (Gᶜ).adjacencyAlgebra ℂ = (graphCoherentClosure Gᶜ).toSubalgebra := by
    rw [← hAA, hAcc, hCC]
  have hGpp_c : IsPatternPolynomial Gᶜ :=
    (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure Gᶜ).mpr hAcc_c
  have hAL : (G.adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace G :=
    hG.adjacencyAlgebra_eq_patternSubspace
  have hAL_c : ((Gᶜ).adjacencyAlgebra ℂ).toSubmodule = graphPatternSubspace Gᶜ :=
    hGpp_c.adjacencyAlgebra_eq_patternSubspace
  have hLC : graphPatternSubspace G = (graphCoherentClosure G).toSubmodule := by
    rw [← hAL, hAcc]; rfl
  have hCA_c : (graphCoherentClosure G).toSubmodule = ((Gᶜ).adjacencyAlgebra ℂ).toSubmodule := by
    rw [← hAA, hAcc]; rfl
  have hLC_c : graphPatternSubspace Gᶜ = (graphCoherentClosure Gᶜ).toSubmodule := by
    rw [hLL, hCC, hLC]
  exact ⟨hGpp_c, ⟨hAA, hAcc, hAcc_c⟩, ⟨hAL, hLC, hCA_c, hAL_c, hLC_c⟩⟩

end FiniteGraph
end GraphIntro
end Papers.arxiv_1106_4745
