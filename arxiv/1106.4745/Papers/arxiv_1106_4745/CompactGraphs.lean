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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Compact Graphs and Godsil's Theorem (`arXiv:1106.4745`, §4 Part 2)

Formalizes the compact-graph foundations and Godsil's theorem in Section 4
of A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs* (`arXiv:1106.4745v1`),
under standard Lean axioms (with the `C_6`/`C_6ᶜ` and `L(K_n)` examples in `CycleSixCompact.lean`,
`LineGraphWhitney.lean`, and `LineGraphCompact.lean`):

* `autPermMatrixReal`, `IsCompactGraph`, `convexHull_autPermMatrixReal_eq`,
  `Iso.isCompactGraph_iff`: real permutation matrices and compact graphs.
* `isOrbitPolynomial_of_isCompactGraph`, `godsil_compact_generouslyTransitive_and_permRank`:
  Godsil's Theorem 4.9 and its orbit-polynomial Corollary 4.10, proved via the
  real eigenbasis rank-1 commutators and Lagrange interpolation.

## Source correspondence

* `main.tex` lines 619–637 (Theorem 4.9, Corollary 4.10).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Real Permutation Matrices and Compact Graphs -/

section RealPermAndCompact

section BasicPermReal
variable {V : Type*} [DecidableEq V]

/-- Real left-action permutation matrix `g⁻¹.permMatrix ℝ` matching `autPermMatrix`. -/
def autPermMatrixReal (g : Equiv.Perm V) : Matrix V V ℝ := g⁻¹.permMatrix ℝ

/-- Definitional unfolding of `autPermMatrixReal`. -/
theorem autPermMatrixReal_def (g : Equiv.Perm V) :
    autPermMatrixReal g = g⁻¹.permMatrix ℝ := by rfl

/-- Entrywise formula for `autPermMatrixReal g`: entry `(u, v)` is `1` iff `g v = u`. -/
@[simp] theorem autPermMatrixReal_apply (g : Equiv.Perm V) (u v : V) :
    autPermMatrixReal g u v = if g v = u then 1 else 0 := by
  rw [autPermMatrixReal_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  change (if some (g.symm u) = some v then (1 : ℝ) else 0) = if g v = u then 1 else 0
  by_cases h : g v = u
  · subst h; simp
  · have h' : g.symm u ≠ v := fun hv ↦ h (by rw [← hv, g.apply_symm_apply])
    simp [h, h']

/-- `autPermMatrixReal 1 = 1`. -/
@[simp] theorem autPermMatrixReal_one : autPermMatrixReal (1 : Equiv.Perm V) = 1 := by
  ext u v; simp [Matrix.one_apply, eq_comm]

end BasicPermReal

section FinitePermReal
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `autPermMatrixReal (g₁ * g₂) = autPermMatrixReal g₁ * autPermMatrixReal g₂`. -/
@[simp] theorem autPermMatrixReal_mul (g₁ g₂ : Equiv.Perm V) :
    autPermMatrixReal (g₁ * g₂) = autPermMatrixReal g₁ * autPermMatrixReal g₂ := by
  rw [autPermMatrixReal_def, autPermMatrixReal_def, autPermMatrixReal_def, mul_inv_rev,
    show g₂⁻¹ * g₁⁻¹ = g₁⁻¹.trans g₂⁻¹ from rfl, Equiv.Perm.permMatrix, Equiv.toPEquiv_trans,
    PEquiv.toMatrix_trans]

private lemma autPermMatrixReal_mul_apply (g : Equiv.Perm V) (M : Matrix V V ℝ) (u v : V) :
    (autPermMatrixReal g * M) u v = M (g⁻¹ u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ u)]
  · simp
  · intro w _ hw
    have hne : g w ≠ u := fun h ↦ hw (by rw [← h]; exact (g.symm_apply_apply w).symm)
    simp [hne]
  · simp

private lemma mul_autPermMatrixReal_apply (M : Matrix V V ℝ) (g : Equiv.Perm V) (u v : V) :
    (M * autPermMatrixReal g) u v = M u (g v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g v)]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · simp

/-- `autPermMatrixReal g * M = M * autPermMatrixReal g` iff `∀ u v, M (g u) (g v) = M u v`. -/
theorem autPermMatrixReal_mul_eq_mul_iff {g : Equiv.Perm V} {M : Matrix V V ℝ} :
    autPermMatrixReal g * M = M * autPermMatrixReal g ↔ ∀ u v : V, M (g u) (g v) = M u v := by
  refine ⟨fun h u v ↦ ?_, fun h ↦ Matrix.ext fun u v ↦ ?_⟩
  · have hev := congr_fun (congr_fun h (g u)) v
    rw [autPermMatrixReal_mul_apply, mul_autPermMatrixReal_apply] at hev
    have hgu : g⁻¹ (g u) = u := g.symm_apply_apply u
    rwa [hgu, eq_comm] at hev
  · rw [autPermMatrixReal_mul_apply, mul_autPermMatrixReal_apply, ← h (g⁻¹ u) v]
    have hgu : g (g⁻¹ u) = u := g.apply_symm_apply u
    rw [hgu]

/-- Real permutation commutation characterization of graph automorphisms (`main.tex:259–263`). -/
theorem lem_aut_real_iff_commute (G : SimpleGraph V) [DecidableRel G.Adj] (g : Equiv.Perm V) :
    (∃ φ : G ≃g G, φ.toEquiv = g) ↔
      autPermMatrixReal g * G.adjMatrix ℝ = G.adjMatrix ℝ * autPermMatrixReal g := by
  rw [autPermMatrixReal_mul_eq_mul_iff]
  constructor
  · rintro ⟨φ, rfl⟩ u v
    simp [SimpleGraph.adjMatrix_apply, φ.map_rel_iff]
  · intro h
    refine ⟨⟨g, fun {u v} ↦ ?_⟩, rfl⟩
    have huv := h u v
    simp only [SimpleGraph.adjMatrix_apply] at huv
    change (if G.Adj (g u) (g v) then (1 : ℝ) else 0) = if G.Adj u v then 1 else 0 at huv
    by_cases h1 : G.Adj (g u) (g v) <;> by_cases h2 : G.Adj u v <;> simp_all

omit [Fintype V] in
private lemma autPermMatrixReal_map_eq (g : Equiv.Perm V) :
    (autPermMatrixReal g).map (algebraMap ℝ ℂ) = autPermMatrix g := by
  ext u v; simp only [Matrix.map_apply, autPermMatrixReal_apply, autPermMatrix_apply]
  split_ifs <;> simp

end FinitePermReal

section IsCompactDef

/-- A finite simple graph `G` is *compact* if every doubly stochastic real matrix commuting with
`G.adjMatrix ℝ` belongs to the convex hull of the permutation matrices of `Aut(G)`
(`main.tex:621–623`). -/
def IsCompactGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ M ∈ doublyStochastic ℝ V,
    M * G.adjMatrix ℝ = G.adjMatrix ℝ * M →
    M ∈ convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G}

/-- Definitional unfolding of `IsCompactGraph`. -/
theorem isCompactGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompactGraph G ↔
      ∀ M ∈ doublyStochastic ℝ V,
        M * G.adjMatrix ℝ = G.adjMatrix ℝ * M →
        M ∈ convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G} := by rfl

/-- Characterization of `IsCompactGraph`. -/
@[simp] theorem isCompactGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsCompactGraph G ↔
      ∀ M ∈ doublyStochastic ℝ V,
        M * G.adjMatrix ℝ = G.adjMatrix ℝ * M →
        M ∈ convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G} := by rfl

/-- Under `φ ↦ φ⁻¹`, the convex hulls of `{autPermMatrixReal φ.toEquiv}` and
`{(φ.toEquiv : Equiv.Perm V).permMatrix ℝ}` coincide. -/
theorem convexHull_autPermMatrixReal_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G} =
      convexHull ℝ {Equiv.Perm.permMatrix ℝ φ.toEquiv | φ : G ≃g G} := by
  have hset : {autPermMatrixReal φ.toEquiv | φ : G ≃g G} =
      {Equiv.Perm.permMatrix ℝ φ.toEquiv | φ : G ≃g G} := by
    ext M; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, ?_⟩⟩
    · rw [← hφ, autPermMatrixReal_def]; rfl
    · rw [← hφ, autPermMatrixReal_def]; rfl
  rw [hset]

private lemma isCompactGraph_map {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : SimpleGraph W} [DecidableRel G.Adj] (ψ : H ≃g G) (hH : IsCompactGraph H) :
    IsCompactGraph G := by
  rw [isCompactGraph_iff] at hH ⊢
  intro M hM hcomm
  let eInv : Matrix W W ℝ ≃ₐ[ℝ] Matrix V V ℝ := Matrix.reindexAlgEquiv ℝ ℝ ψ.symm.toEquiv
  let eFwd : Matrix V V ℝ ≃ₐ[ℝ] Matrix W W ℝ := Matrix.reindexAlgEquiv ℝ ℝ ψ.toEquiv
  let N : Matrix V V ℝ := eInv M
  have hN_ds : N ∈ doublyStochastic ℝ V := reindex_mem_doublyStochastic hM
  have hN_adj : eInv (G.adjMatrix ℝ) = H.adjMatrix ℝ := ψ.symm.reindex_adjMatrix ℝ
  have hN_comm : N * H.adjMatrix ℝ = H.adjMatrix ℝ * N := by
    calc N * H.adjMatrix ℝ = eInv M * eInv (G.adjMatrix ℝ) := by rw [hN_adj]
      _ = eInv (M * G.adjMatrix ℝ) := (map_mul eInv M _).symm
      _ = eInv (G.adjMatrix ℝ * M) := by rw [hcomm]
      _ = eInv (G.adjMatrix ℝ) * eInv M := map_mul eInv _ M
      _ = H.adjMatrix ℝ * N := by rw [hN_adj]
  have hN_hull := hH N hN_ds hN_comm
  have hMN : eFwd N = M := by
    ext u v
    simp only [eFwd, N, eInv, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    change M (ψ (ψ.symm u)) (ψ (ψ.symm v)) = M u v
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply]
  rw [← hMN]
  have himg : eFwd '' convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : H ≃g H} =
      convexHull ℝ (eFwd '' {autPermMatrixReal φ.toEquiv | φ : H ≃g H}) :=
    eFwd.toLinearMap.image_convexHull _
  have hmem_img : eFwd N ∈ eFwd '' convexHull ℝ {autPermMatrixReal φ.toEquiv | φ : H ≃g H} :=
    ⟨N, hN_hull, rfl⟩
  rw [himg] at hmem_img
  refine convexHull_mono (fun K hK ↦ ?_) hmem_img
  obtain ⟨K', ⟨φ, rfl⟩, rfl⟩ := hK
  refine ⟨(ψ.symm.trans φ).trans ψ, ?_⟩
  ext u v
  simp only [eFwd, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    autPermMatrixReal_apply]
  have hmem : ((ψ.symm.trans φ).trans ψ).toEquiv v = u ↔ φ.toEquiv (ψ.symm v) = ψ.symm u :=
    ⟨fun h ↦ by simpa using congrArg ψ.symm h, fun h ↦ by simpa using congrArg ψ h⟩
  split_ifs with h1 h2 h2 <;>
    first | rfl | exact absurd (hmem.mp h1) h2 | exact absurd (hmem.mpr h2) h1

/-- Graph isomorphisms preserve the `IsCompactGraph` property. -/
theorem Iso.isCompactGraph_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : SimpleGraph W} [DecidableRel G.Adj] (ψ : H ≃g G) :
    IsCompactGraph H ↔ IsCompactGraph G :=
  ⟨isCompactGraph_map ψ, isCompactGraph_map ψ.symm⟩

end IsCompactDef

end RealPermAndCompact

/-! ### Godsil's Theorem 4.9 and Orbit-Polynomial Corollary 4.10 -/

section GodsilTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma comm_allOnes_of_comm_adjMatrix [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : ∃ k : ℕ, G.IsRegularOfDegree k)
    {M : Matrix V V ℝ} (hcomm : M * G.adjMatrix ℝ = G.adjMatrix ℝ * M) :
    M * allOnes V ℝ = allOnes V ℝ * M := by
  classical
  have hJ : SimpleGraph.allOnesMatrix V ℝ ∈ G.adjacencyAlgebra ℝ :=
    (G.allOnesMatrix_mem_adjacencyAlgebra_iff).mpr ⟨hconn, hreg⟩
  obtain ⟨p, hp⟩ := G.mem_adjacencyAlgebra_iff_exists_polynomial.mp hJ
  have hcomm_poly : ∀ q : ℝ[X],
      M * Polynomial.aeval (G.adjMatrix ℝ) q = Polynomial.aeval (G.adjMatrix ℝ) q * M := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
    | monomial m c =>
      have hpow : ∀ k : ℕ, M * (G.adjMatrix ℝ) ^ k = (G.adjMatrix ℝ) ^ k * M := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ', ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ihk, ← Matrix.mul_assoc]
      simp [Polynomial.aeval_monomial, ← Algebra.smul_def, hpow]
  have hJ_eq : SimpleGraph.allOnesMatrix V ℝ = allOnes V ℝ := rfl
  have hMp := hcomm_poly p
  rwa [hp, hJ_eq] at hMp

private lemma mem_span_autPermMatrixReal_of_comm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcomp : IsCompactGraph G) (hconn : G.Connected) (hreg : ∃ k : ℕ, G.IsRegularOfDegree k)
    {M : Matrix V V ℝ} (hcomm : M * G.adjMatrix ℝ = G.adjMatrix ℝ * M) :
    M ∈ Submodule.span ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G} := by
  have _ : Nonempty V := hconn.nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let S : Set (Matrix V V ℝ) := {autPermMatrixReal φ.toEquiv | φ : G ≃g G}
  have hJ_comm : allOnes V ℝ * G.adjMatrix ℝ = G.adjMatrix ℝ * allOnes V ℝ := by
    have hJ : SimpleGraph.allOnesMatrix V ℝ ∈ G.adjacencyAlgebra ℝ :=
      (G.allOnesMatrix_mem_adjacencyAlgebra_iff).mpr ⟨hconn, hreg⟩
    exact G.mul_comm_of_mem_adjacencyAlgebra hJ (G.adjMatrix_mem_adjacencyAlgebra ℝ)
  let N : Matrix V V ℝ := (n : ℝ)⁻¹ • allOnes V ℝ
  have hN_ds : N ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by dsimp [N]; positivity, fun u ↦ ?_, fun v ↦ ?_⟩
    · simp [N, n]
    · simp [N, n]
  have hN_comm : N * G.adjMatrix ℝ = G.adjMatrix ℝ * N := by
    simp [N, hJ_comm]
  have hhull_span : convexHull ℝ S ⊆ (Submodule.span ℝ S : Set (Matrix V V ℝ)) :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ S).convex
  have hN_span : N ∈ Submodule.span ℝ S :=
    hhull_span ((isCompactGraph_iff.mp hcomp) N hN_ds hN_comm)
  have hJ_span : allOnes V ℝ ∈ Submodule.span ℝ S := by
    have hEq : (n : ℝ) • N = allOnes V ℝ := by simp [N, smul_smul, mul_inv_cancel₀ hn_ne]
    rw [← hEq]; exact Submodule.smul_mem _ _ hN_span
  have hMJ := comm_allOnes_of_comm_adjMatrix hconn hreg hcomm
  let v₀ : V := Classical.arbitrary V
  let c : ℝ := ∑ w : V, M v₀ w
  have hrow : ∀ u : V, ∑ w : V, M u w = c := fun u ↦ by
    have h1 := congr_fun (congr_fun hMJ u) v₀
    have h2 := congr_fun (congr_fun hMJ v₀) v₀
    simp only [Matrix.mul_apply, allOnes_apply, mul_one, one_mul] at h1 h2
    exact h1.trans h2.symm
  have hcol : ∀ v : V, ∑ u : V, M u v = c := fun v ↦ by
    have h1 := congr_fun (congr_fun hMJ v₀) v
    simp only [Matrix.mul_apply, allOnes_apply, mul_one, one_mul] at h1
    exact h1.symm
  let B : ℝ := 1 + (n : ℝ) * ∑ u : V, ∑ v : V, |M u v - c / (n : ℝ)|
  have hB_pos : 0 < B := by
    have hsum_nn : 0 ≤ ∑ u : V, ∑ v : V, |M u v - c / (n : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmul_nn : 0 ≤ (n : ℝ) * ∑ u : V, ∑ v : V, |M u v - c / (n : ℝ)| :=
      mul_nonneg hn_pos.le hsum_nn
    linarith
  let SM : Matrix V V ℝ := N + B⁻¹ • (M - (c / (n : ℝ)) • allOnes V ℝ)
  have hSM_ds : SM ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · have hle_sum : |M u v - c / (n : ℝ)| ≤ ∑ u' : V, ∑ v' : V, |M u' v' - c / (n : ℝ)| :=
        le_trans
          (Finset.single_le_sum (f := fun v' ↦ |M u v' - c / (n : ℝ)|)
            (fun v' _ ↦ abs_nonneg _) (Finset.mem_univ v))
          (Finset.single_le_sum
            (f := fun u' ↦ ∑ v' : V, |M u' v' - c / (n : ℝ)|)
            (fun u' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u))
      have hneg : -(M u v - c / (n : ℝ)) ≤ |M u v - c / (n : ℝ)| := neg_le_abs _
      have hbound : (n : ℝ) * -(M u v - c / (n : ℝ)) ≤ B := by
        calc (n : ℝ) * -(M u v - c / (n : ℝ))
            ≤ (n : ℝ) * ∑ u' : V, ∑ v' : V, |M u' v' - c / (n : ℝ)| :=
              mul_le_mul_of_nonneg_left (hneg.trans hle_sum) hn_pos.le
          _ ≤ B := le_add_of_nonneg_left zero_le_one
      have hnum : 0 ≤ B + (n : ℝ) * (M u v - c / (n : ℝ)) := by linarith
      have hEq : SM u v = (B + (n : ℝ) * (M u v - c / (n : ℝ))) / ((n : ℝ) * B) := by
        simp only [SM, N, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, allOnes_apply,
          smul_eq_mul, mul_one]
        field_simp [hn_ne, hB_pos.ne']
      rw [hEq]; exact div_nonneg hnum (mul_pos hn_pos hB_pos).le
    · simp only [SM, N, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, allOnes_apply,
        smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hrow u]
      have hcn : (n : ℝ) * (c / (n : ℝ)) = c := mul_div_cancel₀ c hn_ne
      simp [n, hcn]
    · simp only [SM, N, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, allOnes_apply,
        smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hcol v]
      have hcn : (n : ℝ) * (c / (n : ℝ)) = c := mul_div_cancel₀ c hn_ne
      simp [n, hcn]
  have hSM_comm : SM * G.adjMatrix ℝ = G.adjMatrix ℝ * SM := by
    simp only [SM, Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, hN_comm, hcomm, hJ_comm]
  have hSM_span : SM ∈ Submodule.span ℝ S :=
    hhull_span ((isCompactGraph_iff.mp hcomp) SM hSM_ds hSM_comm)
  have hM_eq : M = B • (SM - N) + (c / (n : ℝ)) • allOnes V ℝ := by
    simp [SM, smul_smul, mul_inv_cancel₀ hB_pos.ne']
  rw [hM_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ B (Submodule.sub_mem _ hSM_span hN_span))
    (Submodule.smul_mem _ _ hJ_span)

private lemma aeval_mulVec_complex {A : Matrix V V ℂ} {v : V → ℂ} {μ : ℂ}
    (hv : A *ᵥ v = μ • v) (p : ℂ[X]) :
    (Polynomial.aeval A p) *ᵥ v = (Polynomial.eval μ p) • v := by
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_smul]
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, p.coeff i • A ^ i) *ᵥ v =
      ∑ i ∈ s, (p.coeff i • A ^ i) *ᵥ v := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_mulVec, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, hpow, smul_smul]

/-- **Corollary of Godsil's Theorem (`main.tex:633–635`)**: every compact connected regular graph is
an orbit polynomial graph. -/
theorem isOrbitPolynomial_of_isCompactGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcomp : IsCompactGraph G) (hconn : G.Connected)
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    IsOrbitPolynomial G := by
  rw [isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer]
  refine le_antisymm ?_ fun O hO ↦ ?_
  · rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact adjMatrix_mem_graphCentralizerAlgebra G
  · have hO_span : ∀ K ∈ Submodule.span ℝ {autPermMatrixReal φ.toEquiv | φ : G ≃g G},
        O * K.map (algebraMap ℝ ℂ) = K.map (algebraMap ℝ ℂ) * O := fun K hK ↦ by
      induction hK using Submodule.span_induction with
      | mem K hK =>
        obtain ⟨φ, rfl⟩ := hK
        rw [autPermMatrixReal_map_eq]
        exact ((mem_graphCentralizerAlgebra_iff.mp hO) φ).symm
      | zero => simp
      | add K₁ K₂ _ _ ih₁ ih₂ =>
        rw [Matrix.map_add _ (map_add (algebraMap ℝ ℂ)),
          Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
      | smul r K _ ih =>
        have hmap : (r • K).map (algebraMap ℝ ℂ) = (r : ℂ) • K.map (algebraMap ℝ ℂ) := by
          ext u v; simp [Matrix.map_apply]
        rw [hmap, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ih]
    have hO_real : ∀ M : Matrix V V ℝ, M * G.adjMatrix ℝ = G.adjMatrix ℝ * M →
        O * M.map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) * O := fun M hcomm ↦
      hO_span M (mem_span_autPermMatrixReal_of_comm hcomp hconn hreg hcomm)
    have hA : (G.adjMatrix ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let b := hA.eigenvectorBasis
    let ev : V → ℝ := hA.eigenvalues
    let bc (k : V) : V → ℂ := fun x ↦ ((b k x : ℝ) : ℂ)
    let Uℝ : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    have hU := Unitary.mem_iff.mp hA.eigenvectorUnitary.2
    have hU_star : star Uℝ = Uℝᵀ := by ext i j; simp [Uℝ]
    have hUtU : Uℝᵀ * Uℝ = 1 := by rw [← hU_star]; exact hU.1
    have hUUt : Uℝ * Uℝᵀ = 1 := by rw [← hU_star]; exact hU.2
    have hdot_one : ∀ j : V, bc j ⬝ᵥ bc j = 1 := fun j ↦ by
      have hjj := congr_fun (congr_fun hUtU j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
      have hcast := congrArg (algebraMap ℝ ℂ) hjj
      simp only [dotProduct, bc, Matrix.transpose_apply, Uℝ, hA.eigenvectorUnitary_apply,
        map_sum, map_mul, map_one] at hcast ⊢
      exact hcast
    have hcomm_E : ∀ i j : V, ev i = ev j →
        let E : Matrix V V ℝ := Matrix.of fun x y ↦ b i x * b j y
        G.adjMatrix ℝ * E = E * G.adjMatrix ℝ := fun i j hij ↦ by
      ext x y
      have hbi : (G.adjMatrix ℝ *ᵥ ⇑(b i)) x = ev i * b i x := by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (hA.mulVec_eigenvectorBasis i) x
      have hbj : (G.adjMatrix ℝ *ᵥ ⇑(b j)) y = ev j * b j y := by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (hA.mulVec_eigenvectorBasis j) y
      have hsumi : ∑ z, G.adjMatrix ℝ x z * b i z = (G.adjMatrix ℝ *ᵥ ⇑(b i)) x := rfl
      have hsumj : (G.adjMatrix ℝ *ᵥ ⇑(b j)) y = ∑ z, G.adjMatrix ℝ y z * b j z := rfl
      calc (G.adjMatrix ℝ * Matrix.of fun x y ↦ b i x * b j y) x y
          = ∑ z, G.adjMatrix ℝ x z * (b i z * b j y) := by simp [Matrix.mul_apply]
        _ = (∑ z, G.adjMatrix ℝ x z * b i z) * b j y := by
          simp_rw [← mul_assoc]; exact (Finset.sum_mul _ _ _).symm
        _ = (ev i * b i x) * b j y := by rw [hsumi, hbi]
        _ = b i x * (ev j * b j y) := by rw [hij]; ring
        _ = b i x * ∑ z, G.adjMatrix ℝ y z * b j z := by rw [← hsumj, hbj]
        _ = ∑ z, (b i x * b j z) * G.adjMatrix ℝ z y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [(G.isSymm_adjMatrix (α := ℝ)).apply z y]; ring
        _ = (Matrix.of (fun x y ↦ b i x * b j y) * G.adjMatrix ℝ) x y := by simp [Matrix.mul_apply]
    let μ (k : V) : ℂ := bc k ⬝ᵥ (O *ᵥ bc k)
    have hO_eig : ∀ i j : V, ev i = ev j → O *ᵥ bc i = μ j • bc i := fun i j hij ↦ by
      let E : Matrix V V ℝ := Matrix.of fun x y ↦ b i x * b j y
      have hOE := hO_real E (hcomm_E i j hij).symm
      have hEmul : ∀ v : V → ℂ, (E.map (algebraMap ℝ ℂ)) *ᵥ v = (bc j ⬝ᵥ v) • bc i := fun v ↦ by
        ext x; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, E,
          Pi.smul_apply, smul_eq_mul, bc, map_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Complex.coe_algebraMap]; ring
      have h1 := congrArg (fun M ↦ M *ᵥ bc j) hOE
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEmul (bc j), hdot_one j, one_smul,
        hEmul (O *ᵥ bc j)] at h1
      exact h1
    have hμ_eq : ∀ i j : V, ev i = ev j → μ i = μ j := fun i j hij ↦ by
      have hi := hO_eig i i rfl
      have hj := hO_eig i j hij
      have hsub : (μ i - μ j) • bc i = 0 := by rw [sub_smul, ← hi, ← hj, sub_self]
      have hdot := congrArg (· ⬝ᵥ bc i) hsub
      simp only [smul_dotProduct, zero_dotProduct, smul_eq_mul, hdot_one i, mul_one] at hdot
      exact sub_eq_zero.mp hdot
    let imA : Finset ℂ := Finset.univ.image (fun i : V ↦ (ev i : ℂ))
    let r : ℂ → ℂ := fun lam ↦
      if h : ∃ i : V, (ev i : ℂ) = lam then μ h.choose else 0
    let p : ℂ[X] := Lagrange.interpolate imA id r
    have hpeval : ∀ i : V, p.eval (ev i : ℂ) = μ i := fun i ↦ by
      have hi_mem : (ev i : ℂ) ∈ imA := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [show (ev i : ℂ) = id (ev i : ℂ) from rfl,
        Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) hi_mem]
      dsimp only [r]; split_ifs with hex
      · exact hμ_eq _ _ (Complex.ofReal_inj.mp hex.choose_spec)
      · exact absurd ⟨i, rfl⟩ hex
    have hAℂ_eig : ∀ i : V, G.adjMatrix ℂ *ᵥ bc i = (ev i : ℂ) • bc i := fun i ↦ by
      ext x
      have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) := by
        ext u v; simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
      have hbx := congrArg (algebraMap ℝ ℂ) (congr_fun (hA.mulVec_eigenvectorBasis i) x)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hbx
      simpa [hmap, Matrix.mulVec, dotProduct, bc, Pi.smul_apply, smul_eq_mul] using hbx
    let Uℂ : Matrix V V ℂ := Uℝ.map (algebraMap ℝ ℂ)
    have hUUtℂ : Uℂ * Uℂᵀ = 1 := by
      have hm := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hUUt
      rw [Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)] at hm
      exact hm
    have hUcol : ∀ j : V, Uℂ *ᵥ Pi.single j 1 = bc j := fun j ↦ by
      ext x
      have hmap : (Uℝ *ᵥ Pi.single j 1) x = b j x := congr_fun (hA.eigenvectorUnitary_mulVec j) x
      have hcast := congrArg (algebraMap ℝ ℂ) hmap
      simpa [Uℂ, bc, Matrix.mulVec, dotProduct, Pi.single_apply] using hcast
    have heq_mat : Polynomial.aeval (G.adjMatrix ℂ) p = O := by
      have hMU : Polynomial.aeval (G.adjMatrix ℂ) p * Uℂ = O * Uℂ := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUcol j,
          aeval_mulVec_complex (hAℂ_eig j) p, hpeval j, ← hO_eig j j rfl]
      calc Polynomial.aeval (G.adjMatrix ℂ) p
          = Polynomial.aeval (G.adjMatrix ℂ) p * (Uℂ * Uℂᵀ) := by rw [hUUtℂ, Matrix.mul_one]
        _ = (Polynomial.aeval (G.adjMatrix ℂ) p * Uℂ) * Uℂᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = (O * Uℂ) * Uℂᵀ := by rw [hMU]
        _ = O * (Uℂ * Uℂᵀ) := Matrix.mul_assoc _ _ _
        _ = O := by rw [hUUtℂ, Matrix.mul_one]
    rw [G.mem_adjacencyAlgebra_iff_exists_polynomial]
    exact ⟨p, heq_mat⟩

/-- **Godsil's Theorem 4.9 (`main.tex:628–631`)**: if `G` is a compact
connected regular graph with `r` distinct eigenvalues, then `Aut(G)` is generously transitive on
`V` with permutation rank equal to `r = dim_ℂ A(G)`. -/
theorem godsil_compact_generouslyTransitive_and_permRank {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcomp : IsCompactGraph G) (hconn : G.Connected)
    (hreg : ∃ k : ℕ, G.IsRegularOfDegree k) :
    IsGenerouslyTransitive (G ≃g G) V ∧
      permRank (G ≃g G) V = (G.adjMatrix ℂ).charpoly.roots.toFinset.card ∧
      permRank (G ≃g G) V = Module.finrank ℂ (G.adjacencyAlgebra ℂ) := by
  have hOP : IsOrbitPolynomial G := isOrbitPolynomial_of_isCompactGraph hcomp hconn hreg
  have hgt : IsGenerouslyTransitive (G ≃g G) V := by
    rw [isGenerouslyTransitive_iff]
    intro u v
    let ω : Orbital (G ≃g G) V := Quotient.mk (MulAction.orbitRel (G ≃g G) (V × V)) (u, v)
    have hsym : (orbitalAdjMatrix (G ≃g G) V ω).IsSymm :=
      G.isSymm_of_mem_adjacencyAlgebra (isOrbitPolynomial_iff.mp hOP ω)
    have h1 : orbitalAdjMatrix (G ≃g G) V ω u v = 1 := by
      rw [orbitalAdjMatrix_def]
      exact relAdjMatrix_apply_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
    have hvu : orbitalAdjMatrix (G ≃g G) V ω v u = 1 := (hsym.apply u v).trans h1
    have hmem : (v, u) ∈ MulAction.orbitRel.Quotient.orbit ω := by
      rw [orbitalAdjMatrix_def, relAdjMatrix_apply] at hvu
      by_contra hnot
      simp [hnot] at hvu
    obtain ⟨φ, hφ⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem)
    have h1' : φ u = v := congrArg Prod.fst hφ
    have h2' : φ v = u := congrArg Prod.snd hφ
    exact ⟨φ⁻¹, ⟨by change φ⁻¹ u = v; rw [← h2']; simp,
      by change φ⁻¹ v = u; rw [← h1']; simp⟩⟩
  have halg : graphCentralizerAlgebra G = G.adjacencyAlgebra ℂ :=
    ((isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer G).mp hOP).symm
  have hdim : permRank (G ≃g G) V = Module.finrank ℂ (G.adjacencyAlgebra ℂ) := by
    rw [← finrank_graphCentralizerAlgebra_eq_permRank G, halg]
  have heig : permRank (G ≃g G) V = (G.adjMatrix ℂ).charpoly.roots.toFinset.card := by
    rw [hdim, adjacencyAlgebra_eq_matPolyAlgebra]
    exact finrank_matPolyAlgebra_eq_card_eigenvalues_of_isDiagonalizable
      (isDiagonalizable_adjMatrix G)
  exact ⟨hgt, heig, hdim⟩

end GodsilTheorem

end Papers.arxiv_1106_4745
