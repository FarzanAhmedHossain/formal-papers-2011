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
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.Properties

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Papers.arxiv_1106_4745.PatternMatrices

/-!
# Spectral Multiplicities, Biggs's Lemma, and Dimension Bounds (`arXiv:1106.4745`, §3.1, Part II)

Formalizes the eigenvalue-multiplicity results and dimension bounds of Subsection 3.1 of
A. Satyanarayana Reddy and Shashank K. Mehta, *Pattern polynomial graphs* (`arXiv:1106.4745v1`),
together with explicit counterexample witnesses for two spectral source discrepancies, under
standard
Lean axioms (the `A_4` Cayley counterexample to Weichsel's theorem is in
`WeichselCounterexample.lean`):

## Main declarations

* `HasSimpleEigenvalue`, `HasMultipleEigenvalue`,
  `hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt`: real and complex eigenspace criteria
  for multiple eigenvalues.
* `finrank_eigenspace_adjMatrix_complex_eq`, `hasEigenvalue_adjMatrix_complex_imp_real`:
  complexification preserves real eigenspace dimensions and every complex adjacency eigenvalue is
  real.
* `lem_H_biggs`: Biggs's Lemma 3.16 (`main.tex:423–427`) characterizing simple eigenvalues
  of regular vertex-transitive graphs.
* `hasMultipleEigenvalue_of_isVertexTransitive`, `hasMultipleEigenvalue_of_isPatternPolynomial`,
  `hasSimpleEigenvalue_top_fin_one`: multiple-eigenvalue Corollaries 3.17–3.18
  (`main.tex:429–441`) and the `K_1` erratum witness.
* `cor_mul_finrank_le_of_comm`: Corollary 3.19 (`main.tex:445–451`).
* `two_mul_finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd`,
  `finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd`,
  `finrank_adjacencyAlgebra_top_fin_three_erratum_intro`: odd-order `(n + 1) / 2` bound
  (`main.tex:458–464`) and `K_3` witness for the `main.tex:314` introduction typo `(n - 1) / 2`.

## Source correspondence & errata

* `main.tex` lines 310–314, 423–464.
* Erratum (`main.tex:429–441`): both multiple-eigenvalue corollaries exclude only `K_2`,
  omitting `K_1` (`hasSimpleEigenvalue_top_fin_one`).
* Erratum (`main.tex:314`): the subsection summary writes `dim(A(X)) ≤ (n - 1)/2` for odd-order
  pattern polynomial graphs, whereas the proved bound (`main.tex:459`) is `(n + 1)/2`; `K_3`
  attains `dim = 2 > (3 - 1)/2` (`finrank_adjacencyAlgebra_top_fin_three_erratum_intro`).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace Papers.arxiv_1106_4745

/-! ### Simple and Multiple Eigenvalues, Spectral Bridge, and Biggs's Lemma 3.16 -/

section EigenvaluesAndBiggs
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real number `lam` is a *simple eigenvalue* of `G` if the `lam`-eigenspace of
`G.adjMatrix ℝ` has real dimension `1`. -/
def HasSimpleEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : Prop :=
  Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) = 1

/-- Definitional unfolding of `HasSimpleEigenvalue`. -/
theorem hasSimpleEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    HasSimpleEigenvalue G lam ↔
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) = 1 := by
  rfl

/-- Characterization of `HasSimpleEigenvalue`. -/
@[simp] theorem hasSimpleEigenvalue_iff {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} :
    HasSimpleEigenvalue G lam ↔
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) = 1 := by
  rfl

/-- A graph `G` *has a multiple eigenvalue* if some `lam : ℝ` has real eigenspace dimension
at least `2`. -/
def HasMultipleEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ lam : ℝ,
    2 ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam)

/-- Definitional unfolding of `HasMultipleEigenvalue`. -/
theorem hasMultipleEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasMultipleEigenvalue G ↔
      ∃ lam : ℝ,
        2 ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) := by
  rfl

/-- Characterization of `HasMultipleEigenvalue`. -/
@[simp] theorem hasMultipleEigenvalue_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasMultipleEigenvalue G ↔
      ∃ lam : ℝ,
        2 ≤ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) := by
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma adjMatrix_isHermitian (K : Type*) [RCLike K] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.adjMatrix K).IsHermitian := by
  ext u v; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

omit [Fintype V] [DecidableEq V] in
private lemma adjMatrix_complex_eq_map (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℂ = (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) := by
  ext u v; rw [SimpleGraph.adjMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma eigenspace_toLin'_eq_map_toEuclideanLin (K : Type*) [RCLike K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (mu : K) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix K)) mu) =
      Module.finrank K
        (Module.End.eigenspace (Matrix.toEuclideanLin (G.adjMatrix K)) mu) := by
  let e := (WithLp.linearEquiv 2 K (V → K)).symm
  let S₁ := Module.End.eigenspace (Matrix.toLin' (G.adjMatrix K)) mu
  let S₂ := Module.End.eigenspace (Matrix.toEuclideanLin (G.adjMatrix K)) mu
  have hcomm : ∀ v : V → K,
      Matrix.toEuclideanLin (G.adjMatrix K) (e v) =
        e (Matrix.toLin' (G.adjMatrix K) v) := fun v ↦ rfl
  let eqv : S₁ ≃ₗ[K] S₂ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [hcomm, hv, map_smul]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        apply e.injective
        rw [← hcomm, e.apply_symm_apply, hw, map_smul, e.apply_symm_apply]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_add' := fun ⟨u, _⟩ ⟨v, _⟩ ↦ Subtype.ext (e.map_add u v)
      map_smul' := fun c ⟨v, _⟩ ↦ Subtype.ext (e.map_smul c v) }
  exact eqv.finrank_eq

private lemma finrank_eigenspace_adjMatrix_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        (adjMatrix_isHermitian ℝ G).eigenvalues₀ i = lam).card := by
  rw [eigenspace_toLin'_eq_map_toEuclideanLin ℝ G lam]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (adjMatrix_isHermitian ℝ G)
  exact (hT.card_filter_eigenvalues_eq finrank_euclideanSpace lam).symm

/-- For every real `lam`, the complex `lam`-eigenspace of `G.adjMatrix ℂ` has the same dimension as
the real `lam`-eigenspace of `G.adjMatrix ℝ`. -/
theorem finrank_eigenspace_adjMatrix_complex_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℂ)) (lam : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) := by
  let ER := Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam
  let EC := Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℂ)) (lam : ℂ)
  have hofReal : ∀ v : V → ℝ, v ∈ ER → (fun y ↦ (v y : ℂ)) ∈ EC := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    ext x
    have hx := congr_fun hv x
    change ∑ y : V, G.adjMatrix ℝ x y * v y = lam * v x at hx
    change ∑ y : V, G.adjMatrix ℂ x y * (v y : ℂ) = (lam : ℂ) * (v x : ℂ)
    rw [adjMatrix_complex_eq_map]
    simp only [Matrix.map_apply, Complex.coe_algebraMap]
    calc ∑ y : V, ((G.adjMatrix ℝ x y : ℝ) : ℂ) * (v y : ℂ)
        = ((∑ y : V, G.adjMatrix ℝ x y * v y : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      _ = ((lam * v x : ℝ) : ℂ) := congrArg Complex.ofReal hx
      _ = (lam : ℂ) * (v x : ℂ) := Complex.ofReal_mul lam (v x)
  have hre : ∀ v : V → ℂ, v ∈ EC → (fun y ↦ (v y).re) ∈ ER := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    ext x
    have hx := congr_fun hv x
    change ∑ y : V, G.adjMatrix ℂ x y * v y = (lam : ℂ) * v x at hx
    have hre_x := congrArg Complex.re hx
    change ∑ y : V, G.adjMatrix ℝ x y * (v y).re = lam * (v x).re
    rw [adjMatrix_complex_eq_map] at hre_x
    simp only [Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_x
    exact hre_x
  have him : ∀ v : V → ℂ, v ∈ EC → (fun y ↦ (v y).im) ∈ ER := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    ext x
    have hx := congr_fun hv x
    change ∑ y : V, G.adjMatrix ℂ x y * v y = (lam : ℂ) * v x at hx
    have him_x := congrArg Complex.im hx
    change ∑ y : V, G.adjMatrix ℝ x y * (v y).im = lam * (v x).im
    rw [adjMatrix_complex_eq_map] at him_x
    simp only [Matrix.map_apply, Complex.coe_algebraMap, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_x
    exact him_x
  let b := Module.finBasis ℝ ER
  let bC : Fin (Module.finrank ℝ ER) → EC := fun i ↦
    ⟨fun y ↦ ((b i : V → ℝ) y : ℂ), hofReal (b i : V → ℝ) (b i).2⟩
  have hbC_li : LinearIndependent ℂ bC := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpt : ∀ x : V, ∑ j : Fin (Module.finrank ℝ ER),
        c j * ((b j : V → ℝ) x : ℂ) = 0 := fun x ↦ by
      have hval := congrArg (fun f : EC ↦ (f : V → ℂ) x) hc
      simpa [bC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
    have hre0 : ∑ j, (c j).re • b j = 0 := by
      ext x
      have hx := congrArg Complex.re (hpt x)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    have him0 : ∑ j, (c j).im • b j = 0 := by
      ext x
      have hx := congrArg Complex.im (hpt x)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    have hcr := Fintype.linearIndependent_iff.mp b.linearIndependent _ hre0 i
    have hci := Fintype.linearIndependent_iff.mp b.linearIndependent _ him0 i
    exact Complex.ext hcr hci
  have hbC_span : ⊤ ≤ Submodule.span ℂ (Set.range bC) := by
    intro v _
    let vre : ER := ⟨fun y ↦ ((v : V → ℂ) y).re, hre (v : V → ℂ) v.2⟩
    let vim : ER := ⟨fun y ↦ ((v : V → ℂ) y).im, him (v : V → ℂ) v.2⟩
    have hv_eq : v = ∑ i, (((b.repr vre i : ℝ) : ℂ) +
        Complex.I * ((b.repr vim i : ℝ) : ℂ)) • bC i := by
      ext x
      have hx1 : ((v : V → ℂ) x).re = ∑ i, b.repr vre i * (b i : V → ℝ) x := by
        have h1 := congrArg (fun f : ER ↦ (f : V → ℝ) x) (b.sum_repr vre)
        rw [Submodule.coe_sum, Finset.sum_apply] at h1
        simpa only [vre, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using h1.symm
      have hx2 : ((v : V → ℂ) x).im = ∑ i, b.repr vim i * (b i : V → ℝ) x := by
        have h2 := congrArg (fun f : ER ↦ (f : V → ℝ) x) (b.sum_repr vim)
        rw [Submodule.coe_sum, Finset.sum_apply] at h2
        simpa only [vim, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using h2.symm
      have hvx : (v : V → ℂ) x =
          (((v : V → ℂ) x).re : ℂ) + (((v : V → ℂ) x).im : ℂ) * Complex.I :=
        (Complex.re_add_im ((v : V → ℂ) x)).symm
      rw [hvx, hx1, hx2]
      simp only [bC, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bC_basis : Module.Basis (Fin (Module.finrank ℝ ER)) ℂ EC :=
    Module.Basis.mk hbC_li hbC_span
  rw [Module.finrank_eq_card_basis bC_basis, Fintype.card_fin]

/-- Every complex eigenvalue of `G.adjMatrix ℂ` is real. -/
theorem hasEigenvalue_adjMatrix_complex_imp_real (G : SimpleGraph V) [DecidableRel G.Adj]
    {mu : ℂ} (hmu : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) mu) :
    ∃ lam : ℝ, (lam : ℂ) = mu := by
  have hT_C := Matrix.isSymmetric_toEuclideanLin_iff.mpr (adjMatrix_isHermitian ℂ G)
  have hconj : star mu = mu := by
    let e := (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm
    obtain ⟨v, hv, hne⟩ := hmu.exists_hasEigenvector
    have hv' : Module.End.HasEigenvalue (Matrix.toEuclideanLin (G.adjMatrix ℂ)) mu :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        exact congrArg e hv, fun h0 ↦ hne (e.injective (h0.trans (map_zero e).symm))⟩
    exact hT_C.conj_eigenvalue_eq_self hv'
  exact ⟨mu.re, Complex.ext rfl (by
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith)⟩

/-- A finite simple graph has a multiple eigenvalue iff `dim_ℂ (G.adjacencyAlgebra ℂ) < |V|`. -/
theorem hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasMultipleEigenvalue G ↔ Module.finrank ℂ (G.adjacencyAlgebra ℂ) < Fintype.card V := by
  let hA_R := adjMatrix_isHermitian ℝ G
  let f : Fin (Fintype.card V) → ℝ := hA_R.eigenvalues₀
  have hchar : (G.adjMatrix ℂ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f i : ℂ)) := by
    rw [adjMatrix_complex_eq_map, Matrix.charpoly_map, hA_R.charpoly_eq, Polynomial.map_prod]
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    refine Fintype.prod_equiv e _ _ fun x ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hroots : (G.adjMatrix ℂ).charpoly.roots.toFinset =
      (Finset.univ.image f).map ⟨algebraMap ℝ ℂ, Complex.ofReal_injective⟩ := by
    rw [hchar, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    ext z
    simp [eq_comm]
  have hfin : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = (Finset.univ.image f).card := by
    rw [adjacencyAlgebra_eq_matPolyAlgebra,
      finrank_matPolyAlgebra_eq_card_eigenvalues_of_isDiagonalizable
        (isDiagonalizable_adjMatrix G),
      hroots, Finset.card_map]
  rw [hasMultipleEigenvalue_iff, hfin]
  constructor
  · rintro ⟨lam, hlam⟩
    rw [finrank_eigenspace_adjMatrix_eq_card_filter] at hlam
    let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ f i = lam
    have hS : 2 ≤ S.card := hlam
    have himg : (Finset.univ.image f).card ≤ (Finset.univ \ S).card + 1 := by
      have hsub : Finset.univ.image f ⊆ insert lam ((Finset.univ \ S).image f) := by
        intro mu hmu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmu
        by_cases hi : i ∈ S
        · rw [Finset.mem_insert]; exact Or.inl (Finset.mem_filter.mp hi).2
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ i, hi⟩))
      calc (Finset.univ.image f).card
          ≤ (insert lam ((Finset.univ \ S).image f)).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ \ S).image f).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ \ S).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hsdiff : (Finset.univ \ S).card + S.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin]
    calc (Finset.univ.image f).card
        ≤ (Finset.univ \ S).card + 1 := himg
      _ < (Finset.univ \ S).card + S.card :=
          Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hS) _
      _ = Fintype.card V := hsdiff
  · intro hlt
    by_contra! hall
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin (Fintype.card V))) := fun i _ j _ heq ↦ by
      have hcard := hall (f i)
      rw [finrank_eigenspace_adjMatrix_eq_card_filter G (f i)] at hcard
      change (Finset.univ.filter fun k ↦ f k = f i).card < 2 at hcard
      have hi : i ∈ Finset.univ.filter fun k ↦ f k = f i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hj : j ∈ Finset.univ.filter fun k ↦ f k = f i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩
      by_contra hne
      have h2 : 2 ≤ (Finset.univ.filter fun k ↦ f k = f i).card :=
        Finset.one_lt_card.mpr ⟨i, hi, j, hj, hne⟩
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_fin] at hlt
    exact Nat.lt_irrefl _ hlt

/-- **Biggs's Lemma 3.16 (`main.tex:423–427`)**: if `G` is `k`-regular, vertex-transitive,
and `lam` is a simple eigenvalue of `G`, then `lam = k` when `|V|` is odd, and
`lam = 2 * α - k` for some integer `0 ≤ α ≤ k` when `|V|` is even. -/
theorem lem_H_biggs (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hvt : G.IsVertexTransitive)
    {lam : ℝ} (hlam : HasSimpleEigenvalue G lam) :
    (Odd (Fintype.card V) → lam = k) ∧
      (Even (Fintype.card V) → ∃ α : ℕ, α ≤ k ∧ lam = 2 * (α : ℝ) - k) := by
  rw [hasSimpleEigenvalue_iff] at hlam
  let E := Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam
  obtain ⟨⟨x, hxE⟩, hx0_sub, hspan⟩ := finrank_eq_one_iff'.mp hlam
  have hx0 : x ≠ 0 := fun h ↦ hx0_sub (Subtype.ext h)
  have hex : ∃ u₀ : V, x u₀ ≠ 0 := by
    by_contra! h0
    exact hx0 (funext h0)
  obtain ⟨u₀, hu₀⟩ := hex
  let z : V → ℝ := (x u₀)⁻¹ • x
  have hzE : z ∈ E := E.smul_mem _ hxE
  have hz_eig : G.adjMatrix ℝ *ᵥ z = lam • z := Module.End.mem_eigenspace_iff.mp hzE
  have hzu₀ : z u₀ = 1 := by simp [z, hu₀]
  have hz_span : ∀ y ∈ E, ∃ c : ℝ, y = c • z := fun y hy ↦ by
    obtain ⟨c, hc⟩ := hspan ⟨y, hy⟩
    have hcy : c • x = y := congrArg Subtype.val hc
    refine ⟨c * x u₀, ?_⟩
    dsimp only [z]
    rw [← hcy, smul_smul, mul_assoc, mul_inv_cancel₀ hu₀, mul_one]
  have hauto_eig : ∀ φ : G ≃g G, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ v : V, z (φ v) = c * z v := by
    intro φ
    let y : V → ℝ := fun v ↦ z (φ v)
    have hyE : y ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      ext u
      change (G.adjMatrix ℝ *ᵥ y) u = lam * y u
      calc (G.adjMatrix ℝ *ᵥ y) u
          = ∑ v : V, G.adjMatrix ℝ u v * z (φ v) := rfl
        _ = ∑ v : V, G.adjMatrix ℝ (φ u) (φ v) * z (φ v) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [SimpleGraph.adjMatrix_apply, φ.map_adj_iff]
        _ = ∑ w : V, G.adjMatrix ℝ (φ u) w * z w :=
            Equiv.sum_comp φ.toEquiv (fun w ↦ G.adjMatrix ℝ (φ u) w * z w)
        _ = (G.adjMatrix ℝ *ᵥ z) (φ u) := rfl
        _ = lam * y u := by rw [hz_eig]; rfl
    obtain ⟨c, hc⟩ := hz_span y hyE
    have hnorm : ∑ v : V, z v ^ 2 = c ^ 2 * ∑ v : V, z v ^ 2 := by
      calc ∑ v : V, z v ^ 2
          = ∑ v : V, y v ^ 2 := (Equiv.sum_comp φ.toEquiv (fun w ↦ z w ^ 2)).symm
        _ = ∑ v : V, (c * z v) ^ 2 := Finset.sum_congr rfl fun v _ ↦ by
            have hv := congr_fun hc v; simp only [Pi.smul_apply, smul_eq_mul] at hv; rw [hv]
        _ = c ^ 2 * ∑ v : V, z v ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hpos : 0 < ∑ v : V, z v ^ 2 := by
      have hterm : z u₀ ^ 2 ≤ ∑ v : V, z v ^ 2 :=
        Finset.single_le_sum (fun v _ ↦ sq_nonneg (z v)) (Finset.mem_univ u₀)
      rw [hzu₀, one_pow] at hterm; linarith
    have hc2 : c ^ 2 = 1 := by
      have hmul : (c ^ 2 - 1) * ∑ v : V, z v ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
    exact ⟨c, sq_eq_one_iff.mp hc2, fun v ↦ congr_fun hc v⟩
  have hz_pm : ∀ v : V, z v = 1 ∨ z v = -1 := fun v ↦ by
    obtain ⟨φ, hφ⟩ := hvt u₀ v
    obtain ⟨c, hc, hcz⟩ := hauto_eig φ
    have hzv := hcz u₀
    rw [hφ, hzu₀, mul_one] at hzv
    rwa [hzv]
  let S_pos : Finset V := G.neighborFinset u₀ |>.filter fun v ↦ z v = 1
  let α : ℕ := S_pos.card
  have hα_le : α ≤ k := by
    calc α ≤ (G.neighborFinset u₀).card := Finset.card_filter_le _ _
      _ = k := by rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u₀]
  have hlam_eq : lam = 2 * (α : ℝ) - k := by
    have hrow : lam = ∑ v ∈ G.neighborFinset u₀, z v := by
      have hu := congr_fun hz_eig u₀
      simp only [Pi.smul_apply, smul_eq_mul, hzu₀, mul_one] at hu
      rw [← hu]
      change ∑ v : V, G.adjMatrix ℝ u₀ v * z v = _
      simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
      have hnf : G.neighborFinset u₀ = Finset.univ.filter fun v ↦ G.Adj u₀ v := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hnf, ← Finset.sum_filter]
    have hsplit : ∑ v ∈ G.neighborFinset u₀, z v =
        ∑ v ∈ S_pos, z v + ∑ v ∈ G.neighborFinset u₀ \ S_pos, z v := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun v ↦ z v = 1) (G.neighborFinset u₀)),
        add_comm]
    have hs1 : ∑ v ∈ S_pos, z v = (α : ℝ) := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ G.neighborFinset u₀ \ S_pos, z v = -((k - α : ℕ) : ℝ) := by
      have hneg : ∀ v ∈ G.neighborFinset u₀ \ S_pos, z v = -1 := fun v hv ↦ by
        rcases Finset.mem_sdiff.mp hv with ⟨hmem, hnot⟩
        exact (hz_pm v).resolve_left fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hmem, h1⟩)
      rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), G.card_neighborFinset_eq_degree,
        hreg.degree_eq u₀]
    rw [hrow, hsplit, hs1, hs2, Nat.cast_sub hα_le]
    ring
  refine ⟨fun hodd ↦ ?_, fun _ ↦ ⟨α, hα_le, hlam_eq⟩⟩
  have hall1 : ∀ v : V, z v = 1 := fun v ↦ by
    by_contra hv1
    have hv_neg : z v = -1 := (hz_pm v).resolve_left hv1
    obtain ⟨φ, hφ⟩ := hvt u₀ v
    obtain ⟨c, _, hcz⟩ := hauto_eig φ
    have hcu : c = -1 := by
      have h0 := hcz u₀
      rw [hφ, hzu₀, mul_one, hv_neg] at h0
      exact h0.symm
    let A := Finset.univ.filter fun w : V ↦ z w = 1
    let B := Finset.univ.filter fun w : V ↦ z w = -1
    have hbij : A.card = B.card := by
      refine Finset.card_bij (fun w _ ↦ φ w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ φ.injective h)
        (fun w hw ↦ ?_)
      · rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, by rw [hcz w, hcu, hw.2]; ring⟩
      · refine ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply w⟩
        have h0 := hcz (φ.symm w)
        rw [φ.apply_symm_apply, hcu, (Finset.mem_filter.mp hw).2] at h0
        linarith
    have huniv : A ∪ B = Finset.univ := by
      ext w
      dsimp only [A, B]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hz_pm w
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 hm1 ↦ by linarith
    have hcard : Fintype.card V = 2 * A.card := by
      rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]
    exact absurd (hcard ▸ even_two_mul A.card) (Nat.not_even_iff_odd.mpr hodd)
  have hS_full : S_pos = G.neighborFinset u₀ := by
    ext v; simp [S_pos, hall1]
  have hα_eq : α = k := by
    dsimp only [α]; rw [hS_full, G.card_neighborFinset_eq_degree, hreg.degree_eq u₀]
  rw [hlam_eq, hα_eq]
  ring

end EigenvaluesAndBiggs

/-! ### Multiple-Eigenvalue Corollaries, `cor:mul`, and Odd-Order Bound -/

section CorollariesAndOddBound
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma isRegular_of_isVertexTransitive [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hvt : G.IsVertexTransitive) :
    ∃ k : ℕ, G.IsRegularOfDegree k := by
  let u₀ := Classical.arbitrary V
  refine ⟨G.degree u₀, fun v ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hvt u₀ v
  rw [← hφ, φ.degree_eq u₀]

/-- Every vertex-transitive graph on `|V| ≥ 2` vertices not isomorphic to `K_2` has at least one
multiple eigenvalue (`main.tex:429–431`, repaired to exclude `K_1`). -/
theorem hasMultipleEigenvalue_of_isVertexTransitive (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hvt : G.IsVertexTransitive)
    (hnK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
    HasMultipleEigenvalue G := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, hreg⟩ := isRegular_of_isVertexTransitive G hvt
  have hkle : k ≤ Fintype.card V - 1 := by
    let u₀ := Classical.arbitrary V
    have hlt := G.degree_lt_card_verts u₀
    rw [hreg.degree_eq u₀] at hlt; omega
  rcases eq_or_lt_of_le hkle with htop_deg | hk_lt
  · have htop : G = ⊤ := by
      ext u v; refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
      have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
        rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u, htop_deg,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      rw [← G.mem_neighborFinset, heq]
      exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    by_cases hc2 : Fintype.card V = 2
    · exfalso; apply hnK2
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
      exact ⟨{ toEquiv := e, map_rel_iff' := by intro a b; rw [htop]; simp [e.apply_eq_iff_eq] }⟩
    · have hc3 : 3 ≤ Fintype.card V := by omega
      have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rw [hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt]
      have hmat : G.adjMatrix ℂ = (⊤ : SimpleGraph V).adjMatrix ℂ := by
        ext u v; simp [SimpleGraph.adjMatrix_apply, htop]
      have h2 : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = 2 := by
        rw [SimpleGraph.adjacencyAlgebra_def, hmat, ← SimpleGraph.adjacencyAlgebra_def]
        exact SimpleGraph.finrank_adjacencyAlgebra_top ℂ
      omega
  · by_contra hno
    let f : Fin (Fintype.card V) → ℝ := (adjMatrix_isHermitian ℝ G).eigenvalues₀
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hle := not_exists.mp (hasMultipleEigenvalue_iff.not.mp hno) (f i)
      rw [finrank_eigenspace_adjMatrix_eq_card_filter] at hle
      change ¬ 2 ≤ (Finset.univ.filter fun m ↦ f m = f i).card at hle
      have h2 : 2 ≤ (Finset.univ.filter fun m ↦ f m = f i).card :=
        Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩, hne⟩
      omega
    have hsimple : ∀ i : Fin (Fintype.card V), HasSimpleEigenvalue G (f i) := fun i ↦ by
      rw [hasSimpleEigenvalue_iff, finrank_eigenspace_adjMatrix_eq_card_filter]
      change (Finset.univ.filter fun m ↦ f m = f i).card = 1
      have heq : (Finset.univ.filter fun m ↦ f m = f i) = {i} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hm ↦ hinj hm, fun hm ↦ hm ▸ rfl⟩
      rw [heq, Finset.card_singleton]
    rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
    · have himg : Finset.univ.image f ⊆
          (Finset.range (k + 1)).image (fun α : ℕ ↦ 2 * (α : ℝ) - k) := by
        intro mu hmu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmu
        obtain ⟨α, hα, hfeq⟩ := (lem_H_biggs G hreg hvt (hsimple i)).2 heven
        exact Finset.mem_image.mpr ⟨α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα), hfeq.symm⟩
      have hcard_le : Fintype.card V ≤ k + 1 := by
        calc Fintype.card V = (Finset.univ : Finset (Fin (Fintype.card V))).card :=
            (Finset.card_fin _).symm
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ ((Finset.range (k + 1)).image (fun α : ℕ ↦ 2 * (α : ℝ) - k)).card :=
              Finset.card_le_card himg
          _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
          _ = k + 1 := Finset.card_range (k + 1)
      omega
    · let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
      let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
      have heq0 := (lem_H_biggs G hreg hvt (hsimple i₀)).1 hodd
      have heq1 := (lem_H_biggs G hreg hvt (hsimple i₁)).1 hodd
      have hij : (0 : ℕ) = 1 := congrArg Fin.val (hinj (heq0.trans heq1.symm))
      exact absurd hij (by decide)

private lemma row_sum_eq_of_mem_adjacencyAlgebra {G : SimpleGraph V}
    [DecidableRel G.Adj] (hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ)
    {M : Matrix V V ℂ} (hM : M ∈ G.adjacencyAlgebra ℂ) (u v : V) :
    ∑ w : V, M u w = ∑ w : V, M v w := by
  have hsym : M.IsSymm := G.isSymm_of_mem_adjacencyAlgebra hM
  have hcomm := congr_fun (congr_fun (G.mul_comm_of_mem_adjacencyAlgebra hM hJ) u) v
  simp only [Matrix.mul_apply, allOnes_apply, mul_one, one_mul] at hcomm
  exact hcomm.trans (Finset.sum_congr rfl fun w _ ↦ hsym.apply v w)

/-- Every pattern polynomial graph on `|V| ≥ 2` vertices not isomorphic to `K_2` has at least
one multiple eigenvalue (`main.tex:429–441`, repaired to exclude `K_1`). -/
theorem hasMultipleEigenvalue_of_isPatternPolynomial (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (hPP : IsPatternPolynomial G)
    (hnK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
    HasMultipleEigenvalue G := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hno
  have hlt_not : ¬ Module.finrank ℂ (G.adjacencyAlgebra ℂ) < Fintype.card V :=
    fun hlt ↦ hno ((hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt G).mpr hlt)
  have hfr_eq : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = Fintype.card V :=
    le_antisymm (G.finrank_adjacencyAlgebra_le_card ℂ) (not_lt.mp hlt_not)
  have hcard_P : (graphPatternMatrices G).card = Fintype.card V := by
    rw [graphPatternMatrices_def, ← finrank_patternSubspace_eq_card, ← graphPatternSubspace_def,
      ← hPP.adjacencyAlgebra_eq_patternSubspace, Subalgebra.finrank_toSubmodule, hfr_eq]
  have hJ : allOnes V ℂ ∈ G.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff G).mpr (lem_pp_connected_and_regular G hPP)
  let u₀ := Classical.arbitrary V
  let rowCard (P : Matrix V V ℂ) (u : V) : ℕ := (Finset.univ.filter fun v ↦ P u v = 1).card
  have hrow_nat : ∀ P ∈ graphPatternMatrices G, ∀ u : V,
      ∑ v : V, P u v = (rowCard P u : ℂ) := fun P hP u ↦ by
    have hzo := isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hP)
    rw [isZeroOneMatrix_iff] at hzo
    dsimp only [rowCard]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases hzo u v with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpos_row : ∀ P ∈ graphPatternMatrices G, 1 ≤ rowCard P u₀ := fun P hP ↦ by
    have hPm := graphPatternMatrices_def G ▸ hP
    obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero
      (isZeroOneMatrix_of_mem_patternMatrixFinset hPm)
      (ne_zero_of_mem_patternMatrixFinset hPm)
    have hrow := row_sum_eq_of_mem_adjacencyAlgebra hJ ((isPatternPolynomial_iff.mp hPP) P hP) u₀ x
    rw [hrow_nat P hP u₀, hrow_nat P hP x] at hrow
    have hceq : rowCard P u₀ = rowCard P x := by exact_mod_cast hrow
    rw [hceq]
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
  have hsum_P : ∑ P ∈ graphPatternMatrices G, rowCard P u₀ = Fintype.card V := by
    have hC : ((∑ P ∈ graphPatternMatrices G, rowCard P u₀ : ℕ) : ℂ) = (Fintype.card V : ℂ) := by
      rw [Nat.cast_sum]
      calc ∑ P ∈ graphPatternMatrices G, (rowCard P u₀ : ℂ)
          = ∑ P ∈ graphPatternMatrices G, ∑ v : V, P u₀ v :=
            Finset.sum_congr rfl fun P hP ↦ (hrow_nat P hP u₀).symm
        _ = ∑ v : V, (∑ P ∈ graphPatternMatrices G, P) u₀ v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.sum_apply]
        _ = ∑ _ : V, (1 : ℂ) := by
            rw [graphPatternMatrices_def, sum_patternMatrixFinset_eq_allOnes]; simp
        _ = (Fintype.card V : ℂ) := by simp
    exact_mod_cast hC
  have hall_one : ∀ P ∈ graphPatternMatrices G, rowCard P u₀ = 1 := fun P₀ hP₀ ↦ by
    by_contra hne1
    have hgt : 1 < rowCard P₀ u₀ := Nat.lt_of_le_of_ne (hpos_row P₀ hP₀) (Ne.symm hne1)
    have hlt : (graphPatternMatrices G).card < ∑ P ∈ graphPatternMatrices G, rowCard P u₀ := by
      calc (graphPatternMatrices G).card
          = ∑ _ ∈ graphPatternMatrices G, 1 := by simp
        _ < ∑ P ∈ graphPatternMatrices G, rowCard P u₀ :=
            Finset.sum_lt_sum (fun P hP ↦ hpos_row P hP) ⟨P₀, hP₀, hgt⟩
    omega
  have hall_row_one : ∀ P ∈ graphPatternMatrices G, ∀ u : V, rowCard P u = 1 := fun P hP u ↦ by
    have hrow := row_sum_eq_of_mem_adjacencyAlgebra hJ ((isPatternPolynomial_iff.mp hPP) P hP) u u₀
    rw [hrow_nat P hP u, hrow_nat P hP u₀] at hrow
    have hceq : rowCard P u = rowCard P u₀ := by exact_mod_cast hrow
    rw [hceq, hall_one P hP]
  have hperm_of_P : ∀ P ∈ graphPatternMatrices G,
      ∃ g : Equiv.Perm V, P = autPermMatrix g := fun P hP ↦ by
    have hsym : P.IsSymm := G.isSymm_of_mem_adjacencyAlgebra ((isPatternPolynomial_iff.mp hPP) P hP)
    have hzo := isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hP)
    have hex : ∀ v : V, ∃! u : V, P u v = 1 := fun v ↦ by
      have hc : (Finset.univ.filter fun u ↦ P v u = 1).card = 1 := hall_row_one P hP v
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      refine ⟨u, ?_, fun u' hu' ↦ ?_⟩
      · have hm : u ∈ Finset.univ.filter fun w ↦ P v w = 1 := hu ▸ Finset.mem_singleton_self u
        exact (hsym.apply u v).symm.trans (Finset.mem_filter.mp hm).2
      · have hm : u' ∈ Finset.univ.filter fun w ↦ P v w = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u', (hsym.apply u' v).trans hu'⟩
        rw [hu] at hm; exact Finset.mem_singleton.mp hm
    let fn : V → V := fun v ↦ (hex v).choose
    have hfn_spec : ∀ v : V, P (fn v) v = 1 := fun v ↦ (hex v).choose_spec.1
    have hfn_uniq : ∀ u v : V, P u v = 1 → fn v = u := fun u v huv ↦
      ((hex v).choose_spec.2 u huv).symm
    have hfn_inj : Function.Injective fn := fun v₁ v₂ heq ↦ by
      have hc1 := hall_row_one P hP (fn v₁)
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hm1 : v₁ ∈ Finset.univ.filter fun w ↦ P (fn v₁) w = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hfn_spec v₁⟩
      have hm2 : v₂ ∈ Finset.univ.filter fun w ↦ P (fn v₁) w = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, heq ▸ hfn_spec v₂⟩
      rw [hw] at hm1 hm2
      exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
    let g : Equiv.Perm V := Equiv.ofBijective fn
      ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
    refine ⟨g, Matrix.ext fun u v ↦ ?_⟩
    rw [autPermMatrix_apply]
    by_cases hgv : g v = u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgv h]
      exact hgv ▸ hfn_spec v
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgv]
      exact (hzo u v).resolve_right fun h1 ↦ hgv (hfn_uniq u v h1)
  have hvt : G.IsVertexTransitive := fun u v ↦ by
    have hsum1 : (∑ P ∈ graphPatternMatrices G, P) v u = 1 := by
      rw [graphPatternMatrices_def, sum_patternMatrixFinset_eq_allOnes, allOnes_apply]
    have hex : ∃ P ∈ graphPatternMatrices G, P v u ≠ 0 := by
      by_contra! hall0
      rw [Matrix.sum_apply, Finset.sum_eq_zero fun P hP ↦ hall0 P hP] at hsum1
      exact zero_ne_one hsum1
    obtain ⟨P, hP, hPnz⟩ := hex
    have hzo := isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hP)
    have hP1 : P v u = 1 := (hzo v u).resolve_left hPnz
    obtain ⟨g, rfl⟩ := hperm_of_P P hP
    have hgu : g u = v := by
      rw [autPermMatrix_apply] at hP1
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hP1
      exact zero_ne_one hP1
    have hcomm : autPermMatrix g * G.adjMatrix ℂ = G.adjMatrix ℂ * autPermMatrix g :=
      G.mul_comm_of_mem_adjacencyAlgebra ((isPatternPolynomial_iff.mp hPP) _ hP)
        (G.adjMatrix_mem_adjacencyAlgebra ℂ)
    obtain ⟨φ, hφ⟩ := (lem_aut_iff_commute G g).mpr hcomm
    exact ⟨φ, by change φ.toEquiv u = v; rw [hφ, hgu]⟩
  exact hno (hasMultipleEigenvalue_of_isVertexTransitive G hcard hvt hnK2)

/-- **Erratum witness (`main.tex:429–441`)**: `K_1 = (⊤ : SimpleGraph (Fin 1))` is
vertex-transitive, pattern polynomial, and not isomorphic to `K_2`, yet has only simple eigenvalue
`0`, no multiple eigenvalue, and `dim_ℂ (A(K_1)) = 1`. -/
theorem hasSimpleEigenvalue_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).IsVertexTransitive ∧
      IsPatternPolynomial (⊤ : SimpleGraph (Fin 1)) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 2))) ∧
      HasSimpleEigenvalue (⊤ : SimpleGraph (Fin 1)) 0 ∧
      ¬ HasMultipleEigenvalue (⊤ : SimpleGraph (Fin 1)) ∧
      Module.finrank ℂ ((⊤ : SimpleGraph (Fin 1)).adjacencyAlgebra ℂ) = 1 := by
  let G : SimpleGraph (Fin 1) := ⊤
  have hvt : G.IsVertexTransitive := fun u v ↦
    ⟨SimpleGraph.Iso.refl, by rw [Subsingleton.elim u v]; rfl⟩
  have hPP : IsPatternPolynomial G := isPatternPolynomial_iff.mpr fun P _ ↦ by
    have hP_eq : P = P 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hP_eq, ← Algebra.algebraMap_eq_smul_one]
    exact (G.adjacencyAlgebra ℂ).algebraMap_mem _
  have hnK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
    rintro ⟨φ⟩
    have hc := Fintype.card_congr φ.toEquiv
    norm_num at hc
  have hA0 : G.adjMatrix ℝ = 0 := by ext i j; simp [G, Subsingleton.elim i j]
  have hsimple : HasSimpleEigenvalue G 0 := by
    rw [hasSimpleEigenvalue_iff, hA0, map_zero, Module.End.eigenspace_zero, LinearMap.ker_zero,
      finrank_top, Module.finrank_fin_fun]
  have hno_mult : ¬ HasMultipleEigenvalue G := by
    rintro ⟨lam, hlam⟩
    have hle : Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) lam) ≤ 1 := by
      calc Module.finrank ℝ _ ≤ Module.finrank ℝ (Fin 1 → ℝ) := Submodule.finrank_le _
        _ = 1 := Module.finrank_fin_fun ℝ
    omega
  have hdim : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = 1 := by
    have hlt := not_lt.mp fun h ↦
      hno_mult ((hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt G).mpr h)
    have hle := G.finrank_adjacencyAlgebra_le_card ℂ
    rw [Fintype.card_fin] at hlt hle
    exact le_antisymm hle hlt
  exact ⟨hvt, hPP, hnK2, hsimple, hno_mult, hdim⟩

/-- **Corollary `cor:mul` (`main.tex:445–451`)**: if `G` has `|V| > 2` vertices and its coherent
closure `graphCoherentClosure G` is commutative, then `dim_ℂ (A(G)) ≤ |V| - 1` and
`dim_ℂ (CC(G)) ≤ |V|`. -/
theorem cor_mul_finrank_le_of_comm (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 < Fintype.card V)
    (hcomm : ∀ M ∈ graphCoherentClosure G, ∀ N ∈ graphCoherentClosure G, M * N = N * M) :
    Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ Fintype.card V - 1 ∧
      Module.finrank ℂ (graphCoherentClosure G).toSubmodule ≤ Fintype.card V := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc_le : Module.finrank ℂ (graphCoherentClosure G).toSubmodule ≤ Fintype.card V :=
    cor_leq_finrank_le_card (graphCoherentClosure G) hcomm
  refine ⟨?_, hcc_le⟩
  by_contra hnot
  have hleA : Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ Fintype.card V :=
    G.finrank_adjacencyAlgebra_le_card ℂ
  have hfr_eq : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = Fintype.card V := by omega
  have hsub_le : (G.adjacencyAlgebra ℂ).toSubmodule ≤ (graphCoherentClosure G).toSubmodule := by
    rw [adjacencyAlgebra_eq_matPolyAlgebra, graphCoherentClosure_def]
    exact matPolyAlgebra_le_matCoherentClosure _
  have hfr_cc_eq : Module.finrank ℂ (G.adjacencyAlgebra ℂ).toSubmodule =
      Module.finrank ℂ (graphCoherentClosure G).toSubmodule := by
    have hle_cc := Submodule.finrank_mono hsub_le
    rw [Subalgebra.finrank_toSubmodule, hfr_eq] at hle_cc ⊢
    exact le_antisymm hle_cc hcc_le
  have hsub_eq : (G.adjacencyAlgebra ℂ).toSubmodule = (graphCoherentClosure G).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hsub_le hfr_cc_eq
  have halg_eq : G.adjacencyAlgebra ℂ = (graphCoherentClosure G).toSubalgebra :=
    Subalgebra.toSubmodule_injective hsub_eq
  have hPP : IsPatternPolynomial G :=
    (lem_pp_iff_adjacencyAlgebra_eq_coherentClosure G).mpr halg_eq
  have hnK2 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
    rintro ⟨φ⟩
    have hc := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin] at hc; omega
  have hmult := hasMultipleEigenvalue_of_isPatternPolynomial G (by omega) hPP hnK2
  have hlt := (hasMultipleEigenvalue_iff_finrank_adjacencyAlgebra_lt G).mp hmult
  omega

/-- Multiplicative form of the odd-order dimension bound (`main.tex:458–464`): if `G` is pattern
polynomial on an odd number of vertices, then `2 * dim_ℂ (A(G)) ≤ |V| + 1`. -/
theorem two_mul_finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPP : IsPatternPolynomial G) (hodd : Odd (Fintype.card V)) :
    2 * Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ Fintype.card V + 1 := by
  have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hodd; exact absurd hodd (by decide)
  have _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hfr_card : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = (graphPatternMatrices G).card := by
    rw [← Subalgebra.finrank_toSubmodule, hPP.adjacencyAlgebra_eq_patternSubspace,
      graphPatternSubspace_def, finrank_patternSubspace_eq_card, ← graphPatternMatrices_def]
  have h1 : (1 : Matrix V V ℂ) ∈ graphPatternMatrices G :=
    one_mem_graphPatternMatrices_of_isPatternPolynomial G hPP
  let S' := (graphPatternMatrices G).erase 1
  have hcard_S' : (graphPatternMatrices G).card = S'.card + 1 := by
    rw [← Finset.card_erase_add_one h1]
  let u₀ := Classical.arbitrary V
  let N (P : Matrix V V ℂ) : Finset V := Finset.univ.filter fun v ↦ P u₀ v = 1
  have hN_sub : ∀ P ∈ S', N P ⊆ Finset.univ.erase u₀ := fun P hP v hv ↦ by
    have hPm := (Finset.mem_erase.mp hP).2
    have hne := (Finset.mem_erase.mp hP).1
    obtain ⟨_, hdiag, _, _⟩ := cor_regular_patternGraph G hPP hPm hne
    have hne_u : v ≠ u₀ := fun heq ↦ by
      subst heq
      have h1' := (Finset.mem_filter.mp hv).2
      rw [hdiag u₀] at h1'; exact zero_ne_one h1'
    exact Finset.mem_erase.mpr ⟨hne_u, Finset.mem_univ v⟩
  have hN_card : ∀ P ∈ S', 2 ≤ (N P).card := fun P hP ↦ by
    have hPm := (Finset.mem_erase.mp hP).2
    have hne := (Finset.mem_erase.mp hP).1
    obtain ⟨hsym, hdiag, _, k, hreg⟩ := cor_regular_patternGraph G hPP hPm hne
    let H := patternGraph P hsym hdiag
    have hk_pos : 1 ≤ k := by
      obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero
        (isZeroOneMatrix_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hPm))
        (ne_zero_of_mem_patternMatrixFinset (graphPatternMatrices_def G ▸ hPm))
      have hadj : H.Adj x y := (patternGraph_adj hsym hdiag x y).mpr hxy
      have hdeg : 0 < H.degree x := by
        rw [← H.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨y, (H.mem_neighborFinset x y).mpr hadj⟩
      rwa [hreg.degree_eq x] at hdeg
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : V, H.degree v = Fintype.card V * k := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [hsum_deg] at hhand
    have heven_mul : Even (Fintype.card V * k) := by rw [hhand]; exact even_two_mul _
    have heven_k : Even k :=
      (Nat.even_mul.mp heven_mul).resolve_left (Nat.not_even_iff_odd.mpr hodd)
    have hk2 : 2 ≤ k := by
      rcases heven_k with ⟨m, hm⟩
      omega
    have hNP_eq : (N P).card = k := by
      have hnf : H.neighborFinset u₀ = N P := by
        ext v; simp [SimpleGraph.mem_neighborFinset, H, N]
      rw [← hnf, H.card_neighborFinset_eq_degree, hreg.degree_eq u₀]
    omega
  have hN_disj : Set.Pairwise (S' : Set (Matrix V V ℂ)) (fun P Q ↦ Disjoint (N P) (N Q)) := by
    intro P hP Q hQ hPQ
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    have hPm := (Finset.mem_erase.mp (Finset.mem_coe.mp hP)).2
    have hQm := (Finset.mem_erase.mp (Finset.mem_coe.mp hQ)).2
    have hd := areHadamardDisjoint_of_mem_patternMatrixFinset
      (graphPatternMatrices_def G ▸ hPm) (graphPatternMatrices_def G ▸ hQm) hPQ
    rw [areHadamardDisjoint_iff] at hd
    have h0 : P u₀ v * Q u₀ v = 0 := by
      simpa [Matrix.hadamard_apply] using congr_fun (congr_fun hd u₀) v
    rw [(Finset.mem_filter.mp hvP).2, (Finset.mem_filter.mp hvQ).2, mul_one] at h0
    exact one_ne_zero h0
  have hsum_le : 2 * S'.card ≤ Fintype.card V - 1 := by
    calc 2 * S'.card = ∑ _ ∈ S', 2 := by simp [mul_comm]
      _ ≤ ∑ P ∈ S', (N P).card := Finset.sum_le_sum fun P hP ↦ hN_card P hP
      _ = (S'.biUnion N).card := (Finset.card_biUnion hN_disj).symm
      _ ≤ (Finset.univ.erase u₀).card := Finset.card_le_card (Finset.biUnion_subset.mpr hN_sub)
      _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ]
  rw [hfr_card, hcard_S']
  omega

/-- **Odd-order dimension bound (`main.tex:458–464`)**: if `G` is a pattern polynomial graph on an
odd number of vertices, then `dim_ℂ (A(G)) ≤ (|V| + 1) / 2`. -/
theorem finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPP : IsPatternPolynomial G) (hodd : Odd (Fintype.card V)) :
    Module.finrank ℂ (G.adjacencyAlgebra ℂ) ≤ (Fintype.card V + 1) / 2 := by
  have h2 := two_mul_finrank_adjacencyAlgebra_le_of_isPatternPolynomial_odd G hPP hodd
  omega

/-- **Erratum witness (`main.tex:314` vs `main.tex:459`)**: `K_3 = (⊤ : SimpleGraph (Fin 3))` is
pattern polynomial with odd order `|V| = 3`, yet `dim_ℂ (A(K_3)) = 2 > (3 - 1) / 2`, refuting the
introduction typo `(n - 1) / 2` in favor of `(n + 1) / 2`. -/
theorem finrank_adjacencyAlgebra_top_fin_three_erratum_intro :
    IsPatternPolynomial (⊤ : SimpleGraph (Fin 3)) ∧
      Odd (Fintype.card (Fin 3)) ∧
      Module.finrank ℂ ((⊤ : SimpleGraph (Fin 3)).adjacencyAlgebra ℂ) = 2 ∧
      (Fintype.card (Fin 3) - 1) / 2 <
        Module.finrank ℂ ((⊤ : SimpleGraph (Fin 3)).adjacencyAlgebra ℂ) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have horb : IsOrbitPolynomial G := isOrbitPolynomial_iff.mpr fun ω ↦ by
    refine Quotient.inductionOn ω fun ⟨a, b⟩ ↦ ?_
    let O := AssociationScheme.orbitalAdjMatrix (G ≃g G) (Fin 3) (Quotient.mk _ (a, b))
    let hperm_iso : Equiv.Perm (Fin 3) → G ≃g G := fun σ ↦
      { toEquiv := σ
        map_rel_iff' := by intro x y; simp [G, σ.apply_eq_iff_eq] }
    by_cases hab : a = b
    · have hO1 : O = 1 := by
        ext x y
        dsimp only [O]
        rw [AssociationScheme.orbitalAdjMatrix_def, AssociationScheme.relAdjMatrix_apply,
          Matrix.one_apply]
        have hiff : (x, y) ∈ MulAction.orbitRel.Quotient.orbit
            (Quotient.mk (MulAction.orbitRel (G ≃g G) (Fin 3 × Fin 3)) (a, b)) ↔ x = y := by
          rw [MulAction.orbitRel.Quotient.mem_orbit]
          constructor
          · intro h
            obtain ⟨φ, hφ⟩ := Quotient.exact h
            have hx : φ a = x := congrArg Prod.fst hφ
            have hy : φ b = y := congrArg Prod.snd hφ
            rw [← hx, ← hy, hab]
          · rintro rfl
            refine Quotient.sound ⟨hperm_iso (Equiv.swap a x), Prod.ext ?_ ?_⟩
            · dsimp only [hperm_iso]; simp
            · rw [← hab]; dsimp only [hperm_iso]; simp
        split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.mp h1) h2 |
          exact absurd (hiff.mpr h2) h1
      change O ∈ G.adjacencyAlgebra ℂ
      rw [hO1]; exact (G.adjacencyAlgebra ℂ).one_mem
    · have hOA : O = G.adjMatrix ℂ := by
        ext x y
        dsimp only [O]
        rw [AssociationScheme.orbitalAdjMatrix_def, AssociationScheme.relAdjMatrix_apply,
          SimpleGraph.adjMatrix_apply]
        have hiff : (x, y) ∈ MulAction.orbitRel.Quotient.orbit
            (Quotient.mk (MulAction.orbitRel (G ≃g G) (Fin 3 × Fin 3)) (a, b)) ↔
            G.Adj x y := by
          rw [MulAction.orbitRel.Quotient.mem_orbit]
          constructor
          · intro h
            obtain ⟨φ, hφ⟩ := Quotient.exact h
            have hx : φ a = x := congrArg Prod.fst hφ
            have hy : φ b = y := congrArg Prod.snd hφ
            change x ≠ y
            rw [← hx, ← hy]
            exact φ.injective.ne hab
          · intro hxy
            change x ≠ y at hxy
            have hex : ∃ σ : Equiv.Perm (Fin 3), σ a = x ∧ σ b = y := by
              fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl hxy
                | exact ⟨1, by decide, by decide⟩
                | exact ⟨Equiv.swap 0 1, by decide, by decide⟩
                | exact ⟨Equiv.swap 0 2, by decide, by decide⟩
                | exact ⟨Equiv.swap 1 2, by decide, by decide⟩
                | exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
                | exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩
            obtain ⟨σ, hxσ, hyσ⟩ := hex
            exact Quotient.sound ⟨hperm_iso σ, Prod.ext
              (show (hperm_iso σ) a = x from hxσ) (show (hperm_iso σ) b = y from hyσ)⟩
        split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hiff.mp h1) h2 |
          exact absurd (hiff.mpr h2) h1
      change O ∈ G.adjacencyAlgebra ℂ
      rw [hOA]; exact G.adjMatrix_mem_adjacencyAlgebra ℂ
  have hPP : IsPatternPolynomial G := isPatternPolynomial_of_isOrbitPolynomial horb
  have hodd : Odd (Fintype.card (Fin 3)) := by rw [Fintype.card_fin]; decide
  have hdim : Module.finrank ℂ (G.adjacencyAlgebra ℂ) = 2 :=
    SimpleGraph.finrank_adjacencyAlgebra_top ℂ
  refine ⟨hPP, hodd, hdim, ?_⟩
  rw [hdim, Fintype.card_fin]
  decide

end CorollariesAndOddBound

end Papers.arxiv_1106_4745
