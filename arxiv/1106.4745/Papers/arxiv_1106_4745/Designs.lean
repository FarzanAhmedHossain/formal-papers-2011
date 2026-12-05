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

public import PaperLib.Combinatorics.AssociationScheme.BoseMesner
public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_1106_4745.CentralizerAndOrbit
public import Papers.arxiv_1106_4745.CompactGraphs
public import Papers.arxiv_1106_4745.Defs
public import Papers.arxiv_1106_4745.PatternDefs
public import Papers.arxiv_1106_4745.Properties

import Mathlib.Data.Sym.Sym2
import Papers.arxiv_1106_4745.PropertiesExtra

/-!
# PBIBD(t)s from Pattern Polynomial Graphs (`arXiv:1106.4745`, §5)

Formalizes Section 5 of A. Satyanarayana Reddy and Shashank K. Mehta,
*Pattern polynomial graphs* (`arXiv:1106.4745v1`), under standard Lean axioms, building on the
canonical `AssociationScheme`, `Finset.IsTDesign`, and `BlockIncidence` carriers.

## Main declarations

* §5.1: `finset_isTDesign_subdesign_params`, `blockIncidence_isTDesign_subdesign_params`,
  `isTDesign_subdesign_params`, `bibd_replication_and_blockCount`,
  `isTDesign_subdesign_formula_erratum_fin_four`.
* §5.2: `isSymmAssociationScheme_graphPatternMatrices`,
  `boseMesnerSubalgebra_graphPatternMatrices`, `isSymmAssociationScheme_card_classes`.
* §5.3: `abelianRegPermMatrix`, `abelianRightHom`, `isCommAssociationScheme_abelianRegPermMatrix`,
  `boseMesner_abelianRegPermMatrix_eq_permCentralizerAlgebra`, `abelianGroupAlgebraEquiv`,
  `restrictedCentralizerAlgebra`, `restrictedCentralizerAlgebra_hadamard_mem`,
  `restrictedCentralizerAlgebra_eq_span`, `symmAbelianClasses`, `symmAbelianBase`,
  `symmAbelianSchemeAdj`, `isSymmAssociationScheme_symmAbelianSchemeAdj`,
  `boseMesner_symmAbelianSchemeAdj`, `elementary_abelian_two_group_scheme_props`,
  `not_exists_graph_adjacencyAlgebra_eq_abelianGroupAlgebra`, `elemAbelianFour_no_graph_witness`.
* §5.4: `IsPBIBD`, `isPBIBD_iff_incidenceMatrix_mul_transpose`,
  `isPBIBD_of_oneDesign_of_mem_boseMesnerSubalgebra`, `IsDesignObtainedFrom`,
  `isDesignObtainedFrom_of_isBIBD`, `isDesignObtainedFrom_of_finset_isBIBD`,
  `isDesignObtainedFrom_of_isTDesign`.
* §5.5: `isRegular_of_isGraphPolynomialIn`, `edgeBlocks`, `edgeDesign_isOneDesign`,
  `edgeDesign_isDesignObtainedFrom`, `edgeDesign_isPBIBD`.
* §5.6: `openNbrBlocks`, `closedNbrBlocks`, `openNbrDesign_isOneDesign`,
  `closedNbrDesign_isOneDesign`, `openNbrDesign_isDesignObtainedFrom`,
  `closedNbrDesign_isDesignObtainedFrom`, `openNbrDesign_isPBIBD`, `closedNbrDesign_isPBIBD`,
  `nbrDesign_set_and_incomplete_erratum`, `isPatternPolynomial_cycleGraph_four`,
  `designs_joint_nonvacuity_cycleGraph_four`.

## Source correspondence & errata

* `main.tex` lines 727–862 (Section 5, Lemma 5.1).
* Erratum (`main.tex:738`): printed numerator `\binom{v-i}{i-1}` vs `\binom{v-i}{t-i}`
  (`isTDesign_subdesign_formula_erratum_fin_four`).
* Errata (`main.tex:833, 839–844, 853, 857–862`): vertex-indexed `BlockIncidence` families for
  `D_2`/`D_3` (`cycleGraph 4` has `2 < 4` distinct open nbrs; `K_4` has `1 < 4` closed nbrs),
  `k + 1 < |V|` for incompleteness (`K_4` has `3 + 1 = 4`), and `r - 1` nontrivial classes.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_1106_4745

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype,
    show Finset.univ.filter (· ≠ a) = Finset.univ.erase a from by ext; simp [ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-! ### Section 5.1: `t`-Design Subdesign Parameters & Erratum (`main.tex:734–743`) -/

section TDesignSubdesign

/-- Every `Finset.IsTDesign` `t-(v, k, l)` design with `i ≤ t ≤ k ≤ v` is an `i-(v, k, λ_i)`
design with `λ_i = l * (v - i).choose (t - i) / (k - i).choose (t - i)`. -/
theorem finset_isTDesign_subdesign_params {P : Type*} [Fintype P] {t v k l i : ℕ}
    {B : Finset (Finset P)} (hB : B.IsTDesign t v k l) (hit : i ≤ t) (htk : t ≤ k)
    (hkv : k ≤ v) :
    B.IsTDesign i v k (l * (v - i).choose (t - i) / (k - i).choose (t - i)) ∧
      (l * (v - i).choose (t - i) / (k - i).choose (t - i)) * (k - i).choose (t - i) =
        l * (v - i).choose (t - i) :=
  ⟨hB.of_le hit htk hkv,
    Nat.div_mul_cancel (hB.choose_dvd_mul_choose hit (hit.trans (htk.trans hkv)))⟩

/-- Every `BlockIncidence.IsTDesign` `t-(v, k, l)` design with `i ≤ t ≤ k ≤ v` is an
`i-(v, k, λ_i)` design with `λ_i * (k - i).choose (t - i) = l * (v - i).choose (t - i)`. -/
theorem blockIncidence_isTDesign_subdesign_params {P B : Type*} [Fintype P] [Fintype B]
    {t v k l i : ℕ} {blocks : B → Finset P} (hB : BlockIncidence.IsTDesign blocks t v k l)
    (hit : i ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    BlockIncidence.IsTDesign blocks i v k
        (l * (v - i).choose (t - i) / (k - i).choose (t - i)) ∧
      (l * (v - i).choose (t - i) / (k - i).choose (t - i)) * (k - i).choose (t - i) =
        l * (v - i).choose (t - i) := by
  classical
  have hcard : (Finset.univ : Finset P).card = v := by simp [hB.card_points]
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
    (hcard ▸ hit.trans (htk.trans hkv))
  have hmul := hB.card_filter_subset_mul_choose_eq hS hit
  exact ⟨hB.of_le hit htk hkv, Nat.div_mul_cancel
    ⟨((Finset.univ : Finset B).filter fun b ↦ S ⊆ blocks b).card, hmul.symm.trans (mul_comm _ _)⟩⟩

/-- Bridged subdesign theorem connecting `Finset.IsTDesign` and `BlockIncidence.IsTDesign`
(`main.tex:736–740`). -/
theorem isTDesign_subdesign_params {P : Type*} [Fintype P] {t v k l i : ℕ}
    {B : Finset (Finset P)} (hB : B.IsTDesign t v k l) (hit : i ≤ t) (htk : t ≤ k)
    (hkv : k ≤ v) :
    let l_i := l * (v - i).choose (t - i) / (k - i).choose (t - i)
    B.IsTDesign i v k l_i ∧ BlockIncidence.IsTDesign (fun b : B ↦ b.1) i v k l_i ∧
      l_i * (k - i).choose (t - i) = l * (v - i).choose (t - i) :=
  let hfin := finset_isTDesign_subdesign_params hB hit htk hkv
  ⟨hfin.1, Finset.isTDesign_iff_blockIncidence.mp hfin.1, hfin.2⟩

/-- Replication number `r₁ = λ₁` and block count `b = λ₀` for a BIBD (`main.tex:741–743`). -/
theorem bibd_replication_and_blockCount {P B : Type*} [Fintype P] [Fintype B] {v k l : ℕ}
    {blocks : B → Finset P} (hB : BlockIncidence.IsBIBD blocks v k l) (hk : 2 ≤ k) :
    let r₁ := l * (v - 1) / (k - 1)
    BlockIncidence.IsOneDesign blocks v k r₁ ∧ r₁ * (k - 1) = l * (v - 1) ∧
      Fintype.card B * (k * (k - 1)) = v * (v - 1) * l := by
  have hOne := hB.isOneDesign hk; rw [mul_comm (v - 1) l] at hOne
  refine ⟨hOne, ?_, hB.card_blocks_mul_mul_sub_one_eq hk⟩
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · exact Nat.div_mul_cancel ((mul_comm (v - 1) l) ▸ hB.sub_one_dvd_mul hv)

/-- **Erratum witness (`main.tex:738`)**: on the `2-(4, 3, 2)` design of `3`-subsets of `Fin 4`,
at `i = 1` the true parameter is `λ₁ = 3`, whereas `\binom{v-i}{i-1}` gives `1 ≠ 3`. -/
theorem isTDesign_subdesign_formula_erratum_fin_four :
    let B : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
    B.IsTDesign 2 4 3 2 ∧ B.IsTDesign 1 4 3 3 ∧
      2 * (4 - 1).choose (2 - 1) / (3 - 1).choose (2 - 1) = 3 ∧
      2 * (4 - 1).choose (1 - 1) / (3 - 1).choose (2 - 1) = 1 ∧
      (1 : ℕ) ≠ 3 ∧ ¬ B.IsTDesign 1 4 3 1 := by
  intro B
  have h2 : B.IsTDesign 2 4 3 2 := Finset.isTDesign_powersetCard_three_fin_four
  have hsub := h2.of_le (s := 1) (by decide) (by decide) (by decide)
  have htrue : 2 * (4 - 1).choose (2 - 1) / (3 - 1).choose (2 - 1) = 3 := by decide
  rw [htrue] at hsub
  refine ⟨h2, hsub, htrue, by decide, by decide, fun h1 ↦ ?_⟩
  have h3 := hsub.card_filter_subset_eq (T := ({0} : Finset (Fin 4))) (by decide)
  have h1' := h1.card_filter_subset_eq (T := ({0} : Finset (Fin 4))) (by decide)
  omega

end TDesignSubdesign

/-! ### Section 5.2: Symmetric Association Scheme of a Pattern Polynomial Graph -/

section PatternGraphScheme
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every pattern polynomial graph `G` on a nonempty finite vertex set gives a symmetric
association scheme indexed by `↥(graphPatternMatrices G)` with `i₀ = 1` (`main.tex:771–783`). -/
theorem isSymmAssociationScheme_graphPatternMatrices [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPP : IsPatternPolynomial G) :
    IsSymmAssociationScheme
      (⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial G hPP⟩ :
        ↥(graphPatternMatrices G))
      (Subtype.val : ↥(graphPatternMatrices G) → Matrix V V ℂ) := by
  have hmem : ∀ P ∈ graphPatternMatrices G, P ∈ patternMatrixFinset (G.adjMatrix ℂ) :=
    fun P hP ↦ by rwa [← graphPatternMatrices_def]
  have hsym : ∀ i : ↥(graphPatternMatrices G), i.1.IsSymm := fun i ↦
    G.isSymm_of_mem_adjacencyAlgebra ((isPatternPolynomial_iff.mp hPP) i.1 i.2)
  refine ⟨⟨fun i ↦ isZeroOneMatrix_of_mem_patternMatrixFinset (hmem i.1 i.2),
    fun i ↦ ne_zero_of_mem_patternMatrixFinset (hmem i.1 i.2), rfl, ?_,
    fun i ↦ ⟨i, (hsym i).eq⟩, fun i j ↦ ?_⟩, hsym⟩
  · rw [Finset.univ_eq_attach, Finset.sum_attach (graphPatternMatrices G) fun x ↦ x,
      graphPatternMatrices_def, sum_patternMatrixFinset_eq_allOnes]
  · have hij : i.1 * j.1 ∈ G.adjacencyAlgebra ℂ := (G.adjacencyAlgebra ℂ).mul_mem
      ((isPatternPolynomial_iff.mp hPP) i.1 i.2) ((isPatternPolynomial_iff.mp hPP) j.1 j.2)
    rw [← Subalgebra.mem_toSubmodule, hPP.adjacencyAlgebra_eq_patternSubspace,
      graphPatternSubspace_def, patternSubspace_def, ← graphPatternMatrices_def,
      ← Subtype.range_val (s := (graphPatternMatrices G : Set (Matrix V V ℂ))),
      Submodule.mem_span_range_iff_exists_fun] at hij
    obtain ⟨p, hp⟩ := hij; exact ⟨p, hp.symm⟩

/-- The Bose–Mesner algebra of `isSymmAssociationScheme_graphPatternMatrices G hPP` equals
`G.adjacencyAlgebra ℂ` (`main.tex:781–783`). -/
theorem boseMesnerSubalgebra_graphPatternMatrices [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPP : IsPatternPolynomial G) :
    (isSymmAssociationScheme_graphPatternMatrices G hPP).1.boseMesnerSubalgebra =
      G.adjacencyAlgebra ℂ := by
  apply Subalgebra.toSubmodule_injective
  rw [IsAssociationScheme.boseMesnerSubalgebra_def, IsAssociationScheme.boseMesnerSubmodule_def,
    Subtype.range_val, graphPatternMatrices_def, ← patternSubspace_def,
    ← graphPatternSubspace_def, ← hPP.adjacencyAlgebra_eq_patternSubspace]

/-- The number of nontrivial associate classes of `G` equals `matMinpolyDeg (G.adjMatrix ℂ) - 1`.
-/
theorem isSymmAssociationScheme_card_classes [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hPP : IsPatternPolynomial G) :
    Fintype.card {i : ↥(graphPatternMatrices G) //
        i ≠ ⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial G hPP⟩} =
      matMinpolyDeg (G.adjMatrix ℂ) - 1 := by
  classical
  rw [card_subtype_ne, Fintype.card_coe, (isPatternPolynomial_iff_minpolyDeg_eq_card G).mp hPP]

end PatternGraphScheme

/-! ### Section 5.3: Abelian Group Algebra `ℂ[G]`, `V_r(G)`, & Non-Graph Counterexample -/

section AbelianRegBasic
variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Regular left-translation permutation matrix `P_g` of `g : G` (`main.tex:787–793`). -/
def abelianRegPermMatrix (g : G) : Matrix G G ℂ := autPermMatrix (Equiv.mulLeft g)
/-- Definitional unfolding of `abelianRegPermMatrix`. -/
theorem abelianRegPermMatrix_def (g : G) :
    abelianRegPermMatrix g = autPermMatrix (Equiv.mulLeft g) := by rfl
/-- Entrywise characterization of `abelianRegPermMatrix g`. -/
@[simp] theorem abelianRegPermMatrix_apply (g x y : G) :
    abelianRegPermMatrix g x y = if g * y = x then 1 else 0 := by
  rw [abelianRegPermMatrix_def, autPermMatrix_apply]; rfl
/-- `P_1 = I`. -/
@[simp] theorem abelianRegPermMatrix_one : abelianRegPermMatrix (1 : G) = 1 := by
  rw [abelianRegPermMatrix_def, Equiv.mulLeft_one, autPermMatrix_one]
/-- `P_gᵀ = P_{g⁻¹}`. -/
@[simp] theorem abelianRegPermMatrix_transpose (g : G) :
    (abelianRegPermMatrix g)ᵀ = abelianRegPermMatrix g⁻¹ := by
  ext x y; simp only [Matrix.transpose_apply, abelianRegPermMatrix_apply]
  simp only [show g * x = y ↔ g⁻¹ * y = x from eq_inv_mul_iff_mul_eq.symm.trans eq_comm]

end AbelianRegBasic

/-- Right-translation permutation embedding `G →* Equiv.Perm G` (`a ↦ (x ↦ x * a)`). -/
def abelianRightHom (G : Type*) [CommGroup G] : G →* Equiv.Perm G where
  toFun := Equiv.mulRight
  map_one' := Equiv.ext mul_one
  map_mul' a b := Equiv.ext fun x ↦ by
    change x * (a * b) = (x * b) * a; rw [mul_comm a b, mul_assoc]
/-- Evaluation of `abelianRightHom`. -/
@[simp] theorem abelianRightHom_apply {G : Type*} [CommGroup G] (a : G) :
    abelianRightHom G a = Equiv.mulRight a := by rfl

section AbelianRegFinite
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- `P_{gh} = P_g P_h`. -/
@[simp] theorem abelianRegPermMatrix_mul (g h : G) :
    abelianRegPermMatrix (g * h) = abelianRegPermMatrix g * abelianRegPermMatrix h := by
  rw [abelianRegPermMatrix_def, abelianRegPermMatrix_def, abelianRegPermMatrix_def,
    ← autPermMatrix_mul]
  congr 1; ext x; simp

/-- `∑_{g ∈ G} P_g = J` (`main.tex:792`). -/
theorem sum_abelianRegPermMatrix_eq_allOnes : ∑ g : G, abelianRegPermMatrix g = allOnes G ℂ := by
  ext x y; rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (x * y⁻¹)]
  · simp [abelianRegPermMatrix_apply]
  · intro g _ hne
    have hneq : g * y ≠ x := fun h ↦ hne (by rw [← h, mul_inv_cancel_right])
    rw [abelianRegPermMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
  · simp

/-- The regular permutation matrices `(P_g)_{g ∈ G}` of a finite abelian group form a commutative
association scheme (`main.tex:792–793`). -/
theorem isCommAssociationScheme_abelianRegPermMatrix :
    IsCommAssociationScheme (1 : G) (abelianRegPermMatrix : G → Matrix G G ℂ) := by
  refine ⟨⟨fun g x y ↦ ?_, fun g h0 ↦ ?_, abelianRegPermMatrix_one,
    sum_abelianRegPermMatrix_eq_allOnes, fun g ↦ ⟨g⁻¹, abelianRegPermMatrix_transpose g⟩,
    fun g h ↦ ⟨fun k ↦ if k = g * h then 1 else 0, ?_⟩⟩, fun g h ↦ ?_⟩
  · rw [abelianRegPermMatrix_apply]; split_ifs <;> simp
  · have hg := congr_fun (congr_fun h0 g) 1; simp [abelianRegPermMatrix_apply] at hg
  · rw [← abelianRegPermMatrix_mul, Finset.sum_eq_single (g * h)] <;> simp +contextual
  · rw [← abelianRegPermMatrix_mul, ← abelianRegPermMatrix_mul, mul_comm]

/-- Number of nontrivial associate classes of `abelianRegPermMatrix` is `|G| - 1`. -/
theorem abelianRegPermMatrix_card_classes :
    Fintype.card {g : G // g ≠ 1} = Fintype.card G - 1 := card_subtype_ne 1

/-- Complex dimension of the Bose–Mesner algebra of `(P_g)_{g ∈ G}` is `|G|`. -/
private lemma finrank_boseMesner_abelianRegPermMatrix :
    Module.finrank ℂ (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubmodule =
      Fintype.card G :=
  IsAssociationScheme.finrank_boseMesnerSubmodule _

/-- The Bose–Mesner algebra of `(P_g)_{g ∈ G}` equals the centralizer algebra `V_ℂ(G)` of right
translations (`main.tex:793–795`). -/
theorem boseMesner_abelianRegPermMatrix_eq_permCentralizerAlgebra :
    (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra =
      permCentralizerAlgebra (abelianRightHom G).range := by
  ext M
  rw [IsAssociationScheme.mem_boseMesnerSubalgebra_iff, mem_permCentralizerAlgebra_iff_entry_eq]
  refine ⟨fun ⟨c, hc⟩ σ ⟨h, hσ⟩ x y ↦ ?_, fun hM ↦ ⟨fun g ↦ M g 1, Matrix.ext fun x y ↦ ?_⟩⟩
  · subst hc hσ
    simp only [abelianRightHom_apply, Equiv.coe_mulRight, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, abelianRegPermMatrix_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [show g * (y * h) = x * h ↔ g * y = x from
      by rw [← mul_assoc]; exact mul_right_cancel_iff]
  · rw [Matrix.sum_apply, Finset.sum_eq_single (x * y⁻¹)]
    · have hy := hM (Equiv.mulRight y) ⟨y, rfl⟩ (x * y⁻¹) 1
      simp only [Equiv.coe_mulRight, inv_mul_cancel_right, one_mul] at hy
      simp only [Matrix.smul_apply, smul_eq_mul, abelianRegPermMatrix_apply, inv_mul_cancel_right,
        ↓reduceIte, mul_one, hy]
    · intro g _ hne
      have hneq : g * y ≠ x := fun h ↦ hne (by rw [← h, mul_inv_cancel_right])
      rw [Matrix.smul_apply, smul_eq_mul, abelianRegPermMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hneq, mul_zero]
    · simp

end AbelianRegFinite

private noncomputable def abelianGroupAlgebraHom (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] :
    MonoidAlgebra ℂ G →ₐ[ℂ]
      (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra :=
  MonoidAlgebra.lift ℂ _ G
    { toFun := fun g ↦ ⟨abelianRegPermMatrix g,
        (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.apply_mem_boseMesnerSubmodule g⟩
      map_one' := Subtype.ext abelianRegPermMatrix_one
      map_mul' := fun g h ↦ Subtype.ext (abelianRegPermMatrix_mul g h) }

/-- Explicit `ℂ`-algebra isomorphism `MonoidAlgebra ℂ G ≃ₐ[ℂ] V_ℂ(G)` (`main.tex:795–796`). -/
noncomputable def abelianGroupAlgebraEquiv (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    MonoidAlgebra ℂ G ≃ₐ[ℂ]
      (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra :=
  let hsum : ∀ (c : G → ℂ), (abelianGroupAlgebraHom G
      (∑ g : G, MonoidAlgebra.single g (c g)) : Matrix G G ℂ) =
      ∑ g : G, c g • abelianRegPermMatrix g := fun c ↦ by
    rw [← Subalgebra.val_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [Subalgebra.val_apply, abelianGroupAlgebraHom, MonoidAlgebra.lift_single]; rfl
  AlgEquiv.ofBijective (abelianGroupAlgebraHom G) ⟨fun x y hxy ↦ by
    have hz : x - y = ∑ g : G, MonoidAlgebra.single g ((x - y).coeff g) :=
      MonoidAlgebra.ext (Finsupp.ext fun g ↦ by
        simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single])
    have hval : ∑ g : G, (x - y).coeff g • abelianRegPermMatrix g = 0 := by
      rw [← hsum, ← hz, map_sub, hxy, sub_self]; rfl
    have hli := Fintype.linearIndependent_iff.mp
      (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.linearIndependent _ hval
    exact MonoidAlgebra.ext (Finsupp.ext fun g ↦
      sub_eq_zero.mp (by simpa [MonoidAlgebra.coeff_sub] using hli g)),
    fun ⟨M, hM⟩ ↦ by
      obtain ⟨c, rfl⟩ :=
        (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.mem_boseMesnerSubalgebra_iff.mp hM
      exact ⟨∑ g : G, MonoidAlgebra.single g (c g), Subtype.ext (hsum c)⟩⟩

/-- `abelianGroupAlgebraEquiv G` maps `MonoidAlgebra.single g 1` to `abelianRegPermMatrix g`. -/
@[simp] theorem coe_abelianGroupAlgebraEquiv_single {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (g : G) :
    (abelianGroupAlgebraEquiv G (MonoidAlgebra.single g 1) : Matrix G G ℂ) =
      abelianRegPermMatrix g := by
  change (abelianGroupAlgebraHom G (MonoidAlgebra.single g 1) : Matrix G G ℂ) = _
  rw [abelianGroupAlgebraHom, MonoidAlgebra.lift_single, one_smul]; rfl

private lemma autPermMatrixReal_mulLeft_apply {G : Type*} [Group G] [DecidableEq G] (g x y : G) :
    autPermMatrixReal (Equiv.mulLeft g) x y = if g * y = x then 1 else 0 := by
  rw [autPermMatrixReal_apply]; rfl

private lemma autPermMatrixReal_mulLeft_transpose {G : Type*} [Group G] [DecidableEq G] (g : G) :
    (autPermMatrixReal (Equiv.mulLeft g))ᵀ = autPermMatrixReal (Equiv.mulLeft g⁻¹) := by
  ext x y; simp only [Matrix.transpose_apply, autPermMatrixReal_mulLeft_apply]
  simp only [show g * x = y ↔ g⁻¹ * y = x from eq_inv_mul_iff_mul_eq.symm.trans eq_comm]

private lemma autPermMatrixReal_mulLeft_comm_mulRight {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (g h : G) :
    autPermMatrixReal (Equiv.mulRight h) * autPermMatrixReal (Equiv.mulLeft g) =
      autPermMatrixReal (Equiv.mulLeft g) * autPermMatrixReal (Equiv.mulRight h) := by
  rw [← autPermMatrixReal_mul, ← autPermMatrixReal_mul]
  congr 1; ext x; simp [mul_assoc]

private lemma autPermMatrixReal_map {V : Type*} [DecidableEq V] (σ : Equiv.Perm V) :
    (autPermMatrixReal σ).map (algebraMap ℝ ℂ) = autPermMatrix σ := by
  ext u v; simp only [Matrix.map_apply, autPermMatrixReal_apply, autPermMatrix_apply]
  split_ifs <;> simp

private lemma real_centralizer_eq_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (M : Matrix G G ℝ)
    (hM : ∀ h : G, autPermMatrixReal (Equiv.mulRight h) * M =
      M * autPermMatrixReal (Equiv.mulRight h)) :
    M = ∑ g : G, M g 1 • autPermMatrixReal (Equiv.mulLeft g) := by
  ext x y; rw [Matrix.sum_apply, Finset.sum_eq_single (x * y⁻¹)]
  · have hy := (autPermMatrixReal_mul_eq_mul_iff.mp (hM y)) (x * y⁻¹) 1
    simp only [Equiv.coe_mulRight, inv_mul_cancel_right, one_mul] at hy
    simp only [Matrix.smul_apply, smul_eq_mul, autPermMatrixReal_mulLeft_apply,
      inv_mul_cancel_right, ↓reduceIte, mul_one, hy]
  · intro g _ hne
    have hneq : g * y ≠ x := fun h ↦ hne (by rw [← h, mul_inv_cancel_right])
    rw [Matrix.smul_apply, smul_eq_mul, autPermMatrixReal_mulLeft_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hneq, mul_zero]
  · simp

private lemma real_centralizer_mul_comm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {M N : Matrix G G ℝ}
    (hM : ∀ h : G, autPermMatrixReal (Equiv.mulRight h) * M =
      M * autPermMatrixReal (Equiv.mulRight h))
    (hN : ∀ h : G, autPermMatrixReal (Equiv.mulRight h) * N =
      N * autPermMatrixReal (Equiv.mulRight h)) :
    M * N = N * M := by
  rw [real_centralizer_eq_sum M hM, real_centralizer_eq_sum N hN, Finset.sum_mul, Finset.sum_mul]
  have hmul : ∀ g h : G, autPermMatrixReal (Equiv.mulLeft (g * h)) =
      autPermMatrixReal (Equiv.mulLeft g) * autPermMatrixReal (Equiv.mulLeft h) := fun g h ↦ by
    rw [← autPermMatrixReal_mul]; congr 1; ext x; simp
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hmul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (M i 1), mul_comm i j]

/-- The restricted centralizer algebra `V_r(G)` of real symmetric matrices commuting with all
right translations `Equiv.mulRight h` (`main.tex:796–800`). -/
def restrictedCentralizerAlgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    Subalgebra ℝ (Matrix G G ℝ) where
  carrier := {M | M.IsSymm ∧ ∀ h : G,
    autPermMatrixReal (Equiv.mulRight h) * M = M * autPermMatrixReal (Equiv.mulRight h)}
  mul_mem' := fun {M N} ⟨hMs, hMc⟩ ⟨hNs, hNc⟩ ↦
    ⟨by change (M * N)ᵀ = M * N
        rw [Matrix.transpose_mul, hMs.eq, hNs.eq, real_centralizer_mul_comm hNc hMc],
     fun h ↦ by rw [← Matrix.mul_assoc, hMc h, Matrix.mul_assoc, hNc h, ← Matrix.mul_assoc]⟩
  one_mem' := ⟨Matrix.isSymm_one, fun _ ↦ by simp⟩
  add_mem' := fun {M N} ⟨hMs, hMc⟩ ⟨hNs, hNc⟩ ↦
    ⟨hMs.add hNs, fun h ↦ by simp [Matrix.mul_add, Matrix.add_mul, hMc h, hNc h]⟩
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨by simp [Algebra.algebraMap_eq_smul_one],
    fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
/-- Definitional unfolding of `restrictedCentralizerAlgebra`. -/
theorem restrictedCentralizerAlgebra_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    (restrictedCentralizerAlgebra G : Set (Matrix G G ℝ)) =
      {M | M.IsSymm ∧ ∀ h : G,
        autPermMatrixReal (Equiv.mulRight h) * M = M * autPermMatrixReal (Equiv.mulRight h)} := by
  rfl
/-- Membership characterization of `restrictedCentralizerAlgebra G`. -/
@[simp] theorem mem_restrictedCentralizerAlgebra_iff {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {M : Matrix G G ℝ} :
    M ∈ restrictedCentralizerAlgebra G ↔ M.IsSymm ∧ ∀ h : G,
      autPermMatrixReal (Equiv.mulRight h) * M = M * autPermMatrixReal (Equiv.mulRight h) := by
  rfl

/-- `restrictedCentralizerAlgebra G` is closed under Hadamard product (`main.tex:798–799`). -/
theorem restrictedCentralizerAlgebra_hadamard_mem {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {M N : Matrix G G ℝ}
    (hM : M ∈ restrictedCentralizerAlgebra G) (hN : N ∈ restrictedCentralizerAlgebra G) :
    Matrix.hadamard M N ∈ restrictedCentralizerAlgebra G := by
  rw [mem_restrictedCentralizerAlgebra_iff] at hM hN ⊢
  refine ⟨Matrix.ext fun x y ↦ by
    simp [Matrix.hadamard_apply, hM.1.apply x y, hN.1.apply x y],
    fun h ↦ autPermMatrixReal_mul_eq_mul_iff.mpr fun x y ↦ ?_⟩
  simp only [Matrix.hadamard_apply, autPermMatrixReal_mul_eq_mul_iff.mp (hM.2 h) x y,
    autPermMatrixReal_mul_eq_mul_iff.mp (hN.2 h) x y]

/-- `restrictedCentralizerAlgebra G` equals `span_ℝ {P_g + P_gᵀ | g : G}` (`main.tex:799`). -/
theorem restrictedCentralizerAlgebra_eq_span (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    (restrictedCentralizerAlgebra G).toSubmodule =
      Submodule.span ℝ (Set.range fun g : G ↦
        autPermMatrixReal (Equiv.mulLeft g) + (autPermMatrixReal (Equiv.mulLeft g))ᵀ) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro M hM
    rw [Subalgebra.mem_toSubmodule, mem_restrictedCentralizerAlgebra_iff] at hM
    have hsum := real_centralizer_eq_sum M hM.2
    have hsumT : M = ∑ g : G, M g 1 • (autPermMatrixReal (Equiv.mulLeft g))ᵀ := by
      conv_lhs => rw [← hM.1.eq, hsum, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [Matrix.transpose_smul]
    have havg : M = ∑ g : G, ((2 : ℝ)⁻¹ * M g 1) •
        (autPermMatrixReal (Equiv.mulLeft g) + (autPermMatrixReal (Equiv.mulLeft g))ᵀ) := by
      calc M = (2 : ℝ)⁻¹ • (M + M) := by rw [← two_smul ℝ M, smul_smul]; norm_num
        _ = (2 : ℝ)⁻¹ • ∑ g : G, M g 1 • (autPermMatrixReal (Equiv.mulLeft g) +
              (autPermMatrixReal (Equiv.mulLeft g))ᵀ) := by
            rw [Finset.sum_congr rfl fun g _ ↦ smul_add (M g 1) _ _, Finset.sum_add_distrib,
              ← hsum, ← hsumT]
        _ = _ := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_smul, mul_comm (2 : ℝ)⁻¹]
    rw [havg]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, mem_restrictedCentralizerAlgebra_iff]
    refine ⟨Matrix.ext fun x y ↦ by simp [add_comm], fun h ↦ ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, autPermMatrixReal_mulLeft_transpose,
      autPermMatrixReal_mulLeft_comm_mulRight g h, autPermMatrixReal_mulLeft_comm_mulRight g⁻¹ h]

/-- The inverse-pair classes `{g, g⁻¹}` indexing the symmetrized abelian association scheme. -/
def symmAbelianClasses (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.image fun g : G ↦ ({g, g⁻¹} : Finset G)
/-- Definitional unfolding of `symmAbelianClasses`. -/
theorem symmAbelianClasses_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    symmAbelianClasses G = Finset.univ.image fun g : G ↦ ({g, g⁻¹} : Finset G) := by rfl
/-- Membership characterization of `symmAbelianClasses G`. -/
theorem mem_symmAbelianClasses_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {c : Finset G} : c ∈ symmAbelianClasses G ↔ ∃ g : G, ({g, g⁻¹} : Finset G) = c := by
  simp [symmAbelianClasses_def]

private def symmClassOf {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) :
    ↥(symmAbelianClasses G) :=
  ⟨({g, g⁻¹} : Finset G), mem_symmAbelianClasses_iff.mpr ⟨g, rfl⟩⟩

/-- The distinguished identity class `{1, 1⁻¹}` of `symmAbelianClasses G`. -/
def symmAbelianBase (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    ↥(symmAbelianClasses G) := symmClassOf (1 : G)
/-- Definitional unfolding of `symmAbelianBase`. -/
theorem symmAbelianBase_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    (symmAbelianBase G).1 = ({1, (1 : G)⁻¹} : Finset G) := by rfl

/-- The `(0, 1)`-adjacency matrices indexing the symmetrized abelian scheme `V_r(G) ⊗ ℂ`. -/
def symmAbelianSchemeAdj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (c : ↥(symmAbelianClasses G)) : Matrix G G ℂ :=
  Matrix.of fun x y ↦ if x * y⁻¹ ∈ c.1 then 1 else 0
/-- Definitional unfolding of `symmAbelianSchemeAdj`. -/
theorem symmAbelianSchemeAdj_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (c : ↥(symmAbelianClasses G)) :
    symmAbelianSchemeAdj G c = Matrix.of fun x y ↦ if x * y⁻¹ ∈ c.1 then 1 else 0 := by rfl
/-- Entrywise characterization of `symmAbelianSchemeAdj G c`. -/
@[simp] theorem symmAbelianSchemeAdj_apply {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (c : ↥(symmAbelianClasses G)) (x y : G) :
    symmAbelianSchemeAdj G c x y = if x * y⁻¹ ∈ c.1 then 1 else 0 := by rfl

private lemma pair_inv_eq_of_mem {G : Type*} [Group G] [DecidableEq G] {a b : G}
    (h : a ∈ ({b, b⁻¹} : Finset G)) : ({a, a⁻¹} : Finset G) = {b, b⁻¹} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> [rfl; rw [inv_inv, Finset.pair_comm]]

private lemma realPair_map_eq_symmAbelianSchemeAdj {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (g : G) :
    ((autPermMatrixReal (Equiv.mulLeft g) + (autPermMatrixReal (Equiv.mulLeft g))ᵀ).map
        (algebraMap ℝ ℂ)) =
      (if g = g⁻¹ then (2 : ℂ) else 1) • symmAbelianSchemeAdj G (symmClassOf g) := by
  ext x y
  rw [Matrix.map_apply, Matrix.add_apply, autPermMatrixReal_mulLeft_transpose,
    autPermMatrixReal_mulLeft_apply, autPermMatrixReal_mulLeft_apply, Matrix.smul_apply,
    symmAbelianSchemeAdj_apply, smul_eq_mul]
  change (algebraMap ℝ ℂ) ((if g * y = x then 1 else 0) + if g⁻¹ * y = x then 1 else 0) =
    (if g = g⁻¹ then 2 else 1) * if x * y⁻¹ ∈ ({g, g⁻¹} : Finset G) then 1 else 0
  have h1 : g * y = x ↔ x * y⁻¹ = g := eq_mul_inv_iff_mul_eq.symm.trans eq_comm
  have h2 : g⁻¹ * y = x ↔ x * y⁻¹ = g⁻¹ := eq_mul_inv_iff_mul_eq.symm.trans eq_comm
  simp only [h1, h2, Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : x * y⁻¹ = g <;> by_cases hb : x * y⁻¹ = g⁻¹
  · have hgg : g = g⁻¹ := ha.symm.trans hb
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      ite_eq_left_iff.mpr fun h ↦ absurd hgg h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ha) h]; norm_num
  · have hgg : g ≠ g⁻¹ := fun h ↦ hb (ha.trans h)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgg,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ha) h]; norm_num
  · have hgg : g ≠ g⁻¹ := fun h ↦ ha (hb.trans h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgg,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hb) h]; norm_num
  · simp [ha, hb]

private lemma symmAbelianSchemeAdj_eq_realMap {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (c : ↥(symmAbelianClasses G)) :
    ∃ M ∈ restrictedCentralizerAlgebra G, symmAbelianSchemeAdj G c = M.map (algebraMap ℝ ℂ) := by
  obtain ⟨g, hg⟩ := mem_symmAbelianClasses_iff.mp c.2
  let R := autPermMatrixReal (Equiv.mulLeft g) + (autPermMatrixReal (Equiv.mulLeft g))ᵀ
  have hR : R ∈ restrictedCentralizerAlgebra G := by
    rw [← Subalgebra.mem_toSubmodule, restrictedCentralizerAlgebra_eq_span]
    exact Submodule.subset_span ⟨g, rfl⟩
  refine ⟨(if g = g⁻¹ then (2 : ℝ)⁻¹ else 1) • R,
    (restrictedCentralizerAlgebra G).smul_mem hR _, ?_⟩
  have hsmul : ∀ (r : ℝ) (A : Matrix G G ℝ),
      (r • A).map (algebraMap ℝ ℂ) = (r : ℂ) • A.map (algebraMap ℝ ℂ) := fun r A ↦ by ext x y; simp
  have hcg : c = symmClassOf g := Subtype.ext hg.symm
  rw [hcg, hsmul, realPair_map_eq_symmAbelianSchemeAdj g]
  by_cases hgg : g = g⁻¹
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgg h, ite_eq_left_iff.mpr fun h ↦ absurd hgg h,
      smul_smul]; norm_num
  · simp [hgg]

private lemma span_symmAbelianSchemeAdj_eq (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    Submodule.span ℂ (Set.range (symmAbelianSchemeAdj G)) =
      Submodule.span ℂ ((fun M : Matrix G G ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (restrictedCentralizerAlgebra G : Set (Matrix G G ℝ))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, rfl⟩
    obtain ⟨M, hM, hE⟩ := symmAbelianSchemeAdj_eq_realMap c
    rw [hE]; exact Submodule.subset_span ⟨M, hM, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, restrictedCentralizerAlgebra_eq_span,
      Submodule.mem_span_range_iff_exists_fun] at hM
    obtain ⟨c, rfl⟩ := hM
    have hmap : (∑ g : G, c g • (autPermMatrixReal (Equiv.mulLeft g) +
        (autPermMatrixReal (Equiv.mulLeft g))ᵀ)).map (algebraMap ℝ ℂ) =
        ∑ g : G, (c g : ℂ) • ((autPermMatrixReal (Equiv.mulLeft g) +
          (autPermMatrixReal (Equiv.mulLeft g))ᵀ).map (algebraMap ℝ ℂ)) := by
      ext x y; simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul]; rfl
    dsimp only; rw [hmap]
    refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ ?_
    rw [realPair_map_eq_symmAbelianSchemeAdj g]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The symmetrized inverse-pair matrices `symmAbelianSchemeAdj G` form a symmetric association
scheme (`main.tex:799–800`). -/
theorem isSymmAssociationScheme_symmAbelianSchemeAdj (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G] :
    IsSymmAssociationScheme (symmAbelianBase G) (symmAbelianSchemeAdj G) := by
  have hsym : ∀ c : ↥(symmAbelianClasses G), (symmAbelianSchemeAdj G c).IsSymm := fun c ↦ by
    obtain ⟨g, hg⟩ := mem_symmAbelianClasses_iff.mp c.2
    ext x y; simp only [Matrix.transpose_apply, symmAbelianSchemeAdj_apply, ← hg,
      Finset.mem_insert, Finset.mem_singleton, show y * x⁻¹ = (x * y⁻¹)⁻¹ from by simp]
    simp only [inv_eq_iff_eq_inv, inv_inv, or_comm]
  refine ⟨⟨fun c x y ↦ ?_, fun c h0 ↦ ?_, ?_, ?_, fun c ↦ ⟨c, (hsym c).eq⟩,
    fun c₁ c₂ ↦ ?_⟩, hsym⟩
  · rw [symmAbelianSchemeAdj_apply]; split_ifs <;> simp
  · obtain ⟨g, hg⟩ := mem_symmAbelianClasses_iff.mp c.2
    have h1 := congr_fun (congr_fun h0 g) 1; simp [symmAbelianSchemeAdj_apply, ← hg] at h1
  · ext x y; rw [symmAbelianSchemeAdj_apply, symmAbelianBase_def, Matrix.one_apply]
    simp only [inv_one, Finset.mem_insert, Finset.mem_singleton, or_self, mul_inv_eq_one]
  · ext x y
    rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single (symmClassOf (x * y⁻¹))]
    · simp [symmClassOf]
    · intro c _ hne; rw [symmAbelianSchemeAdj_apply, ite_eq_right_iff]; intro hmem
      obtain ⟨g, hg⟩ := mem_symmAbelianClasses_iff.mp c.2
      exact absurd (Subtype.ext ((pair_inv_eq_of_mem (hg.symm ▸ hmem)).trans hg).symm) hne
    · simp
  · obtain ⟨M₁, hM₁, hE₁⟩ := symmAbelianSchemeAdj_eq_realMap c₁
    obtain ⟨M₂, hM₂, hE₂⟩ := symmAbelianSchemeAdj_eq_realMap c₂
    have hprod : symmAbelianSchemeAdj G c₁ * symmAbelianSchemeAdj G c₂ ∈
        Submodule.span ℂ (Set.range (symmAbelianSchemeAdj G)) := by
      rw [span_symmAbelianSchemeAdj_eq, hE₁, hE₂, ← Matrix.map_mul]
      exact Submodule.subset_span ⟨M₁ * M₂, (restrictedCentralizerAlgebra G).mul_mem hM₁ hM₂, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hprod
    obtain ⟨p, hp⟩ := hprod; exact ⟨p, hp.symm⟩

/-- The Bose–Mesner submodule of `symmAbelianSchemeAdj G` is the complexification of
`restrictedCentralizerAlgebra G` (`main.tex:799–800`). -/
theorem boseMesner_symmAbelianSchemeAdj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    (isSymmAssociationScheme_symmAbelianSchemeAdj G).1.boseMesnerSubmodule =
      Submodule.span ℂ ((fun M : Matrix G G ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (restrictedCentralizerAlgebra G : Set (Matrix G G ℝ))) := by
  rw [IsAssociationScheme.boseMesnerSubmodule_def, span_symmAbelianSchemeAdj_eq]

section ElemTwo
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- For any finite elementary abelian `2`-group `G`, `abelianRegPermMatrix` is a symmetric
association scheme, `V_r(G)` equals all real centralizer matrices, and the complexification of
`V_r(G)` is `ℂ[G]` of dimension `|G|` (`main.tex:800–803`). -/
theorem elementary_abelian_two_group_scheme_props (hord : ∀ g : G, g * g = 1) :
    IsSymmAssociationScheme (1 : G) (abelianRegPermMatrix : G → Matrix G G ℂ) ∧
      (∀ M : Matrix G G ℝ, M ∈ restrictedCentralizerAlgebra G ↔
        ∀ h : G, autPermMatrixReal (Equiv.mulRight h) * M =
          M * autPermMatrixReal (Equiv.mulRight h)) ∧
      (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubmodule =
        Submodule.span ℂ ((fun M : Matrix G G ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
          (restrictedCentralizerAlgebra G : Set (Matrix G G ℝ))) ∧
      Module.finrank ℂ
        (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubmodule =
          Fintype.card G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (hord g)
  have hsym_real : ∀ M : Matrix G G ℝ,
      (∀ h : G, autPermMatrixReal (Equiv.mulRight h) * M =
        M * autPermMatrixReal (Equiv.mulRight h)) → M.IsSymm := fun M hM ↦ by
    rw [real_centralizer_eq_sum M hM]
    ext x y; simp only [Matrix.transpose_sum, Matrix.sum_apply, Matrix.transpose_smul,
      autPermMatrixReal_mulLeft_transpose, hinv]
  refine ⟨⟨isCommAssociationScheme_abelianRegPermMatrix.1, fun g ↦ by
      change (abelianRegPermMatrix g)ᵀ = abelianRegPermMatrix g
      rw [abelianRegPermMatrix_transpose, hinv g]⟩,
    fun M ↦ ⟨fun hM ↦ hM.2, fun hM ↦ ⟨hsym_real M hM, hM⟩⟩,
    le_antisymm ?_ (Submodule.span_le.mpr ?_), finrank_boseMesner_abelianRegPermMatrix⟩
  · rw [IsAssociationScheme.boseMesnerSubmodule_def, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    refine Submodule.subset_span ⟨autPermMatrixReal (Equiv.mulLeft g), ?_,
      (autPermMatrixReal_map (Equiv.mulLeft g)).trans rfl⟩
    rw [SetLike.mem_coe, mem_restrictedCentralizerAlgebra_iff]
    exact ⟨hsym_real _ fun h ↦ autPermMatrixReal_mulLeft_comm_mulRight g h,
      fun h ↦ autPermMatrixReal_mulLeft_comm_mulRight g h⟩
  · rintro _ ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, ← IsAssociationScheme.boseMesnerSubalgebra_def,
      Subalgebra.mem_toSubmodule, IsAssociationScheme.mem_boseMesnerSubalgebra_iff]
    rw [SetLike.mem_coe, mem_restrictedCentralizerAlgebra_iff] at hM
    refine ⟨fun g ↦ (M g 1 : ℂ), ?_⟩
    conv_lhs => rw [real_centralizer_eq_sum M hM.2]
    ext x y; simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      abelianRegPermMatrix_apply, autPermMatrixReal_mulLeft_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by split_ifs <;> simp

/-- **Non-graph Bose–Mesner counterexample (`main.tex:803–805`, generalized)**: for any finite
abelian group `G` of order `|G| > 2`, no simple graph `X` on `G` has `𝒜(X) = ℂ[G]`. -/
theorem not_exists_graph_adjacencyAlgebra_eq_abelianGroupAlgebra
    (hcard : 2 < Fintype.card G) :
    ¬ ∃ (X : SimpleGraph G) (_ : DecidableRel X.Adj),
      X.adjacencyAlgebra ℂ =
        (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra := by
  rintro ⟨X, _, hX⟩
  let 𝒜 := (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra
  have hcoh : IsComplexCoherentSubalgebra 𝒜 := by
    rw [show 𝒜 = permCentralizerAlgebra (abelianRightHom G).range from
      boseMesner_abelianRegPermMatrix_eq_permCentralizerAlgebra]
    exact isComplexCoherentSubalgebra_permCentralizerAlgebra _
  obtain ⟨W, hW⟩ := (isComplexCoherentSubalgebra_iff_exists_coherentAlgebra 𝒜).mp hcoh
  have hcc_le : (graphCoherentClosure X).toSubalgebra ≤ 𝒜 := by
    have hle : graphCoherentClosure X ≤ W := by
      rw [graphCoherentClosure_def, matCoherentClosure_le_iff, ← CoherentAlgebra.mem_toSubalgebra,
        hW]
      show X.adjMatrix ℂ ∈ 𝒜
      rw [show 𝒜 = X.adjacencyAlgebra ℂ from hX.symm]
      exact X.adjMatrix_mem_adjacencyAlgebra ℂ
    intro M hM; rw [← hW]; exact hle hM
  have hcomm_𝒜 : ∀ M ∈ 𝒜, ∀ N ∈ 𝒜, M * N = N * M :=
    ((isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra_comm_iff.mpr
      isCommAssociationScheme_abelianRegPermMatrix)
  have hle := (cor_mul_finrank_le_of_comm X hcard
    (fun M hM N hN ↦ hcomm_𝒜 M (hcc_le hM) N (hcc_le hN))).1
  have hdim : Module.finrank ℂ (X.adjacencyAlgebra ℂ) = Fintype.card G := by
    rw [hX, ← Subalgebra.finrank_toSubmodule, IsAssociationScheme.boseMesnerSubalgebra_def,
      finrank_boseMesner_abelianRegPermMatrix]
  omega

end ElemTwo

/-- Concrete witness on `Multiplicative (ZMod 2 × ZMod 2)` (order `4 > 2`) for the non-graph
Bose–Mesner counterexample (`main.tex:800–805`). -/
theorem elemAbelianFour_no_graph_witness :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    2 < Fintype.card G ∧ Fintype.card G = 4 ∧ (∀ g : G, g * g = 1) ∧
      IsSymmAssociationScheme (1 : G) (abelianRegPermMatrix : G → Matrix G G ℂ) ∧
      Module.finrank ℂ
        (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubmodule = 4 ∧
      ¬ ∃ (X : SimpleGraph G) (_ : DecidableRel X.Adj),
        X.adjacencyAlgebra ℂ =
          (isCommAssociationScheme_abelianRegPermMatrix (G := G)).1.boseMesnerSubalgebra := by
  intro G
  have hcard4 : Fintype.card G = 4 := by
    change Fintype.card (ZMod 2 × ZMod 2) = 4; rw [Fintype.card_prod, ZMod.card]
  have hord : ∀ g : G, g * g = 1 := fun ⟨a, b⟩ ↦ by
    change Multiplicative.ofAdd ((a, b) + (a, b)) = 1
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [Prod.add_def, h2]
  have hprops := elementary_abelian_two_group_scheme_props hord
  exact ⟨by omega, hcard4, hord, hprops.1, hprops.2.2.2.trans hcard4,
    not_exists_graph_adjacencyAlgebra_eq_abelianGroupAlgebra (by omega)⟩

/-! ### Section 5.4: `IsPBIBD`, `IsDesignObtainedFrom`, and BIBDs / `t`-Designs -/

section PBIBDAndObtainedFrom

/-- Partially balanced incomplete block design (`PBIBD`) with respect to an association scheme
`hA : IsAssociationScheme i₀ A` (`main.tex:806–818`). -/
def IsPBIBD {P B I : Type*} [Fintype P] [DecidableEq P] [Fintype B] [Fintype I]
    {i₀ : I} {A : I → Matrix P P ℂ} (_hA : IsAssociationScheme i₀ A)
    (blocks : B → Finset P) (v b k r : ℕ) (lam : I → ℕ) : Prop :=
  Fintype.card P = v ∧ Fintype.card B = b ∧ k < v ∧
    BlockIncidence.IsOneDesign blocks v k r ∧
    ∀ i : I, i ≠ i₀ → ∀ x y : P, A i x y = 1 →
      ((Finset.univ : Finset B).filter fun blk ↦ x ∈ blocks blk ∧ y ∈ blocks blk).card = lam i
/-- Definitional unfolding of `IsPBIBD`. -/
theorem isPBIBD_def {P B I : Type*} [Fintype P] [DecidableEq P] [Fintype B] [Fintype I]
    {i₀ : I} {A : I → Matrix P P ℂ} (hA : IsAssociationScheme i₀ A)
    (blocks : B → Finset P) (v b k r : ℕ) (lam : I → ℕ) :
    IsPBIBD hA blocks v b k r lam ↔
      Fintype.card P = v ∧ Fintype.card B = b ∧ k < v ∧
        BlockIncidence.IsOneDesign blocks v k r ∧
        ∀ i : I, i ≠ i₀ → ∀ x y : P, A i x y = 1 →
          ((Finset.univ : Finset B).filter fun blk ↦ x ∈ blocks blk ∧ y ∈ blocks blk).card =
            lam i := by rfl
/-- Characterization of `IsPBIBD`. -/
theorem isPBIBD_iff {P B I : Type*} [Fintype P] [DecidableEq P] [Fintype B] [Fintype I]
    {i₀ : I} {A : I → Matrix P P ℂ} {hA : IsAssociationScheme i₀ A}
    {blocks : B → Finset P} {v b k r : ℕ} {lam : I → ℕ} :
    IsPBIBD hA blocks v b k r lam ↔
      Fintype.card P = v ∧ Fintype.card B = b ∧ k < v ∧
        BlockIncidence.IsOneDesign blocks v k r ∧
        ∀ i : I, i ≠ i₀ → ∀ x y : P, A i x y = 1 →
          ((Finset.univ : Finset B).filter fun blk ↦ x ∈ blocks blk ∧ y ∈ blocks blk).card =
            lam i := by rfl

private lemma transpose_mul_incidenceMatrix_apply {P B : Type*} [DecidableEq P] [Fintype B]
    (blocks : B → Finset P) (x y : P) :
    ((BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks) x y =
      (((Finset.univ : Finset B).filter fun blk ↦ x ∈ blocks blk ∧ y ∈ blocks blk).card : ℂ) := by
  rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun blk _ ↦ ?_
  rw [Matrix.transpose_apply, BlockIncidence.incidenceMatrix_apply,
    BlockIncidence.incidenceMatrix_apply]
  by_cases hx : x ∈ blocks blk <;> by_cases hy : y ∈ blocks blk <;> simp [hx, hy]

private lemma card_filter_diag_eq_pointPencil {P B : Type*} [DecidableEq P] [Fintype B]
    (blocks : B → Finset P) (x : P) :
    ((Finset.univ : Finset B).filter fun blk ↦ x ∈ blocks blk ∧ x ∈ blocks blk).card =
      (BlockIncidence.pointPencil blocks x).card :=
  congrArg Finset.card (Finset.ext fun b ↦ by simp [BlockIncidence.mem_pointPencil])

private lemma scheme_diag_zero {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I]
    {i₀ i : I} {A : I → Matrix P P ℂ} (hA : IsAssociationScheme i₀ A) (hi : i ≠ i₀) (x : P) :
    A i x x = 0 :=
  apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes
    (by rw [hA.apply_i₀, Matrix.one_apply_eq]) hi

private lemma sum_erase_smul_scheme_apply {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I]
    [DecidableEq I] {i₀ k₀ : I} {A : I → Matrix P P ℂ} (hA : IsAssociationScheme i₀ A) (c : I → ℂ)
    {x y : P} (hk₀ : A k₀ x y = 1) (hk₀_ne : k₀ ≠ i₀) :
    (∑ i ∈ Finset.univ.erase i₀, c i • A i) x y = c k₀ := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro i _ hne
    have h0 := apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hk₀ hne
    simp [Matrix.smul_apply, h0]
  · exact fun hn ↦ absurd (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩) hn

/-- Matrix equation characterizing a PBIBD via `N Nᵀ = (incidenceMatrix ℂ blocks)ᵀ * N_bp`
(`main.tex:813–817`). -/
theorem isPBIBD_iff_incidenceMatrix_mul_transpose {P B I : Type*} [Fintype P] [DecidableEq P]
    [Fintype B] [Fintype I] [DecidableEq I] {i₀ : I} {A : I → Matrix P P ℂ}
    (hA : IsAssociationScheme i₀ A) {blocks : B → Finset P} {v b k r : ℕ} {lam : I → ℕ}
    (hb : Fintype.card B = b) (hkv : k < v) (hOne : BlockIncidence.IsOneDesign blocks v k r) :
    IsPBIBD hA blocks v b k r lam ↔
      (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks =
        (r : ℂ) • 1 + ∑ i ∈ Finset.univ.erase i₀, (lam i : ℂ) • A i := by
  rw [isPBIBD_iff]
  refine ⟨fun ⟨_, _, _, _, hlam⟩ ↦ Matrix.ext fun x y ↦ ?_,
    fun hmat ↦ ⟨hOne.card_points, hb, hkv, hOne, fun i hi x y hAxy ↦ ?_⟩⟩
  · rw [transpose_mul_incidenceMatrix_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases hxy : x = y
    · subst hxy
      have hsum0 : (∑ i ∈ Finset.univ.erase i₀, (lam i : ℂ) • A i) x x = 0 := by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun i hi ↦ by
          simp [Matrix.smul_apply, scheme_diag_zero hA (Finset.mem_erase.mp hi).1 x]
      rw [card_filter_diag_eq_pointPencil, hOne.card_pointPencil x, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, hsum0, add_zero]
    · rw [Matrix.one_apply_ne hxy, smul_zero, zero_add]
      obtain ⟨k₀, hk₀, _⟩ := hA.existsUnique_apply_eq_one x y
      have hk₀_ne : k₀ ≠ i₀ := fun heq ↦ by
        subst heq; rw [hA.apply_i₀, Matrix.one_apply_ne hxy] at hk₀; exact zero_ne_one hk₀
      rw [sum_erase_smul_scheme_apply hA (fun i ↦ (lam i : ℂ)) hk₀ hk₀_ne,
        hlam k₀ hk₀_ne x y hk₀]
  · have hev := congr_fun (congr_fun hmat x) y
    have hxy : x ≠ y := fun heq ↦
      one_ne_zero (hAxy.symm.trans (heq ▸ scheme_diag_zero hA hi x))
    rw [transpose_mul_incidenceMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hxy, smul_zero, zero_add,
      sum_erase_smul_scheme_apply hA (fun j ↦ (lam j : ℂ)) hAxy hi] at hev
    exact Nat.cast_injective hev

/-- Any `1`-design whose concurrence matrix `N Nᵀ` lies in the Bose–Mesner algebra of an
association scheme `hA` (with `k < v`) is a PBIBD with respect to `hA`. -/
theorem isPBIBD_of_oneDesign_of_mem_boseMesnerSubalgebra {P B I : Type*} [Fintype P]
    [DecidableEq P] [Fintype B] [Fintype I] {i₀ : I} {A : I → Matrix P P ℂ}
    (hA : IsAssociationScheme i₀ A) {blocks : B → Finset P} {v b k r : ℕ}
    (hb : Fintype.card B = b) (hkv : k < v) (hOne : BlockIncidence.IsOneDesign blocks v k r)
    (hmem : (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks ∈
      hA.boseMesnerSubalgebra) :
    ∃ lam : I → ℕ, IsPBIBD hA blocks v b k r lam := by
  classical
  obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubalgebra_iff.mp hmem
  have hex : ∀ i : I, ∃ p : P × P, A i p.1 p.2 = 1 := fun i ↦
    let ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero (hA.isZeroOneMatrix i) (hA.ne_zero i)
    ⟨(x, y), hxy⟩
  let lam : I → ℕ := fun i ↦
    ((Finset.univ : Finset B).filter fun blk ↦
      (hex i).choose.1 ∈ blocks blk ∧ (hex i).choose.2 ∈ blocks blk).card
  refine ⟨lam, hOne.card_points, hb, hkv, hOne, fun i _ x y hAxy ↦ ?_⟩
  have heval : ∀ u v : P, A i u v = 1 →
      (((Finset.univ : Finset B).filter fun blk ↦ u ∈ blocks blk ∧ v ∈ blocks blk).card : ℂ) =
        c i := fun u v huv ↦ by
    have hev := congr_fun (congr_fun hc u) v
    rw [transpose_mul_incidenceMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single i] at hev
    · simpa [Matrix.smul_apply, huv] using hev
    · intro j _ hji
      have h0 := apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes huv hji
      simp [Matrix.smul_apply, h0]
    · simp
  exact Nat.cast_injective ((heval x y hAxy).trans (heval _ _ (hex i).choose_spec).symm)

/-- A design `blocks : B → Finset P` is *obtained from* a simple graph `X` if `N Nᵀ ∈ 𝒜(X)`
(`main.tex:830`). -/
def IsDesignObtainedFrom {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B]
    (blocks : B → Finset P) (X : SimpleGraph P) [DecidableRel X.Adj] : Prop :=
  (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks ∈
    X.adjacencyAlgebra ℂ
/-- Definitional unfolding of `IsDesignObtainedFrom`. -/
theorem isDesignObtainedFrom_def {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B]
    (blocks : B → Finset P) (X : SimpleGraph P) [DecidableRel X.Adj] :
    IsDesignObtainedFrom blocks X ↔
      (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks ∈
        X.adjacencyAlgebra ℂ := by rfl
/-- Characterization of `IsDesignObtainedFrom`. -/
@[simp] theorem isDesignObtainedFrom_iff {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B]
    {blocks : B → Finset P} {X : SimpleGraph P} [DecidableRel X.Adj] :
    IsDesignObtainedFrom blocks X ↔
      (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks ∈
        X.adjacencyAlgebra ℂ := by rfl

/-- Every BIBD on `|P| ≥ 2` points is obtained from any pattern polynomial graph `X` on `P`
(`main.tex:831–832`). -/
theorem isDesignObtainedFrom_of_isBIBD {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hB : BlockIncidence.IsBIBD blocks v k l)
    (hcard : 2 ≤ Fintype.card P) (X : SimpleGraph P) [DecidableRel X.Adj]
    (hPP : IsPatternPolynomial X) :
    IsDesignObtainedFrom blocks X := by
  have _ : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hOne := hB.isOneDesign (hB.le_of_isTDesign (hB.card_points ▸ hcard)).1
  have hJ : allOnes P ℂ ∈ X.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff X).mpr (lem_pp_connected_and_regular X hPP)
  have hmat :
      (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks =
        ((((v - 1) * l / (k - 1) : ℕ) : ℂ) - (l : ℂ)) • (1 : Matrix P P ℂ) +
          (l : ℂ) • allOnes P ℂ := by
    ext x y; rw [transpose_mul_incidenceMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, allOnes_apply, smul_eq_mul, smul_eq_mul, mul_one]
    by_cases hxy : x = y
    · subst hxy
      rw [card_filter_diag_eq_pointPencil, hOne.card_pointPencil x, Matrix.one_apply_eq,
        mul_one]; ring
    · rw [hB.card_filter_pair_eq hxy, Matrix.one_apply_ne hxy, mul_zero, zero_add]
  rw [isDesignObtainedFrom_iff, hmat]
  exact (X.adjacencyAlgebra ℂ).add_mem
    ((X.adjacencyAlgebra ℂ).smul_mem (X.adjacencyAlgebra ℂ).one_mem _)
    ((X.adjacencyAlgebra ℂ).smul_mem hJ _)

/-- Every `Finset.IsBIBD` on `|P| ≥ 2` points is obtained from any pattern polynomial graph `X`. -/
theorem isDesignObtainedFrom_of_finset_isBIBD {P : Type*} [Fintype P] [DecidableEq P]
    {B : Finset (Finset P)} {v k l : ℕ} (hB : B.IsBIBD v k l) (hcard : 2 ≤ Fintype.card P)
    (X : SimpleGraph P) [DecidableRel X.Adj] (hPP : IsPatternPolynomial X) :
    IsDesignObtainedFrom (fun b : B ↦ b.1) X :=
  isDesignObtainedFrom_of_isBIBD (Finset.isBIBD_iff_blockIncidence.mp hB) hcard X hPP

/-- Every `t`-design with `2 ≤ t ≤ k ≤ |P|` is obtained from any pattern polynomial graph `X`
(`main.tex:832`). -/
theorem isDesignObtainedFrom_of_isTDesign {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B]
    {blocks : B → Finset P} {t v k l : ℕ} (hB : BlockIncidence.IsTDesign blocks t v k l)
    (ht : 2 ≤ t) (htk : t ≤ k) (hkv : k ≤ Fintype.card P) (X : SimpleGraph P) [DecidableRel X.Adj]
    (hPP : IsPatternPolynomial X) :
    IsDesignObtainedFrom blocks X :=
  isDesignObtainedFrom_of_isBIBD (hB.of_le (s := 2) ht htk (hB.card_points ▸ hkv))
    (by omega) X hPP

end PBIBDAndObtainedFrom

/-! ### Section 5.5: Edge Design `𝒟₁ = (V(Y), E(Y))` (`main.tex:833–834`) -/

section EdgeDesign

/-- Every graph `Y` whose adjacency matrix lies in `𝒜(X)` for a pattern polynomial graph `X` is
regular (`main.tex:833`). -/
theorem isRegular_of_isGraphPolynomialIn {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (hPP : IsPatternPolynomial X) (hYX : IsGraphPolynomialIn Y X) :
    ∃ d : ℕ, Y.IsRegularOfDegree d := by
  have hJ : allOnes P ℂ ∈ X.adjacencyAlgebra ℂ :=
    (lem_J_allOnes_mem_adjacencyAlgebra_iff X).mpr (lem_pp_connected_and_regular X hPP)
  have hcomm := X.mul_comm_of_mem_adjacencyAlgebra (isGraphPolynomialIn_iff.mp hYX) hJ
  let u₀ := Classical.arbitrary P
  refine ⟨Y.degree u₀, fun v ↦ ?_⟩
  have hsum : ∀ x : P, (∑ w : P, Y.adjMatrix ℂ x w) = (Y.degree x : ℂ) := fun x ↦ by
    rw [← Y.card_neighborFinset_eq_degree,
      show Y.neighborFinset x = Finset.univ.filter (Y.Adj x) from by
        ext w; simp [SimpleGraph.mem_neighborFinset],
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [SimpleGraph.adjMatrix_apply]
  have hev := congr_fun (congr_fun hcomm v) u₀
  rw [Matrix.mul_apply, Matrix.mul_apply] at hev
  simp_rw [allOnes_apply, mul_one, one_mul, hsum] at hev
  have hcol : (∑ x : P, Y.adjMatrix ℂ x u₀) = (Y.degree u₀ : ℂ) := by
    rw [← hsum u₀]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  rw [hcol] at hev
  exact Nat.cast_injective hev

/-- The edge blocks of a finite simple graph `Y`, indexed by `Y.edgeFinset` (`main.tex:833`). -/
def edgeBlocks {P : Type*} [DecidableEq P] (Y : SimpleGraph P) [Fintype Y.edgeSet] :
    Y.edgeFinset → Finset P := fun e ↦ e.1.toFinset
/-- Definitional unfolding of `edgeBlocks`. -/
theorem edgeBlocks_def {P : Type*} [DecidableEq P] (Y : SimpleGraph P) [Fintype Y.edgeSet] :
    edgeBlocks Y = fun e : Y.edgeFinset ↦ e.1.toFinset := by rfl
/-- Evaluation of `edgeBlocks`. -/
@[simp] theorem edgeBlocks_apply {P : Type*} [DecidableEq P] (Y : SimpleGraph P)
    [Fintype Y.edgeSet] (e : Y.edgeFinset) : edgeBlocks Y e = e.1.toFinset := by rfl
/-- Every block of `edgeBlocks Y` has cardinality `2`. -/
theorem edgeBlocks_card {P : Type*} [DecidableEq P] (Y : SimpleGraph P) [Fintype Y.edgeSet]
    (e : Y.edgeFinset) : (edgeBlocks Y e).card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e.1 (Y.not_isDiag_of_mem_edgeSet (Y.mem_edgeFinset.mp e.2))

private lemma card_filter_mem_edgeBlocks {P : Type*} [Fintype P] [DecidableEq P]
    (Y : SimpleGraph P) [DecidableRel Y.Adj] (x : P) :
    ((Finset.univ : Finset Y.edgeFinset).filter fun e ↦ x ∈ edgeBlocks Y e).card =
      Y.degree x := by
  rw [← Y.card_neighborFinset_eq_degree]; symm
  refine Finset.card_bij (fun w hw ↦
      ⟨s(x, w), Y.mem_edgeFinset.mpr ((Y.mem_neighborFinset x w).mp hw)⟩)
    (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x w)⟩) ?_ ?_
  · intro w₁ _ w₂ hw₂ heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm (Y.ne_of_adj ((Y.mem_neighborFinset x w₂).mp hw₂)).symm
  · intro e he
    have hmem : x ∈ e.1 := Sym2.mem_toFinset.mp (Finset.mem_filter.mp he).2
    have hspec : s(x, hmem.other) = e.1 := Sym2.other_spec hmem
    exact ⟨hmem.other, (Y.mem_neighborFinset x _).mpr (by
      have hes := Y.mem_edgeFinset.mp e.2; rwa [← hspec] at hes), Subtype.ext hspec⟩

/-- Point-edge incidence identity `N Nᵀ = D + A(Y)` (`main.tex:833`). -/
theorem edgeBlocks_incidenceMatrix_transpose_mul {P : Type*} [Fintype P] [DecidableEq P]
    (Y : SimpleGraph P) [DecidableRel Y.Adj] :
    (BlockIncidence.incidenceMatrix ℂ (edgeBlocks Y))ᵀ *
        BlockIncidence.incidenceMatrix ℂ (edgeBlocks Y) =
      Matrix.diagonal (fun v ↦ (Y.degree v : ℂ)) + Y.adjMatrix ℂ := by
  ext x y
  rw [transpose_mul_incidenceMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, ↓reduceIte, Y.loopless.irrefl x, add_zero]
    exact congrArg Nat.cast (card_filter_mem_edgeBlocks Y x)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, zero_add]
    by_cases hadj : Y.Adj x y
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      have hfilt : ((Finset.univ : Finset Y.edgeFinset).filter fun e ↦
          x ∈ edgeBlocks Y e ∧ y ∈ edgeBlocks Y e) = {⟨s(x, y), Y.mem_edgeFinset.mpr hadj⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeBlocks_apply,
          Sym2.mem_toFinset, Finset.mem_singleton, Subtype.ext_iff]
        exact ⟨fun h ↦ (Sym2.mem_and_mem_iff hxy).mp h,
          fun h ↦ h ▸ ⟨Sym2.mem_mk_left x y, Sym2.mem_mk_right x y⟩⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      have hfilt : ((Finset.univ : Finset Y.edgeFinset).filter fun e ↦
          x ∈ edgeBlocks Y e ∧ y ∈ edgeBlocks Y e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ ⟨hx, hy⟩
        rw [edgeBlocks_apply, Sym2.mem_toFinset] at hx hy
        have heq := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
        have hes := Y.mem_edgeFinset.mp e.2; rw [heq] at hes; exact hadj hes
      rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- If `Y` is `d`-regular, then `edgeBlocks Y` is a `1-(|P|, 2, d)` design. -/
theorem edgeDesign_isOneDesign {P : Type*} [Fintype P] [DecidableEq P] {Y : SimpleGraph P}
    [DecidableRel Y.Adj] {d : ℕ} (hreg : Y.IsRegularOfDegree d) :
    BlockIncidence.IsOneDesign (edgeBlocks Y) (Fintype.card P) 2 d where
  card_points := rfl
  card_blocks := edgeBlocks_card Y
  card_pointPencil x := by
    rw [show BlockIncidence.pointPencil (edgeBlocks Y) x =
        (Finset.univ : Finset Y.edgeFinset).filter fun e ↦ x ∈ edgeBlocks Y e from
      Finset.ext fun e ↦ by simp [BlockIncidence.mem_pointPencil],
      card_filter_mem_edgeBlocks Y x, hreg.degree_eq x]

/-- If `Y` is a polynomial in a pattern polynomial graph `X`, then `edgeBlocks Y` is obtained from
`X` (`main.tex:833`). -/
theorem edgeDesign_isDesignObtainedFrom {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (hPP : IsPatternPolynomial X) (hYX : IsGraphPolynomialIn Y X) :
    IsDesignObtainedFrom (edgeBlocks Y) X := by
  obtain ⟨d, hreg⟩ := isRegular_of_isGraphPolynomialIn hPP hYX
  rw [isDesignObtainedFrom_iff, edgeBlocks_incidenceMatrix_transpose_mul]
  have hdiag : Matrix.diagonal (fun v : P ↦ (Y.degree v : ℂ)) = (d : ℂ) • 1 := by
    ext u v; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h <;> simp [hreg.degree_eq, *]
  rw [hdiag]
  exact (X.adjacencyAlgebra ℂ).add_mem
    ((X.adjacencyAlgebra ℂ).smul_mem (X.adjacencyAlgebra ℂ).one_mem _)
    (isGraphPolynomialIn_iff.mp hYX)

/-- If `Y` is a polynomial in a pattern polynomial graph `X` on `|P| > 2` vertices, then the edge
design `𝒟₁ = (V(Y), E(Y))` is a `PBIBD` with respect to `graphPatternMatrices X` of
`matMinpolyDeg (X.adjMatrix ℂ) - 1` associate classes (`main.tex:833–834`). -/
theorem edgeDesign_isPBIBD {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (hcard : 2 < Fintype.card P) {X Y : SimpleGraph P} [DecidableRel X.Adj]
    [DecidableRel Y.Adj] (hPP : IsPatternPolynomial X) (hYX : IsGraphPolynomialIn Y X) :
    ∃ (d : ℕ) (lam : ↥(graphPatternMatrices X) → ℕ),
      IsPBIBD (isSymmAssociationScheme_graphPatternMatrices X hPP).1 (edgeBlocks Y)
        (Fintype.card P) Y.edgeFinset.card 2 d lam ∧
      IsDesignObtainedFrom (edgeBlocks Y) X ∧
      Fintype.card {i : ↥(graphPatternMatrices X) //
        i ≠ ⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial X hPP⟩} =
        matMinpolyDeg (X.adjMatrix ℂ) - 1 := by
  obtain ⟨d, hreg⟩ := isRegular_of_isGraphPolynomialIn hPP hYX
  have hObt := edgeDesign_isDesignObtainedFrom hPP hYX
  have hmem : (BlockIncidence.incidenceMatrix ℂ (edgeBlocks Y))ᵀ *
      BlockIncidence.incidenceMatrix ℂ (edgeBlocks Y) ∈
      (isSymmAssociationScheme_graphPatternMatrices X hPP).1.boseMesnerSubalgebra := by
    rw [boseMesnerSubalgebra_graphPatternMatrices X hPP]; exact hObt
  obtain ⟨lam, hPBIBD⟩ := isPBIBD_of_oneDesign_of_mem_boseMesnerSubalgebra
    (isSymmAssociationScheme_graphPatternMatrices X hPP).1
    (b := Y.edgeFinset.card) (Fintype.card_coe _) hcard (edgeDesign_isOneDesign hreg) hmem
  exact ⟨d, lam, hPBIBD, hObt, isSymmAssociationScheme_card_classes X hPP⟩

end EdgeDesign

/-! ### Section 5.6: Neighborhood Designs `𝒟₂` and `𝒟₃`, Errata, and Non-Vacuity -/

section NeighborhoodDesigns

/-- Vertex-indexed open-neighborhood block family `𝒟₂` of `Y` (`main.tex:838–845`). -/
def openNbrBlocks {P : Type*} [Fintype P] (Y : SimpleGraph P)
    [DecidableRel Y.Adj] (v : P) : Finset P := Y.neighborFinset v
/-- Definitional unfolding of `openNbrBlocks`. -/
theorem openNbrBlocks_def {P : Type*} [Fintype P] (Y : SimpleGraph P) [DecidableRel Y.Adj] :
    openNbrBlocks Y = fun v ↦ Y.neighborFinset v := by rfl
/-- Evaluation of `openNbrBlocks`. -/
@[simp] theorem openNbrBlocks_apply {P : Type*} [Fintype P] (Y : SimpleGraph P)
    [DecidableRel Y.Adj] (v : P) : openNbrBlocks Y v = Y.neighborFinset v := by rfl

/-- Vertex-indexed closed-neighborhood block family `𝒟₃` of `Y` (`main.tex:838–845`). -/
def closedNbrBlocks {P : Type*} [Fintype P] [DecidableEq P] (Y : SimpleGraph P)
    [DecidableRel Y.Adj] (v : P) : Finset P := insert v (Y.neighborFinset v)
/-- Definitional unfolding of `closedNbrBlocks`. -/
theorem closedNbrBlocks_def {P : Type*} [Fintype P] [DecidableEq P] (Y : SimpleGraph P)
    [DecidableRel Y.Adj] : closedNbrBlocks Y = fun v ↦ insert v (Y.neighborFinset v) := by rfl
/-- Evaluation of `closedNbrBlocks`. -/
@[simp] theorem closedNbrBlocks_apply {P : Type*} [Fintype P] [DecidableEq P] (Y : SimpleGraph P)
    [DecidableRel Y.Adj] (v : P) : closedNbrBlocks Y v = insert v (Y.neighborFinset v) := by rfl

/-- The transposed incidence matrix of `openNbrBlocks Y` is `Y.adjMatrix ℂ` (`main.tex:844–845`).
-/
theorem openNbrBlocks_incidenceMatrix_transpose {P : Type*} [Fintype P]
    (Y : SimpleGraph P) [DecidableRel Y.Adj] :
    (BlockIncidence.incidenceMatrix ℂ (openNbrBlocks Y))ᵀ = Y.adjMatrix ℂ := by
  classical
  ext x y
  rw [Matrix.transpose_apply, BlockIncidence.incidenceMatrix_apply, openNbrBlocks_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hadj : Y.Adj x y
  · simp [hadj, (Y.mem_neighborFinset y x).mpr hadj.symm]
  · simp [hadj, show x ∉ Y.neighborFinset y from
      fun h ↦ hadj ((Y.mem_neighborFinset y x).mp h).symm]

/-- The transposed incidence matrix of `closedNbrBlocks Y` is `1 + Y.adjMatrix ℂ`
(`main.tex:845–846`). -/
theorem closedNbrBlocks_incidenceMatrix_transpose {P : Type*} [Fintype P] [DecidableEq P]
    (Y : SimpleGraph P) [DecidableRel Y.Adj] :
    (BlockIncidence.incidenceMatrix ℂ (closedNbrBlocks Y))ᵀ = 1 + Y.adjMatrix ℂ := by
  ext x y
  rw [Matrix.transpose_apply, BlockIncidence.incidenceMatrix_apply, closedNbrBlocks_apply,
    Matrix.add_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : Y.Adj x y
    · simp [hxy, hadj, (Y.mem_neighborFinset y x).mpr hadj.symm]
    · simp [hxy, hadj, show x ∉ Y.neighborFinset y from
        fun h ↦ hadj ((Y.mem_neighborFinset y x).mp h).symm]

/-- If `Y` is `k`-regular, `𝒟₂` is a `1-(|P|, k, k)` design (`main.tex:846–850`). -/
theorem openNbrDesign_isOneDesign {P : Type*} [Fintype P] {Y : SimpleGraph P}
    [DecidableRel Y.Adj] {k : ℕ} (hreg : Y.IsRegularOfDegree k) :
    BlockIncidence.IsOneDesign (openNbrBlocks Y) (Fintype.card P) k k where
  card_points := rfl
  card_blocks v := by rw [openNbrBlocks_apply, Y.card_neighborFinset_eq_degree, hreg.degree_eq v]
  card_pointPencil x := by
    rw [show BlockIncidence.pointPencil (openNbrBlocks Y) x = Y.neighborFinset x from
      Finset.ext fun b ↦ by simp [BlockIncidence.mem_pointPencil, SimpleGraph.adj_comm],
      Y.card_neighborFinset_eq_degree, hreg.degree_eq x]

/-- If `Y` is `k`-regular, `𝒟₃` is a `1-(|P|, k + 1, k + 1)` design (`main.tex:846–850`). -/
theorem closedNbrDesign_isOneDesign {P : Type*} [Fintype P] [DecidableEq P] {Y : SimpleGraph P}
    [DecidableRel Y.Adj] {k : ℕ} (hreg : Y.IsRegularOfDegree k) :
    BlockIncidence.IsOneDesign (closedNbrBlocks Y) (Fintype.card P) (k + 1) (k + 1) where
  card_points := rfl
  card_blocks v := by
    rw [closedNbrBlocks_apply, Finset.card_insert_of_notMem (Y.notMem_neighborFinset_self v),
      Y.card_neighborFinset_eq_degree, hreg.degree_eq v]
  card_pointPencil x := by
    rw [show BlockIncidence.pointPencil (closedNbrBlocks Y) x = insert x (Y.neighborFinset x) from
      Finset.ext fun b ↦ by simp [BlockIncidence.mem_pointPencil, SimpleGraph.adj_comm, eq_comm],
      Finset.card_insert_of_notMem (Y.notMem_neighborFinset_self x),
      Y.card_neighborFinset_eq_degree, hreg.degree_eq x]

/-- If `Y` is a polynomial in `X`, then `𝒟₂` is obtained from `X`. -/
theorem openNbrDesign_isDesignObtainedFrom {P : Type*} [Fintype P] [DecidableEq P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (hYX : IsGraphPolynomialIn Y X) : IsDesignObtainedFrom (openNbrBlocks Y) X := by
  have hN : BlockIncidence.incidenceMatrix ℂ (openNbrBlocks Y) = Y.adjMatrix ℂ := by
    have hT := congrArg Matrix.transpose (openNbrBlocks_incidenceMatrix_transpose Y)
    rwa [Matrix.transpose_transpose, Y.isSymm_adjMatrix.eq] at hT
  rw [isDesignObtainedFrom_iff, openNbrBlocks_incidenceMatrix_transpose, hN]
  exact (X.adjacencyAlgebra ℂ).mul_mem (isGraphPolynomialIn_iff.mp hYX)
    (isGraphPolynomialIn_iff.mp hYX)

/-- If `Y` is a polynomial in `X`, then `𝒟₃` is obtained from `X`. -/
theorem closedNbrDesign_isDesignObtainedFrom {P : Type*} [Fintype P] [DecidableEq P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj]
    (hYX : IsGraphPolynomialIn Y X) : IsDesignObtainedFrom (closedNbrBlocks Y) X := by
  have hN : BlockIncidence.incidenceMatrix ℂ (closedNbrBlocks Y) = 1 + Y.adjMatrix ℂ := by
    have hT := congrArg Matrix.transpose (closedNbrBlocks_incidenceMatrix_transpose Y)
    rwa [Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_one,
      Y.isSymm_adjMatrix.eq] at hT
  rw [isDesignObtainedFrom_iff, closedNbrBlocks_incidenceMatrix_transpose, hN]
  have h1A := (X.adjacencyAlgebra ℂ).add_mem (X.adjacencyAlgebra ℂ).one_mem
    (isGraphPolynomialIn_iff.mp hYX)
  exact (X.adjacencyAlgebra ℂ).mul_mem h1A h1A

private lemma nbrDesign_isPBIBD_aux {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    {X : SimpleGraph P} [DecidableRel X.Adj] (hPP : IsPatternPolynomial X)
    {blocks : P → Finset P} {k : ℕ} (hk : k < Fintype.card P)
    (hOne : BlockIncidence.IsOneDesign blocks (Fintype.card P) k k)
    (hObt : IsDesignObtainedFrom blocks X) :
    ∃ lam : ↥(graphPatternMatrices X) → ℕ,
      IsPBIBD (isSymmAssociationScheme_graphPatternMatrices X hPP).1 blocks
        (Fintype.card P) (Fintype.card P) k k lam ∧
      IsDesignObtainedFrom blocks X ∧
      Fintype.card {i : ↥(graphPatternMatrices X) //
        i ≠ ⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial X hPP⟩} =
        matMinpolyDeg (X.adjMatrix ℂ) - 1 := by
  have hmem : (BlockIncidence.incidenceMatrix ℂ blocks)ᵀ * BlockIncidence.incidenceMatrix ℂ blocks ∈
      (isSymmAssociationScheme_graphPatternMatrices X hPP).1.boseMesnerSubalgebra := by
    rw [boseMesnerSubalgebra_graphPatternMatrices X hPP]; exact hObt
  obtain ⟨lam, hPBIBD⟩ := isPBIBD_of_oneDesign_of_mem_boseMesnerSubalgebra
    (isSymmAssociationScheme_graphPatternMatrices X hPP).1 rfl hk hOne hmem
  exact ⟨lam, hPBIBD, hObt, isSymmAssociationScheme_card_classes X hPP⟩

/-- **Neighborhood Design Lemma for `𝒟₂` (`main.tex:857–862`)**: if a `k`-regular graph `Y` is a
polynomial in a pattern polynomial graph `X` on nonempty `P`, then `𝒟₂` is a `PBIBD` with
parameters `(|P|, |P|, k, k, λ)` obtained from `X`. -/
theorem openNbrDesign_isPBIBD {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj] {k : ℕ}
    (hPP : IsPatternPolynomial X) (hreg : Y.IsRegularOfDegree k)
    (hYX : IsGraphPolynomialIn Y X) :
    ∃ lam : ↥(graphPatternMatrices X) → ℕ,
      IsPBIBD (isSymmAssociationScheme_graphPatternMatrices X hPP).1 (openNbrBlocks Y)
        (Fintype.card P) (Fintype.card P) k k lam ∧
      IsDesignObtainedFrom (openNbrBlocks Y) X ∧
      Fintype.card {i : ↥(graphPatternMatrices X) //
        i ≠ ⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial X hPP⟩} =
        matMinpolyDeg (X.adjMatrix ℂ) - 1 :=
  nbrDesign_isPBIBD_aux hPP (by
    let v₀ := Classical.arbitrary P
    simpa [hreg.degree_eq v₀] using Y.degree_lt_card_verts v₀)
    (openNbrDesign_isOneDesign hreg) (openNbrDesign_isDesignObtainedFrom hYX)

/-- **Neighborhood Design Lemma for `𝒟₃` (`main.tex:857–862`)**: if a `k`-regular graph `Y` with
`k + 1 < |P|` is a polynomial in a pattern polynomial graph `X` on nonempty `P`, then `𝒟₃` is a
`PBIBD` with parameters `(|P|, |P|, k + 1, k + 1, λ')` obtained from `X`. -/
theorem closedNbrDesign_isPBIBD {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    {X Y : SimpleGraph P} [DecidableRel X.Adj] [DecidableRel Y.Adj] {k : ℕ}
    (hPP : IsPatternPolynomial X) (hreg : Y.IsRegularOfDegree k)
    (hk : k + 1 < Fintype.card P) (hYX : IsGraphPolynomialIn Y X) :
    ∃ lam' : ↥(graphPatternMatrices X) → ℕ,
      IsPBIBD (isSymmAssociationScheme_graphPatternMatrices X hPP).1 (closedNbrBlocks Y)
        (Fintype.card P) (Fintype.card P) (k + 1) (k + 1) lam' ∧
      IsDesignObtainedFrom (closedNbrBlocks Y) X ∧
      Fintype.card {i : ↥(graphPatternMatrices X) //
        i ≠ ⟨1, one_mem_graphPatternMatrices_of_isPatternPolynomial X hPP⟩} =
        matMinpolyDeg (X.adjMatrix ℂ) - 1 :=
  nbrDesign_isPBIBD_aux hPP hk (closedNbrDesign_isOneDesign hreg)
    (closedNbrDesign_isDesignObtainedFrom hYX)

/-- **Erratum witnesses (`main.tex:839–844, 857–862`)**:
(1) on `cycleGraph 4`, the image set `{N(v)}` has only `2 < 4` distinct blocks;
(2) on `K_4 = (⊤ : SimpleGraph (Fin 4))`, `{N(v) ∪ {v}}` has `1 < 4` block and `3 + 1 = 4`. -/
theorem nbrDesign_set_and_incomplete_erratum :
    (Finset.univ.image fun v : Fin 4 ↦ (SimpleGraph.cycleGraph 4).neighborFinset v).card = 2 ∧
      2 < Fintype.card (Fin 4) ∧
      (Finset.univ.image fun v : Fin 4 ↦
        insert v ((⊤ : SimpleGraph (Fin 4)).neighborFinset v)).card = 1 ∧
      1 < Fintype.card (Fin 4) ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      ¬ (3 + 1 < Fintype.card (Fin 4)) := by
  have hc4 : (Finset.univ.image fun v : Fin 4 ↦
      (SimpleGraph.cycleGraph 4).neighborFinset v).card = 2 := by
    simp_rw [show ∀ v : Fin 4, (SimpleGraph.cycleGraph 4).neighborFinset v =
      Finset.univ.filter fun w : Fin 4 ↦ (SimpleGraph.cycleGraph 4).Adj v w from
      fun v ↦ Finset.ext fun w ↦ by simp [SimpleGraph.mem_neighborFinset]]; decide
  have hk4 : (Finset.univ.image fun v : Fin 4 ↦
      insert v ((⊤ : SimpleGraph (Fin 4)).neighborFinset v)).card = 1 := by
    have htop : ∀ v : Fin 4, insert v ((⊤ : SimpleGraph (Fin 4)).neighborFinset v) = Finset.univ :=
      fun v ↦ by rw [SimpleGraph.neighborFinset_top]; simp
    simp_rw [htop, Finset.image_const Finset.univ_nonempty, Finset.card_singleton]
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← (⊤ : SimpleGraph (Fin 4)).card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top]
    fin_cases v <;> decide
  exact ⟨hc4, by decide, hk4, by decide, hreg, by decide⟩

/-- `SimpleGraph.cycleGraph 4` is orbit polynomial and pattern polynomial. -/
theorem isPatternPolynomial_cycleGraph_four : IsPatternPolynomial (SimpleGraph.cycleGraph 4) := by
  refine isPatternPolynomial_of_isOrbitPolynomial ?_
  rw [isOrbitPolynomial_iff_adjacencyAlgebra_eq_centralizer]
  refine le_antisymm ?_ fun M hM ↦ ?_
  · rw [SimpleGraph.adjacencyAlgebra_def, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact adjMatrix_mem_graphCentralizerAlgebra _
  · rw [mem_graphCentralizerAlgebra_iff_entry_eq] at hM
    let shift (c : Fin 4) : SimpleGraph.cycleGraph 4 ≃g SimpleGraph.cycleGraph 4 :=
      ⟨Equiv.addRight c, by simp [SimpleGraph.cycleGraph_adj]⟩
    let negIso : SimpleGraph.cycleGraph 4 ≃g SimpleGraph.cycleGraph 4 :=
      ⟨Equiv.neg (Fin 4), by intro u v; fin_cases u <;> fin_cases v <;> decide⟩
    have hadj : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y ↔ y - x = 1 ∨ y - x = 3 := by
      intro x y; rw [SimpleGraph.cycleGraph_adj]; fin_cases x <;> fin_cases y <;> decide
    let A := (SimpleGraph.cycleGraph 4).adjMatrix ℂ
    let A_nat : Matrix (Fin 4) (Fin 4) ℕ :=
      Matrix.of fun x y ↦ if y - x = 1 ∨ y - x = 3 then 1 else 0
    have hA_apply : ∀ x y : Fin 4, A x y = if y - x = 1 ∨ y - x = 3 then 1 else 0 := fun x y ↦ by
      dsimp only [A]; rw [SimpleGraph.adjMatrix_apply]
      by_cases h : y - x = 1 ∨ y - x = 3 <;> simp [h, (hadj x y).mpr, mt (hadj x y).mp]
    let A2 : Matrix (Fin 4) (Fin 4) ℂ := (2⁻¹ : ℂ) • (A ^ 2) - 1
    have hA2_apply : ∀ u v : Fin 4, A2 u v = if v - u = 2 then 1 else 0 := fun u v ↦ by
      have hA_map : A = A_nat.map (Nat.castRingHom ℂ) := by
        ext x y; rw [Matrix.map_apply, hA_apply]; split_ifs with h <;> simp [A_nat, h]
      have hnat2 : (A_nat ^ 2) u v = if v - u = 0 ∨ v - u = 2 then 2 else 0 := by
        fin_cases u <;> fin_cases v <;> decide
      have hsq : (A ^ 2) u v = if v - u = 0 ∨ v - u = 2 then (2 : ℂ) else 0 := by
        rw [hA_map, ← Matrix.map_pow, Matrix.map_apply, hnat2]; split_ifs <;> simp
      simp only [A2, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsq]
      by_cases h0 : u = v
      · subst h0; simp
      · have hne0 : v - u ≠ 0 := fun h ↦ h0 (sub_eq_zero.mp h).symm
        by_cases h2 : v - u = 2 <;> simp [h0, hne0, h2]
    have hM_eq : M = M 0 0 • 1 + M 0 1 • A + M 0 2 • A2 := by
      ext u v
      have hshift := (hM (shift (-u)) u v).symm
      have hneg := (hM negIso 0 1).symm
      simp only [shift, negIso, RelIso.coe_fn_mk, Equiv.coe_addRight, Equiv.neg_apply,
        add_neg_cancel, ← sub_eq_add_neg, neg_zero, show (-(1 : Fin 4) : Fin 4) = 3 by decide]
        at hshift hneg
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, hA_apply, hA2_apply, hshift]
      generalize hvu : v - u = d at *
      have hsub0 : u = v ↔ d = 0 := hvu ▸ ⟨fun h ↦ by simp [h], fun h ↦ (sub_eq_zero.mp h).symm⟩
      fin_cases d <;> simp [hsub0, hneg]
    let 𝒜 := (SimpleGraph.cycleGraph 4).adjacencyAlgebra ℂ
    have hA : A ∈ 𝒜 := (SimpleGraph.cycleGraph 4).adjMatrix_mem_adjacencyAlgebra ℂ
    rw [hM_eq]
    exact 𝒜.add_mem (𝒜.add_mem (𝒜.smul_mem 𝒜.one_mem _) (𝒜.smul_mem hA _))
      (𝒜.smul_mem (𝒜.sub_mem (𝒜.smul_mem (pow_mem hA 2) _) 𝒜.one_mem) _)

/-- Joint non-vacuity theorem on `SimpleGraph.cycleGraph 4` (`v = 4`, `k = 2`, `k + 1 = 3`)
instantiating the association scheme, `edgeDesign`, `openNbrDesign`, `closedNbrDesign`, and the
`Fin 4` `2-(4, 3, 2)` BIBD simultaneously. -/
theorem designs_joint_nonvacuity_cycleGraph_four :
    let G := SimpleGraph.cycleGraph 4
    let B : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
    IsPatternPolynomial G ∧ G.IsRegularOfDegree 2 ∧ IsDesignObtainedFrom (fun b : B ↦ b.1) G ∧
      (∃ (d : ℕ) (lam₁ : ↥(graphPatternMatrices G) → ℕ),
        IsPBIBD (isSymmAssociationScheme_graphPatternMatrices G
          isPatternPolynomial_cycleGraph_four).1 (edgeBlocks G) 4 G.edgeFinset.card 2 d lam₁) ∧
      (∃ lam₂ : ↥(graphPatternMatrices G) → ℕ,
        IsPBIBD (isSymmAssociationScheme_graphPatternMatrices G
          isPatternPolynomial_cycleGraph_four).1 (openNbrBlocks G) 4 4 2 2 lam₂) ∧
      (∃ lam₃ : ↥(graphPatternMatrices G) → ℕ,
        IsPBIBD (isSymmAssociationScheme_graphPatternMatrices G
          isPatternPolynomial_cycleGraph_four).1 (closedNbrBlocks G) 4 4 3 3 lam₃) := by
  intro G B
  have hPP := isPatternPolynomial_cycleGraph_four
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree,
      show G.neighborFinset v = Finset.univ.filter fun w : Fin 4 ↦ G.Adj v w from
        Finset.ext fun w ↦ by simp [SimpleGraph.mem_neighborFinset]]
    fin_cases v <;> decide
  have hGG : IsGraphPolynomialIn G G :=
    isGraphPolynomialIn_iff.mpr (G.adjMatrix_mem_adjacencyAlgebra ℂ)
  obtain ⟨d, lam₁, hPB1, _⟩ := edgeDesign_isPBIBD (by decide : 2 < Fintype.card (Fin 4)) hPP hGG
  obtain ⟨lam₂, hPB2, _⟩ := openNbrDesign_isPBIBD hPP hreg hGG
  obtain ⟨lam₃, hPB3, _⟩ := closedNbrDesign_isPBIBD hPP hreg
    (by decide : 2 + 1 < Fintype.card (Fin 4)) hGG
  exact ⟨hPP, hreg,
    isDesignObtainedFrom_of_finset_isBIBD Finset.isBIBD_powersetCard_three_fin_four
      (by decide) G hPP,
    ⟨d, lam₁, by simpa using hPB1⟩, ⟨lam₂, by simpa using hPB2⟩, ⟨lam₃, by simpa using hPB3⟩⟩

end NeighborhoodDesigns

end Papers.arxiv_1106_4745
