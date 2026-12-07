module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Tran Thi Hieu
   Nghia, "Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals",
   arXiv:1101.2181 (v2), https://arxiv.org/abs/1101.2181. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1101_2181.GeneralResults
public import Papers.arxiv_1101_2181.ClassificationLemmas

/-!
# Decomposable Splitting, Derived-Series Dimensions, and Reduced Basis for MD5-Algebras

Formalization of the first half of the proof of Theorem 2.2.1 (Subsection 2.2) from Le Anh Vu,
Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras Having
Non-Commutative Derived Ideals*, `arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`). All
proofs use standard Lean axioms.

## Source correspondence

* `main.tex:335`, `main.tex:378` (Theorem 2.2.1(i), decomposable splitting):
  `exists_mdAlgebra_factors_le_four_of_isDecomposable`.
* `main.tex:379-380` (derived-series dimension reduction $\dim L^1 = 3$ and $\dim L^2 = 1$):
  `finrank_derivedSeries_one_and_two_of_isMD5_nonabelian`.
* `main.tex:380-437` (Remarks a–d, reduced Lie brackets, and Jacobi Relations (I)–(II)):
  `derivedOne_basis_of_span`, `exists_reduced_basis_of_isMD5_nonabelian`.

## Main declarations

* `exists_mdAlgebra_factors_le_four_of_isDecomposable`: decomposable $\mathrm{MD}5$-algebras split
  as direct products of nontrivial MD-algebra Lie ideals of dimension at most $4$.
* `finrank_derivedSeries_one_and_two_of_isMD5_nonabelian`: any $\mathrm{MD}5$-algebra with
  non-abelian derived ideal satisfies $\dim_{\mathbb{R}} L^1 = 3$ and $\dim_{\mathbb{R}} L^2 = 1$.
* `derivedOne_basis_of_span`: constructs an ordered `Fin 3` basis of $L^1$ from an adapted
  `Fin 5` basis whose last three vectors span $L^1$.
* `exists_reduced_basis_of_isMD5_nonabelian`: constructs the normalized adapted basis satisfying
  Remarks a–d and the Jacobi commutator identities (I)–(II).
-/

public section

open Module (Basis finrank)

namespace Papers.arxiv_1101_2181

/-! ### Part 1: Decomposable Splitting and Derived-Series Dimensions -/

section DecomposableAndDimensions
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Any decomposable $\mathrm{MD}5$-algebra splits as a direct product $L \cong H \times K$ of two
nontrivial Lie ideals $H, K \triangleleft L$ that are MD-algebras of dimension between $1$ and $4$
with $\dim_{\mathbb{R}} H + \dim_{\mathbb{R}} K = 5$. -/
theorem exists_mdAlgebra_factors_le_four_of_isDecomposable
    (hMD5 : IsMDnAlgebra 5 L) (hdec : IsDecomposable L) :
    ∃ H K : LieIdeal ℝ L,
      Nontrivial H ∧ Nontrivial K ∧ IsMDAlgebra H ∧ IsMDAlgebra K ∧
      1 ≤ finrank ℝ H ∧ finrank ℝ H ≤ 4 ∧ 1 ≤ finrank ℝ K ∧ finrank ℝ K ≤ 4 ∧
      finrank ℝ H + finrank ℝ K = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ H × K) := by
  have := hMD5.finiteDimensional
  obtain ⟨H, K, hH_nt, hK_nt, ⟨e⟩⟩ := isDecomposable_iff_exists_lieEquiv_prod.mp hdec
  have hMD_prod : IsMDAlgebra (H × K) := (isMDAlgebra_iff_of_lieEquiv e).mp hMD5.isMDAlgebra
  have hMD_H : IsMDAlgebra H := IsMDAlgebra.of_prod_left hMD_prod
  have hMD_K : IsMDAlgebra K := IsMDAlgebra.of_prod_right hMD_prod
  have hsum : finrank ℝ H + finrank ℝ K = 5 := by
    have h1 : finrank ℝ L = finrank ℝ (H × K) := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod] at h1
    exact h1.symm.trans hMD5.finrank_eq
  have hpos_H : 1 ≤ finrank ℝ H := Module.finrank_pos
  have hpos_K : 1 ≤ finrank ℝ K := Module.finrank_pos
  exact ⟨H, K, hH_nt, hK_nt, hMD_H, hMD_K, hpos_H, by omega, hpos_K, by omega, hsum, ⟨e⟩⟩

/-- Every $\mathrm{MD}5$-algebra whose first derived ideal $L^1 = [L, L]$ is non-abelian satisfies
$\dim_{\mathbb{R}} L^1 = 3$ and $\dim_{\mathbb{R}} L^2 = 1$. -/
theorem finrank_derivedSeries_one_and_two_of_isMD5_nonabelian
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 3 ∧
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) = 1 := by
  have := hMD5.finiteDimensional
  have := hMD5.isSolvable
  have hMD : IsMDAlgebra L := hMD5.isMDAlgebra
  set G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  set G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG2_ne : G2 ≠ ⊥ := fun hbot ↦
    hnc ((LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ L) 1).mpr hbot)
  have hG1_ne : G1 ≠ ⊥ := fun hbot ↦
    hG2_ne (le_bot_iff.mp ((LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1).trans hbot.le))
  have hL_ne : (⊤ : LieIdeal ℝ L) ≠ ⊥ := fun hbot ↦
    hG1_ne (le_bot_iff.mp ((LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 0).trans hbot.le))
  have hd2_pos : 1 ≤ finrank ℝ G2 := by
    have : Nontrivial G2 := Submodule.nontrivial_iff_ne_bot.mpr fun h ↦
      hG2_ne (LieSubmodule.toSubmodule_injective h)
    exact Module.finrank_pos
  have hd2_lt_d1 : finrank ℝ G2 < finrank ℝ G1 :=
    finrank_derivedSeries_succ_lt_of_ne_bot (m := 1) hG1_ne
  have hd1_lt_5 : finrank ℝ G1 < 5 := by
    have hlt := finrank_derivedSeries_succ_lt_of_ne_bot (K := ℝ) (L := L) (m := 0) hL_ne
    have htop : finrank ℝ (LieAlgebra.derivedSeries ℝ L 0) = finrank ℝ L :=
      (LinearEquiv.ofTop (⊤ : Submodule ℝ L) rfl).finrank_eq
    rw [htop, hMD5.finrank_eq] at hlt
    exact hlt
  have hd1_ne_2 : finrank ℝ G1 ≠ 2 := fun h2 ↦
    hnc (isLieAbelian_derivedSeries_one_of_finrank_eq_two h2)
  have hd1_ne_4 : finrank ℝ G1 ≠ 4 := fun h4 ↦
    hnc ((isMDnAlgebra_iff_isLieAbelian_derivedSeries_one (by omega) hMD5.finrank_eq h4).mp hMD5)
  have hd1 : finrank ℝ G1 = 3 := by omega
  have hd2_ne_2 : finrank ℝ G2 ≠ 2 := fun h2 ↦
    not_isMDAlgebra_of_finrank_derivedSeries_two_add_one hMD hG2_ne
      (show finrank ℝ G2 + 1 = finrank ℝ G1 by omega)
  exact ⟨hd1, by omega⟩

end DecomposableAndDimensions

/-! ### Part 2: Basis Normalizations and Jacobi Relations -/

section BasisReductions
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem repr_b_eq (b : Basis (Fin 5) ℝ L) (i j : Fin 5) :
    b.repr (b i) j = if i = j then 1 else 0 := by
  rw [b.repr_self, Finsupp.single_apply]

private noncomputable def mapBasisFin5 (b : Basis (Fin 5) ℝ L) (f g : Fin 5 → L)
    (hgf : ∀ i : Fin 5, b.constr ℝ g (f i) = b i)
    (hfg : ∀ i : Fin 5, b.constr ℝ f (g i) = b i) : Basis (Fin 5) ℝ L :=
  b.map (LinearEquiv.ofLinearMap (b.constr ℝ f) (b.constr ℝ g)
    (b.ext fun i ↦ by rw [LinearMap.comp_apply, Basis.constr_basis, hfg i, LinearMap.id_apply])
    (b.ext fun i ↦ by rw [LinearMap.comp_apply, Basis.constr_basis, hgf i, LinearMap.id_apply]))

private theorem mapBasisFin5_apply (b : Basis (Fin 5) ℝ L) (f g : Fin 5 → L)
    (hgf : ∀ i : Fin 5, b.constr ℝ g (f i) = b i)
    (hfg : ∀ i : Fin 5, b.constr ℝ f (g i) = b i) (i : Fin 5) :
    mapBasisFin5 b f g hgf hfg i = f i :=
  b.constr_basis ℝ f i

/-- Given an ordered `Fin 5` basis $b$ of a real Lie algebra $L$ whose last three vectors span the
first derived ideal $L^1$, constructs an ordered `Fin 3` basis $b_1$ of $L^1$ whose vectors are
$(b_2, b_3, b_4)$ and whose coordinates match the last three $b$-coordinates. -/
theorem derivedOne_basis_of_span (b : Basis (Fin 5) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4}) :
    ∃ b₁ : Basis (Fin 3) ℝ (LieAlgebra.derivedSeries ℝ L 1),
      (b₁ 0 : L) = b 2 ∧ (b₁ 1 : L) = b 3 ∧ (b₁ 2 : L) = b 4 ∧
      ∀ x : LieAlgebra.derivedSeries ℝ L 1,
        b₁.repr x 0 = b.repr (x : L) 2 ∧ b₁.repr x 1 = b.repr (x : L) 3 ∧
        b₁.repr x 2 = b.repr (x : L) 4 := by
  let G1 := LieAlgebra.derivedSeries ℝ L 1
  have hb2 : b 2 ∈ G1.toSubmodule := hG1.symm ▸ Submodule.subset_span (by simp)
  have hb3 : b 3 ∈ G1.toSubmodule := hG1.symm ▸ Submodule.subset_span (by simp)
  have hb4 : b 4 ∈ G1.toSubmodule := hG1.symm ▸ Submodule.subset_span (by simp)
  have hmem (x : G1) : b.repr (x : L) 0 = 0 ∧ b.repr (x : L) 1 = 0 := by
    have hx : (x : L) ∈ Submodule.span ℝ {b 2, b 3, b 4} := hG1 ▸ x.2
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
      (fun _ _ _ _ ha hc ↦ ⟨by simp [ha.1, hc.1], by simp [ha.2, hc.2]⟩)
      (fun c _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hx
    rintro y (rfl | rfl | rfl) <;>
      exact ⟨by rw [repr_b_eq]; norm_num, by rw [repr_b_eq]; norm_num⟩
  let toPi : G1 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun x i := match i with
        | 0 => b.repr (x : L) 2
        | 1 => b.repr (x : L) 3
        | 2 => b.repr (x : L) 4
      map_add' x y := by ext i; fin_cases i <;> simp
      map_smul' c x := by ext i; fin_cases i <;> simp }
  let fromPi : (Fin 3 → ℝ) →ₗ[ℝ] G1 :=
    { toFun v := ⟨v 0 • b 2 + v 1 • b 3 + v 2 • b 4,
        G1.add_mem (G1.add_mem (G1.smul_mem _ hb2) (G1.smul_mem _ hb3)) (G1.smul_mem _ hb4)⟩
      map_add' u v := by ext; simp [add_smul]; abel
      map_smul' c v := by ext; simp [mul_smul, smul_add] }
  let e : G1 ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofLinearMap toPi fromPi
    (LinearMap.ext fun v ↦ by
      ext i; fin_cases i <;> simp [toPi, fromPi])
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      obtain ⟨h0, h1⟩ := hmem x
      change (fromPi (toPi x) : L) = (x : L)
      conv_rhs => rw [← b.sum_repr (x : L)]
      rw [Fin.sum_univ_five, h0, h1]
      simp only [zero_smul, zero_add, fromPi, toPi, LinearMap.coe_mk, AddHom.coe_mk, add_assoc])
  let b₁ : Basis (Fin 3) ℝ G1 := (Pi.basisFun ℝ (Fin 3)).map e.symm
  refine ⟨b₁, ?_, ?_, ?_, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · change (fromPi (Pi.basisFun ℝ (Fin 3) 0) : L) = b 2; simp [fromPi, Pi.basisFun_apply]
  · change (fromPi (Pi.basisFun ℝ (Fin 3) 1) : L) = b 3; simp [fromPi, Pi.basisFun_apply]
  · change (fromPi (Pi.basisFun ℝ (Fin 3) 2) : L) = b 4; simp [fromPi, Pi.basisFun_apply]
  · simp [b₁, e, toPi]
  · simp [b₁, e, toPi]
  · simp [b₁, e, toPi]

private theorem mem_derivedOne_expand (b : Basis (Fin 5) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    {z : L} (hz : z ∈ LieAlgebra.derivedSeries ℝ L 1) :
    z = b.repr z 2 • b 2 + b.repr z 3 • b 3 + b.repr z 4 • b 4 := by
  obtain ⟨bd, hbd0, hbd1, hbd2, hbd_repr⟩ := derivedOne_basis_of_span b hG1
  let z' : LieAlgebra.derivedSeries ℝ L 1 := ⟨z, hz⟩
  have hz' : (z' : L) = bd.repr z' 0 • (bd 0 : L) + bd.repr z' 1 • (bd 1 : L) +
      bd.repr z' 2 • (bd 2 : L) := by
    conv_lhs => rw [← bd.sum_repr z']
    rw [Fin.sum_univ_three]; simp [add_assoc]
  rw [(hbd_repr z').1, (hbd_repr z').2.1, (hbd_repr z').2.2, hbd0, hbd1, hbd2] at hz'
  exact hz'

private theorem span_scale_first {x y z : L} {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ {x, y, z} = Submodule.span ℝ {c⁻¹ • x, y, z} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro w (rfl | rfl | rfl)
    · have hmem : c • (c⁻¹ • w) ∈ Submodule.span ℝ {c⁻¹ • w, y, z} :=
        Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert (c⁻¹ • w) {y, z}))
      rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at hmem
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro w (rfl | rfl | rfl)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

/-- Step 1 (Remarks a, b, c): constructs a basis $b_1$ with
$L^1 = \mathrm{span}(b_1 2, b_1 3, b_1 4)$, $L^2 = \mathbb{R} \cdot b_1 4$,
$[b_1 0, b_1 4] = d_5 \cdot b_1 4$, $[b_1 1, b_1 4] = 0$, $[b_1 2, b_1 3] = b_1 4$, and
$[b_1 2, b_1 4] = [b_1 3, b_1 4] = 0$. -/
private theorem exists_step1_basis_of_isMD5_nonabelian
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    ∃ (b₁ : Basis (Fin 5) ℝ L) (d₅ : ℝ),
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b₁ 2, b₁ 3, b₁ 4} ∧
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule = ℝ ∙ b₁ 4 ∧
      ⁅b₁ 0, b₁ 4⁆ = d₅ • b₁ 4 ∧
      ⁅b₁ 1, b₁ 4⁆ = 0 ∧ ⁅b₁ 2, b₁ 3⁆ = b₁ 4 ∧ ⁅b₁ 2, b₁ 4⁆ = 0 ∧ ⁅b₁ 3, b₁ 4⁆ = 0 := by
  have := hMD5.finiteDimensional
  obtain ⟨hd1, hd2⟩ := finrank_derivedSeries_one_and_two_of_isMD5_nonabelian hMD5 hnc
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have h21 : G2.toSubmodule ≤ G1.toSubmodule := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  obtain ⟨b₀, _, _, hG1_span₀, hG2_span₀⟩ := exists_adapted_basis_two_ideals h21 hMD5.finrank_eq
  have hd1_sub : finrank ℝ G1.toSubmodule = 3 := hd1
  have hd2_sub : finrank ℝ G2.toSubmodule = 1 := hd2
  rw [hd1_sub] at hG1_span₀; rw [hd2_sub] at hG2_span₀
  have hG1₀ : G1.toSubmodule = Submodule.span ℝ {b₀ 2, b₀ 3, b₀ 4} := by
    rw [hG1_span₀]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ by subst hix; fin_cases i <;> simp_all, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
  have hG2₀ : G2.toSubmodule = ℝ ∙ b₀ 4 := by
    rw [hG2_span₀]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ by subst hix; fin_cases i <;> simp_all,
      fun h ↦ ⟨4, by decide, h.symm⟩⟩
  have hmem_G2 {z : L} (hz : z ∈ G2) : ∃ c : ℝ, z = c • b₀ 4 := by
    have hz' : z ∈ ℝ ∙ b₀ 4 := hG2₀ ▸ (show z ∈ G2.toSubmodule from hz)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz'
    exact ⟨c, hc.symm⟩
  have hb₀2_G1 : b₀ 2 ∈ G1 := show b₀ 2 ∈ G1.toSubmodule from
    hG1₀.symm ▸ Submodule.subset_span (by simp)
  have hb₀3_G1 : b₀ 3 ∈ G1 := show b₀ 3 ∈ G1.toSubmodule from
    hG1₀.symm ▸ Submodule.subset_span (by simp)
  have hb₀4_G2 : b₀ 4 ∈ G2 := show b₀ 4 ∈ G2.toSubmodule from
    hG2₀.symm ▸ Submodule.mem_span_singleton_self (b₀ 4)
  obtain ⟨g₅, hg₅⟩ := hmem_G2 (LieSubmodule.lie_mem_lie hb₀2_G1 hb₀3_G1)
  obtain ⟨h₅, hh₅⟩ := hmem_G2 (G2.lie_mem hb₀4_G2 : ⁅b₀ 2, b₀ 4⁆ ∈ G2)
  obtain ⟨l₅, hl₅⟩ := hmem_G2 (G2.lie_mem hb₀4_G2 : ⁅b₀ 3, b₀ 4⁆ ∈ G2)
  obtain ⟨b₁₀, hb₁₀_0, hb₁₀_1, hb₁₀_2, hb₁₀_repr⟩ := derivedOne_basis_of_span b₀ hG1₀
  have hh₅_zero : h₅ = 0 := by
    have htr := trace_adOnDerivedOne_eq_zero hb₀2_G1
    rw [LinearMap.trace_eq_matrix_trace ℝ b₁₀, Matrix.trace, Fin.sum_univ_three] at htr
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, (hb₁₀_repr _).1, (hb₁₀_repr _).2.1,
      (hb₁₀_repr _).2.2, adOnDerivedOne_apply, hb₁₀_0, hb₁₀_1, hb₁₀_2, lie_self, hg₅, hh₅,
      map_zero, map_smul, Finsupp.coe_zero, Finsupp.coe_smul, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, repr_b_eq] at htr
    norm_num at htr; exact htr
  have hl₅_zero : l₅ = 0 := by
    have htr := trace_adOnDerivedOne_eq_zero hb₀3_G1
    rw [LinearMap.trace_eq_matrix_trace ℝ b₁₀, Matrix.trace, Fin.sum_univ_three] at htr
    have h32 : ⁅b₀ 3, b₀ 2⁆ = -(g₅ • b₀ 4) := by rw [← lie_skew, hg₅]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, (hb₁₀_repr _).1, (hb₁₀_repr _).2.1,
      (hb₁₀_repr _).2.2, adOnDerivedOne_apply, hb₁₀_0, hb₁₀_1, hb₁₀_2, lie_self, h32, hl₅,
      map_zero, map_neg, map_smul, Finsupp.coe_zero, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq] at htr
    norm_num at htr; exact htr
  have hb₀_24 : ⁅b₀ 2, b₀ 4⁆ = 0 := by rw [hh₅, hh₅_zero, zero_smul]
  have hb₀_34 : ⁅b₀ 3, b₀ 4⁆ = 0 := by rw [hl₅, hl₅_zero, zero_smul]
  have hg₅_ne : g₅ ≠ 0 := fun hg0 ↦ hnc <| by
    have hb₀_23 : ⁅b₀ 2, b₀ 3⁆ = 0 := by rw [hg₅, hg0, zero_smul]
    have hb₀_32 : ⁅b₀ 3, b₀ 2⁆ = 0 := by rw [← lie_skew, hb₀_23, neg_zero]
    have hb₀_42 : ⁅b₀ 4, b₀ 2⁆ = 0 := by rw [← lie_skew, hb₀_24, neg_zero]
    have hb₀_43 : ⁅b₀ 4, b₀ 3⁆ = 0 := by rw [← lie_skew, hb₀_34, neg_zero]
    refine ⟨fun u v ↦ Subtype.ext ?_⟩
    change ⁅(u : L), (v : L)⁆ = 0
    rw [mem_derivedOne_expand b₀ hG1₀ u.2, mem_derivedOne_expand b₀ hG1₀ v.2]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hb₀_23, hb₀_24, hb₀_34,
      hb₀_32, hb₀_42, hb₀_43, smul_zero, add_zero]
  obtain ⟨d₅₀, hd₅₀⟩ := hmem_G2 (G2.lie_mem hb₀4_G2 : ⁅b₀ 0, b₀ 4⁆ ∈ G2)
  obtain ⟨k₅₀, hk₅₀⟩ := hmem_G2 (G2.lie_mem hb₀4_G2 : ⁅b₀ 1, b₀ 4⁆ ∈ G2)
  by_cases hk0 : k₅₀ = 0
  · let f : Fin 5 → L := fun i ↦ match i with
      | 0 => b₀ 0 | 1 => b₀ 1 | 2 => g₅⁻¹ • b₀ 2 | 3 => b₀ 3 | 4 => b₀ 4
    let g : Fin 5 → L := fun i ↦ match i with
      | 0 => b₀ 0 | 1 => b₀ 1 | 2 => g₅ • b₀ 2 | 3 => b₀ 3 | 4 => b₀ 4
    have hgf : ∀ i : Fin 5, b₀.constr ℝ g (f i) = b₀ i := fun i ↦ by
      fin_cases i <;>
        (simp only [f, g, map_smul, Basis.constr_basis, smul_smul, inv_mul_cancel₀ hg₅_ne,
          one_smul]; rfl)
    have hfg : ∀ i : Fin 5, b₀.constr ℝ f (g i) = b₀ i := fun i ↦ by
      fin_cases i <;>
        (simp only [f, g, map_smul, Basis.constr_basis, smul_smul, mul_inv_cancel₀ hg₅_ne,
          one_smul]; rfl)
    let b₁ := mapBasisFin5 b₀ f g hgf hfg
    have hb₁ (i : Fin 5) : b₁ i = f i := mapBasisFin5_apply b₀ f g hgf hfg i
    refine ⟨b₁, d₅₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb₁ 2, hb₁ 3, hb₁ 4, hG1₀, span_scale_first hg₅_ne]
    · rw [hb₁ 4, hG2₀]
    · rw [hb₁ 0, hb₁ 4]; exact hd₅₀
    · rw [hb₁ 1, hb₁ 4]; change ⁅b₀ 1, b₀ 4⁆ = 0; rw [hk₅₀, hk0, zero_smul]
    · rw [hb₁ 2, hb₁ 3, hb₁ 4]; change ⁅g₅⁻¹ • b₀ 2, b₀ 3⁆ = b₀ 4
      rw [smul_lie, hg₅, smul_smul, inv_mul_cancel₀ hg₅_ne, one_smul]
    · rw [hb₁ 2, hb₁ 4]; change ⁅g₅⁻¹ • b₀ 2, b₀ 4⁆ = 0; rw [smul_lie, hb₀_24, smul_zero]
    · rw [hb₁ 3, hb₁ 4]; exact hb₀_34
  · let q : ℝ := d₅₀ / k₅₀
    let f : Fin 5 → L := fun i ↦ match i with
      | 0 => b₀ 1 | 1 => b₀ 0 - q • b₀ 1 | 2 => g₅⁻¹ • b₀ 2 | 3 => b₀ 3 | 4 => b₀ 4
    let g : Fin 5 → L := fun i ↦ match i with
      | 0 => q • b₀ 0 + b₀ 1 | 1 => b₀ 0 | 2 => g₅ • b₀ 2 | 3 => b₀ 3 | 4 => b₀ 4
    have hgf : ∀ i : Fin 5, b₀.constr ℝ g (f i) = b₀ i := fun i ↦ by
      fin_cases i
      · exact b₀.constr_basis ℝ g 1
      · change b₀.constr ℝ g (b₀ 0 - q • b₀ 1) = b₀ 1
        rw [map_sub, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]; abel
      · change b₀.constr ℝ g (g₅⁻¹ • b₀ 2) = b₀ 2
        rw [map_smul, Basis.constr_basis]; dsimp only [g]
        rw [smul_smul, inv_mul_cancel₀ hg₅_ne, one_smul]
      · exact b₀.constr_basis ℝ g 3
      · exact b₀.constr_basis ℝ g 4
    have hfg : ∀ i : Fin 5, b₀.constr ℝ f (g i) = b₀ i := fun i ↦ by
      fin_cases i
      · change b₀.constr ℝ f (q • b₀ 0 + b₀ 1) = b₀ 0
        rw [map_add, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [f]; abel
      · exact b₀.constr_basis ℝ f 0
      · change b₀.constr ℝ f (g₅ • b₀ 2) = b₀ 2
        rw [map_smul, Basis.constr_basis]; dsimp only [f]
        rw [smul_smul, mul_inv_cancel₀ hg₅_ne, one_smul]
      · exact b₀.constr_basis ℝ f 3
      · exact b₀.constr_basis ℝ f 4
    let b₁ := mapBasisFin5 b₀ f g hgf hfg
    have hb₁ (i : Fin 5) : b₁ i = f i := mapBasisFin5_apply b₀ f g hgf hfg i
    refine ⟨b₁, k₅₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb₁ 2, hb₁ 3, hb₁ 4, hG1₀, span_scale_first hg₅_ne]
    · rw [hb₁ 4, hG2₀]
    · rw [hb₁ 0, hb₁ 4]; exact hk₅₀
    · rw [hb₁ 1, hb₁ 4]; change ⁅b₀ 0 - q • b₀ 1, b₀ 4⁆ = 0
      rw [sub_lie, smul_lie, hd₅₀, hk₅₀, smul_smul, div_mul_cancel₀ d₅₀ hk0, sub_self]
    · rw [hb₁ 2, hb₁ 3, hb₁ 4]; change ⁅g₅⁻¹ • b₀ 2, b₀ 3⁆ = b₀ 4
      rw [smul_lie, hg₅, smul_smul, inv_mul_cancel₀ hg₅_ne, one_smul]
    · rw [hb₁ 2, hb₁ 4]; change ⁅g₅⁻¹ • b₀ 2, b₀ 4⁆ = 0; rw [smul_lie, hb₀_24, smul_zero]
    · rw [hb₁ 3, hb₁ 4]; exact hb₀_34

/-- Step 2 (Remark d): shifts $b_1 0, b_1 1$ by $\mathrm{span}\{b_1 2, b_1 3\}$ to eliminate the
$b_1 4$-components of $[b 0, b 2], [b 0, b 3], [b 1, b 2], [b 1, b 3]$. -/
private theorem exists_step2_basis_of_step1 (b₁ : Basis (Fin 5) ℝ L) {d₅ : ℝ}
    (hG1_1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b₁ 2, b₁ 3, b₁ 4})
    (hG2_1 : (LieAlgebra.derivedSeries ℝ L 2).toSubmodule = ℝ ∙ b₁ 4)
    (hd₅ : ⁅b₁ 0, b₁ 4⁆ = d₅ • b₁ 4) (hk₅ : ⁅b₁ 1, b₁ 4⁆ = 0)
    (h23_1 : ⁅b₁ 2, b₁ 3⁆ = b₁ 4) (h24_1 : ⁅b₁ 2, b₁ 4⁆ = 0) (h34_1 : ⁅b₁ 3, b₁ 4⁆ = 0) :
    ∃ (b : Basis (Fin 5) ℝ L) (b₃ b₄ c₃ c₄ e₃ e₄ f₃ f₄ : ℝ),
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule = ℝ ∙ b 4 ∧
      ⁅b 0, b 2⁆ = b₃ • b 2 + b₄ • b 3 ∧
      ⁅b 0, b 3⁆ = c₃ • b 2 + c₄ • b 3 ∧
      ⁅b 0, b 4⁆ = d₅ • b 4 ∧
      ⁅b 1, b 2⁆ = e₃ • b 2 + e₄ • b 3 ∧
      ⁅b 1, b 3⁆ = f₃ • b 2 + f₄ • b 3 ∧
      ⁅b 1, b 4⁆ = 0 ∧ ⁅b 2, b 3⁆ = b 4 ∧ ⁅b 2, b 4⁆ = 0 ∧ ⁅b 3, b 4⁆ = 0 := by
  have hbr_G1 (x y : L) : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨x, y, rfl⟩
  let b₃ := b₁.repr ⁅b₁ 0, b₁ 2⁆ 2; let b₄ := b₁.repr ⁅b₁ 0, b₁ 2⁆ 3
  let b₅ := b₁.repr ⁅b₁ 0, b₁ 2⁆ 4
  let c₃ := b₁.repr ⁅b₁ 0, b₁ 3⁆ 2; let c₄ := b₁.repr ⁅b₁ 0, b₁ 3⁆ 3
  let c₅ := b₁.repr ⁅b₁ 0, b₁ 3⁆ 4
  let e₃ := b₁.repr ⁅b₁ 1, b₁ 2⁆ 2; let e₄ := b₁.repr ⁅b₁ 1, b₁ 2⁆ 3
  let e₅ := b₁.repr ⁅b₁ 1, b₁ 2⁆ 4
  let f₃ := b₁.repr ⁅b₁ 1, b₁ 3⁆ 2; let f₄ := b₁.repr ⁅b₁ 1, b₁ 3⁆ 3
  let f₅ := b₁.repr ⁅b₁ 1, b₁ 3⁆ 4
  have h02_1 : ⁅b₁ 0, b₁ 2⁆ = b₃ • b₁ 2 + b₄ • b₁ 3 + b₅ • b₁ 4 :=
    mem_derivedOne_expand b₁ hG1_1 (hbr_G1 _ _)
  have h03_1 : ⁅b₁ 0, b₁ 3⁆ = c₃ • b₁ 2 + c₄ • b₁ 3 + c₅ • b₁ 4 :=
    mem_derivedOne_expand b₁ hG1_1 (hbr_G1 _ _)
  have h12_1 : ⁅b₁ 1, b₁ 2⁆ = e₃ • b₁ 2 + e₄ • b₁ 3 + e₅ • b₁ 4 :=
    mem_derivedOne_expand b₁ hG1_1 (hbr_G1 _ _)
  have h13_1 : ⁅b₁ 1, b₁ 3⁆ = f₃ • b₁ 2 + f₄ • b₁ 3 + f₅ • b₁ 4 :=
    mem_derivedOne_expand b₁ hG1_1 (hbr_G1 _ _)
  let fd : Fin 5 → L := fun i ↦ match i with
    | 0 => b₁ 0 - c₅ • b₁ 2 + b₅ • b₁ 3
    | 1 => b₁ 1 - f₅ • b₁ 2 + e₅ • b₁ 3
    | 2 => b₁ 2 | 3 => b₁ 3 | 4 => b₁ 4
  let gd : Fin 5 → L := fun i ↦ match i with
    | 0 => b₁ 0 + c₅ • b₁ 2 - b₅ • b₁ 3
    | 1 => b₁ 1 + f₅ • b₁ 2 - e₅ • b₁ 3
    | 2 => b₁ 2 | 3 => b₁ 3 | 4 => b₁ 4
  have hgf_d : ∀ i : Fin 5, b₁.constr ℝ gd (fd i) = b₁ i := fun i ↦ by
    fin_cases i
    · change b₁.constr ℝ gd (b₁ 0 - c₅ • b₁ 2 + b₅ • b₁ 3) = b₁ 0
      rw [map_add, map_sub, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis,
        Basis.constr_basis]; dsimp only [gd]; abel
    · change b₁.constr ℝ gd (b₁ 1 - f₅ • b₁ 2 + e₅ • b₁ 3) = b₁ 1
      rw [map_add, map_sub, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis,
        Basis.constr_basis]; dsimp only [gd]; abel
    · exact b₁.constr_basis ℝ gd 2
    · exact b₁.constr_basis ℝ gd 3
    · exact b₁.constr_basis ℝ gd 4
  have hfg_d : ∀ i : Fin 5, b₁.constr ℝ fd (gd i) = b₁ i := fun i ↦ by
    fin_cases i
    · change b₁.constr ℝ fd (b₁ 0 + c₅ • b₁ 2 - b₅ • b₁ 3) = b₁ 0
      rw [map_sub, map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis,
        Basis.constr_basis]; dsimp only [fd]; abel
    · change b₁.constr ℝ fd (b₁ 1 + f₅ • b₁ 2 - e₅ • b₁ 3) = b₁ 1
      rw [map_sub, map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis,
        Basis.constr_basis]; dsimp only [fd]; abel
    · exact b₁.constr_basis ℝ fd 2
    · exact b₁.constr_basis ℝ fd 3
    · exact b₁.constr_basis ℝ fd 4
  let b := mapBasisFin5 b₁ fd gd hgf_d hfg_d
  have hb (i : Fin 5) : b i = fd i := mapBasisFin5_apply b₁ fd gd hgf_d hfg_d i
  have h32_1 : ⁅b₁ 3, b₁ 2⁆ = -b₁ 4 := by rw [← lie_skew, h23_1]
  refine ⟨b, b₃, b₄, c₃, c₄, e₃, e₄, f₃, f₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb 2, hb 3, hb 4]; exact hG1_1
  · rw [hb 4]; exact hG2_1
  · rw [hb 0, hb 2, hb 3]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, h02_1, lie_self, h32_1, smul_neg, smul_zero,
      sub_zero]; abel
  · rw [hb 0, hb 2, hb 3]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, h03_1, h23_1, lie_self, smul_zero, add_zero]; abel
  · rw [hb 0, hb 4]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, hd₅, h24_1, h34_1, smul_zero, smul_zero, sub_zero,
      add_zero]
  · rw [hb 1, hb 2, hb 3]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, h12_1, lie_self, h32_1, smul_neg, smul_zero,
      sub_zero]; abel
  · rw [hb 1, hb 2, hb 3]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, h13_1, h23_1, lie_self, smul_zero, add_zero]; abel
  · rw [hb 1, hb 4]; dsimp only [fd]
    rw [add_lie, sub_lie, smul_lie, smul_lie, hk₅, h24_1, h34_1, smul_zero, smul_zero, sub_zero,
      add_zero]
  · rw [hb 2, hb 3, hb 4]; exact h23_1
  · rw [hb 2, hb 4]; exact h24_1
  · rw [hb 3, hb 4]; exact h34_1

/-- Step 3 (Jacobi identities (I)–(II)): deduces the structural identities from the normalized
brackets of Step 2. -/
private theorem jacobi_relations_of_step2 (b : Basis (Fin 5) ℝ L) {d₅ b₃ b₄ c₃ c₄ e₃ e₄ f₃ f₄ : ℝ}
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    (h02 : ⁅b 0, b 2⁆ = b₃ • b 2 + b₄ • b 3) (h03 : ⁅b 0, b 3⁆ = c₃ • b 2 + c₄ • b 3)
    (h04 : ⁅b 0, b 4⁆ = d₅ • b 4) (h12 : ⁅b 1, b 2⁆ = e₃ • b 2 + e₄ • b 3)
    (h13 : ⁅b 1, b 3⁆ = f₃ • b 2 + f₄ • b 3) (h14 : ⁅b 1, b 4⁆ = 0)
    (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0) (h34 : ⁅b 3, b 4⁆ = 0) :
    ∃ a₅ : ℝ,
      ⁅b 0, b 1⁆ = a₅ • b 4 ∧ d₅ = b₃ + c₄ ∧ f₄ = -e₃ ∧
      e₄ * c₃ = b₄ * f₃ ∧ 2 * e₃ * b₄ = e₄ * (b₃ - c₄) ∧ 2 * c₃ * e₃ = f₃ * (b₃ - c₄) := by
  have hbr01 : ⁅b 0, b 1⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
    change ⁅b 0, b 1⁆ ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨b 0, b 1, rfl⟩
  let a₃ := b.repr ⁅b 0, b 1⁆ 2; let a₄ := b.repr ⁅b 0, b 1⁆ 3; let a₅ := b.repr ⁅b 0, b 1⁆ 4
  have h01 : ⁅b 0, b 1⁆ = a₃ • b 2 + a₄ • b 3 + a₅ • b 4 := mem_derivedOne_expand b hG1 hbr01
  have h32 : ⁅b 3, b 2⁆ = -b 4 := by rw [← lie_skew, h23]
  have h42 : ⁅b 4, b 2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
  have h43 : ⁅b 4, b 3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
  have hd₅ : d₅ = b₃ + c₄ := by
    have hj := leibniz_lie (b 0) (b 2) (b 3)
    rw [h23, h04, h02, h03] at hj
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h23, smul_zero, add_zero,
      zero_add] at hj
    have hr := congrArg (fun x ↦ b.repr x 4) hj
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; linarith
  have hf₄ : f₄ = -e₃ := by
    have hj := leibniz_lie (b 1) (b 2) (b 3)
    rw [h23, h14, h12, h13] at hj
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h23, smul_zero, add_zero,
      zero_add] at hj
    have hr := congrArg (fun x ↦ b.repr x 4) hj
    simp only [map_zero, map_add, map_smul, Finsupp.coe_zero, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; linarith
  have hj012 := leibniz_lie (b 0) (b 1) (b 2)
  rw [h12, h01, h02] at hj012
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h02, h03, h12, h13,
    h32, h42, smul_neg, smul_zero, add_zero, zero_add] at hj012
  have ha₄ : a₄ = 0 := by
    have hr := congrArg (fun x ↦ b.repr x 4) hj012
    simp only [map_add, map_neg, map_smul, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; linarith
  have hrel2 : 2 * e₃ * b₄ = e₄ * (b₃ - c₄) := by
    have hr := congrArg (fun x ↦ b.repr x 3) hj012
    simp only [map_add, map_neg, map_smul, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; rw [hf₄] at hr; linarith
  have hrel1 : e₄ * c₃ = b₄ * f₃ := by
    have hr := congrArg (fun x ↦ b.repr x 2) hj012
    simp only [map_add, map_neg, map_smul, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; linarith
  have hj013 := leibniz_lie (b 0) (b 1) (b 3)
  rw [h13, h01, h03] at hj013
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h02, h03, h12, h13,
    h23, h43, smul_zero, add_zero] at hj013
  have ha₃ : a₃ = 0 := by
    have hr := congrArg (fun x ↦ b.repr x 4) hj013
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; linarith
  have hrel3 : 2 * c₃ * e₃ = f₃ * (b₃ - c₄) := by
    have hr := congrArg (fun x ↦ b.repr x 2) hj013
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, repr_b_eq] at hr
    norm_num at hr; rw [hf₄] at hr; linarith
  refine ⟨a₅, ?_, hd₅, hf₄, hrel1, hrel2, hrel3⟩
  rw [h01, ha₃, ha₄, zero_smul, zero_smul, add_zero, zero_add]

/-- **Adapted basis reduction and Jacobi relations**: for any $\mathrm{MD}5$-algebra $L$ with
non-abelian derived ideal $L^1$, there exist a basis $b : \mathrm{Fin}\, 5 \to L$ and real
structure constants $(a_5, b_3, b_4, c_3, c_4, e_3, e_4, f_3)$ such that
$L^1 = \mathrm{span}(b_2, b_3, b_4)$, $L^2 = \mathbb{R} \cdot b_4$, the reduced Lie bracket
equations hold on $b$, and the Jacobi commutator identities (II) are satisfied. -/
theorem exists_reduced_basis_of_isMD5_nonabelian
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    ∃ (b : Basis (Fin 5) ℝ L) (a₅ b₃ b₄ c₃ c₄ e₃ e₄ f₃ : ℝ),
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
      (LieAlgebra.derivedSeries ℝ L 2).toSubmodule = ℝ ∙ b 4 ∧
      ⁅b 0, b 1⁆ = a₅ • b 4 ∧
      ⁅b 0, b 2⁆ = b₃ • b 2 + b₄ • b 3 ∧
      ⁅b 0, b 3⁆ = c₃ • b 2 + c₄ • b 3 ∧
      ⁅b 0, b 4⁆ = (b₃ + c₄) • b 4 ∧
      ⁅b 1, b 2⁆ = e₃ • b 2 + e₄ • b 3 ∧
      ⁅b 1, b 3⁆ = f₃ • b 2 - e₃ • b 3 ∧
      ⁅b 1, b 4⁆ = 0 ∧
      ⁅b 2, b 3⁆ = b 4 ∧
      ⁅b 2, b 4⁆ = 0 ∧
      ⁅b 3, b 4⁆ = 0 ∧
      e₄ * c₃ = b₄ * f₃ ∧
      2 * e₃ * b₄ = e₄ * (b₃ - c₄) ∧
      2 * c₃ * e₃ = f₃ * (b₃ - c₄) := by
  obtain ⟨b₁, d₅, hG1_1, hG2_1, hd₅, hk₅, h23_1, h24_1, h34_1⟩ :=
    exists_step1_basis_of_isMD5_nonabelian hMD5 hnc
  obtain ⟨b, b₃, b₄, c₃, c₄, e₃, e₄, f₃, f₄, hG1, hG2, h02, h03, h04, h12, h13, h14,
      h23, h24, h34⟩ :=
    exists_step2_basis_of_step1 b₁ hG1_1 hG2_1 hd₅ hk₅ h23_1 h24_1 h34_1
  obtain ⟨a₅, h01, hd₅_eq, hf₄_eq, hrel1, hrel2, hrel3⟩ :=
    jacobi_relations_of_step2 b hG1 h02 h03 h04 h12 h13 h14 h23 h24 h34
  refine ⟨b, a₅, b₃, b₄, c₃, c₄, e₃, e₄, f₃, hG1, hG2, h01, h02, h03, ?_, h12, ?_, h14, h23, h24,
    h34, hrel1, hrel2, hrel3⟩
  · rw [h04, hd₅_eq]
  · rw [h13, hf₄_eq, neg_smul, ← sub_eq_add_neg]

end BasisReductions

end Papers.arxiv_1101_2181
