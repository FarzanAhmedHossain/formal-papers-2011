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

public import Papers.arxiv_1101_2181.ClassificationReduction

/-!
# Classification of 5-Dimensional MD-Algebras with Non-Commutative Derived Ideals

Formalization of the case analysis and main classification theorem of Subsection 2.2 from
Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras
Having Non-Commutative Derived Ideals*, `arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`).
All proofs use standard Lean axioms.

## Source correspondence

* `main.tex:336-348`, `main.tex:440-580` (Cases 1–3 and Theorem 2.2.1(ii), canonical adapted basis,
  $\mathrm{ad}$ matrices on $L^1$, and uniqueness up to Lie algebra isomorphism):
  `exists_canonical_basis_of_isMD5_isIndecomposable`,
  `nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable`,
  `isMD5_nonabelian_isIndecomposable_iff_nonempty_lieEquiv`,
  `nonempty_lieEquiv_of_isMD5_nonabelian_isIndecomposable`.
* `main.tex:332-349` (Theorem 2.2.1, full classification dichotomy):
  `classification_md5_noncommutative_derived`.

## Main declarations

* `exists_canonical_basis_of_isMD5_isIndecomposable`: any indecomposable $\mathrm{MD}5$-algebra
  with non-abelian derived ideal admits an adapted basis $(X_1, X_2, X_3, X_4, X_5)$ with
  $L^1 = \mathrm{span}(X_3, X_4, X_5)$, $[X_3, X_4] = X_5$, the canonical $\mathrm{ad}_{X_1}|_{L^1}$
  and $\mathrm{ad}_{X_2}|_{L^1}$ matrices, and all other basis Lie brackets trivial.
* `nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable`: uniqueness of the indecomposable
  $\mathrm{MD}5$-algebra with non-commutative derived ideal up to isomorphism with
  `CanonicalMD5Algebra`.
* `isMD5_nonabelian_isIndecomposable_iff_nonempty_lieEquiv`: bidirectional characterization of
  indecomposable $\mathrm{MD}5$-algebras with non-abelian derived ideal via Lie isomorphism with
  `CanonicalMD5Algebra`.
* `nonempty_lieEquiv_of_isMD5_nonabelian_isIndecomposable`: any two indecomposable
  $\mathrm{MD}5$-algebras with non-commutative derived ideals are Lie-isomorphic.
* `classification_md5_noncommutative_derived`: complete classification of $\mathrm{MD}5$-algebras
  having non-commutative derived ideals.
-/

public section

open scoped Matrix
open Module (Dual Basis finrank)

namespace Papers.arxiv_1101_2181

/-! ### Part 1: Fast Coordinate, Basis-Change, and Kirillov Kernel Helpers -/

section Helpers
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem repr_b_eq (b : Basis (Fin 5) ℝ L) (i j : Fin 5) :
    b.repr (b i) j = if i = j then 1 else 0 := by
  rw [b.repr_self, Finsupp.single_apply]

private theorem coord_b_eq (b : Basis (Fin 5) ℝ L) (i j : Fin 5) :
    b.coord i (b j) = if j = i then 1 else 0 := by
  rw [Basis.coord_apply, repr_b_eq]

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

/-- Three upper-triangular kernel vectors of $B_F$ force $\mathrm{kirillovRank}(F) \le 2$ on a
$5$-dimensional Lie algebra. -/
private theorem kirillovRank_le_two_of_three_ker_vecs [FiniteDimensional ℝ L]
    (b : Basis (Fin 5) ℝ L) (F : Dual ℝ L) (v₀ v₁ v₂ : L) (i₀ i₁ i₂ : Fin 5)
    (hk₀ : ∀ j : Fin 5, F ⁅v₀, b j⁆ = 0)
    (hk₁ : ∀ j : Fin 5, F ⁅v₁, b j⁆ = 0)
    (hk₂ : ∀ j : Fin 5, F ⁅v₂, b j⁆ = 0)
    (hd₀ : b.repr v₀ i₀ ≠ 0) (hd₁ : b.repr v₁ i₁ ≠ 0) (hd₂ : b.repr v₂ i₂ ≠ 0)
    (ht₀₁ : b.repr v₀ i₁ = 0) (ht₀₂ : b.repr v₀ i₂ = 0) (ht₁₂ : b.repr v₁ i₂ = 0) :
    kirillovRank F ≤ 2 := by
  let v : Fin 3 → L := fun r ↦ match r with | 0 => v₀ | 1 => v₁ | 2 => v₂
  have hmem_ker (r : Fin 3) : v r ∈ (TauCeti.lieAnnihilator ℝ L F).toSubmodule := by
    rw [← F.ker_kirillovForm, LinearMap.mem_ker]
    refine b.ext fun j ↦ ?_
    rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
    fin_cases r
    · exact hk₀ j
    · exact hk₁ j
    · exact hk₂ j
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoord (idx : Fin 5) :
        c 0 * b.repr v₀ idx + c 1 * b.repr v₁ idx + c 2 * b.repr v₂ idx = 0 := by
      have h := congrArg (fun x ↦ b.repr x idx) hc
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_zero] at h
      simpa only [v, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using h
    have hc2 : c 2 = 0 := by
      have h := hcoord i₂
      rw [ht₀₂, ht₁₂, mul_zero, mul_zero, add_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hd₂
    have hc1 : c 1 = 0 := by
      have h := hcoord i₁
      rw [ht₀₁, hc2, mul_zero, zero_mul, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd₁
    have hc0 : c 0 = 0 := by
      have h := hcoord i₀
      rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hd₀
    intro r; fin_cases r
    · exact hc0
    · exact hc1
    · exact hc2
  have hspan_le : Submodule.span ℝ (Set.range v) ≤ (TauCeti.lieAnnihilator ℝ L F).toSubmodule := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hmem_ker r
  have hdim_ker : 3 ≤ finrank ℝ (TauCeti.lieAnnihilator ℝ L F) := by
    have h1 : finrank ℝ (Submodule.span ℝ (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have h2 := Submodule.finrank_mono hspan_le
    change finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      finrank ℝ (TauCeti.lieAnnihilator ℝ L F) at h2
    omega
  have hdim_L : finrank ℝ L = 5 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hrank := kirillovRank_eq_finrank_sub_lieAnnihilator F
  omega

private theorem repr_lie_eq_zero_of_mem_G1 (b : Basis (Fin 5) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    {i₀ : Fin 5} (hi₀ : i₀ = 0 ∨ i₀ = 1) (j k : Fin 5) :
    b.repr ⁅b j, b k⁆ i₀ = 0 := by
  have hmem : ⁅b j, b k⁆ ∈ Submodule.span ℝ {b 2, b 3, b 4} := by
    have h1 : ⁅b j, b k⁆ ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨b j, b k, rfl⟩
    exact hG1 ▸ h1
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hc ↦ by simp [ha, hc])
    (fun c _ _ ha ↦ by simp [ha]) hmem
  rintro y (rfl | rfl | rfl) <;> rcases hi₀ with rfl | rfl <;> (rw [repr_b_eq]; norm_num)

private theorem forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h0
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h1
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h2
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h3
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  exact h4

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h0
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact h1
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  exact h2

private theorem kirillovRank_coord_two_eq_maxKirillovRank (hMD5 : IsMDnAlgebra 5 L)
    (b : Basis (Fin 5) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4}) :
    kirillovRank (b.coord 2) = maxKirillovRank L := by
  have := hMD5.finiteDimensional
  have hb2_G1 : b 2 ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    show b 2 ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule from
      hG1.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
  exact kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hMD5.isMDAlgebra hb2_G1
    (by rw [show b.coord 2 (b 2) = 1 from by rw [coord_b_eq]; norm_num]; exact one_ne_zero)

end Helpers

/-! ### Part 2: Elimination of Cases 1 and 2 -/

section CasesOneAndTwo
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Case 1.1 ($e_3 = e_4 = f_3 = 0$): impossible for an indecomposable $\mathrm{MD}5$-algebra. -/
private theorem false_of_case_one_one (hMD5 : IsMDnAlgebra 5 L) (hindec : IsIndecomposable L)
    (b : Basis (Fin 5) ℝ L) {a₅ b₃ b₄ c₃ c₄ : ℝ}
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    (h01 : ⁅b 0, b 1⁆ = a₅ • b 4) (h02 : ⁅b 0, b 2⁆ = b₃ • b 2 + b₄ • b 3)
    (h03 : ⁅b 0, b 3⁆ = c₃ • b 2 + c₄ • b 3) (h04 : ⁅b 0, b 4⁆ = (b₃ + c₄) • b 4)
    (h12 : ⁅b 1, b 2⁆ = 0) (h13 : ⁅b 1, b 3⁆ = 0) (h14 : ⁅b 1, b 4⁆ = 0)
    (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0) (h34 : ⁅b 3, b 4⁆ = 0) : False := by
  have := hMD5.finiteDimensional
  have hMD : IsMDAlgebra L := hMD5.isMDAlgebra
  have hb4_G1 : b 4 ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    show b 4 ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule from
      hG1.symm ▸ Submodule.subset_span (by simp)
  have hskew (F : Dual ℝ L) (x y : L) : F ⁅x, y⁆ = -F ⁅y, x⁆ := by rw [← lie_skew, map_neg]
  let F₁ : Dual ℝ L := b.coord 2
  have hF₁_rank : kirillovRank F₁ = maxKirillovRank L :=
    kirillovRank_coord_two_eq_maxKirillovRank hMD5 b hG1
  have hk_b1 : ∀ j : Fin 5, F₁ ⁅b 1, b j⁆ = 0 := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · rw [hskew, h01, map_smul]; simp only [F₁, coord_b_eq]; norm_num
    · rw [lie_self, map_zero]
    · rw [h12, map_zero]
    · rw [h13, map_zero]
    · rw [h14, map_zero]
  have hk_b4 : ∀ j : Fin 5, F₁ ⁅b 4, b j⁆ = 0 := by
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · rw [hskew, h04, map_smul]; simp only [F₁, coord_b_eq]; norm_num
    · rw [hskew, h14, map_zero, neg_zero]
    · rw [hskew, h24, map_zero, neg_zero]
    · rw [hskew, h34, map_zero, neg_zero]
    · rw [lie_self, map_zero]
  have hF₁_le : kirillovRank F₁ ≤ 2 := by
    by_cases hb₃ : b₃ = 0
    · refine kirillovRank_le_two_of_three_ker_vecs b F₁ (b 1) (b 4) (b 2) 1 4 2 hk_b1 hk_b4 ?_
        (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
        (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h02, hb₃, zero_smul, zero_add, map_smul]; simp only [F₁, coord_b_eq]; norm_num
      · rw [hskew, h12, map_zero, neg_zero]
      · rw [lie_self, map_zero]
      · rw [h23]; simp only [F₁, coord_b_eq]; norm_num
      · rw [h24, map_zero]
    · refine kirillovRank_le_two_of_three_ker_vecs b F₁ (b 1) (b 4) (c₃ • b 2 - b₃ • b 3)
        1 4 3 hk_b1 hk_b4 ?_
        (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
        (by rw [map_sub, map_smul, map_smul, Finsupp.coe_sub, Finsupp.coe_smul,
              Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
              smul_eq_mul, repr_b_eq, repr_b_eq]; norm_num; exact hb₃)
        (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
      refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, lie_sub, lie_smul, lie_smul, h02, h03]
        simp only [F₁, map_sub, map_add, map_smul, coord_b_eq, smul_eq_mul]; norm_num; ring
      · rw [hskew, lie_sub, lie_smul, lie_smul, h12, h13, smul_zero, smul_zero, sub_self,
          map_zero, neg_zero]
      · rw [sub_lie, smul_lie, smul_lie, lie_self, ← lie_skew (b 3) (b 2), h23]
        simp only [F₁, smul_zero, zero_sub, map_neg, map_smul, coord_b_eq, smul_eq_mul]; norm_num
      · rw [sub_lie, smul_lie, smul_lie, h23, lie_self]
        simp only [F₁, smul_zero, sub_zero, map_smul, coord_b_eq, smul_eq_mul]; norm_num
      · rw [sub_lie, smul_lie, smul_lie, h24, h34, smul_zero, smul_zero, sub_self, map_zero]
  let F₂ : Dual ℝ L := b.coord 4
  have hF₂_rank : kirillovRank F₂ = maxKirillovRank L :=
    kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hMD hb4_G1
      (by rw [show F₂ (b 4) = 1 from by rw [coord_b_eq]; norm_num]; exact one_ne_zero)
  have hF₂_le : kirillovRank F₂ ≤ 2 := by omega
  have ha₅ : a₅ = 0 := by
    have hpf := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two hF₂_le (b 0) (b 1) (b 2) (b 3)
    rw [h01, h23, h02, h13, h03, h12] at hpf
    simp only [F₂, map_zero, map_add, map_smul, coord_b_eq, smul_eq_mul] at hpf
    norm_num at hpf; exact hpf
  have hdec : IsDecomposable L := by
    refine isDecomposable_of_central_basis_vec (by omega) b 1 ?_
      (repr_lie_eq_zero_of_mem_G1 b hG1 (Or.inr rfl))
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · rw [← lie_skew, h01, ha₅, zero_smul, neg_zero]
    · exact lie_self _
    · exact h12
    · exact h13
    · exact h14
  exact ((isIndecomposable_def L).mp hindec).2 hdec

/-- Case 1.2 ($e_3 = e_4 = 0, f_3 \ne 0$): impossible for an indecomposable $\mathrm{MD}5$-algebra.
-/
private theorem false_of_case_one_two (hMD5 : IsMDnAlgebra 5 L) (b : Basis (Fin 5) ℝ L)
    {a₅ b₃ b₄ c₃ c₄ f₃ : ℝ} (hf₃ : f₃ ≠ 0)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    (h01 : ⁅b 0, b 1⁆ = a₅ • b 4) (h02 : ⁅b 0, b 2⁆ = b₃ • b 2 + b₄ • b 3)
    (h03 : ⁅b 0, b 3⁆ = c₃ • b 2 + c₄ • b 3) (h04 : ⁅b 0, b 4⁆ = (b₃ + c₄) • b 4)
    (h12 : ⁅b 1, b 2⁆ = 0) (h13 : ⁅b 1, b 3⁆ = f₃ • b 2) (h14 : ⁅b 1, b 4⁆ = 0)
    (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0) (h34 : ⁅b 3, b 4⁆ = 0)
    (hrel1 : 0 = b₄ * f₃) (hrel3 : 0 = f₃ * (b₃ - c₄)) : False := by
  have := hMD5.finiteDimensional
  have hMD : IsMDAlgebra L := hMD5.isMDAlgebra
  have hb3_G1 : b 3 ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    show b 3 ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule from
      hG1.symm ▸ Submodule.subset_span (by simp)
  have hb₄ : b₄ = 0 := (mul_eq_zero.mp hrel1.symm).resolve_right hf₃
  have hb₃_eq : b₃ = c₄ := sub_eq_zero.mp ((mul_eq_zero.mp hrel3.symm).resolve_left hf₃)
  have h02' : ⁅b 0, b 2⁆ = c₄ • b 2 := by rw [h02, hb₃_eq, hb₄, zero_smul, add_zero]
  have hc₄_ne : c₄ ≠ 0 := fun hc0 ↦ by
    have hcoord_basis (i j : Fin 5) : b.repr ⁅b i, b j⁆ 3 = 0 := by
      have h02_0 : ⁅b 0, b 2⁆ = 0 := by rw [h02', hc0, zero_smul]
      have h03_0 : ⁅b 0, b 3⁆ = c₃ • b 2 := by rw [h03, hc0, zero_smul, add_zero]
      have hskew_r {p q : Fin 5} (h : b.repr ⁅b p, b q⁆ 3 = 0) : b.repr ⁅b q, b p⁆ 3 = 0 := by
        rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply, h, neg_zero]
      have hlt : ∀ p q : Fin 5, p < q → b.repr ⁅b p, b q⁆ 3 = 0 := by
        refine forall_fin5 ?_ ?_ ?_ ?_ ?_
        · refine forall_fin5 (fun h ↦ absurd h (lt_irrefl _)) ?_ ?_ ?_ ?_
          · intro _; rw [h01, map_smul, Finsupp.coe_smul, Pi.smul_apply, repr_b_eq]; norm_num
          · intro _; rw [h02_0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          · intro _; rw [h03_0, map_smul, Finsupp.coe_smul, Pi.smul_apply, repr_b_eq]; norm_num
          · intro _; rw [h04, map_smul, Finsupp.coe_smul, Pi.smul_apply, repr_b_eq]; norm_num
        · refine forall_fin5 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (lt_irrefl _)) ?_
            ?_ ?_
          · intro _; rw [h12, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          · intro _; rw [h13, map_smul, Finsupp.coe_smul, Pi.smul_apply, repr_b_eq]; norm_num
          · intro _; rw [h14, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        · refine forall_fin5 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
            (fun h ↦ absurd h (lt_irrefl _)) ?_ ?_
          · intro _; rw [h23, repr_b_eq]; norm_num
          · intro _; rw [h24, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        · refine forall_fin5 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
            (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (lt_irrefl _)) ?_
          · intro _; rw [h34, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        · exact forall_fin5 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
            (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
            (fun h ↦ absurd h (lt_irrefl _))
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hlt i j hij
      · rw [lie_self, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · exact hskew_r (hlt j i hji)
    have hker : (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ LinearMap.ker (b.coord 3) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← b.sum_repr x, ← b.sum_repr y, sum_lie, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [lie_sum, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_lie, lie_smul, map_smul, map_smul, Basis.coord_apply, hcoord_basis i j,
        smul_zero, smul_zero]
    have h0 : b.coord 3 (b 3) = 0 := LinearMap.mem_ker.mp (hker hb3_G1)
    rw [coord_b_eq] at h0; norm_num at h0
  let F₃ : Dual ℝ L := b.coord 2
  let F₄ : Dual ℝ L := b.coord 3
  have hF₃_max : kirillovRank F₃ = maxKirillovRank L :=
    kirillovRank_coord_two_eq_maxKirillovRank hMD5 b hG1
  have hF₄_max : kirillovRank F₄ = maxKirillovRank L :=
    kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hMD hb3_G1
      (by rw [show F₄ (b 3) = 1 from by rw [coord_b_eq]; norm_num]; exact one_ne_zero)
  have hF₃_ge : 4 ≤ kirillovRank F₃ := by
    refine four_le_kirillovRank_of_pfaffian_ne_zero (u₀ := b 0) (u₁ := b 1) (u₂ := b 2)
      (u₃ := b 3) ?_
    rw [h01, h23, h02', h13, h03, h12]
    have hval : F₃ (a₅ • b 4) * F₃ (b 4) - F₃ (c₄ • b 2) * F₃ (f₃ • b 2) +
        F₃ (c₃ • b 2 + c₄ • b 3) * F₃ 0 = -(c₄ * f₃) := by
      simp only [F₃, map_zero, map_add, map_smul, coord_b_eq, smul_eq_mul]; norm_num
    rw [hval]; exact neg_ne_zero.mpr (mul_ne_zero hc₄_ne hf₃)
  have hskew (F : Dual ℝ L) (x y : L) : F ⁅x, y⁆ = -F ⁅y, x⁆ := by rw [← lie_skew, map_neg]
  have hF₄_le : kirillovRank F₄ ≤ 2 := by
    refine kirillovRank_le_two_of_three_ker_vecs b F₄ (b 1) (b 2) (b 4) 1 2 4 ?_ ?_ ?_
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h01, map_smul]; simp only [F₄, coord_b_eq]; norm_num
      · rw [lie_self, map_zero]
      · rw [h12, map_zero]
      · rw [h13, map_smul]; simp only [F₄, coord_b_eq]; norm_num
      · rw [h14, map_zero]
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h02', map_smul]; simp only [F₄, coord_b_eq]; norm_num
      · rw [hskew, h12, map_zero, neg_zero]
      · rw [lie_self, map_zero]
      · rw [h23]; simp only [F₄, coord_b_eq]; norm_num
      · rw [h24, map_zero]
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h04, map_smul]; simp only [F₄, coord_b_eq]; norm_num
      · rw [hskew, h14, map_zero, neg_zero]
      · rw [hskew, h24, map_zero, neg_zero]
      · rw [hskew, h34, map_zero, neg_zero]
      · rw [lie_self, map_zero]
  omega

/-- Case 2 ($e_4 = 0 \wedge e_3 \ne 0$): impossible for an indecomposable $\mathrm{MD}5$-algebra. -/
private theorem false_of_case_two (hMD5 : IsMDnAlgebra 5 L) (hindec : IsIndecomposable L)
    (b₀ : Basis (Fin 5) ℝ L) {a₅ b₃ b₄ c₃ c₄ e₃ f₃ : ℝ} (he₃ : e₃ ≠ 0)
    (hG1₀ : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b₀ 2, b₀ 3, b₀ 4})
    (h01₀ : ⁅b₀ 0, b₀ 1⁆ = a₅ • b₀ 4) (h02₀ : ⁅b₀ 0, b₀ 2⁆ = b₃ • b₀ 2 + b₄ • b₀ 3)
    (h03₀ : ⁅b₀ 0, b₀ 3⁆ = c₃ • b₀ 2 + c₄ • b₀ 3) (h04₀ : ⁅b₀ 0, b₀ 4⁆ = (b₃ + c₄) • b₀ 4)
    (h12₀ : ⁅b₀ 1, b₀ 2⁆ = e₃ • b₀ 2) (h13₀ : ⁅b₀ 1, b₀ 3⁆ = f₃ • b₀ 2 - e₃ • b₀ 3)
    (h14₀ : ⁅b₀ 1, b₀ 4⁆ = 0) (h23₀ : ⁅b₀ 2, b₀ 3⁆ = b₀ 4)
    (h24₀ : ⁅b₀ 2, b₀ 4⁆ = 0) (h34₀ : ⁅b₀ 3, b₀ 4⁆ = 0)
    (hrel2 : 2 * e₃ * b₄ = 0) (hrel3 : 2 * c₃ * e₃ = f₃ * (b₃ - c₄)) : False := by
  have := hMD5.finiteDimensional
  have hMD : IsMDAlgebra L := hMD5.isMDAlgebra
  have hb₄ : b₄ = 0 := (mul_eq_zero.mp hrel2).resolve_left (mul_ne_zero two_ne_zero he₃)
  have h02₀' : ⁅b₀ 0, b₀ 2⁆ = b₃ • b₀ 2 := by rw [h02₀, hb₄, zero_smul, add_zero]
  let t : ℝ := f₃ / (2 * e₃); let s : ℝ := b₃ / e₃
  let f : Fin 5 → L := fun i ↦ match i with
    | 0 => b₀ 0 - s • b₀ 1 | 1 => e₃⁻¹ • b₀ 1 | 2 => b₀ 2 | 3 => b₀ 3 - t • b₀ 2 | 4 => b₀ 4
  let g : Fin 5 → L := fun i ↦ match i with
    | 0 => b₀ 0 + b₃ • b₀ 1 | 1 => e₃ • b₀ 1 | 2 => b₀ 2 | 3 => b₀ 3 + t • b₀ 2 | 4 => b₀ 4
  have hgf : ∀ i : Fin 5, b₀.constr ℝ g (f i) = b₀ i := fun i ↦ by
    fin_cases i
    · change b₀.constr ℝ g (b₀ 0 - s • b₀ 1) = b₀ 0
      rw [map_sub, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, div_mul_cancel₀ b₃ he₃]; abel
    · change b₀.constr ℝ g (e₃⁻¹ • b₀ 1) = b₀ 1
      rw [map_smul, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, inv_mul_cancel₀ he₃, one_smul]
    · exact b₀.constr_basis ℝ g 2
    · change b₀.constr ℝ g (b₀ 3 - t • b₀ 2) = b₀ 3
      rw [map_sub, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]; abel
    · exact b₀.constr_basis ℝ g 4
  have hfg : ∀ i : Fin 5, b₀.constr ℝ f (g i) = b₀ i := fun i ↦ by
    fin_cases i
    · change b₀.constr ℝ f (b₀ 0 + b₃ • b₀ 1) = b₀ 0
      rw [map_add, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, show b₃ * e₃⁻¹ = s from rfl]; abel
    · change b₀.constr ℝ f (e₃ • b₀ 1) = b₀ 1
      rw [map_smul, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, mul_inv_cancel₀ he₃, one_smul]
    · exact b₀.constr_basis ℝ f 2
    · change b₀.constr ℝ f (b₀ 3 + t • b₀ 2) = b₀ 3
      rw [map_add, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [f]; abel
    · exact b₀.constr_basis ℝ f 4
  let b := mapBasisFin5 b₀ f g hgf hfg
  have hb (i : Fin 5) : b i = f i := mapBasisFin5_apply b₀ f g hgf hfg i
  have hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} := by
    rw [hG1₀, hb 2, hb 3, hb 4]; dsimp only [f]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · rw [show b₀ 3 = (b₀ 3 - t • b₀ 2) + t • b₀ 2 by abel]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.subset_span (by simp)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.subset_span (by simp)
  let a₅' : ℝ := e₃⁻¹ * a₅; let c₄' : ℝ := b₃ + c₄
  have h01 : ⁅b 0, b 1⁆ = a₅' • b 4 := by
    rw [hb 0, hb 1, hb 4]; change ⁅b₀ 0 - s • b₀ 1, e₃⁻¹ • b₀ 1⁆ = a₅' • b₀ 4
    rw [sub_lie, lie_smul, lie_smul, smul_lie, lie_self, smul_zero, smul_zero, sub_zero,
      h01₀, smul_smul]
  have h02 : ⁅b 0, b 2⁆ = 0 := by
    rw [hb 0, hb 2]; change ⁅b₀ 0 - s • b₀ 1, b₀ 2⁆ = 0
    rw [sub_lie, smul_lie, h02₀', h12₀, smul_smul, div_mul_cancel₀ b₃ he₃, sub_self]
  have h03 : ⁅b 0, b 3⁆ = c₄' • b 3 := by
    rw [hb 0, hb 3]; change ⁅b₀ 0 - s • b₀ 1, b₀ 3 - t • b₀ 2⁆ = c₄' • (b₀ 3 - t • b₀ 2)
    rw [sub_lie, lie_sub, lie_sub, smul_lie, smul_lie, lie_smul, lie_smul, h03₀, h02₀', h13₀, h12₀]
    refine b₀.ext_elem fun k ↦ ?_
    simp only [map_sub, map_add, map_smul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq]
    fin_cases k
    · norm_num
    · norm_num
    · norm_num; dsimp only [s, t, c₄']; field_simp [he₃]; linarith
    · norm_num; dsimp only [s, c₄']; field_simp [he₃]; ring
    · norm_num
  have h04 : ⁅b 0, b 4⁆ = c₄' • b 4 := by
    rw [hb 0, hb 4]; change ⁅b₀ 0 - s • b₀ 1, b₀ 4⁆ = c₄' • b₀ 4
    rw [sub_lie, smul_lie, h04₀, h14₀, smul_zero, sub_zero]
  have h12 : ⁅b 1, b 2⁆ = b 2 := by
    rw [hb 1, hb 2]; change ⁅e₃⁻¹ • b₀ 1, b₀ 2⁆ = b₀ 2
    rw [smul_lie, h12₀, smul_smul, inv_mul_cancel₀ he₃, one_smul]
  have h13 : ⁅b 1, b 3⁆ = -b 3 := by
    rw [hb 1, hb 3]; change ⁅e₃⁻¹ • b₀ 1, b₀ 3 - t • b₀ 2⁆ = -(b₀ 3 - t • b₀ 2)
    rw [smul_lie, lie_sub, lie_smul, h13₀, h12₀]
    refine b₀.ext_elem fun k ↦ ?_
    simp only [map_neg, map_sub, map_smul, Finsupp.coe_neg, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq]
    fin_cases k
    · norm_num
    · norm_num
    · norm_num; dsimp only [t]; field_simp [he₃]; ring
    · norm_num; field_simp [he₃]
    · norm_num
  have h14 : ⁅b 1, b 4⁆ = 0 := by
    rw [hb 1, hb 4]; change ⁅e₃⁻¹ • b₀ 1, b₀ 4⁆ = 0; rw [smul_lie, h14₀, smul_zero]
  have h23 : ⁅b 2, b 3⁆ = b 4 := by
    rw [hb 2, hb 3, hb 4]; change ⁅b₀ 2, b₀ 3 - t • b₀ 2⁆ = b₀ 4
    rw [lie_sub, lie_smul, h23₀, lie_self, smul_zero, sub_zero]
  have h24 : ⁅b 2, b 4⁆ = 0 := by rw [hb 2, hb 4]; exact h24₀
  have h34 : ⁅b 3, b 4⁆ = 0 := by
    rw [hb 3, hb 4]; change ⁅b₀ 3 - t • b₀ 2, b₀ 4⁆ = 0
    rw [sub_lie, smul_lie, h34₀, h24₀, smul_zero, sub_zero]
  have hb2_G1 : b 2 ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    show b 2 ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule from
      hG1.symm ▸ Submodule.subset_span (by simp)
  have hskew (F : Dual ℝ L) (x y : L) : F ⁅x, y⁆ = -F ⁅y, x⁆ := by rw [← lie_skew, map_neg]
  let F₀ : Dual ℝ L := b.coord 2
  have hF₀_max : kirillovRank F₀ = maxKirillovRank L :=
    kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hMD hb2_G1
      (by rw [show F₀ (b 2) = 1 from by rw [coord_b_eq]; norm_num]; exact one_ne_zero)
  have hF₀_le : kirillovRank F₀ ≤ 2 := by
    refine kirillovRank_le_two_of_three_ker_vecs b F₀ (b 0) (b 3) (b 4) 0 3 4 ?_ ?_ ?_
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [lie_self, map_zero]
      · rw [h01, map_smul]; simp only [F₀, coord_b_eq]; norm_num
      · rw [h02, map_zero]
      · rw [h03, map_smul]; simp only [F₀, coord_b_eq]; norm_num
      · rw [h04, map_smul]; simp only [F₀, coord_b_eq]; norm_num
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h03, map_smul]; simp only [F₀, coord_b_eq]; norm_num
      · rw [hskew, h13, map_neg]; simp only [F₀, coord_b_eq]; norm_num
      · rw [hskew, h23]; simp only [F₀, coord_b_eq]; norm_num
      · rw [lie_self, map_zero]
      · rw [h34, map_zero]
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h04, map_smul]; simp only [F₀, coord_b_eq]; norm_num
      · rw [hskew, h14, map_zero, neg_zero]
      · rw [hskew, h24, map_zero, neg_zero]
      · rw [hskew, h34, map_zero, neg_zero]
      · rw [lie_self, map_zero]
  have hmax_le : ∀ F : Dual ℝ L, kirillovRank F ≤ 2 := fun F ↦
    (kirillovRank_le_maxKirillovRank F).trans (hF₀_max ▸ hF₀_le)
  have hc₄' : c₄' = 0 := by
    let F : Dual ℝ L := b.coord 2 + b.coord 3
    have hpf := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two (hmax_le F)
      (b 0) (b 3) (b 1) (b 2)
    have h31 : ⁅b 3, b 1⁆ = b 3 := by rw [← lie_skew, h13, neg_neg]
    have h32 : ⁅b 3, b 2⁆ = -b 4 := by rw [← lie_skew, h23]
    rw [h03, h12, h01, h32, h02, h31] at hpf
    simp only [F, LinearMap.add_apply, map_zero, map_neg, map_smul, coord_b_eq, smul_eq_mul] at hpf
    norm_num at hpf; exact hpf
  have ha₅' : a₅' = 0 := by
    let F : Dual ℝ L := b.coord 4
    have hpf := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two (hmax_le F)
      (b 0) (b 1) (b 2) (b 3)
    rw [h01, h23, h02, h13, h03, h12] at hpf
    simp only [F, map_zero, map_neg, map_smul, coord_b_eq, smul_eq_mul] at hpf
    norm_num at hpf; exact hpf
  have hdec : IsDecomposable L := by
    refine isDecomposable_of_central_basis_vec (by omega) b 0 ?_
      (repr_lie_eq_zero_of_mem_G1 b hG1 (Or.inl rfl))
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · exact lie_self _
    · rw [h01, ha₅', zero_smul]
    · exact h02
    · rw [h03, hc₄', zero_smul]
    · rw [h04, hc₄', zero_smul]
  exact ((isIndecomposable_def L).mp hindec).2 hdec

end CasesOneAndTwo

/-! ### Part 3: Case 3 Reduction, Canonical Basis, and Main Classification Theorem -/

section CaseThreeAndMain
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Case 3 normal form: when $e_4 \ne 0$, a single change of basis brings the Lie brackets into the
$(\lambda, \mu, \theta)$-parameterized family. -/
private theorem case_three_normal_form (b₀ : Basis (Fin 5) ℝ L)
    {a₅ b₃ b₄ c₃ c₄ e₃ e₄ f₃ : ℝ} (he₄ : e₄ ≠ 0)
    (hG1₀ : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b₀ 2, b₀ 3, b₀ 4})
    (h01₀ : ⁅b₀ 0, b₀ 1⁆ = a₅ • b₀ 4) (h02₀ : ⁅b₀ 0, b₀ 2⁆ = b₃ • b₀ 2 + b₄ • b₀ 3)
    (h03₀ : ⁅b₀ 0, b₀ 3⁆ = c₃ • b₀ 2 + c₄ • b₀ 3) (h04₀ : ⁅b₀ 0, b₀ 4⁆ = (b₃ + c₄) • b₀ 4)
    (h12₀ : ⁅b₀ 1, b₀ 2⁆ = e₃ • b₀ 2 + e₄ • b₀ 3) (h13₀ : ⁅b₀ 1, b₀ 3⁆ = f₃ • b₀ 2 - e₃ • b₀ 3)
    (h14₀ : ⁅b₀ 1, b₀ 4⁆ = 0) (h23₀ : ⁅b₀ 2, b₀ 3⁆ = b₀ 4)
    (h24₀ : ⁅b₀ 2, b₀ 4⁆ = 0) (h34₀ : ⁅b₀ 3, b₀ 4⁆ = 0)
    (hrel1 : e₄ * c₃ = b₄ * f₃) (hrel2 : 2 * e₃ * b₄ = e₄ * (b₃ - c₄)) :
    ∃ (b : Basis (Fin 5) ℝ L) (lam μ θ : ℝ),
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
      ⁅b 0, b 1⁆ = lam • b 4 ∧ ⁅b 0, b 2⁆ = μ • b 2 ∧ ⁅b 0, b 3⁆ = μ • b 3 ∧
      ⁅b 0, b 4⁆ = (2 * μ) • b 4 ∧ ⁅b 1, b 2⁆ = b 3 ∧ ⁅b 1, b 3⁆ = θ • b 2 ∧
      ⁅b 1, b 4⁆ = 0 ∧ ⁅b 2, b 3⁆ = b 4 ∧ ⁅b 2, b 4⁆ = 0 ∧ ⁅b 3, b 4⁆ = 0 := by
  let β : ℝ := b₄ / e₄
  let f : Fin 5 → L := fun i ↦ match i with
    | 0 => b₀ 0 - β • b₀ 1 | 1 => b₀ 1 | 2 => b₀ 2
    | 3 => e₃ • b₀ 2 + e₄ • b₀ 3 | 4 => e₄ • b₀ 4
  let g : Fin 5 → L := fun i ↦ match i with
    | 0 => b₀ 0 + β • b₀ 1 | 1 => b₀ 1 | 2 => b₀ 2
    | 3 => -(e₃ / e₄) • b₀ 2 + e₄⁻¹ • b₀ 3 | 4 => e₄⁻¹ • b₀ 4
  have hgf : ∀ i : Fin 5, b₀.constr ℝ g (f i) = b₀ i := fun i ↦ by
    fin_cases i
    · change b₀.constr ℝ g (b₀ 0 - β • b₀ 1) = b₀ 0
      rw [map_sub, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]; abel
    · exact b₀.constr_basis ℝ g 1
    · exact b₀.constr_basis ℝ g 2
    · change b₀.constr ℝ g (e₃ • b₀ 2 + e₄ • b₀ 3) = b₀ 3
      rw [map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]
      rw [smul_add, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ e₃ he₄, neg_smul,
        mul_inv_cancel₀ he₄, one_smul]; abel
    · change b₀.constr ℝ g (e₄ • b₀ 4) = b₀ 4
      rw [map_smul, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, mul_inv_cancel₀ he₄, one_smul]
  have hfg : ∀ i : Fin 5, b₀.constr ℝ f (g i) = b₀ i := fun i ↦ by
    fin_cases i
    · change b₀.constr ℝ f (b₀ 0 + β • b₀ 1) = b₀ 0
      rw [map_add, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [f]; abel
    · exact b₀.constr_basis ℝ f 1
    · exact b₀.constr_basis ℝ f 2
    · change b₀.constr ℝ f (-(e₃ / e₄) • b₀ 2 + e₄⁻¹ • b₀ 3) = b₀ 3
      rw [map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis]
      dsimp only [f]
      rw [smul_add, neg_smul, smul_smul, smul_smul, inv_mul_cancel₀ he₄, one_smul,
        show e₄⁻¹ * e₃ = e₃ / e₄ from by ring]; abel
    · change b₀.constr ℝ f (e₄⁻¹ • b₀ 4) = b₀ 4
      rw [map_smul, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, inv_mul_cancel₀ he₄, one_smul]
  let b := mapBasisFin5 b₀ f g hgf hfg
  have hb (i : Fin 5) : b i = f i := mapBasisFin5_apply b₀ f g hgf hfg i
  refine ⟨b, e₄⁻¹ * a₅, (b₃ + c₄) / 2, e₄ * f₃ + e₃ ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hG1₀, hb 2, hb 3, hb 4]; dsimp only [f]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hmem : e₄⁻¹ • (e₃ • b₀ 2 + e₄ • b₀ 3) - (e₃ / e₄) • b₀ 2 ∈
            Submodule.span ℝ {b₀ 2, e₃ • b₀ 2 + e₄ • b₀ 3, e₄ • b₀ 4} :=
          Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        have heq : e₄⁻¹ • (e₃ • b₀ 2 + e₄ • b₀ 3) - (e₃ / e₄) • b₀ 2 = b₀ 3 := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ he₄, one_smul,
            show e₄⁻¹ * e₃ = e₃ / e₄ from by ring]; abel
        rwa [heq] at hmem
      · have hmem : e₄⁻¹ • (e₄ • b₀ 4) ∈
            Submodule.span ℝ {b₀ 2, e₃ • b₀ 2 + e₄ • b₀ 3, e₄ • b₀ 4} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        rwa [smul_smul, inv_mul_cancel₀ he₄, one_smul] at hmem
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [hb 0, hb 1, hb 4]; change ⁅b₀ 0 - β • b₀ 1, b₀ 1⁆ = (e₄⁻¹ * a₅) • (e₄ • b₀ 4)
    rw [sub_lie, smul_lie, h01₀, lie_self, smul_zero, sub_zero, smul_smul]
    congr 1; rw [mul_assoc, mul_comm a₅ e₄, ← mul_assoc, inv_mul_cancel₀ he₄, one_mul]
  · rw [hb 0, hb 2]; change ⁅b₀ 0 - β • b₀ 1, b₀ 2⁆ = ((b₃ + c₄) / 2) • b₀ 2
    rw [sub_lie, smul_lie, h02₀, h12₀]; refine b₀.ext_elem fun k ↦ ?_
    simp only [map_sub, map_add, map_smul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq]
    fin_cases k
    · norm_num
    · norm_num
    · norm_num; dsimp only [β]; field_simp [he₄]; linarith
    · norm_num; dsimp only [β]; field_simp [he₄]; ring
    · norm_num
  · rw [hb 0, hb 3]
    change ⁅b₀ 0 - β • b₀ 1, e₃ • b₀ 2 + e₄ • b₀ 3⁆ = ((b₃ + c₄) / 2) • (e₃ • b₀ 2 + e₄ • b₀ 3)
    rw [sub_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_smul, lie_smul,
      h02₀, h03₀, h12₀, h13₀]
    refine b₀.ext_elem fun k ↦ ?_
    simp only [map_sub, map_add, map_smul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq]
    fin_cases k
    · norm_num
    · norm_num
    · norm_num; dsimp only [β]; field_simp [he₄]
      linear_combination e₃ * hrel2.symm + 2 * e₄ * hrel1
    · norm_num; dsimp only [β]; field_simp [he₄]; linarith
    · norm_num
  · rw [hb 0, hb 4]
    change ⁅b₀ 0 - β • b₀ 1, e₄ • b₀ 4⁆ = (2 * ((b₃ + c₄) / 2)) • (e₄ • b₀ 4)
    rw [sub_lie, smul_lie, lie_smul, lie_smul, h04₀, h14₀, smul_zero, smul_zero, sub_zero,
      smul_smul, smul_smul]; congr 1; ring
  · rw [hb 1, hb 2, hb 3]; exact h12₀
  · rw [hb 1, hb 3, hb 2]; change ⁅b₀ 1, e₃ • b₀ 2 + e₄ • b₀ 3⁆ = (e₄ * f₃ + e₃ ^ 2) • b₀ 2
    rw [lie_add, lie_smul, lie_smul, h12₀, h13₀]; refine b₀.ext_elem fun k ↦ ?_
    simp only [map_add, map_sub, map_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repr_b_eq]
    revert k
    refine forall_fin5 (by norm_num) (by norm_num) (by norm_num; ring) (by norm_num; ring)
      (by norm_num)
  · rw [hb 1, hb 4]; change ⁅b₀ 1, e₄ • b₀ 4⁆ = 0; rw [lie_smul, h14₀, smul_zero]
  · rw [hb 2, hb 3, hb 4]; change ⁅b₀ 2, e₃ • b₀ 2 + e₄ • b₀ 3⁆ = e₄ • b₀ 4
    rw [lie_add, lie_smul, lie_smul, lie_self, h23₀, smul_zero, zero_add]
  · rw [hb 2, hb 4]; change ⁅b₀ 2, e₄ • b₀ 4⁆ = 0; rw [lie_smul, h24₀, smul_zero]
  · rw [hb 3, hb 4]; change ⁅e₃ • b₀ 2 + e₄ • b₀ 3, e₄ • b₀ 4⁆ = 0
    rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, h24₀, h34₀, smul_zero, smul_zero,
      smul_zero, add_zero]

/-- Case 3.2 ($\mu = 0$): impossible for an indecomposable $\mathrm{MD}5$-algebra. -/
private theorem false_of_case_three_mu_zero (hMD5 : IsMDnAlgebra 5 L) (hindec : IsIndecomposable L)
    (b : Basis (Fin 5) ℝ L) {lam θ : ℝ}
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    (h01 : ⁅b 0, b 1⁆ = lam • b 4) (h02 : ⁅b 0, b 2⁆ = 0) (h03 : ⁅b 0, b 3⁆ = 0)
    (h04 : ⁅b 0, b 4⁆ = 0) (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = θ • b 2)
    (h14 : ⁅b 1, b 4⁆ = 0) (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0)
    (h34 : ⁅b 3, b 4⁆ = 0) : False := by
  have := hMD5.finiteDimensional
  have hskew (F : Dual ℝ L) (x y : L) : F ⁅x, y⁆ = -F ⁅y, x⁆ := by rw [← lie_skew, map_neg]
  let F₁ : Dual ℝ L := b.coord 2
  have hF₁_max : kirillovRank F₁ = maxKirillovRank L :=
    kirillovRank_coord_two_eq_maxKirillovRank hMD5 b hG1
  have hF₁_le : kirillovRank F₁ ≤ 2 := by
    refine kirillovRank_le_two_of_three_ker_vecs b F₁ (b 0) (b 2) (b 4) 0 2 4 ?_ ?_ ?_
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
      (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num) (by rw [repr_b_eq]; norm_num)
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [lie_self, map_zero]
      · rw [h01, map_smul]; simp only [F₁, coord_b_eq]; norm_num
      · rw [h02, map_zero]
      · rw [h03, map_zero]
      · rw [h04, map_zero]
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h02, map_zero, neg_zero]
      · rw [hskew, h12]; simp only [F₁, coord_b_eq]; norm_num
      · rw [lie_self, map_zero]
      · rw [h23]; simp only [F₁, coord_b_eq]; norm_num
      · rw [h24, map_zero]
    · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
      · rw [hskew, h04, map_zero, neg_zero]
      · rw [hskew, h14, map_zero, neg_zero]
      · rw [hskew, h24, map_zero, neg_zero]
      · rw [hskew, h34, map_zero, neg_zero]
      · rw [lie_self, map_zero]
  have hF₂_le : kirillovRank (b.coord 4) ≤ 2 :=
    (kirillovRank_le_maxKirillovRank (b.coord 4)).trans (hF₁_max ▸ hF₁_le)
  have hlam : lam = 0 := by
    have hpf := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two hF₂_le (b 0) (b 1) (b 2) (b 3)
    rw [h01, h23, h02, h13, h03, h12] at hpf
    simp only [map_zero, map_smul, coord_b_eq, smul_eq_mul] at hpf
    norm_num at hpf; exact hpf
  have hdec : IsDecomposable L := by
    refine isDecomposable_of_central_basis_vec (by omega) b 0 ?_
      (repr_lie_eq_zero_of_mem_G1 b hG1 (Or.inl rfl))
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · exact lie_self _
    · rw [h01, hlam, zero_smul]
    · exact h02
    · exact h03
    · exact h04
  exact ((isIndecomposable_def L).mp hindec).2 hdec

/-- Case 3.1 ($\mu \ne 0$): forces $\theta < 0$ and rescales to the canonical Lie brackets. -/
private theorem exists_canonical_basis_of_case_three_mu_ne_zero
    (hMD5 : IsMDnAlgebra 5 L) (b : Basis (Fin 5) ℝ L) {lam μ θ : ℝ} (hμ : μ ≠ 0)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4})
    (h01 : ⁅b 0, b 1⁆ = lam • b 4) (h02 : ⁅b 0, b 2⁆ = μ • b 2) (h03 : ⁅b 0, b 3⁆ = μ • b 3)
    (h04 : ⁅b 0, b 4⁆ = (2 * μ) • b 4) (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = θ • b 2)
    (h14 : ⁅b 1, b 4⁆ = 0) (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0)
    (h34 : ⁅b 3, b 4⁆ = 0) :
    ∃ b' : Basis (Fin 5) ℝ L,
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b' 2, b' 3, b' 4} ∧
      ⁅b' 0, b' 1⁆ = 0 ∧ ⁅b' 0, b' 2⁆ = b' 2 ∧ ⁅b' 0, b' 3⁆ = b' 3 ∧
      ⁅b' 0, b' 4⁆ = (2 : ℝ) • b' 4 ∧ ⁅b' 1, b' 2⁆ = b' 3 ∧ ⁅b' 1, b' 3⁆ = -b' 2 ∧
      ⁅b' 1, b' 4⁆ = 0 ∧ ⁅b' 2, b' 3⁆ = b' 4 ∧ ⁅b' 2, b' 4⁆ = 0 ∧ ⁅b' 3, b' 4⁆ = 0 := by
  have := hMD5.finiteDimensional
  have hMD : IsMDAlgebra L := hMD5.isMDAlgebra
  have hmax_ge : 4 ≤ maxKirillovRank L := by
    have h4 : 4 ≤ kirillovRank (b.coord 4) := by
      refine four_le_kirillovRank_of_pfaffian_ne_zero (u₀ := b 0) (u₁ := b 4) (u₂ := b 2)
        (u₃ := b 3) ?_
      have h43 : ⁅b 4, b 3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
      have h42 : ⁅b 4, b 2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
      rw [h04, h23, h02, h43, h03, h42]
      have hval : b.coord 4 ((2 * μ) • b 4) * b.coord 4 (b 4) -
          b.coord 4 (μ • b 2) * b.coord 4 0 + b.coord 4 (μ • b 3) * b.coord 4 0 = 2 * μ := by
        simp only [map_zero, map_smul, coord_b_eq, smul_eq_mul]; norm_num
      rw [hval]; exact mul_ne_zero two_ne_zero hμ
    exact h4.trans (kirillovRank_le_maxKirillovRank (b.coord 4))
  have hθ_neg : θ < 0 := by
    by_contra hnot; push Not at hnot
    let s : ℝ := Real.sqrt θ
    have hs2 : s * s = θ := Real.mul_self_sqrt hnot
    let F : Dual ℝ L := b.coord 2 + s • b.coord 3
    have hb2_G1 : b 2 ∈ LieAlgebra.derivedSeries ℝ L 1 :=
      show b 2 ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule from
        hG1.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    have hF_max : kirillovRank F = maxKirillovRank L :=
      kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hMD hb2_G1
        (by simp only [F, LinearMap.add_apply, LinearMap.smul_apply, coord_b_eq, smul_eq_mul]
            norm_num)
    have hskew (x y : L) : F ⁅x, y⁆ = -F ⁅y, x⁆ := by rw [← lie_skew, map_neg]
    have hF_le : kirillovRank F ≤ 2 := by
      refine kirillovRank_le_two_of_three_ker_vecs b F
        (s • b 0 - μ • b 1) (b 3 - s • b 2) (b 4) 1 3 4 ?_ ?_ ?_
        (by simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, repr_b_eq]; norm_num; exact hμ)
        (by simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, repr_b_eq]; norm_num)
        (by rw [repr_b_eq]; norm_num)
        (by simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, repr_b_eq]; norm_num)
        (by simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, repr_b_eq]; norm_num)
        (by simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, repr_b_eq]; norm_num)
      · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
        · rw [sub_lie, smul_lie, smul_lie, lie_self, ← lie_skew (b 1) (b 0), h01]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_neg, map_smul,
            smul_zero, coord_b_eq, smul_eq_mul]; norm_num
        · rw [sub_lie, smul_lie, smul_lie, h01, lie_self]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            smul_zero, coord_b_eq, smul_eq_mul]; norm_num
        · rw [sub_lie, smul_lie, smul_lie, h02, h12]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            coord_b_eq, smul_eq_mul]; norm_num; ring
        · rw [sub_lie, smul_lie, smul_lie, h03, h13]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            coord_b_eq, smul_eq_mul]; norm_num
          linear_combination μ * hs2
        · rw [sub_lie, smul_lie, smul_lie, h04, h14]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            smul_zero, coord_b_eq, smul_eq_mul]; norm_num
      · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
        · rw [hskew, lie_sub, lie_smul, h03, h02]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            coord_b_eq, smul_eq_mul]; norm_num; ring
        · rw [hskew, lie_sub, lie_smul, h13, h12]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            coord_b_eq, smul_eq_mul]; norm_num; linarith [hs2]
        · rw [sub_lie, smul_lie, ← lie_skew (b 3) (b 2), h23, lie_self]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_neg,
            smul_zero, coord_b_eq]; norm_num
        · rw [sub_lie, smul_lie, lie_self, h23]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul,
            coord_b_eq, smul_eq_mul]; norm_num
        · rw [sub_lie, smul_lie, h34, h24, smul_zero, sub_self, map_zero]
      · refine forall_fin5 ?_ ?_ ?_ ?_ ?_
        · rw [hskew, h04, map_smul]
          simp only [F, LinearMap.add_apply, LinearMap.smul_apply, coord_b_eq, smul_eq_mul]
          norm_num
        · rw [hskew, h14, map_zero, neg_zero]
        · rw [hskew, h24, map_zero, neg_zero]
        · rw [hskew, h34, map_zero, neg_zero]
        · rw [lie_self, map_zero]
    omega
  let s : ℝ := Real.sqrt (-θ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hθ_neg)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs2 : s * s = -θ := Real.mul_self_sqrt (le_of_lt (neg_pos.mpr hθ_neg))
  let c : ℝ := lam / (2 * μ * s)
  let d : ℝ := lam * s / (2 * μ)
  let f : Fin 5 → L := fun i ↦ match i with
    | 0 => μ⁻¹ • b 0 | 1 => s⁻¹ • b 1 - c • b 4 | 2 => b 2 | 3 => s⁻¹ • b 3 | 4 => s⁻¹ • b 4
  let g : Fin 5 → L := fun i ↦ match i with
    | 0 => μ • b 0 | 1 => s • b 1 + d • b 4 | 2 => b 2 | 3 => s • b 3 | 4 => s • b 4
  have hgf : ∀ i : Fin 5, b.constr ℝ g (f i) = b i := fun i ↦ by
    fin_cases i
    · change b.constr ℝ g (μ⁻¹ • b 0) = b 0
      rw [map_smul, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    · change b.constr ℝ g (s⁻¹ • b 1 - c • b 4) = b 1
      rw [map_sub, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [g]
      rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      have hcd : s⁻¹ * d = c * s := by dsimp only [c, d]; field_simp [hμ, hs_ne]
      rw [hcd]; abel
    · exact b.constr_basis ℝ g 2
    · change b.constr ℝ g (s⁻¹ • b 3) = b 3
      rw [map_smul, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    · change b.constr ℝ g (s⁻¹ • b 4) = b 4
      rw [map_smul, Basis.constr_basis]; dsimp only [g]
      rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  have hfg : ∀ i : Fin 5, b.constr ℝ f (g i) = b i := fun i ↦ by
    fin_cases i
    · change b.constr ℝ f (μ • b 0) = b 0
      rw [map_smul, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    · change b.constr ℝ f (s • b 1 + d • b 4) = b 1
      rw [map_add, map_smul, map_smul, Basis.constr_basis, Basis.constr_basis]; dsimp only [f]
      rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
      have hcd : s * c = d * s⁻¹ := by dsimp only [c, d]; field_simp [hμ, hs_ne]
      rw [hcd]; abel
    · exact b.constr_basis ℝ f 2
    · change b.constr ℝ f (s • b 3) = b 3
      rw [map_smul, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    · change b.constr ℝ f (s • b 4) = b 4
      rw [map_smul, Basis.constr_basis]; dsimp only [f]
      rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  let b' := mapBasisFin5 b f g hgf hfg
  have hb' (i : Fin 5) : b' i = f i := mapBasisFin5_apply b f g hgf hfg i
  refine ⟨b', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG1, hb' 2, hb' 3, hb' 4]; dsimp only [f]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hmem : s • (s⁻¹ • b 3) ∈ Submodule.span ℝ {b 2, s⁻¹ • b 3, s⁻¹ • b 4} :=
          Submodule.smul_mem _ s (Submodule.subset_span (by simp))
        rwa [smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at hmem
      · have hmem : s • (s⁻¹ • b 4) ∈ Submodule.span ℝ {b 2, s⁻¹ • b 3, s⁻¹ • b 4} :=
          Submodule.smul_mem _ s (Submodule.subset_span (by simp))
        rwa [smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at hmem
    · rintro x (rfl | rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [hb' 0, hb' 1]; change ⁅μ⁻¹ • b 0, s⁻¹ • b 1 - c • b 4⁆ = 0
    rw [smul_lie, lie_sub, lie_smul, lie_smul, h01, h04, smul_sub, smul_smul, smul_smul,
      smul_smul, smul_smul]
    have hcoef : μ⁻¹ * s⁻¹ * lam = μ⁻¹ * c * (2 * μ) := by
      dsimp only [c]; field_simp [hμ, hs_ne]
    rw [hcoef, sub_self]
  · rw [hb' 0, hb' 2]; change ⁅μ⁻¹ • b 0, b 2⁆ = b 2
    rw [smul_lie, h02, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · rw [hb' 0, hb' 3]; change ⁅μ⁻¹ • b 0, s⁻¹ • b 3⁆ = s⁻¹ • b 3
    rw [smul_lie, lie_smul, h03, smul_smul, smul_smul]
    congr 1; rw [mul_assoc, mul_comm s⁻¹ μ, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  · rw [hb' 0, hb' 4]; change ⁅μ⁻¹ • b 0, s⁻¹ • b 4⁆ = (2 : ℝ) • (s⁻¹ • b 4)
    rw [smul_lie, lie_smul, h04, smul_smul, smul_smul, smul_smul]
    congr 1; rw [show μ⁻¹ * s⁻¹ * (2 * μ) = (μ⁻¹ * μ) * (2 * s⁻¹) by ring,
      inv_mul_cancel₀ hμ, one_mul]
  · rw [hb' 1, hb' 2, hb' 3]; change ⁅s⁻¹ • b 1 - c • b 4, b 2⁆ = s⁻¹ • b 3
    have h42 : ⁅b 4, b 2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
    rw [sub_lie, smul_lie, smul_lie, h12, h42, smul_zero, sub_zero]
  · rw [hb' 1, hb' 3, hb' 2]; change ⁅s⁻¹ • b 1 - c • b 4, s⁻¹ • b 3⁆ = -b 2
    have h43 : ⁅b 4, b 3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
    rw [sub_lie, smul_lie, smul_lie, lie_smul, lie_smul, h13, h43, smul_zero, smul_zero, sub_zero,
      smul_smul, smul_smul]
    have hcoef : s⁻¹ * s⁻¹ * θ = -1 := by
      have hθ_eq : θ = -(s * s) := by linarith
      rw [hθ_eq, show s⁻¹ * s⁻¹ * -(s * s) = -((s⁻¹ * s) * (s⁻¹ * s)) by ring,
        inv_mul_cancel₀ hs_ne, one_mul]
    rw [hcoef, neg_one_smul]
  · rw [hb' 1, hb' 4]; change ⁅s⁻¹ • b 1 - c • b 4, s⁻¹ • b 4⁆ = 0
    rw [sub_lie, smul_lie, smul_lie, lie_smul, lie_smul, h14, lie_self, smul_zero, smul_zero,
      smul_zero, sub_self]
  · rw [hb' 2, hb' 3, hb' 4]; change ⁅b 2, s⁻¹ • b 3⁆ = s⁻¹ • b 4
    rw [lie_smul, h23]
  · rw [hb' 2, hb' 4]; change ⁅b 2, s⁻¹ • b 4⁆ = 0; rw [lie_smul, h24, smul_zero]
  · rw [hb' 3, hb' 4]; change ⁅s⁻¹ • b 3, s⁻¹ • b 4⁆ = 0
    rw [smul_lie, lie_smul, h34, smul_zero, smul_zero]

/-- **Canonical adapted basis of an indecomposable $\mathrm{MD}5$-algebra with non-commutative
derived ideal**: there exist an ordered basis $(X_1, X_2, X_3, X_4, X_5)$ of $L$ and the
corresponding ordered basis $(X_3, X_4, X_5)$ of $L^1$ such that $[X_3, X_4] = X_5$, the
restricted adjoint operators $\mathrm{ad}_{X_1}|_{L^1}$ and $\mathrm{ad}_{X_2}|_{L^1}$ have
matrices $\mathrm{diag}(1, 1, 2)$ and $\begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0
\end{pmatrix}$ respectively, and all remaining basis Lie brackets vanish. -/
theorem exists_canonical_basis_of_isMD5_isIndecomposable
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1))
    (hindec : IsIndecomposable L) :
    ∃ (b : Basis (Fin 5) ℝ L) (b₁ : Basis (Fin 3) ℝ (LieAlgebra.derivedSeries ℝ L 1)),
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
      (b₁ 0 : L) = b 2 ∧ (b₁ 1 : L) = b 3 ∧ (b₁ 2 : L) = b 4 ∧
      ⁅b 0, b 1⁆ = 0 ∧ ⁅b 0, b 2⁆ = b 2 ∧ ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 0, b 4⁆ = (2 : ℝ) • b 4 ∧ ⁅b 1, b 2⁆ = b 3 ∧ ⁅b 1, b 3⁆ = -b 2 ∧
      ⁅b 1, b 4⁆ = 0 ∧ ⁅b 2, b 3⁆ = b 4 ∧ ⁅b 2, b 4⁆ = 0 ∧ ⁅b 3, b 4⁆ = 0 ∧
      LinearMap.toMatrix b₁ b₁ (adOnDerivedOne (b 0)) =
        Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]] ∧
      LinearMap.toMatrix b₁ b₁ (adOnDerivedOne (b 1)) =
        Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  obtain ⟨b₀, a₅, b₃, b₄, c₃, c₄, e₃, e₄, f₃, hG1₀, _, h01₀, h02₀, h03₀, h04₀, h12₀, h13₀,
    h14₀, h23₀, h24₀, h34₀, hrel1, hrel2, hrel3⟩ :=
    exists_reduced_basis_of_isMD5_nonabelian hMD5 hnc
  have hcanon : ∃ b : Basis (Fin 5) ℝ L,
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
      ⁅b 0, b 1⁆ = 0 ∧ ⁅b 0, b 2⁆ = b 2 ∧ ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 0, b 4⁆ = (2 : ℝ) • b 4 ∧ ⁅b 1, b 2⁆ = b 3 ∧ ⁅b 1, b 3⁆ = -b 2 ∧
      ⁅b 1, b 4⁆ = 0 ∧ ⁅b 2, b 3⁆ = b 4 ∧ ⁅b 2, b 4⁆ = 0 ∧ ⁅b 3, b 4⁆ = 0 := by
    by_cases he₄ : e₄ = 0
    · by_cases he₃ : e₃ = 0
      · have h12' : ⁅b₀ 1, b₀ 2⁆ = 0 := by rw [h12₀, he₃, he₄, zero_smul, zero_smul, add_zero]
        have h13' : ⁅b₀ 1, b₀ 3⁆ = f₃ • b₀ 2 := by rw [h13₀, he₃, zero_smul, sub_zero]
        by_cases hf₃ : f₃ = 0
        · exact absurd (false_of_case_one_one hMD5 hindec b₀ hG1₀ h01₀ h02₀ h03₀ h04₀ h12'
            (by rw [h13', hf₃, zero_smul]) h14₀ h23₀ h24₀ h34₀) False.elim
        · rw [he₄, zero_mul] at hrel1; rw [he₃, mul_zero] at hrel3
          exact absurd (false_of_case_one_two hMD5 b₀ hf₃ hG1₀ h01₀ h02₀ h03₀ h04₀ h12' h13'
            h14₀ h23₀ h24₀ h34₀ hrel1 hrel3) False.elim
      · have h12' : ⁅b₀ 1, b₀ 2⁆ = e₃ • b₀ 2 := by rw [h12₀, he₄, zero_smul, add_zero]
        rw [he₄, zero_mul] at hrel2
        exact absurd (false_of_case_two hMD5 hindec b₀ he₃ hG1₀ h01₀ h02₀ h03₀ h04₀ h12' h13₀
          h14₀ h23₀ h24₀ h34₀ hrel2 hrel3) False.elim
    · obtain ⟨b, lam, μ, θ, hG1, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ :=
        case_three_normal_form b₀ he₄ hG1₀ h01₀ h02₀ h03₀ h04₀ h12₀ h13₀ h14₀ h23₀ h24₀ h34₀
          hrel1 hrel2
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at h02 h03
        rw [hμ, mul_zero, zero_smul] at h04
        exact absurd (false_of_case_three_mu_zero hMD5 hindec b hG1 h01 h02 h03 h04 h12 h13
          h14 h23 h24 h34) False.elim
      · exact exists_canonical_basis_of_case_three_mu_ne_zero hMD5 b hμ hG1 h01 h02 h03 h04
          h12 h13 h14 h23 h24 h34
  obtain ⟨b, hG1, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := hcanon
  obtain ⟨b₁, hb₁_0, hb₁_1, hb₁_2, hb₁_repr⟩ := derivedOne_basis_of_span b hG1
  refine ⟨b, b₁, hG1, hb₁_0, hb₁_1, hb₁_2, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, ?_,
    ?_⟩
  · ext i j
    revert i j
    refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      (simp only [LinearMap.toMatrix_apply, (hb₁_repr _).1, (hb₁_repr _).2.1, (hb₁_repr _).2.2,
         adOnDerivedOne_apply, hb₁_0, hb₁_1, hb₁_2, h02, h03, h04, repr_b_eq, Matrix.of_apply];
       norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one])
  · ext i j
    revert i j
    refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      (simp only [LinearMap.toMatrix_apply, (hb₁_repr _).1, (hb₁_repr _).2.1, (hb₁_repr _).2.2,
         adOnDerivedOne_apply, hb₁_0, hb₁_1, hb₁_2, h12, h13, h14, map_neg, Finsupp.coe_neg,
         Pi.neg_apply, repr_b_eq, Matrix.of_apply];
       norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one])

/-- **Uniqueness up to isomorphism (indecomposable case)**: every indecomposable
$\mathrm{MD}5$-algebra with non-commutative derived ideal is Lie-isomorphic to
`CanonicalMD5Algebra`. -/
theorem nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1))
    (hindec : IsIndecomposable L) : Nonempty (L ≃ₗ⁅ℝ⁆ CanonicalMD5Algebra) := by
  obtain ⟨b, _, _, _, _, _, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, _, _⟩ :=
    exists_canonical_basis_of_isMD5_isIndecomposable hMD5 hnc hindec
  exact ⟨CanonicalMD5Algebra.lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩

/-- **Complete characterization of the indecomposable class**: a real Lie algebra $L$ is an
indecomposable $\mathrm{MD}5$-algebra with non-commutative derived ideal if and only if $L$ is
Lie-isomorphic to `CanonicalMD5Algebra`. -/
theorem isMD5_nonabelian_isIndecomposable_iff_nonempty_lieEquiv :
    (IsMDnAlgebra 5 L ∧ ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) ∧ IsIndecomposable L) ↔
      Nonempty (L ≃ₗ⁅ℝ⁆ CanonicalMD5Algebra) := by
  refine ⟨fun ⟨hMD5, hnc, hindec⟩ ↦
      nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable hMD5 hnc hindec,
    fun ⟨e⟩ ↦ ?_⟩
  refine ⟨(isMDnAlgebra_iff_of_lieEquiv e).mpr CanonicalMD5Algebra.isMDnAlgebra, ?_,
    (isIndecomposable_iff_of_lieEquiv e).mpr CanonicalMD5Algebra.isIndecomposable⟩
  intro hab
  have h2_bot : LieAlgebra.derivedSeries ℝ L 2 = ⊥ :=
    (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ L) 1).mp hab
  have h2_can : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hx : e.symm y ∈ LieAlgebra.derivedSeries ℝ L 2 :=
      LieIdeal.derivedSeries_map_le (f := e.symm.toLieHom) 2 (LieIdeal.mem_map hy)
    have hx0 : e.symm y = 0 := (LieSubmodule.mem_bot _).mp (h2_bot ▸ hx)
    have hy0 : y = 0 := by rw [← e.apply_symm_apply y, hx0, map_zero]
    rw [hy0]; exact zero_mem _
  exact CanonicalMD5Algebra.not_isLieAbelian_derivedSeries_one
    ((LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ CanonicalMD5Algebra) 1).mpr h2_can)

/-- Any two indecomposable $\mathrm{MD}5$-algebras having non-commutative derived ideals are
Lie-isomorphic. -/
theorem nonempty_lieEquiv_of_isMD5_nonabelian_isIndecomposable
    {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    (hL : IsMDnAlgebra 5 L) (hncL : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1))
    (hindecL : IsIndecomposable L)
    (hL' : IsMDnAlgebra 5 L') (hncL' : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L' 1))
    (hindecL' : IsIndecomposable L') : Nonempty (L ≃ₗ⁅ℝ⁆ L') := by
  obtain ⟨e₁⟩ := nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable hL hncL hindecL
  obtain ⟨e₂⟩ := nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable hL' hncL' hindecL'
  exact ⟨e₁.trans e₂.symm⟩

/-- **Classification of $5$-dimensional MD-algebras having non-commutative derived ideals**:
for any $\mathrm{MD}5$-algebra $L$ whose first derived ideal $L^1 = [L, L]$ is non-commutative:
(i) if $L$ is decomposable, then $L \cong H \times K$ for nontrivial MD-algebra ideals $H, K$ of
dimension at most $4$; and
(ii) if $L$ is indecomposable, then $L$ admits a canonical adapted basis $(X_1, \dots, X_5)$ with
$L^1 = \mathrm{span}(X_3, X_4, X_5)$, $[X_3, X_4] = X_5$, the canonical $\mathrm{ad}_{X_1}|_{L^1}$
and $\mathrm{ad}_{X_2}|_{L^1}$ matrices, all remaining basis brackets trivial, and $L$ is
Lie-isomorphic to `CanonicalMD5Algebra`. -/
theorem classification_md5_noncommutative_derived
    (hMD5 : IsMDnAlgebra 5 L) (hnc : ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)) :
    (IsDecomposable L →
      ∃ H K : LieIdeal ℝ L,
        Nontrivial H ∧ Nontrivial K ∧ IsMDAlgebra H ∧ IsMDAlgebra K ∧
        1 ≤ finrank ℝ H ∧ finrank ℝ H ≤ 4 ∧ 1 ≤ finrank ℝ K ∧ finrank ℝ K ≤ 4 ∧
        finrank ℝ H + finrank ℝ K = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ H × K)) ∧
    (IsIndecomposable L →
      (∃ (b : Basis (Fin 5) ℝ L) (b₁ : Basis (Fin 3) ℝ (LieAlgebra.derivedSeries ℝ L 1)),
        (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = Submodule.span ℝ {b 2, b 3, b 4} ∧
        (b₁ 0 : L) = b 2 ∧ (b₁ 1 : L) = b 3 ∧ (b₁ 2 : L) = b 4 ∧
        ⁅b 0, b 1⁆ = 0 ∧ ⁅b 0, b 2⁆ = b 2 ∧ ⁅b 0, b 3⁆ = b 3 ∧
        ⁅b 0, b 4⁆ = (2 : ℝ) • b 4 ∧ ⁅b 1, b 2⁆ = b 3 ∧ ⁅b 1, b 3⁆ = -b 2 ∧
        ⁅b 1, b 4⁆ = 0 ∧ ⁅b 2, b 3⁆ = b 4 ∧ ⁅b 2, b 4⁆ = 0 ∧ ⁅b 3, b 4⁆ = 0 ∧
        LinearMap.toMatrix b₁ b₁ (adOnDerivedOne (b 0)) =
          Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]] ∧
        LinearMap.toMatrix b₁ b₁ (adOnDerivedOne (b 1)) =
          Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]) ∧
      Nonempty (L ≃ₗ⁅ℝ⁆ CanonicalMD5Algebra)) :=
  ⟨exists_mdAlgebra_factors_le_four_of_isDecomposable hMD5, fun hindec ↦
    ⟨exists_canonical_basis_of_isMD5_isIndecomposable hMD5 hnc hindec,
      nonempty_lieEquiv_canonicalMD5Algebra_of_isIndecomposable hMD5 hnc hindec⟩⟩

end CaseThreeAndMain

end Papers.arxiv_1101_2181
