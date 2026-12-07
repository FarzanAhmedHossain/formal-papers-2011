module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia,
"Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals",
arXiv:1101.2181 (v2), https://arxiv.org/abs/1101.2181. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.Geometry.Lie.EngelGroup
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Invariance

/-!
# Kirillov Rank, $4 \times 4$ Skew-Symmetric Pfaffians, and Coadjoint Orbits

Formalization of Subsection 1.1 (*The K-representation and K-orbits*) and the Lie-group
solvability bridge from Section 1 of Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia,
*Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals*,
`arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`), proved under standard Lean axioms.

## Source correspondence

* `main.tex:55-61` (Definition 1.1.1): upstream `TauCeti.Lie.coadjointRepresentation` and smooth
  orbit map `coadjointOrbitMap`.
* `main.tex:63-66` (Definition 1.1.2): `coadjointOrbit`, `coadjointOrbitDim`, `kirillovRank`,
  `even_kirillovRank`, `even_coadjointOrbitDim`.
* `main.tex:70-72` (Proposition 1.1.3):
  `ker_kirillovForm_eq_map_lieSubalgebraOfSubgroup_stabilizer`,
  `finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation`,
  `coadjointOrbitDim_eq_finrank_sub_stabilizer`, `coadjointOrbitDim_eq_kirillovRank`,
  `kirillovRank_eq_finrank_sub_lieAnnihilator`.

## Main declarations

* **Kirillov rank and $4 \times 4$ skew-symmetric Pfaffian bounds**:
  * `det_fin_four_of_skew`, `det_fin_four_eq_zero_iff_of_skew`.
  * `kirillovRank`, `kirillovRank_eq_finrank_quotient_lieAnnihilator`,
    `kirillovRank_eq_finrank_sub_lieAnnihilator`,
    `kirillovRank_eq_finrank_sub_functionalIndex`, `even_kirillovRank`.
  * `kirillovRank_eq_zero_iff_forall_mem_derivedSeries_one`,
    `kirillovRank_pos_iff_exists_mem_derivedSeries_one`,
    `kirillovRank_coprod`, `card_le_kirillovRank_of_det_ne_zero`,
    `two_le_kirillovRank_of_apply_lie_ne_zero`.
  * `four_le_kirillovRank_of_pfaffian_ne_zero`,
    `kirillov_pfaffian_eq_zero_of_kirillovRank_lt_four`,
    `kirillov_pfaffian_eq_zero_of_kirillovRank_le_two`.
* **Coadjoint orbits, Proposition 1.1.3, and Lie-group solvability bridge**:
  * `coadjointOrbit`, `coadjointOrbitMap`, `contMDiff_coadjointOrbitMap`,
    `mvfderiv_coadjointOrbitMap_one_apply`, `mfderiv_coadjointOrbitMap_one_apply`,
    `ker_mfderiv_coadjointOrbitMap_one`.
  * `coadjointOrbitDim`, `finrank_range_mfderiv_coadjointOrbitMap`,
    `ker_kirillovForm_eq_map_lieSubalgebraOfSubgroup_stabilizer`,
    `finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation`,
    `coadjointOrbitDim_eq_finrank_sub_stabilizer`,
    `coadjointOrbitDim_eq_kirillovRank`, `even_coadjointOrbitDim`.
  * `isSolvable_groupLieAlgebra_of_isSolvable`.
-/

@[expose] public section

open scoped Manifold ContDiff Matrix commutatorElement
open Module (Dual Basis finrank)
open LinearMap (BilinForm)

namespace Papers.arxiv_1101_2181

open TauCeti.Lie

/-! ### Part 1: Skew-Symmetric $4 \times 4$ Pfaffian Identity and Kirillov Rank -/

section SkewFour
variable {R : Type*} [CommRing R]

/-- The determinant of a $4 \times 4$ skew-symmetric matrix with zero diagonal equals the square of
its Pfaffian $M_{01} M_{23} - M_{02} M_{13} + M_{03} M_{12}$. -/
theorem det_fin_four_of_skew (M : Matrix (Fin 4) (Fin 4) R) (hdiag : ∀ i, M i i = 0)
    (hskew : ∀ i j, M j i = -M i j) :
    M.det = (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h2s : (2 : Fin 3).succ = 3 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, h2s, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Matrix.det_fin_three]
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2; have h33 := hdiag 3
  have h10 := hskew 0 1; have h20 := hskew 0 2; have h30 := hskew 0 3
  have h21 := hskew 1 2; have h31 := hskew 1 3; have h32 := hskew 2 3
  have hs1 : (1 : Fin 4).succAbove 0 = 0 := rfl; have hs2 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs3 : (1 : Fin 4).succAbove 2 = 3 := rfl; have ht1 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have ht2 : (2 : Fin 4).succAbove 1 = 1 := rfl; have ht3 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hu1 : (3 : Fin 4).succAbove 0 = 0 := rfl; have hu2 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hu3 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [hs1, hs2, hs3, ht1, ht2, ht3, hu1, hu2, hu3]
  simp only [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]; ring

/-- Over any commutative ring without zero divisors, the determinant of a $4 \times 4$
skew-symmetric matrix with zero diagonal vanishes if and only if its Pfaffian vanishes. -/
theorem det_fin_four_eq_zero_iff_of_skew [NoZeroDivisors R] (M : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M j i = -M i j) :
    M.det = 0 ↔ M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 = 0 := by
  rw [det_fin_four_of_skew M hdiag hskew, sq_eq_zero_iff]

end SkewFour

section KirillovRankGeneral
variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']

/-- The **Kirillov rank** $\mathrm{rank}\, B_F$ of a linear functional $F \in L^*$ on a Lie algebra
$L$ over $K$, defined as the dimension of the range of $F.\mathrm{kirillovForm}$
($x \mapsto F([x, \cdot])$). -/
noncomputable def kirillovRank (F : Dual K L) : ℕ := finrank K (LinearMap.range F.kirillovForm)

/-- Definitional unfolding of `kirillovRank`. -/
theorem kirillovRank_def (F : Dual K L) :
    kirillovRank F = finrank K (LinearMap.range F.kirillovForm) := rfl

/-- The Kirillov rank of $F$ equals the dimension of the algebraic tangent quotient $L / L_F$,
where $L_F$ is the coadjoint stabilizer (`TauCeti.lieAnnihilator K L F`). -/
theorem kirillovRank_eq_finrank_quotient_lieAnnihilator (F : Dual K L) :
    kirillovRank F = finrank K (L ⧸ (TauCeti.lieAnnihilator K L F).toSubmodule) := by
  rw [kirillovRank_def]
  exact ((Submodule.quotEquivOfEq _ _ F.ker_kirillovForm.symm).trans
    F.kirillovForm.quotKerEquivRange).finrank_eq.symm

@[simp] theorem kirillovRank_zero : kirillovRank (0 : Dual K L) = 0 := by
  rw [kirillovRank_def, Dual.kirillovForm_zero, LinearMap.range_zero, finrank_bot]

/-- Scaling a functional by a nonzero scalar preserves its Kirillov rank. -/
theorem kirillovRank_smul {c : K} (hc : c ≠ 0) (F : Dual K L) :
    kirillovRank (c • F) = kirillovRank F := by
  rw [kirillovRank_def, kirillovRank_def, Dual.kirillovForm_smul]
  have hrange : LinearMap.range (c • F.kirillovForm) = LinearMap.range F.kirillovForm := by
    ext α; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by rwa [map_smul]⟩,
      fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩
  rw [hrange]

/-- Pulling back a functional along a Lie algebra isomorphism preserves its Kirillov rank. -/
theorem kirillovRank_comp_lieEquiv (e : L ≃ₗ⁅K⁆ L') (F : Dual K L') :
    kirillovRank (F.comp (e : L →ₗ[K] L')) = kirillovRank F := by
  rw [kirillovRank_eq_finrank_quotient_lieAnnihilator,
    kirillovRank_eq_finrank_quotient_lieAnnihilator]
  exact (Dual.quotientLieAnnihilatorEquiv F e.surjective rfl).finrank_eq

/-- On an abelian Lie algebra, every functional has Kirillov rank zero. -/
@[simp] theorem kirillovRank_eq_zero_of_isLieAbelian [IsLieAbelian L] (F : Dual K L) :
    kirillovRank F = 0 := by
  rw [kirillovRank_def, LieAlgebra.kirillovForm_eq_zero_of_isLieAbelian,
    LinearMap.range_zero, finrank_bot]

end KirillovRankGeneral

section KirillovRankFiniteDim
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- On a finite-dimensional Lie algebra, the Kirillov rank of $F$ equals $\dim L - \dim L_F$. -/
theorem kirillovRank_eq_finrank_sub_lieAnnihilator (F : Dual K L) :
    kirillovRank F = finrank K L - finrank K (TauCeti.lieAnnihilator K L F) := by
  have hadd := Submodule.finrank_quotient_add_finrank (TauCeti.lieAnnihilator K L F).toSubmodule
  rw [kirillovRank_eq_finrank_quotient_lieAnnihilator]
  change finrank K (L ⧸ (TauCeti.lieAnnihilator K L F).toSubmodule) =
    finrank K L - finrank K (TauCeti.lieAnnihilator K L F).toSubmodule
  omega

/-- On a finite-dimensional Lie algebra, the Kirillov rank of $F$ equals
$\dim L - \mathrm{functionalIndex}(F)$. -/
theorem kirillovRank_eq_finrank_sub_functionalIndex (F : Dual K L) :
    kirillovRank F = finrank K L - LieAlgebra.functionalIndex F := by
  rw [LieAlgebra.functionalIndex_eq_finrank_lieAnnihilator,
    kirillovRank_eq_finrank_sub_lieAnnihilator]

/-- Every functional on a finite-dimensional Lie algebra over a field has even Kirillov rank. -/
theorem even_kirillovRank (F : Dual K L) : Even (kirillovRank F) := by
  rw [kirillovRank_eq_finrank_sub_functionalIndex]
  exact LieAlgebra.even_finrank_sub_functionalIndex F

/-- The Kirillov rank of any functional is bounded above by the dimension of the Lie algebra. -/
theorem kirillovRank_le_finrank (F : Dual K L) : kirillovRank F ≤ finrank K L := by
  rw [kirillovRank_eq_finrank_sub_functionalIndex]; exact Nat.sub_le _ _

/-- On a finite-dimensional Lie algebra, $F$ has Kirillov rank zero if and only if $F$ vanishes on
all brackets $[x, y]$. -/
theorem kirillovRank_eq_zero_iff {F : Dual K L} :
    kirillovRank F = 0 ↔ ∀ x y : L, F ⁅x, y⁆ = 0 := by
  rw [kirillovRank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply, LinearMap.ext_iff, Dual.kirillovForm_apply]

/-- On a finite-dimensional Lie algebra, $F$ has Kirillov rank zero if and only if $F$ vanishes
identically on the first derived ideal $L^1 = [L, L]$. -/
theorem kirillovRank_eq_zero_iff_forall_mem_derivedSeries_one {F : Dual K L} :
    kirillovRank F = 0 ↔ ∀ u ∈ LieAlgebra.derivedSeries K L 1, F u = 0 := by
  rw [kirillovRank_eq_zero_iff]
  refine ⟨fun h u hu ↦ ?_, fun h x y ↦ h ⁅x, y⁆ (LieSubmodule.lie_mem_lie trivial trivial)⟩
  have hle : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ LinearMap.ker F := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩; exact LinearMap.mem_ker.mpr (h x y)
  exact LinearMap.mem_ker.mp (hle hu)

/-- On a finite-dimensional Lie algebra, $F$ has strictly positive Kirillov rank if and only if $F$
does not vanish identically on the first derived ideal $L^1 = [L, L]$. -/
theorem kirillovRank_pos_iff_exists_mem_derivedSeries_one {F : Dual K L} :
    0 < kirillovRank F ↔ ∃ u ∈ LieAlgebra.derivedSeries K L 1, F u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, kirillovRank_eq_zero_iff_forall_mem_derivedSeries_one]
  push Not; rfl

/-- Kirillov rank is additive across direct products of finite-dimensional Lie algebras. -/
theorem kirillovRank_coprod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (F₁ : Dual K L₁) (F₂ : Dual K L₂) :
    kirillovRank (F₁.coprod F₂) = kirillovRank F₁ + kirillovRank F₂ := by
  rw [kirillovRank_eq_finrank_quotient_lieAnnihilator,
    kirillovRank_eq_finrank_quotient_lieAnnihilator,
    kirillovRank_eq_finrank_quotient_lieAnnihilator,
    Dual.finrank_quotient_lieAnnihilator_coprod]

/-- **Minor-determinant Kirillov rank bound**: if a finite family $(u_i)_{i \in \iota}$ in $L$ has
nonsingular Kirillov Gram matrix $(F([u_i, u_j]))_{i, j \in \iota}$, then $|\iota|$ does not exceed
the Kirillov rank of $F$. -/
theorem card_le_kirillovRank_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Dual K L) (u : ι → L) (hdet : (Matrix.of fun i j : ι ↦ F ⁅u i, u j⁆).det ≠ 0) :
    Fintype.card ι ≤ kirillovRank F := by
  have hle := BilinForm.card_add_finrank_ker_le_of_isUnit_det F.kirillovForm u
    (isUnit_iff_ne_zero.mpr (by simpa only [Dual.kirillovForm_apply] using hdet))
  have hrank := kirillovRank_eq_finrank_sub_functionalIndex F
  rw [LieAlgebra.functionalIndex_def] at hrank; omega

/-- If $F([x, y]) \neq 0$, then the Kirillov rank of $F$ is at least $2$. -/
theorem two_le_kirillovRank_of_apply_lie_ne_zero {F : Dual K L} {x y : L} (h : F ⁅x, y⁆ ≠ 0) :
    2 ≤ kirillovRank F := by
  let u : Fin 2 → L := ![x, y]
  have hdet : (Matrix.of fun i j : Fin 2 ↦ F ⁅u i, u j⁆).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have h10 : F ⁅y, x⁆ = -F ⁅x, y⁆ := by rw [← lie_skew, map_neg]
    simp only [Matrix.of_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, lie_self, map_zero, h10, zero_mul, mul_neg, zero_sub, neg_neg]
    exact mul_ne_zero h h
  simpa using card_le_kirillovRank_of_det_ne_zero F u hdet

/-- If the $4$-element Kirillov Pfaffian
$F([u_0, u_1]) F([u_2, u_3]) - F([u_0, u_2]) F([u_1, u_3]) + F([u_0, u_3]) F([u_1, u_2])$ is
nonzero, then the Kirillov rank of $F$ is at least $4$. -/
theorem four_le_kirillovRank_of_pfaffian_ne_zero {F : Dual K L} {u₀ u₁ u₂ u₃ : L}
    (h : F ⁅u₀, u₁⁆ * F ⁅u₂, u₃⁆ - F ⁅u₀, u₂⁆ * F ⁅u₁, u₃⁆ + F ⁅u₀, u₃⁆ * F ⁅u₁, u₂⁆ ≠ 0) :
    4 ≤ kirillovRank F := by
  let u : Fin 4 → L := ![u₀, u₁, u₂, u₃]
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j : Fin 4 ↦ F ⁅u i, u j⁆
  have hdiag : ∀ i, M i i = 0 := fun i ↦ by simp [M]
  have hskew : ∀ i j, M j i = -M i j := fun i j ↦ by
    simp only [M, Matrix.of_apply]; rw [← lie_skew, map_neg]
  have hdet : M.det ≠ 0 := by
    rw [det_fin_four_of_skew M hdiag hskew]; exact pow_ne_zero 2 h
  simpa using card_le_kirillovRank_of_det_ne_zero F u hdet

/-- Whenever $F$ has Kirillov rank strictly less than $4$, the $4$-element Kirillov Pfaffian
vanishes for every quadruple $u_0, u_1, u_2, u_3 \in L$. -/
theorem kirillov_pfaffian_eq_zero_of_kirillovRank_lt_four {F : Dual K L}
    (hF : kirillovRank F < 4) (u₀ u₁ u₂ u₃ : L) :
    F ⁅u₀, u₁⁆ * F ⁅u₂, u₃⁆ - F ⁅u₀, u₂⁆ * F ⁅u₁, u₃⁆ + F ⁅u₀, u₃⁆ * F ⁅u₁, u₂⁆ = 0 := by
  by_contra hne
  exact absurd (four_le_kirillovRank_of_pfaffian_ne_zero hne) (not_le.mpr hF)

/-- Whenever $F$ has Kirillov rank at most $2$, the $4$-element Kirillov Pfaffian vanishes for
every quadruple $u_0, u_1, u_2, u_3 \in L$. -/
theorem kirillov_pfaffian_eq_zero_of_kirillovRank_le_two {F : Dual K L}
    (hF : kirillovRank F ≤ 2) (u₀ u₁ u₂ u₃ : L) :
    F ⁅u₀, u₁⁆ * F ⁅u₂, u₃⁆ - F ⁅u₀, u₂⁆ * F ⁅u₁, u₃⁆ + F ⁅u₀, u₃⁆ * F ⁅u₁, u₂⁆ = 0 :=
  kirillov_pfaffian_eq_zero_of_kirillovRank_lt_four (by omega) u₀ u₁ u₂ u₃

end KirillovRankFiniteDim

/-! ### Part 2: Coadjoint Orbits, Orbit Dimension, and Lie-Group Solvability Bridge -/

section CoadjointOrbitGeneral
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

variable (𝕜 I G) in
/-- The **coadjoint orbit** (or **K-orbit**) $\Omega_F = \{ \mathrm{Ad}^*_g F \mid g \in G \}$ of a
linear functional $F$ on the tangent Lie algebra $\mathrm{Lie}(G)$ under the coadjoint
representation of $G$. -/
noncomputable def coadjointOrbit (F : Dual 𝕜 (GroupLieAlgebra I G)) :
    Set (Dual 𝕜 (GroupLieAlgebra I G)) :=
  Set.range fun g : G ↦ coadjointRepresentation 𝕜 I G g F

/-- Definitional unfolding of `coadjointOrbit`. -/
theorem coadjointOrbit_def (F : Dual 𝕜 (GroupLieAlgebra I G)) :
    coadjointOrbit 𝕜 I G F = Set.range fun g : G ↦ coadjointRepresentation 𝕜 I G g F := rfl

@[simp, grind =] theorem mem_coadjointOrbit_iff {F ν : Dual 𝕜 (GroupLieAlgebra I G)} :
    ν ∈ coadjointOrbit 𝕜 I G F ↔ ∃ g : G, coadjointRepresentation 𝕜 I G g F = ν := Iff.rfl

/-- Every functional lies in its own coadjoint orbit. -/
theorem self_mem_coadjointOrbit (F : Dual 𝕜 (GroupLieAlgebra I G)) :
    F ∈ coadjointOrbit 𝕜 I G F := ⟨1, by simp⟩

/-- The coadjoint orbit of a coadjoint translate $\mathrm{Ad}^*_g F$ coincides with the coadjoint
orbit of $F$. -/
@[simp] theorem coadjointOrbit_coadjointRepresentation_apply (g : G)
    (F : Dual 𝕜 (GroupLieAlgebra I G)) :
    coadjointOrbit 𝕜 I G (coadjointRepresentation 𝕜 I G g F) = coadjointOrbit 𝕜 I G F := by
  ext ν; simp only [mem_coadjointOrbit_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by simpa [map_mul] using hh⟩,
    fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by simpa [map_mul] using hh⟩⟩

end CoadjointOrbitGeneral

section CoadjointOrbitSmooth
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The smooth **coadjoint orbit map** $g \mapsto \mathrm{Ad}^*_g F$ from a finite-dimensional
smooth real Lie group $G$ into the normed dual space `StrongDual ℝ E` of its model space. -/
noncomputable def coadjointOrbitMap (F : Dual ℝ (GroupLieAlgebra I G)) (g : G) : StrongDual ℝ E :=
  LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from coadjointRepresentation ℝ I G g F)

/-- Definitional unfolding of `coadjointOrbitMap`. -/
theorem coadjointOrbitMap_def (F : Dual ℝ (GroupLieAlgebra I G)) (g : G) :
    coadjointOrbitMap I G F g = LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G g F : E →ₗ[ℝ] ℝ) := rfl

@[simp, grind =] theorem coadjointOrbitMap_apply (F : Dual ℝ (GroupLieAlgebra I G)) (g : G)
    (ξ : E) :
    coadjointOrbitMap I G F g ξ =
      coadjointRepresentation ℝ I G g F (ξ : GroupLieAlgebra I G) := rfl

/-- Evaluating `coadjointOrbitMap` at $1 \in G$ recovers the base functional $F$. -/
theorem coadjointOrbitMap_one_apply (F : Dual ℝ (GroupLieAlgebra I G)) (ξ : E) :
    coadjointOrbitMap I G F 1 ξ = F (ξ : GroupLieAlgebra I G) := by simp [coadjointOrbitMap_apply]

/-- Right-multiplying the group variable in `coadjointOrbitMap` translates the base functional by
the coadjoint action. -/
theorem coadjointOrbitMap_mul (F : Dual ℝ (GroupLieAlgebra I G)) (g h : G) :
    coadjointOrbitMap I G F (g * h) =
      coadjointOrbitMap I G (coadjointRepresentation ℝ I G h F) g := by
  ext ξ; simp [coadjointOrbitMap_apply, map_mul]

variable (I G) in
/-- On a finite-dimensional smooth real Lie group $G$, the coadjoint orbit map
$g \mapsto \mathrm{Ad}^*_g F$ into `StrongDual ℝ E` is smooth ($C^\infty$). -/
theorem contMDiff_coadjointOrbitMap (F : Dual ℝ (GroupLieAlgebra I G)) :
    ContMDiff I 𝓘(ℝ, StrongDual ℝ E) ∞ (coadjointOrbitMap I G F) := by
  let b := Module.finBasis ℝ E
  let bv (i : Fin (finrank ℝ E)) : GroupLieAlgebra I G := b i
  have hexp : coadjointOrbitMap I G F = fun g : G ↦
      ∑ i, (coadjointRepresentation ℝ I G g F (bv i)) •
        LinearMap.toContinuousLinearMap (b.coord i) := by
    ext g ξ
    let ev : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ξ
    let ξ' : GroupLieAlgebra I G := ξ
    change coadjointRepresentation ℝ I G g F ξ' =
      ev (∑ i, (coadjointRepresentation ℝ I G g F (bv i)) •
        LinearMap.toContinuousLinearMap (b.coord i))
    rw [map_sum]
    have hξ : ξ' = ∑ i, b.repr ξ i • bv i := (b.sum_repr ξ).symm
    conv_lhs => rw [hξ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
  rw [hexp]
  exact ContMDiff.sum fun i _ ↦
    (contMDiff_coadjointRepresentation_apply F (bv i)).smul contMDiff_const

/-- The vector-valued derivative at $1 \in G$ of the coadjoint orbit map
$g \mapsto \mathrm{Ad}^*_g F$, in the direction $\eta$ evaluated on $\xi$, equals
$F([\xi, \eta])$. -/
theorem mvfderiv_coadjointOrbitMap_one_apply (F : Dual ℝ (GroupLieAlgebra I G))
    (η ξ : GroupLieAlgebra I G) :
    mvfderiv I (coadjointOrbitMap I G F) 1 η (ξ : E) = F ⁅ξ, η⁆ := by
  let ev : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (ξ : E)
  have hcomp := ev.mvfderiv_comp_apply
    ((contMDiff_coadjointOrbitMap I G F).mdifferentiableAt (by simp)) η
  have hfun : ev ∘ coadjointOrbitMap I G F =
      fun g : G ↦ coadjointRepresentation ℝ I G g F ξ := rfl
  rw [hfun, mvfderiv_coadjointRepresentation_apply_one F ξ η] at hcomp
  exact hcomp.symm

/-- The manifold derivative at $1 \in G$ of the coadjoint orbit map $g \mapsto \mathrm{Ad}^*_g F$,
read in `StrongDual ℝ E` via `NormedSpace.fromTangentSpace` and evaluated on $\xi$, equals
$F([\xi, \eta]) = -B_F(\eta, \xi)$. -/
theorem mfderiv_coadjointOrbitMap_one_apply (F : Dual ℝ (GroupLieAlgebra I G))
    (η ξ : GroupLieAlgebra I G) :
    NormedSpace.fromTangentSpace (coadjointOrbitMap I G F 1)
        (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1 η) (ξ : E) = F ⁅ξ, η⁆ := by
  rw [← mvfderiv_coadjointOrbitMap_one_apply]; rfl

/-- Evaluated via `kirillovForm`, the derivative at $1 \in G$ of the coadjoint orbit map satisfies
$(d(\mathrm{coadjointOrbitMap}_F)_1 \eta)(\xi) = -B_F(\eta, \xi)$. -/
theorem mfderiv_coadjointOrbitMap_one_apply_eq_neg_kirillovForm
    (F : Dual ℝ (GroupLieAlgebra I G)) (η ξ : GroupLieAlgebra I G) :
    NormedSpace.fromTangentSpace (coadjointOrbitMap I G F 1)
        (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1 η) (ξ : E) =
      -F.kirillovForm η ξ := by
  rw [mfderiv_coadjointOrbitMap_one_apply, Dual.kirillovForm_apply, ← lie_skew, map_neg]

/-- The kernel of the differential at $1 \in G$ of the coadjoint orbit map
$g \mapsto \mathrm{Ad}^*_g F$ coincides with the kernel of the Kirillov bilinear form $B_F$. -/
theorem ker_mfderiv_coadjointOrbitMap_one (F : Dual ℝ (GroupLieAlgebra I G)) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1).toLinearMap =
      LinearMap.ker F.kirillovForm := by
  ext η
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← (NormedSpace.fromTangentSpace (coadjointOrbitMap I G F 1)).map_eq_zero_iff]
  change mvfderiv I (coadjointOrbitMap I G F) 1 η = 0 ↔ η ∈ LinearMap.ker F.kirillovForm
  rw [ContinuousLinearMap.ext_iff, LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun h ξ ↦ ?_, fun h ξ ↦ ?_⟩
  · have hξ : mvfderiv I (coadjointOrbitMap I G F) 1 η (ξ : E) = 0 := h (ξ : E)
    rw [mvfderiv_coadjointOrbitMap_one_apply, ← lie_skew, map_neg, neg_eq_zero] at hξ
    rw [Dual.kirillovForm_apply, LinearMap.zero_apply]; exact hξ
  · let ξ' : GroupLieAlgebra I G := ξ
    have hξ := h ξ'
    rw [Dual.kirillovForm_apply, LinearMap.zero_apply] at hξ
    change mvfderiv I (coadjointOrbitMap I G F) 1 η (ξ' : E) = 0
    rw [mvfderiv_coadjointOrbitMap_one_apply, ← lie_skew, map_neg, hξ, neg_zero]

variable (I G) in
/-- The **geometric dimension** $\dim \Omega_F$ of the coadjoint orbit through $F$, defined as the
rank of the differential of the smooth coadjoint orbit map $g \mapsto \mathrm{Ad}^*_g F$ at the
identity $1 \in G$ (which equals its rank at every point $g \in G$ by
`finrank_range_mfderiv_coadjointOrbitMap`). -/
noncomputable def coadjointOrbitDim (F : Dual ℝ (GroupLieAlgebra I G)) : ℕ :=
  finrank ℝ
    (LinearMap.range (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1).toLinearMap)

/-- Definitional unfolding of `coadjointOrbitDim`. -/
theorem coadjointOrbitDim_def (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G F = finrank ℝ (LinearMap.range
      (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1).toLinearMap) := rfl

/-- The geometric dimension of the coadjoint orbit $\Omega_F$ equals the Kirillov rank
$\mathrm{rank}\, B_F$. -/
theorem coadjointOrbitDim_eq_kirillovRank (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G F = kirillovRank F := by
  rw [coadjointOrbitDim_def, kirillovRank_def]
  let D₁ := (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) 1).toLinearMap
  exact (D₁.quotKerEquivRange.symm.trans <|
    (Submodule.quotEquivOfEq _ _ (ker_mfderiv_coadjointOrbitMap_one F)).trans
      F.kirillovForm.quotKerEquivRange).finrank_eq

/-- Every coadjoint orbit of a smooth finite-dimensional real Lie group has even dimension. -/
theorem even_coadjointOrbitDim (F : Dual ℝ (GroupLieAlgebra I G)) :
    Even (coadjointOrbitDim I G F) := by
  rw [coadjointOrbitDim_eq_kirillovRank]; exact even_kirillovRank F

/-- The coadjoint orbit dimension is bounded above by $\dim \mathrm{Lie}(G)$. -/
theorem coadjointOrbitDim_le_finrank (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G F ≤ finrank ℝ (GroupLieAlgebra I G) := by
  rw [coadjointOrbitDim_eq_kirillovRank]; exact kirillovRank_le_finrank F

@[simp] theorem coadjointOrbitDim_zero :
    coadjointOrbitDim I G (0 : Dual ℝ (GroupLieAlgebra I G)) = 0 := by
  rw [coadjointOrbitDim_eq_kirillovRank, kirillovRank_zero]

/-- Coadjoint orbit dimension is invariant under the coadjoint action of $G$. -/
@[simp] theorem coadjointOrbitDim_coadjointRepresentation_apply (g : G)
    (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G (coadjointRepresentation ℝ I G g F) = coadjointOrbitDim I G F := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [coadjointOrbitDim_eq_kirillovRank, coadjointOrbitDim_eq_kirillovRank]
  have hcomp : (coadjointRepresentation ℝ I G g F).comp
      (tangentAd (I := I) g : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G) = F :=
    coadjointRepresentation_apply_comp_tangentAd (I := I) g F
  have hrank := kirillovRank_comp_lieEquiv (tangentAd (I := I) g)
    (coadjointRepresentation ℝ I G g F)
  rw [hcomp] at hrank; exact hrank.symm

/-- Right-translation diffeomorphism $x \mapsto x g$ on a smooth Lie group. -/
private def mulRightDiffeomorph (g : G) : G ≃ₘ^∞⟮I, I⟯ G where
  toEquiv := Equiv.mulRight g
  contMDiff_toFun := contMDiff_mul_right (I := I) (n := ∞)
  contMDiff_invFun := contMDiff_mul_right (I := I) (n := ∞)

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] in
private theorem finrank_range_mvfderiv_eq_mfderiv (f : G → StrongDual ℝ E) (x : G) :
    finrank ℝ (LinearMap.range (mvfderiv I f x).toLinearMap) =
      finrank ℝ (LinearMap.range (mfderiv I 𝓘(ℝ, StrongDual ℝ E) f x).toLinearMap) := by
  rw [show LinearMap.range (mvfderiv I f x).toLinearMap = (mvfderiv I f x).range from rfl,
    TauCeti.range_mvfderiv]
  exact (Submodule.equivMapOfInjective (NormedSpace.fromTangentSpace (f x)).toLinearMap
    (NormedSpace.fromTangentSpace (f x)).injective _).finrank_eq.symm

/-- The smooth coadjoint orbit map $g \mapsto \mathrm{Ad}^*_g F$ has constant differential rank
equal to `coadjointOrbitDim I G F` at **every** point $g \in G$. -/
theorem finrank_range_mfderiv_coadjointOrbitMap (F : Dual ℝ (GroupLieAlgebra I G)) (g : G) :
    finrank ℝ (LinearMap.range
      (mfderiv I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G F) g).toLinearMap) =
        coadjointOrbitDim I G F := by
  rw [← finrank_range_mvfderiv_eq_mfderiv]
  let Rinv : G ≃ₘ^∞⟮I, I⟯ G := mulRightDiffeomorph (I := I) g⁻¹
  have hRinv_g : Rinv g = 1 := mul_inv_cancel g
  let Fg := coadjointRepresentation ℝ I G g F
  have hfac : coadjointOrbitMap I G F = coadjointOrbitMap I G Fg ∘ Rinv := by
    ext x ξ
    change coadjointOrbitMap I G F x (show E from (ξ : GroupLieAlgebra I G)) =
      coadjointOrbitMap I G Fg (x * g⁻¹) (show E from (ξ : GroupLieAlgebra I G))
    rw [← coadjointOrbitMap_mul, inv_mul_cancel_right]
  have hdiff1 : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E) (coadjointOrbitMap I G Fg) (Rinv g) := by
    rw [hRinv_g]; exact (contMDiff_coadjointOrbitMap I G Fg).mdifferentiableAt (by simp)
  have hdiff2 : MDifferentiableAt I I Rinv g := Rinv.mdifferentiable (by simp) g
  have hcomp_lin : (mvfderiv I (coadjointOrbitMap I G F) g).toLinearMap =
      (mvfderiv I (coadjointOrbitMap I G Fg) (Rinv g)).toLinearMap.comp
        (mfderiv I I Rinv g).toLinearMap :=
    LinearMap.ext fun v ↦ by
      change mvfderiv I (coadjointOrbitMap I G F) g v =
        mvfderiv I (coadjointOrbitMap I G Fg) (Rinv g) (mfderiv I I Rinv g v)
      rw [hfac, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp g hdiff1 hdiff2,
        ContinuousLinearMap.comp_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  have hsurj : Function.Surjective (mfderiv I I Rinv g) := by
    rw [← Rinv.mfderivToContinuousLinearEquiv_coe (by simp) (x := g)]
    exact (Rinv.mfderivToContinuousLinearEquiv (by simp) g).surjective
  rw [hcomp_lin, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    hRinv_g, finrank_range_mvfderiv_eq_mfderiv]
  exact (coadjointOrbitDim_def Fg).symm.trans (coadjointOrbitDim_coadjointRepresentation_apply g F)

section StabilizerSubalgebra
variable [T2Space G]

/-- Under the evaluation-at-$1$ Lie isomorphism identifying left-invariant derivations with
$\mathrm{Lie}(G)$, the kernel of the Kirillov form $B_F$ equals the image of the Lie subalgebra
$\mathrm{Lie}(G_F)$ of the coadjoint stabilizer $G_F$. -/
theorem ker_kirillovForm_eq_map_lieSubalgebraOfSubgroup_stabilizer
    (F : Dual ℝ (GroupLieAlgebra I G)) :
    LinearMap.ker F.kirillovForm =
      ((lieSubalgebraOfSubgroup (I := I) ((coadjointRepresentation ℝ I G).stabilizer F)).map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
    BoundarylessManifold.isInteriorPoint, F.ker_kirillovForm]
  congr 1; ext ξ
  simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom]
  exact ⟨fun h ↦ ⟨e.symm ξ, by rw [e.apply_symm_apply]; exact h, e.apply_symm_apply ξ⟩,
    fun ⟨X, hX, hXξ⟩ ↦ hXξ ▸ hX⟩

/-- The dimension of the Lie subalgebra $\mathrm{Lie}(G_F)$ of the coadjoint stabilizer equals the
dimension of the algebraic coadjoint annihilator $\mathfrak{g}_F$. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
    (F : Dual ℝ (GroupLieAlgebra I G)) :
    finrank ℝ (lieSubalgebraOfSubgroup (I := I) ((coadjointRepresentation ℝ I G).stabilizer F)) =
      finrank ℝ (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation (I := I) (G := G) (ν := F)
    BoundarylessManifold.isInteriorPoint]
  exact ({ toFun := fun X ↦ ⟨e X.1, X.2⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
           invFun := fun Y ↦ ⟨e.symm Y.1, by
             change e (e.symm Y.1) ∈ TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F
             rw [e.apply_symm_apply]; exact Y.2⟩
           left_inv := fun X ↦ Subtype.ext (e.symm_apply_apply X.1)
           right_inv := fun Y ↦ Subtype.ext (e.apply_symm_apply Y.1) } :
    ((TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F).comap e.toLieHom) ≃ₗ[ℝ]
      TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I G) F).finrank_eq

/-- The dimension of the coadjoint orbit $\Omega_F$ equals
$\dim \mathrm{Lie}(G) - \dim \mathrm{Lie}(G_F)$. -/
theorem coadjointOrbitDim_eq_finrank_sub_stabilizer (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G F = finrank ℝ (GroupLieAlgebra I G) -
      finrank ℝ (lieSubalgebraOfSubgroup (I := I)
        ((coadjointRepresentation ℝ I G).stabilizer F)) := by
  rw [coadjointOrbitDim_eq_kirillovRank,
    finrank_lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation,
    kirillovRank_eq_finrank_sub_lieAnnihilator F]

end StabilizerSubalgebra

/-! #### Lie-Group to Lie-Algebra Solvability Bridge -/

private theorem commutator_topologicalClosure_le {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (A : Subgroup Γ) :
    (⁅A.topologicalClosure, A.topologicalClosure⁆ : Subgroup Γ).topologicalClosure ≤
      (⁅A, A⁆ : Subgroup Γ).topologicalClosure := by
  refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
  rw [Subgroup.commutator_le]
  let c : Γ × Γ → Γ := fun p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  have hc : Continuous c :=
    (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv)
  have hsub : (A : Set Γ) ×ˢ (A : Set Γ) ⊆
      c ⁻¹' ((⁅A, A⁆ : Subgroup Γ).topologicalClosure : Set Γ) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a * b * a⁻¹ * b⁻¹ ∈ (⁅A, A⁆ : Subgroup Γ).topologicalClosure
    rw [← commutatorElement_def]
    exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
  have hcl := closure_minimal hsub ((Subgroup.isClosed_topologicalClosure _).preimage hc)
  rw [closure_prod_eq, ← Subgroup.topologicalClosure_coe] at hcl
  intro g₁ hg₁ g₂ hg₂
  simpa only [Set.mem_preimage, SetLike.mem_coe, c, ← commutatorElement_def] using
    hcl (show (g₁, g₂) ∈ (A.topologicalClosure : Set Γ) ×ˢ (A.topologicalClosure : Set Γ) from
      ⟨hg₁, hg₂⟩)

private theorem lie_mem_lieSubalgebraOfSubgroup_topologicalClosure_commutator
    [T2Space G] [IsTopologicalGroup G] {K : Subgroup G} (hK : IsClosed (K : Set G))
    {X Y : LeftInvariantDerivation I G}
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) K)
    (hY : Y ∈ lieSubalgebraOfSubgroup (I := I) K) :
    ⁅X, Y⁆ ∈ lieSubalgebraOfSubgroup (I := I) (⁅K, K⁆ : Subgroup G).topologicalClosure := by
  let K' : Subgroup G := (⁅K, K⁆ : Subgroup G).topologicalClosure
  have hK' : IsClosed (K' : Set G) := Subgroup.isClosed_topologicalClosure _
  have hsub (s : ℝ) :
      Ad (I := I) (lieExp (I := I) (s • X)) Y - Y ∈ lieSubalgebraOfSubgroup (I := I) K' := by
    rw [mem_lieSubalgebraOfSubgroup hK', sub_eq_add_neg]; intro t
    let g : G := lieExp (I := I) (s • X)
    have hg : g ∈ K := lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK hX s
    refine hK'.mem_of_tendsto
      (tendsto_lieExp_smul_mul_lieExp_smul_pow (I := I) (G := G) (Ad (I := I) g Y) (-Y) t) ?_
    filter_upwards with n
    refine K'.pow_mem ?_ n
    have hcomm (u : ℝ) :
        lieExp (I := I) (u • Ad (I := I) g Y) * lieExp (I := I) (u • -Y) =
          ⁅g, lieExp (I := I) (u • Y)⁆ := by
      have huAd : u • Ad (I := I) g Y = Ad (I := I) g (u • Y) :=
        ((Ad (I := I) g).map_smul u Y).symm
      rw [huAd, ← conj_lieExp (I := I) g (u • Y), smul_neg, lieExp_neg, commutatorElement_def]
    rw [hcomm]
    exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hg
      (lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK hY _))
  let S := (lieSubalgebraOfSubgroup (I := I) K').toSubmodule
  set φ : ℝ → LeftInvariantDerivation I G := fun s ↦ Ad (I := I) (lieExp (I := I) (s • X)) Y
  have hφzero : φ 0 = Y := by simp [φ]
  have hderiv : HasDerivAt φ ⁅X, Y⁆ 0 := hasDerivAt_Ad_lieExp_smul_apply_zero X Y
  have hslope : ∀ s : ℝ, slope φ 0 s ∈ S := fun s ↦ by
    rw [slope_def_module, hφzero]; exact S.smul_mem _ (hsub s)
  exact (isClosed_lieSubalgebraOfSubgroup hK').mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hderiv) (Filter.Eventually.of_forall hslope)

/-- Every solvable finite-dimensional smooth real Lie group has a solvable tangent Lie algebra. -/
theorem isSolvable_groupLieAlgebra_of_isSolvable [Group.IsSolvable G] :
    LieAlgebra.IsSolvable (GroupLieAlgebra I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let closedDerived (n : ℕ) : Subgroup G := (Subgroup.derivedSeries G n).topologicalClosure
  have hle (n : ℕ) :
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) n :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)) ≤
        lieSubalgebraOfSubgroup (I := I) (closedDerived n) := by
    induction n with
    | zero =>
      have htop : closedDerived 0 = ⊤ :=
        eq_top_iff.mpr (le_top.trans (Subgroup.le_topologicalClosure _))
      rw [htop, lieSubalgebraOfSubgroup_top]; exact le_top
    | succ n ih =>
      intro Z hZ
      have hspan : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) (n + 1) :
          LieIdeal ℝ (LeftInvariantDerivation I G)).toSubmodule ≤
            (lieSubalgebraOfSubgroup (I := I) (closedDerived (n + 1))).toSubmodule := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
        rintro _ ⟨X, hX, Y, hY, rfl⟩
        have hXY := lie_mem_lieSubalgebraOfSubgroup_topologicalClosure_commutator
          (Subgroup.isClosed_topologicalClosure _) (ih hX) (ih hY)
        have hcl : (⁅closedDerived n, closedDerived n⁆ : Subgroup G).topologicalClosure ≤
            closedDerived (n + 1) := by
          simpa only [closedDerived, Subgroup.derivedSeries_succ] using
            commutator_topologicalClosure_le (Subgroup.derivedSeries G n)
        exact lieSubalgebraOfSubgroup_mono hcl hXY
      exact hspan hZ
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have hcl_bot : closedDerived n = ⊥ := by
    simp only [closedDerived, hn]
    exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl
      (by rw [Subgroup.coe_bot]; exact isClosed_singleton)) bot_le
  have hlie_bot : lieSubalgebraOfSubgroup (I := I) (closedDerived n) = ⊥ := by
    rw [hcl_bot]
    exact lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
      (by rw [Subgroup.coe_bot]; exact isTotallyDisconnected_singleton)
  have hder_bot : LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) n = ⊥ := by
    rw [eq_bot_iff]; intro X hX
    have hX' : X ∈ (⊥ : LieSubalgebra ℝ (LeftInvariantDerivation I G)) := hlie_bot ▸ hle n hX
    rwa [LieSubalgebra.mem_bot] at hX'
  have hsolvD : LieAlgebra.IsSolvable (LeftInvariantDerivation I G) :=
    LieAlgebra.IsSolvable.mk hder_bot
  exact (LieAlgebra.solvable_iff_equiv_solvable
    (leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint)).mp
      hsolvD

end CoadjointOrbitSmooth

end Papers.arxiv_1101_2181
