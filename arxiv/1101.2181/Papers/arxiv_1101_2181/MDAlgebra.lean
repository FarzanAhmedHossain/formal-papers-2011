module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Tran Thi Hieu
   Nghia, "Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals",
   arXiv:1101.2181 (v1), https://arxiv.org/abs/1101.2181. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1101_2181.KirillovOrbit

/-!
# MD-Groups, MD-Algebras, Second Derived Ideal Commutativity, and Decomposability

Formalization of Subsection 1.2 (*MD-groups and MD-algebras*) from Le Anh Vu, Ha Van Hieu, and
Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived
Ideals*, `arXiv:1101.2181v1` (`https://arxiv.org/abs/1101.2181`), together with direct-product
structure, Lie-algebra decomposability, and concrete non-abelian benchmark witnesses, proved under
standard Lean axioms.

## Source correspondence

* `main.tex:75-76` (Definition 1.2.1): `IsMDGroup`, `IsMDnGroup`, `IsMDAlgebra`, `IsMDnAlgebra`,
  `IsMDGroup.isMDAlgebra`, `IsMDnGroup.isMDnAlgebra`.
* `main.tex:79-83` (Proposition 1.2.2): `isLieAbelian_derivedSeries_two_of_isMDAlgebra`,
  `derivedSeries_three_eq_bot_of_isMDAlgebra`.
* `main.tex:89-93` (Proposition 1.2.3): `kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one`,
  `kirillovRank_eq_maxKirillovRank_of_apply_ne_zero`,
  `coadjointOrbitDim_eq_maxKirillovRank_of_mem_derivedSeries_one`.

## Main declarations

* **Maximum Kirillov rank, MD-algebras, and MD-groups (Definition 1.2.1)**:
  * `maxKirillovRank`, `kirillovRank_le_maxKirillovRank`, `maxKirillovRank_le_finrank`,
    `exists_kirillovRank_eq_maxKirillovRank`, `even_maxKirillovRank`, `maxKirillovRank_congr`,
    `maxKirillovRank_eq_zero_iff`.
  * `IsMDAlgebra`, `IsMDnAlgebra`, `IsMDGroup`, `IsMDnGroup`,
    `isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank`,
    `isMDAlgebra_iff_kirillovRank_eq_of_ne_zero`, `isMDAlgebra_of_isLieAbelian`,
    `isMDAlgebra_iff_of_lieEquiv`, `isMDnAlgebra_iff_of_lieEquiv`,
    `IsMDGroup.isMDAlgebra`, `IsMDnGroup.isMDnAlgebra`,
    `isMDGroup_iff_isSolvable_and_isMDAlgebra`.
* **Second derived ideal commutativity and maximal orbit criterion (Propositions 1.2.2–1.2.3)**:
  * `isLieAbelian_derivedSeries_two_of_isMDAlgebra`,
    `derivedSeries_three_eq_bot_of_isMDAlgebra`.
  * `kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one`,
    `kirillovRank_eq_maxKirillovRank_of_apply_ne_zero`,
    `coadjointOrbitDim_eq_maxKirillovRank_of_mem_derivedSeries_one`.
* **Direct-product closure and Lie-algebra decomposability**:
  * `IsMDAlgebra.of_prod_left`, `IsMDAlgebra.of_prod_right`,
    `isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod`,
    `IsMDAlgebra.prod_of_isLieAbelian_right`, `IsMDAlgebra.prod_of_isLieAbelian_left`.
  * `IsDecomposable`, `IsIndecomposable`, `lieEquivProdOfIsCompl`,
    `isDecomposable_of_lieEquiv_prod`, `isDecomposable_iff_exists_lieEquiv_prod`,
    `isDecomposable_iff_of_lieEquiv`, `isDecomposable_of_central_basis_vec`,
    `isIndecomposable_of_isMDAlgebra_center_eq_bot`.
* **Non-abelian benchmark witnesses**:
  * `isMDAlgebra_heisenberg`, `isMDnAlgebra_heisenberg`, `not_isMDAlgebra_heisenberg_prod`.
  * `isMDGroup_engelGroup`, `isMDnGroup_engelGroup`.
-/

public section

open scoped Manifold ContDiff Matrix
open Module (Dual Basis finrank)
open TauCeti.Lie

namespace Papers.arxiv_1101_2181

/-! ### Part 1: Maximum Kirillov Rank, MD-Algebras, and MD-Groups -/

/-- The **maximum Kirillov rank** $\max_{F \in L^*} \mathrm{rank}\, B_F$ of a real Lie algebra $L$
(attained whenever $L$ is finite-dimensional; see `exists_kirillovRank_eq_maxKirillovRank`). -/
noncomputable def maxKirillovRank (L : Type*) [LieRing L] [LieAlgebra ℝ L] : ℕ :=
  sSup (Set.range (kirillovRank (K := ℝ) (L := L)))

/-- Definitional unfolding of `maxKirillovRank`. -/
theorem maxKirillovRank_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    maxKirillovRank L = sSup (Set.range (kirillovRank (K := ℝ) (L := L))) := by rfl

/-- A real Lie algebra $L$ is an **MD-algebra** if it is finite-dimensional, solvable, and there
exists an even constant $k \le \dim L$ such that every functional $F \in L^*$ has Kirillov rank
either $0$ or $k$. -/
def IsMDAlgebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
    ∃ k : ℕ, Even k ∧ k ≤ finrank ℝ L ∧ ∀ F : Dual ℝ L, kirillovRank F = 0 ∨ kirillovRank F = k

/-- A real Lie algebra $L$ is an **$\mathrm{MD}n$-algebra** if $n > 0$, $\dim L = n$, and $L$ is an
MD-algebra. -/
def IsMDnAlgebra (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  0 < n ∧ finrank ℝ L = n ∧ IsMDAlgebra L

/-- Definitional unfolding of `IsMDAlgebra`. -/
theorem isMDAlgebra_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDAlgebra L ↔ FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
      ∃ k : ℕ, Even k ∧ k ≤ finrank ℝ L ∧
        ∀ F : Dual ℝ L, kirillovRank F = 0 ∨ kirillovRank F = k := by exact Iff.rfl

/-- Definitional unfolding of `IsMDnAlgebra`. -/
theorem isMDnAlgebra_def (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsMDnAlgebra n L ↔ 0 < n ∧ finrank ℝ L = n ∧ IsMDAlgebra L := by exact Iff.rfl

section MaxKirillovRankAndMDAPI
variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']

/-- On a finite-dimensional real Lie algebra, every functional's Kirillov rank is bounded above by
`maxKirillovRank L`. -/
theorem kirillovRank_le_maxKirillovRank [FiniteDimensional ℝ L] (F : Dual ℝ L) :
    kirillovRank F ≤ maxKirillovRank L :=
  le_csSup ⟨finrank ℝ L, by rintro _ ⟨G, rfl⟩; exact kirillovRank_le_finrank G⟩ ⟨F, rfl⟩

/-- On a finite-dimensional real Lie algebra, `maxKirillovRank L` is bounded above by $\dim L$. -/
theorem maxKirillovRank_le_finrank [FiniteDimensional ℝ L] :
    maxKirillovRank L ≤ finrank ℝ L :=
  csSup_le ⟨0, ⟨0, kirillovRank_zero⟩⟩ fun _ ⟨F, hF⟩ ↦ hF ▸ kirillovRank_le_finrank F

variable (L) in
/-- On a finite-dimensional real Lie algebra, `maxKirillovRank L` is attained by some functional
$F \in L^*$. -/
theorem exists_kirillovRank_eq_maxKirillovRank [FiniteDimensional ℝ L] :
    ∃ F : Dual ℝ L, kirillovRank F = maxKirillovRank L := by
  have hne : (Set.range (kirillovRank (K := ℝ) (L := L))).Nonempty :=
    ⟨0, ⟨0, kirillovRank_zero⟩⟩
  have hbdd : BddAbove (Set.range (kirillovRank (K := ℝ) (L := L))) :=
    ⟨finrank ℝ L, by rintro _ ⟨G, rfl⟩; exact kirillovRank_le_finrank G⟩
  exact Nat.sSup_mem hne hbdd

/-- On a finite-dimensional real Lie algebra, `maxKirillovRank L` is even. -/
theorem even_maxKirillovRank [FiniteDimensional ℝ L] : Even (maxKirillovRank L) := by
  obtain ⟨F, hF⟩ := exists_kirillovRank_eq_maxKirillovRank L; exact hF ▸ even_kirillovRank F

/-- `maxKirillovRank` is invariant under Lie algebra isomorphism. -/
theorem maxKirillovRank_congr (e : L ≃ₗ⁅ℝ⁆ L') : maxKirillovRank L = maxKirillovRank L' := by
  rw [maxKirillovRank_def, maxKirillovRank_def]; congr 1; ext r; simp only [Set.mem_range]
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨F.comp (e.symm : L' →ₗ[ℝ] L),
      (kirillovRank_comp_lieEquiv e.symm F).trans hF⟩,
    fun ⟨F', hF'⟩ ↦ ⟨F'.comp (e : L →ₗ[ℝ] L'), (kirillovRank_comp_lieEquiv e F').trans hF'⟩⟩

private theorem exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {z : V} (hz : z ≠ 0) : ∃ f : Dual ℝ V, f z = 1 := by
  let b := Module.finBasis ℝ V
  have hex : ∃ i, b.repr z i ≠ 0 := by
    by_contra h; push Not at h
    exact hz ((b.sum_repr z).symm.trans (Finset.sum_eq_zero fun i _ ↦ by simp [h i]))
  obtain ⟨i, hi⟩ := hex
  exact ⟨(b.repr z i)⁻¹ • b.coord i, by
    rw [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hi]⟩

private theorem exists_dual_eq_zero_on_of_not_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {x₀ : V} (hx₀ : x₀ ∉ S) :
    ∃ f : Dual ℝ V, (∀ y ∈ S, f y = 0) ∧ f x₀ ≠ 0 := by
  have hq : S.mkQ x₀ ≠ 0 := fun h0 ↦ hx₀ ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨g, hg⟩ := exists_dual_apply_eq_one hq
  refine ⟨g.comp S.mkQ, fun y hy ↦ ?_, ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hy,
      map_zero]
  · rw [LinearMap.comp_apply, hg]; exact one_ne_zero

/-- On a finite-dimensional real Lie algebra, `maxKirillovRank L = 0` if and only if $L$ is
abelian. -/
@[simp] theorem maxKirillovRank_eq_zero_iff [FiniteDimensional ℝ L] :
    maxKirillovRank L = 0 ↔ IsLieAbelian L := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ?_⟩
  · by_contra hne
    obtain ⟨F, hF⟩ := exists_dual_apply_eq_one hne
    have h2 : 2 ≤ kirillovRank F :=
      two_le_kirillovRank_of_apply_lie_ne_zero (hF.symm ▸ one_ne_zero)
    have hle := kirillovRank_le_maxKirillovRank F; omega
  · obtain ⟨F, hF⟩ := exists_kirillovRank_eq_maxKirillovRank L
    rw [← hF, kirillovRank_eq_zero_of_isLieAbelian]

/-- Every MD-algebra is finite-dimensional over $\mathbb{R}$. -/
theorem IsMDAlgebra.finiteDimensional (h : IsMDAlgebra L) : FiniteDimensional ℝ L := h.1
/-- Every MD-algebra is solvable. -/
theorem IsMDAlgebra.isSolvable (h : IsMDAlgebra L) : LieAlgebra.IsSolvable L := h.2.1
/-- Every $\mathrm{MD}n$-algebra has positive dimension $n > 0$. -/
theorem IsMDnAlgebra.pos {n : ℕ} (h : IsMDnAlgebra n L) : 0 < n := h.1
/-- Every $\mathrm{MD}n$-algebra has dimension $n$. -/
theorem IsMDnAlgebra.finrank_eq {n : ℕ} (h : IsMDnAlgebra n L) : finrank ℝ L = n := h.2.1
/-- Every $\mathrm{MD}n$-algebra is an MD-algebra. -/
theorem IsMDnAlgebra.isMDAlgebra {n : ℕ} (h : IsMDnAlgebra n L) : IsMDAlgebra L := h.2.2
/-- Every $\mathrm{MD}n$-algebra is finite-dimensional over $\mathbb{R}$. -/
theorem IsMDnAlgebra.finiteDimensional {n : ℕ} (h : IsMDnAlgebra n L) :
    FiniteDimensional ℝ L := h.isMDAlgebra.finiteDimensional
/-- Every $\mathrm{MD}n$-algebra is solvable. -/
theorem IsMDnAlgebra.isSolvable {n : ℕ} (h : IsMDnAlgebra n L) :
    LieAlgebra.IsSolvable L := h.isMDAlgebra.isSolvable

variable (L) in
/-- Characterization of MD-algebras via `maxKirillovRank`: $L$ is an MD-algebra if and only if $L$
is finite-dimensional, solvable, and every functional has Kirillov rank $0$ or
`maxKirillovRank L`. -/
theorem isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank :
    IsMDAlgebra L ↔ FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
      ∀ F : Dual ℝ L, kirillovRank F = 0 ∨ kirillovRank F = maxKirillovRank L := by
  refine ⟨fun ⟨hfd, hsolv, k, _, _, hk⟩ ↦ ⟨hfd, hsolv, fun F ↦ ?_⟩,
    fun ⟨hfd, hsolv, h⟩ ↦ ⟨hfd, hsolv, maxKirillovRank L, even_maxKirillovRank,
      maxKirillovRank_le_finrank, h⟩⟩
  rcases hk F with hF0 | hFk
  · exact Or.inl hF0
  · rcases eq_or_ne (kirillovRank F) 0 with h0 | hne
    · exact Or.inl h0
    · right
      obtain ⟨F₀, hF₀⟩ := exists_kirillovRank_eq_maxKirillovRank L
      have hle1 : kirillovRank F ≤ kirillovRank F₀ := hF₀ ▸ kirillovRank_le_maxKirillovRank F
      rcases hk F₀ with hF₀0 | hF₀k <;> omega

variable (L) in
/-- Characterization of MD-algebras via constancy of nonzero Kirillov ranks: $L$ is an MD-algebra
if and only if $L$ is finite-dimensional, solvable, and any two functionals of nonzero Kirillov
rank have equal Kirillov rank. -/
theorem isMDAlgebra_iff_kirillovRank_eq_of_ne_zero :
    IsMDAlgebra L ↔ FiniteDimensional ℝ L ∧ LieAlgebra.IsSolvable L ∧
      ∀ F₁ F₂ : Dual ℝ L, kirillovRank F₁ ≠ 0 → kirillovRank F₂ ≠ 0 →
        kirillovRank F₁ = kirillovRank F₂ := by
  rw [isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank]
  refine ⟨fun ⟨hfd, hsolv, h⟩ ↦ ⟨hfd, hsolv, fun F₁ F₂ h₁ h₂ ↦
      ((h F₁).resolve_left h₁).trans ((h F₂).resolve_left h₂).symm⟩,
    fun ⟨hfd, hsolv, huniq⟩ ↦ ⟨hfd, hsolv, fun F ↦ ?_⟩⟩
  rcases eq_or_ne (kirillovRank F) 0 with h0 | hne
  · exact Or.inl h0
  · right
    obtain ⟨F₀, hF₀⟩ := exists_kirillovRank_eq_maxKirillovRank L
    have hF₀_ne : kirillovRank F₀ ≠ 0 := by
      have := hF₀ ▸ kirillovRank_le_maxKirillovRank F; omega
    exact (huniq F F₀ hne hF₀_ne).trans hF₀

/-- Every finite-dimensional abelian real Lie algebra is an MD-algebra (with $k = 0$). -/
theorem isMDAlgebra_of_isLieAbelian [FiniteDimensional ℝ L] [IsLieAbelian L] :
    IsMDAlgebra L := by
  have hbot : LieAlgebra.derivedSeries ℝ L 1 = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hz' : z ∈ (⊥ : Submodule ℝ L) := by
      have hspan : (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) = ⊥ := by
        rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_eq_bot]
        rintro _ ⟨x, y, rfl⟩; exact trivial_lie_zero L L x y
      exact hspan ▸ hz
    rw [(Submodule.mem_bot ℝ).mp hz']; exact zero_mem _
  exact ⟨inferInstance, LieAlgebra.IsSolvable.mk hbot, 0, Even.zero, Nat.zero_le _,
    fun F ↦ Or.inl (kirillovRank_eq_zero_of_isLieAbelian F)⟩

private theorem IsMDAlgebra.of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') (hL : IsMDAlgebra L) :
    IsMDAlgebra L' := by
  obtain ⟨hfd, hsolv, h⟩ :=
    (isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank L).mp hL
  have hfd' : FiniteDimensional ℝ L' := Module.Finite.equiv e.toLinearEquiv
  have hsolv' : LieAlgebra.IsSolvable L' := (LieAlgebra.solvable_iff_equiv_solvable e).mp hsolv
  refine (isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank L').mpr
    ⟨hfd', hsolv', fun F' ↦ ?_⟩
  rw [← maxKirillovRank_congr e, ← kirillovRank_comp_lieEquiv e F']; exact h _

/-- Being an MD-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDAlgebra_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') : IsMDAlgebra L ↔ IsMDAlgebra L' :=
  ⟨fun h ↦ h.of_lieEquiv e, fun h ↦ h.of_lieEquiv e.symm⟩

/-- Being an $\mathrm{MD}n$-algebra is invariant under Lie algebra isomorphism. -/
theorem isMDnAlgebra_iff_of_lieEquiv {n : ℕ} (e : L ≃ₗ⁅ℝ⁆ L') :
    IsMDnAlgebra n L ↔ IsMDnAlgebra n L' := by
  rw [isMDnAlgebra_def, isMDnAlgebra_def, e.toLinearEquiv.finrank_eq,
    isMDAlgebra_iff_of_lieEquiv e]

end MaxKirillovRankAndMDAPI

section MDGroupDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth real Lie group $G$ is an **MD-group** if its model space is finite-dimensional, $G$ is
solvable as a group, and every coadjoint orbit $\Omega_F$ has geometric dimension either $0$ or a
fixed even constant $k \le \dim \mathrm{Lie}(G)$. -/
def IsMDGroup (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  ∃ hE : FiniteDimensional ℝ E,
    let _ := hE
    Group.IsSolvable G ∧ ∃ k : ℕ, Even k ∧ k ≤ finrank ℝ (GroupLieAlgebra I G) ∧
      ∀ F : Dual ℝ (GroupLieAlgebra I G), coadjointOrbitDim I G F = 0 ∨ coadjointOrbitDim I G F = k

/-- A smooth real Lie group $G$ is an **$\mathrm{MD}n$-group** if $n > 0$,
$\dim \mathrm{Lie}(G) = n$, and $G$ is an MD-group. -/
def IsMDnGroup (n : ℕ) (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  0 < n ∧ finrank ℝ (GroupLieAlgebra I G) = n ∧ IsMDGroup I G

end MDGroupDefs

section MDGroupAPI
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Definitional unfolding of `IsMDGroup`. -/
theorem isMDGroup_def :
    IsMDGroup I G ↔ ∃ hE : FiniteDimensional ℝ E,
      let _ := hE
      Group.IsSolvable G ∧ ∃ k : ℕ, Even k ∧ k ≤ finrank ℝ (GroupLieAlgebra I G) ∧
        ∀ F : Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitDim I G F = 0 ∨ coadjointOrbitDim I G F = k := by exact Iff.rfl

/-- Definitional unfolding of `IsMDnGroup`. -/
theorem isMDnGroup_def (n : ℕ) :
    IsMDnGroup n I G ↔ 0 < n ∧ finrank ℝ (GroupLieAlgebra I G) = n ∧ IsMDGroup I G := by
  exact Iff.rfl

/-- Every MD-group has a finite-dimensional model space. -/
theorem IsMDGroup.finiteDimensional (h : IsMDGroup I G) : FiniteDimensional ℝ E := h.1
/-- Every MD-group is solvable. -/
theorem IsMDGroup.isSolvable (h : IsMDGroup I G) : Group.IsSolvable G := h.2.1

section MDGroupFiniteDim
variable [FiniteDimensional ℝ E]

@[simp, grind =] theorem isMDGroup_iff :
    IsMDGroup I G ↔ Group.IsSolvable G ∧ ∃ k : ℕ, Even k ∧ k ≤ finrank ℝ (GroupLieAlgebra I G) ∧
      ∀ F : Dual ℝ (GroupLieAlgebra I G),
        coadjointOrbitDim I G F = 0 ∨ coadjointOrbitDim I G F = k :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

/-- The tangent Lie algebra $\mathrm{Lie}(G)$ of any MD-group $G$ is an MD-algebra. -/
theorem IsMDGroup.isMDAlgebra (h : IsMDGroup I G) :
    IsMDAlgebra (GroupLieAlgebra I G) := by
  obtain ⟨_, _, k, hk_even, hk_le, hk⟩ := h
  refine ⟨inferInstance, isSolvable_groupLieAlgebra_of_isSolvable, k, hk_even, hk_le, fun F ↦ ?_⟩
  simpa only [coadjointOrbitDim_eq_kirillovRank] using hk F

/-- The tangent Lie algebra $\mathrm{Lie}(G)$ of any $\mathrm{MD}n$-group $G$ is an
$\mathrm{MD}n$-algebra. -/
theorem IsMDnGroup.isMDnAlgebra {n : ℕ} (h : IsMDnGroup n I G) :
    IsMDnAlgebra n (GroupLieAlgebra I G) := ⟨h.1, h.2.1, h.2.2.isMDAlgebra⟩

/-- A smooth finite-dimensional real Lie group $G$ is an MD-group if and only if $G$ is solvable as
a group and its tangent Lie algebra $\mathrm{Lie}(G)$ is an MD-algebra. -/
theorem isMDGroup_iff_isSolvable_and_isMDAlgebra :
    IsMDGroup I G ↔ Group.IsSolvable G ∧ IsMDAlgebra (GroupLieAlgebra I G) := by
  refine ⟨fun h ↦ ⟨h.isSolvable, h.isMDAlgebra⟩, fun ⟨hsolv, hL⟩ ↦ ?_⟩
  obtain ⟨_, _, k, hk_even, hk_le, hk⟩ := hL
  refine ⟨inferInstance, hsolv, k, hk_even, hk_le, fun F ↦ ?_⟩
  simpa only [coadjointOrbitDim_eq_kirillovRank] using hk F

end MDGroupFiniteDim
end MDGroupAPI

/-! ### Part 2: Commutativity of the Second Derived Ideal and Maximal Orbit Criterion -/

section DerivedTwoAndMaxCriterion
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem exists_compl_basis_kirillov_det_ne_zero [FiniteDimensional ℝ L]
    (F₁ : Dual ℝ L) {k : ℕ} (hF₁_rank : kirillovRank F₁ = k) :
    ∃ bW : Fin k → L, (Matrix.of fun i j : Fin k ↦ F₁ ⁅bW i, bW j⁆).det ≠ 0 := by
  let K₁ : Submodule ℝ L := LinearMap.ker F₁.kirillovForm
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K₁
  have hW : IsCompl W K₁ := hKW.symm
  have hdimW : finrank ℝ W = k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W K₁
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    dsimp only [K₁] at hsup
    have hq := kirillovRank_eq_finrank_sub_functionalIndex F₁
    have hle := LieAlgebra.functionalIndex_le_finrank F₁
    rw [LieAlgebra.functionalIndex_def] at hq hle; omega
  let bW : Basis (Fin k) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hdimW)
  let φ : W →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun w i := F₁ ⁅(bW i : L), (w : L)⁆
      map_add' x y := by ext i; simp [lie_add]
      map_smul' c x := by ext i; simp [lie_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hw_ker_W : ∀ y ∈ W, F₁.kirillovForm (w : L) y = 0 := fun y hy ↦ by
      have hy_eq : y = ∑ i, bW.repr ⟨y, hy⟩ i • (bW i : L) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (bW.sum_repr ⟨y, hy⟩).symm
      rw [hy_eq, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hwi : F₁ ⁅(bW i : L), (w : L)⁆ = 0 := congrFun (LinearMap.mem_ker.mp hw) i
      rw [map_smul, Dual.kirillovForm_apply, ← lie_skew, map_neg, hwi, neg_zero, smul_zero]
    have hw_ker_K₁ : ∀ y ∈ K₁, F₁.kirillovForm (w : L) y = 0 := fun y hy ↦ by
      rw [Dual.kirillovForm_swap, LinearMap.mem_ker.mp hy, LinearMap.zero_apply, neg_zero]
    have hw_in_K₁ : (w : L) ∈ K₁ := by
      rw [LinearMap.mem_ker]; ext z
      have hz : z ∈ W ⊔ K₁ := by rw [hW.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, hw_ker_W y₁ hy₁, hw_ker_K₁ y₂ hy₂, add_zero, LinearMap.zero_apply]
    have hw_bot : (w : L) ∈ (⊥ : Submodule ℝ L) := by
      rw [← hW.inf_eq_bot]; exact ⟨w.2, hw_in_K₁⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp hw_bot)
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdimW, Module.finrank_pi, Fintype.card_fin])).mp hφ_inj⟩
  let eφ : W ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective φ hφ_bij
  let M₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j : Fin k ↦ F₁ ⁅(bW i : L), (bW j : L)⁆
  have hM₀_eq : M₀ = LinearMap.toMatrix bW (Pi.basisFun ℝ (Fin k)) eφ.toLinearMap := by
    ext i j; simp [M₀, eφ, φ, LinearMap.toMatrix_apply]
  let N₀ := LinearMap.toMatrix (Pi.basisFun ℝ (Fin k)) bW eφ.symm.toLinearMap
  have hMN : M₀ * N₀ = 1 := by
    rw [hM₀_eq, ← LinearMap.toMatrix_comp,
      show eφ.toLinearMap.comp eφ.symm.toLinearMap = LinearMap.id from
        LinearMap.ext eφ.apply_symm_apply, LinearMap.toMatrix_id]
  have hdet1 : M₀.det * N₀.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  exact ⟨fun i ↦ (bW i : L), left_ne_zero_of_mul_eq_one hdet1⟩

/-- **Commutativity of the second derived ideal of an MD-algebra**: if $L$ is an MD-algebra, then
its second derived ideal $L^2 = [[L, L], [L, L]]$ is abelian. -/
theorem isLieAbelian_derivedSeries_two_of_isMDAlgebra (hL : IsMDAlgebra L) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2) := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  change ⁅u, v⁆ = 0; by_contra huv
  have := hL.finiteDimensional; have := hL.isSolvable
  obtain ⟨k, _, _, hk⟩ := hL.2.2
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG2_ne_bot : G2 ≠ ⊥ := fun hbot ↦ huv <| by
    have hu0 : u ∈ (⊥ : LieIdeal ℝ L).toSubmodule := hbot ▸ hu
    rw [(Submodule.mem_bot ℝ).mp hu0, zero_lie]
  have hex_x₀ : ∃ x₀ ∈ G1, x₀ ∉ G2 := by
    by_contra hnot; push Not at hnot
    have hG12 : G2 = G1 := le_antisymm (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1) hnot
    have hconst (m : ℕ) : LieAlgebra.derivedSeries ℝ L (1 + m) = G1 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.add_succ, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        change ⁅LieAlgebra.derivedSeries ℝ L (1 + m), LieAlgebra.derivedSeries ℝ L (1 + m)⁆ = G1
        rw [ih]; exact hG12
    obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L)
    have hle : G1 ≤ LieAlgebra.derivedSeries ℝ L n :=
      hconst n ▸ LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_add_left n 1)
    exact hG2_ne_bot (le_bot_iff.mp (hG12.le.trans (hle.trans hn.le)))
  obtain ⟨x₀, hx₀G1, hx₀G2⟩ := hex_x₀
  obtain ⟨F₁, hF₁_zero, hF₁_ne⟩ := exists_dual_eq_zero_on_of_not_mem G2.toSubmodule hx₀G2
  have hF₁_pos : 0 < kirillovRank F₁ :=
    kirillovRank_pos_iff_exists_mem_derivedSeries_one.mpr ⟨x₀, hx₀G1, hF₁_ne⟩
  have hF₁_rank : kirillovRank F₁ = k := (hk F₁).resolve_left hF₁_pos.ne'
  have hF₁_G2_left {z : L} (hz : z ∈ G2) (w : L) : F₁ ⁅z, w⁆ = 0 := by
    rw [← lie_skew, map_neg, neg_eq_zero]; exact hF₁_zero ⁅w, z⁆ (G2.lie_mem hz)
  have hF₁_G2_right (w : L) {z : L} (hz : z ∈ G2) : F₁ ⁅w, z⁆ = 0 :=
    hF₁_zero ⁅w, z⁆ (G2.lie_mem hz)
  obtain ⟨bW, hM₀_det⟩ := exists_compl_basis_kirillov_det_ne_zero F₁ hF₁_rank
  obtain ⟨F₀, hF₀⟩ := exists_dual_apply_eq_one huv
  let uv : Fin 2 → L := ![u, v]
  let wVec : Fin k ⊕ Fin 2 → L := Sum.elim bW uv
  let A (t : ℝ) : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℝ :=
    Matrix.of fun p q ↦ (F₁ + t • F₀) ⁅wVec p, wVec q⁆
  let B (t : ℝ) : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun i j : Fin k ↦ (F₁ + t • F₀) ⁅bW i, bW j⁆)
      (Matrix.of fun i r ↦ (F₁ + t • F₀) ⁅bW i, uv r⁆)
      (Matrix.of fun r j ↦ F₀ ⁅uv r, bW j⁆)
      (Matrix.of fun r s ↦ F₀ ⁅uv r, uv s⁆)
  have hA_det (t : ℝ) : (A t).det = t * (t * (B t).det) := by
    let B₁ := (B t).updateRow (Sum.inr 0) (t • B t (Sum.inr 0))
    let B₂ := B₁.updateRow (Sum.inr 1) (t • B₁ (Sum.inr 1))
    have hAB₂ : A t = B₂ := by
      ext p q
      rcases p with i | r
      · rcases q with j | s <;> simp [A, B, B₁, B₂, wVec, Matrix.updateRow_ne]
      · fin_cases r
        · have hinr01 : (Sum.inr (0 : Fin 2) : Fin k ⊕ Fin 2) ≠ Sum.inr 1 :=
            Sum.inr_injective.ne (by decide)
          rcases q with j | s <;>
            simp [A, B, B₁, B₂, wVec, uv, hinr01, Matrix.updateRow_ne, Matrix.updateRow_self,
              hF₁_G2_left hu]
        · have hinr10 : (Sum.inr (1 : Fin 2) : Fin k ⊕ Fin 2) ≠ Sum.inr 0 :=
            Sum.inr_injective.ne (by decide)
          rcases q with j | s <;>
            simp [A, B, B₁, B₂, wVec, uv, hinr10, Matrix.updateRow_ne, Matrix.updateRow_self,
              hF₁_G2_left hv]
    rw [hAB₂]; dsimp only [B₂]; rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    dsimp only [B₁]; rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hB0_det : (B 0).det ≠ 0 := by
    have h12 : (Matrix.of fun (i : Fin k) (r : Fin 2) ↦
        (F₁ + (0 : ℝ) • F₀) ⁅bW i, uv r⁆) = 0 := by
      ext i r; fin_cases r <;> simp [uv, hF₁_G2_right _ hu, hF₁_G2_right _ hv]
    have h11 : (Matrix.of fun i j : Fin k ↦ (F₁ + (0 : ℝ) • F₀) ⁅bW i, bW j⁆) =
        Matrix.of fun i j : Fin k ↦ F₁ ⁅bW i, bW j⁆ := by ext i j; simp
    have h22_det : (Matrix.of fun r s : Fin 2 ↦ F₀ ⁅uv r, uv s⁆).det = 1 := by
      rw [Matrix.det_fin_two]
      have hvu : F₀ ⁅v, u⁆ = -1 := by rw [← lie_skew, map_neg, hF₀]
      simp [uv, hF₀, hvu]
    dsimp only [B]; rw [h12, h11, Matrix.det_fromBlocks_zero₁₂, h22_det, mul_one]; exact hM₀_det
  have hcont : Continuous (fun t : ℝ ↦ (B t).det) := by
    refine Continuous.matrix_det (continuous_pi fun p ↦ continuous_pi fun q ↦ ?_)
    rcases p with i | r <;> rcases q with j | s
    · simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [B, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [B, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; exact continuous_const
    · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]; exact continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hcont) 0 hB0_det
  let t₀ : ℝ := ε / 2
  have ht₀_ne : t₀ ≠ 0 := by positivity
  have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have hAt₀ : (A t₀).det ≠ 0 := by
    rw [hA_det]; exact mul_ne_zero ht₀_ne (mul_ne_zero ht₀_ne (hball ht₀_mem))
  have hcard := card_le_kirillovRank_of_det_ne_zero (F₁ + t₀ • F₀) wVec hAt₀
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  rcases hk (F₁ + t₀ • F₀) with hr0 | hrk <;> omega

/-- The third derived ideal $L^3$ of any MD-algebra $L$ is trivial ($\bot$), so every MD-algebra
has derived length at most $3$. -/
theorem derivedSeries_three_eq_bot_of_isMDAlgebra (hL : IsMDAlgebra L) :
    LieAlgebra.derivedSeries ℝ L 3 = ⊥ :=
  have : IsLieAbelian (LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤) :=
    isLieAbelian_derivedSeries_two_of_isMDAlgebra hL
  (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ L) 2).mp this

/-- **Maximal Kirillov rank criterion for MD-algebras**: if $L$ is an MD-algebra and $F \in L^*$
does not vanish identically on $L^1 = [L, L]$, then $F$ attains the maximum Kirillov rank on $L$,
has strictly positive Kirillov rank, and dominates the Kirillov rank of every $F' \in L^*$. -/
theorem kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one (hL : IsMDAlgebra L)
    {F : Dual ℝ L} (hF : ∃ u ∈ LieAlgebra.derivedSeries ℝ L 1, F u ≠ 0) :
    kirillovRank F = maxKirillovRank L ∧ 0 < kirillovRank F ∧
      ∀ F' : Dual ℝ L, kirillovRank F' ≤ kirillovRank F := by
  have := hL.finiteDimensional
  have hpos : 0 < kirillovRank F := kirillovRank_pos_iff_exists_mem_derivedSeries_one.mpr hF
  have hmax : kirillovRank F = maxKirillovRank L :=
    (((isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank L).mp hL).2.2 F)
      |>.resolve_left hpos.ne'
  exact ⟨hmax, hpos, fun F' ↦ hmax ▸ kirillovRank_le_maxKirillovRank F'⟩

/-- Convenience projection of `kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one` for a
single witness $u \in L^1$ with $F(u) \neq 0$. -/
theorem kirillovRank_eq_maxKirillovRank_of_apply_ne_zero (hL : IsMDAlgebra L)
    {F : Dual ℝ L} {u : L} (hu : u ∈ LieAlgebra.derivedSeries ℝ L 1) (hFu : F u ≠ 0) :
    kirillovRank F = maxKirillovRank L :=
  (kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one hL ⟨u, hu, hFu⟩).1

end DerivedTwoAndMaxCriterion

section MDGroupMaxCriterion
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Maximal K-orbit dimension criterion for MD-groups**: if $G$ is an MD-group and
$F \in \mathrm{Lie}(G)^*$ does not vanish identically on $[\mathrm{Lie}(G), \mathrm{Lie}(G)]$, then
the coadjoint orbit $\Omega_F$ has maximal dimension among all coadjoint orbits of $G$ and its
dimension is strictly positive. -/
theorem coadjointOrbitDim_eq_maxKirillovRank_of_mem_derivedSeries_one (hG : IsMDGroup I G)
    {F : Dual ℝ (GroupLieAlgebra I G)}
    (hF : ∃ u ∈ LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1, F u ≠ 0) :
    coadjointOrbitDim I G F = maxKirillovRank (GroupLieAlgebra I G) ∧
      0 < coadjointOrbitDim I G F ∧
        ∀ F' : Dual ℝ (GroupLieAlgebra I G),
          coadjointOrbitDim I G F' ≤ coadjointOrbitDim I G F := by
  obtain ⟨hmax, hpos, hle⟩ :=
    kirillovRank_eq_maxKirillovRank_of_mem_derivedSeries_one hG.isMDAlgebra hF
  refine ⟨?_, ?_, fun F' ↦ ?_⟩
  · rwa [coadjointOrbitDim_eq_kirillovRank]
  · rwa [coadjointOrbitDim_eq_kirillovRank]
  · rw [coadjointOrbitDim_eq_kirillovRank, coadjointOrbitDim_eq_kirillovRank]; exact hle F'

end MDGroupMaxCriterion

/-! ### Part 3: Direct-Product Closure and Lie-Algebra Decomposability -/

section Products
variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

private theorem isSolvable_prod [LieAlgebra.IsSolvable L₁] [LieAlgebra.IsSolvable L₂] :
    LieAlgebra.IsSolvable (L₁ × L₂) := by
  obtain ⟨k₁, hk₁⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L₁)
  obtain ⟨k₂, hk₂⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := L₂)
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := max k₁ k₂) ?_
  rw [eq_bot_iff]; intro p hp
  have hp₁ : p.1 ∈ LieAlgebra.derivedSeries ℝ L₁ (max k₁ k₂) :=
    LieIdeal.derivedSeries_map_le (f := LieHom.fst ℝ L₁ L₂) (max k₁ k₂) (LieIdeal.mem_map hp)
  have hp₂ : p.2 ∈ LieAlgebra.derivedSeries ℝ L₂ (max k₁ k₂) :=
    LieIdeal.derivedSeries_map_le (f := LieHom.snd ℝ L₁ L₂) (max k₁ k₂) (LieIdeal.mem_map hp)
  have h₁0 : p.1 ∈ (⊥ : LieIdeal ℝ L₁).toSubmodule :=
    hk₁ ▸ LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (le_max_left k₁ k₂) hp₁
  have h₂0 : p.2 ∈ (⊥ : LieIdeal ℝ L₂).toSubmodule :=
    hk₂ ▸ LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (le_max_right k₁ k₂) hp₂
  have hp0 : p = 0 := Prod.ext ((Submodule.mem_bot ℝ).mp h₁0) ((Submodule.mem_bot ℝ).mp h₂0)
  rw [hp0]; exact zero_mem _

/-- If a direct product $L_1 \times L_2$ of real Lie algebras is an MD-algebra, then its left
factor $L_1$ is an MD-algebra. -/
theorem IsMDAlgebra.of_prod_left (h : IsMDAlgebra (L₁ × L₂)) : IsMDAlgebra L₁ := by
  obtain ⟨hfd, hsolv, huniq⟩ := (isMDAlgebra_iff_kirillovRank_eq_of_ne_zero (L₁ × L₂)).mp h
  have hfd₁ : FiniteDimensional ℝ L₁ :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ L₁ L₂) LinearMap.inl_injective
  have hfd₂ : FiniteDimensional ℝ L₂ :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ L₁ L₂) LinearMap.inr_injective
  have hsolv₁ : LieAlgebra.IsSolvable L₁ :=
    (LieHom.inl_injective (R := ℝ) (L₁ := L₁) (L₂ := L₂)).lieAlgebra_isSolvable
  refine (isMDAlgebra_iff_kirillovRank_eq_of_ne_zero L₁).mpr ⟨hfd₁, hsolv₁, fun F G hF hG ↦ ?_⟩
  have hF' : kirillovRank (F.coprod (0 : Dual ℝ L₂)) = kirillovRank F := by
    rw [kirillovRank_coprod F (0 : Dual ℝ L₂), kirillovRank_zero, add_zero]
  have hG' : kirillovRank (G.coprod (0 : Dual ℝ L₂)) = kirillovRank G := by
    rw [kirillovRank_coprod G (0 : Dual ℝ L₂), kirillovRank_zero, add_zero]
  rw [← hF', ← hG']
  exact huniq _ _ (hF'.symm ▸ hF) (hG'.symm ▸ hG)

/-- If a direct product $L_1 \times L_2$ of real Lie algebras is an MD-algebra, then its right
factor $L_2$ is an MD-algebra. -/
theorem IsMDAlgebra.of_prod_right (h : IsMDAlgebra (L₁ × L₂)) : IsMDAlgebra L₂ :=
  ((isMDAlgebra_iff_of_lieEquiv (LieEquiv.prodComm ℝ L₁ L₂)).mp h).of_prod_left

/-- If a direct product $L_1 \times L_2$ of real Lie algebras is an MD-algebra, then at least one
of the two factors $L_1, L_2$ is abelian. -/
theorem isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod (h : IsMDAlgebra (L₁ × L₂)) :
    IsLieAbelian L₁ ∨ IsLieAbelian L₂ := by
  have := h.of_prod_left.finiteDimensional; have := h.of_prod_right.finiteDimensional
  by_contra hnot; push Not at hnot; obtain ⟨hna₁, hna₂⟩ := hnot
  have hm₁ : maxKirillovRank L₁ ≠ 0 := mt maxKirillovRank_eq_zero_iff.mp hna₁
  have hm₂ : maxKirillovRank L₂ ≠ 0 := mt maxKirillovRank_eq_zero_iff.mp hna₂
  obtain ⟨F₁, hF₁⟩ := exists_kirillovRank_eq_maxKirillovRank L₁
  obtain ⟨F₂, hF₂⟩ := exists_kirillovRank_eq_maxKirillovRank L₂
  have h₁ : kirillovRank (F₁.coprod (0 : Dual ℝ L₂)) = kirillovRank F₁ := by
    rw [kirillovRank_coprod F₁ (0 : Dual ℝ L₂), kirillovRank_zero, add_zero]
  have h₁₂ : kirillovRank (F₁.coprod F₂) = kirillovRank F₁ + kirillovRank F₂ :=
    kirillovRank_coprod F₁ F₂
  have huniq := ((isMDAlgebra_iff_kirillovRank_eq_of_ne_zero (L₁ × L₂)).mp h).2.2
    (F₁.coprod 0) (F₁.coprod F₂) (by omega) (by omega)
  omega

/-- Taking the direct product of an MD-algebra $L_1$ with a finite-dimensional abelian real Lie
algebra $L_2$ preserves the MD-algebra property. -/
theorem IsMDAlgebra.prod_of_isLieAbelian_right [FiniteDimensional ℝ L₂] [IsLieAbelian L₂]
    (h₁ : IsMDAlgebra L₁) : IsMDAlgebra (L₁ × L₂) := by
  obtain ⟨hfd₁, hsolv₁, huniq₁⟩ := (isMDAlgebra_iff_kirillovRank_eq_of_ne_zero L₁).mp h₁
  have hsolv₂ : LieAlgebra.IsSolvable L₂ := (isMDAlgebra_of_isLieAbelian (L := L₂)).isSolvable
  have hsolv : LieAlgebra.IsSolvable (L₁ × L₂) := isSolvable_prod
  have hcoprod (F : Dual ℝ (L₁ × L₂)) :
      kirillovRank F = kirillovRank (F.comp (LinearMap.inl ℝ L₁ L₂)) := by
    have hF : F = (F.comp (LinearMap.inl ℝ L₁ L₂)).coprod (F.comp (LinearMap.inr ℝ L₁ L₂)) :=
      LinearMap.ext fun ⟨x, y⟩ ↦ by simp
    conv_lhs => rw [hF]
    rw [kirillovRank_coprod (F.comp (LinearMap.inl ℝ L₁ L₂)) (F.comp (LinearMap.inr ℝ L₁ L₂)),
      kirillovRank_eq_zero_of_isLieAbelian (L := L₂), add_zero]
  refine (isMDAlgebra_iff_kirillovRank_eq_of_ne_zero (L₁ × L₂)).mpr
    ⟨inferInstance, hsolv, fun F G hF hG ↦ ?_⟩
  rw [hcoprod F, hcoprod G]
  exact huniq₁ _ _ (hcoprod F ▸ hF) (hcoprod G ▸ hG)

/-- Taking the direct product of a finite-dimensional abelian real Lie algebra $L_1$ with an
MD-algebra $L_2$ preserves the MD-algebra property. -/
theorem IsMDAlgebra.prod_of_isLieAbelian_left [FiniteDimensional ℝ L₁] [IsLieAbelian L₁]
    (h₂ : IsMDAlgebra L₂) : IsMDAlgebra (L₁ × L₂) :=
  (isMDAlgebra_iff_of_lieEquiv (LieEquiv.prodComm ℝ L₂ L₁)).mp h₂.prod_of_isLieAbelian_right

end Products

/-- A real Lie algebra $L$ is **decomposable** if it splits as a direct sum of two nontrivial
complementary Lie ideals $I, J \trianglelefteq L$. -/
def IsDecomposable (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  ∃ I J : LieIdeal ℝ L, I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I J

/-- A real Lie algebra $L$ is **indecomposable** if it is nontrivial and not decomposable. -/
def IsIndecomposable (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  Nontrivial L ∧ ¬ IsDecomposable L

/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsDecomposable L ↔ ∃ I J : LieIdeal ℝ L, I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I J := by exact Iff.rfl

/-- Definitional unfolding of `IsIndecomposable`. -/
theorem isIndecomposable_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsIndecomposable L ↔ Nontrivial L ∧ ¬ IsDecomposable L := by exact Iff.rfl

section Decomposability
variable {L L' L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

/-- Complementary Lie ideals $I, J \trianglelefteq L$ commute elementwise. -/
theorem lie_eq_zero_of_disjoint_ideals {I J : LieIdeal ℝ L} (hd : Disjoint I J)
    {x y : L} (hx : x ∈ I) (hy : y ∈ J) : ⁅x, y⁆ = 0 := by
  have hI : ⁅x, y⁆ ∈ I := by
    rw [← neg_neg ⁅x, y⁆, lie_skew]; exact I.neg_mem (I.lie_mem hx)
  have hJ : ⁅x, y⁆ ∈ J := J.lie_mem hy
  exact (LieSubmodule.mem_bot ⁅x, y⁆).mp (hd.le_bot ⟨hI, hJ⟩)

/-- Two complementary Lie ideals $I, J \trianglelefteq L$ yield a Lie algebra isomorphism
$L \simeq I \times J$. -/
noncomputable def lieEquivProdOfIsCompl {I J : LieIdeal ℝ L} (hIJ : IsCompl I J) :
    L ≃ₗ⁅ℝ⁆ I × J := by
  let f : I × J →ₗ⁅ℝ⁆ L :=
    { toFun p := (p.1 : L) + (p.2 : L)
      map_add' p q := by dsimp; abel
      map_smul' c p := by dsimp; exact (smul_add c (p.1 : L) (p.2 : L)).symm
      map_lie' {p q} := by
        change ⁅(p.1 : L), (q.1 : L)⁆ + ⁅(p.2 : L), (q.2 : L)⁆ =
          ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
        have h12 : ⁅(p.1 : L), (q.2 : L)⁆ = 0 :=
          lie_eq_zero_of_disjoint_ideals hIJ.disjoint p.1.2 q.2.2
        have h21 : ⁅(p.2 : L), (q.1 : L)⁆ = 0 := by
          rw [← lie_skew, lie_eq_zero_of_disjoint_ideals hIJ.disjoint q.1.2 p.2.2, neg_zero]
        rw [add_lie, lie_add, lie_add, h12, h21, add_zero, zero_add] }
  have hinj : Function.Injective f := by
    intro p q hpq
    have hdiff : ((p.1 : L) - (q.1 : L)) + ((p.2 : L) - (q.2 : L)) = 0 := by
      have h : (p.1 : L) + (p.2 : L) = (q.1 : L) + (q.2 : L) := hpq
      calc ((p.1 : L) - (q.1 : L)) + ((p.2 : L) - (q.2 : L))
          = ((p.1 : L) + (p.2 : L)) - ((q.1 : L) + (q.2 : L)) := by abel
        _ = 0 := sub_eq_zero.mpr h
    have heq : (p.1 : L) - (q.1 : L) = -((p.2 : L) - (q.2 : L)) :=
      eq_neg_of_add_eq_zero_left hdiff
    have hI : (p.1 : L) - (q.1 : L) ∈ I := I.sub_mem p.1.2 q.1.2
    have hJ : (p.1 : L) - (q.1 : L) ∈ J := heq ▸ J.neg_mem (J.sub_mem p.2.2 q.2.2)
    have h0 : (p.1 : L) - (q.1 : L) = 0 :=
      (LieSubmodule.mem_bot _).mp (hIJ.disjoint.le_bot ⟨hI, hJ⟩)
    have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
    have h2 : p.2 = q.2 :=
      Subtype.ext (sub_eq_zero.mp (by rw [h0] at heq; exact neg_eq_zero.mp heq.symm))
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z ∈ (I.toSubmodule ⊔ J.toSubmodule : Submodule ℝ L) := by
      rw [← LieSubmodule.sup_toSubmodule, hIJ.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact (LieEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Any Lie algebra isomorphic to a direct product of two nontrivial Lie algebras is
decomposable. -/
theorem isDecomposable_of_lieEquiv_prod [Nontrivial L₁] [Nontrivial L₂]
    (e : L ≃ₗ⁅ℝ⁆ L₁ × L₂) : IsDecomposable L := by
  let I : LieIdeal ℝ L :=
    { carrier := {x | (e x).2 = 0}
      add_mem' {a b} ha hb := by
        change (e (a + b)).2 = 0
        rw [map_add, Prod.snd_add, ha, hb, add_zero]
      zero_mem' := by change (e 0).2 = 0; rw [map_zero]; rfl
      smul_mem' c {a} ha := by
        change (e (c • a)).2 = 0
        rw [map_smul, Prod.smul_snd, ha, smul_zero]
      lie_mem {x y} hy := by
        change (e ⁅x, y⁆).2 = 0
        rw [LieEquiv.map_lie]
        change ⁅(e x).2, (e y).2⁆ = 0
        rw [hy, lie_zero] }
  let J : LieIdeal ℝ L :=
    { carrier := {x | (e x).1 = 0}
      add_mem' {a b} ha hb := by
        change (e (a + b)).1 = 0
        rw [map_add, Prod.fst_add, ha, hb, add_zero]
      zero_mem' := by change (e 0).1 = 0; rw [map_zero]; rfl
      smul_mem' c {a} ha := by
        change (e (c • a)).1 = 0
        rw [map_smul, Prod.smul_fst, ha, smul_zero]
      lie_mem {x y} hy := by
        change (e ⁅x, y⁆).1 = 0
        rw [LieEquiv.map_lie]
        change ⁅(e x).1, (e y).1⁆ = 0
        rw [hy, lie_zero] }
  obtain ⟨u, hu⟩ := exists_ne (0 : L₁)
  obtain ⟨v, hv⟩ := exists_ne (0 : L₂)
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hmem : e.symm (u, 0) ∈ I := by change (e (e.symm (u, 0))).2 = 0; simp
    have h0 : e.symm (u, 0) = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
    have h1 : (u, (0 : L₂)) = 0 := by rw [← e.apply_symm_apply (u, 0), h0, map_zero]
    exact hu (congrArg Prod.fst h1)
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hmem : e.symm (0, v) ∈ J := by change (e (e.symm (0, v))).1 = 0; simp
    have h0 : e.symm (0, v) = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
    have h1 : ((0 : L₁), v) = 0 := by rw [← e.apply_symm_apply (0, v), h0, map_zero]
    exact hv (congrArg Prod.snd h1)
  refine ⟨I, J, hI_ne, hJ_ne, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxI, hxJ⟩
    have hex : e x = 0 := Prod.ext hxJ hxI
    have hx0 : x = 0 := e.injective (hex.trans (map_zero e).symm)
    rw [hx0]; exact zero_mem _
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    have hx : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by
      apply e.injective; simp
    change x ∈ (I ⊔ J : LieIdeal ℝ L).toSubmodule
    rw [LieSubmodule.sup_toSubmodule, hx]
    exact Submodule.add_mem_sup
      (show e.symm ((e x).1, 0) ∈ I.toSubmodule by change (e (e.symm ((e x).1, 0))).2 = 0; simp)
      (show e.symm (0, (e x).2) ∈ J.toSubmodule by change (e (e.symm (0, (e x).2))).1 = 0; simp)

/-- A real Lie algebra $L$ is decomposable if and only if it is isomorphic to a direct product of
two nontrivial Lie ideals. -/
theorem isDecomposable_iff_exists_lieEquiv_prod :
    IsDecomposable L ↔
      ∃ I J : LieIdeal ℝ L, Nontrivial I ∧ Nontrivial J ∧ Nonempty (L ≃ₗ⁅ℝ⁆ I × J) := by
  refine ⟨fun ⟨I, J, hI, hJ, hIJ⟩ ↦ ?_, fun ⟨I, J, hI, hJ, ⟨e⟩⟩ ↦
    isDecomposable_of_lieEquiv_prod e⟩
  have hntI : Nontrivial I := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply hI; rw [eq_bot_iff]; intro x hx
    have h0 : (⟨x, hx⟩ : I) = 0 := Subsingleton.elim _ _
    have hx0 : x = 0 := congrArg Subtype.val h0
    rw [hx0]; exact zero_mem _
  have hntJ : Nontrivial J := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply hJ; rw [eq_bot_iff]; intro x hx
    have h0 : (⟨x, hx⟩ : J) = 0 := Subsingleton.elim _ _
    have hx0 : x = 0 := congrArg Subtype.val h0
    rw [hx0]; exact zero_mem _
  exact ⟨I, J, hntI, hntJ, ⟨lieEquivProdOfIsCompl hIJ⟩⟩

/-- Decomposability is invariant under Lie algebra isomorphism. -/
theorem isDecomposable_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') :
    IsDecomposable L ↔ IsDecomposable L' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨I, J, hI, hJ, ⟨φ⟩⟩ := isDecomposable_iff_exists_lieEquiv_prod.mp h
    exact isDecomposable_of_lieEquiv_prod (e.symm.trans φ)
  · obtain ⟨I, J, hI, hJ, ⟨φ⟩⟩ := isDecomposable_iff_exists_lieEquiv_prod.mp h
    exact isDecomposable_of_lieEquiv_prod (e.trans φ)

/-- Indecomposability is invariant under Lie algebra isomorphism. -/
theorem isIndecomposable_iff_of_lieEquiv (e : L ≃ₗ⁅ℝ⁆ L') :
    IsIndecomposable L ↔ IsIndecomposable L' := by
  rw [isIndecomposable_def, isIndecomposable_def, isDecomposable_iff_of_lieEquiv e,
    e.toLinearEquiv.toEquiv.nontrivial_congr]

/-- **Split-factor criterion**: if a real Lie algebra $L$ of dimension $n \ge 2$ admits a basis
vector $b_{i_0}$ that commutes with all basis vectors and has zero coordinate in every bracket
$[b_j, b_k]$, then $L$ is decomposable (splitting off $\mathbb{R} b_{i_0}$). -/
theorem isDecomposable_of_central_basis_vec {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) ℝ L)
    (i₀ : Fin n) (hcentral : ∀ j : Fin n, ⁅b i₀, b j⁆ = 0)
    (hcoord : ∀ j k : Fin n, b.repr ⁅b j, b k⁆ i₀ = 0) : IsDecomposable L := by
  have hcentral_all : ∀ x : L, ⁅x, b i₀⁆ = 0 := fun x ↦ by
    rw [← b.sum_repr x, sum_lie]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_lie, ← lie_skew, hcentral j, neg_zero, smul_zero]
  have hcoord_all : ∀ x y : L, b.repr ⁅x, y⁆ i₀ = 0 := fun x y ↦ by
    change b.coord i₀ ⁅x, y⁆ = 0
    rw [← b.sum_repr x, ← b.sum_repr y, sum_lie, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [lie_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, Basis.coord_apply, hcoord j k, smul_zero, smul_zero]
  let I : LieIdeal ℝ L :=
    { toSubmodule := ℝ ∙ b i₀
      lie_mem {x y} hy := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [lie_smul, hcentral_all x, smul_zero]; exact (ℝ ∙ b i₀).zero_mem }
  let J : LieIdeal ℝ L :=
    { toSubmodule := LinearMap.ker (b.coord i₀)
      lie_mem {x y} _ := by
        change b.repr ⁅x, y⁆ i₀ = 0; exact hcoord_all x y }
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hmem : b i₀ ∈ I := Submodule.mem_span_singleton_self (b i₀)
    have h0 : b i₀ = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
    exact b.ne_zero i₀ h0
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ≠ i₀ := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = i₀
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    have hmem : b j₀ ∈ J := by
      change b.repr (b j₀) i₀ = 0; rw [b.repr_self, Finsupp.single_eq_of_ne hj₀.symm]
    have h0 : b j₀ = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
    exact b.ne_zero j₀ h0
  refine ⟨I, J, hI_ne, hJ_ne, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxI, hxJ⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxI
    have hc : c = 0 := by
      have h : b.repr (c • b i₀) i₀ = 0 := hxJ
      simpa [map_smul, b.repr_self] using h
    rw [hc, zero_smul]; exact zero_mem _
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    have hx : x = (b.repr x i₀ • b i₀) + (x - b.repr x i₀ • b i₀) := by abel
    change x ∈ (I ⊔ J : LieIdeal ℝ L).toSubmodule
    rw [LieSubmodule.sup_toSubmodule, hx]
    refine Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨b.repr x i₀, rfl⟩) ?_
    change b.repr (x - b.repr x i₀ • b i₀) i₀ = 0
    simp [map_sub, map_smul, b.repr_self]

/-- Every nontrivial centerless MD-algebra is indecomposable. -/
theorem isIndecomposable_of_isMDAlgebra_center_eq_bot [Nontrivial L]
    (hL : IsMDAlgebra L) (hZ : LieAlgebra.center ℝ L = ⊥) : IsIndecomposable L := by
  refine ⟨inferInstance, fun ⟨I, J, hI, hJ, hIJ⟩ ↦ ?_⟩
  let e : L ≃ₗ⁅ℝ⁆ I × J := lieEquivProdOfIsCompl hIJ
  have hprod : IsMDAlgebra (I × J) := (isMDAlgebra_iff_of_lieEquiv e).mp hL
  have hmem_center : ∀ {A B : LieIdeal ℝ L}, IsCompl A B → IsLieAbelian A → A ≠ ⊥ → False := by
    intro A B hAB hA_ab hA_ne
    have hex : ∃ x : L, x ∈ A ∧ x ≠ 0 := by
      by_contra hnot; push Not at hnot
      apply hA_ne; rw [eq_bot_iff]; intro x hx; rw [hnot x hx]; exact zero_mem _
    obtain ⟨x, hxA, hx0⟩ := hex
    have hxZ : x ∈ LieAlgebra.center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro y
      have hy : y ∈ (A.toSubmodule ⊔ B.toSubmodule : Submodule ℝ L) := by
        rw [← LieSubmodule.sup_toSubmodule, hAB.sup_eq_top]; trivial
      obtain ⟨u, huA, v, hvB, rfl⟩ := Submodule.mem_sup.mp hy
      have h1 : ⁅u, x⁆ = 0 :=
        congrArg Subtype.val (trivial_lie_zero A A ⟨u, huA⟩ ⟨x, hxA⟩)
      have h2 : ⁅v, x⁆ = 0 := by
        rw [← lie_skew, lie_eq_zero_of_disjoint_ideals hAB.disjoint hxA hvB, neg_zero]
      rw [add_lie, h1, h2, add_zero]
    exact hx0 ((LieSubmodule.mem_bot x).mp (hZ ▸ hxZ))
  rcases isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod hprod with hIab | hJab
  · exact hmem_center hIJ hIab hI
  · exact hmem_center hIJ.symm hJab hJ

end Decomposability

/-! ### Part 4: Non-Abelian Benchmark Witnesses -/

section HeisenbergWitness
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The three-dimensional real Heisenberg Lie algebra `TauCeti.heisenberg ℝ` is an MD-algebra
(every coadjoint orbit has dimension $0$ or $2$). -/
theorem isMDAlgebra_heisenberg : IsMDAlgebra (TauCeti.heisenberg ℝ) := by
  refine ⟨inferInstance, inferInstance, 2, ⟨1, rfl⟩, by rw [TauCeti.finrank_heisenberg]; omega,
    fun F ↦ ?_⟩
  rw [kirillovRank_eq_finrank_quotient_lieAnnihilator]
  rcases eq_or_ne (F (TauCeti.heisenbergZ ℝ)) 0 with h0 | hne
  · left
    have htop : TauCeti.lieAnnihilator ℝ (TauCeti.heisenberg ℝ) F = ⊤ :=
      (Dual.lieAnnihilator_heisenberg_eq_top_iff F).mpr h0
    have hsub : Subsingleton
        (TauCeti.heisenberg ℝ ⧸
          (TauCeti.lieAnnihilator ℝ (TauCeti.heisenberg ℝ) F).toSubmodule) := by
      rw [htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · exact Or.inr (TauCeti.finrank_quotient_lieAnnihilator_heisenberg hne)

/-- The three-dimensional real Heisenberg Lie algebra `TauCeti.heisenberg ℝ` is an
$\mathrm{MD}3$-algebra. -/
theorem isMDnAlgebra_heisenberg : IsMDnAlgebra 3 (TauCeti.heisenberg ℝ) :=
  ⟨by omega, TauCeti.finrank_heisenberg ℝ, isMDAlgebra_heisenberg⟩

/-- **Negative benchmark witness**: the $6$-dimensional solvable product
`TauCeti.heisenberg ℝ × TauCeti.heisenberg ℝ` is *not* an MD-algebra, as its coadjoint orbits take
two distinct nonzero dimensions ($2$ and $4$). -/
theorem not_isMDAlgebra_heisenberg_prod :
    ¬ IsMDAlgebra (TauCeti.heisenberg ℝ × TauCeti.heisenberg ℝ) := fun h ↦
  (isLieAbelian_or_isLieAbelian_of_isMDAlgebra_prod h).elim
    (TauCeti.not_isLieAbelian_heisenberg (R := ℝ))
    (TauCeti.not_isLieAbelian_heisenberg (R := ℝ))

end HeisenbergWitness

section EngelGroupWitness
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private theorem engelGroup_tangentEuc_basisE1 :
    EngelGroup.tangentEuc EngelGroup.basisE1 0 = 0 ∧
      EngelGroup.tangentEuc EngelGroup.basisE1 1 = 0 ∧
      EngelGroup.tangentEuc EngelGroup.basisE1 2 = 0 ∧
      EngelGroup.tangentEuc EngelGroup.basisE1 3 = 1 := by
  have heq : (WithLp.toLp 2 ![EngelGroup.tangentEuc EngelGroup.basisE1 0,
      EngelGroup.tangentEuc EngelGroup.basisE1 1,
      EngelGroup.tangentEuc EngelGroup.basisE1 2 +
        (1 : EngelGroup).a * EngelGroup.tangentEuc EngelGroup.basisE1 1,
      EngelGroup.tangentEuc EngelGroup.basisE1 3 +
        (1 : EngelGroup).a * EngelGroup.tangentEuc EngelGroup.basisE1 2 +
        (1 / 2 : ℝ) * (1 : EngelGroup).a ^ 2 *
          EngelGroup.tangentEuc EngelGroup.basisE1 1] : E4) =
      WithLp.toLp 2 ![0, 0, 0, 1] :=
    (EngelGroup.mulInvariantVectorField_apply EngelGroup.basisE1 1).symm.trans
      (EngelGroup.mulInvariantVectorField_basisE1 1)
  have h0 := congrArg (fun x : E4 ↦ WithLp.ofLp x 0) heq
  have h1 := congrArg (fun x : E4 ↦ WithLp.ofLp x 1) heq
  have h2 := congrArg (fun x : E4 ↦ WithLp.ofLp x 2) heq
  have h3 := congrArg (fun x : E4 ↦ WithLp.ofLp x 3) heq
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    EngelGroup.one_a, zero_mul, add_zero, sq, mul_zero] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

private theorem engelGroup_basisE1_ne_zero : EngelGroup.basisE1 ≠ 0 := by
  intro h0
  have hmiv0 : mulInvariantVectorField (I := I4) (0 : GroupLieAlgebra I4 EngelGroup) 1 = 0 := by
    have hsmul := mulInvariantVectorField_smul (I := I4) (G := EngelGroup) (0 : ℝ)
      EngelGroup.basisE1
    simpa only [zero_smul, Pi.zero_apply] using congrArg (fun f ↦ f 1) hsmul
  have heq : (0 : E4) = WithLp.toLp 2 ![0, 0, 0, 1] :=
    hmiv0.symm.trans (h0 ▸ EngelGroup.mulInvariantVectorField_basisE1 1)
  have h3 := congrArg (fun x : E4 ↦ WithLp.ofLp x 3) heq
  simp at h3

private theorem engelGroup_bracket_basisE1_eq_zero (w : GroupLieAlgebra I4 EngelGroup) :
    ⁅EngelGroup.basisE1, w⁆ = 0 := by
  obtain ⟨hc0, hc1, hc2, _⟩ := engelGroup_tangentEuc_basisE1
  have hbw := EngelGroup.bracket_apply EngelGroup.basisE1 w
  have hb2 := EngelGroup.bracket_apply EngelGroup.basisE1 EngelGroup.basisE2
  simp only [hc0, hc1, hc2, zero_mul, mul_zero, sub_self] at hbw hb2
  exact hbw.trans (hb2.symm.trans EngelGroup.bracket_basisE1_basisE2)

/-- The four-dimensional simply connected $3$-step nilpotent Engel Lie group `EngelGroup` is an
MD-group (every coadjoint orbit has dimension $0$ or $2$). -/
theorem isMDGroup_engelGroup : IsMDGroup I4 EngelGroup := by
  have hdim : finrank ℝ (GroupLieAlgebra I4 EngelGroup) = 4 := finrank_euclideanSpace_fin
  refine isMDGroup_iff.mpr ⟨inferInstance, 2, ⟨1, rfl⟩, by omega, fun F ↦ ?_⟩
  rw [coadjointOrbitDim_eq_kirillovRank]
  have hmem : EngelGroup.basisE1 ∈
      (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I4 EngelGroup) F).toSubmodule := by
    rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_lieAnnihilator]; ext w
    rw [Dual.lie_apply, engelGroup_bracket_basisE1_eq_zero, map_zero, neg_zero,
      LinearMap.zero_apply]
  have hspan : (ℝ ∙ EngelGroup.basisE1) ≤
      (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I4 EngelGroup) F).toSubmodule := by
    rwa [Submodule.span_singleton_le_iff_mem]
  have hpos : 1 ≤ finrank ℝ (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I4 EngelGroup) F) := by
    have h1 : finrank ℝ (ℝ ∙ EngelGroup.basisE1) = 1 :=
      finrank_span_singleton engelGroup_basisE1_ne_zero
    have hmono := Submodule.finrank_mono hspan
    change 1 ≤ finrank ℝ (TauCeti.lieAnnihilator ℝ (GroupLieAlgebra I4 EngelGroup) F).toSubmodule
    omega
  have hrank := kirillovRank_eq_finrank_sub_lieAnnihilator F
  obtain ⟨m, hm⟩ := even_kirillovRank F
  omega

/-- The four-dimensional Engel Lie group `EngelGroup` is a non-abelian $\mathrm{MD}4$-group. -/
theorem isMDnGroup_engelGroup : IsMDnGroup 4 I4 EngelGroup :=
  ⟨by omega, finrank_euclideanSpace_fin, isMDGroup_engelGroup⟩

end EngelGroupWitness

end Papers.arxiv_1101_2181
