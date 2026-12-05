module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.Norden.LeftInvariant

/-!
# Four-Dimensional Left-Invariant Norden Frame Algebra and Structure Constants

Pointwise and Lie-algebraic frame infrastructure for 4-dimensional real Lie groups `(G, J, g)`
equipped with a left-invariant basis `{X₀, X₁, X₂, X₃}` of `GroupLieAlgebra I G`, encoding the
almost complex structure `J`, neutral Norden metric `g` of signature `(2, 2)`, structure constants
`C_{ij}^k`, algebraic Koszul connection `frameNablaAlg`, Nijenhuis components `N_{01}^k`, and
the eight structure-constant equations `IsSpecialComplexStructConst` of class `𝒲₂`.

## Main declarations

- **Frame signs and pointwise Norden structure**: `nordenSign`, `jIdx`, `jSign`,
  `frameAlmostComplex`, `frameMetricBilin`, `isNordenMetric_frameMetricBilin`, `frameField`,
  `leftTransEquiv`, `frameBasisAt`.
- **Structure constants and algebraic connection**: `structConst`, `bracket_basis_eq_sum`,
  `mlieBracket_frameField`, `structConst_skew`, `structConst_self`, `structConst_jacobi`,
  `frameNablaAlg`, `two_mul_frameMetricBilin_frameNablaAlg`, `repr_frameNablaAlg_basis`.
- **Nijenhuis components and `𝒲₂` conditions**: `nijenhuisComp`, `nijenhuisComp_eq`,
  `nijenhuisComp_01_0`..`3`, `IsSpecialComplexStructConst`.

## Source correspondence

- `main.tex` (`arXiv:1104.5349v1`, Marta Teofilova), Section 3:
  `(3.1)` & `(3.2)` (`frameAlmostComplex`, `frameMetricBilin`),
  structure-constant identities (lines 250–258, `structConst_skew`, `structConst_jacobi`),
  `(3.3)` (`frameNablaAlg`, `repr_frameNablaAlg_basis`), `(3.5)`
  (`nijenhuisComp_01_0`..`3`), and `(3.6)` (`IsSpecialComplexStructConst`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5349

/-! ### 1. Frame Signs and Left-Invariant Norden Structure -/

section FrameSigns

/-- Diagonal signature signs `(1, 1, -1, -1)` of the neutral 4-dimensional Norden metric. -/
def nordenSign : Fin 4 → ℝ := ![1, 1, -1, -1]
theorem nordenSign_def : nordenSign = ![1, 1, -1, -1] := by rfl
@[simp, grind =] theorem nordenSign_zero : nordenSign 0 = 1 := by rfl
@[simp, grind =] theorem nordenSign_one : nordenSign 1 = 1 := by rfl
@[simp, grind =] theorem nordenSign_two : nordenSign 2 = -1 := by rfl
@[simp, grind =] theorem nordenSign_three : nordenSign 3 = -1 := by rfl
theorem nordenSign_sq (i : Fin 4) : nordenSign i ^ 2 = 1 := by fin_cases i <;> norm_num
theorem nordenSign_mul_self (i : Fin 4) : nordenSign i * nordenSign i = 1 := by
  fin_cases i <;> norm_num

/-- Index involution `0 ↔ 2`, `1 ↔ 3` encoding the action of `J` on the 4-frame. -/
def jIdx : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem jIdx_def : jIdx = ![2, 3, 0, 1] := by rfl
@[simp, grind =] theorem jIdx_zero : jIdx 0 = 2 := by rfl
@[simp, grind =] theorem jIdx_one : jIdx 1 = 3 := by rfl
@[simp, grind =] theorem jIdx_two : jIdx 2 = 0 := by rfl
@[simp, grind =] theorem jIdx_three : jIdx 3 = 1 := by rfl
@[simp, grind =] theorem jIdx_jIdx (i : Fin 4) : jIdx (jIdx i) = i := by fin_cases i <;> rfl
theorem jIdx_injective : Function.Injective jIdx :=
  fun _ _ h ↦ by simpa only [jIdx_jIdx] using congrArg jIdx h

/-- Signs `(1, 1, -1, -1)` in `J(Xᵢ) = jSign i • X_{jIdx i}`. -/
def jSign : Fin 4 → ℝ := ![1, 1, -1, -1]
theorem jSign_def : jSign = ![1, 1, -1, -1] := by rfl
@[simp, grind =] theorem jSign_zero : jSign 0 = 1 := by rfl
@[simp, grind =] theorem jSign_one : jSign 1 = 1 := by rfl
@[simp, grind =] theorem jSign_two : jSign 2 = -1 := by rfl
@[simp, grind =] theorem jSign_three : jSign 3 = -1 := by rfl
theorem jSign_mul_jSign_jIdx (i : Fin 4) : jSign i * jSign (jIdx i) = -1 := by
  fin_cases i <;> norm_num
theorem jSign_sq (i : Fin 4) : jSign i ^ 2 = 1 := by fin_cases i <;> norm_num
theorem nordenSign_jIdx (i : Fin 4) : nordenSign (jIdx i) = -nordenSign i := by
  fin_cases i <;> norm_num
theorem jSign_eq_nordenSign (i : Fin 4) : jSign i = nordenSign i := by fin_cases i <;> rfl

end FrameSigns

section FrameAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Pointwise almost complex structure `J₀` on `GroupLieAlgebra I G` determined on a basis `X` by
`J₀(X₀) = X₂`, `J₀(X₁) = X₃`, `J₀(X₂) = -X₀`, and `J₀(X₃) = -X₁`. -/
def frameAlmostComplex (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    TauCeti.AlmostComplexStructure (GroupLieAlgebra I G) where
  toLinearMap := X.constr ℝ fun i ↦ jSign i • X (jIdx i)
  square_neg := by
    apply X.ext; intro i
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul, jIdx_jIdx,
      smul_smul, jSign_mul_jSign_jIdx, neg_one_smul, LinearMap.neg_apply, LinearMap.id_apply]

theorem frameAlmostComplex_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (frameAlmostComplex X).toLinearMap = X.constr ℝ fun i ↦ jSign i • X (jIdx i) := by rfl

/-- Unified action of `frameAlmostComplex X` on the basis `X`: `J₀(Xᵢ) = jSign i • X_{jIdx i}`. -/
theorem frameAlmostComplex_apply_basis (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (i : Fin 4) : frameAlmostComplex X (X i) = jSign i • X (jIdx i) :=
  X.constr_basis ℝ (fun k ↦ jSign k • X (jIdx k)) i

@[simp, grind =] theorem frameAlmostComplex_apply_basis_zero
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) : frameAlmostComplex X (X 0) = X 2 := by
  rw [frameAlmostComplex_apply_basis, jSign_zero, jIdx_zero, one_smul]
@[simp, grind =] theorem frameAlmostComplex_apply_basis_one
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) : frameAlmostComplex X (X 1) = X 3 := by
  rw [frameAlmostComplex_apply_basis, jSign_one, jIdx_one, one_smul]
@[simp, grind =] theorem frameAlmostComplex_apply_basis_two
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) : frameAlmostComplex X (X 2) = -X 0 := by
  rw [frameAlmostComplex_apply_basis, jSign_two, jIdx_two, neg_one_smul]
@[simp, grind =] theorem frameAlmostComplex_apply_basis_three
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) : frameAlmostComplex X (X 3) = -X 1 := by
  rw [frameAlmostComplex_apply_basis, jSign_three, jIdx_three, neg_one_smul]

@[simp, grind =] theorem repr_frameAlmostComplex
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (v : GroupLieAlgebra I G) (i : Fin 4) :
    X.repr (frameAlmostComplex X v) i = -jSign i * X.repr v (jIdx i) := by
  rw [← Module.Basis.coord_apply]; conv_lhs => rw [← X.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, frameAlmostComplex_apply_basis,
    Module.Basis.coord_apply, X.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single (jIdx i)]
  · have hsig : jSign (jIdx i) = -jSign i := by fin_cases i <;> norm_num
    simp only [jIdx_jIdx, ite_true, mul_one, hsig]; ring
  · intro k _ hk
    have hne : jIdx k ≠ i := fun h ↦ hk (jIdx_injective (by simpa only [jIdx_jIdx] using h))
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- The left-invariant vector field generated by the `i`-th Lie-algebra basis vector `X i`. -/
@[expose] def frameField (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i : Fin 4) :
    Π x : G, TangentSpace I x := mulInvariantVectorField (X i)
theorem frameField_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i : Fin 4) (x : G) :
    frameField X i x = mulInvariantVectorField (X i) x := by rfl
@[simp, grind =] theorem frameField_one (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (i : Fin 4) : frameField X i 1 = X i := mulInvariantVectorField_one (X i)

private lemma mulInvariantVectorField_sum_basis
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (c : Fin 4 → ℝ) (x : G) :
    mulInvariantVectorField (∑ k : Fin 4, c k • X k) x = ∑ k : Fin 4, c k • frameField X k x := by
  induction (Finset.univ : Finset (Fin 4)) using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, mulInvariantVectorField_add, Pi.add_apply,
      mulInvariantVectorField_smul, Pi.smul_apply, ih, Finset.sum_cons]; rfl

/-- Structure constants `C_{ij}^k` of the basis `X` of `GroupLieAlgebra I G`. -/
def structConst (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) : ℝ :=
  X.repr ⁅X i, X j⁆ k
theorem structConst_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    structConst X i j k = X.repr ⁅X i, X j⁆ k := by rfl

/-- Lie bracket expansion in the basis `X`: `[Xᵢ, Xⱼ] = ∑ k, C_{ij}^k X_k`. -/
theorem bracket_basis_eq_sum (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j : Fin 4) :
    ⁅X i, X j⁆ = ∑ k : Fin 4, structConst X i j k • X k := by
  conv_lhs => rw [← X.sum_repr ⁅X i, X j⁆]
  rfl

/-- Component `N_{ij}^k` of the Nijenhuis tensor with respect to the basis `X`. -/
def nijenhuisComp (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) : ℝ :=
  X.repr (⁅frameAlmostComplex X (X i), frameAlmostComplex X (X j)⁆ - ⁅X i, X j⁆ -
    frameAlmostComplex X ⁅frameAlmostComplex X (X i), X j⁆ -
    frameAlmostComplex X ⁅X i, frameAlmostComplex X (X j)⁆) k
theorem nijenhuisComp_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    nijenhuisComp X i j k =
      X.repr (⁅frameAlmostComplex X (X i), frameAlmostComplex X (X j)⁆ - ⁅X i, X j⁆ -
        frameAlmostComplex X ⁅frameAlmostComplex X (X i), X j⁆ -
        frameAlmostComplex X ⁅X i, frameAlmostComplex X (X j)⁆) k := by rfl

/-- The eight structure-constant equations characterizing when `(G, J, g)` is a 4-dimensional
special complex manifold with Norden metric (class `𝒲₂`). -/
def IsSpecialComplexStructConst (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) : Prop :=
  (structConst X 0 2 0 = structConst X 0 1 3 - structConst X 1 2 1 ∧
    structConst X 0 1 3 - structConst X 1 2 1 = structConst X 2 3 3 - structConst X 0 3 1) ∧
  (structConst X 0 2 2 = -(structConst X 0 1 1 + structConst X 1 2 3) ∧
    -(structConst X 0 1 1 + structConst X 1 2 3) = -(structConst X 0 3 3 + structConst X 2 3 1)) ∧
  (structConst X 1 3 3 = structConst X 0 1 0 - structConst X 0 3 2 ∧
    structConst X 0 1 0 - structConst X 0 3 2 = structConst X 2 3 0 - structConst X 1 2 2) ∧
  (structConst X 1 3 1 = -(structConst X 0 1 2 + structConst X 0 3 0) ∧
    -(structConst X 0 1 2 + structConst X 0 3 0) = -(structConst X 1 2 0 + structConst X 2 3 2))

theorem isSpecialComplexStructConst_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    IsSpecialComplexStructConst X ↔
      (structConst X 0 2 0 = structConst X 0 1 3 - structConst X 1 2 1 ∧
        structConst X 0 1 3 - structConst X 1 2 1 = structConst X 2 3 3 - structConst X 0 3 1) ∧
      (structConst X 0 2 2 = -(structConst X 0 1 1 + structConst X 1 2 3) ∧
        -(structConst X 0 1 1 + structConst X 1 2 3) =
          -(structConst X 0 3 3 + structConst X 2 3 1)) ∧
      (structConst X 1 3 3 = structConst X 0 1 0 - structConst X 0 3 2 ∧
        structConst X 0 1 0 - structConst X 0 3 2 = structConst X 2 3 0 - structConst X 1 2 2) ∧
      (structConst X 1 3 1 = -(structConst X 0 1 2 + structConst X 0 3 0) ∧
        -(structConst X 0 1 2 + structConst X 0 3 0) =
          -(structConst X 1 2 0 + structConst X 2 3 2)) := Iff.rfl

@[simp, grind =] theorem isSpecialComplexStructConst_iff
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    IsSpecialComplexStructConst X ↔
      (structConst X 0 2 0 = structConst X 0 1 3 - structConst X 1 2 1 ∧
        structConst X 0 1 3 - structConst X 1 2 1 = structConst X 2 3 3 - structConst X 0 3 1) ∧
      (structConst X 0 2 2 = -(structConst X 0 1 1 + structConst X 1 2 3) ∧
        -(structConst X 0 1 1 + structConst X 1 2 3) =
          -(structConst X 0 3 3 + structConst X 2 3 1)) ∧
      (structConst X 1 3 3 = structConst X 0 1 0 - structConst X 0 3 2 ∧
        structConst X 0 1 0 - structConst X 0 3 2 = structConst X 2 3 0 - structConst X 1 2 2) ∧
      (structConst X 1 3 1 = -(structConst X 0 1 2 + structConst X 0 3 0) ∧
        -(structConst X 0 1 2 + structConst X 0 3 0) =
          -(structConst X 1 2 0 + structConst X 2 3 2)) := Iff.rfl

end FrameAlgebra

section FrameMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- Neutral continuous bilinear form `g₀` on `T₁G` determined on a basis `X` by
`g₀(X₀, X₀) = g₀(X₁, X₁) = 1`, `g₀(X₂, X₂) = g₀(X₃, X₃) = -1`, and `g₀(Xᵢ, Xⱼ) = 0` for
`i ≠ j`. -/
def frameMetricBilin (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
  ∑ i : Fin 4, nordenSign i •
    ((X.coord i).toContinuousLinearMap).smulRight (X.coord i).toContinuousLinearMap

theorem frameMetricBilin_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    frameMetricBilin X = ∑ i : Fin 4, nordenSign i •
      ((X.coord i).toContinuousLinearMap).smulRight (X.coord i).toContinuousLinearMap := by rfl

@[simp, grind =] theorem frameMetricBilin_apply
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (u v : TangentSpace I (1 : G)) :
    frameMetricBilin X u v = ∑ i : Fin 4, nordenSign i * X.repr u i * X.repr v i := by
  simp only [frameMetricBilin_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pairing basis vectors under `frameMetricBilin X`. -/
theorem frameMetricBilin_basis (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j : Fin 4) :
    frameMetricBilin X (X i) (X j) = if i = j then nordenSign i else 0 := by
  rw [frameMetricBilin_apply]; simp only [X.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one]; by_cases h : i = j <;> simp [h, Ne.symm]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma eq_zero_of_forall_frameMetricBilin_eq_zero
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (u : GroupLieAlgebra I G)
    (hu : ∀ v, frameMetricBilin X u v = 0) : u = 0 := by
  apply X.ext_elem; intro i
  have hi := hu (X i)
  simp only [frameMetricBilin_apply, X.repr_self, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
  have hmul := congrArg (nordenSign i * ·) hi
  rw [← mul_assoc, nordenSign_mul_self, one_mul, mul_zero] at hmul; simpa using hmul

/-- `frameMetricBilin X` is a Norden metric compatible with `frameAlmostComplex X`. -/
theorem isNordenMetric_frameMetricBilin (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (frameAlmostComplex X).IsNordenMetric (frameMetricBilin X).toBilinForm := by
  have hsym : (frameMetricBilin X).toBilinForm.IsSymm := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, frameMetricBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  have hnd : (frameMetricBilin X).toBilinForm.Nondegenerate :=
    ⟨fun u hu ↦ eq_zero_of_forall_frameMetricBilin_eq_zero X u hu,
     fun v hv ↦ eq_zero_of_forall_frameMetricBilin_eq_zero X v fun u ↦ by
       rw [← ContinuousLinearMap.toBilinForm_apply, hsym.eq]; exact hv u⟩
  rw [TauCeti.AlmostComplexStructure.isNordenMetric_iff]
  refine ⟨hsym, hnd, fun u v ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, frameMetricBilin_apply,
    repr_frameAlmostComplex, ← Finset.sum_neg_distrib]
  have hre : (∑ i : Fin 4, nordenSign i * (-jSign i * X.repr u (jIdx i)) *
        (-jSign i * X.repr v (jIdx i))) =
      ∑ i : Fin 4, (-nordenSign (jIdx i)) * X.repr u (jIdx i) * X.repr v (jIdx i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : (-jSign i) * (-jSign i) = 1 := by
      simpa only [neg_mul, mul_neg, neg_neg, sq] using jSign_sq i
    linear_combination X.repr u (jIdx i) * X.repr v (jIdx i) *
      (nordenSign i * hsq + nordenSign_jIdx i)
  have hbij := Fintype.sum_bijective jIdx ⟨jIdx_injective, fun i ↦ ⟨jIdx i, jIdx_jIdx i⟩⟩
    (fun i ↦ -nordenSign i * X.repr u i * X.repr v i)
    (fun i ↦ -nordenSign (jIdx i) * X.repr u (jIdx i) * X.repr v (jIdx i))
    (fun i ↦ by rw [jIdx_jIdx])
  rw [hre, ← hbij]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pairing `v` with `X k` under `frameMetricBilin X` extracts `nordenSign k * X.repr v k`. -/
theorem frameMetricBilin_apply_basis_right (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (v : GroupLieAlgebra I G) (k : Fin 4) :
    frameMetricBilin X v (X k) = nordenSign k * X.repr v k := by
  simp only [frameMetricBilin_apply, X.repr_self, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Pairing `frameAlmostComplex X v` with `X k` extracts `-X.repr v (jIdx k)`. -/
theorem frameMetricBilin_frameAlmostComplex_basis_right
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (v : GroupLieAlgebra I G) (k : Fin 4) :
    frameMetricBilin X (frameAlmostComplex X v) (X k) = -X.repr v (jIdx k) := by
  rw [frameMetricBilin_apply_basis_right, repr_frameAlmostComplex, ← mul_assoc,
    jSign_eq_nordenSign, mul_neg, nordenSign_mul_self, neg_one_mul]

end FrameMetric

/-! ### 2. Lie-Group Frame Basis and Structure Constants -/

section LeftTrans

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Left-translation linear equivalence `GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x`. -/
def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x, invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

@[simp, grind =] theorem leftTransEquiv_apply (x : G) (a : GroupLieAlgebra I G) :
    leftTransEquiv (I := I) x a = mulInvariantVectorField a x := by rfl
@[simp, grind =] theorem leftTransEquiv_symm_apply (x : G) (v : TangentSpace I x) :
    (leftTransEquiv (I := I) x).symm v = mfderiv I I (x⁻¹ * ·) x v := by rfl

/-- The tangent-space basis `{X₀(x), X₁(x), X₂(x), X₃(x)}` at `x : G`. -/
def frameBasisAt (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) := X.map (leftTransEquiv x)
theorem frameBasisAt_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    frameBasisAt X x = X.map (leftTransEquiv x) := by rfl
@[simp, grind =] theorem frameBasisAt_apply (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (x : G) (i : Fin 4) : frameBasisAt X x i = frameField X i x := by
  rw [frameBasisAt_def, Module.Basis.map_apply, leftTransEquiv_apply, frameField_def]

end LeftTrans

section LieAlgebraStructure

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Lie bracket expansion on the left-invariant frame fields at any `x : G`. -/
theorem mlieBracket_frameField (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (i j : Fin 4) (x : G) :
    mlieBracket I (frameField X i) (frameField X j) x =
      ∑ k : Fin 4, structConst X i j k • frameField X k x := by
  have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hbr : mlieBracket I (frameField X i) (frameField X j) =
      mulInvariantVectorField ⁅X i, X j⁆ := by
    rw [GroupLieAlgebra.bracket_def]; exact (mulInvariantVector_mlieBracket (X i) (X j)).symm
  rw [hbr, bracket_basis_eq_sum]; exact mulInvariantVectorField_sum_basis X _ x

/-- Anti-commutativity of the structure constants: `C_{ij}^k = -C_{ji}^k`. -/
theorem structConst_skew (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    structConst X i j k = -structConst X j i k := by
  rw [structConst_def, structConst_def, (lie_skew (X i) (X j)).symm, map_neg, Finsupp.neg_apply]

@[simp] theorem structConst_self (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (i k : Fin 4) : structConst X i i k = 0 := by
  simp only [structConst_def, lie_self, map_zero, Finsupp.zero_apply]

/-- Jacobi identity for the structure constants:
`∑ k, (C_{ij}^k C_{ks}^l + C_{js}^k C_{ki}^l + C_{si}^k C_{kj}^l) = 0`. -/
theorem structConst_jacobi (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j s l : Fin 4) :
    ∑ k : Fin 4,
      (structConst X i j k * structConst X k s l +
        structConst X j s k * structConst X k i l +
        structConst X s i k * structConst X k j l) = 0 := by
  have hjac : ⁅⁅X i, X j⁆, X s⁆ + ⁅⁅X j, X s⁆, X i⁆ + ⁅⁅X s, X i⁆, X j⁆ = 0 := by
    have h1 := congrArg Neg.neg (lie_jacobi (X i) (X j) (X s))
    simp only [neg_add, neg_zero, lie_skew] at h1; abel_nf at h1 ⊢; exact h1
  have hterm (a b c : Fin 4) :
      X.repr ⁅⁅X a, X b⁆, X c⁆ l = ∑ k : Fin 4, structConst X a b k * structConst X k c l := by
    rw [bracket_basis_eq_sum X a b, sum_lie, ← Module.Basis.coord_apply]
    simp only [smul_lie, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, structConst_def]
  have hr := congrArg (fun v ↦ X.repr v l) hjac
  simp only [map_add, Finsupp.add_apply, map_zero, Finsupp.zero_apply, hterm,
    ← Finset.sum_add_distrib] at hr
  exact hr

/-! ### 3. Algebraic Connection and Nijenhuis Structure-Constant Formulas -/

private def koszulDual (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (a c : GroupLieAlgebra I G) : Module.Dual ℝ (GroupLieAlgebra I G) where
  toFun d := (1 / 2 : ℝ) * (frameMetricBilin X ⁅a, c⁆ d +
    frameMetricBilin X ⁅d, a⁆ c + frameMetricBilin X ⁅d, c⁆ a)
  map_add' _ _ := by simp only [add_lie, map_add, add_apply]; ring
  map_smul' _ _ := by
    simp only [smul_lie, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The algebraic Levi-Civita connection `∇ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤` on `GroupLieAlgebra I G`. -/
def frameNablaAlg (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
  LinearMap.mk₂ ℝ
    (fun a c ↦ (frameMetricBilin X).toBilinForm.metricSharp
      (isNordenMetric_frameMetricBilin X).nondegenerate (koszulDual X a c))
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; ext _
      simp only [koszulDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        add_lie, lie_add, map_add, add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext _
      simp only [koszulDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        smul_lie, lie_smul, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; ext _
      simp only [koszulDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        lie_add, map_add, add_apply]; ring)
    (fun _ _ _ ↦ by
      rw [← map_smul]; congr 1; ext _
      simp only [koszulDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        lie_smul, map_smul, smul_apply, smul_eq_mul]; ring)

/-- Defining Koszul pairing identity for `frameNablaAlg X`. -/
theorem two_mul_frameMetricBilin_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (a c d : GroupLieAlgebra I G) :
    2 * frameMetricBilin X (frameNablaAlg X a c) d =
      frameMetricBilin X ⁅a, c⁆ d + frameMetricBilin X ⁅d, a⁆ c + frameMetricBilin X ⁅d, c⁆ a := by
  change 2 * (frameMetricBilin X).toBilinForm
    ((frameMetricBilin X).toBilinForm.metricSharp
      (isNordenMetric_frameMetricBilin X).nondegenerate (koszulDual X a c)) d = _
  rw [LinearMap.BilinForm.apply_metricSharp_apply]; change 2 * ((1 / 2 : ℝ) * _) = _; ring

/-- Structure-constant Levi-Civita component identity for `frameNablaAlg X`. -/
theorem two_mul_nordenSign_repr_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    2 * nordenSign k * X.repr (frameNablaAlg X (X i) (X j)) k =
      nordenSign k * structConst X i j k +
        nordenSign j * structConst X k i j +
        nordenSign i * structConst X k j i := by
  have h := two_mul_frameMetricBilin_frameNablaAlg X (X i) (X j) (X k)
  rw [frameMetricBilin_apply_basis_right, frameMetricBilin_apply_basis_right,
    frameMetricBilin_apply_basis_right, frameMetricBilin_apply_basis_right] at h
  simpa only [mul_assoc, structConst_def] using h

/-- Explicit structure-constant coordinates of `frameNablaAlg X (X i) (X j)`. -/
theorem repr_frameNablaAlg_basis
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    X.repr (frameNablaAlg X (X i) (X j)) k =
      (1 / 2 : ℝ) * (structConst X i j k +
        nordenSign k * nordenSign j * structConst X k i j +
        nordenSign k * nordenSign i * structConst X k j i) := by
  have h := congrArg (nordenSign k * ·) (two_mul_nordenSign_repr_frameNablaAlg X i j k)
  have hmul : 1 - nordenSign k * nordenSign k = 0 := by linarith [nordenSign_mul_self k]
  linear_combination (1 / 2 : ℝ) * h +
    (X.repr (frameNablaAlg X (X i) (X j)) k - structConst X i j k / 2) * hmul

/-- Structure-constant formula for the Nijenhuis components `N_{ij}^k`. -/
theorem nijenhuisComp_eq (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i j k : Fin 4) :
    nijenhuisComp X i j k =
      jSign i * jSign j * structConst X (jIdx i) (jIdx j) k - structConst X i j k +
        jSign i * jSign k * structConst X (jIdx i) j (jIdx k) +
        jSign j * jSign k * structConst X i (jIdx j) (jIdx k) := by
  rw [nijenhuisComp_def, frameAlmostComplex_apply_basis, frameAlmostComplex_apply_basis,
    ← Module.Basis.coord_apply]
  simp only [map_sub, smul_lie, lie_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    repr_frameAlmostComplex, ← structConst_def]
  ring

theorem nijenhuisComp_01_0 (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    nijenhuisComp X 0 1 0 =
      structConst X 2 3 0 - structConst X 0 1 0 - structConst X 1 2 2 + structConst X 0 3 2 := by
  rw [nijenhuisComp_eq, jSign_zero, jSign_one, jIdx_zero, jIdx_one, structConst_skew X 2 1 2]; ring

theorem nijenhuisComp_01_1 (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    nijenhuisComp X 0 1 1 =
      structConst X 2 3 1 - structConst X 0 1 1 - structConst X 1 2 3 + structConst X 0 3 3 := by
  rw [nijenhuisComp_eq, jSign_zero, jSign_one, jIdx_zero, jIdx_one, structConst_skew X 2 1 3]; ring

theorem nijenhuisComp_01_2 (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    nijenhuisComp X 0 1 2 =
      structConst X 2 3 2 - structConst X 0 1 2 + structConst X 1 2 0 - structConst X 0 3 0 := by
  rw [nijenhuisComp_eq, jSign_zero, jSign_one, jSign_two, jIdx_zero, jIdx_one, jIdx_two,
    structConst_skew X 2 1 0]; ring

theorem nijenhuisComp_01_3 (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    nijenhuisComp X 0 1 3 =
      structConst X 2 3 3 - structConst X 0 1 3 + structConst X 1 2 1 - structConst X 0 3 1 := by
  rw [nijenhuisComp_eq, jSign_zero, jSign_one, jSign_three, jIdx_zero, jIdx_one, jIdx_three,
    structConst_skew X 2 1 1]; ring

end LieAlgebraStructure


end Papers.arxiv_1104_5349

end
