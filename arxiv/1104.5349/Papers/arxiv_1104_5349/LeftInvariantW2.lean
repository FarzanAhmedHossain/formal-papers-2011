module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5349.FrameAlgebra

/-!
# Four-Dimensional Left-Invariant `𝒲₂`-Manifolds with Norden Metric

Smooth manifold realization `lieGroupNordenStructure X` of the 4-dimensional left-invariant almost
complex Norden structure `(G, J, g)` on any 4-dimensional real Lie group `G`, proving the
Levi-Civita identity, fundamental `(0, 3)`-tensor bracket formula, Nijenhuis and Lie 1-form
component formulas, and the structure-constant characterization of class `𝒲₂` (Theorem 3.1).

## Main declarations

- **Manifold Norden structure and connection**: `lieGroupNordenStructure`,
  `lieGroupNordenStructure_halfDim`, `lieGroupNordenStructure_signature`,
  `lieGroupNordenStructure_J_frameField`, `lieGroupNordenStructure_metric_frameField`,
  `two_mul_metric_cov_frameField`, `cov_mulInvariantVectorField_eq_frameNablaAlg`,
  `cov_frameField_eq_frameNablaAlg`, `curvatureTensor_mulInvariantVectorField_eq_frameNablaAlg`,
  `curvatureTensor_frameField_eq_frameNablaAlg`.
- **Fundamental tensor `F`, Nijenhuis tensor `N`, Lie 1-form `θ`, and Theorem 3.1**:
  `two_mul_tensorF_frameField_alg`, `two_mul_tensorF_frameField`, `nijenhuis_frameField`,
  `thetaComp`, `leeFormTheta_frameField`, `thetaComp_eq`, `thetaComp_zero`..`three`,
  `nijenhuis_eq_zero_iff_nijenhuisComp_01`, `leeFormTheta_eq_zero_iff_thetaComp`,
  `isW2_lieGroupNordenStructure_iff`, `isW2_lieGroupNordenStructure_iff_structConst`.

## Source correspondence

- `main.tex` (`arXiv:1104.5349v1`, Marta Teofilova), Section 3:
  `(3.1)` & `(3.2)` (`lieGroupNordenStructure`), `(3.3)`
  (`two_mul_metric_cov_frameField`), `(3.4)` (`two_mul_tensorF_frameField`),
  `(3.5)` (`nijenhuis_frameField`, `thetaComp_zero`..`three`), and Theorem 3.1
  (`(3.6)`, `isW2_lieGroupNordenStructure_iff`,
  `isW2_lieGroupNordenStructure_iff_structConst`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5349

/-! ### 4. Manifold Norden Structure, `F`, `N`, `θ`, and Class `𝒲₂` -/

section LieGroupNordenManifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]


omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] in
private lemma mulInvariantVectorField_sum_basis
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (c : Fin 4 → ℝ) (x : G) :
    mulInvariantVectorField (∑ k : Fin 4, c k • X k) x = ∑ k : Fin 4, c k • frameField X k x := by
  induction (Finset.univ : Finset (Fin 4)) using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, mulInvariantVectorField_add, Pi.add_apply,
      mulInvariantVectorField_smul, Pi.smul_apply, ih, Finset.sum_cons]; rfl

/-- The smooth left-invariant 4-dimensional Norden manifold `(G, J, g)` induced by a Lie-algebra
basis `X`. -/
def lieGroupNordenStructure (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    Manifold.NordenStructure I G :=
  Manifold.leftInvariantNordenStructure
    (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X)

theorem lieGroupNordenStructure_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    lieGroupNordenStructure X = Manifold.leftInvariantNordenStructure
      (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X) := by rfl

/-- `lieGroupNordenStructure X` has half-dimension `2`. -/
theorem lieGroupNordenStructure_halfDim (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (lieGroupNordenStructure X).halfDim = 2 := by
  rw [Manifold.NordenStructure.halfDim_def]
  have hfin : Module.finrank ℝ E = 4 := by
    change Module.finrank ℝ (GroupLieAlgebra I G) = 4
    rw [Module.finrank_eq_card_basis X, Fintype.card_fin]
  rw [hfin]

/-- At every point `x : G`, the metric of `lieGroupNordenStructure X` has signature `(2, 2)`. -/
theorem lieGroupNordenStructure_signature (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (x : G) : (lieGroupNordenStructure X).metric.signature x = (2, 2) := by
  rw [(lieGroupNordenStructure X).signature_metric x, lieGroupNordenStructure_halfDim X]

/-- Action of `J` on arbitrary left-invariant vector fields. -/
theorem lieGroupNordenStructure_J_mulInvariant
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (a : GroupLieAlgebra I G) (x : G) :
    (lieGroupNordenStructure X).J x (mulInvariantVectorField a x) =
      mulInvariantVectorField (frameAlmostComplex X a) x := by
  rw [lieGroupNordenStructure_def]
  exact Manifold.leftInvariantNordenStructure_J_mulInvariant
    (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X) a x

/-- Metric pairing of arbitrary left-invariant vector fields. -/
theorem lieGroupNordenStructure_metric_mulInvariant
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (a c : GroupLieAlgebra I G) (x : G) :
    (lieGroupNordenStructure X).metric x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) = frameMetricBilin X a c := by
  rw [lieGroupNordenStructure_def]
  exact Manifold.leftInvariantNordenStructure_metric_mulInvariant
    (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X) a c x

/-- Left-invariance of the frame metric along left-invariant vector fields. -/
theorem lieGroupNordenStructure_metric_mulInvariant_eq_one
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (a c : GroupLieAlgebra I G) :
    (lieGroupNordenStructure X).metric x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      (lieGroupNordenStructure X).metric 1 a c := by
  have h1 := lieGroupNordenStructure_metric_mulInvariant X a c 1
  simp only [mulInvariantVectorField_one] at h1
  exact (lieGroupNordenStructure_metric_mulInvariant X a c x).trans h1.symm

/-- Unified action of `J` on the left-invariant frame fields. -/
theorem lieGroupNordenStructure_J_frameField
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i : Fin 4) :
    (lieGroupNordenStructure X).J x (frameField X i x) = jSign i • frameField X (jIdx i) x := by
  rw [frameField_def, lieGroupNordenStructure_J_mulInvariant, frameAlmostComplex_apply_basis,
    mulInvariantVectorField_smul, Pi.smul_apply, frameField_def]

@[simp, grind =] theorem lieGroupNordenStructure_J_frameField_zero
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    (lieGroupNordenStructure X).J x (frameField X 0 x) = frameField X 2 x := by
  rw [lieGroupNordenStructure_J_frameField, jSign_zero, jIdx_zero, one_smul]
@[simp, grind =] theorem lieGroupNordenStructure_J_frameField_one
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    (lieGroupNordenStructure X).J x (frameField X 1 x) = frameField X 3 x := by
  rw [lieGroupNordenStructure_J_frameField, jSign_one, jIdx_one, one_smul]
@[simp, grind =] theorem lieGroupNordenStructure_J_frameField_two
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    (lieGroupNordenStructure X).J x (frameField X 2 x) = -frameField X 0 x := by
  rw [lieGroupNordenStructure_J_frameField, jSign_two, jIdx_two, neg_one_smul]
@[simp, grind =] theorem lieGroupNordenStructure_J_frameField_three
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) :
    (lieGroupNordenStructure X).J x (frameField X 3 x) = -frameField X 1 x := by
  rw [lieGroupNordenStructure_J_frameField, jSign_three, jIdx_three, neg_one_smul]

/-- Pseudo-orthonormality of the left-invariant frame `{X₀, X₁, X₂, X₃}` everywhere on `G`. -/
theorem lieGroupNordenStructure_metric_frameField
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j : Fin 4) :
    (lieGroupNordenStructure X).metric x (frameField X i x) (frameField X j x) =
      if i = j then nordenSign i else 0 := by
  rw [frameField_def, frameField_def, lieGroupNordenStructure_metric_mulInvariant,
    frameMetricBilin_basis]

/-- Diagonal metric pairing of the left-invariant frame fields. -/
theorem lieGroupNordenStructure_metric_frameField_self
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i : Fin 4) :
    (lieGroupNordenStructure X).metric x (frameField X i x) (frameField X i x) = nordenSign i := by
  simp [lieGroupNordenStructure_metric_frameField]

/-- Off-diagonal metric orthogonality of distinct left-invariant frame fields. -/
theorem lieGroupNordenStructure_metric_frameField_of_ne
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) {i j : Fin 4} (h : i ≠ j) :
    (lieGroupNordenStructure X).metric x (frameField X i x) (frameField X j x) = 0 := by
  simp [lieGroupNordenStructure_metric_frameField, h]

/-- The Levi-Civita identity on the left-invariant frame `{X₀, X₁, X₂, X₃}`:
`2 g(∇_{Xᵢ} Xⱼ, Xₖ) = g([Xᵢ, Xⱼ], Xₖ) + g([Xₖ, Xᵢ], Xⱼ) + g([Xₖ, Xⱼ], Xᵢ)`. -/
theorem two_mul_metric_cov_frameField
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j k : Fin 4) :
    let S := lieGroupNordenStructure X
    2 * S.metric x (S.cov (frameField X j) x (frameField X i x)) (frameField X k x) =
      S.metric x (mlieBracket I (frameField X i) (frameField X j) x) (frameField X k x) +
        S.metric x (mlieBracket I (frameField X k) (frameField X i) x) (frameField X j x) +
        S.metric x (mlieBracket I (frameField X k) (frameField X j) x) (frameField X i x) := by
  intro S; have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hk := S.isLeviCivitaConnection.two_apply_mulInvariantVectorField
    (lieGroupNordenStructure_metric_mulInvariant_eq_one X) (X i) (X j) (X k) x
  have hbr (a b c : Fin 4) :
      S.metric x (mlieBracket I (frameField X a) (frameField X b) x) (frameField X c x) =
        S.metric 1 ⁅X a, X b⁆ (X c) := by
    rw [show mlieBracket I (frameField X a) (frameField X b) =
        mulInvariantVectorField ⁅X a, X b⁆ from by
      rw [GroupLieAlgebra.bracket_def]; exact (mulInvariantVector_mlieBracket (X a) (X b)).symm]
    exact lieGroupNordenStructure_metric_mulInvariant_eq_one X x ⁅X a, X b⁆ (X c)
  have hskew : S.metric 1 ⁅X k, X j⁆ (X i) = -S.metric 1 ⁅X j, X k⁆ (X i) := by
    rw [show ⁅X k, X j⁆ = -⁅X j, X k⁆ from (lie_skew (X k) (X j)).symm, map_neg, neg_apply]
  change 2 * S.metric x (S.cov (mulInvariantVectorField (X j)) x
      (mulInvariantVectorField (X i) x)) (mulInvariantVectorField (X k) x) =
    S.metric x (mlieBracket I (frameField X i) (frameField X j) x) (frameField X k x) +
      S.metric x (mlieBracket I (frameField X k) (frameField X i) x) (frameField X j x) +
      S.metric x (mlieBracket I (frameField X k) (frameField X j) x) (frameField X i x)
  rw [hk, hbr i j k, hbr k i j, hbr k j i, hskew]; ring

/-- The Levi-Civita connection of `lieGroupNordenStructure X` on left-invariant vector fields is
left-invariant and generated by `frameNablaAlg X`. -/
theorem cov_mulInvariantVectorField_eq_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (a c : GroupLieAlgebra I G) (x : G) :
    (lieGroupNordenStructure X).cov (mulInvariantVectorField c) x (mulInvariantVectorField a x) =
      mulInvariantVectorField (frameNablaAlg X a c) x := by
  refine (lieGroupNordenStructure X).isLeviCivitaConnection.apply_mulInvariantVectorField_eq
    (lieGroupNordenStructure_metric_mulInvariant_eq_one X) (fun d ↦ ?_) x
  have hm (u v : GroupLieAlgebra I G) :
      (lieGroupNordenStructure X).metric 1 u v = frameMetricBilin X u v := by
    have h1 := lieGroupNordenStructure_metric_mulInvariant X u v 1
    simpa only [mulInvariantVectorField_one] using h1
  rw [hm, hm, hm, hm, two_mul_frameMetricBilin_frameNablaAlg,
    show ⁅d, c⁆ = -⁅c, d⁆ from (lie_skew d c).symm, map_neg, neg_apply]; ring

/-- Evaluation of the Levi-Civita connection on the left-invariant frame fields. -/
theorem cov_frameField_eq_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j : Fin 4) :
    (lieGroupNordenStructure X).cov (frameField X j) x (frameField X i x) =
      mulInvariantVectorField (frameNablaAlg X (X i) (X j)) x :=
  cov_mulInvariantVectorField_eq_frameNablaAlg X (X i) (X j) x

/-- Left-invariant curvature tensor formula on `lieGroupNordenStructure X` via `frameNablaAlg`. -/
theorem curvatureTensor_mulInvariantVectorField_eq_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (a b c : GroupLieAlgebra I G) (x : G) :
    (lieGroupNordenStructure X).cov.curvatureTensor x
        (mulInvariantVectorField a x) (mulInvariantVectorField b x)
        (mulInvariantVectorField c x) =
      mulInvariantVectorField
        (frameNablaAlg X a (frameNablaAlg X b c) -
          frameNablaAlg X b (frameNablaAlg X a c) - frameNablaAlg X ⁅a, b⁆ c) x :=
  TauCeti.Manifold.curvatureTensor_mulInvariantVectorField
    (frameNablaAlg X) (cov_mulInvariantVectorField_eq_frameNablaAlg X) a b c x

/-- Left-invariant curvature tensor formula on the frame fields `{X₀, X₁, X₂, X₃}`. -/
theorem curvatureTensor_frameField_eq_frameNablaAlg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j k : Fin 4) :
    (lieGroupNordenStructure X).cov.curvatureTensor x
        (frameField X i x) (frameField X j x) (frameField X k x) =
      mulInvariantVectorField
        (frameNablaAlg X (X i) (frameNablaAlg X (X j) (X k)) -
          frameNablaAlg X (X j) (frameNablaAlg X (X i) (X k)) -
          frameNablaAlg X ⁅X i, X j⁆ (X k)) x :=
  curvatureTensor_mulInvariantVectorField_eq_frameNablaAlg X (X i) (X j) (X k) x

/-- Lie-algebra formula for `2 F(Xᵢ, Xⱼ, Xₖ)` on `lieGroupNordenStructure X`. -/
theorem two_mul_tensorF_frameField_alg
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j k : Fin 4) :
    2 * (lieGroupNordenStructure X).tensorF x
        (frameField X i x) (frameField X j x) (frameField X k x) =
      frameMetricBilin X (⁅X i, frameAlmostComplex X (X j)⁆ - frameAlmostComplex X ⁅X i, X j⁆)
          (X k) +
        frameMetricBilin X (frameAlmostComplex X ⁅X k, X i⁆ - ⁅frameAlmostComplex X (X k), X i⁆)
          (X j) +
        frameMetricBilin X (⁅X k, frameAlmostComplex X (X j)⁆ - ⁅frameAlmostComplex X (X k), X j⁆)
          (X i) := by
  rw [lieGroupNordenStructure_def, frameField_def, frameField_def, frameField_def]
  exact Manifold.leftInvariantNordenStructure_two_mul_tensorF_mulInvariant
    (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X)
    (X i) (X j) (X k) x

/-- Left-invariant vector-field bracket formula for `2 F(Xᵢ, Xⱼ, Xₖ)`:
`2 Fᵢⱼₖ = g([Xᵢ, JXⱼ] - J[Xᵢ, Xⱼ], Xₖ) + g(J[Xₖ, Xᵢ] - [JXₖ, Xᵢ], Xⱼ) +`
`g([Xₖ, JXⱼ] - [JXₖ, Xⱼ], Xᵢ)`. -/
theorem two_mul_tensorF_frameField
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (x : G) (i j k : Fin 4) :
    let S := lieGroupNordenStructure X
    2 * S.tensorF x (frameField X i x) (frameField X j x) (frameField X k x) =
      S.metric x
          (mlieBracket I (frameField X i) (fun y ↦ S.J y (frameField X j y)) x -
            S.J x (mlieBracket I (frameField X i) (frameField X j) x)) (frameField X k x) +
        S.metric x
          (S.J x (mlieBracket I (frameField X k) (frameField X i) x) -
            mlieBracket I (fun y ↦ S.J y (frameField X k y)) (frameField X i) x)
          (frameField X j x) +
        S.metric x
          (mlieBracket I (frameField X k) (fun y ↦ S.J y (frameField X j y)) x -
            mlieBracket I (fun y ↦ S.J y (frameField X k y)) (frameField X j) x)
          (frameField X i x) := by
  intro S; have : LieGroup I 3 G := LieGroup.of_le (n := ∞) (by simp)
  have hJ (a : Fin 4) :
      (fun y ↦ S.J y (frameField X a y)) = mulInvariantVectorField (frameAlmostComplex X (X a)) :=
    funext fun y ↦ lieGroupNordenStructure_J_mulInvariant X (X a) y
  have hbr (u v : GroupLieAlgebra I G) :
      mlieBracket I (mulInvariantVectorField u) (mulInvariantVectorField v) =
        mulInvariantVectorField ⁅u, v⁆ := by
    rw [GroupLieAlgebra.bracket_def]; exact (mulInvariantVector_mlieBracket u v).symm
  have hsub (u v : GroupLieAlgebra I G) :
      mulInvariantVectorField u x - mulInvariantVectorField v x =
        mulInvariantVectorField (u - v) x := by
    rw [sub_eq_add_neg u v, ← neg_one_smul ℝ v, mulInvariantVectorField_add,
      mulInvariantVectorField_smul]
    simp [sub_eq_add_neg]
  rw [two_mul_tensorF_frameField_alg, hJ j, hJ k]; dsimp only [S]
  simp only [show ∀ a, frameField X a = mulInvariantVectorField (X a) from fun _ ↦ rfl,
    hbr, lieGroupNordenStructure_J_mulInvariant, hsub, lieGroupNordenStructure_metric_mulInvariant]

/-- Frame expansion of the Nijenhuis tensor: `N_x(Xᵢ, Xⱼ) = ∑ k, N_{ij}^k X_k(x)`. -/
theorem nijenhuis_frameField (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (x : G) (i j : Fin 4) :
    (lieGroupNordenStructure X).toAlmostComplex.nijenhuis x
        (frameField X i x) (frameField X j x) =
      ∑ k : Fin 4, nijenhuisComp X i j k • frameField X k x := by
  let a := ⁅frameAlmostComplex X (X i), frameAlmostComplex X (X j)⁆ - ⁅X i, X j⁆ -
    frameAlmostComplex X ⁅frameAlmostComplex X (X i), X j⁆ -
    frameAlmostComplex X ⁅X i, frameAlmostComplex X (X j)⁆
  have h1 : (lieGroupNordenStructure X).toAlmostComplex.nijenhuis x
      (frameField X i x) (frameField X j x) = mulInvariantVectorField a x := by
    rw [lieGroupNordenStructure_def, frameField_def, frameField_def]
    exact Manifold.leftInvariantNordenStructure_nijenhuis_mulInvariant
      (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X) (X i) (X j) x
  have ha : a = ∑ k : Fin 4, nijenhuisComp X i j k • X k := by
    conv_lhs => rw [← X.sum_repr a]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [nijenhuisComp_def]
  rw [h1, ha]; exact mulInvariantVectorField_sum_basis X _ x

/-- Component `θᵢ = θ(Xᵢ)` of the Lie 1-form of `lieGroupNordenStructure X`. -/
def thetaComp (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i : Fin 4) : ℝ :=
  (lieGroupNordenStructure X).leeFormTheta 1 (X i)
theorem thetaComp_def (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (i : Fin 4) :
    thetaComp X i = (lieGroupNordenStructure X).leeFormTheta 1 (X i) := by rfl

/-- Constancy of the Lie 1-form along the left-invariant frame: `θ_x(Xᵢ(x)) = θᵢ`. -/
theorem leeFormTheta_frameField (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    (x : G) (i : Fin 4) :
    (lieGroupNordenStructure X).leeFormTheta x (frameField X i x) = thetaComp X i := by
  rw [lieGroupNordenStructure_def, frameField_def, thetaComp_def, lieGroupNordenStructure_def]
  exact Manifold.leftInvariantNordenStructure_leeFormTheta_mulInvariant
    (frameAlmostComplex X) (frameMetricBilin X) (isNordenMetric_frameMetricBilin X)
    (frameNablaAlg X) (fun a c y ↦ by
      rw [← lieGroupNordenStructure_def]
      exact cov_mulInvariantVectorField_eq_frameNablaAlg X a c y) (X i) x

/-- General structure-constant formula for `thetaComp X s`. -/
theorem thetaComp_eq (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) (s : Fin 4) :
    thetaComp X s =
      (1 / 2 : ℝ) * ∑ i : Fin 4,
        (nordenSign s * structConst X i (jIdx i) s - nordenSign i * structConst X s i (jIdx i) +
          nordenSign i * structConst X s (jIdx i) i -
          2 * jSign s * structConst X (jIdx s) i i) := by
  let S := lieGroupNordenStructure X
  rw [thetaComp_def, S.leeFormTheta_eq_sum_pseudoOrthonormal 1 (frameBasisAt X 1)
    nordenSign nordenSign_sq (fun i j ↦ by
      rw [frameBasisAt_apply, frameBasisAt_apply]
      exact lieGroupNordenStructure_metric_frameField X 1 i j) (X s)]
  have hterm (i : Fin 4) :
      2 * (nordenSign i * S.tensorF 1 (frameBasisAt X 1 i) (frameBasisAt X 1 i) (X s)) =
        nordenSign s * structConst X i (jIdx i) s - nordenSign i * structConst X s i (jIdx i) +
          nordenSign i * structConst X s (jIdx i) i -
          2 * jSign s * structConst X (jIdx s) i i := by
    rw [frameBasisAt_apply, show X s = frameField X s 1 from (frameField_one X s).symm,
      show 2 * (nordenSign i * S.tensorF 1 (frameField X i 1) (frameField X i 1)
          (frameField X s 1)) =
        nordenSign i * (2 * S.tensorF 1 (frameField X i 1) (frameField X i 1)
          (frameField X s 1)) by ring,
      two_mul_tensorF_frameField_alg, frameAlmostComplex_apply_basis,
      frameAlmostComplex_apply_basis]
    simp only [smul_lie, lie_smul, lie_self, map_zero, sub_zero, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    rw [frameMetricBilin_frameAlmostComplex_basis_right]
    simp only [frameMetricBilin_apply_basis_right, ← structConst_def]
    have h1 : nordenSign i * jSign i = 1 := by
      rw [← jSign_eq_nordenSign]; simpa only [sq] using jSign_sq i
    linear_combination (nordenSign s * structConst X i (jIdx i) s +
      nordenSign i * structConst X s (jIdx i) i) * h1 -
      2 * jSign s * structConst X (jIdx s) i i * nordenSign_mul_self i
  have hsum : 2 * (∑ i : Fin 4, nordenSign i *
      S.tensorF 1 (frameBasisAt X 1 i) (frameBasisAt X 1 i) (X s)) =
      ∑ i : Fin 4, (nordenSign s * structConst X i (jIdx i) s -
        nordenSign i * structConst X s i (jIdx i) + nordenSign i * structConst X s (jIdx i) i -
        2 * jSign s * structConst X (jIdx s) i i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  linarith

theorem thetaComp_zero (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    thetaComp X 0 = 2 * structConst X 0 2 0 - structConst X 0 1 3 + structConst X 0 3 1 +
      structConst X 1 2 1 - structConst X 2 3 3 := by
  rw [thetaComp_eq, Fin.sum_univ_four]
  simp only [nordenSign_zero, nordenSign_one, nordenSign_two, nordenSign_three, jIdx_zero, jIdx_one,
    jIdx_two, jIdx_three, jSign_zero, structConst_self]
  rw [structConst_skew X 2 0 0, structConst_skew X 3 1 0, structConst_skew X 2 1 1]; ring

theorem thetaComp_one (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    thetaComp X 1 = 2 * structConst X 1 3 1 + structConst X 0 1 2 + structConst X 0 3 0 +
      structConst X 1 2 0 + structConst X 2 3 2 := by
  rw [thetaComp_eq, Fin.sum_univ_four]
  simp only [nordenSign_zero, nordenSign_one, nordenSign_two, nordenSign_three, jIdx_zero, jIdx_one,
    jIdx_two, jIdx_three, jSign_one, structConst_self]
  rw [structConst_skew X 3 1 1, structConst_skew X 2 0 1, structConst_skew X 1 0 2,
    structConst_skew X 3 0 0, structConst_skew X 3 2 2]; ring

theorem thetaComp_two (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    thetaComp X 2 = 2 * structConst X 0 2 2 + structConst X 0 1 1 + structConst X 0 3 3 +
      structConst X 1 2 3 + structConst X 2 3 1 := by
  rw [thetaComp_eq, Fin.sum_univ_four]
  simp only [nordenSign_zero, nordenSign_one, nordenSign_two, nordenSign_three, jIdx_zero, jIdx_one,
    jIdx_two, jIdx_three, jSign_two, structConst_self]
  rw [structConst_skew X 2 0 2, structConst_skew X 3 1 2, structConst_skew X 2 1 3]; ring

theorem thetaComp_three (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    thetaComp X 3 = 2 * structConst X 1 3 3 - structConst X 0 1 0 + structConst X 0 3 2 +
      structConst X 1 2 2 - structConst X 2 3 0 := by
  rw [thetaComp_eq, Fin.sum_univ_four]
  simp only [nordenSign_zero, nordenSign_one, nordenSign_two, nordenSign_three, jIdx_zero, jIdx_one,
    jIdx_two, jIdx_three, jSign_three, structConst_self]
  rw [structConst_skew X 3 1 3, structConst_skew X 2 0 3, structConst_skew X 1 0 0,
    structConst_skew X 3 0 2, structConst_skew X 3 2 0]; ring

/-- `N_{01}^k` are the essential components of the Nijenhuis tensor: `N = 0` everywhere on `G`
if and only if `N_{01}^k = 0` for all `k : Fin 4`. -/
theorem nijenhuis_eq_zero_iff_nijenhuisComp_01
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (lieGroupNordenStructure X).toAlmostComplex.nijenhuis = 0 ↔
      ∀ k : Fin 4, nijenhuisComp X 0 1 k = 0 := by
  let S := lieGroupNordenStructure X; constructor
  · intro h k
    have h1 := DFunLike.congr_fun
      (DFunLike.congr_fun (congrFun h 1) (frameField X 0 1)) (frameField X 1 1)
    rw [nijenhuis_frameField] at h1; simp only [Pi.zero_apply, zero_apply, frameField_one] at h1
    have hr := congrArg (X.coord k) h1
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, Module.Basis.coord_apply, X.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hr
    exact hr
  · intro h
    have h01 (x : G) : S.toAlmostComplex.nijenhuis x (frameField X 0 x) (frameField X 1 x) = 0 := by
      rw [nijenhuis_frameField]; exact Finset.sum_eq_zero fun k _ ↦ by rw [h k, zero_smul]
    have hframe (x : G) (i j : Fin 4) :
        (lieGroupNordenStructure X).toAlmostComplex.nijenhuis x
          (frameField X i x) (frameField X j x) = 0 := by
      have hJ0 : frameField X 2 x = S.J x (frameField X 0 x) :=
        (lieGroupNordenStructure_J_frameField_zero X x).symm
      have hJ1 : frameField X 3 x = S.J x (frameField X 1 x) :=
        (lieGroupNordenStructure_J_frameField_one X x).symm
      have hself (u : TangentSpace I x) : S.toAlmostComplex.nijenhuis x u u = 0 :=
        S.toAlmostComplex.nijenhuis_self u
      have hswap {u v : TangentSpace I x} (huv : S.toAlmostComplex.nijenhuis x u v = 0) :
          S.toAlmostComplex.nijenhuis x v u = 0 := by
        rw [S.toAlmostComplex.nijenhuis_antisymm, huv, neg_zero]
      have hselfJ (u : TangentSpace I x) : S.toAlmostComplex.nijenhuis x u (S.J x u) = 0 := by
        change S.toAlmostComplex.nijenhuis x u (S.toAlmostComplex x u) = 0
        rw [S.toAlmostComplex.nijenhuis_apply_right, hself]; simp
      have h03 : S.toAlmostComplex.nijenhuis x (frameField X 0 x) (frameField X 3 x) = 0 := by
        rw [hJ1]; change S.toAlmostComplex.nijenhuis x _ (S.toAlmostComplex x _) = 0
        rw [S.toAlmostComplex.nijenhuis_apply_right, h01 x]; simp
      have h21 : S.toAlmostComplex.nijenhuis x (frameField X 2 x) (frameField X 1 x) = 0 := by
        rw [hJ0]; change S.toAlmostComplex.nijenhuis x (S.toAlmostComplex x _) _ = 0
        rw [S.toAlmostComplex.nijenhuis_apply_left, h01 x]; simp
      have h23 : S.toAlmostComplex.nijenhuis x (frameField X 2 x) (frameField X 3 x) = 0 := by
        rw [hJ0, hJ1]
        change S.toAlmostComplex.nijenhuis x (S.toAlmostComplex x _) (S.toAlmostComplex x _) = 0
        rw [S.toAlmostComplex.nijenhuis_apply_both, h01 x, neg_zero]
      have h02 : S.toAlmostComplex.nijenhuis x (frameField X 0 x) (frameField X 2 x) = 0 := by
        rw [hJ0]; exact hselfJ _
      have h13 : S.toAlmostComplex.nijenhuis x (frameField X 1 x) (frameField X 3 x) = 0 := by
        rw [hJ1]; exact hselfJ _
      fin_cases i <;> fin_cases j <;> first
        | exact hself _ | exact h01 x | exact hswap (h01 x) | exact h02 | exact hswap h02
        | exact h03 | exact hswap h03 | exact h21 | exact hswap h21 | exact h13
        | exact hswap h13 | exact h23 | exact hswap h23
    ext x u v
    rw [← (frameBasisAt X x).sum_repr u, ← (frameBasisAt X x).sum_repr v]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, frameBasisAt_apply, hframe, smul_zero, Finset.sum_const_zero,
      Pi.zero_apply, zero_apply]

/-- Vanishing of the Lie 1-form `θ` everywhere on `G` is equivalent to vanishing of its four
frame components `thetaComp X i`. -/
theorem leeFormTheta_eq_zero_iff_thetaComp (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (∀ x : G, (lieGroupNordenStructure X).leeFormTheta x = 0) ↔
      ∀ i : Fin 4, thetaComp X i = 0 := by
  constructor
  · intro h i; rw [thetaComp_def, h 1, LinearMap.zero_apply]
  · intro h x; ext v; rw [← (frameBasisAt X x).sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, frameBasisAt_apply,
      leeFormTheta_frameField, h, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

private lemma forall_fin_four_iff (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Characterization of 4-dimensional left-invariant special complex manifolds with Norden
metric (`𝒲₂`) in terms of `IsSpecialComplexStructConst`. -/
theorem isW2_lieGroupNordenStructure_iff (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (lieGroupNordenStructure X).IsW2 ↔ IsSpecialComplexStructConst X := by
  rw [(lieGroupNordenStructure X).isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero,
    nijenhuis_eq_zero_iff_nijenhuisComp_01, leeFormTheta_eq_zero_iff_thetaComp,
    forall_fin_four_iff, forall_fin_four_iff, nijenhuisComp_01_0, nijenhuisComp_01_1,
    nijenhuisComp_01_2, nijenhuisComp_01_3, thetaComp_zero, thetaComp_one, thetaComp_two,
    thetaComp_three, isSpecialComplexStructConst_iff]
  exact ⟨fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩⟩

/-- Direct structure-constant characterization of 4-dimensional left-invariant special complex
manifolds with Norden metric (`𝒲₂`). -/
theorem isW2_lieGroupNordenStructure_iff_structConst
    (X : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G)) :
    (lieGroupNordenStructure X).IsW2 ↔
      (structConst X 0 2 0 = structConst X 0 1 3 - structConst X 1 2 1 ∧
        structConst X 0 1 3 - structConst X 1 2 1 = structConst X 2 3 3 - structConst X 0 3 1) ∧
      (structConst X 0 2 2 = -(structConst X 0 1 1 + structConst X 1 2 3) ∧
        -(structConst X 0 1 1 + structConst X 1 2 3) =
          -(structConst X 0 3 3 + structConst X 2 3 1)) ∧
      (structConst X 1 3 3 = structConst X 0 1 0 - structConst X 0 3 2 ∧
        structConst X 0 1 0 - structConst X 0 3 2 = structConst X 2 3 0 - structConst X 1 2 2) ∧
      (structConst X 1 3 1 = -(structConst X 0 1 2 + structConst X 0 3 0) ∧
        -(structConst X 0 1 2 + structConst X 0 3 0) =
          -(structConst X 1 2 0 + structConst X 2 3 2)) :=
  (isW2_lieGroupNordenStructure_iff X).trans (isSpecialComplexStructConst_iff X)

end LieGroupNordenManifold

end Papers.arxiv_1104_5349

end
