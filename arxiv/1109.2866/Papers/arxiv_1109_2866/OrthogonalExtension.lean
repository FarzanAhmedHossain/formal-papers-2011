module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Edson Sampaio,
   "Extensão de aplicações na esfera de um espaço vetorial com produto interno",
   arXiv:1109.2866 (v2), https://arxiv.org/abs/1109.2866.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1109_2866.SphereLocalIsometry
public import Papers.arxiv_1109_2866.LinearExtension
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Orthogonal Extension of Differentiable Local Isometries on Spheres

This file formalizes the finite-dimensional orthogonal extension corollary from Section 2 of Jose
Edson Sampaio, *Extensão de aplicações na esfera de um espaço vetorial com produto interno*
(`arXiv:1109.2866v2`): for `1 ≤ n`, every differentiable self-map `φ` of the `n`-dimensional unit
sphere `Sⁿ` whose differential `dφ` preserves the round Riemannian inner product on every tangent
space is the restriction of an orthogonal transformation `F ∈ O(n + 1)`.

Following the paper's proof directly, we combine the local-to-global inner-product preservation
lemma (`Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank` and
`Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`) with the radial linear-isometry
extension theorem (`Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`),
upgrade the resulting linear isometry `E →ₗᵢ[ℝ] E` in finite dimension `n + 1` to a linear
isometric equivalence `E ≃ₗᵢ[ℝ] E`, and on `EuclideanSpace ℝ (Fin (n + 1))` realize it as a unique
matrix in `Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. We also prove the full bidirectional
characterization, show sharpness of `1 ≤ n` at `n = 0`, and construct an explicit non-identity,
non-antipodal coordinate-swap witness on the `2`-sphere `S²` (`n = 2`).

## Main declarations

* `Papers.arxiv_1109_2866.mdifferentiable_unitSphereEquiv`,
  `Papers.arxiv_1109_2866.inner_mfderiv_unitSphereEquiv`: the unit-sphere equivalence induced by
  any linear isometric equivalence between finite-dimensional real inner product spaces is
  differentiable and its differential preserves the round inner product on every tangent space.
* `exists_unique_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq`,
  `exists_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq`,
  `mdifferentiable_and_mfderiv_inner_eq_iff_exists_linearIsometryEquiv`:
  existence, uniqueness, and bidirectional characterization of the ambient linear isometric
  equivalence `E ≃ₗᵢ[ℝ] E` extending a differentiable tangentially inner-product-preserving
  self-map of `Metric.sphere (0 : E) 1` when `Module.finrank ℝ E = n + 1` and `1 ≤ n`.
* `Papers.arxiv_1109_2866.exists_orthogonalGroup_unitSphereEquiv_eq`,
  `Papers.arxiv_1109_2866.exists_unique_orthogonalGroup_unitSphereEquiv_eq`: existence and
  uniqueness of `F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ` whose unit-sphere restriction equals
  `φ` (`1 ≤ n`).
* `Papers.arxiv_1109_2866.exists_mem_orthogonalGroup_toEuclideanLin_eq`,
  `Papers.arxiv_1109_2866.exists_unique_mem_orthogonalGroup_toEuclideanLin_eq`: explicit matrix
  membership and `Matrix.toEuclideanLin` restriction formulations on
  `EuclideanSpace ℝ (Fin (n + 1))`.
* `Papers.arxiv_1109_2866.mdifferentiable_and_mfderiv_inner_eq_iff_exists_orthogonalGroup`: for
  `1 ≤ n`, a self-map of `Sⁿ` is differentiable with inner-product-preserving differential if and
  only if it is the restriction of an element of `O(n + 1)`.
* `Papers.arxiv_1109_2866.exists_mdifferentiable_sphere_zero_not_exists_orthogonalGroup`:
  boundary counterexample on `S⁰` (`n = 0`) showing that `1 ≤ n` is sharp.
* `Papers.arxiv_1109_2866.exists_nontrivial_sphere_two_orthogonal_extension_witness`:
  non-identity, non-antipodal witness on `S²` (`n = 2`) jointly inhabiting the hypotheses and
  unique `O(3)` extension conclusion.

## Source correspondence

* Section 2, `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-134`):
  `Papers.arxiv_1109_2866.exists_orthogonalGroup_unitSphereEquiv_eq`,
  `Papers.arxiv_1109_2866.exists_unique_orthogonalGroup_unitSphereEquiv_eq`,
  `Papers.arxiv_1109_2866.exists_mem_orthogonalGroup_toEuclideanLin_eq`,
  `Papers.arxiv_1109_2866.mdifferentiable_and_mfderiv_inner_eq_iff_exists_orthogonalGroup`, and
  the coordinate-free finite-dimensional version
  `exists_unique_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq`
  (with the tacit connectedness dimension bound `1 ≤ n` inherited from `Lema 1.1` / Lemma 1.1 made
  explicit and shown sharp at `n = 0` by
  `exists_mdifferentiable_sphere_zero_not_exists_orthogonalGroup`).
-/

public section

open scoped Bundle Manifold

namespace Papers.arxiv_1109_2866

private lemma coe_unitSphereEquiv_eq_unitSphereMap {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module ℝ E] [Module ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    ⇑e.unitSphereEquiv = e.toLinearIsometry.unitSphereMap :=
  funext fun x ↦ Subtype.ext ((e.coe_unitSphereEquiv_apply x).trans
    (e.toLinearIsometry.coe_unitSphereMap_apply x).symm)

section LinearIsometryEquivSphere

open Metric Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
  [Fact (finrank ℝ F = m + 1)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- Restricting a linear isometric equivalence `e : F ≃ₗᵢ[ℝ] E` between finite-dimensional real
inner product spaces to their unit spheres yields a differentiable map of manifolds. -/
theorem mdifferentiable_unitSphereEquiv (e : F ≃ₗᵢ[ℝ] E) :
    MDifferentiable (𝓡 m) (𝓡 n) e.unitSphereEquiv := by
  rw [coe_unitSphereEquiv_eq_unitSphereMap]
  exact mdifferentiable_unitSphereMap e.toLinearIsometry

/-- The manifold differential of `e.unitSphereEquiv` preserves the round Riemannian inner product
on every tangent space. -/
theorem inner_mfderiv_unitSphereEquiv (e : F ≃ₗᵢ[ℝ] E)
    (p : sphere (0 : F) 1) (v w : TangentSpace (𝓡 m) p) :
    inner ℝ (mfderiv (𝓡 m) (𝓡 n) e.unitSphereEquiv p v)
      (mfderiv (𝓡 m) (𝓡 n) e.unitSphereEquiv p w) = inner ℝ v w := by
  rw [coe_unitSphereEquiv_eq_unitSphereMap]
  exact inner_mfderiv_unitSphereMap e.toLinearIsometry p v w

end LinearIsometryEquivSphere

/-! ### Coordinate-free finite-dimensional sphere extension -/

section GeneralFiniteDimensional

open Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`), coordinate-free form:
let `E` be an `(n + 1)`-dimensional real inner product space with `1 ≤ n` (making explicit the
paper's `ℕ = {1, 2, ...}` and connected-sphere convention). Every differentiable self-map `φ` of
the unit sphere `Metric.sphere (0 : E) 1` whose differential preserves the round Riemannian inner
product on every tangent space extends to a unique linear isometric equivalence `e : E ≃ₗᵢ[ℝ] E`
with `⇑e.unitSphereEquiv = φ`. -/
theorem exists_unique_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃! e : E ≃ₗᵢ[ℝ] E, ⇑e.unitSphereEquiv = φ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  have hpres : PreservesInner ℝ φ := preservesInner_of_mfderiv_inner_eq_of_finrank hn hφ hdφ
  obtain ⟨F, hF, hF_uniq⟩ := exists_unique_linearIsometry_unitSphereMap_eq hpres
  refine ⟨F.toLinearIsometryEquiv rfl, ?_, fun e he ↦ ?_⟩
  · ext x
    simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometry.toLinearIsometryEquiv_apply, ← LinearIsometry.coe_unitSphereMap_apply] using
      congrArg Subtype.val (congrFun hF x)
  · have he_map : e.toLinearIsometry.unitSphereMap = φ := by
      ext x
      simpa only [LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        ← LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
        congrArg Subtype.val (congrFun he x)
    have heF : e.toLinearIsometry = F := hF_uniq e.toLinearIsometry he_map
    ext v
    simpa only [LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.toLinearIsometryEquiv_apply] using DFunLike.congr_fun heF v

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`), coordinate-free form:
let `E` be an `(n + 1)`-dimensional real inner product space with `1 ≤ n`. Every differentiable
self-map `φ` of `Metric.sphere (0 : E) 1` whose differential preserves the round inner product on
every tangent space arises as `⇑e.unitSphereEquiv` for some `e : E ≃ₗᵢ[ℝ] E`. -/
theorem exists_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ⇑e.unitSphereEquiv = φ :=
  (exists_unique_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq hn hφ hdφ).exists

/-- For an `(n + 1)`-dimensional real inner product space `E` with `1 ≤ n`, a self-map `φ` of
`Metric.sphere (0 : E) 1` is differentiable with inner-product-preserving differential on every
tangent space if and only if `φ = ⇑e.unitSphereEquiv` for some `e : E ≃ₗᵢ[ℝ] E`. -/
theorem mdifferentiable_and_mfderiv_inner_eq_iff_exists_linearIsometryEquiv (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1} :
    (MDifferentiable (𝓡 n) (𝓡 n) φ ∧
      ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) ↔
      ∃ e : E ≃ₗᵢ[ℝ] E, ⇑e.unitSphereEquiv = φ :=
  ⟨fun ⟨hφ, hdφ⟩ ↦ exists_linearIsometryEquiv_unitSphereEquiv_eq_of_mfderiv_inner_eq hn hφ hdφ,
    fun ⟨e, he⟩ ↦ he ▸ ⟨mdifferentiable_unitSphereEquiv e, inner_mfderiv_unitSphereEquiv e⟩⟩

end GeneralFiniteDimensional

/-! ### Orthogonal-group extension on canonical Euclidean unit spheres -/

section EuclideanOrthogonalExtension

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`): every differentiable
self-map `φ` of the `n`-dimensional Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` (`1 ≤ n`) whose differential preserves the
round Riemannian inner product on every tangent space is the unit-sphere restriction of an
orthogonal matrix `F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem exists_orthogonalGroup_unitSphereEquiv_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃ F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      ⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ := by
  have hpres : PreservesInner ℝ φ := preservesInner_of_mfderiv_inner_eq hn hφ hdφ
  obtain ⟨L, hL⟩ := (exists_unique_linearIsometry_unitSphereMap_eq hpres).exists
  obtain ⟨F, hF⟩ :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (L.toLinearIsometryEquiv rfl)
  refine ⟨F, ?_⟩
  rw [hF]
  funext x
  apply Subtype.ext
  simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    LinearIsometry.toLinearIsometryEquiv_apply, ← LinearIsometry.coe_unitSphereMap_apply] using
    congrArg Subtype.val (congrFun hL x)

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`): every differentiable
self-map `φ` of the `n`-dimensional Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` (`1 ≤ n`) whose differential preserves the
round Riemannian inner product on every tangent space extends to a unique orthogonal matrix
`F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ` with
`⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ`. -/
theorem exists_unique_orthogonalGroup_unitSphereEquiv_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃! F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      ⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ := by
  obtain ⟨F, hF⟩ := exists_orthogonalGroup_unitSphereEquiv_eq hn hφ hdφ
  refine ⟨F, hF, fun G hG ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_injective ?_⟩
  have hlin :
      (Matrix.UnitaryGroup.toLinearIsometryEquiv G).toLinearIsometry.toLinearMap =
        (Matrix.UnitaryGroup.toLinearIsometryEquiv F).toLinearIsometry.toLinearMap := by
    refine TauCeti.LinearMap.eq_of_eqOn_unitSphere fun v hv ↦ ?_
    have hv_eq :
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv G).unitSphereEquiv ⟨v, hv⟩ :
          EuclideanSpace ℝ (Fin (n + 1))) =
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv ⟨v, hv⟩ :
          EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [hG, hF]
    simpa only [LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply] using hv_eq
  exact LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun hlin x

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`), matrix-membership form:
for `1 ≤ n`, every differentiable self-map `φ` of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` whose differential preserves the round inner
product on every tangent space agrees on the unit sphere with `Matrix.toEuclideanLin F` for some
matrix `F ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem exists_mem_orthogonalGroup_toEuclideanLin_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃ F ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Matrix.toEuclideanLin F (x : EuclideanSpace ℝ (Fin (n + 1))) =
          (φ x : EuclideanSpace ℝ (Fin (n + 1))) := by
  obtain ⟨F, hF⟩ := exists_orthogonalGroup_unitSphereEquiv_eq hn hφ hdφ
  refine ⟨(F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), F.2, fun x ↦ ?_⟩
  have hx : ((Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv x :
      EuclideanSpace ℝ (Fin (n + 1))) = (φ x : EuclideanSpace ℝ (Fin (n + 1))) :=
    congrArg Subtype.val (congrFun hF x)
  simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply] using hx

/-- `Corolário 2.2` / Corollary 2.2 (`Isometry_in_sphere.tex:129-131`), unique matrix-membership
form: for `1 ≤ n`, every differentiable self-map `φ` of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` whose differential preserves the round inner
product on every tangent space agrees on the unit sphere with `Matrix.toEuclideanLin F` for a
unique matrix `F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` in
`Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem exists_unique_mem_orthogonalGroup_toEuclideanLin_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    ∃! F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      F ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Matrix.toEuclideanLin F (x : EuclideanSpace ℝ (Fin (n + 1))) =
          (φ x : EuclideanSpace ℝ (Fin (n + 1))) := by
  obtain ⟨F, hF, hF_uniq⟩ := exists_unique_orthogonalGroup_unitSphereEquiv_eq hn hφ hdφ
  refine ⟨(F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), ⟨F.2, fun x ↦ ?_⟩, ?_⟩
  · have hx : ((Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv x :
        EuclideanSpace ℝ (Fin (n + 1))) = (φ x : EuclideanSpace ℝ (Fin (n + 1))) :=
      congrArg Subtype.val (congrFun hF x)
    simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply] using hx
  · rintro G ⟨hG_mem, hG_eq⟩
    have hG_sub : (⟨G, hG_mem⟩ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) = F := by
      refine hF_uniq ⟨G, hG_mem⟩ ?_
      funext x
      apply Subtype.ext
      simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ← Matrix.toLpLin_apply] using hG_eq x
    exact congrArg Subtype.val hG_sub

/-- For `1 ≤ n`, a self-map `φ` of the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` is differentiable with differential
preserving the round Riemannian inner product on every tangent space if and only if it is the
unit-sphere restriction of some `F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem mdifferentiable_and_mfderiv_inner_eq_iff_exists_orthogonalGroup {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    (MDifferentiable (𝓡 n) (𝓡 n) φ ∧
      ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (v w : TangentSpace (𝓡 n) p),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) ↔
      ∃ F : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
        ⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ := by
  refine ⟨fun ⟨hφ, hdφ⟩ ↦ exists_orthogonalGroup_unitSphereEquiv_eq hn hφ hdφ, ?_⟩
  rintro ⟨F, rfl⟩
  rw [coe_unitSphereEquiv_eq_unitSphereMap]
  exact
    ⟨mdifferentiable_unitSphereMap (Matrix.UnitaryGroup.toLinearIsometryEquiv F).toLinearIsometry,
      inner_mfderiv_unitSphereMap (Matrix.UnitaryGroup.toLinearIsometryEquiv F).toLinearIsometry⟩

/-! ### Boundary sharpness at `n = 0` and non-degenerate witness on `S²` (`n = 2`) -/

/-- On the `0`-dimensional unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, there
exists a differentiable self-map whose differential preserves the round inner product on every
tangent space, yet which does not arise from any orthogonal matrix in
`Matrix.orthogonalGroup (Fin 1) ℝ`. This shows that the dimension bound `1 ≤ n` in
`exists_orthogonalGroup_unitSphereEquiv_eq` is sharp. -/
theorem exists_mdifferentiable_sphere_zero_not_exists_orthogonalGroup :
    ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      MDifferentiable (𝓡 0) (𝓡 0) φ ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (v w : TangentSpace (𝓡 0) p),
        inner ℝ (mfderiv (𝓡 0) (𝓡 0) φ p v) (mfderiv (𝓡 0) (𝓡 0) φ p w) = inner ℝ v w) ∧
      ¬ ∃ F : Matrix.orthogonalGroup (Fin 1) ℝ,
        ⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ := by
  obtain ⟨φ, hφ, hdφ, hnot_pres⟩ :=
    exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner
  refine ⟨φ, hφ, hdφ, ?_⟩
  rintro ⟨F, rfl⟩
  exact hnot_pres (preservesInner_unitSphereEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv F))

/-- On the `2`-dimensional Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`,
swapping coordinates `0` and `1` induces a concrete non-identity, non-antipodal differentiable
self-map `φ` whose differential preserves the round inner product on every tangent space and which
extends to a unique orthogonal matrix `F : Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem exists_nontrivial_sphere_two_orthogonal_extension_witness :
    ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ ≠ id ∧
      φ ≠ (fun x ↦ -x) ∧
      MDifferentiable (𝓡 2) (𝓡 2) φ ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (v w : TangentSpace (𝓡 2) p),
        inner ℝ (mfderiv (𝓡 2) (𝓡 2) φ p v) (mfderiv (𝓡 2) (𝓡 2) φ p w) = inner ℝ v w) ∧
      ∃! F : Matrix.orthogonalGroup (Fin 3) ℝ,
        ⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv F).unitSphereEquiv = φ := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⇑e.unitSphereEquiv
  have hφ : MDifferentiable (𝓡 2) (𝓡 2) φ := mdifferentiable_unitSphereEquiv e
  have hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (v w : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) φ p v) (mfderiv (𝓡 2) (𝓡 2) φ p w) = inner ℝ v w :=
    inner_mfderiv_unitSphereEquiv e
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hφ_e₀ : (φ e₀ : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 1 := by
    simp only [φ, e, e₀, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      EuclideanSpace.piLpCongrLeft_single, Equiv.swap_apply_left]
  have hne_id : φ ≠ id := by
    intro h
    have heq : (φ e₀ : EuclideanSpace ℝ (Fin 3)) 0 = (e₀ : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 3)) 0) (congrFun h e₀)
    rw [hφ_e₀] at heq
    simp [e₀] at heq
  have hne_neg : φ ≠ (fun x ↦ -x) := by
    intro h
    have heq : (φ e₀ : EuclideanSpace ℝ (Fin 3)) 0 =
        ((-e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 3)) 0) (congrFun h e₀)
    rw [hφ_e₀] at heq
    simp [e₀] at heq
  exact ⟨φ, hne_id, hne_neg, hφ, hdφ,
    exists_unique_orthogonalGroup_unitSphereEquiv_eq (by decide : 1 ≤ 2) hφ hdφ⟩

end EuclideanOrthogonalExtension

end Papers.arxiv_1109_2866
