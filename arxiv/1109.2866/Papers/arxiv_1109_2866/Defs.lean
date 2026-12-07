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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Linear Isometries and Inner-Product-Preserving Maps on Spheres

This file formalizes the foundational definitions from Section 1 of Jose Edson Sampaio,
*Extensão de aplicações na esfera de um espaço vetorial com produto interno* (`arXiv:1109.2866v2`),
together with their algebraic, metric, and inner-product interfaces.

Given seminormed `𝕜`-modules `E` and `F`, `Papers.arxiv_1109_2866.IsLinearIsometry 𝕜 f`
expresses that a map `f : E → F` is `𝕜`-linear and preserves norms of differences
`‖f x - f y‖ = ‖x - y‖`, bridging unbundled maps `E → F`, bundled linear maps `E →ₗ[𝕜] F`, and
bundled linear isometries `E →ₗᵢ[𝕜] F`. Given subsets `A : Set E` and `B : Set F` of `𝕜`-inner
product spaces, `Papers.arxiv_1109_2866.PreservesInner 𝕜 f` expresses that `f : A → B` preserves
the inner product `⟪(f x : F), (f y : F)⟫_𝕜 = ⟪(x : E), (y : E)⟫_𝕜` for all `x, y : A`; the unit
sphere is represented canonically by `Metric.sphere (0 : E) 1`.

## Main declarations

* `Papers.arxiv_1109_2866.IsLinearIsometry`: predicate that `f : E → F` is `𝕜`-linear and
  satisfies `‖f x - f y‖ = ‖x - y‖` for all `x, y : E`.
* `Papers.arxiv_1109_2866.IsLinearIsometry.toLinearIsometry`: upgrades a proof of
  `IsLinearIsometry 𝕜 f` to a bundled `E →ₗᵢ[𝕜] F` with underlying function `f`.
* `Papers.arxiv_1109_2866.linearMap_isLinearIsometry_iff`: for `f : E →ₗ[𝕜] F`,
  `IsLinearIsometry 𝕜 f` holds if and only if `∀ x y : E, ‖f x - f y‖ = ‖x - y‖`.
* `Papers.arxiv_1109_2866.PreservesInner`: predicate that `f : A → B` between subsets of
  `𝕜`-inner product spaces preserves inner products.
* `Papers.arxiv_1109_2866.PreservesInner.isometry`: every inner-product-preserving map between
  subsets of inner product spaces is a metric isometry.
* `Papers.arxiv_1109_2866.preservesInner_unitSphereMap`,
  `Papers.arxiv_1109_2866.preservesInner_unitSphereEquiv`: restrictions of linear isometries and
  linear isometric equivalences to `Metric.sphere (0 : E) 1` preserve inner products.
* `Papers.arxiv_1109_2866.norm_add_one_sub_eq_and_not_isLinearIsometry`,
  `Papers.arxiv_1109_2866.isLinearIsometry_neg_real`,
  `Papers.arxiv_1109_2866.preservesInner_neg_unitSphere_euclideanTwo`,
  `Papers.arxiv_1109_2866.not_preservesInner_const_unitSphere_euclideanTwo`: positive and negative
  benchmark checks on `ℝ` and on the unit circle in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Section 1, `Definição 1.1` / Definition 1.1 (`Isometry_in_sphere.tex:63-65`):
  `Papers.arxiv_1109_2866.IsLinearIsometry` and
  `Papers.arxiv_1109_2866.linearMap_isLinearIsometry_iff`.
* Section 1, `Definição 1.2` / Definition 1.2 (`Isometry_in_sphere.tex:66-68`):
  `Papers.arxiv_1109_2866.PreservesInner`.
* Section 1, `Definição 1.3` / Definition 1.3 (`Isometry_in_sphere.tex:69-71`):
  represented canonically by Mathlib's `Metric.sphere (0 : E) 1` together with
  `LinearIsometry.unitSphereMap` and `LinearIsometryEquiv.unitSphereEquiv`.
-/

public section

namespace Papers.arxiv_1109_2866

/-! ### Linear isometries as unbundled maps -/

/-- `Definição 1.1` / Definition 1.1 (`Isometry_in_sphere.tex:63-65`): a map `f : E → F` between
seminormed `𝕜`-modules is a `𝕜`-linear isometry if `f` is `𝕜`-linear and preserves norms of
differences `‖f x - f y‖ = ‖x - y‖` for all `x, y : E`. -/
def IsLinearIsometry (𝕜 : Type*) {E F : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]
    (f : E → F) : Prop :=
  IsLinearMap 𝕜 f ∧ ∀ x y : E, ‖f x - f y‖ = ‖x - y‖

section Seminormed

variable {𝕜 E F G : Type*} [Semiring 𝕜]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]

theorem isLinearIsometry_def {f : E → F} :
    IsLinearIsometry 𝕜 f ↔ IsLinearMap 𝕜 f ∧ ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ :=
  Iff.rfl

theorem isLinearIsometry_iff {f : E → F} :
    IsLinearIsometry 𝕜 f ↔ IsLinearMap 𝕜 f ∧ ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ :=
  Iff.rfl

/-- Extract `𝕜`-linearity from `IsLinearIsometry 𝕜 f`. -/
theorem IsLinearIsometry.isLinearMap {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    IsLinearMap 𝕜 f :=
  hf.1

/-- A `𝕜`-linear isometry preserves norms of differences. -/
theorem IsLinearIsometry.norm_sub_eq {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x y : E) :
    ‖f x - f y‖ = ‖x - y‖ :=
  hf.2 x y

/-- A `𝕜`-linear isometry preserves addition. -/
theorem IsLinearIsometry.map_add {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x y : E) :
    f (x + y) = f x + f y :=
  hf.isLinearMap.map_add x y

/-- A `𝕜`-linear isometry preserves scalar multiplication. -/
theorem IsLinearIsometry.map_smul {f : E → F} (hf : IsLinearIsometry 𝕜 f) (c : 𝕜) (x : E) :
    f (c • x) = c • f x :=
  hf.isLinearMap.map_smul c x

/-- A `𝕜`-linear isometry maps `0` to `0`. -/
theorem IsLinearIsometry.map_zero {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    f 0 = 0 :=
  hf.isLinearMap.map_zero

/-- A `𝕜`-linear isometry commutes with negation. -/
theorem IsLinearIsometry.map_neg {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x : E) :
    f (-x) = -f x :=
  hf.isLinearMap.map_neg x

/-- A `𝕜`-linear isometry preserves subtraction. -/
theorem IsLinearIsometry.map_sub {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x y : E) :
    f (x - y) = f x - f y :=
  hf.isLinearMap.map_sub x y

/-- A `𝕜`-linear isometry preserves norms. -/
theorem IsLinearIsometry.norm_map {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x : E) :
    ‖f x‖ = ‖x‖ := by
  simpa [hf.map_zero] using hf.norm_sub_eq x 0

/-- A `𝕜`-linear isometry preserves distances. -/
theorem IsLinearIsometry.dist_eq {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x y : E) :
    dist (f x) (f y) = dist x y := by
  simp only [dist_eq_norm, hf.norm_sub_eq]

/-- Every `𝕜`-linear isometry is a metric isometry. -/
theorem IsLinearIsometry.isometry {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    Isometry f :=
  Isometry.of_dist_eq hf.dist_eq

/-- Every `𝕜`-linear isometry is continuous. -/
theorem IsLinearIsometry.continuous {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    Continuous f :=
  hf.isometry.continuous

/-- Bundle an unbundled `𝕜`-linear isometry `f : E → F` as a `LinearIsometry` (`E →ₗᵢ[𝕜] F`). -/
def IsLinearIsometry.toLinearIsometry {f : E → F} (hf : IsLinearIsometry 𝕜 f) : E →ₗᵢ[𝕜] F where
  toLinearMap := hf.isLinearMap.mk' f
  norm_map' := hf.norm_map

@[scoped simp, scoped grind =]
theorem IsLinearIsometry.coe_toLinearIsometry {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    ⇑hf.toLinearIsometry = f :=
  (rfl)

theorem IsLinearIsometry.toLinearIsometry_apply {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x : E) :
    hf.toLinearIsometry x = f x :=
  (rfl)

/-- An unbundled map `f : E → F` satisfies `IsLinearIsometry 𝕜 f` if and only if it is the
underlying function of a bundled `LinearIsometry` `E →ₗᵢ[𝕜] F`. -/
theorem isLinearIsometry_iff_exists_linearIsometry {f : E → F} :
    IsLinearIsometry 𝕜 f ↔ ∃ L : E →ₗᵢ[𝕜] F, ⇑L = f :=
  ⟨fun hf ↦ ⟨hf.toLinearIsometry, rfl⟩,
    fun ⟨L, hL⟩ ↦ hL ▸ ⟨L.toLinearMap.isLinear, fun x y ↦ by rw [← map_sub, L.norm_map]⟩⟩

/-- The identity map on a seminormed `𝕜`-module is a `𝕜`-linear isometry. -/
protected theorem IsLinearIsometry.id : IsLinearIsometry 𝕜 (@id E) :=
  ⟨(LinearMap.id : E →ₗ[𝕜] E).isLinear, fun _ _ ↦ rfl⟩

/-- The composition of two `𝕜`-linear isometries is a `𝕜`-linear isometry. -/
theorem IsLinearIsometry.comp {g : F → G} {f : E → F}
    (hg : IsLinearIsometry 𝕜 g) (hf : IsLinearIsometry 𝕜 f) :
    IsLinearIsometry 𝕜 (g ∘ f) :=
  ⟨(hg.toLinearIsometry.toLinearMap.comp hf.toLinearIsometry.toLinearMap).isLinear,
    fun x y ↦ by simp only [Function.comp_apply, hg.norm_sub_eq, hf.norm_sub_eq]⟩

/-- Negation on a seminormed `𝕜`-module is a `𝕜`-linear isometry. -/
protected theorem IsLinearIsometry.neg : IsLinearIsometry 𝕜 (fun x : E ↦ -x) :=
  ⟨IsLinearMap.isLinearMap_neg, fun x y ↦ by rw [neg_sub_neg, norm_sub_rev]⟩

end Seminormed

section Normed

variable {𝕜 E F : Type*} [Semiring 𝕜]
variable [NormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module 𝕜 E] [Module 𝕜 F]

/-- Every `𝕜`-linear isometry out of a normed `𝕜`-module is injective. -/
theorem IsLinearIsometry.injective {f : E → F} (hf : IsLinearIsometry 𝕜 f) :
    Function.Injective f :=
  hf.isometry.injective

end Normed

section InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every `𝕜`-linear isometry between `𝕜`-inner product spaces preserves the inner product. -/
theorem IsLinearIsometry.inner_map_map {f : E → F} (hf : IsLinearIsometry 𝕜 f) (x y : E) :
    inner 𝕜 (f x) (f y) = inner 𝕜 x y :=
  hf.toLinearIsometry.inner_map_map x y

end InnerProduct

section LinearMapBridge

variable {𝕜 E F : Type*} [Semiring 𝕜]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module 𝕜 E] [Module 𝕜 F]

/-- `Definição 1.1` / Definition 1.1 (`Isometry_in_sphere.tex:63-65`): a `𝕜`-linear map
`f : E →ₗ[𝕜] F` is a `𝕜`-linear isometry if and only if `‖f x - f y‖ = ‖x - y‖` for all
`x, y : E`. -/
theorem linearMap_isLinearIsometry_iff (f : E →ₗ[𝕜] F) :
    IsLinearIsometry 𝕜 f ↔ ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ :=
  ⟨fun h ↦ h.norm_sub_eq, fun h ↦ ⟨f.isLinear, h⟩⟩

/-- A `𝕜`-linear map `f : E →ₗ[𝕜] F` is a `𝕜`-linear isometry if and only if it preserves norms of
all vectors. -/
theorem linearMap_isLinearIsometry_iff_norm_map (f : E →ₗ[𝕜] F) :
    IsLinearIsometry 𝕜 f ↔ ∀ x : E, ‖f x‖ = ‖x‖ :=
  ⟨fun h ↦ h.norm_map, fun h ↦ ⟨f.isLinear, fun x y ↦ by rw [← map_sub, h]⟩⟩

/-- A `𝕜`-linear map `f : E →ₗ[𝕜] F` is a `𝕜`-linear isometry if and only if it is a metric
isometry. -/
theorem linearMap_isLinearIsometry_iff_isometry (f : E →ₗ[𝕜] F) :
    IsLinearIsometry 𝕜 f ↔ Isometry f :=
  ⟨fun h ↦ h.isometry,
    fun h ↦ ⟨f.isLinear, fun x y ↦ by simpa only [dist_eq_norm] using h.dist_eq x y⟩⟩

/-- Every bundled `LinearIsometry` `L : E →ₗᵢ[𝕜] F` satisfies `IsLinearIsometry 𝕜 L`. -/
theorem linearIsometry_isLinearIsometry (L : E →ₗᵢ[𝕜] F) : IsLinearIsometry 𝕜 L :=
  ⟨L.toLinearMap.isLinear, fun x y ↦ by rw [← map_sub, L.norm_map]⟩

/-- Every bundled `LinearIsometryEquiv` `e : E ≃ₗᵢ[𝕜] F` satisfies `IsLinearIsometry 𝕜 e`. -/
theorem linearIsometryEquiv_isLinearIsometry (e : E ≃ₗᵢ[𝕜] F) : IsLinearIsometry 𝕜 e :=
  linearIsometry_isLinearIsometry e.toLinearIsometry

end LinearMapBridge

/-! ### Inner-product-preserving maps between subsets -/

/-- `Definição 1.2` / Definition 1.2 (`Isometry_in_sphere.tex:66-68`): a map `f : A → B` between
subsets `A : Set E` and `B : Set F` of `𝕜`-inner product spaces preserves the inner product if
`⟪(f x : F), (f y : F)⟫_𝕜 = ⟪(x : E), (y : E)⟫_𝕜` for all `x, y : A`. -/
def PreservesInner (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {A : Set E} {B : Set F} (f : A → B) : Prop :=
  ∀ x y : A, inner 𝕜 (f x : F) (f y : F) = inner 𝕜 (x : E) (y : E)

section Seminormed

variable {𝕜 E F G : Type*} [RCLike 𝕜]
variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [SeminormedAddCommGroup G] [InnerProductSpace 𝕜 G]

theorem preservesInner_def {A : Set E} {B : Set F} {f : A → B} :
    PreservesInner 𝕜 f ↔ ∀ x y : A, inner 𝕜 (f x : F) (f y : F) = inner 𝕜 (x : E) (y : E) :=
  Iff.rfl

theorem preservesInner_iff {A : Set E} {B : Set F} {f : A → B} :
    PreservesInner 𝕜 f ↔ ∀ x y : A, inner 𝕜 (f x : F) (f y : F) = inner 𝕜 (x : E) (y : E) :=
  Iff.rfl

/-- Evaluate inner-product preservation on a pair of elements of `A`. -/
theorem PreservesInner.inner_eq {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) (x y : A) :
    inner 𝕜 (f x : F) (f y : F) = inner 𝕜 (x : E) (y : E) :=
  hf x y

/-- The identity map on any subset `A : Set E` preserves the inner product. -/
protected theorem PreservesInner.id {A : Set E} : PreservesInner 𝕜 (@id A) :=
  fun _ _ ↦ rfl

/-- The composition of two inner-product-preserving maps preserves the inner product. -/
theorem PreservesInner.comp {A : Set E} {B : Set F} {C : Set G} {g : B → C} {f : A → B}
    (hg : PreservesInner 𝕜 g) (hf : PreservesInner 𝕜 f) :
    PreservesInner 𝕜 (g ∘ f) :=
  fun x y ↦ (hg (f x) (f y)).trans (hf x y)

/-- Every inner-product-preserving map between subsets of `𝕜`-inner product spaces preserves
ambient norms. -/
theorem PreservesInner.norm_eq {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) (x : A) :
    ‖(f x : F)‖ = ‖(x : E)‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜), hf.inner_eq x x]

/-- Every inner-product-preserving map between subsets of `𝕜`-inner product spaces preserves
ambient norms of differences. -/
theorem PreservesInner.norm_sub_eq {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) (x y : A) :
    ‖(f x : F) - (f y : F)‖ = ‖(x : E) - (y : E)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜),
    hf.norm_eq x, hf.norm_eq y, hf.inner_eq x y]

/-- Every inner-product-preserving map between subsets of `𝕜`-inner product spaces preserves
subtype distances. -/
theorem PreservesInner.dist_eq {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) (x y : A) :
    dist (f x) (f y) = dist x y := by
  simp only [Subtype.dist_eq, dist_eq_norm, hf.norm_sub_eq]

/-- Every inner-product-preserving map between subsets of `𝕜`-inner product spaces is a metric
isometry. -/
theorem PreservesInner.isometry {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) :
    Isometry f :=
  Isometry.of_dist_eq hf.dist_eq

/-- Every inner-product-preserving map between subsets of `𝕜`-inner product spaces is continuous. -/
theorem PreservesInner.continuous {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) :
    Continuous f :=
  hf.isometry.continuous

/-- The antipodal map on the unit sphere `Metric.sphere (0 : E) 1` preserves the inner product. -/
theorem PreservesInner.neg_unitSphere :
    PreservesInner 𝕜 (fun x : Metric.sphere (0 : E) 1 ↦ -x) :=
  fun x y ↦ by simp [inner_neg_left, inner_neg_right]

/-- No constant map into the unit sphere `Metric.sphere (0 : E) 1` preserves the inner product on
`Metric.sphere (0 : E) 1`. -/
theorem not_preservesInner_const_unitSphere (e₀ : Metric.sphere (0 : E) 1) :
    ¬ PreservesInner 𝕜 (fun _ : Metric.sphere (0 : E) 1 ↦ e₀) := by
  intro h
  have hnorm : ‖(e₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  have heq : RCLike.re (inner 𝕜 (e₀ : E) (e₀ : E)) =
      RCLike.re (inner 𝕜 (e₀ : E) ((-e₀ : Metric.sphere (0 : E) 1) : E)) :=
    congrArg RCLike.re (h.inner_eq e₀ (-e₀))
  rw [coe_neg_sphere, inner_neg_right, map_neg, inner_self_eq_norm_sq, hnorm, one_pow] at heq
  linarith

end Seminormed

section Normed

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every inner-product-preserving map out of a subset of a normed `𝕜`-inner product space is
injective. -/
theorem PreservesInner.injective {A : Set E} {B : Set F} {f : A → B}
    (hf : PreservesInner 𝕜 f) :
    Function.Injective f :=
  hf.isometry.injective

end Normed

section UnitSphereRestrictions

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Restricting a bundled linear isometry `L : E →ₗᵢ[𝕜] F` to the unit sphere
`Metric.sphere (0 : E) 1` (`Definição 1.3` / Definition 1.3, `Isometry_in_sphere.tex:69-71`) yields
an inner-product-preserving map `Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1`. -/
theorem preservesInner_unitSphereMap (L : E →ₗᵢ[𝕜] F) :
    PreservesInner 𝕜 L.unitSphereMap :=
  fun x y ↦ by simp only [LinearIsometry.coe_unitSphereMap_apply, L.inner_map_map]

/-- Restricting a bundled linear isometric equivalence `e : E ≃ₗᵢ[𝕜] F` to the unit sphere yields
an inner-product-preserving equivalence `Metric.sphere (0 : E) 1 ≃ Metric.sphere (0 : F) 1`. -/
theorem preservesInner_unitSphereEquiv (e : E ≃ₗᵢ[𝕜] F) :
    PreservesInner 𝕜 e.unitSphereEquiv :=
  fun x y ↦ by simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, e.inner_map_map]

end UnitSphereRestrictions

/-! ### Benchmark checks on `ℝ` and on the unit circle in `EuclideanSpace ℝ (Fin 2)` -/

/-- Adding `1` on `ℝ` preserves norms of differences while failing to be an `ℝ`-linear isometry
because it does not map `0` to `0`. -/
theorem norm_add_one_sub_eq_and_not_isLinearIsometry :
    (∀ x y : ℝ, ‖(x + 1) - (y + 1)‖ = ‖x - y‖) ∧
      ¬ IsLinearIsometry ℝ (fun x : ℝ ↦ x + 1) := by
  refine ⟨fun x y ↦ by rw [add_sub_add_right_eq_sub], fun h ↦ ?_⟩
  have h0 := h.map_zero
  norm_num at h0

/-- The nonzero translation `x ↦ x + 1` on `ℝ` is not an `ℝ`-linear isometry. -/
theorem not_isLinearIsometry_add_one : ¬ IsLinearIsometry ℝ (fun x : ℝ ↦ x + 1) :=
  norm_add_one_sub_eq_and_not_isLinearIsometry.2

/-- Negation `x ↦ -x` on `ℝ` is an `ℝ`-linear isometry. -/
theorem isLinearIsometry_neg_real : IsLinearIsometry ℝ (fun x : ℝ ↦ -x) :=
  IsLinearIsometry.neg

/-- The antipodal map `x ↦ -x` on the unit circle in `EuclideanSpace ℝ (Fin 2)` preserves the real
inner product. -/
theorem preservesInner_neg_unitSphere_euclideanTwo :
    PreservesInner ℝ (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ -x) :=
  PreservesInner.neg_unitSphere

/-- No constant map `fun _ ↦ e₀` on the unit circle in `EuclideanSpace ℝ (Fin 2)` preserves the
real inner product. -/
theorem not_preservesInner_const_unitSphere_euclideanTwo
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ PreservesInner ℝ (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ e₀) :=
  not_preservesInner_const_unitSphere e₀

/-- Concrete basis witness `e₀ = (1, 0)` on the unit circle in `EuclideanSpace ℝ (Fin 2)` whose
constant map does not preserve the real inner product. -/
theorem exists_not_preservesInner_const_unitSphere_euclideanTwo :
    ∃ e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ¬ PreservesInner ℝ (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ e₀) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩,
    not_preservesInner_const_unitSphere_euclideanTwo _⟩

end Papers.arxiv_1109_2866
