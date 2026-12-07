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

public import Papers.arxiv_1109_2866.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.Isometry

/-!
# Linear Extension of Inner-Product-Preserving Sphere Maps

This file formalizes the radial extension construction and the main extension theorem from
Sections 1–2 of Jose Edson Sampaio, *Extensão de aplicações na esfera de um espaço vetorial com
produto interno* (`arXiv:1109.2866v2`), together with uniqueness and infinite-dimensional
non-surjective witnesses.

We establish four main components:

1. **Origin-fixing distance-preserving maps are linear isometries**: every map `f : E → F` between
   arbitrary real inner product spaces (without completeness, separability, or finite-dimensionality
   hypotheses) satisfying `∀ x y, ‖f x - f y‖ = ‖x - y‖` and `f 0 = 0` preserves real inner
   products by polarization and satisfies `f (v + c • w) = f v + c • f w` by expanding the squared
   norm of the defect, hence satisfies `Papers.arxiv_1109_2866.IsLinearIsometry ℝ f`. Complex
   conjugation on `ℂ` shows that restriction to real scalars is sharp.
2. **Radial extension from the unit sphere**: for any normed real vector space `E` and self-map
   `φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1`, the positively homogeneous map
   `Papers.arxiv_1109_2866.radialSphereExtension` extends `φ` to `E` by mapping `0` to `0` and
   `x ≠ 0` to `‖x‖ • φ (‖x‖⁻¹ • x)`.
3. **Linearity and uniqueness of the extension**: when `E` is a real inner product space and
   `Papers.arxiv_1109_2866.PreservesInner ℝ φ` holds, `radialSphereExtension φ` preserves inner
   products and distances on all of `E`, yielding the unique `ℝ`-linear isometry of `E` restricting
   to `φ` on `Metric.sphere (0 : E) 1`.
4. **Infinite-dimensional non-surjective witness on `ℓ²(ℕ, ℝ)`**: the unilateral right shift
   `Papers.arxiv_1109_2866.l2RightShift` on `lp (fun _ : ℕ ↦ ℝ) 2` restricts to an
   inner-product-preserving self-map of the unit sphere that is not surjective, demonstrating that
   the extension theorem genuinely applies beyond finite-dimensional orthogonal transformations and
   beyond surjective Mazur–Ulam isometries.

## Main declarations

* `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero_between`,
  `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero`: origin-fixing maps
  between real inner product spaces that preserve norms of differences are `ℝ`-linear isometries.
* `Papers.arxiv_1109_2866.isLinearIsometry_of_isometry_of_map_zero`,
  `Papers.arxiv_1109_2866.linearIsometryOfNormSubEq`: metric-isometry variant and bundled
  `E →ₗᵢ[ℝ] F` constructor.
* `Papers.arxiv_1109_2866.not_isLinearIsometry_complex_conj`: complex conjugation on `ℂ` fixes
  `0` and preserves distances yet is not `ℂ`-linear.
* `Papers.arxiv_1109_2866.radialSphereExtension`,
  `Papers.arxiv_1109_2866.radialSphereLinearIsometry`: positively homogeneous radial extension of
  a unit-sphere self-map to `E` and its bundled linear isometry upgrade under `PreservesInner`.
* `Papers.arxiv_1109_2866.exists_isLinearIsometry_restrict_eq`,
  `Papers.arxiv_1109_2866.exists_unique_isLinearIsometry_restrict_eq`,
  `Papers.arxiv_1109_2866.exists_linearIsometry_unitSphereMap_eq`,
  `Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`: existence and uniqueness
  of the ambient linear isometry extending an inner-product-preserving self-map of the unit sphere.
* `Papers.arxiv_1109_2866.l2RightShift`,
  `Papers.arxiv_1109_2866.exists_not_surjective_preservesInner_unitSphere_l2`: unilateral right
  shift on `lp (fun _ : ℕ ↦ ℝ) 2` and joint infinite-dimensional non-surjective inhabitation of the
  main extension theorem.

## Source correspondence

* Section 1, `Lema 1.2` / Lemma 1.2 (TeX label `pres_dist_1`, `Isometry_in_sphere.tex:81-97`):
  `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero` and
  `Papers.arxiv_1109_2866.isLinearIsometry_of_norm_sub_eq_of_map_zero_between` (proved in full
  generality for arbitrary real inner product spaces without completeness, separability, or
  dimension restrictions; sharpness of real scalars is witnessed over `ℂ` by
  `Papers.arxiv_1109_2866.not_isLinearIsometry_complex_conj`).
* Section 2, radial extension construction (`Isometry_in_sphere.tex:106-126`):
  `Papers.arxiv_1109_2866.radialSphereExtension`,
  `Papers.arxiv_1109_2866.norm_radialSphereExtension`,
  `Papers.arxiv_1109_2866.inner_radialSphereExtension_eq`,
  `Papers.arxiv_1109_2866.norm_radialSphereExtension_sub_eq`,
  `Papers.arxiv_1109_2866.isLinearIsometry_radialSphereExtension`, and
  `Papers.arxiv_1109_2866.radialSphereLinearIsometry`.
* Section 2, `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`,
  `Isometry_in_sphere.tex:102-127`):
  `Papers.arxiv_1109_2866.exists_isLinearIsometry_restrict_eq`, together with uniqueness and
  bundled upgrades `Papers.arxiv_1109_2866.exists_unique_isLinearIsometry_restrict_eq`,
  `Papers.arxiv_1109_2866.exists_linearIsometry_unitSphereMap_eq`, and
  `Papers.arxiv_1109_2866.exists_unique_linearIsometry_unitSphereMap_eq`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_1109_2866

/-! ### Origin-fixing distance-preserving maps between real inner product spaces -/

section OriginFixingIsometry

/-- `Lema 1.2` / Lemma 1.2 (TeX label `pres_dist_1`, `Isometry_in_sphere.tex:81-83`): every
origin-fixing map `f : E → F` between real inner product spaces that preserves norms of differences
`‖f x - f y‖ = ‖x - y‖` is an `ℝ`-linear isometry. Neither surjectivity, completeness,
separability, nor finite dimensionality is required. -/
theorem isLinearIsometry_of_norm_sub_eq_of_map_zero_between
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hdist : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖) (hzero : f 0 = 0) :
    IsLinearIsometry ℝ f := by
  have hdist_univ : ∀ z ∈ (Set.univ : Set E), ∀ w ∈ (Set.univ : Set E),
      dist (f z) (f w) = dist z w := by
    intro z _ w _
    simp only [dist_eq_norm, hdist]
  have hinner : ∀ x y : E, inner ℝ (f x) (f y) = inner ℝ x y := fun x y ↦
    TauCeti.real_inner_map_map_of_dist_map_eq (Set.mem_univ 0) hzero hdist_univ
      (Set.mem_univ x) (Set.mem_univ y)
  have hcomb : ∀ (v : E) (c : ℝ) (w : E), f (v + c • w) = f v + c • f w := fun v c w ↦ by
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hinner]
    ring
  refine isLinearIsometry_iff.mpr ⟨⟨fun v w ↦ ?_, fun c w ↦ ?_⟩, hdist⟩
  · simpa using hcomb v 1 w
  · simpa [hzero] using hcomb 0 c w

/-- `Lema 1.2` / Lemma 1.2 (TeX label `pres_dist_1`, `Isometry_in_sphere.tex:81-83`): every
origin-fixing self-map `F : E → E` of a real inner product space that preserves norms of differences
`‖F x - F y‖ = ‖x - y‖` is an `ℝ`-linear isometry. -/
theorem isLinearIsometry_of_norm_sub_eq_of_map_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} (hdist : ∀ x y : E, ‖F x - F y‖ = ‖x - y‖) (hzero : F 0 = 0) :
    IsLinearIsometry ℝ F :=
  isLinearIsometry_of_norm_sub_eq_of_map_zero_between hdist hzero

/-- Every origin-fixing metric isometry `f : E → F` between real inner product spaces is an
`ℝ`-linear isometry. -/
theorem isLinearIsometry_of_isometry_of_map_zero_between
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hiso : Isometry f) (hzero : f 0 = 0) :
    IsLinearIsometry ℝ f :=
  isLinearIsometry_of_norm_sub_eq_of_map_zero_between
    (fun x y ↦ by simpa only [dist_eq_norm] using hiso.dist_eq x y) hzero

/-- Every origin-fixing metric isometry `F : E → E` on a real inner product space is an `ℝ`-linear
isometry. -/
theorem isLinearIsometry_of_isometry_of_map_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} (hiso : Isometry F) (hzero : F 0 = 0) :
    IsLinearIsometry ℝ F :=
  isLinearIsometry_of_isometry_of_map_zero_between hiso hzero

/-- Bundle an origin-fixing map `f : E → F` between real inner product spaces preserving norms of
differences as a `LinearIsometry` (`E →ₗᵢ[ℝ] F`). -/
def linearIsometryOfNormSubEq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hdist : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖) (hzero : f 0 = 0) :
    E →ₗᵢ[ℝ] F :=
  (isLinearIsometry_of_norm_sub_eq_of_map_zero_between hdist hzero).toLinearIsometry

@[scoped simp, scoped grind =]
theorem coe_linearIsometryOfNormSubEq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hdist : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖) (hzero : f 0 = 0) :
    ⇑(linearIsometryOfNormSubEq hdist hzero) = f := by
  rw [linearIsometryOfNormSubEq, IsLinearIsometry.coe_toLinearIsometry]

theorem linearIsometryOfNormSubEq_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hdist : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖) (hzero : f 0 = 0) (x : E) :
    linearIsometryOfNormSubEq hdist hzero x = f x := by
  rw [linearIsometryOfNormSubEq, IsLinearIsometry.toLinearIsometry_apply]

/-- Complex conjugation `starRingEnd ℂ : ℂ → ℂ` is not a `ℂ`-linear isometry, even though it
fixes `0` and preserves norms of differences. -/
theorem not_isLinearIsometry_complex_conj :
    ¬ IsLinearIsometry ℂ (starRingEnd ℂ) := by
  intro h
  have hI : starRingEnd ℂ (Complex.I • (1 : ℂ)) = Complex.I • starRingEnd ℂ (1 : ℂ) :=
    h.map_smul Complex.I (1 : ℂ)
  have him : (starRingEnd ℂ (Complex.I • (1 : ℂ))).im =
      (Complex.I • starRingEnd ℂ (1 : ℂ)).im :=
    congrArg Complex.im hI
  simp at him
  norm_num at him

/-- Complex conjugation `starRingEnd ℂ : ℂ → ℂ` preserves norms of differences and maps `0` to `0`
while failing to be `ℂ`-linear, witnessing that real-scalar linearity cannot be upgraded to `ℂ`. -/
theorem norm_complex_conj_sub_eq_and_not_isLinearIsometry :
    (∀ z w : ℂ, ‖starRingEnd ℂ z - starRingEnd ℂ w‖ = ‖z - w‖) ∧
      starRingEnd ℂ 0 = 0 ∧
      ¬ IsLinearIsometry ℂ (starRingEnd ℂ) :=
  ⟨fun z w ↦ by rw [← map_sub, Complex.norm_conj], map_zero _,
    not_isLinearIsometry_complex_conj⟩

end OriginFixingIsometry

/-! ### Radial extension of unit-sphere self-maps -/

section RadialExtensionNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`, `Isometry_in_sphere.tex:106-112`):
positively homogeneous radial extension of a unit-sphere self-map
`φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1` to the ambient normed real vector space `E`,
mapping `0` to `0` and `x ≠ 0` to `‖x‖ • φ (‖x‖⁻¹ • x)`. -/
noncomputable def radialSphereExtension
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0
    else ‖x‖ • (φ ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : E)

theorem radialSphereExtension_def
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) [Decidable (x = 0)] :
    radialSphereExtension φ x =
      if hx : x = 0 then 0
      else ‖x‖ • (φ ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : E) := by
  unfold radialSphereExtension
  exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[scoped simp, scoped grind =]
theorem radialSphereExtension_zero
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :
    radialSphereExtension φ 0 = 0 := by
  classical
  simp [radialSphereExtension_def]

/-- Explicit formula for `radialSphereExtension φ x` at a nonzero vector `x ≠ 0`. -/
theorem radialSphereExtension_of_ne_zero
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    radialSphereExtension φ x =
      ‖x‖ • (φ ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : E) := by
  classical
  rw [radialSphereExtension_def, dite_eq_right hx]

@[scoped simp, scoped grind =]
theorem radialSphereExtension_coe_sphere
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (x : Metric.sphere (0 : E) 1) :
    radialSphereExtension φ (x : E) = (φ x : E) := by
  have hnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx : (x : E) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [radialSphereExtension_of_ne_zero φ hx]
  have hsub : (⟨‖(x : E)‖⁻¹ • (x : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ : Metric.sphere (0 : E) 1) = x := by
    ext
    simp [hnorm]
  rw [hsub, hnorm, one_smul]

/-- `radialSphereExtension φ` is positively homogeneous: `radialSphereExtension φ (r • x) =
r • radialSphereExtension φ x` for all `0 ≤ r` and `x : E`. -/
theorem radialSphereExtension_smul_nonneg
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {r : ℝ} (hr : 0 ≤ r) (x : E) :
    radialSphereExtension φ (r • x) = r • radialSphereExtension φ x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · by_cases hx : x = 0
    · simp [hx]
    · have hrx : r • x ≠ 0 := smul_ne_zero hr_pos.ne' hx
      have hnorm : ‖r • x‖ = r * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr]
      rw [radialSphereExtension_of_ne_zero φ hrx, radialSphereExtension_of_ne_zero φ hx]
      have hsub : (⟨‖r • x‖⁻¹ • (r • x), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrx)]⟩ : Metric.sphere (0 : E) 1) =
          ⟨‖x‖⁻¹ • x, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := by
        ext
        rw [Subtype.coe_mk, Subtype.coe_mk, hnorm, mul_inv_rev, mul_smul,
          inv_smul_smul₀ hr_pos.ne']
      rw [hsub, hnorm, mul_smul]

/-- The radial extension of any unit-sphere self-map preserves ambient norms everywhere on `E`. -/
@[scoped simp, scoped grind =]
theorem norm_radialSphereExtension
    (φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (x : E) :
    ‖radialSphereExtension φ x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialSphereExtension_of_ne_zero φ hx, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
      mem_sphere_zero_iff_norm.mp (φ _).2, mul_one]

end RadialExtensionNormed

/-! ### Main extension theorem and uniqueness on real inner product spaces -/

section RadialExtensionInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1` preserves the real inner product,
its radial extension `radialSphereExtension φ` preserves the real inner product on all of `E`. -/
theorem inner_radialSphereExtension_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) (x y : E) :
    inner ℝ (radialSphereExtension φ x) (radialSphereExtension φ y) = inner ℝ x y := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      rw [radialSphereExtension_of_ne_zero φ hx, radialSphereExtension_of_ne_zero φ hy,
        real_inner_smul_left, real_inner_smul_right, hφ.inner_eq]
      calc ‖x‖ * (‖y‖ * inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y))
          = (‖x‖ * ‖x‖⁻¹) * (‖y‖ * ‖y‖⁻¹) * inner ℝ x y := by
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
        _ = inner ℝ x y := by rw [mul_inv_cancel₀ hnx, mul_inv_cancel₀ hny, one_mul, one_mul]

/-- When `φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1` preserves the real inner product,
its radial extension preserves norms of differences across all of `E`. -/
theorem norm_radialSphereExtension_sub_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) (x y : E) :
    ‖radialSphereExtension φ x - radialSphereExtension φ y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    norm_radialSphereExtension, norm_radialSphereExtension, inner_radialSphereExtension_eq hφ]

/-- When `φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1` preserves the real inner product,
`radialSphereExtension φ` is an `ℝ`-linear isometry of `E`. -/
theorem isLinearIsometry_radialSphereExtension
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    IsLinearIsometry ℝ (radialSphereExtension φ) :=
  isLinearIsometry_of_norm_sub_eq_of_map_zero
    (norm_radialSphereExtension_sub_eq hφ) (radialSphereExtension_zero φ)

/-- Bundled `LinearIsometry` (`E →ₗᵢ[ℝ] E`) extending an inner-product-preserving self-map `φ` of
`Metric.sphere (0 : E) 1` via `radialSphereExtension φ`. -/
noncomputable def radialSphereLinearIsometry
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) : E →ₗᵢ[ℝ] E :=
  (isLinearIsometry_radialSphereExtension hφ).toLinearIsometry

@[scoped simp, scoped grind =]
theorem coe_radialSphereLinearIsometry
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    ⇑(radialSphereLinearIsometry hφ) = radialSphereExtension φ := by
  rw [radialSphereLinearIsometry, IsLinearIsometry.coe_toLinearIsometry]

theorem radialSphereLinearIsometry_apply
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) (x : E) :
    radialSphereLinearIsometry hφ x = radialSphereExtension φ x := by
  rw [radialSphereLinearIsometry, IsLinearIsometry.toLinearIsometry_apply]

@[scoped simp, scoped grind =]
theorem unitSphereMap_radialSphereLinearIsometry
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    (radialSphereLinearIsometry hφ).unitSphereMap = φ := by
  ext x
  simp

/-- `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`, `Isometry_in_sphere.tex:102-104`): every
inner-product-preserving self-map `φ` of the unit sphere `Metric.sphere (0 : E) 1` of a real inner
product space `E` is the restriction of an `ℝ`-linear isometry `F : E → E`. -/
theorem exists_isLinearIsometry_restrict_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    ∃ F : E → E, IsLinearIsometry ℝ F ∧
      ∀ x : Metric.sphere (0 : E) 1, F (x : E) = (φ x : E) :=
  ⟨radialSphereExtension φ, isLinearIsometry_radialSphereExtension hφ,
    radialSphereExtension_coe_sphere φ⟩

/-- `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`, `Isometry_in_sphere.tex:102-104`): every
inner-product-preserving self-map `φ` of the unit sphere `Metric.sphere (0 : E) 1` of a real inner
product space `E` extends to a unique `ℝ`-linear isometry `F : E → E`. -/
theorem exists_unique_isLinearIsometry_restrict_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    ∃! F : E → E, IsLinearIsometry ℝ F ∧
      ∀ x : Metric.sphere (0 : E) 1, F (x : E) = (φ x : E) := by
  refine ⟨radialSphereExtension φ,
    ⟨isLinearIsometry_radialSphereExtension hφ, radialSphereExtension_coe_sphere φ⟩, ?_⟩
  rintro G ⟨hG, hGφ⟩
  have hL : hG.toLinearIsometry.toLinearMap = (radialSphereLinearIsometry hφ).toLinearMap := by
    refine TauCeti.LinearMap.eq_of_eqOn_unitSphere fun v hv ↦ ?_
    simp only [LinearIsometry.coe_toLinearMap, IsLinearIsometry.coe_toLinearIsometry,
      coe_radialSphereLinearIsometry]
    exact (hGφ ⟨v, hv⟩).trans (radialSphereExtension_coe_sphere φ ⟨v, hv⟩).symm
  ext v
  simpa only [LinearIsometry.coe_toLinearMap, IsLinearIsometry.coe_toLinearIsometry,
    coe_radialSphereLinearIsometry] using DFunLike.congr_fun hL v

/-- `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`, `Isometry_in_sphere.tex:102-104`): every
inner-product-preserving self-map `φ` of `Metric.sphere (0 : E) 1` arises as `F.unitSphereMap` for a
bundled linear isometry `F : E →ₗᵢ[ℝ] E`. -/
theorem exists_linearIsometry_unitSphereMap_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    ∃ F : E →ₗᵢ[ℝ] E, F.unitSphereMap = φ :=
  ⟨radialSphereLinearIsometry hφ, unitSphereMap_radialSphereLinearIsometry hφ⟩

/-- `Teorema 2.1` / Theorem 2.1 (TeX label `teo_principal`, `Isometry_in_sphere.tex:102-104`): every
inner-product-preserving self-map `φ` of `Metric.sphere (0 : E) 1` arises as `F.unitSphereMap` for a
unique bundled linear isometry `F : E →ₗᵢ[ℝ] E`. -/
theorem exists_unique_linearIsometry_unitSphereMap_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hφ : PreservesInner ℝ φ) :
    ∃! F : E →ₗᵢ[ℝ] E, F.unitSphereMap = φ := by
  refine ⟨radialSphereLinearIsometry hφ, unitSphereMap_radialSphereLinearIsometry hφ, ?_⟩
  intro G hG
  apply LinearIsometry.toLinearMap_injective
  refine TauCeti.LinearMap.eq_of_eqOn_unitSphere fun v hv ↦ ?_
  have hv_eq : (G.unitSphereMap ⟨v, hv⟩ : E) =
      ((radialSphereLinearIsometry hφ).unitSphereMap ⟨v, hv⟩ : E) := by
    rw [hG, unitSphereMap_radialSphereLinearIsometry]
  simpa only [LinearIsometry.coe_toLinearMap, LinearIsometry.coe_unitSphereMap_apply] using hv_eq

/-- A self-map `φ` of `Metric.sphere (0 : E) 1` preserves the real inner product if and only if it
is the unit-sphere restriction `F.unitSphereMap` of a bundled linear isometry `F : E →ₗᵢ[ℝ] E`. -/
theorem preservesInner_iff_exists_linearIsometry_unitSphereMap_eq
    {φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} :
    PreservesInner ℝ φ ↔ ∃ F : E →ₗᵢ[ℝ] E, F.unitSphereMap = φ :=
  ⟨exists_linearIsometry_unitSphereMap_eq,
    fun ⟨F, hF⟩ ↦ hF ▸ preservesInner_unitSphereMap F⟩

end RadialExtensionInnerProduct

/-! ### Infinite-dimensional non-surjective witness on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section L2RightShift

private def l2RightShiftFun (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_l2RightShiftFun (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (l2RightShiftFun x) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  have hsupp : ∀ i ∉ Set.range Nat.succ, ‖l2RightShiftFun x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
    intro i hi
    cases i with
    | zero => simp [l2RightShiftFun]
    | succ n => exact False.elim (hi ⟨n, rfl⟩)
  exact (Nat.succ_injective.summable_iff hsupp).mp ((lp.memℓp x).summable hp)

/-- The unilateral right shift on `lp (fun _ : ℕ ↦ ℝ) 2`, inserting `0` at coordinate `0` and
sending coordinate `n` to coordinate `n + 1`, bundled as an `ℝ`-linear isometry. -/
noncomputable def l2RightShift : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨l2RightShiftFun x, memℓp_l2RightShiftFun x⟩
  map_add' x y := by
    ext i
    cases i
    · exact (zero_add 0).symm
    · rfl
  map_smul' c x := by
    ext i
    cases i
    · exact (smul_zero c).symm
    · rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
    have hsupp : ∀ i ∉ Set.range Nat.succ, ‖l2RightShiftFun x i‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      intro i hi
      cases i with
      | zero => simp [l2RightShiftFun]
      | succ n => exact False.elim (hi ⟨n, rfl⟩)
    have hsum : HasSum (fun i : ℕ ↦ ‖l2RightShiftFun x i‖ ^ (2 : ℝ≥0∞).toReal)
        (‖x‖ ^ (2 : ℝ≥0∞).toReal) :=
      (Nat.succ_injective.hasSum_iff hsupp).mp (lp.hasSum_norm hp x)
    exact (lp.hasSum_norm hp ⟨l2RightShiftFun x, memℓp_l2RightShiftFun x⟩).unique hsum

@[scoped simp, scoped grind =]
theorem l2RightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2RightShift x 0 = 0 := by
  rfl

@[scoped simp, scoped grind =]
theorem l2RightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    l2RightShift x (n + 1) = x n := by
  rfl

/-- `l2RightShift` sends the `n`-th standard basis vector `lp.single 2 n c` to
`lp.single 2 (n + 1) c`. -/
@[scoped simp, scoped grind =]
theorem l2RightShift_single (n : ℕ) (c : ℝ) :
    l2RightShift (lp.single 2 n c) = lp.single 2 (n + 1) c := by
  ext i
  cases i with
  | zero =>
    rw [l2RightShift_apply_zero, lp.single_apply, Pi.single_eq_of_ne (Nat.zero_ne_add_one n)]
  | succ m =>
    rw [l2RightShift_apply_succ, lp.single_apply, lp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr h)]

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  have hlin : LinearIndependent ℝ ⇑(default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.linearIndependent
  have hfin : Finite ℕ := hlin.finite
  exact not_finite ℕ

/-- The unit-sphere restriction of `l2RightShift` preserves the real inner product. -/
theorem preservesInner_l2RightShift_unitSphereMap :
    PreservesInner ℝ l2RightShift.unitSphereMap :=
  preservesInner_unitSphereMap l2RightShift

/-- The unit-sphere restriction of `l2RightShift` on `lp (fun _ : ℕ ↦ ℝ) 2` is not surjective, as
the first standard unit vector `lp.single 2 0 (1 : ℝ)` has nonzero `0`-th coordinate. -/
theorem not_surjective_l2RightShift_unitSphereMap :
    ¬ Function.Surjective l2RightShift.unitSphereMap := by
  intro hsurj
  let e₀ : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
    ⟨lp.single 2 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, lp.norm_single (by norm_num), norm_one]⟩
  obtain ⟨x, hx⟩ := hsurj e₀
  have h0 : (l2RightShift.unitSphereMap x : lp (fun _ : ℕ ↦ ℝ) 2) 0 =
      (e₀ : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    congrArg (fun u : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ↦
      (u : lp (fun _ : ℕ ↦ ℝ) 2) 0) hx
  simp [e₀] at h0

/-- The unilateral right shift `l2RightShift` on `lp (fun _ : ℕ ↦ ℝ) 2` is not surjective. -/
theorem not_surjective_l2RightShift :
    ¬ Function.Surjective l2RightShift := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (lp.single 2 0 (1 : ℝ))
  have h0 : l2RightShift x 0 = (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hx
  simp at h0

@[scoped simp, scoped grind =]
theorem radialSphereLinearIsometry_l2RightShift :
    radialSphereLinearIsometry preservesInner_l2RightShift_unitSphereMap = l2RightShift :=
  (exists_unique_linearIsometry_unitSphereMap_eq
    preservesInner_l2RightShift_unitSphereMap).unique
    (unitSphereMap_radialSphereLinearIsometry _) rfl

/-- Joint intended-domain inhabitation on the infinite-dimensional space `lp (fun _ : ℕ ↦ ℝ) 2`:
there exists an inner-product-preserving unit-sphere self-map `φ` that is not surjective and
admits a unique extending linear isometry `F : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2`
with `F.unitSphereMap = φ`. -/
theorem exists_not_surjective_preservesInner_unitSphere_l2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ φ : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 →
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
        PreservesInner ℝ φ ∧
        ¬ Function.Surjective φ ∧
        (∃! F : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
          F.unitSphereMap = φ) :=
  ⟨not_finiteDimensional_l2, l2RightShift.unitSphereMap,
    preservesInner_l2RightShift_unitSphereMap,
    not_surjective_l2RightShift_unitSphereMap,
    exists_unique_linearIsometry_unitSphereMap_eq preservesInner_l2RightShift_unitSphereMap⟩

end L2RightShift

end Papers.arxiv_1109_2866
