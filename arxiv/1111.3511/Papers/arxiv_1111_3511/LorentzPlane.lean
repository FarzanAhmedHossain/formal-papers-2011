module

public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic

/-!
# The Lorentzian Plane and Higher-Dimensional $\Gamma$-Convex Polyhedra

Formalization of Sections 2 and 8 of François Fillastre, *Polygons of the Lorentzian plane and
spherical simplexes* (`arXiv:1111.3511v2`).

## Main declarations

* **Section 2**: `lorentzBilin`, `lorentzInner`, `IsSpacelike`, `IsTimelike`, `IsLightlike`,
  `futureCone`, `unitHyperbola`, `rapidityVec`, `rapidityEquiv`, `rightTangent`, `unitNormalize`,
  `lorentzAngle`, `hypTransMatrix`, `hypTransGL`, `hypTransGroup`, `hypTransGroupEquivInt`,
  `volume_image_hypTransMatrix`.
* **Section 8**: `minkowskiFutureCone`, `hyperboloidSheet`, `minkowskiInwardHalfSpace`,
  `gammaConvexPolyhedron`, `convex_gammaConvexPolyhedron`, `isClosed_gammaConvexPolyhedron`,
  `gammaConvexPolyhedron_nonempty`, `image_gammaConvexPolyhedron`, `minkowskiPlaneEquiv`,
  `minkowskiHypTransEquiv`, `minkowskiHypTransGroup`.

## Source correspondence

`polymink3b.tex` (`arXiv:1111.3511v2`):
* `\label{eq:angle}`: `lorentzAngle`, `cosh_lorentzAngle`,
  `existsUnique_nonneg_cosh_eq_of_mem_futureCone`,
  `existsUnique_pos_cosh_eq_of_unitNormalize_ne`,
  `existsUnique_pos_cosh_eq_of_mem_unitHyperbola_ne`,
  `not_exists_pos_cosh_eq_self_of_mem_futureCone`.
* `\label{eq:hyp trans}`: `hypTransMatrix`, `hypTransGL`, `hypTransGroup`,
  `hypTransGroupEquivInt`, `volume_image_hypTransMatrix`.
* `\label{sec:gen}`: `minkowskiFutureCone`, `hyperboloidSheet`, `minkowskiInwardHalfSpace`,
  `gammaConvexPolyhedron`, `minkowskiPlaneEquiv`, `minkowskiHypTransGroup`.
-/

public section

open scoped BigOperators Matrix Pointwise Topology

namespace Papers.arxiv_1111_3511
/-! ### Section 2: Lorentz plane, causal cones, Lorentzian angle, and hyperbolic translations -/

/-- The Lorentzian symmetric bilinear form $\langle x, y \rangle_1 = x_1 y_1 - x_2 y_2$. -/
def lorentzBilin : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 - x 1 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
@[simp, grind =] lemma lorentzBilin_apply (x y : Fin 2 → ℝ) :
    lorentzBilin x y = x 0 * y 0 - x 1 * y 1 := by rfl

/-- The Lorentz inner product $\langle x, y \rangle_1 = x_1 y_1 - x_2 y_2$ on $\mathbb{R}^2$. -/
def lorentzInner (x y : Fin 2 → ℝ) : ℝ := lorentzBilin x y
lemma lorentzInner_def (x y : Fin 2 → ℝ) : lorentzInner x y = lorentzBilin x y := by rfl
@[simp, grind =] lemma lorentzInner_apply (x y : Fin 2 → ℝ) :
    lorentzInner x y = x 0 * y 0 - x 1 * y 1 := by rfl
/-- Symmetry of `lorentzInner`. -/
theorem lorentzInner_comm (x y : Fin 2 → ℝ) : lorentzInner x y = lorentzInner y x := by
  simp only [lorentzInner_apply, mul_comm]

/-- Left scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_left (c : ℝ) (x y : Fin 2 → ℝ) :
    lorentzInner (c • x) y = c * lorentzInner x y := by simp; ring
/-- Right scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_right (c : ℝ) (x y : Fin 2 → ℝ) :
    lorentzInner x (c • y) = c * lorentzInner x y := by simp; ring
/-- Continuity of `x ↦ lorentzInner x a` for fixed `a`. -/
theorem continuous_lorentzInner_left (a : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ ↦ lorentzInner x a) := by
  simp only [lorentzInner_apply]; fun_prop

/-- `lorentzBilin` is a symmetric bilinear form. -/
theorem isSymm_lorentzBilin : lorentzBilin.IsSymm := ⟨fun x y ↦ lorentzInner_comm x y⟩

/-- `lorentzBilin` is nondegenerate. -/
theorem nondegenerate_lorentzBilin : lorentzBilin.Nondegenerate := by
  have hsep : lorentzBilin.SeparatingLeft := fun x hx ↦ by
    ext i; fin_cases i <;> [simpa using hx ![1, 0]; simpa using hx ![0, 1]]
  exact ⟨hsep, fun x hx ↦ hsep x fun y ↦ (lorentzInner_comm x y).trans (hx y)⟩

/-- Bridge identifying $\langle x, x \rangle_1$ with `-TauCeti.minkowskiNormSq (x 1, x 0)`. -/
theorem lorentzInner_self_eq_neg_minkowskiNormSq (x : Fin 2 → ℝ) :
    lorentzInner x x = -TauCeti.minkowskiNormSq (x 1, x 0) := by
  rw [lorentzInner_apply, TauCeti.minkowskiNormSq_def]; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- A vector $v \in \mathbb{R}^2$ is spacelike when $\langle v, v \rangle_1 > 0$. -/
def IsSpacelike (v : Fin 2 → ℝ) : Prop := 0 < lorentzInner v v
lemma isSpacelike_def (v : Fin 2 → ℝ) : IsSpacelike v = (0 < lorentzInner v v) := by rfl
@[simp, grind =] lemma isSpacelike_iff {v : Fin 2 → ℝ} :
    IsSpacelike v ↔ 0 < lorentzInner v v := Iff.rfl
/-- A vector $v \in \mathbb{R}^2$ is timelike when $\langle v, v \rangle_1 < 0$. -/
def IsTimelike (v : Fin 2 → ℝ) : Prop := lorentzInner v v < 0
lemma isTimelike_def (v : Fin 2 → ℝ) : IsTimelike v = (lorentzInner v v < 0) := by rfl
@[simp, grind =] lemma isTimelike_iff {v : Fin 2 → ℝ} :
    IsTimelike v ↔ lorentzInner v v < 0 := Iff.rfl
/-- A nonzero vector $v \in \mathbb{R}^2$ is lightlike when $\langle v, v \rangle_1 = 0$. -/
def IsLightlike (v : Fin 2 → ℝ) : Prop := v ≠ 0 ∧ lorentzInner v v = 0
lemma isLightlike_def (v : Fin 2 → ℝ) : IsLightlike v = (v ≠ 0 ∧ lorentzInner v v = 0) := by rfl
@[simp, grind =] lemma isLightlike_iff {v : Fin 2 → ℝ} :
    IsLightlike v ↔ v ≠ 0 ∧ lorentzInner v v = 0 := Iff.rfl
/-- Every nonzero vector in the Lorentz plane is spacelike, timelike, or lightlike. -/
theorem isSpacelike_or_isTimelike_or_isLightlike {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    IsSpacelike v ∨ IsTimelike v ∨ IsLightlike v := by
  rcases lt_trichotomy 0 (lorentzInner v v) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hv, h.symm⟩)
  · exact Or.inr (Or.inl h)

/-- The open future timelike cone $\mathcal{F} = \{x \mid \langle x, x \rangle_1 < 0, x_2 > 0\}$. -/
def futureCone : Set (Fin 2 → ℝ) := {x | lorentzInner x x < 0 ∧ 0 < x 1}
lemma futureCone_def : futureCone = {x | lorentzInner x x < 0 ∧ 0 < x 1} := by rfl
@[simp, grind =] lemma mem_futureCone_iff {x : Fin 2 → ℝ} :
    x ∈ futureCone ↔ lorentzInner x x < 0 ∧ 0 < x 1 := Iff.rfl
/-- Characterization of `futureCone` by $|x_1| < x_2$. -/
theorem mem_futureCone_iff_abs_lt {x : Fin 2 → ℝ} : x ∈ futureCone ↔ |x 0| < x 1 := by
  rw [mem_futureCone_iff, lorentzInner_apply]
  refine ⟨fun ⟨hq, hx1⟩ ↦ ?_, fun habs ↦ ?_⟩
  · have habs : |x 0| < |x 1| := sq_lt_sq.mp (by linarith)
    rwa [abs_of_pos hx1] at habs
  · have hx1 : 0 < x 1 := (abs_nonneg (x 0)).trans_lt habs
    exact ⟨by linarith [sq_lt_sq.mpr (show |x 0| < |x 1| by rwa [abs_of_pos hx1])], hx1⟩

/-- The upper unit hyperbola $\mathbb{H} = \{x \mid \langle x, x \rangle_1 = -1, x_2 > 0\}$. -/
def unitHyperbola : Set (Fin 2 → ℝ) := {x | lorentzInner x x = -1 ∧ 0 < x 1}
lemma unitHyperbola_def : unitHyperbola = {x | lorentzInner x x = -1 ∧ 0 < x 1} := by rfl
@[simp, grind =] lemma mem_unitHyperbola_iff {x : Fin 2 → ℝ} :
    x ∈ unitHyperbola ↔ lorentzInner x x = -1 ∧ 0 < x 1 := Iff.rfl
/-- Every unit future timelike vector lies in `futureCone`. -/
theorem unitHyperbola_subset_futureCone : unitHyperbola ⊆ futureCone :=
  fun _ ⟨hq, hx1⟩ ↦ ⟨by linarith, hx1⟩
/-- Positive scalar multiples preserve `futureCone`. -/
theorem smul_mem_futureCone {c : ℝ} {x : Fin 2 → ℝ} (hc : 0 < c) (hx : x ∈ futureCone) :
    c • x ∈ futureCone := by
  rw [mem_futureCone_iff_abs_lt] at hx ⊢
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]; exact mul_lt_mul_of_pos_left hx hc
/-- Vector addition preserves `futureCone`. -/
theorem add_mem_futureCone {x y : Fin 2 → ℝ} (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    x + y ∈ futureCone := by
  rw [mem_futureCone_iff_abs_lt] at hx hy ⊢; exact (abs_add_le _ _).trans_lt (add_lt_add hx hy)
/-- The open future cone $\mathcal{F}$ is convex. -/
theorem convex_futureCone : Convex ℝ futureCone := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simpa using hx
    · exact add_mem_futureCone (smul_mem_futureCone ha' hx) (smul_mem_futureCone hb' hy)
/-- The future cone $\mathcal{F}$ is open in $\mathbb{R}^2$. -/
theorem isOpen_futureCone : IsOpen futureCone := by
  rw [show futureCone = {x | |x 0| < x 1} from Set.ext fun _ ↦ mem_futureCone_iff_abs_lt]
  exact isOpen_lt (continuous_abs.comp (continuous_apply 0)) (continuous_apply 1)

/-- Rapidity vector $(\sinh\theta, \cosh\theta)$ on the upper unit hyperbola $\mathbb{H}$. -/
noncomputable def rapidityVec (θ : ℝ) : Fin 2 → ℝ := ![Real.sinh θ, Real.cosh θ]
lemma rapidityVec_def (θ : ℝ) : rapidityVec θ = ![Real.sinh θ, Real.cosh θ] := by rfl
@[simp, grind =] lemma rapidityVec_zero_apply (θ : ℝ) : rapidityVec θ 0 = Real.sinh θ := by rfl
@[simp, grind =] lemma rapidityVec_one_apply (θ : ℝ) : rapidityVec θ 1 = Real.cosh θ := by rfl
/-- Every `rapidityVec θ` lies on `unitHyperbola`. -/
theorem rapidityVec_mem_unitHyperbola (θ : ℝ) : rapidityVec θ ∈ unitHyperbola :=
  ⟨by rw [lorentzInner_apply, rapidityVec_zero_apply, rapidityVec_one_apply]
      linear_combination -Real.cosh_sq_sub_sinh_sq θ, Real.cosh_pos θ⟩
/-- Bijection between rapidities $\theta \in \mathbb{R}$ and `unitHyperbola` via `arsinh`. -/
noncomputable def rapidityEquiv : ℝ ≃ unitHyperbola where
  toFun θ := ⟨rapidityVec θ, rapidityVec_mem_unitHyperbola θ⟩
  invFun p := Real.arsinh (p.1 0)
  left_inv := Real.arsinh_sinh
  right_inv p := by
    apply Subtype.ext; ext i; fin_cases i
    · simp
    · have hp := p.2; rw [mem_unitHyperbola_iff, lorentzInner_apply] at hp
      simp only [Fin.mk_one, rapidityVec_one_apply, Real.cosh_arsinh,
        show 1 + p.1 0 ^ 2 = p.1 1 ^ 2 by linarith [hp.1], Real.sqrt_sq hp.2.le]
@[simp] lemma coe_rapidityEquiv (θ : ℝ) : (rapidityEquiv θ : Fin 2 → ℝ) = rapidityVec θ := by rfl
@[simp] lemma rapidityEquiv_symm_apply (p : unitHyperbola) :
    rapidityEquiv.symm p = Real.arsinh (p.1 0) := by rfl
/-- Every point of `unitHyperbola` is of the form `rapidityVec θ`. -/
theorem exists_rapidityVec_of_mem_unitHyperbola {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) :
    ∃ θ : ℝ, η = rapidityVec θ :=
  ⟨Real.arsinh (η 0), (congrArg Subtype.val (rapidityEquiv.right_inv ⟨η, hη⟩)).symm⟩

/-- Right-pointing Lorentz-orthogonal vector $(\eta_2, \eta_1)$. -/
def rightTangent (η : Fin 2 → ℝ) : Fin 2 → ℝ := ![η 1, η 0]
lemma rightTangent_def (η : Fin 2 → ℝ) : rightTangent η = ![η 1, η 0] := by rfl
@[simp, grind =] lemma rightTangent_zero_apply (η : Fin 2 → ℝ) : rightTangent η 0 = η 1 := by rfl
@[simp, grind =] lemma rightTangent_one_apply (η : Fin 2 → ℝ) : rightTangent η 1 = η 0 := by rfl
/-- On `rapidityVec θ`, `rightTangent` equals $(\cosh\theta, \sinh\theta)$. -/
theorem rightTangent_rapidityVec (θ : ℝ) :
    rightTangent (rapidityVec θ) = ![Real.cosh θ, Real.sinh θ] := by ext i; fin_cases i <;> simp
/-- For $\eta \in \mathbb{H}$, `rightTangent η` has Lorentzian norm square $1$. -/
theorem lorentzInner_rightTangent_self {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) :
    lorentzInner (rightTangent η) (rightTangent η) = 1 := by
  have h := hη.1; rw [lorentzInner_apply] at h ⊢; simp; linarith
/-- `rightTangent η` is Lorentz-orthogonal to `η` for every $\eta \in \mathbb{R}^2$. -/
theorem lorentzInner_rightTangent_orth (η : Fin 2 → ℝ) :
    lorentzInner (rightTangent η) η = 0 := by simp; ring

/-- Radial projection $x \mapsto (-\langle x, x \rangle_1)^{-1/2} x$ onto `unitHyperbola`. -/
noncomputable def unitNormalize (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (-lorentzInner x x))⁻¹ • x
lemma unitNormalize_def (x : Fin 2 → ℝ) :
    unitNormalize x = (Real.sqrt (-lorentzInner x x))⁻¹ • x := by rfl
/-- Radial projection maps `futureCone` into `unitHyperbola`. -/
theorem unitNormalize_mem_unitHyperbola {x : Fin 2 → ℝ} (hx : x ∈ futureCone) :
    unitNormalize x ∈ unitHyperbola := by
  have hpos : 0 < -lorentzInner x x := neg_pos.mpr hx.1
  refine ⟨?_, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) hx.2⟩
  rw [unitNormalize_def, lorentzInner_smul_left, lorentzInner_smul_right, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt hpos.le]; have hne := hx.1.ne; field_simp

@[simp] theorem unitNormalize_of_mem_unitHyperbola {x : Fin 2 → ℝ} (hx : x ∈ unitHyperbola) :
    unitNormalize x = x := by
  rw [unitNormalize_def, hx.1, neg_neg, Real.sqrt_one, inv_one, one_smul]

/-- `unitNormalize` is invariant under positive scalar multiplication. -/
theorem unitNormalize_smul_pos {c : ℝ} (hc : 0 < c) (x : Fin 2 → ℝ) :
    unitNormalize (c • x) = unitNormalize x := by
  rw [unitNormalize_def, unitNormalize_def, lorentzInner_smul_left, lorentzInner_smul_right,
    show -(c * (c * lorentzInner x x)) = c ^ 2 * (-lorentzInner x x) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, mul_comm c⁻¹, mul_smul,
    inv_smul_smul₀ hc.ne']

section FutureConeAngle

variable {x y : Fin 2 → ℝ}

/-- Pairing any two future timelike vectors yields a strictly negative Lorentz inner product. -/
theorem lorentzInner_neg_of_mem_futureCone (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    lorentzInner x y < 0 := by
  have hmul : |x 0 * y 0| < x 1 * y 1 := by
    rw [abs_mul]; exact mul_lt_mul'' (mem_futureCone_iff_abs_lt.mp hx)
      (mem_futureCone_iff_abs_lt.mp hy) (abs_nonneg _) (abs_nonneg _)
  rw [lorentzInner_apply]; linarith [le_abs_self (x 0 * y 0)]

private lemma lagrange_lorentzInner (u v : Fin 2 → ℝ) :
    (-lorentzInner u v) ^ 2 - lorentzInner u u * lorentzInner v v =
      (u 0 * v 1 - u 1 * v 0) ^ 2 := by simp only [lorentzInner_apply]; ring

/-- **Reversed Cauchy–Schwarz inequality** on `futureCone`. -/
theorem sqrt_mul_le_neg_lorentzInner (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    Real.sqrt (lorentzInner x x * lorentzInner y y) ≤ -lorentzInner x y :=
  Real.sqrt_le_iff.mpr ⟨(neg_pos.mpr (lorentzInner_neg_of_mem_futureCone hx hy)).le,
    by linarith [lagrange_lorentzInner x y, sq_nonneg (x 0 * y 1 - x 1 * y 0)]⟩

/-- Equality of radial projections on `futureCone` iff positive proportionality. -/
theorem unitNormalize_eq_iff_exists_pos_smul (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    unitNormalize x = unitNormalize y ↔ ∃ c : ℝ, 0 < c ∧ y = c • x := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hcy⟩ ↦ hcy ▸ (unitNormalize_smul_pos hc x).symm⟩
  have hsy := Real.sqrt_pos.mpr (neg_pos.mpr hy.1)
  exact ⟨Real.sqrt (-lorentzInner y y) / Real.sqrt (-lorentzInner x x),
    div_pos hsy (Real.sqrt_pos.mpr (neg_pos.mpr hx.1)), by
      rw [div_eq_mul_inv, mul_smul, ← unitNormalize_def, heq, unitNormalize_def,
        smul_inv_smul₀ hsy.ne']⟩

/-- Equality in reversed Cauchy–Schwarz on `futureCone` holds iff $y = c x$ for some $c > 0$. -/
theorem sqrt_mul_eq_neg_lorentzInner_iff_exists_pos_smul
    (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    Real.sqrt (lorentzInner x x * lorentzInner y y) = -lorentzInner x y ↔
      ∃ c : ℝ, 0 < c ∧ y = c • x := by
  rw [Real.sqrt_eq_iff_eq_sq (mul_pos_of_neg_of_neg hx.1 hy.1).le
    (neg_pos.mpr (lorentzInner_neg_of_mem_futureCone hx hy)).le]
  refine ⟨fun hsq ↦ ?_, fun ⟨c, _, hcy⟩ ↦ by
    subst hcy; simp only [lorentzInner_smul_left, lorentzInner_smul_right]; ring⟩
  have hdet := sq_eq_zero_iff.mp (show (x 0 * y 1 - x 1 * y 0) ^ 2 = 0 by
    linarith [lagrange_lorentzInner x y])
  refine ⟨y 1 / x 1, div_pos hy.2 hx.2, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
    have hx1 := hx.2.ne'; field_simp; linarith
  · simp [div_mul_cancel₀ _ hx.2.ne']

/-- Equality in reversed Cauchy–Schwarz on `futureCone` holds iff
`unitNormalize x = unitNormalize y`. -/
theorem sqrt_mul_eq_neg_lorentzInner_iff_unitNormalize_eq
    (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    Real.sqrt (lorentzInner x x * lorentzInner y y) = -lorentzInner x y ↔
      unitNormalize x = unitNormalize y :=
  (sqrt_mul_eq_neg_lorentzInner_iff_exists_pos_smul hx hy).trans
    (unitNormalize_eq_iff_exists_pos_smul hx hy).symm

private lemma one_le_neg_lorentzInner_div_sqrt (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    1 ≤ -lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y) :=
  (one_le_div (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hx.1 hy.1))).mpr
    (sqrt_mul_le_neg_lorentzInner hx hy)

/-- The Lorentzian angle (`\eqref{eq:angle}`) between future timelike vectors. -/
noncomputable def lorentzAngle (x y : Fin 2 → ℝ) : ℝ :=
  Real.arcosh (-lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y))
lemma lorentzAngle_def (x y : Fin 2 → ℝ) : lorentzAngle x y =
    Real.arcosh (-lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y)) := by rfl

/-- Symmetry of `lorentzAngle`. -/
theorem lorentzAngle_comm (x y : Fin 2 → ℝ) : lorentzAngle x y = lorentzAngle y x := by
  rw [lorentzAngle_def, lorentzAngle_def, lorentzInner_comm x y,
    mul_comm (lorentzInner x x) (lorentzInner y y)]

/-- Nonnegativity of `lorentzAngle` on `futureCone`. -/
theorem lorentzAngle_nonneg (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    0 ≤ lorentzAngle x y := Real.arcosh_nonneg (one_le_neg_lorentzInner_div_sqrt hx hy)

/-- Defining hyperbolic cosine identity (`\eqref{eq:angle}`) for `lorentzAngle` on `futureCone`. -/
theorem cosh_lorentzAngle (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    Real.cosh (lorentzAngle x y) =
      -lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y) :=
  Real.cosh_arcosh (one_le_neg_lorentzInner_div_sqrt hx hy)

/-- Every pair $x, y \in \mathcal{F}$ admits a unique $\varphi \ge 0$ solving `\eqref{eq:angle}`. -/
theorem existsUnique_nonneg_cosh_eq_of_mem_futureCone (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    ∃! φ : ℝ, 0 ≤ φ ∧
      Real.cosh φ = -lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y) :=
  ⟨lorentzAngle x y, ⟨lorentzAngle_nonneg hx hy, cosh_lorentzAngle hx hy⟩,
    fun _ ⟨hφ, hcosh⟩ ↦ by rw [lorentzAngle_def, ← hcosh, Real.arcosh_cosh hφ]⟩

/-- When `unitNormalize x ≠ unitNormalize y`, a unique $\varphi > 0$ solves `\eqref{eq:angle}`. -/
theorem existsUnique_pos_cosh_eq_of_unitNormalize_ne
    (hx : x ∈ futureCone) (hy : y ∈ futureCone) (hne : unitNormalize x ≠ unitNormalize y) :
    ∃! φ : ℝ, 0 < φ ∧
      Real.cosh φ = -lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y) := by
  have hs := Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hx.1 hy.1)
  have hlt := (one_lt_div hs).mpr (lt_of_le_of_ne (sqrt_mul_le_neg_lorentzInner hx hy)
    (mt (sqrt_mul_eq_neg_lorentzInner_iff_unitNormalize_eq hx hy).mp hne))
  exact ⟨lorentzAngle x y, ⟨Real.arcosh_pos hlt, cosh_lorentzAngle hx hy⟩,
    fun _ ⟨hφ, hcosh⟩ ↦ by rw [lorentzAngle_def, ← hcosh, Real.arcosh_cosh hφ.le]⟩

/-- Distinct $x \ne y \in \mathbb{H}$ admit a unique $\varphi > 0$ solving `\eqref{eq:angle}`. -/
theorem existsUnique_pos_cosh_eq_of_mem_unitHyperbola_ne
    (hx : x ∈ unitHyperbola) (hy : y ∈ unitHyperbola) (hne : x ≠ y) :
    ∃! φ : ℝ, 0 < φ ∧
      Real.cosh φ = -lorentzInner x y / Real.sqrt (lorentzInner x x * lorentzInner y y) :=
  existsUnique_pos_cosh_eq_of_unitNormalize_ne (unitHyperbola_subset_futureCone hx)
    (unitHyperbola_subset_futureCone hy) (by simpa [hx, hy] using hne)

/-- Formalization note for Equation (1): when $y = x \in \mathcal{F}$, no $\varphi > 0$
satisfies the defining hyperbolic cosine equation. -/
theorem not_exists_pos_cosh_eq_self_of_mem_futureCone (hx : x ∈ futureCone) :
    ¬ ∃ φ : ℝ, 0 < φ ∧
      Real.cosh φ = -lorentzInner x x / Real.sqrt (lorentzInner x x * lorentzInner x x) := by
  rintro ⟨φ, hφ, hcosh⟩; have hneg := neg_pos.mpr hx.1
  rw [show lorentzInner x x * lorentzInner x x = (-lorentzInner x x) ^ 2 by ring,
    Real.sqrt_sq hneg.le, div_self hneg.ne'] at hcosh
  linarith [Real.one_lt_cosh.mpr hφ.ne']

/-- `lorentzAngle` is unchanged by radial projection onto `unitHyperbola`. -/
theorem lorentzAngle_unitNormalize (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    lorentzAngle (unitNormalize x) (unitNormalize y) = lorentzAngle x y := by
  have hpx := neg_pos.mpr hx.1
  have hsx := Real.sqrt_pos.mpr hpx; have hsy := Real.sqrt_pos.mpr (neg_pos.mpr hy.1)
  rw [lorentzAngle_def, lorentzAngle_def, (unitNormalize_mem_unitHyperbola hx).1,
    (unitNormalize_mem_unitHyperbola hy).1, show (-1 : ℝ) * -1 = 1 by norm_num, Real.sqrt_one,
    div_one, unitNormalize_def, unitNormalize_def, lorentzInner_smul_left, lorentzInner_smul_right,
    show lorentzInner x x * lorentzInner y y = (-lorentzInner x x) * (-lorentzInner y y) by ring,
    Real.sqrt_mul hpx.le]
  congr 1; field_simp [hsx.ne', hsy.ne']

end FutureConeAngle

/-- The Lorentzian angle between `rapidityVec α` and `rapidityVec β` is $|\alpha - \beta|$. -/
theorem lorentzAngle_rapidityVec (α β : ℝ) :
    lorentzAngle (rapidityVec α) (rapidityVec β) = |α - β| := by
  rw [lorentzAngle_def, (rapidityVec_mem_unitHyperbola α).1, (rapidityVec_mem_unitHyperbola β).1,
    show (-1 : ℝ) * -1 = 1 by norm_num, Real.sqrt_one, div_one, lorentzInner_apply,
    rapidityVec_zero_apply, rapidityVec_one_apply, rapidityVec_zero_apply, rapidityVec_one_apply,
    show -(Real.sinh α * Real.sinh β - Real.cosh α * Real.cosh β) = Real.cosh (α - β) by
      rw [Real.cosh_sub]; ring,
    ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- Hyperbolic translation matrix (`\eqref{eq:hyp trans}`). -/
noncomputable def hypTransMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]]
lemma hypTransMatrix_def (t : ℝ) :
    hypTransMatrix t = Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := by
  rfl

section HypTransEntries
variable (t : ℝ) (x : Fin 2 → ℝ)
@[simp, grind =] lemma hypTransMatrix_zero_zero : hypTransMatrix t 0 0 = Real.cosh t := by rfl
@[simp, grind =] lemma hypTransMatrix_zero_one : hypTransMatrix t 0 1 = Real.sinh t := by rfl
@[simp, grind =] lemma hypTransMatrix_one_zero : hypTransMatrix t 1 0 = Real.sinh t := by rfl
@[simp, grind =] lemma hypTransMatrix_one_one : hypTransMatrix t 1 1 = Real.cosh t := by rfl
@[simp, grind =] lemma mulVec_hypTransMatrix_zero :
    (hypTransMatrix t).mulVec x 0 = Real.cosh t * x 0 + Real.sinh t * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma mulVec_hypTransMatrix_one :
    (hypTransMatrix t).mulVec x 1 = Real.sinh t * x 0 + Real.cosh t * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
end HypTransEntries

/-- Every hyperbolic translation $H_t$ has determinant $1$. -/
theorem det_hypTransMatrix (t : ℝ) : (hypTransMatrix t).det = 1 := by
  rw [Matrix.det_fin_two]; simp; linear_combination Real.cosh_sq_sub_sinh_sq t
/-- At $t = 0$, $H_0$ is the identity matrix. -/
@[simp] theorem hypTransMatrix_zero : hypTransMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- One-parameter subgroup law $H_{s + t} = H_s H_t$. -/
theorem hypTransMatrix_add (s t : ℝ) :
    hypTransMatrix (s + t) = hypTransMatrix s * hypTransMatrix t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      hypTransMatrix_zero_zero, hypTransMatrix_zero_one, hypTransMatrix_one_zero,
      hypTransMatrix_one_one, Real.cosh_add, Real.sinh_add] <;> ring

/-- Left inverse cancellation `H_{-t} (H_t x) = x`. -/
theorem mulVec_hypTransMatrix_neg_cancel (t : ℝ) (x : Fin 2 → ℝ) :
    (hypTransMatrix (-t)).mulVec ((hypTransMatrix t).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← hypTransMatrix_add, neg_add_cancel, hypTransMatrix_zero,
    Matrix.one_mulVec]
/-- Right inverse cancellation `H_t (H_{-t} x) = x`. -/
theorem mulVec_hypTransMatrix_cancel_neg (t : ℝ) (x : Fin 2 → ℝ) :
    (hypTransMatrix t).mulVec ((hypTransMatrix (-t)).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← hypTransMatrix_add, add_neg_cancel, hypTransMatrix_zero,
    Matrix.one_mulVec]
/-- Integer additive action `H_{(a + b) t} x = H_{a t} (H_{b t} x)`. -/
theorem mulVec_hypTransMatrix_int_add (t : ℝ) (a b : ℤ) (x : Fin 2 → ℝ) :
    (hypTransMatrix (((a + b : ℤ) : ℝ) * t)).mulVec x =
      (hypTransMatrix (a * t)).mulVec ((hypTransMatrix (b * t)).mulVec x) := by
  rw [show ((a + b : ℤ) : ℝ) * t = a * t + b * t by push_cast; ring, hypTransMatrix_add,
    Matrix.mulVec_mulVec]

/-- $H_t$ shifts rapidities by $t$. -/
theorem hypTransMatrix_mulVec_rapidityVec (t θ : ℝ) :
    (hypTransMatrix t).mulVec (rapidityVec θ) = rapidityVec (θ + t) := by
  ext i; fin_cases i <;> simp [Real.sinh_add, Real.cosh_add] <;> ring
/-- `hypTransMatrix t` commutes with `rightTangent`. -/
theorem hypTransMatrix_mulVec_rightTangent (t : ℝ) (η : Fin 2 → ℝ) :
    (hypTransMatrix t).mulVec (rightTangent η) = rightTangent ((hypTransMatrix t).mulVec η) := by
  ext i; fin_cases i <;> simp <;> ring
/-- Decomposition `H_t η = cosh t • η + sinh t • rightTangent η`. -/
theorem hypTransMatrix_mulVec_eq_cosh_add_sinh_rightTangent (t : ℝ) (η : Fin 2 → ℝ) :
    (hypTransMatrix t).mulVec η = Real.cosh t • η + Real.sinh t • rightTangent η := by
  ext i; fin_cases i <;> simp; ring

/-- Hyperbolic translations are linear isometries of `lorentzInner`. -/
theorem lorentzInner_hypTransMatrix (t : ℝ) (x y : Fin 2 → ℝ) :
    lorentzInner ((hypTransMatrix t).mulVec x) ((hypTransMatrix t).mulVec y) =
      lorentzInner x y := by
  simp only [lorentzInner_apply, mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one]
  linear_combination (x 0 * y 0 - x 1 * y 1) * Real.cosh_sq_sub_sinh_sq t

/-- Hyperbolic translations preserve `lorentzAngle`. -/
theorem lorentzAngle_hypTransMatrix (t : ℝ) (x y : Fin 2 → ℝ) :
    lorentzAngle ((hypTransMatrix t).mulVec x) ((hypTransMatrix t).mulVec y) =
      lorentzAngle x y := by simp only [lorentzAngle_def, lorentzInner_hypTransMatrix]

/-- `H_t` preserves membership in `futureCone`. -/
theorem mem_futureCone_hypTransMatrix {t : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ futureCone) :
    (hypTransMatrix t).mulVec x ∈ futureCone := by
  refine ⟨by rw [lorentzInner_hypTransMatrix]; exact hx.1, ?_⟩
  have hcs : |Real.sinh t| < Real.cosh t := by
    have hlt := sq_lt_sq.mp (show Real.sinh t ^ 2 < Real.cosh t ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq t])
    rwa [abs_of_pos (Real.cosh_pos t)] at hlt
  have hmul : |Real.sinh t * x 0| < Real.cosh t * x 1 := by
    rw [abs_mul]; exact mul_lt_mul'' hcs (mem_futureCone_iff_abs_lt.mp hx) (abs_nonneg _)
      (abs_nonneg _)
  rw [mulVec_hypTransMatrix_one]; linarith [neg_le_abs (Real.sinh t * x 0)]

/-- Global invariance of `futureCone` under $H_t$. -/
theorem image_hypTransMatrix_futureCone (t : ℝ) :
    (hypTransMatrix t).mulVec '' futureCone = futureCone := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mem_futureCone_hypTransMatrix hx,
    fun hy ↦ ⟨(hypTransMatrix (-t)).mulVec y, mem_futureCone_hypTransMatrix hy,
      mulVec_hypTransMatrix_cancel_neg t y⟩⟩

/-- `H_t` preserves membership in `unitHyperbola`. -/
theorem mem_unitHyperbola_hypTransMatrix {t : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ unitHyperbola) :
    (hypTransMatrix t).mulVec x ∈ unitHyperbola :=
  ⟨by rw [lorentzInner_hypTransMatrix]; exact hx.1,
    (mem_futureCone_hypTransMatrix (unitHyperbola_subset_futureCone hx)).2⟩

/-- Global invariance of `unitHyperbola` under $H_t$. -/
theorem image_hypTransMatrix_unitHyperbola (t : ℝ) :
    (hypTransMatrix t).mulVec '' unitHyperbola = unitHyperbola := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mem_unitHyperbola_hypTransMatrix hx,
    fun hy ↦ ⟨(hypTransMatrix (-t)).mulVec y, mem_unitHyperbola_hypTransMatrix hy,
      mulVec_hypTransMatrix_cancel_neg t y⟩⟩

/-- Hyperbolic translation $H_t$ bundled as an element of $\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def hypTransGL (t : ℝ) : GL (Fin 2) ℝ where
  val := hypTransMatrix t
  inv := hypTransMatrix (-t)
  val_inv := by rw [← hypTransMatrix_add, add_neg_cancel, hypTransMatrix_zero]
  inv_val := by rw [← hypTransMatrix_add, neg_add_cancel, hypTransMatrix_zero]
@[simp, grind =] lemma coe_hypTransGL (t : ℝ) :
    (hypTransGL t : Matrix (Fin 2) (Fin 2) ℝ) = hypTransMatrix t := by rfl
/-- Action of `hypTransGL t` on $\mathbb{R}^2$ coincides with `(hypTransMatrix t).mulVec`. -/
theorem coe_hypTransGL_mulVec (t : ℝ) (x : Fin 2 → ℝ) :
    hypTransGL t • x = (hypTransMatrix t).mulVec x := by rfl
/-- At $t = 0$, `hypTransGL 0 = 1`. -/
@[simp] theorem hypTransGL_zero : hypTransGL 0 = 1 := Units.ext hypTransMatrix_zero
/-- Group homomorphism law $H_{s + t} = H_s H_t$ in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem hypTransGL_add (s t : ℝ) : hypTransGL (s + t) = hypTransGL s * hypTransGL t :=
  Units.ext (hypTransMatrix_add s t)
/-- Integer powers of $H_t$ satisfy $H_t^k = H_{k t}$. -/
theorem hypTransGL_zpow (t : ℝ) (k : ℤ) : hypTransGL t ^ k = hypTransGL (k * t) := by
  let φ : Multiplicative ℝ →* GL (Fin 2) ℝ :=
    { toFun := fun s ↦ hypTransGL (Multiplicative.toAdd s)
      map_one' := hypTransGL_zero, map_mul' := fun _ _ ↦ hypTransGL_add _ _ }
  simpa [φ, zsmul_eq_mul] using (φ.map_zpow (Multiplicative.ofAdd t) k).symm

/-- The subgroup $\langle H_t \rangle \le \mathrm{GL}_2(\mathbb{R})$ generated by $H_t$. -/
noncomputable def hypTransGroup (t : ℝ) : Subgroup (GL (Fin 2) ℝ) := Subgroup.zpowers (hypTransGL t)
lemma hypTransGroup_def (t : ℝ) : hypTransGroup t = Subgroup.zpowers (hypTransGL t) := by rfl
@[simp, grind =] lemma mem_hypTransGroup_iff {t : ℝ} {g : GL (Fin 2) ℝ} :
    g ∈ hypTransGroup t ↔ ∃ k : ℤ, hypTransGL t ^ k = g := Subgroup.mem_zpowers_iff

/-- For $t > 0$, $\langle H_t \rangle$ is infinite cyclic, isomorphic to `Multiplicative ℤ`. -/
noncomputable def hypTransGroupEquivInt {t : ℝ} (ht : 0 < t) :
    Multiplicative ℤ ≃* hypTransGroup t := by
  let f : Multiplicative ℤ →* hypTransGroup t :=
    { toFun := fun k ↦ ⟨hypTransGL t ^ Multiplicative.toAdd k, Subgroup.zpow_mem_zpowers _ _⟩
      map_one' := Subtype.ext (zpow_zero _)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul, toAdd_mul, zpow_add]) }
  refine MulEquiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.mk.injEq, hypTransGL_zpow] at hab
    have hmat : hypTransMatrix (((Multiplicative.toAdd a : ℤ) : ℝ) * t) =
        hypTransMatrix (((Multiplicative.toAdd b : ℤ) : ℝ) * t) :=
      congrArg (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) hab
    have hsinh : Real.sinh (((Multiplicative.toAdd a : ℤ) : ℝ) * t) =
        Real.sinh (((Multiplicative.toAdd b : ℤ) : ℝ) * t) :=
      congrFun (congrFun hmat 0) 1
    exact Multiplicative.toAdd.injective
      (Int.cast_injective (mul_right_cancel₀ ht.ne' (Real.sinh_injective hsinh)))
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; exact ⟨Multiplicative.ofAdd k, rfl⟩
@[simp] lemma coe_hypTransGroupEquivInt_apply {t : ℝ} (ht : 0 < t) (k : Multiplicative ℤ) :
    ((hypTransGroupEquivInt ht k : hypTransGroup t) : GL (Fin 2) ℝ) =
      hypTransGL t ^ Multiplicative.toAdd k := by rfl

/-- Hyperbolic translations have determinant $1$ and therefore preserve planar Lebesgue measure. -/
theorem volume_image_hypTransMatrix (t : ℝ) (s : Set (Fin 2 → ℝ)) :
    MeasureTheory.volume ((hypTransMatrix t).mulVec '' s) = MeasureTheory.volume s := by
  have hlin : (hypTransMatrix t).mulVec = (Matrix.toLin' (hypTransMatrix t) : _ → _) := rfl
  rw [hlin, MeasureTheory.Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix']
  simp [det_hypTransMatrix]


/-! ### Section 8: Higher-dimensional $\Gamma$-convex polyhedra in Minkowski space -/

/-- The open future timelike cone in $(d + 1)$-dimensional Minkowski space. -/
def minkowskiFutureCone (d : ℕ) : Set ((Fin 1 → ℝ) × (Fin d → ℝ)) :=
  {p | PseudoEuclidean.signatureBilin 1 d ℝ p p < 0 ∧ 0 < p.1 0}
lemma minkowskiFutureCone_def (d : ℕ) :
    minkowskiFutureCone d = {p | PseudoEuclidean.signatureBilin 1 d ℝ p p < 0 ∧ 0 < p.1 0} := by
  rfl
@[simp, grind =] lemma mem_minkowskiFutureCone_iff {d : ℕ} {p : (Fin 1 → ℝ) × (Fin d → ℝ)} :
    p ∈ minkowskiFutureCone d ↔
      PseudoEuclidean.signatureBilin 1 d ℝ p p < 0 ∧ 0 < p.1 0 := Iff.rfl

/-- The upper hyperboloid sheet $\mathbb{H}^d$ in $(d + 1)$-dimensional Minkowski space. -/
def hyperboloidSheet (d : ℕ) : Set ((Fin 1 → ℝ) × (Fin d → ℝ)) :=
  {p | PseudoEuclidean.signatureBilin 1 d ℝ p p = -1 ∧ 0 < p.1 0}
lemma hyperboloidSheet_def (d : ℕ) :
    hyperboloidSheet d = {p | PseudoEuclidean.signatureBilin 1 d ℝ p p = -1 ∧ 0 < p.1 0} := by rfl
@[simp, grind =] lemma mem_hyperboloidSheet_iff {d : ℕ} {p : (Fin 1 → ℝ) × (Fin d → ℝ)} :
    p ∈ hyperboloidSheet d ↔
      PseudoEuclidean.signatureBilin 1 d ℝ p p = -1 ∧ 0 < p.1 0 := Iff.rfl
/-- `hyperboloidSheet d` is contained in `minkowskiFutureCone d`. -/
theorem hyperboloidSheet_subset_minkowskiFutureCone (d : ℕ) :
    hyperboloidSheet d ⊆ minkowskiFutureCone d := fun _ ⟨hq, hp0⟩ ↦ ⟨by linarith, hp0⟩

/-- Future-side closed half-space bounded by $a^\bot$. -/
def minkowskiInwardHalfSpace {d : ℕ} (a : (Fin 1 → ℝ) × (Fin d → ℝ)) :
    Set ((Fin 1 → ℝ) × (Fin d → ℝ)) :=
  {x | PseudoEuclidean.signatureBilin 1 d ℝ x a ≤ PseudoEuclidean.signatureBilin 1 d ℝ a a}
lemma minkowskiInwardHalfSpace_def {d : ℕ} (a : (Fin 1 → ℝ) × (Fin d → ℝ)) :
    minkowskiInwardHalfSpace a = {x | PseudoEuclidean.signatureBilin 1 d ℝ x a ≤
      PseudoEuclidean.signatureBilin 1 d ℝ a a} := by rfl
@[simp, grind =] lemma mem_minkowskiInwardHalfSpace_iff {d : ℕ}
    {a x : (Fin 1 → ℝ) × (Fin d → ℝ)} : x ∈ minkowskiInwardHalfSpace a ↔
      PseudoEuclidean.signatureBilin 1 d ℝ x a ≤ PseudoEuclidean.signatureBilin 1 d ℝ a a :=
  Iff.rfl

section GammaPolyhedronDefs

variable {d n : ℕ}
  (Γ : Subgroup (((Fin 1 → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin d → ℝ))))
  (η : Fin n → (Fin 1 → ℝ) × (Fin d → ℝ)) (h : Fin n → ℝ)

/-- A $\Gamma$-convex polyhedron in $(d + 1)$-dimensional Minkowski space. -/
def gammaConvexPolyhedron : Set ((Fin 1 → ℝ) × (Fin d → ℝ)) :=
  ⋂ (γ : Γ) (i : Fin n), minkowskiInwardHalfSpace (γ.1 (h i • η i))
lemma gammaConvexPolyhedron_def : gammaConvexPolyhedron Γ η h =
    ⋂ (γ : Γ) (i : Fin n), minkowskiInwardHalfSpace (γ.1 (h i • η i)) := by rfl
/-- Every $\Gamma$-convex polyhedron is convex. -/
theorem convex_gammaConvexPolyhedron : Convex ℝ (gammaConvexPolyhedron Γ η h) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦
    (convex_Iic _).linear_preimage ((PseudoEuclidean.signatureBilin 1 d ℝ).flip _)
/-- Every $\Gamma$-convex polyhedron is closed. -/
theorem isClosed_gammaConvexPolyhedron : IsClosed (gammaConvexPolyhedron Γ η h) := by
  refine isClosed_iInter fun γ ↦ isClosed_iInter fun i ↦ ?_
  set a := γ.1 (h i • η i)
  rw [show minkowskiInwardHalfSpace a = (PseudoEuclidean.signatureBilinCLM 1 d a) ⁻¹'
      Set.Iic (PseudoEuclidean.signatureBilin 1 d ℝ a a) by
    ext x; rw [mem_minkowskiInwardHalfSpace_iff, Set.mem_preimage, Set.mem_Iic,
      PseudoEuclidean.signatureBilinCLM_apply, PseudoEuclidean.signatureBilin_comm]]
  exact isClosed_Iic.preimage (PseudoEuclidean.signatureBilinCLM 1 d a).continuous

end GammaPolyhedronDefs

section GammaPolyhedronProps
variable {d n : ℕ}
  {Γ : Subgroup (((Fin 1 → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin d → ℝ)))}
  {η : Fin n → (Fin 1 → ℝ) × (Fin d → ℝ)} {h : Fin n → ℝ}

@[simp, grind =] lemma mem_gammaConvexPolyhedron_iff {x : (Fin 1 → ℝ) × (Fin d → ℝ)} :
    x ∈ gammaConvexPolyhedron Γ η h ↔
      ∀ γ ∈ Γ, ∀ i : Fin n, x ∈ minkowskiInwardHalfSpace (γ (h i • η i)) := by
  simp [gammaConvexPolyhedron_def]

/-- When $\Gamma$ consists of orthochronous linear isometries of `signatureBilin 1 d ℝ`, every
$\Gamma$-convex polyhedron with $\eta_i \in \mathbb{H}^d$ and $h_i > 0$ is nonempty. -/
theorem gammaConvexPolyhedron_nonempty
    (hΓ_iso : Γ ≤ (PseudoEuclidean.signatureBilin 1 d ℝ).isometryGroup)
    (hΓ_orth : ∀ γ ∈ Γ, Set.MapsTo γ (minkowskiFutureCone d) (minkowskiFutureCone d))
    (hη : ∀ i, η i ∈ hyperboloidSheet d) (hh : ∀ i, 0 < h i) :
    (gammaConvexPolyhedron Γ η h).Nonempty := by
  let M : ℝ := 1 + ∑ j : Fin n, h j
  refine ⟨(fun _ ↦ M, 0), mem_gammaConvexPolyhedron_iff.mpr fun γ hγ i ↦ ?_⟩
  have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp (hΓ_iso hγ)
  have hγη_fut := hΓ_orth γ hγ (hyperboloidSheet_subset_minkowskiFutureCone d (hη i))
  have hγη_norm : PseudoEuclidean.signatureBilin 1 d ℝ (γ (η i)) (γ (η i)) = -1 := by
    rw [hiso]; exact (hη i).1
  have htime_ge : 1 ≤ (γ (η i)).1 0 := by
    rw [PseudoEuclidean.signatureBilin_apply, Fin.sum_univ_one] at hγη_norm
    have hsq : 1 ≤ ((γ (η i)).1 0) ^ 2 :=
      by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_self_nonneg ((γ (η i)).2 j)]
    have habs : 1 ≤ |(γ (η i)).1 0| := by simpa using Real.sqrt_le_sqrt hsq
    rwa [abs_of_pos hγη_fut.2] at habs
  have hM_gt : h i < M :=
    by linarith [Finset.single_le_sum (fun j _ ↦ (hh j).le) (Finset.mem_univ i)]
  rw [mem_minkowskiInwardHalfSpace_iff, hiso (h i • η i) (h i • η i), map_smul,
    show PseudoEuclidean.signatureBilin 1 d ℝ (fun _ ↦ M, 0) (h i • γ (η i)) =
      -M * h i * (γ (η i)).1 0 by simp [PseudoEuclidean.signatureBilin_apply]; ring,
    show PseudoEuclidean.signatureBilin 1 d ℝ (h i • η i) (h i • η i) = -(h i ^ 2) by
      rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, (hη i).1]; ring]
  nlinarith [hh i, le_mul_of_one_le_right (mul_pos ((hh i).trans hM_gt) (hh i)).le htime_ge]

/-- Global invariance of `gammaConvexPolyhedron Γ η h` under every isometry $\gamma \in \Gamma$. -/
theorem image_gammaConvexPolyhedron
    (hΓ_iso : Γ ≤ (PseudoEuclidean.signatureBilin 1 d ℝ).isometryGroup)
    (η : Fin n → (Fin 1 → ℝ) × (Fin d → ℝ)) (h : Fin n → ℝ)
    {γ : ((Fin 1 → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin d → ℝ))} (hγ : γ ∈ Γ) :
    γ '' gammaConvexPolyhedron Γ η h = gammaConvexPolyhedron Γ η h := by
  have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp (hΓ_iso hγ)
  ext y; simp only [Set.mem_image, mem_gammaConvexPolyhedron_iff, mem_minkowskiInwardHalfSpace_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ δ hδ i ↦ ?_, fun hy ↦ ⟨γ.symm y, fun δ hδ i ↦ ?_, γ.apply_symm_apply y⟩⟩
  · subst hxy; have hx' := hx (γ⁻¹ * δ) (Γ.mul_mem (Γ.inv_mem hγ) hδ) i
    have happ : (γ⁻¹ * δ) (h i • η i) = γ.symm (δ (h i • η i)) := rfl; rw [happ] at hx'
    have h1 := hiso x (γ.symm (δ (h i • η i)))
    have h2 := hiso (γ.symm (δ (h i • η i))) (γ.symm (δ (h i • η i)))
    simp only [LinearEquiv.apply_symm_apply] at h1 h2; linarith
  · have hy' := hy (γ * δ) (Γ.mul_mem hγ hδ) i
    have happ : (γ * δ) (h i • η i) = γ (δ (h i • η i)) := rfl
    rw [happ, show y = γ (γ.symm y) from (γ.apply_symm_apply y).symm, hiso, hiso] at hy'; exact hy'
end GammaPolyhedronProps

/-- Linear isometric equivalence between $(1 + 1)$-dimensional Minkowski space and the Lorentz
plane at $d = 1$, given by $p \mapsto (p_2(0), p_1(0))$. -/
def minkowskiPlaneEquiv : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.2 0, p.1 0]
  invFun v := (fun _ ↦ v 1, fun _ ↦ v 0)
  left_inv p := by ext i <;> [fin_cases i; fin_cases i] <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma minkowskiPlaneEquiv_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    minkowskiPlaneEquiv p = ![p.2 0, p.1 0] := by rfl
@[simp, grind =] lemma minkowskiPlaneEquiv_symm_apply (v : Fin 2 → ℝ) :
    minkowskiPlaneEquiv.symm v = (fun _ ↦ v 1, fun _ ↦ v 0) := by rfl
/-- `minkowskiPlaneEquiv` intertwines `signatureBilin 1 1 ℝ` with `lorentzInner`. -/
theorem lorentzInner_minkowskiPlaneEquiv (p q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    lorentzInner (minkowskiPlaneEquiv p) (minkowskiPlaneEquiv q) =
      PseudoEuclidean.signatureBilin 1 1 ℝ p q := by
  simp [PseudoEuclidean.signatureBilin_apply]; ring

/-- Hyperbolic translation $H_t$ transported to $(1 + 1)$-dimensional Minkowski space. -/
noncomputable def minkowskiHypTransEquiv (t : ℝ) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  minkowskiPlaneEquiv.trans <|
    (Matrix.GeneralLinearGroup.toLin (hypTransGL t)).toLinearEquiv.trans minkowskiPlaneEquiv.symm
@[simp, grind =] lemma minkowskiHypTransEquiv_apply (t : ℝ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    minkowskiHypTransEquiv t p =
      minkowskiPlaneEquiv.symm ((hypTransMatrix t).mulVec (minkowskiPlaneEquiv p)) := by rfl

/-- Integer powers of `minkowskiHypTransEquiv t` equal `minkowskiHypTransEquiv (k * t)`. -/
theorem minkowskiHypTransEquiv_zpow (t : ℝ) (k : ℤ) :
    minkowskiHypTransEquiv t ^ k = minkowskiHypTransEquiv (k * t) := by
  let ψ : Multiplicative ℝ →* (((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ))) :=
    { toFun := fun s ↦ minkowskiHypTransEquiv (Multiplicative.toAdd s)
      map_one' := LinearEquiv.ext fun p ↦ by
        simp only [toAdd_one, minkowskiHypTransEquiv_apply, hypTransMatrix_zero,
          Matrix.one_mulVec, LinearEquiv.symm_apply_apply]; rfl
      map_mul' := fun s₁ s₂ ↦ LinearEquiv.ext fun p ↦ by
        change minkowskiHypTransEquiv _ p = minkowskiHypTransEquiv _ (minkowskiHypTransEquiv _ p)
        simp only [toAdd_mul, minkowskiHypTransEquiv_apply, LinearEquiv.apply_symm_apply,
          hypTransMatrix_add, Matrix.mulVec_mulVec] }
  simpa [ψ, zsmul_eq_mul] using (ψ.map_zpow (Multiplicative.ofAdd t) k).symm

/-- The cyclic subgroup $\langle H_t \rangle$ realized on $(1 + 1)$-dimensional Minkowski space. -/
noncomputable def minkowskiHypTransGroup (t : ℝ) :
    Subgroup (((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ))) :=
  Subgroup.zpowers (minkowskiHypTransEquiv t)
lemma minkowskiHypTransGroup_def (t : ℝ) :
    minkowskiHypTransGroup t = Subgroup.zpowers (minkowskiHypTransEquiv t) := by rfl
@[simp, grind =] lemma mem_minkowskiHypTransGroup_iff {t : ℝ}
    {γ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ))} :
    γ ∈ minkowskiHypTransGroup t ↔ ∃ k : ℤ, minkowskiHypTransEquiv t ^ k = γ :=
  Subgroup.mem_zpowers_iff

/-- `minkowskiHypTransGroup t` consists of linear isometries of `signatureBilin 1 1 ℝ`. -/
theorem minkowskiHypTransGroup_le_isometryGroup (t : ℝ) :
    minkowskiHypTransGroup t ≤ (PseudoEuclidean.signatureBilin 1 1 ℝ).isometryGroup := by
  rintro γ hγ; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
  rw [minkowskiHypTransEquiv_zpow, LinearMap.BilinForm.mem_isometryGroup_iff]; intro p q
  rw [← lorentzInner_minkowskiPlaneEquiv, ← lorentzInner_minkowskiPlaneEquiv (p := p),
    minkowskiHypTransEquiv_apply, minkowskiHypTransEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, lorentzInner_hypTransMatrix]

/-- Every element of `minkowskiHypTransGroup t` preserves `minkowskiFutureCone 1`. -/
theorem mapsTo_minkowskiHypTransGroup_minkowskiFutureCone (t : ℝ) :
    ∀ γ ∈ minkowskiHypTransGroup t,
      Set.MapsTo γ (minkowskiFutureCone 1) (minkowskiFutureCone 1) := by
  rintro γ hγ p hp; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
  rw [minkowskiHypTransEquiv_zpow]
  have himg := mem_futureCone_hypTransMatrix (t := k * t)
    ⟨by rw [lorentzInner_minkowskiPlaneEquiv]; exact hp.1, hp.2⟩
  refine ⟨?_, by simpa [minkowskiHypTransEquiv_apply] using himg.2⟩
  rw [← lorentzInner_minkowskiPlaneEquiv, minkowskiHypTransEquiv_apply,
    LinearEquiv.apply_symm_apply]; exact himg.1


end Papers.arxiv_1111_3511
