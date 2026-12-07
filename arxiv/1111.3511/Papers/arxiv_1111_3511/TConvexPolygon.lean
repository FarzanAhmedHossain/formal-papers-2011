module

public import Papers.arxiv_1111_3511.LorentzPlane

import Mathlib.Analysis.Real.Cardinality

/-!
# $t$-Convex Polygons in the Lorentzian Plane

Formalization of Section 3 (and the $d = 1$ specialization of Section 8) of François Fillastre,
*Polygons of the Lorentzian plane and spherical simplexes* (`arXiv:1111.3511v2`).

## Main declarations

* `orthLine`, `inwardHalfPlane`, `orthLine_inter_smul_unitHyperbola`.
* `elemTConvexPolygon`, `tConvexPolygon`, `tConvexPolygon_eq_iInter_hypTransGL`.
* `edgeVertex`, `rightSignedDist`, `leftEdgeVertex`, `leftSignedDist`, `rightSignedDist_eq`,
  `leftSignedDist_eq`, `orthLine_inter_adjacent_inwardHalfPlanes`.
* `tConvexPolygon_nonempty`, `tConvexPolygon_ne_univ`, `convex_tConvexPolygon`,
  `isClosed_tConvexPolygon`, `tConvexPolygon_subset_futureCone`,
  `image_hypTransGroup_tConvexPolygon`, `frontier_tConvexPolygon`,
  `countable_nontrivial_sides_tConvexPolygon`, `infinite_nontrivial_sides_tConvexPolygon`.
* `exampleT0`, `hypTransMatrix_exampleT0`, `exampleP1`, `exampleP1_inter_orthLine_eq_image`,
  `lorentzLength_exampleP1_side`, `lorentzAngle_exampleP1_consecutive_normals`.
* `image_minkowskiPlaneEquiv_gammaConvexPolyhedron`.

## Source correspondence

`polymink3b.tex` (`arXiv:1111.3511v2`):
* `\label{sec:tcvxe}`, `\label{def:gen}`: `orthLine`, `inwardHalfPlane`, `elemTConvexPolygon`,
  `tConvexPolygon`, `tConvexPolygon_eq_iInter_hypTransGL`.
* `\label{ex}`: `exampleT0`, `hypTransMatrix_exampleT0`, `exampleP1`,
  `exampleP1_inter_orthLine_eq_image`, `lorentzLength_exampleP1_side`,
  `lorentzAngle_exampleP1_consecutive_normals`.
* Section 3 structural lemma (lines 367–372): `tConvexPolygon_nonempty`, `tConvexPolygon_ne_univ`,
  `convex_tConvexPolygon`, `isClosed_tConvexPolygon`, `tConvexPolygon_subset_futureCone`,
  `image_hypTransGroup_tConvexPolygon`, `frontier_tConvexPolygon`,
  `countable_nontrivial_sides_tConvexPolygon`, `infinite_nontrivial_sides_tConvexPolygon`.
* `\label{lem:longmink}`, `\label{eq: supp num mink}`: `edgeVertex`, `rightSignedDist`,
  `leftEdgeVertex`, `leftSignedDist`, `rightSignedDist_eq`, `leftSignedDist_eq`,
  `orthLine_inter_adjacent_inwardHalfPlanes`.
* `\label{sec:gen}` ($d = 1$ bridge): `image_minkowskiPlaneEquiv_gammaConvexPolyhedron`.
-/

public section

open scoped BigOperators Matrix Pointwise Topology

namespace Papers.arxiv_1111_3511
/-! ### Section 3: $t$-convex polygons, elementary example, structural properties, and edges -/

/-- The Lorentz-orthogonal affine line $a^\bot$ passing through $a$. -/
def orthLine (a : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {x | lorentzInner x a = lorentzInner a a}
lemma orthLine_def (a : Fin 2 → ℝ) : orthLine a = {x | lorentzInner x a = lorentzInner a a} := by
  rfl
@[simp, grind =] lemma mem_orthLine_iff {a x : Fin 2 → ℝ} :
    x ∈ orthLine a ↔ lorentzInner x a = lorentzInner a a := Iff.rfl

/-- Closed inward half-plane $\{x \mid \langle x, a \rangle_1 \le \langle a, a \rangle_1\}$. -/
def inwardHalfPlane (a : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {x | lorentzInner x a ≤ lorentzInner a a}
lemma inwardHalfPlane_def (a : Fin 2 → ℝ) :
    inwardHalfPlane a = {x | lorentzInner x a ≤ lorentzInner a a} := by rfl
@[simp, grind =] lemma mem_inwardHalfPlane_iff {a x : Fin 2 → ℝ} :
    x ∈ inwardHalfPlane a ↔ lorentzInner x a ≤ lorentzInner a a := Iff.rfl

/-- Characterization of `inwardHalfPlane (h • η)` for $\eta \in \mathbb{H}$ and $h > 0$. -/
theorem mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola {η x : Fin 2 → ℝ} {h : ℝ}
    (hη : η ∈ unitHyperbola) (hh : 0 < h) :
    x ∈ inwardHalfPlane (h • η) ↔ lorentzInner x η ≤ -h := by
  rw [mem_inwardHalfPlane_iff, lorentzInner_smul_right, lorentzInner_smul_left,
    lorentzInner_smul_right, (mem_unitHyperbola_iff.mp hη).1,
    show h * (h * -1) = h * (-h) by ring, mul_le_mul_iff_right₀ hh]

private lemma mem_orthLine_smul_iff_of_mem_unitHyperbola {η x : Fin 2 → ℝ} {h : ℝ}
    (hη : η ∈ unitHyperbola) (hh : 0 < h) : x ∈ orthLine (h • η) ↔ lorentzInner x η = -h := by
  rw [mem_orthLine_iff, lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
    (mem_unitHyperbola_iff.mp hη).1, show h * (h * -1) = h * (-h) by ring, mul_eq_mul_left_iff]
  exact ⟨fun h' ↦ h'.resolve_right hh.ne', Or.inl⟩

/-- Every support line $(h \eta)^\bot$ ($\eta \in \mathbb{H}$, $h > 0$) is tangent to $h \mathbb{H}$
at $h \eta$. -/
theorem orthLine_inter_smul_unitHyperbola {η : Fin 2 → ℝ} {h : ℝ}
    (hη : η ∈ unitHyperbola) (hh : 0 < h) :
    orthLine (h • η) ∩ (h • unitHyperbola) = {h • η} := by
  ext x; simp only [Set.mem_inter_iff, mem_orthLine_smul_iff_of_mem_unitHyperbola hη hh,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hl, ξ, hξ, hx⟩ ↦ ?_, fun hxe ↦ ?_⟩
  · subst hx; rw [lorentzInner_smul_left] at hl
    have hinner : -lorentzInner ξ η = 1 :=
      by linarith [mul_left_cancel₀ hh.ne' (show h * lorentzInner ξ η = h * (-1) by linarith)]
    have hun := (sqrt_mul_eq_neg_lorentzInner_iff_unitNormalize_eq
      (unitHyperbola_subset_futureCone hξ) (unitHyperbola_subset_futureCone hη)).mp
        (by rw [(mem_unitHyperbola_iff.mp hξ).1, (mem_unitHyperbola_iff.mp hη).1, hinner]; norm_num)
    rw [unitNormalize_of_mem_unitHyperbola hξ, unitNormalize_of_mem_unitHyperbola hη] at hun
    rw [hun]
  · subst hxe
    exact ⟨by rw [lorentzInner_smul_left, (mem_unitHyperbola_iff.mp hη).1]; ring,
      Set.smul_mem_smul_set hη⟩

/-- Elementary $t$-convex polygon generated by a single normal $\eta$ and support number $h$. -/
noncomputable def elemTConvexPolygon (t : ℝ) (η : Fin 2 → ℝ) (h : ℝ) : Set (Fin 2 → ℝ) :=
  ⋂ k : ℤ, inwardHalfPlane ((hypTransMatrix (k * t)).mulVec (h • η))
lemma elemTConvexPolygon_def (t : ℝ) (η : Fin 2 → ℝ) (h : ℝ) : elemTConvexPolygon t η h =
    ⋂ k : ℤ, inwardHalfPlane ((hypTransMatrix (k * t)).mulVec (h • η)) := by rfl
@[simp, grind =] lemma mem_elemTConvexPolygon_iff {t : ℝ} {η : Fin 2 → ℝ} {h : ℝ}
    {x : Fin 2 → ℝ} : x ∈ elemTConvexPolygon t η h ↔
      ∀ k : ℤ, x ∈ inwardHalfPlane ((hypTransMatrix (k * t)).mulVec (h • η)) := Set.mem_iInter
/-- Equivalence expressing `elemTConvexPolygon` via the `GL (Fin 2) ℝ` action $H_t^k (h \eta)$. -/
theorem elemTConvexPolygon_eq_iInter_hypTransGL (t : ℝ) (η : Fin 2 → ℝ) (h : ℝ) :
    elemTConvexPolygon t η h = ⋂ k : ℤ, inwardHalfPlane ((hypTransGL t ^ k) • (h • η)) := by
  simp_rw [elemTConvexPolygon_def, hypTransGL_zpow, coe_hypTransGL_mulVec]

/-- General $t$-convex polygon with unit normals $\eta_i$ and support
numbers $h_i$. -/
noncomputable def tConvexPolygon (t : ℝ) {n : ℕ} (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    Set (Fin 2 → ℝ) := ⋂ i : Fin n, elemTConvexPolygon t (η i) (h i)
lemma tConvexPolygon_def (t : ℝ) {n : ℕ} (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    tConvexPolygon t η h = ⋂ i : Fin n, elemTConvexPolygon t (η i) (h i) := by rfl
@[simp, grind =] lemma mem_tConvexPolygon_iff {t : ℝ} {n : ℕ} {η : Fin n → (Fin 2 → ℝ)}
    {h : Fin n → ℝ} {x : Fin 2 → ℝ} :
    x ∈ tConvexPolygon t η h ↔ ∀ i : Fin n, x ∈ elemTConvexPolygon t (η i) (h i) := Set.mem_iInter
/-- Expressing `tConvexPolygon` via `(hypTransGL t ^ k) • (h i • η i)`. -/
theorem tConvexPolygon_eq_iInter_hypTransGL (t : ℝ) {n : ℕ} (η : Fin n → (Fin 2 → ℝ))
    (h : Fin n → ℝ) : tConvexPolygon t η h =
      ⋂ (k : ℤ) (i : Fin n), inwardHalfPlane ((hypTransGL t ^ k) • (h i • η i)) := by
  ext x; simp only [mem_tConvexPolygon_iff, mem_elemTConvexPolygon_iff, Set.mem_iInter,
    hypTransGL_zpow, coe_hypTransGL_mulVec]; exact forall_comm

private lemma eq_basis_of_mem_unitHyperbola {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    (x : Fin 2 → ℝ) :
    x = (-lorentzInner x η) • η + lorentzInner x (rightTangent η) • rightTangent η := by
  have h := (mem_unitHyperbola_iff.mp hη).1; rw [lorentzInner_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lorentzInner_apply, rightTangent_zero_apply, rightTangent_one_apply]
  · linear_combination x 0 * h
  · linear_combination x 1 * h

private lemma mem_orthLine_smul_iff_exists {η x : Fin 2 → ℝ} {h : ℝ}
    (hη : η ∈ unitHyperbola) (hh : 0 < h) :
    x ∈ orthLine (h • η) ↔ ∃ τ : ℝ, h • η + τ • rightTangent η = x := by
  rw [mem_orthLine_smul_iff_of_mem_unitHyperbola hη hh]
  refine ⟨fun hl ↦ ⟨lorentzInner x (rightTangent η), ?_⟩, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · have hb := eq_basis_of_mem_unitHyperbola hη x; rw [hl, neg_neg] at hb; exact hb.symm
  · subst hτ
    have horth := (lorentzInner_comm η (rightTangent η)).trans (lorentzInner_rightTangent_orth η)
    have h1 := (mem_unitHyperbola_iff.mp hη).1; rw [lorentzInner_apply] at h1 horth ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination h * h1 + τ * horth

private lemma lorentzInner_line_hypTransMatrix {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    (h₁ τ ψ : ℝ) : lorentzInner (h₁ • η + τ • rightTangent η) ((hypTransMatrix ψ).mulVec η) =
      -h₁ * Real.cosh ψ + τ * Real.sinh ψ := by
  rw [hypTransMatrix_mulVec_eq_cosh_add_sinh_rightTangent]
  have h1 := (mem_unitHyperbola_iff.mp hη).1; have hr := lorentzInner_rightTangent_self hη
  have ho := lorentzInner_rightTangent_orth η; rw [lorentzInner_apply] at h1 hr ho ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightTangent_zero_apply,
    rightTangent_one_apply] at hr ho ⊢
  linear_combination h₁ * Real.cosh ψ * h1 + τ * Real.sinh ψ * hr +
    (τ * Real.cosh ψ + h₁ * Real.sinh ψ) * ho

/-- Vertex $p_{i,i+1}$ of adjacent support lines. -/
noncomputable def edgeVertex (η : Fin 2 → ℝ) (φ h₁ h₂ : ℝ) : Fin 2 → ℝ :=
  h₁ • η + ((h₁ * Real.cosh φ - h₂) / Real.sinh φ) • rightTangent η
lemma edgeVertex_def (η : Fin 2 → ℝ) (φ h₁ h₂ : ℝ) : edgeVertex η φ h₁ h₂ =
    h₁ • η + ((h₁ * Real.cosh φ - h₂) / Real.sinh φ) • rightTangent η := by rfl
/-- Signed Lorentzian distance $h_{i,i+1}$ from $h_1 \eta$ to `edgeVertex η φ h₁ h₂`. -/
noncomputable def rightSignedDist (η : Fin 2 → ℝ) (φ h₁ h₂ : ℝ) : ℝ :=
  lorentzInner (edgeVertex η φ h₁ h₂ - h₁ • η) (rightTangent η)
lemma rightSignedDist_def (η : Fin 2 → ℝ) (φ h₁ h₂ : ℝ) : rightSignedDist η φ h₁ h₂ =
    lorentzInner (edgeVertex η φ h₁ h₂ - h₁ • η) (rightTangent η) := by rfl
/-- Left vertex $p_{i-1,i}$ on $(h_1 \eta)^\bot$ from preceding normal. -/
noncomputable def leftEdgeVertex (η : Fin 2 → ℝ) (φ_prev h₀ h₁ : ℝ) : Fin 2 → ℝ :=
  h₁ • η - ((h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev) • rightTangent η
lemma leftEdgeVertex_def (η : Fin 2 → ℝ) (φ_prev h₀ h₁ : ℝ) : leftEdgeVertex η φ_prev h₀ h₁ =
    h₁ • η - ((h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev) • rightTangent η := by rfl
/-- Signed Lorentzian distance $h_{i,i-1}$ from `leftEdgeVertex η φ_prev h₀ h₁` to $h_1 \eta$. -/
noncomputable def leftSignedDist (η : Fin 2 → ℝ) (φ_prev h₀ h₁ : ℝ) : ℝ :=
  lorentzInner (h₁ • η - leftEdgeVertex η φ_prev h₀ h₁) (rightTangent η)
lemma leftSignedDist_def (η : Fin 2 → ℝ) (φ_prev h₀ h₁ : ℝ) : leftSignedDist η φ_prev h₀ h₁ =
    lorentzInner (h₁ • η - leftEdgeVertex η φ_prev h₀ h₁) (rightTangent η) := by rfl

section EdgeGeometry
variable {η : Fin 2 → ℝ} {φ_prev φ h₀ h₁ h₂ : ℝ}

/-- `edgeVertex` is the unique point in $(h_1 \eta)^\bot \cap (h_2 H_\varphi \eta)^\bot$. -/
theorem orthLine_inter_orthLine_eq_singleton_edgeVertex
    (hη : η ∈ unitHyperbola) (hφ : 0 < φ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    orthLine (h₁ • η) ∩ orthLine (h₂ • (hypTransMatrix φ).mulVec η) = {edgeVertex η φ h₁ h₂} := by
  have hsinh : 0 < Real.sinh φ := Real.sinh_pos_iff.mpr hφ
  ext x; rw [Set.mem_inter_iff, mem_orthLine_smul_iff_exists hη hh₁,
    mem_orthLine_smul_iff_of_mem_unitHyperbola (mem_unitHyperbola_hypTransMatrix hη) hh₂,
    Set.mem_singleton_iff, edgeVertex_def]
  refine ⟨fun ⟨⟨τ, hτ⟩, hl⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hτ; rw [lorentzInner_line_hypTransMatrix hη] at hl
    rw [show τ = (h₁ * Real.cosh φ - h₂) / Real.sinh φ by rw [eq_div_iff hsinh.ne']; linarith]
  · subst hx; refine ⟨⟨_, rfl⟩, ?_⟩
    rw [lorentzInner_line_hypTransMatrix hη, div_mul_cancel₀ _ hsinh.ne']; ring
/-- Unique existence form of $(h_1 \eta)^\bot \cap (h_2 H_\varphi \eta)^\bot$. -/
theorem existsUnique_mem_orthLine_inter_orthLine
    (hη : η ∈ unitHyperbola) (hφ : 0 < φ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    ∃! x : Fin 2 → ℝ, x ∈ orthLine (h₁ • η) ∩ orthLine (h₂ • (hypTransMatrix φ).mulVec η) := by
  rw [orthLine_inter_orthLine_eq_singleton_edgeVertex hη hφ hh₁ hh₂]
  exact ⟨edgeVertex η φ h₁ h₂, rfl, fun _ hx ↦ hx⟩
/-- Explicit support-number formula (`\eqref{eq: supp num mink}`) for $h_{i,i+1}$. -/
theorem rightSignedDist_eq (hη : η ∈ unitHyperbola) (φ h₁ h₂ : ℝ) :
    rightSignedDist η φ h₁ h₂ = (h₁ * Real.cosh φ - h₂) / Real.sinh φ := by
  rw [rightSignedDist_def, edgeVertex_def, add_sub_cancel_left, lorentzInner_smul_left,
    lorentzInner_rightTangent_self hη, mul_one]
/-- Explicit support-number formula (`\eqref{eq: supp num mink}`) for $h_{i,i-1}$. -/
theorem leftSignedDist_eq (hη : η ∈ unitHyperbola) (φ_prev h₀ h₁ : ℝ) :
    leftSignedDist η φ_prev h₀ h₁ = (h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev := by
  rw [leftSignedDist_def, leftEdgeVertex_def, sub_sub_cancel, lorentzInner_smul_left,
    lorentzInner_rightTangent_self hη, mul_one]
/-- Magnitude of `rightSignedDist` equals Lorentzian distance from $h_1 \eta$ to `edgeVertex`. -/
theorem abs_rightSignedDist_eq_sqrt (hη : η ∈ unitHyperbola) (φ h₁ h₂ : ℝ) :
    |rightSignedDist η φ h₁ h₂| = Real.sqrt (lorentzInner (edgeVertex η φ h₁ h₂ - h₁ • η)
      (edgeVertex η φ h₁ h₂ - h₁ • η)) := by
  rw [rightSignedDist_eq hη, edgeVertex_def, add_sub_cancel_left, lorentzInner_smul_left,
    lorentzInner_smul_right, lorentzInner_rightTangent_self hη, mul_one, ← sq, Real.sqrt_sq_eq_abs]
/-- `rightSignedDist` is nonnegative iff $h_1 \eta$ lies in the adjacent inward half-plane. -/
theorem rightSignedDist_nonneg_iff (hη : η ∈ unitHyperbola) (hφ : 0 < φ) (hh₂ : 0 < h₂) :
    0 ≤ rightSignedDist η φ h₁ h₂ ↔
      h₁ • η ∈ inwardHalfPlane (h₂ • (hypTransMatrix φ).mulVec η) := by
  have hl := lorentzInner_line_hypTransMatrix hη h₁ 0 φ
  simp only [zero_smul, add_zero, zero_mul] at hl
  rw [rightSignedDist_eq hη, div_nonneg_iff, mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
    (mem_unitHyperbola_hypTransMatrix hη) hh₂, hl]
  exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [Real.sinh_pos_iff.mpr hφ],
    fun h ↦ Or.inl ⟨by linarith, (Real.sinh_pos_iff.mpr hφ).le⟩⟩
/-- Magnitude of `leftSignedDist` equals Lorentzian distance from `leftEdgeVertex` to $h_1 \eta$. -/
theorem abs_leftSignedDist_eq_sqrt (hη : η ∈ unitHyperbola) (φ_prev h₀ h₁ : ℝ) :
    |leftSignedDist η φ_prev h₀ h₁| = Real.sqrt
      (lorentzInner (h₁ • η - leftEdgeVertex η φ_prev h₀ h₁)
        (h₁ • η - leftEdgeVertex η φ_prev h₀ h₁)) := by
  rw [leftSignedDist_eq hη, leftEdgeVertex_def, sub_sub_cancel, lorentzInner_smul_left,
    lorentzInner_smul_right, lorentzInner_rightTangent_self hη, mul_one, ← sq, Real.sqrt_sq_eq_abs]
/-- `leftSignedDist` is nonnegative iff $h_1 \eta$ lies in the preceding inward half-plane. -/
theorem leftSignedDist_nonneg_iff (hη : η ∈ unitHyperbola) (hφ : 0 < φ_prev) (hh₀ : 0 < h₀) :
    0 ≤ leftSignedDist η φ_prev h₀ h₁ ↔
      h₁ • η ∈ inwardHalfPlane (h₀ • (hypTransMatrix (-φ_prev)).mulVec η) := by
  have hl := lorentzInner_line_hypTransMatrix hη h₁ 0 (-φ_prev)
  simp only [zero_smul, add_zero, zero_mul, Real.cosh_neg] at hl
  rw [leftSignedDist_eq hη, div_nonneg_iff, mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
    (mem_unitHyperbola_hypTransMatrix hη) hh₀, hl]
  exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [Real.sinh_pos_iff.mpr hφ],
    fun h ↦ Or.inl ⟨by linarith, (Real.sinh_pos_iff.mpr hφ).le⟩⟩
/-- Compatibility identifying `leftEdgeVertex` with `edgeVertex` from preceding normal. -/
theorem leftEdgeVertex_eq_edgeVertex (η : Fin 2 → ℝ) (hφ : 0 < φ_prev) (h₀ h₁ : ℝ) :
    leftEdgeVertex η φ_prev h₀ h₁ =
      edgeVertex ((hypTransMatrix (-φ_prev)).mulVec η) φ_prev h₀ h₁ := by
  have hs : Real.sinh φ_prev ≠ 0 := (Real.sinh_pos_iff.mpr hφ).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq φ_prev
  ext i; fin_cases i <;>
    simp only [leftEdgeVertex_def, edgeVertex_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rightTangent_zero_apply,
      rightTangent_one_apply, mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one,
      Real.cosh_neg, Real.sinh_neg] <;> field_simp [hs]
  · linear_combination -h₀ * η 1 * hcs
  · linear_combination -h₀ * η 0 * hcs

/-- Intersection of $(h_1 \eta)^\bot$ with adjacent inward half-planes equals the closed segment
$[-\mathrm{leftSignedDist}, \mathrm{rightSignedDist}]$ along `rightTangent η`. -/
theorem orthLine_inter_adjacent_inwardHalfPlanes
    (hη : η ∈ unitHyperbola) (hφ_prev : 0 < φ_prev) (hφ : 0 < φ)
    (hh₀ : 0 < h₀) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    orthLine (h₁ • η) ∩ inwardHalfPlane (h₀ • (hypTransMatrix (-φ_prev)).mulVec η) ∩
        inwardHalfPlane (h₂ • (hypTransMatrix φ).mulVec η) =
      (fun τ ↦ h₁ • η + τ • rightTangent η) ''
        Set.Icc (-leftSignedDist η φ_prev h₀ h₁) (rightSignedDist η φ h₁ h₂) := by
  have hs₀ := Real.sinh_pos_iff.mpr hφ_prev; have hs₂ := Real.sinh_pos_iff.mpr hφ
  ext x; simp only [Set.mem_inter_iff, mem_orthLine_smul_iff_exists hη hh₁,
    mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (mem_unitHyperbola_hypTransMatrix hη) hh₀,
    mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (mem_unitHyperbola_hypTransMatrix hη) hh₂,
    Set.mem_image, Set.mem_Icc, leftSignedDist_eq hη, rightSignedDist_eq hη]
  refine ⟨fun ⟨⟨⟨τ, hτ⟩, hl₀⟩, hl₂⟩ ↦ ⟨τ, ?_, hτ⟩, fun ⟨τ, ⟨hlo, hhi⟩, hτ⟩ ↦ ?_⟩
  · subst hτ; rw [lorentzInner_line_hypTransMatrix hη, Real.cosh_neg, Real.sinh_neg] at hl₀
    rw [lorentzInner_line_hypTransMatrix hη] at hl₂; rw [neg_le, le_div_iff₀ hs₀, le_div_iff₀ hs₂]
    exact ⟨by linarith, by linarith⟩
  · subst hτ; rw [neg_le, le_div_iff₀ hs₀] at hlo; rw [le_div_iff₀ hs₂] at hhi
    refine ⟨⟨⟨τ, rfl⟩, ?_⟩, ?_⟩
    · rw [lorentzInner_line_hypTransMatrix hη, Real.cosh_neg, Real.sinh_neg]; linarith
    · rw [lorentzInner_line_hypTransMatrix hη]; linarith
end EdgeGeometry

private lemma cosh_sub_one_div_sinh_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.cosh a - 1) / Real.sinh a ≤ (Real.cosh b - 1) / Real.sinh b := by
  have half_eq : ∀ x : ℝ, 0 < x →
      (Real.cosh x - 1) / Real.sinh x = Real.sinh (x / 2) / Real.cosh (x / 2) := fun x hx ↦ by
    set u := x / 2
    rw [div_eq_div_iff (Real.sinh_pos_iff.mpr hx).ne' (Real.cosh_pos u).ne',
      show x = u + u by ring, Real.cosh_add, Real.sinh_add]
    linear_combination Real.cosh u * Real.cosh_sq_sub_sinh_sq u
  rw [half_eq a ha, half_eq b (ha.trans_le hab),
    div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  linarith [Real.sinh_sub (b / 2) (a / 2),
    Real.sinh_nonneg_iff.mpr (show 0 ≤ b / 2 - a / 2 by linarith)]

private lemma neg_lorentzInner_rapidityVec_eq (x : Fin 2 → ℝ) (θ : ℝ) :
    -lorentzInner x (rapidityVec θ) =
      ((x 1 - x 0) / 2) * Real.exp θ + ((x 1 + x 0) / 2) * Real.exp (-θ) := by
  rw [lorentzInner_apply, rapidityVec_zero_apply, rapidityVec_one_apply, Real.sinh_eq,
    Real.cosh_eq]; ring

private lemma one_add_abs_le_exp_add_exp_neg (θ : ℝ) :
    1 + |θ| ≤ Real.exp θ + Real.exp (-θ) := by
  rcases le_total 0 θ with hθ | hθ <;> [rw [abs_of_nonneg hθ]; rw [abs_of_nonpos hθ]] <;>
    linarith [Real.add_one_le_exp θ, Real.add_one_le_exp (-θ), Real.exp_pos θ, Real.exp_pos (-θ)]

section StructuralProperties

variable {t : ℝ} {n : ℕ} {η : Fin n → (Fin 2 → ℝ)} {h : Fin n → ℝ}

private lemma vertPoint_mem_tConvexPolygon
    (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) (u : ℝ) :
    ![u, |u| + 2 * (1 + ∑ j : Fin n, h j)] ∈ tConvexPolygon t η h := by
  set M := 1 + ∑ j : Fin n, h j
  rw [mem_tConvexPolygon_iff]; intro i; rw [mem_elemTConvexPolygon_iff]; intro k
  obtain ⟨α, hα⟩ := exists_rapidityVec_of_mem_unitHyperbola (hη i)
  rw [Matrix.mulVec_smul, hα, hypTransMatrix_mulVec_rapidityVec,
    mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (rapidityVec_mem_unitHyperbola _) (hh i)]
  have hneg := neg_lorentzInner_rapidityVec_eq ![u, |u| + 2 * M] (α + k * t)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
  have hM_le : h i < M :=
    by linarith [Finset.single_le_sum (fun j _ ↦ (hh j).le) (Finset.mem_univ i)]
  have hexp : 1 ≤ Real.exp (α + k * t) + Real.exp (-(α + k * t)) :=
    by linarith [one_add_abs_le_exp_add_exp_neg (α + k * t), abs_nonneg (α + k * t)]
  have hp1 := mul_le_mul_of_nonneg_right
    (show M ≤ (|u| + 2 * M - u) / 2 by linarith [le_abs_self u]) (Real.exp_pos (α + k * t)).le
  have hp2 := mul_le_mul_of_nonneg_right
    (show M ≤ (|u| + 2 * M + u) / 2 by linarith [neg_le_abs u]) (Real.exp_pos (-(α + k * t))).le
  linarith [le_mul_of_one_le_right ((hh i).trans hM_le).le hexp]

/-- Every $t$-convex polygon is nonempty. -/
theorem tConvexPolygon_nonempty (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) :
    (tConvexPolygon t η h).Nonempty := ⟨_, vertPoint_mem_tConvexPolygon hη hh 0⟩

/-- Every $t$-convex polygon is convex. -/
theorem convex_tConvexPolygon (t : ℝ) (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    Convex ℝ (tConvexPolygon t η h) := by
  refine convex_iInter fun i ↦ convex_iInter fun k ↦ ?_
  have heq : inwardHalfPlane ((hypTransMatrix (k * t)).mulVec (h i • η i)) =
      (lorentzBilin.flip ((hypTransMatrix (k * t)).mulVec (h i • η i))) ⁻¹'
        Set.Iic (lorentzInner ((hypTransMatrix (k * t)).mulVec (h i • η i))
          ((hypTransMatrix (k * t)).mulVec (h i • η i))) := by
    ext x; simp
  rw [heq]; exact (convex_Iic _).linear_preimage _

/-- Every $t$-convex polygon is closed in $\mathbb{R}^2$. -/
theorem isClosed_tConvexPolygon (t : ℝ) (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    IsClosed (tConvexPolygon t η h) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_lorentzInner_left _) continuous_const

/-- Every $t$-convex polygon ($t > 0$, $n \ge 1$) is contained in `futureCone`. -/
theorem tConvexPolygon_subset_futureCone [NeZero n]
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) :
    tConvexPolygon t η h ⊆ futureCone := by
  intro x hx; let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨α, hα⟩ := exists_rapidityVec_of_mem_unitHyperbola (hη i₀)
  have hbound : ∀ k : ℤ, h i₀ ≤ ((x 1 - x 0) / 2) * Real.exp (α + k * t) +
      ((x 1 + x 0) / 2) * Real.exp (-(α + k * t)) := fun k ↦ by
    have hk := mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hx i₀) k
    rw [Matrix.mulVec_smul, hα, hypTransMatrix_mulVec_rapidityVec,
      mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (rapidityVec_mem_unitHyperbola _)
        (hh i₀)] at hk
    linarith [neg_lorentzInner_rapidityVec_eq x (α + k * t)]
  have pos_of_ray : ∀ a b θ₀ : ℝ,
      (∀ m : ℕ, h i₀ ≤ a * Real.exp (θ₀ + m * t) + b * Real.exp (-(θ₀ + m * t))) → 0 < a := by
    intro a b θ₀ hray; by_contra hle; push Not at hle
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - h i₀ * (1 + θ₀)) / (h i₀ * t))
    set z : ℝ := θ₀ + (m : ℝ) * t
    have hb : h i₀ ≤ b * Real.exp (-z) :=
      by linarith [hray m, mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos z).le]
    have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos z).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hlin := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp z] : 1 + z ≤ Real.exp z) (hh i₀).le
    rw [div_lt_iff₀ (mul_pos (hh i₀) ht)] at hm; linarith
  have h1 : 0 < (x 1 - x 0) / 2 :=
    pos_of_ray ((x 1 - x 0) / 2) ((x 1 + x 0) / 2) α fun m ↦ hbound m
  have h2 : 0 < (x 1 + x 0) / 2 :=
    pos_of_ray ((x 1 + x 0) / 2) ((x 1 - x 0) / 2) (-α) fun m ↦ by
      have hb := hbound (-(m : ℤ)); push_cast at hb
      rw [show α + -(m : ℝ) * t = -(-α + (m : ℝ) * t) by ring, neg_neg] at hb; linarith
  exact mem_futureCone_iff_abs_lt.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Every $t$-convex polygon ($t > 0$, $n \ge 1$) is a proper subset of $\mathbb{R}^2$. -/
theorem tConvexPolygon_ne_univ [NeZero n]
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) :
    tConvexPolygon t η h ≠ Set.univ := fun huniv ↦
  lt_irrefl 0 (mem_futureCone_iff.mp (tConvexPolygon_subset_futureCone ht hη hh
    (huniv ▸ Set.mem_univ 0))).2

private lemma mem_tConvexPolygon_hypTransMatrix_iff (m : ℤ) (x : Fin 2 → ℝ) :
    (hypTransMatrix (m * t)).mulVec x ∈ tConvexPolygon t η h ↔ x ∈ tConvexPolygon t η h := by
  simp only [mem_tConvexPolygon_iff, mem_elemTConvexPolygon_iff, mem_inwardHalfPlane_iff]
  refine ⟨fun hm i k ↦ ?_, fun hx i k ↦ ?_⟩
  · have hmk := hm i (m + k)
    rwa [mulVec_hypTransMatrix_int_add, lorentzInner_hypTransMatrix,
      lorentzInner_hypTransMatrix] at hmk
  · have hmul := mulVec_hypTransMatrix_int_add t m (k - m) (h i • η i)
    rw [add_sub_cancel] at hmul
    rw [hmul, lorentzInner_hypTransMatrix, lorentzInner_hypTransMatrix]; exact hx i (k - m)

/-- Global invariance of a $t$-convex polygon under every element $g \in \langle H_t \rangle$. -/
theorem image_hypTransGroup_tConvexPolygon
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) {g : GL (Fin 2) ℝ} (hg : g ∈ hypTransGroup t) :
    (g • ·) '' tConvexPolygon t η h = tConvexPolygon t η h := by
  obtain ⟨m, rfl⟩ := mem_hypTransGroup_iff.mp hg
  rw [hypTransGL_zpow]; ext y; simp only [Set.mem_image, coe_hypTransGL_mulVec]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_tConvexPolygon_hypTransMatrix_iff m x).mpr hx,
    fun hy ↦ ⟨(hypTransMatrix ((-m : ℤ) * t)).mulVec y,
      (mem_tConvexPolygon_hypTransMatrix_iff (-m) y).mpr hy,
      by push_cast; rw [neg_mul, mulVec_hypTransMatrix_cancel_neg]⟩⟩

private lemma finite_non_strict_inward_of_isCompact_subset_futureCone
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (B : ℝ)
    {K : Set (Fin 2 → ℝ)} (hKc : IsCompact K) (hKf : K ⊆ futureCone) :
    {k : ℤ | ∃ (i : Fin n) (x : Fin 2 → ℝ), x ∈ K ∧
      -lorentzInner x ((hypTransMatrix (k * t)).mulVec (η i)) ≤ B}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hKne; · simp
  rcases isEmpty_or_nonempty (Fin n) with _ | _; · simp
  have hcont : Continuous (fun x : Fin 2 → ℝ ↦ min ((x 1 - x 0) / 2) ((x 1 + x 0) / 2)) :=
    (((continuous_apply 1).sub (continuous_apply 0)).div_const 2).min
      (((continuous_apply 1).add (continuous_apply 0)).div_const 2)
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  set δ := min ((x₀ 1 - x₀ 0) / 2) ((x₀ 1 + x₀ 0) / 2)
  have hδ : 0 < δ := by
    have habs := abs_lt.mp (mem_futureCone_iff_abs_lt.mp (hKf hx₀K))
    exact lt_min (by linarith) (by linarith)
  let α : Fin n → ℝ := fun i ↦ Real.arsinh (η i 0)
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |α i|)
  let N : ℕ := Nat.ceil ((A + |B| / δ) / t)
  refine (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet.subset fun k ⟨i, x, hxK, hle⟩ ↦ ?_
  have hαi : η i = rapidityVec (α i) := by
    have hinv := congrArg Subtype.val (rapidityEquiv.right_inv ⟨η i, hη i⟩)
    simpa [α] using hinv.symm
  rw [hαi, hypTransMatrix_mulVec_rapidityVec, neg_lorentzInner_rapidityVec_eq] at hle
  have hxmin : δ ≤ min ((x 1 - x 0) / 2) ((x 1 + x 0) / 2) := hx₀min hxK
  have hp1 := mul_le_mul_of_nonneg_right (hxmin.trans (min_le_left _ _))
    (Real.exp_pos (α i + k * t)).le
  have hp2 := mul_le_mul_of_nonneg_right (hxmin.trans (min_le_right _ _))
    (Real.exp_pos (-(α i + k * t))).le
  have hlow := mul_le_mul_of_nonneg_left (one_add_abs_le_exp_add_exp_neg (α i + k * t)) hδ.le
  have habs_kt : |(k : ℝ)| * t - |α i| ≤ |α i + k * t| := by
    have htri := abs_sub_abs_le_abs_sub (k * t) (-α i)
    rwa [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos ht] at htri
  have hmul_δ : (|(k : ℝ)| * t - |α i|) * δ ≤ |B| := by
    have := mul_le_mul_of_nonneg_left habs_kt hδ.le
    linarith [le_abs_self B]
  have hdiv : |(k : ℝ)| * t - |α i| ≤ |B| / δ := (le_div_iff₀ hδ).mpr hmul_δ
  have hkt : |(k : ℝ)| * t ≤ A + |B| / δ :=
    by linarith [Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ i)]
  have hbounds := abs_le.mp (((le_div_iff₀ ht).mpr hkt).trans (Nat.le_ceil _))
  simp only [Finset.mem_coe, Finset.mem_Icc]
  exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

/-- Local finiteness: any compact $K \subseteq \mathcal{F}$ meets only finitely many lines
$(H_{k t}(h_i \eta_i))^\bot$. -/
theorem finite_orthLine_inter_of_isCompact_subset_futureCone
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i)
    {K : Set (Fin 2 → ℝ)} (hKc : IsCompact K) (hKf : K ⊆ futureCone) :
    {p : ℤ × Fin n |
      (K ∩ orthLine ((hypTransMatrix (p.1 * t)).mulVec (h p.2 • η p.2))).Nonempty}.Finite := by
  refine ((finite_non_strict_inward_of_isCompact_subset_futureCone ht hη (∑ j : Fin n, h j)
    hKc hKf).prod Set.finite_univ).subset ?_
  rintro ⟨k, i⟩ ⟨x, hxK, hxl⟩
  dsimp only at hxl ⊢
  rw [Matrix.mulVec_smul, mem_orthLine_smul_iff_of_mem_unitHyperbola
    (mem_unitHyperbola_hypTransMatrix (hη i)) (hh i)] at hxl
  have hle : h i ≤ ∑ j : Fin n, h j :=
    Finset.single_le_sum (fun j _ ↦ (hh j).le) (Finset.mem_univ i)
  exact ⟨⟨i, x, hxK, by linarith⟩, Set.mem_univ i⟩

private lemma notMem_interior_inwardHalfPlane_of_mem_orthLine {a x : Fin 2 → ℝ}
    (ha : lorentzInner a a < 0) (hx : x ∈ orthLine a) : x ∉ interior (inwardHalfPlane a) := by
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let s : ℝ := (ε / 2) / (‖a‖ + 1)
  have hs_pos : 0 < s := div_pos (half_pos hε) (by positivity)
  have hdist : dist (x - s • a) x < ε := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    linarith [mul_le_mul_of_nonneg_left (lt_add_one ‖a‖).le hs_pos.le,
      div_mul_cancel₀ (ε / 2) (by positivity : ‖a‖ + 1 ≠ 0)]
  have hmem := mem_inwardHalfPlane_iff.mp (hball hdist); rw [mem_orthLine_iff] at hx
  have hlin : lorentzInner (x - s • a) a = lorentzInner x a - s * lorentzInner a a := by
    simp only [lorentzInner_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  linarith [mul_neg_of_pos_of_neg hs_pos ha]

/-- The boundary (`frontier`) of a $t$-convex polygon ($t > 0$, $n \ge 1$) is the union of its
intersections with the support lines $(H_{k t}(h_i \eta_i))^\bot$. -/
theorem frontier_tConvexPolygon [NeZero n]
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) :
    frontier (tConvexPolygon t η h) =
      ⋃ (k : ℤ) (i : Fin n),
        (tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i))) := by
  rw [frontier, (isClosed_tConvexPolygon t η h).closure_eq]; ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨fun ⟨hxP, hxInt⟩ ↦ ?_, fun ⟨k, i, hxP, hxL⟩ ↦ ⟨hxP, fun hxInt ↦ ?_⟩⟩
  · by_contra hall; push Not at hall
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_futureCone x
      (tConvexPolygon_subset_futureCone ht hη hh hxP)
    have hfin := finite_non_strict_inward_of_isCompact_subset_futureCone ht hη (∑ j : Fin n, h j)
      (isCompact_closedBall x (r / 2))
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
    let U : Set (Fin 2 → ℝ) := Metric.ball x (r / 2) ∩ ⋂ k ∈ hfin.toFinset, ⋂ i : Fin n,
      {y : Fin 2 → ℝ | lorentzInner y ((hypTransMatrix (k * t)).mulVec (h i • η i)) <
        lorentzInner ((hypTransMatrix (k * t)).mulVec (h i • η i))
          ((hypTransMatrix (k * t)).mulVec (h i • η i))}
    have hUopen : IsOpen U := Metric.isOpen_ball.inter <| isOpen_biInter_finset fun k _ ↦
      isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_lorentzInner_left _) continuous_const
    have hxU : x ∈ U := ⟨Metric.mem_ball_self (half_pos hr), Set.mem_iInter₂.mpr fun k _ ↦
      Set.mem_iInter.mpr fun i ↦ lt_of_le_of_ne (mem_inwardHalfPlane_iff.mp
        (mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hxP i) k)) (hall k i hxP)⟩
    have hUP : U ⊆ tConvexPolygon t η h := fun y ⟨hyB, hyF⟩ ↦ mem_tConvexPolygon_iff.mpr fun i ↦
      mem_elemTConvexPolygon_iff.mpr fun k ↦ by
        by_cases hk : k ∈ hfin.toFinset
        · have hylt : lorentzInner y ((hypTransMatrix (k * t)).mulVec (h i • η i)) < _ :=
            Set.mem_iInter.mp (Set.mem_iInter₂.mp hyF k hk) i
          exact hylt.le
        · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk; push Not at hk
          have hgt := hk i y (Metric.ball_subset_closedBall hyB)
          rw [Matrix.mulVec_smul, mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
            (mem_unitHyperbola_hypTransMatrix (hη i)) (hh i)]
          linarith [Finset.single_le_sum (fun j _ ↦ (hh j).le) (Finset.mem_univ i)]
    exact hxInt (mem_interior.mpr ⟨U, hUP, hUopen, hxU⟩)
  · have ha : lorentzInner ((hypTransMatrix (k * t)).mulVec (h i • η i))
        ((hypTransMatrix (k * t)).mulVec (h i • η i)) < 0 := by
      rw [lorentzInner_hypTransMatrix, lorentzInner_smul_left, lorentzInner_smul_right,
        (mem_unitHyperbola_iff.mp (hη i)).1]
      nlinarith [hh i]
    exact notMem_interior_inwardHalfPlane_of_mem_orthLine ha hxL
      (interior_mono (fun y hy ↦ mem_elemTConvexPolygon_iff.mp
        (mem_tConvexPolygon_iff.mp hy i) k) hxInt)

/-- Every boundary piece `tConvexPolygon t η h ∩ orthLine (...)` is convex. -/
theorem convex_tConvexPolygon_inter_orthLine (t : ℝ)
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) (k : ℤ) (i : Fin n) :
    Convex ℝ (tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i))) := by
  refine (convex_tConvexPolygon t η h).inter ?_
  have heq : orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i)) =
      (lorentzBilin.flip ((hypTransMatrix (k * t)).mulVec (h i • η i))) ⁻¹'
        {lorentzInner ((hypTransMatrix (k * t)).mulVec (h i • η i))
          ((hypTransMatrix (k * t)).mulVec (h i • η i))} := by
    ext x; simp
  rw [heq]; exact (convex_singleton _).linear_preimage _

/-- Every boundary piece `tConvexPolygon t η h ∩ orthLine (...)` ($t > 0$, $n \ge 1$) is compact. -/
theorem isCompact_tConvexPolygon_inter_orthLine [NeZero n]
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) (k : ℤ) (i : Fin n) :
    IsCompact (tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i))) := by
  have hu := mem_unitHyperbola_hypTransMatrix (t := k * t) (hη i)
  obtain ⟨θ, hθ⟩ := exists_rapidityVec_of_mem_unitHyperbola hu
  have hcl : IsClosed (tConvexPolygon t η h ∩
      orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i))) :=
    (isClosed_tConvexPolygon t η h).inter <|
      isClosed_eq (continuous_lorentzInner_left _) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * h i * Real.cosh θ)) hcl
    fun x ⟨hxP, hxL⟩ ↦ ?_
  have hxf := mem_futureCone_iff_abs_lt.mp (tConvexPolygon_subset_futureCone ht hη hh hxP)
  have habs := abs_lt.mp hxf
  rw [Matrix.mulVec_smul, mem_orthLine_smul_iff_of_mem_unitHyperbola hu (hh i)] at hxL
  have hexp := neg_lorentzInner_rapidityVec_eq x θ; rw [← hθ, hxL, neg_neg] at hexp
  have ht1 : 0 < ((x 1 - x 0) / 2) * Real.exp θ := mul_pos (by linarith) (Real.exp_pos _)
  have ht2 : 0 < ((x 1 + x 0) / 2) * Real.exp (-θ) := mul_pos (by linarith) (Real.exp_pos _)
  have hb1 := mul_le_mul_of_nonneg_right (show ((x 1 - x 0) / 2) * Real.exp θ ≤ h i by linarith)
    (Real.exp_pos (-θ)).le
  have hb2 := mul_le_mul_of_nonneg_right (show ((x 1 + x 0) / 2) * Real.exp (-θ) ≤ h i by linarith)
    (Real.exp_pos θ).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hb1
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hb2
  have hx1_le : x 1 ≤ 2 * h i * Real.cosh θ := by rw [Real.cosh_eq]; linarith
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (hh i).le) (Real.cosh_pos θ).le)]
  intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs]
  · exact hxf.le.trans hx1_le
  · rwa [abs_of_pos ((abs_nonneg _).trans_lt hxf)]

/-- The family of genuine (nontrivial) boundary sides of a $t$-convex polygon is countable. -/
theorem countable_nontrivial_sides_tConvexPolygon (t : ℝ)
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    {s : Set (Fin 2 → ℝ) | ∃ (k : ℤ) (i : Fin n),
      s = tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i)) ∧
        s.Nontrivial}.Countable := by
  refine (Set.countable_range (fun p : ℤ × Fin n ↦ tConvexPolygon t η h ∩
    orthLine ((hypTransMatrix (p.1 * t)).mulVec (h p.2 • η p.2)))).mono ?_
  rintro s ⟨k, i, rfl, -⟩; exact ⟨(k, i), rfl⟩

/-- The family of genuine (nontrivial) boundary sides of a $t$-convex polygon ($t > 0$, $n \ge 1$)
is countably infinite. -/
theorem infinite_nontrivial_sides_tConvexPolygon [NeZero n]
    (ht : 0 < t) (hη : ∀ i, η i ∈ unitHyperbola) (hh : ∀ i, 0 < h i) :
    {s : Set (Fin 2 → ℝ) | ∃ (k : ℤ) (i : Fin n),
      s = tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i)) ∧
        s.Nontrivial}.Infinite := by
  have hsurj : (fun x : Fin 2 → ℝ ↦ x 0) '' frontier (tConvexPolygon t η h) = Set.univ := by
    ext u; refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    let A : Set ℝ := {s : ℝ | ![u, s] ∈ tConvexPolygon t η h}
    have hAbdd : BddBelow A := ⟨|u|, fun s hs ↦
      (mem_futureCone_iff_abs_lt.mp (tConvexPolygon_subset_futureCone ht hη hh hs)).le⟩
    have hAcl : IsClosed A := (isClosed_tConvexPolygon t η h).preimage
      (Continuous.matrixVecCons continuous_const
        (Continuous.matrixVecCons continuous_id continuous_const))
    let σ := sInf A
    have hσP : ![u, σ] ∈ tConvexPolygon t η h :=
      hAcl.csInf_mem ⟨_, vertPoint_mem_tConvexPolygon (t := t) hη hh u⟩ hAbdd
    refine ⟨![u, σ], ?_, rfl⟩; rw [frontier, (isClosed_tConvexPolygon t η h).closure_eq]
    refine ⟨hσP, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hdist : dist ![u, σ - ε / 2] ![u, σ] < ε := by
      rw [dist_pi_lt_iff hε]; intro j; fin_cases j
      · simpa using hε
      · rw [Real.dist_eq]; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hε, abs_two]; exact half_lt_self hε
    linarith [csInf_le hAbdd (hball hdist)]
  have hex_nt : ∃ (k₀ : ℤ) (i₀ : Fin n),
      (tConvexPolygon t η h ∩
        orthLine ((hypTransMatrix (k₀ * t)).mulVec (h i₀ • η i₀))).Nontrivial := by
    by_contra hall; push Not at hall
    have hcnt : (frontier (tConvexPolygon t η h)).Countable := by
      rw [frontier_tConvexPolygon ht hη hh]
      exact Set.countable_iUnion fun k ↦ Set.countable_iUnion fun i ↦ (hall k i).countable
    exact Set.not_countable_univ (hsurj ▸ hcnt.image (fun x : Fin 2 → ℝ ↦ x 0))
  obtain ⟨k₀, i₀, hnt₀⟩ := hex_nt
  set s₀ := tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k₀ * t)).mulVec (h i₀ • η i₀))
  obtain ⟨x₀, hx₀⟩ := hnt₀.nonempty
  have hx₀f := abs_lt.mp (mem_futureCone_iff_abs_lt.mp
    (tConvexPolygon_subset_futureCone ht hη hh hx₀.1))
  intro hfin
  have hmem_sides : ∀ m : ℕ, (hypTransMatrix ((m : ℝ) * t)).mulVec '' s₀ ∈
      {s : Set (Fin 2 → ℝ) | ∃ (k : ℤ) (i : Fin n),
        s = tConvexPolygon t η h ∩ orthLine ((hypTransMatrix (k * t)).mulVec (h i • η i)) ∧
          s.Nontrivial} := fun m ↦ by
    have hinj := Function.LeftInverse.injective (mulVec_hypTransMatrix_neg_cancel ((m : ℝ) * t))
    have hmul := mulVec_hypTransMatrix_int_add t m k₀ (h i₀ • η i₀)
    have hP : (hypTransMatrix ((m : ℝ) * t)).mulVec '' tConvexPolygon t η h =
        tConvexPolygon t η h := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_tConvexPolygon_hypTransMatrix_iff m x).mpr hx,
        fun hy ↦ ⟨(hypTransMatrix (-((m : ℝ) * t))).mulVec y,
          by simpa [neg_mul] using (mem_tConvexPolygon_hypTransMatrix_iff (-m) y).mpr hy,
          mulVec_hypTransMatrix_cancel_neg _ y⟩⟩
    have hL : (hypTransMatrix ((m : ℝ) * t)).mulVec ''
        orthLine ((hypTransMatrix (k₀ * t)).mulVec (h i₀ • η i₀)) =
        orthLine ((hypTransMatrix (((m + k₀ : ℤ) : ℝ) * t)).mulVec (h i₀ • η i₀)) := by
      ext y; rw [hmul, Int.cast_natCast, mem_orthLine_iff, lorentzInner_hypTransMatrix]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; rwa [lorentzInner_hypTransMatrix], fun hy ↦
        ⟨(hypTransMatrix (-((m : ℝ) * t))).mulVec y, ?_, mulVec_hypTransMatrix_cancel_neg _ y⟩⟩
      rwa [mem_orthLine_iff, ← lorentzInner_hypTransMatrix ((m : ℝ) * t),
        mulVec_hypTransMatrix_cancel_neg]
    exact ⟨m + k₀, i₀, by rw [Set.image_inter hinj, hP, hL], hnt₀.image hinj⟩
  obtain ⟨R, hR⟩ := ((Bornology.isBounded_biUnion hfin).mpr fun s ⟨k, i, hs, _⟩ ↦
    hs ▸ (isCompact_tConvexPolygon_inter_orthLine ht hη hh k i).isBounded).subset_closedBall 0
  have hd : 0 < x₀ 0 + x₀ 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * R / (x₀ 0 + x₀ 1) - 1) / t)
  have hxm := hR (Set.mem_biUnion (hmem_sides m) ⟨x₀, hx₀, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hxm
  have hcoord : ((hypTransMatrix ((m : ℝ) * t)).mulVec x₀) 1 ≤ R :=
    (le_abs_self _).trans ((norm_le_pi_norm _ 1).trans hxm)
  have hgrow : ((x₀ 0 + x₀ 1) / 2) * (1 + (m : ℝ) * t) ≤
      ((hypTransMatrix ((m : ℝ) * t)).mulVec x₀) 1 := by
    rw [mulVec_hypTransMatrix_one, Real.sinh_eq, Real.cosh_eq]
    have hexp_le : 1 + (m : ℝ) * t ≤ Real.exp ((m : ℝ) * t) := by
      linarith [Real.add_one_le_exp ((m : ℝ) * t)]
    linarith [mul_pos (show 0 < (x₀ 1 - x₀ 0) / 2 by linarith) (Real.exp_pos (-((m : ℝ) * t))),
      mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (x₀ 0 + x₀ 1) / 2 by linarith)]
  rw [div_lt_iff₀ ht] at hm
  linarith [(div_lt_iff₀ hd).mp (show 2 * R / (x₀ 0 + x₀ 1) < 1 + (m : ℝ) * t by linarith)]

end StructuralProperties

/-- Translation parameter $t_0 = \mathrm{arsinh}(1) > 0$ from Example 3.2. -/
noncomputable def exampleT0 : ℝ := Real.arsinh 1
lemma exampleT0_def : exampleT0 = Real.arsinh 1 := by rfl
/-- Positivity $t_0 > 0$ of the Example 3.2 parameter. -/
theorem exampleT0_pos : 0 < exampleT0 := Real.arsinh_pos_iff.mpr zero_lt_one

/-- Matrix form of $H_{t_0}$ with entries $\sqrt{2}$ and $1$. -/
theorem hypTransMatrix_exampleT0 :
    hypTransMatrix exampleT0 = Matrix.of ![![Real.sqrt 2, 1], ![1, Real.sqrt 2]] := by
  have hc : Real.cosh exampleT0 = Real.sqrt 2 := by rw [exampleT0_def, Real.cosh_arsinh]; norm_num
  have hs : Real.sinh exampleT0 = 1 := Real.sinh_arsinh 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [hc, hs]

/-- Elementary $t_0$-convex polygon $P_1$ for $\eta = (0, 1)$ and $h = 1$. -/
noncomputable def exampleP1 : Set (Fin 2 → ℝ) := elemTConvexPolygon exampleT0 ![0, 1] 1
lemma exampleP1_def : exampleP1 = elemTConvexPolygon exampleT0 ![0, 1] 1 := by rfl

/-- Explicit segment parameterization of the $k$-th boundary side of `exampleP1`. -/
theorem exampleP1_inter_orthLine_eq_image (k : ℤ) :
    exampleP1 ∩ orthLine ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1]) =
      (fun τ ↦ (hypTransMatrix (k * exampleT0)).mulVec ![0, 1] +
          τ • rightTangent ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1])) ''
        Set.Icc (-(Real.sqrt 2 - 1)) (Real.sqrt 2 - 1) := by
  set u := (hypTransMatrix (k * exampleT0)).mulVec (![0, 1] : Fin 2 → ℝ)
  have hu : u ∈ unitHyperbola :=
    mem_unitHyperbola_hypTransMatrix (mem_unitHyperbola_iff.mpr ⟨by simp, zero_lt_one⟩)
  have hsmul : ∀ m : ℤ, (hypTransMatrix (m * exampleT0)).mulVec (![0, 1] : Fin 2 → ℝ) =
      (hypTransMatrix (((m - k : ℤ) : ℝ) * exampleT0)).mulVec u := fun m ↦ by
    have hm := mulVec_hypTransMatrix_int_add exampleT0 (m - k) k ![0, 1]
    rw [sub_add_cancel] at hm; exact hm
  have hc : Real.cosh exampleT0 = Real.sqrt 2 := by rw [exampleT0_def, Real.cosh_arsinh]; norm_num
  have hs : Real.sinh exampleT0 = 1 := Real.sinh_arsinh 1
  have horth : ∀ x, x ∈ orthLine u ↔ ∃ τ : ℝ, u + τ • rightTangent u = x := fun x ↦ by
    simpa only [one_smul] using mem_orthLine_smul_iff_exists hu zero_lt_one (x := x)
  have hline : ∀ τ ψ : ℝ, lorentzInner (u + τ • rightTangent u) ((hypTransMatrix ψ).mulVec u) =
      -Real.cosh ψ + τ * Real.sinh ψ := fun τ ψ ↦ by
    simpa only [one_smul, neg_one_mul] using lorentzInner_line_hypTransMatrix hu 1 τ ψ
  ext x; simp only [exampleP1_def, Set.mem_inter_iff, mem_elemTConvexPolygon_iff, one_smul, hsmul,
    horth, Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨hall, τ, hτ⟩ ↦ ⟨τ, ?_, hτ⟩, fun ⟨τ, ⟨hlo, hhi⟩, hτ⟩ ↦ ⟨fun m ↦ ?_, τ, hτ⟩⟩
  · subst hτ; have hpos := hall (k + 1); have hneg := hall (k - 1)
    simp only [add_sub_cancel_left, Int.cast_one, one_mul, sub_sub_cancel_left, Int.cast_neg,
      neg_mul] at hpos hneg
    have hp := (mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
      (mem_unitHyperbola_hypTransMatrix (t := exampleT0) hu) zero_lt_one).mp
        (by simpa only [one_smul] using hpos)
    have hn := (mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
      (mem_unitHyperbola_hypTransMatrix (t := -exampleT0) hu) zero_lt_one).mp
        (by simpa only [one_smul] using hneg)
    rw [hline, hc, hs] at hp; rw [hline, Real.cosh_neg, Real.sinh_neg, hc, hs] at hn
    exact ⟨by linarith, by linarith⟩
  · subst hτ; set d : ℤ := m - k
    have hm_iff := mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola
      (mem_unitHyperbola_hypTransMatrix (t := (d : ℝ) * exampleT0) hu) zero_lt_one
      (x := u + τ • rightTangent u)
    rw [one_smul, hline] at hm_iff; apply hm_iff.mpr
    by_cases hd : d = 0; · simp [hd]
    have hdt : exampleT0 ≤ |(d : ℝ)| * exampleT0 := le_mul_of_one_le_left exampleT0_pos.le
      (by exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr hd))
    have hsd := Real.sinh_pos_iff.mpr (exampleT0_pos.trans_le hdt)
    have habsτ := (abs_le.mpr ⟨hlo, hhi⟩).trans (by
      simpa [hc, hs] using cosh_sub_one_div_sinh_mono exampleT0_pos hdt)
    rw [le_div_iff₀ hsd, ← abs_of_pos exampleT0_pos, ← abs_mul, Real.cosh_abs,
      abs_mul, abs_of_pos exampleT0_pos] at habsτ
    have hmul_le :
        τ * Real.sinh ((d : ℝ) * exampleT0) ≤ |τ| * Real.sinh (|(d : ℝ)| * exampleT0) := by
      have hle := le_abs_self (τ * Real.sinh ((d : ℝ) * exampleT0)); rw [abs_mul] at hle
      rcases le_or_gt 0 (d : ℝ) with h0 | h0
      · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg h0 exampleT0_pos.le))] at hle
        rwa [abs_of_nonneg h0]
      · rw [abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_neg_of_pos h0 exampleT0_pos)),
          ← Real.sinh_neg] at hle
        rwa [abs_of_neg h0, neg_mul]
    linarith

/-- Every side of `exampleP1` has positive Lorentzian length $2(\sqrt{2} - 1) > 0$. -/
theorem lorentzLength_exampleP1_side (k : ℤ) :
    let u := (hypTransMatrix (k * exampleT0)).mulVec ![0, 1]
    Real.sqrt (lorentzInner (edgeVertex u exampleT0 1 1 - leftEdgeVertex u exampleT0 1 1)
      (edgeVertex u exampleT0 1 1 - leftEdgeVertex u exampleT0 1 1)) = 2 * (Real.sqrt 2 - 1) ∧
      0 < 2 * (Real.sqrt 2 - 1) := by
  dsimp only
  have hu : (hypTransMatrix (k * exampleT0)).mulVec ![0, 1] ∈ unitHyperbola :=
    mem_unitHyperbola_hypTransMatrix (mem_unitHyperbola_iff.mpr ⟨by simp, zero_lt_one⟩)
  have hc : Real.cosh exampleT0 = Real.sqrt 2 := by rw [exampleT0_def, Real.cosh_arsinh]; norm_num
  have hs : Real.sinh exampleT0 = 1 := Real.sinh_arsinh 1
  have hpos : 0 < 2 * (Real.sqrt 2 - 1) := by
    have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  refine ⟨?_, hpos⟩
  have hba : edgeVertex ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1]) exampleT0 1 1 -
      leftEdgeVertex ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1]) exampleT0 1 1 =
      (2 * (Real.sqrt 2 - 1)) •
        rightTangent ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1]) := by
    ext i; simp [edgeVertex_def, leftEdgeVertex_def, hc, hs]; ring
  rw [hba, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_rightTangent_self hu,
    mul_one, ← sq, Real.sqrt_sq hpos.le]

/-- Consecutive inward unit normals of `exampleP1` meet at constant Lorentzian angle `exampleT0`. -/
theorem lorentzAngle_exampleP1_consecutive_normals (k : ℤ) :
    lorentzAngle ((hypTransMatrix (k * exampleT0)).mulVec ![0, 1])
      ((hypTransMatrix (((k + 1 : ℤ) : ℝ) * exampleT0)).mulVec ![0, 1]) = exampleT0 := by
  rw [show (![0, 1] : Fin 2 → ℝ) = rapidityVec 0 by ext i; fin_cases i <;> simp,
    hypTransMatrix_mulVec_rapidityVec, hypTransMatrix_mulVec_rapidityVec, lorentzAngle_rapidityVec,
    zero_add, zero_add]; push_cast
  rw [show k * exampleT0 - (k + 1) * exampleT0 = -exampleT0 by ring, abs_neg,
    abs_of_pos exampleT0_pos]


/-- At $d = 1$, `minkowskiPlaneEquiv` transports `gammaConvexPolyhedron` for $\langle H_t \rangle$
onto `tConvexPolygon t η h`. -/
theorem image_minkowskiPlaneEquiv_gammaConvexPolyhedron (t : ℝ) {n : ℕ}
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) :
    minkowskiPlaneEquiv ''
        gammaConvexPolyhedron (minkowskiHypTransGroup t)
          (fun i ↦ minkowskiPlaneEquiv.symm (η i)) h =
      tConvexPolygon t η h := by
  ext y; refine ⟨fun ⟨p, hp, hpy⟩ ↦ ?_, fun hy ↦ ⟨minkowskiPlaneEquiv.symm y,
    mem_gammaConvexPolyhedron_iff.mpr fun γ hγ i ↦ ?_, minkowskiPlaneEquiv.apply_symm_apply y⟩⟩
  · subst hpy; rw [mem_tConvexPolygon_iff]; intro i; rw [mem_elemTConvexPolygon_iff]; intro k
    have hpk := (mem_gammaConvexPolyhedron_iff.mp hp) (minkowskiHypTransEquiv t ^ k)
      (mem_minkowskiHypTransGroup_iff.mpr ⟨k, rfl⟩) i
    rwa [minkowskiHypTransEquiv_zpow, mem_minkowskiInwardHalfSpace_iff,
      ← lorentzInner_minkowskiPlaneEquiv, ← lorentzInner_minkowskiPlaneEquiv, map_smul,
      minkowskiHypTransEquiv_apply, LinearEquiv.apply_symm_apply, map_smul,
      LinearEquiv.apply_symm_apply, ← Matrix.mulVec_smul] at hpk
  · obtain ⟨k, rfl⟩ := mem_minkowskiHypTransGroup_iff.mp hγ
    have hyk := mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hy i) k
    rwa [minkowskiHypTransEquiv_zpow, mem_minkowskiInwardHalfSpace_iff,
      ← lorentzInner_minkowskiPlaneEquiv, ← lorentzInner_minkowskiPlaneEquiv,
      minkowskiPlaneEquiv.apply_symm_apply, map_smul, minkowskiHypTransEquiv_apply,
      LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply, ← Matrix.mulVec_smul]


end Papers.arxiv_1111_3511
