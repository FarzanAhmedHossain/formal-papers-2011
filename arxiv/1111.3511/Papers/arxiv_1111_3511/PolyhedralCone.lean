module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Analysis.Convex.Cone.Basic
public import Papers.arxiv_1111_3511.CoareaAlgebra

/-!
# Polyhedral Support Cones, Spherical Orthoschemes, and Symmetry Isometries

This module develops the polyhedral support-cone geometry on `Fin n → ℝ`, the inward-normal basis,
spherical-orthoscheme carriers, facets, and interior dihedral angles on the unit sphere of
`CoareaSpace`, together with the cyclic-shift and order-reversal linear isometries,
following Sections 4–7 of François Fillastre, *Polygons of the Lorentzian plane and spherical
simplexes* (`arXiv:1111.3511v3`):

1. **Open and closed support cones**: `openSupportCone`,
   `closedSupportCone`, `supportConvexCone`, openness, closedness,
   convexity, closure/interior duality (`closure_openSupportCone_eq_closedSupportCone`,
   `interior_closedSupportCone_eq_openSupportCone`), strict coordinate positivity on
   nonzero cone vectors (`pos_of_mem_closedSupportCone_ne_zero`), and pointedness
   (`closedSupportCone_inter_neg_eq_singleton_zero`).
2. **Inward normals, spherical orthoschemes, facets, and dihedral angles**:
   `orthoschemeInwardNormal`, `orthoschemeInwardNormalBasis`,
   `orthoschemeUnitNormal`, `openOrthoscheme`,
   `closedOrthoscheme`, `orthoschemeFacet`,
   `closure_openOrthoscheme_eq_closedOrthoscheme`,
   `orthoschemeDihedralAngle`, and `cos_orthoschemeDihedralAngle`.
3. **Cyclic-shift and order-reversal isometries**: `CoareaSpace.rotateIsometry`,
   `revPerm`, `revAnglePerm`, `CoareaSpace.revIsometry`,
   and their induced equivalences on `openOrthoscheme`, `closedOrthoscheme`, and `orthoschemeFacet`.

## Main declarations

- `openSupportCone`, `closedSupportCone`,
  `supportConvexCone`, `const_mem_openSupportCone`,
  `openSupportCone_nonempty`, `convex_openSupportCone`,
  `convex_closedSupportCone`, `isOpen_openSupportCone`,
  `isClosed_closedSupportCone`,
  `closure_openSupportCone_eq_closedSupportCone`,
  `interior_closedSupportCone_eq_openSupportCone`,
  `pos_of_mem_closedSupportCone_ne_zero`,
  `closedSupportCone_inter_neg_eq_singleton_zero`.
- `orthoschemeInwardNormal`, `two_mul_inner_orthoschemeInwardNormal`,
  `inner_orthoschemeInwardNormal`, `norm_sq_orthoschemeInwardNormal`,
  `norm_orthoschemeInwardNormal_pos`, `orthoschemeInwardNormalBasis`,
  `linearIndependent_orthoschemeInwardNormal`, `orthoschemeUnitNormal`,
  `inner_orthoschemeUnitNormal`.
- `openOrthoscheme`, `closedOrthoscheme`,
  `orthoschemeFacet`,
  `closedOrthoscheme_diff_openOrthoscheme_eq_iUnion_orthoschemeFacet`,
  `openOrthoscheme_nonempty`, `closedOrthoscheme_nonempty`,
  `isOpen_openOrthoscheme`, `isClosed_closedOrthoscheme`,
  `isCompact_closedOrthoscheme`, `isClosed_orthoschemeFacet`,
  `isCompact_orthoschemeFacet`, `pos_toVec_of_mem_closedOrthoscheme`,
  `closure_openOrthoscheme_eq_closedOrthoscheme`,
  `orthoschemeDihedralAngle`, `cos_orthoschemeDihedralAngle`.
- `formalEdgeLength_comp_finRotate`, `mixedCoarea_comp_finRotate`,
  `coarea_comp_finRotate`, `CoareaSpace.rotateIsometry`,
  `image_sphereEquiv_rotateIsometry_openOrthoscheme`,
  `image_sphereEquiv_rotateIsometry_closedOrthoscheme`,
  `image_sphereEquiv_rotateIsometry_orthoschemeFacet`,
  `orthoschemeDihedralAngle_comp_finRotate`.
- `revPerm`, `revAnglePerm`, `revAnglePerm_involutive`,
  `formalEdgeLength_comp_revAnglePerm`, `mixedCoarea_comp_revAnglePerm`,
  `coarea_comp_revAnglePerm`, `CoareaSpace.revIsometry`,
  `image_sphereEquiv_revIsometry_openOrthoscheme`,
  `image_sphereEquiv_revIsometry_closedOrthoscheme`,
  `image_sphereEquiv_revIsometry_orthoschemeFacet`,
  `orthoschemeDihedralAngle_comp_revAnglePerm`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v3`), Sections 4–7:
  - Section 4 (lines 461–482, support-vector cone and cyclic reindexing): `openSupportCone`,
    `closedSupportCone`, `supportConvexCone`, `openSupportCone_nonempty`,
    `closure_openSupportCone_eq_closedSupportCone`,
    `interior_closedSupportCone_eq_openSupportCone`, `pos_of_mem_closedSupportCone_ne_zero`,
    `closedSupportCone_inter_neg_eq_singleton_zero`, `formalEdgeLength_comp_finRotate`,
    `CoareaSpace.rotateIsometry`.
  - Section 6 (`Spherical orthoschemes`, lines 576–603, Eq. `\label{formcos}`):
    `orthoschemeInwardNormal`, `two_mul_inner_orthoschemeInwardNormal`,
    `orthoschemeInwardNormalBasis`, `orthoschemeUnitNormal`, `openOrthoscheme`,
    `closedOrthoscheme`, `orthoschemeFacet`, `closure_openOrthoscheme_eq_closedOrthoscheme`,
    `orthoschemeDihedralAngle`, `cos_orthoschemeDihedralAngle`.
  - Section 7 (`Spherical cone-manifolds`, lines 642–687, cyclic quotient and angle-reversal
    involution): `image_sphereEquiv_rotateIsometry_openOrthoscheme`,
    `image_sphereEquiv_rotateIsometry_closedOrthoscheme`,
    `image_sphereEquiv_rotateIsometry_orthoschemeFacet`, `revPerm`, `revAnglePerm`,
    `CoareaSpace.revIsometry`, `image_sphereEquiv_revIsometry_openOrthoscheme`,
    `image_sphereEquiv_revIsometry_closedOrthoscheme`,
    `image_sphereEquiv_revIsometry_orthoschemeFacet`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 1. Open and closed support cones in `Fin n → ℝ` -/

section SupportCones
/-- Open support cone in `Fin n → ℝ` associated to normal angles `φ : Fin n → ℝ`, consisting of
vectors whose formal edge lengths `formalEdgeLength φ i h` are strictly positive for all `i`. -/
def openSupportCone {n : ℕ} (φ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {h | ∀ i, 0 < formalEdgeLength φ i h}
/-- Definitional unfolding of `openSupportCone`. -/
theorem openSupportCone_def {n : ℕ} (φ : Fin n → ℝ) :
    openSupportCone φ = {h | ∀ i, 0 < formalEdgeLength φ i h} := by rfl
@[simp, grind =] theorem mem_openSupportCone_iff {n : ℕ} {φ h : Fin n → ℝ} :
    h ∈ openSupportCone φ ↔ ∀ i, 0 < formalEdgeLength φ i h := Iff.rfl
/-- Closed support cone in `Fin n → ℝ` associated to normal angles `φ : Fin n → ℝ`, consisting of
vectors whose formal edge lengths `formalEdgeLength φ i h` are nonnegative for all `i`. -/
def closedSupportCone {n : ℕ} (φ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {h | ∀ i, 0 ≤ formalEdgeLength φ i h}
/-- Definitional unfolding of `closedSupportCone`. -/
theorem closedSupportCone_def {n : ℕ} (φ : Fin n → ℝ) :
    closedSupportCone φ = {h | ∀ i, 0 ≤ formalEdgeLength φ i h} := by rfl
@[simp, grind =] theorem mem_closedSupportCone_iff {n : ℕ} {φ h : Fin n → ℝ} :
    h ∈ closedSupportCone φ ↔ ∀ i, 0 ≤ formalEdgeLength φ i h := Iff.rfl

/-- Every vector in `openSupportCone φ` belongs to `closedSupportCone φ`. -/
theorem openSupportCone_subset_closedSupportCone {n : ℕ} (φ : Fin n → ℝ) :
    openSupportCone φ ⊆ closedSupportCone φ := fun _ hh i ↦ (hh i).le
/-- The zero vector belongs to `closedSupportCone φ`. -/
theorem zero_mem_closedSupportCone {n : ℕ} (φ : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ closedSupportCone φ := fun _ ↦ by simp
/-- For `n ≥ 1` (`[NeZero n]`), the zero vector does not belong to `openSupportCone φ`. -/
theorem zero_notMem_openSupportCone {n : ℕ} [NeZero n] (φ : Fin n → ℝ) :
    (0 : Fin n → ℝ) ∉ openSupportCone φ :=
  fun h0 ↦ (lt_irrefl (0 : ℝ)) (by simpa using h0 0)

/-- Every strictly positive constant vector `fun _ ↦ c` (`0 < c`) belongs to `openSupportCone φ`
when all angles `φ i` are strictly positive. -/
theorem const_mem_openSupportCone {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {c : ℝ}
    (hc : 0 < c) : (fun _ ↦ c) ∈ openSupportCone φ := formalEdgeLength_const_pos hφ hc
/-- When all angles `φ i` are strictly positive, `openSupportCone φ` is nonempty. -/
theorem openSupportCone_nonempty {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) :
    (openSupportCone φ).Nonempty := ⟨fun _ ↦ 1, const_mem_openSupportCone hφ one_pos⟩
/-- `closedSupportCone φ` is nonempty (witnessed by `0`). -/
theorem closedSupportCone_nonempty {n : ℕ} (φ : Fin n → ℝ) :
    (closedSupportCone φ).Nonempty := ⟨0, zero_mem_closedSupportCone φ⟩

/-- `openSupportCone φ` is invariant under positive scalar multiplication (`0 < c`). -/
theorem smul_mem_openSupportCone {n : ℕ} {φ h : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hh : h ∈ openSupportCone φ) : c • h ∈ openSupportCone φ :=
  fun i ↦ by rw [formalEdgeLength_smul]; exact mul_pos hc (hh i)
/-- `closedSupportCone φ` is invariant under nonnegative scalar multiplication (`0 ≤ c`). -/
theorem smul_mem_closedSupportCone {n : ℕ} {φ h : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hh : h ∈ closedSupportCone φ) : c • h ∈ closedSupportCone φ :=
  fun i ↦ by rw [formalEdgeLength_smul]; exact mul_nonneg hc (hh i)
/-- `openSupportCone φ` is closed under vector addition. -/
theorem add_mem_openSupportCone {n : ℕ} {φ h k : Fin n → ℝ} (hh : h ∈ openSupportCone φ)
    (hk : k ∈ openSupportCone φ) : h + k ∈ openSupportCone φ :=
  fun i ↦ by rw [formalEdgeLength_add]; exact add_pos (hh i) (hk i)
/-- `closedSupportCone φ` is closed under vector addition. -/
theorem add_mem_closedSupportCone {n : ℕ} {φ h k : Fin n → ℝ} (hh : h ∈ closedSupportCone φ)
    (hk : k ∈ closedSupportCone φ) : h + k ∈ closedSupportCone φ :=
  fun i ↦ by rw [formalEdgeLength_add]; exact add_nonneg (hh i) (hk i)
/-- Adding a vector in `closedSupportCone φ` to a vector in `openSupportCone φ` lands in
`openSupportCone φ`. -/
theorem add_mem_openSupportCone_of_mem_closed_of_mem_open {n : ℕ} {φ h k : Fin n → ℝ}
    (hh : h ∈ closedSupportCone φ) (hk : k ∈ openSupportCone φ) : h + k ∈ openSupportCone φ :=
  fun i ↦ by rw [formalEdgeLength_add]; exact add_pos_of_nonneg_of_pos (hh i) (hk i)

/-- `openSupportCone φ` is a convex subset of `Fin n → ℝ`. -/
theorem convex_openSupportCone {n : ℕ} (φ : Fin n → ℝ) : Convex ℝ (openSupportCone φ) := by
  intro h hh k hk a b ha hb hab i
  rw [formalEdgeLength_add, formalEdgeLength_smul, formalEdgeLength_smul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hk i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hh i)) (mul_nonneg hb (hk i).le)

/-- `closedSupportCone φ` is a convex subset of `Fin n → ℝ`. -/
theorem convex_closedSupportCone {n : ℕ} (φ : Fin n → ℝ) : Convex ℝ (closedSupportCone φ) :=
  fun _ hh _ hk _ _ ha hb _ ↦
    add_mem_closedSupportCone (smul_mem_closedSupportCone ha hh) (smul_mem_closedSupportCone hb hk)

/-- `closedSupportCone φ` bundled as a `ConvexCone ℝ (Fin n → ℝ)`. -/
def supportConvexCone {n : ℕ} (φ : Fin n → ℝ) : ConvexCone ℝ (Fin n → ℝ) where
  carrier := closedSupportCone φ
  smul_mem' _ hc _ hh := smul_mem_closedSupportCone hc.le hh
  add_mem' _ hh _ hk := add_mem_closedSupportCone hh hk
/-- Definitional unfolding of `supportConvexCone`. -/
theorem supportConvexCone_def {n : ℕ} (φ : Fin n → ℝ) :
    supportConvexCone φ =
      { carrier := closedSupportCone φ
        smul_mem' := fun _ hc _ hh ↦ smul_mem_closedSupportCone hc.le hh
        add_mem' := fun _ hh _ hk ↦ add_mem_closedSupportCone hh hk } := by rfl
@[simp, grind =] theorem coe_supportConvexCone {n : ℕ} (φ : Fin n → ℝ) :
    (supportConvexCone φ : Set (Fin n → ℝ)) = closedSupportCone φ := by rfl
@[simp, grind =] theorem mem_supportConvexCone_iff {n : ℕ} {φ h : Fin n → ℝ} :
    h ∈ supportConvexCone φ ↔ h ∈ closedSupportCone φ := Iff.rfl

private lemma continuous_formalEdgeLength {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    Continuous (formalEdgeLength φ i) := by
  rw [← funext (formalEdgeLengthLM_apply φ i)]
  exact (formalEdgeLengthLM φ i).continuous_of_finiteDimensional

/-- `openSupportCone φ` is open in `Fin n → ℝ`. -/
theorem isOpen_openSupportCone {n : ℕ} (φ : Fin n → ℝ) : IsOpen (openSupportCone φ) := by
  rw [show openSupportCone φ = ⋂ i : Fin n, {h | 0 < formalEdgeLength φ i h} by ext h; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_formalEdgeLength φ i)
/-- `closedSupportCone φ` is closed in `Fin n → ℝ`. -/
theorem isClosed_closedSupportCone {n : ℕ} (φ : Fin n → ℝ) : IsClosed (closedSupportCone φ) := by
  rw [show closedSupportCone φ = ⋂ i : Fin n, {h | 0 ≤ formalEdgeLength φ i h} by ext h; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_formalEdgeLength φ i)

private lemma tendsto_add_inv_succ_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x e : E) : Filter.Tendsto (fun m : ℕ ↦ x + ((1 : ℝ) / ((m : ℝ) + 1)) • e)
      Filter.atTop (nhds x) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.add (h0.smul_const e)

/-- When all angles `φ i` are strictly positive, the topological closure of `openSupportCone φ`
equals `closedSupportCone φ`. -/
theorem closure_openSupportCone_eq_closedSupportCone {n : ℕ} {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 < φ i) : closure (openSupportCone φ) = closedSupportCone φ := by
  refine Set.Subset.antisymm
    ((isClosed_closedSupportCone φ).closure_subset_iff.mpr
      (openSupportCone_subset_closedSupportCone φ)) fun h hh ↦ ?_
  have hu : (fun _ : Fin n ↦ (1 : ℝ)) ∈ openSupportCone φ := const_mem_openSupportCone hφ one_pos
  exact mem_closure_of_tendsto (tendsto_add_inv_succ_smul h (fun _ ↦ 1))
    (Filter.Eventually.of_forall fun m ↦
      add_mem_openSupportCone_of_mem_closed_of_mem_open hh
        (smul_mem_openSupportCone (by positivity) hu))

/-- When all angles `φ i` are strictly positive, the topological interior of `closedSupportCone φ`
equals `openSupportCone φ`. -/
theorem interior_closedSupportCone_eq_openSupportCone {n : ℕ} {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 < φ i) : interior (closedSupportCone φ) = openSupportCone φ := by
  refine Set.Subset.antisymm (fun h hh i ↦ ?_)
    (interior_maximal (openSupportCone_subset_closedSupportCone φ) (isOpen_openSupportCone φ))
  let u : Fin n → ℝ := fun _ ↦ 1
  let f : ℝ → Fin n → ℝ := fun t ↦ h - t • u
  have hf_cont : Continuous f := by fun_prop
  have hnhds : f ⁻¹' interior (closedSupportCone φ) ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hf_cont).mem_nhds (by simpa [f] using hh)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
  have hineq := (interior_subset (hball ht_mem)) i
  dsimp only [f] at hineq
  rw [formalEdgeLength_sub, formalEdgeLength_smul] at hineq
  nlinarith [const_mem_openSupportCone hφ one_pos i]

private lemma val_finRotate_succ {m : ℕ} (x : Fin (m + 1)) :
    (finRotate (m + 1) x : ℕ) = ((x : ℕ) + 1) % (m + 1) := by
  rw [coe_finRotate]
  split_ifs with hlast
  · rw [hlast, Fin.val_last, Nat.mod_self]
  · have hx_lt : (x : ℕ) < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
      (fun h ↦ hlast (Fin.ext h))
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma val_iterate_finRotate_succ {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1))^[k] x : ℕ) = ((x : ℕ) + k) % (m + 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', val_finRotate_succ, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- **Strict coordinate positivity on `closedSupportCone φ \ {0}`**: if all angles `φ i` are
strictly positive, `h ∈ closedSupportCone φ`, and `h ≠ 0`, then `0 < h i` for every `i : Fin n`. -/
theorem pos_of_mem_closedSupportCone_ne_zero {n : ℕ} {φ h : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hh : h ∈ closedSupportCone φ) (hne : h ≠ 0) (i : Fin n) : 0 < h i := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ h ⟨i, Finset.mem_univ i⟩
  have hi₀_nonneg : 0 ≤ h i₀ := by
    by_contra! hneg
    have hlt_term : ∀ (θ : ℝ) (j : Fin n), 0 < θ →
        (h i₀ * Real.cosh θ - h j) / Real.sinh θ < 0 := fun θ j hθ ↦ by
      apply div_neg_of_neg_of_pos _ (Real.sinh_pos_iff.mpr hθ)
      nlinarith [Real.one_lt_cosh.mpr hθ.ne', hmin j (Finset.mem_univ j)]
    have hlt : formalEdgeLength φ i₀ h < 0 := by
      rw [formalEdgeLength_def]
      exact add_neg (hlt_term (φ (cyclicPrev i₀)) (cyclicPrev i₀) (hφ (cyclicPrev i₀)))
        (hlt_term (φ i₀) (cyclicNext i₀) (hφ i₀))
    exact hlt.not_ge (hh i₀)
  have hall_nonneg : ∀ j, 0 ≤ h j := fun j ↦ hi₀_nonneg.trans (hmin j (Finset.mem_univ j))
  have hstep : ∀ k : Fin n, h k = 0 → h (cyclicNext k) = 0 := fun k hk0 ↦ by
    have hge := hh k
    simp only [formalEdgeLength_def, hk0, zero_mul, zero_sub] at hge
    have hs1 : 0 < Real.sinh (φ (cyclicPrev k)) := Real.sinh_pos_iff.mpr (hφ (cyclicPrev k))
    have hs2 : 0 < Real.sinh (φ k) := Real.sinh_pos_iff.mpr (hφ k)
    have ht1 : -h (cyclicPrev k) / Real.sinh (φ (cyclicPrev k)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hall_nonneg (cyclicPrev k))) hs1.le
    have ht2_nonneg : 0 ≤ -h (cyclicNext k) / Real.sinh (φ k) := by linarith
    have hneg_nonneg : 0 ≤ -h (cyclicNext k) := by
      by_contra! hlt
      exact ht2_nonneg.not_gt (div_neg_of_neg_of_pos hlt hs2)
    linarith [hall_nonneg (cyclicNext k)]
  refine lt_of_lt_of_le ?_ (hmin i (Finset.mem_univ i))
  rcases hi₀_nonneg.eq_or_lt with hzero | hpos
  · exfalso
    have hiter : ∀ m : ℕ, h (cyclicNext^[m] i₀) = 0 := by
      intro m; induction m with
      | zero => exact hzero.symm
      | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    rcases n with _ | m
    · exact i.elim0
    · refine hne (funext fun j ↦ ?_)
      let k : ℕ := (m + 1) + (j : ℕ) - (i₀ : ℕ)
      have hk_eq : cyclicNext^[k] i₀ = j := by
        rw [show (cyclicNext : Fin (m + 1) → Fin (m + 1)) = finRotate (m + 1) from
          funext cyclicNext_def]
        apply Fin.ext
        rw [val_iterate_finRotate_succ,
          show (i₀ : ℕ) + k = (m + 1) + (j : ℕ) by dsimp only [k]; omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      rw [← hk_eq, hiter k, Pi.zero_apply]
  · exact hpos

/-- **Pointedness of `closedSupportCone φ`**: when all angles `φ i` are strictly positive,
`closedSupportCone φ ∩ -closedSupportCone φ = {0}`. -/
theorem closedSupportCone_inter_neg_eq_singleton_zero {n : ℕ} {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 < φ i) : closedSupportCone φ ∩ -closedSupportCone φ = {0} := by
  ext h; simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
  refine ⟨fun ⟨hh, hneg⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    obtain ⟨i, -⟩ := Function.ne_iff.mp hne
    have hpos := pos_of_mem_closedSupportCone_ne_zero hφ hh hne i
    have hneg_pos := pos_of_mem_closedSupportCone_ne_zero hφ hneg (neg_ne_zero.mpr hne) i
    simp only [Pi.neg_apply] at hneg_pos; linarith
  · subst h0; rw [neg_zero]; exact ⟨zero_mem_closedSupportCone φ, zero_mem_closedSupportCone φ⟩

end SupportCones

/-! ### 2. Inward normals, basis, spherical orthoschemes, facets, and dihedral angles -/

section Orthoscheme

/-- The `i`-th inward normal vector `e_i` of the support cone in `CoareaSpace φ hφ`, corresponding
to the standard basis vector `Pi.single i 1`. -/
def orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    CoareaSpace φ hφ := CoareaSpace.ofVec φ hφ (Pi.single i 1)
/-- Definitional unfolding of `orthoschemeInwardNormal`. -/
theorem orthoschemeInwardNormal_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    orthoschemeInwardNormal φ hφ i = CoareaSpace.ofVec φ hφ (Pi.single i 1) := by rfl
@[simp, grind =] theorem toVec_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    CoareaSpace.toVec φ hφ (orthoschemeInwardNormal φ hφ i) = Pi.single i 1 := by
  rw [orthoschemeInwardNormal_def, CoareaSpace.toVec_ofVec]

/-- Twice the inner product of `orthoschemeInwardNormal φ hφ i` with `x : CoareaSpace φ hφ` recovers
the `i`-th formal edge length of `CoareaSpace.toVec φ hφ x`. -/
theorem two_mul_inner_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) (x : CoareaSpace φ hφ) :
    2 * ⟪orthoschemeInwardNormal φ hφ i, x⟫_ℝ =
      formalEdgeLength φ i (CoareaSpace.toVec φ hφ x) := by
  rw [inner_coareaSpace_eq, toVec_orthoschemeInwardNormal, two_mul_mixedCoarea_single_left]

/-- The Gram inner product of the `i`-th and `j`-th inward normals equals `coareaMatrix φ i j`. -/
theorem inner_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) :
    ⟪orthoschemeInwardNormal φ hφ i, orthoschemeInwardNormal φ hφ j⟫_ℝ = coareaMatrix φ i j := by
  rw [inner_coareaSpace_eq, toVec_orthoschemeInwardNormal, toVec_orthoschemeInwardNormal,
    coareaMatrix_apply]

/-- The squared norm of `orthoschemeInwardNormal φ hφ i` equals `coareaMatrix φ i i`. -/
theorem norm_sq_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    ‖orthoschemeInwardNormal φ hφ i‖ ^ 2 = coareaMatrix φ i i := by
  rw [← real_inner_self_eq_norm_sq, inner_orthoschemeInwardNormal]
/-- The norm of `orthoschemeInwardNormal φ hφ i` equals `√(coareaMatrix φ i i)`. -/
theorem norm_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    ‖orthoschemeInwardNormal φ hφ i‖ = Real.sqrt (coareaMatrix φ i i) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_orthoschemeInwardNormal]
/-- Every inward normal `orthoschemeInwardNormal φ hφ i` has strictly positive norm. -/
theorem norm_orthoschemeInwardNormal_pos {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) : 0 < ‖orthoschemeInwardNormal φ hφ i‖ := by
  have hsq : 0 < ‖orthoschemeInwardNormal φ hφ i‖ ^ 2 := by
    rw [norm_sq_orthoschemeInwardNormal]; exact coareaMatrix_diag_pos hφ i
  nlinarith [norm_nonneg (orthoschemeInwardNormal φ hφ i)]
/-- Every inward normal `orthoschemeInwardNormal φ hφ i` is nonzero. -/
theorem orthoschemeInwardNormal_ne_zero {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) : orthoschemeInwardNormal φ hφ i ≠ 0 :=
  norm_pos_iff.mp (norm_orthoschemeInwardNormal_pos φ hφ i)

/-- Basis of `CoareaSpace φ hφ` formed by the inward normals `orthoschemeInwardNormal φ hφ`. -/
def orthoschemeInwardNormalBasis {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Module.Basis (Fin n) ℝ (CoareaSpace φ hφ) :=
  (Pi.basisFun ℝ (Fin n)).map (CoareaSpace.ofVec φ hφ)
/-- Definitional unfolding of `orthoschemeInwardNormalBasis`. -/
theorem orthoschemeInwardNormalBasis_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    orthoschemeInwardNormalBasis φ hφ =
      (Pi.basisFun ℝ (Fin n)).map (CoareaSpace.ofVec φ hφ) := by rfl
@[simp, grind =] theorem orthoschemeInwardNormalBasis_apply {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    orthoschemeInwardNormalBasis φ hφ i = orthoschemeInwardNormal φ hφ i := by
  rw [orthoschemeInwardNormalBasis_def, Module.Basis.map_apply, Pi.basisFun_apply,
    orthoschemeInwardNormal_def]

/-- The inward normals `orthoschemeInwardNormal φ hφ` are linearly independent over `ℝ`. -/
theorem linearIndependent_orthoschemeInwardNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    LinearIndependent ℝ (orthoschemeInwardNormal φ hφ) := by
  have h := (orthoschemeInwardNormalBasis φ hφ).linearIndependent
  rwa [funext (orthoschemeInwardNormalBasis_apply φ hφ)] at h

/-- Unit inward normal vector `‖e_i‖⁻¹ • e_i` to the `i`-th facet in `CoareaSpace φ hφ`. -/
def orthoschemeUnitNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    CoareaSpace φ hφ :=
  ‖orthoschemeInwardNormal φ hφ i‖⁻¹ • orthoschemeInwardNormal φ hφ i
/-- Definitional unfolding of `orthoschemeUnitNormal`. -/
theorem orthoschemeUnitNormal_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    orthoschemeUnitNormal φ hφ i =
      ‖orthoschemeInwardNormal φ hφ i‖⁻¹ • orthoschemeInwardNormal φ hφ i := by rfl
@[simp, grind =] theorem norm_orthoschemeUnitNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) : ‖orthoschemeUnitNormal φ hφ i‖ = 1 := by
  have hpos := norm_orthoschemeInwardNormal_pos φ hφ i
  rw [orthoschemeUnitNormal_def, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- The inner product of the `i`-th and `j`-th unit inward normals equals
`coareaMatrix φ i j / (√(coareaMatrix φ i i) * √(coareaMatrix φ j j))`. -/
theorem inner_orthoschemeUnitNormal {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    ⟪orthoschemeUnitNormal φ hφ i, orthoschemeUnitNormal φ hφ j⟫_ℝ =
      coareaMatrix φ i j /
        (Real.sqrt (coareaMatrix φ i i) * Real.sqrt (coareaMatrix φ j j)) := by
  rw [orthoschemeUnitNormal_def, orthoschemeUnitNormal_def, real_inner_smul_left,
    real_inner_smul_right, inner_orthoschemeInwardNormal, norm_orthoschemeInwardNormal,
    norm_orthoschemeInwardNormal]; ring

/-- Open spherical orthoscheme on the unit sphere of `CoareaSpace φ hφ`, cut out by
`openSupportCone φ`. -/
def openOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Set (Metric.sphere (0 : CoareaSpace φ hφ) 1) :=
  {x | CoareaSpace.toVec φ hφ x.1 ∈ openSupportCone φ}
/-- Definitional unfolding of `openOrthoscheme`. -/
theorem openOrthoscheme_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    openOrthoscheme φ hφ = {x | CoareaSpace.toVec φ hφ x.1 ∈ openSupportCone φ} := by rfl
@[simp, grind =] theorem mem_openOrthoscheme_iff {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ openOrthoscheme φ hφ ↔ CoareaSpace.toVec φ hφ x.1 ∈ openSupportCone φ := Iff.rfl

/-- Membership in `openOrthoscheme φ hφ` holds if and only if the inner product with every inward
normal `orthoschemeInwardNormal φ hφ i` is strictly positive. -/
theorem mem_openOrthoscheme_iff_inner_pos {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ openOrthoscheme φ hφ ↔ ∀ i, 0 < ⟪orthoschemeInwardNormal φ hφ i, x.1⟫_ℝ := by
  simp only [mem_openOrthoscheme_iff, mem_openSupportCone_iff,
    ← two_mul_inner_orthoschemeInwardNormal]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Closed spherical orthoscheme on the unit sphere of `CoareaSpace φ hφ`, cut out by
`closedSupportCone φ`. -/
def closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Set (Metric.sphere (0 : CoareaSpace φ hφ) 1) :=
  {x | CoareaSpace.toVec φ hφ x.1 ∈ closedSupportCone φ}
/-- Definitional unfolding of `closedOrthoscheme`. -/
theorem closedOrthoscheme_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    closedOrthoscheme φ hφ = {x | CoareaSpace.toVec φ hφ x.1 ∈ closedSupportCone φ} := by rfl
@[simp, grind =] theorem mem_closedOrthoscheme_iff {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ closedOrthoscheme φ hφ ↔ CoareaSpace.toVec φ hφ x.1 ∈ closedSupportCone φ := Iff.rfl

/-- Membership in `closedOrthoscheme φ hφ` holds if and only if the inner product with every inward
normal `orthoschemeInwardNormal φ hφ i` is nonnegative. -/
theorem mem_closedOrthoscheme_iff_inner_nonneg {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ closedOrthoscheme φ hφ ↔ ∀ i, 0 ≤ ⟪orthoschemeInwardNormal φ hφ i, x.1⟫_ℝ := by
  simp only [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff,
    ← two_mul_inner_orthoschemeInwardNormal]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The `i`-th facet of `closedOrthoscheme φ hφ`, consisting of points in `closedOrthoscheme φ hφ`
whose `i`-th formal edge length vanishes. -/
def orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    Set (Metric.sphere (0 : CoareaSpace φ hφ) 1) :=
  {x | x ∈ closedOrthoscheme φ hφ ∧ formalEdgeLength φ i (CoareaSpace.toVec φ hφ x.1) = 0}
/-- Definitional unfolding of `orthoschemeFacet`. -/
theorem orthoschemeFacet_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    orthoschemeFacet φ hφ i =
      {x | x ∈ closedOrthoscheme φ hφ ∧
        formalEdgeLength φ i (CoareaSpace.toVec φ hφ x.1) = 0} := by rfl
@[simp, grind =] theorem mem_orthoschemeFacet_iff {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {i : Fin n} {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ orthoschemeFacet φ hφ i ↔
      x ∈ closedOrthoscheme φ hφ ∧
        formalEdgeLength φ i (CoareaSpace.toVec φ hφ x.1) = 0 := Iff.rfl

/-- Membership in `orthoschemeFacet φ hφ i` holds if and only if `x ∈ closedOrthoscheme φ hφ` and
`x.1` is orthogonal to `orthoschemeInwardNormal φ hφ i`. -/
theorem mem_orthoschemeFacet_iff_inner_eq_zero {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {i : Fin n} {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} :
    x ∈ orthoschemeFacet φ hφ i ↔
      x ∈ closedOrthoscheme φ hφ ∧ ⟪orthoschemeInwardNormal φ hφ i, x.1⟫_ℝ = 0 := by
  rw [mem_orthoschemeFacet_iff, ← two_mul_inner_orthoschemeInwardNormal]
  exact and_congr_right' ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `openOrthoscheme φ hφ` is contained in `closedOrthoscheme φ hφ`. -/
theorem openOrthoscheme_subset_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    openOrthoscheme φ hφ ⊆ closedOrthoscheme φ hφ :=
  fun _ hx ↦ openSupportCone_subset_closedSupportCone φ hx
/-- Every facet `orthoschemeFacet φ hφ i` is contained in `closedOrthoscheme φ hφ`. -/
theorem orthoschemeFacet_subset_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) : orthoschemeFacet φ hφ i ⊆ closedOrthoscheme φ hφ := fun _ hx ↦ hx.1
/-- `openOrthoscheme φ hφ` is disjoint from every facet `orthoschemeFacet φ hφ i`. -/
theorem disjoint_openOrthoscheme_orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i : Fin n) : Disjoint (openOrthoscheme φ hφ) (orthoschemeFacet φ hφ i) :=
  Set.disjoint_left.mpr fun _ hopen hfacet ↦ (hopen i).ne' hfacet.2

/-- The complement `closedOrthoscheme φ hφ \ openOrthoscheme φ hφ` is the union of the facets
`orthoschemeFacet φ hφ i` over `i : Fin n`. -/
theorem closedOrthoscheme_diff_openOrthoscheme_eq_iUnion_orthoschemeFacet {n : ℕ}
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    closedOrthoscheme φ hφ \ openOrthoscheme φ hφ = ⋃ i : Fin n, orthoschemeFacet φ hφ i := by
  ext x
  simp only [Set.mem_sdiff, mem_closedOrthoscheme_iff, mem_closedSupportCone_iff,
    mem_openOrthoscheme_iff, mem_openSupportCone_iff, Set.mem_iUnion, mem_orthoschemeFacet_iff]
  refine ⟨fun ⟨hclosed, hnotopen⟩ ↦ ?_, fun ⟨_, hclosed, hi0⟩ ↦
    ⟨hclosed, fun hopen ↦ (hopen _).ne' hi0⟩⟩
  push Not at hnotopen; obtain ⟨i, hi_le⟩ := hnotopen
  exact ⟨i, hclosed, le_antisymm hi_le (hclosed i)⟩

/-- For `n ≥ 1` (`[NeZero n]`), `openOrthoscheme φ hφ` is nonempty. -/
theorem openOrthoscheme_nonempty {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    (openOrthoscheme φ hφ).Nonempty := by
  let u : CoareaSpace φ hφ := CoareaSpace.ofVec φ hφ (fun _ ↦ 1)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hv := congr_fun (congr_arg (CoareaSpace.toVec φ hφ) h0) 0; simp [u] at hv
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hp_sphere : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : CoareaSpace φ hφ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hu_norm.le,
      inv_mul_cancel₀ hu_norm.ne']
  refine ⟨⟨‖u‖⁻¹ • u, hp_sphere⟩, ?_⟩
  rw [mem_openOrthoscheme_iff, map_smul, CoareaSpace.toVec_ofVec]
  exact smul_mem_openSupportCone (inv_pos.mpr hu_norm) (const_mem_openSupportCone hφ one_pos)

/-- For `n ≥ 1` (`[NeZero n]`), `closedOrthoscheme φ hφ` is nonempty. -/
theorem closedOrthoscheme_nonempty {n : ℕ} [NeZero n] (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    (closedOrthoscheme φ hφ).Nonempty :=
  (openOrthoscheme_nonempty φ hφ).mono (openOrthoscheme_subset_closedOrthoscheme φ hφ)

private lemma continuous_toVec_sphere {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Continuous (fun x : Metric.sphere (0 : CoareaSpace φ hφ) 1 ↦ CoareaSpace.toVec φ hφ x.1) :=
  (CoareaSpace.toVec φ hφ).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

/-- `openOrthoscheme φ hφ` is open in `Metric.sphere (0 : CoareaSpace φ hφ) 1`. -/
theorem isOpen_openOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    IsOpen (openOrthoscheme φ hφ) :=
  (isOpen_openSupportCone φ).preimage (continuous_toVec_sphere φ hφ)
/-- `closedOrthoscheme φ hφ` is closed in `Metric.sphere (0 : CoareaSpace φ hφ) 1`. -/
theorem isClosed_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    IsClosed (closedOrthoscheme φ hφ) :=
  (isClosed_closedSupportCone φ).preimage (continuous_toVec_sphere φ hφ)
/-- `closedOrthoscheme φ hφ` is compact. -/
theorem isCompact_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    IsCompact (closedOrthoscheme φ hφ) := by
  have : CompactSpace (Metric.sphere (0 : CoareaSpace φ hφ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : CoareaSpace φ hφ) 1)
  exact (isClosed_closedOrthoscheme φ hφ).isCompact
/-- Every facet `orthoschemeFacet φ hφ i` is closed in `Metric.sphere (0 : CoareaSpace φ hφ) 1`. -/
theorem isClosed_orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    IsClosed (orthoschemeFacet φ hφ i) :=
  (isClosed_closedOrthoscheme φ hφ).inter
    (isClosed_eq ((continuous_formalEdgeLength φ i).comp (continuous_toVec_sphere φ hφ))
      continuous_const)
/-- Every facet `orthoschemeFacet φ hφ i` is compact. -/
theorem isCompact_orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    IsCompact (orthoschemeFacet φ hφ i) :=
  (isCompact_closedOrthoscheme φ hφ).of_isClosed_subset
    (isClosed_orthoschemeFacet φ hφ i) (orthoschemeFacet_subset_closedOrthoscheme φ hφ i)

/-- Every point `x ∈ closedOrthoscheme φ hφ` has strictly positive coordinates
`0 < CoareaSpace.toVec φ hφ x.1 i`. -/
theorem pos_toVec_of_mem_closedOrthoscheme {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x : Metric.sphere (0 : CoareaSpace φ hφ) 1} (hx : x ∈ closedOrthoscheme φ hφ) (i : Fin n) :
    0 < CoareaSpace.toVec φ hφ x.1 i := by
  have hne : CoareaSpace.toVec φ hφ x.1 ≠ 0 := fun h0 ↦ by
    have hc1 := mem_sphere_zero_one_coareaSpace_iff.mp x.2
    rw [h0, coarea_zero] at hc1; exact zero_ne_one hc1
  exact pos_of_mem_closedSupportCone_ne_zero hφ hx hne i

/-- The closure of `openOrthoscheme φ hφ` in `Metric.sphere (0 : CoareaSpace φ hφ) 1` equals
`closedOrthoscheme φ hφ`. -/
theorem closure_openOrthoscheme_eq_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) : closure (openOrthoscheme φ hφ) = closedOrthoscheme φ hφ := by
  refine Set.Subset.antisymm
    ((isClosed_closedOrthoscheme φ hφ).closure_subset_iff.mpr
      (openOrthoscheme_subset_closedOrthoscheme φ hφ)) fun x hx ↦ ?_
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : CoareaSpace.toVec φ hφ x.1 ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖x.1‖ = 0 := by rw [norm_coareaSpace_eq, h0, coarea_zero, Real.sqrt_zero]
    linarith
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx_ne
  let e : CoareaSpace φ hφ := CoareaSpace.ofVec φ hφ (fun _ ↦ 1)
  let w : ℕ → CoareaSpace φ hφ := fun m ↦ x.1 + ((1 : ℝ) / ((m : ℝ) + 1)) • e
  have hw_open : ∀ m, CoareaSpace.toVec φ hφ (w m) ∈ openSupportCone φ := fun m ↦ by
    dsimp only [w, e]; rw [map_add, map_smul, CoareaSpace.toVec_ofVec]
    exact add_mem_openSupportCone_of_mem_closed_of_mem_open hx
      (smul_mem_openSupportCone (by positivity) (const_mem_openSupportCone hφ one_pos))
  have hw_norm_pos : ∀ m, 0 < ‖w m‖ := fun m ↦ norm_pos_iff.mpr fun h0 ↦ by
    have hl := hw_open m i₀; rw [h0, map_zero, formalEdgeLength_zero] at hl; exact lt_irrefl 0 hl
  let p : ℕ → Metric.sphere (0 : CoareaSpace φ hφ) 1 := fun m ↦
    ⟨‖w m‖⁻¹ • w m, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        Real.norm_of_nonneg (hw_norm_pos m).le, inv_mul_cancel₀ (hw_norm_pos m).ne']⟩
  have hp_mem : ∀ m, p m ∈ openOrthoscheme φ hφ := fun m ↦ by
    rw [mem_openOrthoscheme_iff]; change CoareaSpace.toVec φ hφ (‖w m‖⁻¹ • w m) ∈ openSupportCone φ
    rw [map_smul]; exact smul_mem_openSupportCone (inv_pos.mpr (hw_norm_pos m)) (hw_open m)
  have hw_tend : Filter.Tendsto w Filter.atTop (nhds x.1) := tendsto_add_inv_succ_smul x.1 e
  have hnorm_tend : Filter.Tendsto (fun m ↦ ‖w m‖) Filter.atTop (nhds 1) := by
    rw [← hx_norm]; exact hw_tend.norm
  have hp_val_tend : Filter.Tendsto (fun m ↦ (p m : CoareaSpace φ hφ)) Filter.atTop (nhds x.1) := by
    simpa [p] using (hnorm_tend.inv₀ one_ne_zero).smul hw_tend
  exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr hp_val_tend)
    (Filter.Eventually.of_forall hp_mem)

/-- Interior dihedral angle `π - ∠(e_i, e_j)` between the `i`-th and `j`-th facets of
`closedOrthoscheme φ hφ`. -/
def orthoschemeDihedralAngle {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i j : Fin n) : ℝ :=
  Real.pi - InnerProductGeometry.angle (orthoschemeInwardNormal φ hφ i)
    (orthoschemeInwardNormal φ hφ j)
/-- Definitional unfolding of `orthoschemeDihedralAngle`. -/
theorem orthoschemeDihedralAngle_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    orthoschemeDihedralAngle φ hφ i j =
      Real.pi - InnerProductGeometry.angle (orthoschemeInwardNormal φ hφ i)
        (orthoschemeInwardNormal φ hφ j) := by rfl

/-- Symmetry of `orthoschemeDihedralAngle` in its two facet indices. -/
theorem orthoschemeDihedralAngle_comm {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    orthoschemeDihedralAngle φ hφ i j = orthoschemeDihedralAngle φ hφ j i := by
  rw [orthoschemeDihedralAngle_def, orthoschemeDihedralAngle_def, InnerProductGeometry.angle_comm]
/-- For equal indices `i = j`, `orthoschemeDihedralAngle φ hφ i i` equals `π`. -/
theorem orthoschemeDihedralAngle_self {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    orthoschemeDihedralAngle φ hφ i i = Real.pi := by
  rw [orthoschemeDihedralAngle_def,
    InnerProductGeometry.angle_self (orthoschemeInwardNormal_ne_zero φ hφ i), sub_zero]
/-- Every dihedral angle `orthoschemeDihedralAngle φ hφ i j` lies in `[0, π]`. -/
theorem orthoschemeDihedralAngle_mem_Icc {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) : orthoschemeDihedralAngle φ hφ i j ∈ Set.Icc 0 Real.pi := by
  rw [orthoschemeDihedralAngle_def, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _),
    sub_le_self _ (InnerProductGeometry.angle_nonneg _ _)⟩
/-- Cosine formula for `orthoschemeDihedralAngle` in terms of `coareaMatrix φ`:
`-coareaMatrix φ i j / (√(coareaMatrix φ i i) * √(coareaMatrix φ j j))`. -/
theorem cos_orthoschemeDihedralAngle {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    Real.cos (orthoschemeDihedralAngle φ hφ i j) =
      -coareaMatrix φ i j /
        (Real.sqrt (coareaMatrix φ i i) * Real.sqrt (coareaMatrix φ j j)) := by
  rw [orthoschemeDihedralAngle_def, Real.cos_pi_sub, InnerProductGeometry.cos_angle,
    inner_orthoschemeInwardNormal, norm_orthoschemeInwardNormal, norm_orthoschemeInwardNormal,
    neg_div]

/-- Explicit cosine formula (`\eqref{formcos}`) for the interior dihedral angle between adjacent
facets `k` and `cyclicNext k` when `3 ≤ n`. -/
theorem cos_orthoschemeDihedralAngle_cyclicNext {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (k : Fin n) :
    Real.cos (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) =
      Real.sqrt ((Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ (cyclicNext k))) /
        (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k)))) := by
  have hn2 : 2 ≤ n := by omega
  have hs0 : 0 < Real.sinh (φ (cyclicPrev k)) := Real.sinh_pos_iff.mpr (hφ (cyclicPrev k))
  have hs1 : 0 < Real.sinh (φ k) := Real.sinh_pos_iff.mpr (hφ k)
  have hs2 : 0 < Real.sinh (φ (cyclicNext k)) := Real.sinh_pos_iff.mpr (hφ (cyclicNext k))
  have hs01 : 0 < Real.sinh (φ (cyclicPrev k) + φ k) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ (cyclicPrev k)) (hφ k))
  have hs12 : 0 < Real.sinh (φ k + φ (cyclicNext k)) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ k) (hφ (cyclicNext k)))
  rw [cos_orthoschemeDihedralAngle, coareaMatrix_cyclicNext hn,
    coareaMatrix_diag_eq_sinh_add hn2 (hφ (cyclicPrev k)) (hφ k),
    coareaMatrix_diag_eq_sinh_add hn2 (by rw [cyclicPrev_cyclicNext]; exact hφ k)
      (hφ (cyclicNext k)), cyclicPrev_cyclicNext]
  have hprod_nonneg : 0 ≤ Real.sinh (φ (cyclicPrev k) + φ k) /
      (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) := by positivity
  rw [← Real.sqrt_mul hprod_nonneg]
  have hrad_pos : 0 < Real.sinh (φ (cyclicPrev k) + φ k) /
      (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) *
      (Real.sinh (φ k + φ (cyclicNext k)) /
        (2 * Real.sinh (φ k) * Real.sinh (φ (cyclicNext k)))) := by positivity
  have hLHS_pos : 0 < -(-1 / (2 * Real.sinh (φ k))) /
      Real.sqrt (Real.sinh (φ (cyclicPrev k) + φ k) /
        (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) *
        (Real.sinh (φ k + φ (cyclicNext k)) /
          (2 * Real.sinh (φ k) * Real.sinh (φ (cyclicNext k))))) := by
    rw [← neg_div, neg_neg]; positivity
  have hRHS_pos : 0 < Real.sqrt ((Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ (cyclicNext k))) /
      (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k)))) := by positivity
  have hsq : (-(-1 / (2 * Real.sinh (φ k))) /
      Real.sqrt (Real.sinh (φ (cyclicPrev k) + φ k) /
        (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) *
        (Real.sinh (φ k + φ (cyclicNext k)) /
          (2 * Real.sinh (φ k) * Real.sinh (φ (cyclicNext k)))))) ^ 2 =
      (Real.sqrt ((Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ (cyclicNext k))) /
        (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k))))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hrad_pos.le, Real.sq_sqrt (by positivity)]
    field_simp [hs0.ne', hs1.ne', hs2.ne', hs01.ne', hs12.ne']
  nlinarith [sq_nonneg (-(-1 / (2 * Real.sinh (φ k))) /
    Real.sqrt (Real.sinh (φ (cyclicPrev k) + φ k) /
      (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) *
      (Real.sinh (φ k + φ (cyclicNext k)) /
        (2 * Real.sinh (φ k) * Real.sinh (φ (cyclicNext k))))) -
    Real.sqrt ((Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ (cyclicNext k))) /
      (Real.sinh (φ (cyclicPrev k) + φ k) * Real.sinh (φ k + φ (cyclicNext k)))))]

/-- For `3 ≤ n`, the cosine of every adjacent interior dihedral angle lies strictly in `(0, 1)`. -/
theorem cos_orthoschemeDihedralAngle_cyclicNext_mem_Ioo {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (k : Fin n) :
    Real.cos (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ∈ Set.Ioo 0 1 := by
  rw [cos_orthoschemeDihedralAngle_cyclicNext hn φ hφ k, Set.mem_Ioo]
  have hs0 : 0 < Real.sinh (φ (cyclicPrev k)) := Real.sinh_pos_iff.mpr (hφ (cyclicPrev k))
  have hs1 : 0 < Real.sinh (φ k) := Real.sinh_pos_iff.mpr (hφ k)
  have hs2 : 0 < Real.sinh (φ (cyclicNext k)) := Real.sinh_pos_iff.mpr (hφ (cyclicNext k))
  have hs01 : 0 < Real.sinh (φ (cyclicPrev k) + φ k) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ (cyclicPrev k)) (hφ k))
  have hs12 : 0 < Real.sinh (φ k + φ (cyclicNext k)) :=
    Real.sinh_pos_iff.mpr (add_pos (hφ k) (hφ (cyclicNext k)))
  have hdiff := sinh_add_mul_sinh_add_sub_sinh_mul_sinh (φ (cyclicPrev k)) (φ k)
    (φ (cyclicNext k))
  have htot : 0 < Real.sinh (φ (cyclicPrev k) + φ k + φ (cyclicNext k)) :=
    Real.sinh_pos_iff.mpr (add_pos (add_pos (hφ (cyclicPrev k)) (hφ k)) (hφ (cyclicNext k)))
  refine ⟨by positivity, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (mul_pos hs01 hs12)]
  nlinarith [mul_pos hs1 htot]

/-- For `3 ≤ n`, every adjacent interior dihedral angle is strictly acute (`∈ (0, π / 2)`). -/
theorem orthoschemeDihedralAngle_cyclicNext_mem_Ioo {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (k : Fin n) :
    orthoschemeDihedralAngle φ hφ k (cyclicNext k) ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hcos := cos_orthoschemeDihedralAngle_cyclicNext_mem_Ioo hn φ hφ k
  have hmem := orthoschemeDihedralAngle_mem_Icc φ hφ k (cyclicNext k)
  have hlt_pi2 : orthoschemeDihedralAngle φ hφ k (cyclicNext k) < Real.pi / 2 := by
    by_contra! hge
    have hle : Real.cos (orthoschemeDihedralAngle φ hφ k (cyclicNext k)) ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hmem hge
    rw [Real.cos_pi_div_two] at hle; linarith [hcos.1]
  have hpos : 0 < orthoschemeDihedralAngle φ hφ k (cyclicNext k) := by
    rcases hmem.1.eq_or_lt with h0 | hgt
    · exfalso; rw [← h0, Real.cos_zero] at hcos; exact hcos.2.ne rfl
    · exact hgt
  exact ⟨hpos, hlt_pi2⟩

/-- For non-adjacent distinct facets `j ∉ {k, cyclicPrev k, cyclicNext k}`, the interior dihedral
angle equals `π / 2` (the facets meet orthogonally). -/
theorem orthoschemeDihedralAngle_of_nonadj {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    {k j : Fin n} (hjk : j ≠ k) (hprev : j ≠ cyclicPrev k) (hnext : j ≠ cyclicNext k) :
    orthoschemeDihedralAngle φ hφ k j = Real.pi / 2 := by
  have hcos : Real.cos (orthoschemeDihedralAngle φ hφ k j) = 0 := by
    rw [cos_orthoschemeDihedralAngle, coareaMatrix_of_nonadj φ hjk hprev hnext]; simp
  have hmem := orthoschemeDihedralAngle_mem_Icc φ hφ k j
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact Real.strictAntiOn_cos.injOn hmem hpi2 (by rw [hcos, Real.cos_pi_div_two])

end Orthoscheme

/-! ### 3. Cyclic shift and order-reversal linear isometries -/

private lemma mem_equiv_image_iff {α β : Type*} (e : α ≃ β) (s : Set α) (y : β) :
    y ∈ e '' s ↔ e.symm y ∈ s :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

section CyclicShift

/-- Reindexing `φ` and `h` along `finRotate n` shifts `formalEdgeLength` by `finRotate n`. -/
theorem formalEdgeLength_comp_finRotate {n : ℕ} (φ h : Fin n → ℝ) (i : Fin n) :
    formalEdgeLength (φ ∘ finRotate n) i (h ∘ finRotate n) =
      formalEdgeLength φ (finRotate n i) h := by
  rw [formalEdgeLength_def, formalEdgeLength_def]
  have hprev : finRotate n (cyclicPrev i) = cyclicPrev (finRotate n i) := by
    rw [cyclicPrev_def, cyclicPrev_def, (finRotate n).apply_symm_apply,
      (finRotate n).symm_apply_apply]
  simp only [Function.comp_apply, hprev, cyclicNext_def]
/-- `mixedCoarea` is invariant under simultaneous cyclic reindexing of `φ`, `h`, and `k` by
`finRotate n`. -/
theorem mixedCoarea_comp_finRotate {n : ℕ} (φ h k : Fin n → ℝ) :
    mixedCoarea (φ ∘ finRotate n) (h ∘ finRotate n) (k ∘ finRotate n) = mixedCoarea φ h k := by
  rw [mixedCoarea_apply, mixedCoarea_apply]; congr 1
  simp_rw [Function.comp_apply, formalEdgeLength_comp_finRotate]
  exact Equiv.sum_comp (finRotate n) (fun j ↦ h j * formalEdgeLength φ j k)
/-- `coarea` is invariant under simultaneous cyclic reindexing of `φ` and `h` by `finRotate n`. -/
theorem coarea_comp_finRotate {n : ℕ} (φ h : Fin n → ℝ) :
    coarea (φ ∘ finRotate n) (h ∘ finRotate n) = coarea φ h := by
  rw [coarea_def, coarea_def, mixedCoarea_comp_finRotate]

/-- Linear isometric equivalence `CoareaSpace φ hφ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ finRotate n) _` induced
by cyclic coordinate shift `h ↦ h ∘ finRotate n`. -/
def CoareaSpace.rotateIsometry {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    CoareaSpace φ hφ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) where
  toFun x := CoareaSpace.ofVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))
    (CoareaSpace.toVec φ hφ x ∘ finRotate n)
  invFun y := CoareaSpace.ofVec φ hφ
    (CoareaSpace.toVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) y ∘ (finRotate n).symm)
  map_add' x y := by ext i; simp [Pi.add_apply]
  map_smul' c x := by ext i; simp [Pi.smul_apply]
  left_inv x := by ext i; simp only [CoareaSpace.toVec_ofVec, Function.comp_apply,
    Equiv.apply_symm_apply]
  right_inv y := by ext i; simp only [CoareaSpace.toVec_ofVec, Function.comp_apply,
    Equiv.symm_apply_apply]
  norm_map' x := by
    change ‖CoareaSpace.ofVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))
      (CoareaSpace.toVec φ hφ x ∘ finRotate n)‖ = ‖x‖
    rw [norm_coareaSpace_eq, norm_coareaSpace_eq, CoareaSpace.toVec_ofVec, coarea_comp_finRotate]

/-- Definitional forward evaluation of `CoareaSpace.rotateIsometry`. -/
theorem CoareaSpace.rotateIsometry_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (x : CoareaSpace φ hφ) :
    CoareaSpace.rotateIsometry φ hφ x =
      CoareaSpace.ofVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))
        (CoareaSpace.toVec φ hφ x ∘ finRotate n) := by rfl
/-- Definitional inverse evaluation of `CoareaSpace.rotateIsometry`. -/
theorem CoareaSpace.rotateIsometry_symm_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))) :
    (CoareaSpace.rotateIsometry φ hφ).symm y =
      CoareaSpace.ofVec φ hφ
        (CoareaSpace.toVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) y ∘
          (finRotate n).symm) := by rfl
@[simp, grind =] theorem CoareaSpace.toVec_rotateIsometry {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (x : CoareaSpace φ hφ) :
    CoareaSpace.toVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))
        (CoareaSpace.rotateIsometry φ hφ x) =
      CoareaSpace.toVec φ hφ x ∘ finRotate n := by
  rw [CoareaSpace.rotateIsometry_def, CoareaSpace.toVec_ofVec]
/-- Coordinatewise forward evaluation of `CoareaSpace.rotateIsometry`. -/
theorem CoareaSpace.toVec_rotateIsometry_apply {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (x : CoareaSpace φ hφ) (i : Fin n) :
    CoareaSpace.toVec (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k))
        (CoareaSpace.rotateIsometry φ hφ x) i =
      CoareaSpace.toVec φ hφ x (finRotate n i) := by
  rw [CoareaSpace.toVec_rotateIsometry, Function.comp_apply]
@[simp, grind =] theorem CoareaSpace.toVec_rotateIsometry_symm {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))) :
    CoareaSpace.toVec φ hφ ((CoareaSpace.rotateIsometry φ hφ).symm y) =
      CoareaSpace.toVec (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) y ∘
        (finRotate n).symm := by
  rw [CoareaSpace.rotateIsometry_symm_def, CoareaSpace.toVec_ofVec]
/-- Coordinatewise inverse evaluation of `CoareaSpace.rotateIsometry`. -/
theorem CoareaSpace.toVec_rotateIsometry_symm_apply {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))) (i : Fin n) :
    CoareaSpace.toVec φ hφ ((CoareaSpace.rotateIsometry φ hφ).symm y) i =
      CoareaSpace.toVec (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k)) y
        ((finRotate n).symm i) := by
  rw [CoareaSpace.toVec_rotateIsometry_symm, Function.comp_apply]
@[simp, grind =] theorem CoareaSpace.rotateIsometry_orthoschemeInwardNormal {n : ℕ}
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    CoareaSpace.rotateIsometry φ hφ (orthoschemeInwardNormal φ hφ i) =
      orthoschemeInwardNormal (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k))
        ((finRotate n).symm i) := by
  ext j; simp only [CoareaSpace.toVec_rotateIsometry, Function.comp_apply,
    toVec_orthoschemeInwardNormal, Pi.single_apply, (finRotate n).eq_symm_apply]

private lemma formalEdgeLength_toVec_rotateIsometry_symm {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i)
    (y : Metric.sphere (0 : CoareaSpace (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i))) 1)
    (i : Fin n) :
    formalEdgeLength φ i
        (CoareaSpace.toVec φ hφ (((CoareaSpace.rotateIsometry φ hφ).sphereEquiv 1).symm y)) =
      formalEdgeLength (φ ∘ finRotate n) ((finRotate n).symm i)
        (CoareaSpace.toVec (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k)) y) := by
  simp only [LinearIsometryEquiv.sphereEquiv_symm, LinearIsometryEquiv.coe_sphereEquiv_apply,
    CoareaSpace.toVec_rotateIsometry_symm]
  have hcomp : CoareaSpace.toVec (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k)) y =
      (CoareaSpace.toVec (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k)) y ∘
        (finRotate n).symm) ∘ finRotate n := by
    ext k; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  conv_rhs => rw [hcomp, formalEdgeLength_comp_finRotate, (finRotate n).apply_symm_apply]

/-- `CoareaSpace.rotateIsometry` maps `openOrthoscheme φ hφ` onto
`openOrthoscheme (φ ∘ finRotate n) _`. -/
theorem image_sphereEquiv_rotateIsometry_openOrthoscheme {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.rotateIsometry φ hφ).sphereEquiv 1 '' openOrthoscheme φ hφ =
      openOrthoscheme (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) := by
  ext y; rw [mem_equiv_image_iff, mem_openOrthoscheme_iff, mem_openOrthoscheme_iff]
  simp only [mem_openSupportCone_iff, formalEdgeLength_toVec_rotateIsometry_symm]
  exact ⟨fun hy i ↦ by simpa only [Equiv.symm_apply_apply] using hy (finRotate n i),
    fun hy i ↦ hy ((finRotate n).symm i)⟩
/-- `CoareaSpace.rotateIsometry` maps `closedOrthoscheme φ hφ` onto
`closedOrthoscheme (φ ∘ finRotate n) _`. -/
theorem image_sphereEquiv_rotateIsometry_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.rotateIsometry φ hφ).sphereEquiv 1 '' closedOrthoscheme φ hφ =
      closedOrthoscheme (φ ∘ finRotate n) (fun i ↦ hφ (finRotate n i)) := by
  ext y; rw [mem_equiv_image_iff, mem_closedOrthoscheme_iff, mem_closedOrthoscheme_iff]
  simp only [mem_closedSupportCone_iff, formalEdgeLength_toVec_rotateIsometry_symm]
  exact ⟨fun hy i ↦ by simpa only [Equiv.symm_apply_apply] using hy (finRotate n i),
    fun hy i ↦ hy ((finRotate n).symm i)⟩
/-- `CoareaSpace.rotateIsometry` maps `orthoschemeFacet φ hφ i` onto
`orthoschemeFacet (φ ∘ finRotate n) _ ((finRotate n).symm i)`. -/
theorem image_sphereEquiv_rotateIsometry_orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    (CoareaSpace.rotateIsometry φ hφ).sphereEquiv 1 '' orthoschemeFacet φ hφ i =
      orthoschemeFacet (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k))
        ((finRotate n).symm i) := by
  ext y; rw [mem_equiv_image_iff, mem_orthoschemeFacet_iff, mem_orthoschemeFacet_iff,
    ← mem_equiv_image_iff, image_sphereEquiv_rotateIsometry_closedOrthoscheme,
    formalEdgeLength_toVec_rotateIsometry_symm]
/-- Cyclic-shift invariance of `orthoschemeDihedralAngle`. -/
theorem orthoschemeDihedralAngle_comp_finRotate {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) :
    orthoschemeDihedralAngle (φ ∘ finRotate n) (fun k ↦ hφ (finRotate n k)) i j =
      orthoschemeDihedralAngle φ hφ (finRotate n i) (finRotate n j) := by
  rw [orthoschemeDihedralAngle_def, orthoschemeDihedralAngle_def]; congr 1
  have hi := CoareaSpace.rotateIsometry_orthoschemeInwardNormal φ hφ (finRotate n i)
  have hj := CoareaSpace.rotateIsometry_orthoschemeInwardNormal φ hφ (finRotate n j)
  rw [(finRotate n).symm_apply_apply] at hi hj
  rw [← hi, ← hj]; exact (CoareaSpace.rotateIsometry φ hφ).toLinearIsometry.angle_map _ _
end CyclicShift

section OrderReversal
/-- Order-reversing permutation `i ↦ Fin.rev i` on `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
/-- Definitional unfolding of `revPerm`. -/
theorem revPerm_def (n : ℕ) :
    revPerm n = ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ := by rfl
@[simp, grind =] theorem revPerm_apply {n : ℕ} (i : Fin n) : revPerm n i = Fin.rev i := by rfl
@[simp, grind =] theorem revPerm_symm (n : ℕ) : (revPerm n).symm = revPerm n := by rfl

/-- Reversing indices conjugates `cyclicNext` into `cyclicPrev`. -/
@[simp, grind =] theorem rev_cyclicNext {n : ℕ} (i : Fin n) :
    Fin.rev (cyclicNext i) = cyclicPrev (Fin.rev i) := by
  symm; rw [cyclicPrev_eq_iff_eq_cyclicNext]
  rcases n with _ | m
  · exact i.elim0
  · apply Fin.ext
    rw [cyclicNext_def, cyclicNext_def, val_finRotate_succ, Fin.val_rev, Fin.val_rev,
      val_finRotate_succ]
    have hi_lt : (i : ℕ) < m + 1 := i.isLt
    by_cases hlast : (i : ℕ) = m
    · rw [hlast, Nat.mod_self, show m + 1 - (0 + 1) + 1 = m + 1 by omega, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < m + 1),
        Nat.mod_eq_of_lt (by omega : m + 1 - ((i : ℕ) + 1 + 1) + 1 < m + 1)]
      omega

/-- Reversing indices conjugates `cyclicPrev` into `cyclicNext`. -/
@[simp, grind =] theorem rev_cyclicPrev {n : ℕ} (i : Fin n) :
    Fin.rev (cyclicPrev i) = cyclicNext (Fin.rev i) := by
  have h := rev_cyclicNext (Fin.rev i); rw [Fin.rev_rev] at h
  simpa only [Fin.rev_rev] using (congr_arg Fin.rev h).symm
/-- `revPerm n` maps `cyclicPrev i` to `cyclicNext (revPerm n i)`. -/
theorem revPerm_cyclicPrev {n : ℕ} (i : Fin n) :
    revPerm n (cyclicPrev i) = cyclicNext (revPerm n i) := rev_cyclicPrev i
/-- `revPerm n` maps `cyclicNext i` to `cyclicPrev (revPerm n i)`. -/
theorem revPerm_cyclicNext {n : ℕ} (i : Fin n) :
    revPerm n (cyclicNext i) = cyclicPrev (revPerm n i) := rev_cyclicNext i

/-- Angle-index permutation `i ↦ cyclicPrev (Fin.rev i)` induced by reversing the cyclic order of
normals on `Fin n`. -/
def revAnglePerm (n : ℕ) : Equiv.Perm (Fin n) := (revPerm n).trans (finRotate n).symm
/-- Definitional unfolding of `revAnglePerm`. -/
theorem revAnglePerm_def (n : ℕ) : revAnglePerm n = (revPerm n).trans (finRotate n).symm := by rfl
@[simp, grind =] theorem revAnglePerm_apply {n : ℕ} (i : Fin n) :
    revAnglePerm n i = cyclicPrev (Fin.rev i) := by
  rw [revAnglePerm_def, Equiv.trans_apply, revPerm_apply, ← cyclicPrev_def]
/-- `revAnglePerm n` is an involution on `Fin n`. -/
theorem revAnglePerm_involutive (n : ℕ) : Function.Involutive (revAnglePerm n) := fun i ↦ by simp
@[simp, grind =] theorem revAnglePerm_symm (n : ℕ) : (revAnglePerm n).symm = revAnglePerm n :=
  Equiv.ext fun i ↦ (revAnglePerm n).symm_apply_eq.mpr (revAnglePerm_involutive n i).symm

/-- Reversing support coordinates via `Fin.rev` and normal angles via `revAnglePerm n` preserves
formal edge lengths up to index reversal `Fin.rev`. -/
theorem formalEdgeLength_comp_revAnglePerm {n : ℕ} (φ h : Fin n → ℝ) (i : Fin n) :
    formalEdgeLength (φ ∘ revAnglePerm n) (Fin.rev i) (h ∘ Fin.rev) =
      formalEdgeLength φ i h := by
  rw [formalEdgeLength_def, formalEdgeLength_def]
  simp only [Function.comp_apply, revAnglePerm_apply, rev_cyclicPrev, rev_cyclicNext, Fin.rev_rev,
    cyclicPrev_cyclicNext]; ring

/-- `mixedCoarea` is invariant under reversing support vectors via `Fin.rev` and angles via
`revAnglePerm n`. -/
theorem mixedCoarea_comp_revAnglePerm {n : ℕ} (φ h k : Fin n → ℝ) :
    mixedCoarea (φ ∘ revAnglePerm n) (h ∘ Fin.rev) (k ∘ Fin.rev) = mixedCoarea φ h k := by
  rw [mixedCoarea_apply, mixedCoarea_apply]; congr 1; rw [← Equiv.sum_comp (revPerm n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change h (Fin.rev (Fin.rev i)) *
      formalEdgeLength (φ ∘ revAnglePerm n) (Fin.rev i) (k ∘ Fin.rev) =
    h i * formalEdgeLength φ i k
  rw [Fin.rev_rev, formalEdgeLength_comp_revAnglePerm]

/-- `coarea` is invariant under reversing support coordinates via `Fin.rev` and angles via
`revAnglePerm n`. -/
theorem coarea_comp_revAnglePerm {n : ℕ} (φ h : Fin n → ℝ) :
    coarea (φ ∘ revAnglePerm n) (h ∘ Fin.rev) = coarea φ h := by
  rw [coarea_def, coarea_def, mixedCoarea_comp_revAnglePerm]

/-- Linear isometric equivalence `CoareaSpace φ hφ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ revAnglePerm n) _`
induced by order reversal `h ↦ h ∘ Fin.rev`. -/
def CoareaSpace.revIsometry {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    CoareaSpace φ hφ ≃ₗᵢ[ℝ] CoareaSpace (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) where
  toFun x := CoareaSpace.ofVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))
    (CoareaSpace.toVec φ hφ x ∘ Fin.rev)
  invFun y := CoareaSpace.ofVec φ hφ
    (CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) y ∘ Fin.rev)
  map_add' x y := by ext i; simp [Pi.add_apply]
  map_smul' c x := by ext i; simp [Pi.smul_apply]
  left_inv x := by ext i; simp only [CoareaSpace.toVec_ofVec, Function.comp_apply, Fin.rev_rev]
  right_inv y := by ext i; simp only [CoareaSpace.toVec_ofVec, Function.comp_apply, Fin.rev_rev]
  norm_map' x := by
    change ‖CoareaSpace.ofVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))
      (CoareaSpace.toVec φ hφ x ∘ Fin.rev)‖ = ‖x‖
    rw [norm_coareaSpace_eq, norm_coareaSpace_eq, CoareaSpace.toVec_ofVec, coarea_comp_revAnglePerm]

/-- Definitional forward evaluation of `CoareaSpace.revIsometry`. -/
theorem CoareaSpace.revIsometry_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (x : CoareaSpace φ hφ) :
    CoareaSpace.revIsometry φ hφ x =
      CoareaSpace.ofVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))
        (CoareaSpace.toVec φ hφ x ∘ Fin.rev) := by rfl
/-- Definitional inverse evaluation of `CoareaSpace.revIsometry`. -/
theorem CoareaSpace.revIsometry_symm_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))) :
    (CoareaSpace.revIsometry φ hφ).symm y =
      CoareaSpace.ofVec φ hφ
        (CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) y ∘
          Fin.rev) := by rfl
@[simp, grind =] theorem CoareaSpace.toVec_revIsometry {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (x : CoareaSpace φ hφ) :
    CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))
        (CoareaSpace.revIsometry φ hφ x) =
      CoareaSpace.toVec φ hφ x ∘ Fin.rev := by
  rw [CoareaSpace.revIsometry_def, CoareaSpace.toVec_ofVec]
/-- Coordinatewise forward evaluation of `CoareaSpace.revIsometry`. -/
theorem CoareaSpace.toVec_revIsometry_apply {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (x : CoareaSpace φ hφ) (i : Fin n) :
    CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k))
        (CoareaSpace.revIsometry φ hφ x) i =
      CoareaSpace.toVec φ hφ x (Fin.rev i) := by
  rw [CoareaSpace.toVec_revIsometry, Function.comp_apply]
@[simp, grind =] theorem CoareaSpace.toVec_revIsometry_symm {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))) :
    CoareaSpace.toVec φ hφ ((CoareaSpace.revIsometry φ hφ).symm y) =
      CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) y ∘ Fin.rev := by
  rw [CoareaSpace.revIsometry_symm_def, CoareaSpace.toVec_ofVec]
/-- Coordinatewise inverse evaluation of `CoareaSpace.revIsometry`. -/
theorem CoareaSpace.toVec_revIsometry_symm_apply {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (y : CoareaSpace (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))) (i : Fin n) :
    CoareaSpace.toVec φ hφ ((CoareaSpace.revIsometry φ hφ).symm y) i =
      CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k)) y (Fin.rev i) := by
  rw [CoareaSpace.toVec_revIsometry_symm, Function.comp_apply]
@[simp, grind =] theorem CoareaSpace.revIsometry_orthoschemeInwardNormal {n : ℕ}
    (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    CoareaSpace.revIsometry φ hφ (orthoschemeInwardNormal φ hφ i) =
      orthoschemeInwardNormal (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k))
        (Fin.rev i) := by
  ext j; simp only [CoareaSpace.toVec_revIsometry, Function.comp_apply,
    toVec_orthoschemeInwardNormal, Pi.single_apply, Fin.rev_eq_iff]

private lemma formalEdgeLength_toVec_revIsometry_symm {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i)
    (y : Metric.sphere (0 : CoareaSpace (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i))) 1)
    (i : Fin n) :
    formalEdgeLength φ i
        (CoareaSpace.toVec φ hφ (((CoareaSpace.revIsometry φ hφ).sphereEquiv 1).symm y)) =
      formalEdgeLength (φ ∘ revAnglePerm n) (Fin.rev i)
        (CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k)) y) := by
  simp only [LinearIsometryEquiv.sphereEquiv_symm, LinearIsometryEquiv.coe_sphereEquiv_apply,
    CoareaSpace.toVec_revIsometry_symm]
  have hcomp : CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k)) y =
      (CoareaSpace.toVec (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k)) y ∘ Fin.rev) ∘
        Fin.rev := by ext k; simp only [Function.comp_apply, Fin.rev_rev]
  conv_rhs => rw [hcomp, formalEdgeLength_comp_revAnglePerm]

/-- `CoareaSpace.revIsometry` maps `openOrthoscheme φ hφ` onto
`openOrthoscheme (φ ∘ revAnglePerm n) _`. -/
theorem image_sphereEquiv_revIsometry_openOrthoscheme {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.revIsometry φ hφ).sphereEquiv 1 '' openOrthoscheme φ hφ =
      openOrthoscheme (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) := by
  ext y; rw [mem_equiv_image_iff, mem_openOrthoscheme_iff, mem_openOrthoscheme_iff]
  simp only [mem_openSupportCone_iff, formalEdgeLength_toVec_revIsometry_symm]
  exact ⟨fun hy i ↦ by simpa using hy (Fin.rev i), fun hy i ↦ hy (Fin.rev i)⟩
/-- `CoareaSpace.revIsometry` maps `closedOrthoscheme φ hφ` onto
`closedOrthoscheme (φ ∘ revAnglePerm n) _`. -/
theorem image_sphereEquiv_revIsometry_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.revIsometry φ hφ).sphereEquiv 1 '' closedOrthoscheme φ hφ =
      closedOrthoscheme (φ ∘ revAnglePerm n) (fun i ↦ hφ (revAnglePerm n i)) := by
  ext y; rw [mem_equiv_image_iff, mem_closedOrthoscheme_iff, mem_closedOrthoscheme_iff]
  simp only [mem_closedSupportCone_iff, formalEdgeLength_toVec_revIsometry_symm]
  exact ⟨fun hy i ↦ by simpa using hy (Fin.rev i), fun hy i ↦ hy (Fin.rev i)⟩
/-- `CoareaSpace.revIsometry` maps `orthoschemeFacet φ hφ i` onto
`orthoschemeFacet (φ ∘ revAnglePerm n) _ (Fin.rev i)`. -/
theorem image_sphereEquiv_revIsometry_orthoschemeFacet {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i : Fin n) :
    (CoareaSpace.revIsometry φ hφ).sphereEquiv 1 '' orthoschemeFacet φ hφ i =
      orthoschemeFacet (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k)) (Fin.rev i) := by
  ext y; rw [mem_equiv_image_iff, mem_orthoschemeFacet_iff, mem_orthoschemeFacet_iff,
    ← mem_equiv_image_iff, image_sphereEquiv_revIsometry_closedOrthoscheme,
    formalEdgeLength_toVec_revIsometry_symm]
/-- Order-reversal invariance of `orthoschemeDihedralAngle`. -/
theorem orthoschemeDihedralAngle_comp_revAnglePerm {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) :
    orthoschemeDihedralAngle (φ ∘ revAnglePerm n) (fun k ↦ hφ (revAnglePerm n k))
        (Fin.rev i) (Fin.rev j) =
      orthoschemeDihedralAngle φ hφ i j := by
  rw [orthoschemeDihedralAngle_def, orthoschemeDihedralAngle_def]; congr 1
  rw [← CoareaSpace.revIsometry_orthoschemeInwardNormal,
    ← CoareaSpace.revIsometry_orthoschemeInwardNormal]
  exact (CoareaSpace.revIsometry φ hφ).toLinearIsometry.angle_map _ _
end OrderReversal
end
end Papers.arxiv_1111_3511
