module

public import Papers.arxiv_1111_3511.TConvexPolygon
public import Papers.arxiv_1111_3511.PolyhedralCone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Support-Cone Geometry Bridge for `t`-Convex Polygons

Formalization of Sections 2–4 of François Fillastre,
*Polygons of the Lorentzian plane and spherical simplexes* (`arXiv:1111.3511v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Section 2 induced metric on $\mathbb{H}$**: `hasDerivAt_rapidityVec`,
   `intervalIntegral_speed_rapidityVec`, `lorentzAngle_eq_intervalIntegral_unitNormalize`.
2. **Section 3 subgroups, sub-period, Example 3.2**: `image_subgroup_tConvexPolygon`,
   `tConvexPolygon_eq_subperiod`, `elemTConvexPolygon_inter_elemTConvexPolygon`, `exampleP2`.
3. **Section 4 support-cone bridge**: `fundamentalNormals`, `polygonVertex`,
   `tConvexPolygon_inter_orthLine_eq_segment`, `mem_closedSupportCone_iff_forall_inter_nonempty`,
   `mem_openSupportCone_iff_forall_inter_nontrivial`, `supportNumber_eq_sInf_neg_lorentzInner`,
   support-vector uniqueness, basepoint / cyclic-shift invariance.

## Source correspondence (`polymink3b.tex`, `arXiv:1111.3511v2`)
* Section 2 (275–276), Section 3 (`\label{ex}`, 343–391), Section 4 (444–482).
-/

public section

open scoped BigOperators Matrix Pointwise Topology

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 1. Section 2 induced metric arc length on `unitHyperbola` -/

section HyperbolaArcLength

/-- The tangent vector of `rapidityVec` at `θ` is `rightTangent (rapidityVec θ)`. -/
theorem hasDerivAt_rapidityVec (θ : ℝ) :
    HasDerivAt rapidityVec (rightTangent (rapidityVec θ)) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [rapidityVec_zero_apply, rightTangent_rapidityVec] using Real.hasDerivAt_sinh θ
  · simpa [rapidityVec_one_apply, rightTangent_rapidityVec] using Real.hasDerivAt_cosh θ

/-- The induced Lorentzian arc-length integral of `rapidityVec` from `α` to `β` equals `β - α`. -/
theorem intervalIntegral_speed_rapidityVec (α β : ℝ) :
    (∫ θ in α..β, Real.sqrt
      (lorentzInner (rightTangent (rapidityVec θ)) (rightTangent (rapidityVec θ)))) = β - α := by
  simp_rw [show ∀ θ, Real.sqrt (lorentzInner (rightTangent (rapidityVec θ))
      (rightTangent (rapidityVec θ))) = 1 from fun θ ↦ by
    rw [lorentzInner_rightTangent_self (rapidityVec_mem_unitHyperbola θ), Real.sqrt_one],
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- For `α ≤ β`, `lorentzAngle (rapidityVec α) (rapidityVec β)` equals the arc-length integral of
`rapidityVec` from `α` to `β`. -/
theorem lorentzAngle_rapidityVec_eq_intervalIntegral {α β : ℝ} (hαβ : α ≤ β) :
    lorentzAngle (rapidityVec α) (rapidityVec β) =
      ∫ θ in α..β, Real.sqrt
        (lorentzInner (rightTangent (rapidityVec θ)) (rightTangent (rapidityVec θ))) := by
  rw [intervalIntegral_speed_rapidityVec α β, lorentzAngle_rapidityVec,
    abs_of_nonpos (sub_nonpos.mpr hαβ), neg_sub]

/-- For any `x, y ∈ futureCone`, `lorentzAngle x y` equals the absolute induced metric arc-length
integral along `unitHyperbola` between `unitNormalize x` and `unitNormalize y`. -/
theorem lorentzAngle_eq_intervalIntegral_unitNormalize {x y : Fin 2 → ℝ}
    (hx : x ∈ futureCone) (hy : y ∈ futureCone) :
    let α := rapidityEquiv.symm ⟨unitNormalize x, unitNormalize_mem_unitHyperbola hx⟩
    let β := rapidityEquiv.symm ⟨unitNormalize y, unitNormalize_mem_unitHyperbola hy⟩
    lorentzAngle x y = |∫ θ in α..β, Real.sqrt
      (lorentzInner (rightTangent (rapidityVec θ)) (rightTangent (rapidityVec θ)))| := by
  dsimp only
  have h (p : unitHyperbola) : (p : Fin 2 → ℝ) = rapidityVec (rapidityEquiv.symm p) :=
    (congrArg Subtype.val (rapidityEquiv.right_inv p)).symm.trans (coe_rapidityEquiv _)
  have hx' := h ⟨unitNormalize x, unitNormalize_mem_unitHyperbola hx⟩
  have hy' := h ⟨unitNormalize y, unitNormalize_mem_unitHyperbola hy⟩
  dsimp only at hx' hy'
  rw [← lorentzAngle_unitNormalize hx hy, intervalIntegral_speed_rapidityVec]
  conv_lhs => rw [hx', hy', lorentzAngle_rapidityVec]
  exact abs_sub_comm _ _

end HyperbolaArcLength

/-! ### 2. Section 3 subgroup invariance, sub-period remark, and Example 3.2 -/

section SubgroupsAndExample

/-- Every subgroup `H ≤ hypTransGroup t` preserves `tConvexPolygon t η h` globally. -/
theorem image_subgroup_tConvexPolygon {t : ℝ} {n : ℕ} (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ)
    {H : Subgroup (GL (Fin 2) ℝ)} (hH : H ≤ hypTransGroup t) {g : GL (Fin 2) ℝ} (hg : g ∈ H) :
    (g • ·) '' tConvexPolygon t η h = tConvexPolygon t η h :=
  image_hypTransGroup_tConvexPolygon η h (hH hg)

/-- Expanded `m * n` unit normals `H_{j t}(η_i)` viewing a `t`-convex polygon as an
`(m * t)`-convex polygon (`polymink3b.tex`, lines 389–391). -/
def subperiodNormals (t : ℝ) {m n : ℕ} (η : Fin n → (Fin 2 → ℝ)) : Fin (m * n) → (Fin 2 → ℝ) :=
  fun idx ↦ (hypTransMatrix (((finProdFinEquiv.symm idx).1 : ℝ) * t)).mulVec
    (η (finProdFinEquiv.symm idx).2)

/-- Definitional unfolding of `subperiodNormals`. -/
theorem subperiodNormals_def (t : ℝ) {m n : ℕ} (η : Fin n → (Fin 2 → ℝ)) (idx : Fin (m * n)) :
    subperiodNormals t η idx = (hypTransMatrix
      (((finProdFinEquiv.symm idx).1 : ℝ) * t)).mulVec (η (finProdFinEquiv.symm idx).2) := by rfl

/-- Expanded `m * n` weights repeating `h` over `m` fundamental periods. -/
def subperiodWeights {m n : ℕ} (h : Fin n → ℝ) : Fin (m * n) → ℝ :=
  fun idx ↦ h (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `subperiodWeights`. -/
theorem subperiodWeights_def {m n : ℕ} (h : Fin n → ℝ) (idx : Fin (m * n)) :
    subperiodWeights (m := m) h idx = h (finProdFinEquiv.symm idx).2 := by rfl

/-- Every normal in `subperiodNormals t η` belongs to `unitHyperbola` when `η` does. -/
theorem subperiodNormals_mem_unitHyperbola (t : ℝ) {m n : ℕ} {η : Fin n → (Fin 2 → ℝ)}
    (hη : ∀ i, η i ∈ unitHyperbola) (idx : Fin (m * n)) :
    subperiodNormals t η idx ∈ unitHyperbola := mem_unitHyperbola_hypTransMatrix (hη _)

/-- Every weight in `subperiodWeights h` is strictly positive when `h` is. -/
theorem subperiodWeights_pos {m n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 < h i)
    (idx : Fin (m * n)) : 0 < subperiodWeights (m := m) h idx := hh _

/-- Any `t`-convex polygon is also an `((m : ℝ) * t)`-convex polygon for every positive integer
`m : ℕ` (`polymink3b.tex`, lines 389–391). -/
theorem tConvexPolygon_eq_subperiod (t : ℝ) {m n : ℕ} (hm : 0 < m)
    (η : Fin n → (Fin 2 → ℝ)) (h : Fin n → ℝ) : tConvexPolygon t η h =
      tConvexPolygon ((m : ℝ) * t) (subperiodNormals t η) (subperiodWeights (m := m) h) := by
  ext x; simp only [mem_tConvexPolygon_iff, mem_elemTConvexPolygon_iff]; constructor
  · intro hx idx k; rw [subperiodNormals_def, subperiodWeights_def, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← hypTransMatrix_add, show k * ((m : ℝ) * t) +
        ((finProdFinEquiv.symm idx).1 : ℝ) * t = ((k * (m : ℤ) +
          ((finProdFinEquiv.symm idx).1 : ℤ) : ℤ) : ℝ) * t by push_cast; ring,
      ← Matrix.mulVec_smul]; exact hx _ _
  · intro hx i q; have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    let j : Fin m := ⟨(q % m).toNat, by have := Int.emod_lt_of_pos q hm_pos; omega⟩
    have hj : (j : ℤ) = q % m := Int.toNat_of_nonneg (Int.emod_nonneg q hm_pos.ne')
    have hidx := hx (finProdFinEquiv (j, i)) (q / m)
    rw [subperiodNormals_def, subperiodWeights_def, Equiv.symm_apply_apply] at hidx
    dsimp only at hidx
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hypTransMatrix_add] at hidx
    have hqr : (q : ℝ) = ((q / (m : ℤ) : ℤ) : ℝ) * m + j := by
      exact_mod_cast (by rw [hj, mul_comm]; exact (Int.mul_ediv_add_emod q m).symm :
        q = (q / (m : ℤ)) * m + j)
    rwa [show ((q / (m : ℤ) : ℤ) : ℝ) * (m * t) + j * t = q * t by rw [hqr]; ring,
      ← Matrix.mulVec_smul] at hidx

/-- Intersection of two elementary `t`-convex polygons equals a 2-normal `t`-convex polygon. -/
theorem elemTConvexPolygon_inter_elemTConvexPolygon (t : ℝ) (η₁ η₂ : Fin 2 → ℝ) (h₁ h₂ : ℝ) :
    elemTConvexPolygon t η₁ h₁ ∩ elemTConvexPolygon t η₂ h₂ =
      tConvexPolygon t ![η₁, η₂] ![h₁, h₂] := by ext x; simp [Fin.forall_fin_two]

/-- Perturbed inward unit normal `η₂ = rapidityVec (t₀ / 2)` for `exampleP2`. -/
def exampleP2Normal : Fin 2 → ℝ := rapidityVec (exampleT0 / 2)

/-- Definitional unfolding of `exampleP2Normal`. -/
theorem exampleP2Normal_def : exampleP2Normal = rapidityVec (exampleT0 / 2) := by rfl

/-- Perturbed support number `h₂ = 19 / 20` for `exampleP2`. -/
def exampleP2Weight : ℝ := 19 / 20

/-- Definitional unfolding of `exampleP2Weight`. -/
theorem exampleP2Weight_def : exampleP2Weight = 19 / 20 := by rfl

/-- Second elementary `t₀`-convex polygon `P₂` from Example 3.2 (`\label{ex}`, Figure `b`). -/
def exampleP2 : Set (Fin 2 → ℝ) := elemTConvexPolygon exampleT0 exampleP2Normal exampleP2Weight

/-- Definitional unfolding of `exampleP2`. -/
theorem exampleP2_def :
    exampleP2 = elemTConvexPolygon exampleT0 exampleP2Normal exampleP2Weight := by rfl

/-- Intersection `exampleP1 ∩ exampleP2` from Example 3.2 (`\label{ex}`, Figure `c`) equals the
2-normal `t₀`-convex polygon with normals `![ ![0, 1], exampleP2Normal ]` and weights
`![1, 19 / 20]`. -/
theorem exampleP1_inter_exampleP2_eq_tConvexPolygon : exampleP1 ∩ exampleP2 =
    tConvexPolygon exampleT0 ![ ![0, 1], exampleP2Normal ] ![1, exampleP2Weight] := by
  rw [exampleP1_def, exampleP2_def, elemTConvexPolygon_inter_elemTConvexPolygon]

/-- The support vector `![1, 19 / 20]` of `exampleP1 ∩ exampleP2` lies in the open support cone
`openSupportCone ![exampleT0 / 2, exampleT0 / 2]`, so both edges have strictly positive length. -/
theorem exampleP1_inter_exampleP2_mem_openSupportCone :
    ![1, exampleP2Weight] ∈ openSupportCone ![exampleT0 / 2, exampleT0 / 2] := by
  have hc0 : Real.cosh exampleT0 = Real.sqrt 2 := by rw [exampleT0_def, Real.cosh_arsinh]; norm_num
  have hsq : Real.cosh (exampleT0 / 2) ^ 2 = (Real.sqrt 2 + 1) / 2 := by
    have ha := Real.cosh_add (exampleT0 / 2) (exampleT0 / 2)
    rw [show exampleT0 / 2 + exampleT0 / 2 = exampleT0 by ring, hc0] at ha
    linarith [Real.cosh_sq_sub_sinh_sq (exampleT0 / 2)]
  have hsqrt : (439 : ℝ) / 361 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc_gt : (20 : ℝ) / 19 < Real.cosh (exampleT0 / 2) := by
    nlinarith [Real.cosh_pos (exampleT0 / 2)]
  have hs := Real.sinh_pos_iff.mpr (half_pos exampleT0_pos)
  have hc_one := Real.one_lt_cosh.mpr (half_pos exampleT0_pos).ne'
  rw [mem_openSupportCone_iff]; intro i; rw [formalEdgeLength_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cyclicPrev_fin_two_zero,
    cyclicNext_fin_two_zero, cyclicPrev_fin_two_one, cyclicNext_fin_two_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, exampleP2Weight_def] <;>
    exact add_pos (div_pos (by linarith) hs) (div_pos (by linarith) hs)

/-- `exampleP1` and `exampleP2` are distinct elementary `t₀`-convex polygons. -/
theorem exampleP1_ne_exampleP2 : exampleP1 ≠ exampleP2 := by
  intro heq
  have hmem2 : ![0, (19 : ℝ) / 20] ∈ exampleP2 := by
    rw [exampleP2_def, mem_elemTConvexPolygon_iff]; intro k
    rw [exampleP2Normal_def, Matrix.mulVec_smul, hypTransMatrix_mulVec_rapidityVec,
      mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (rapidityVec_mem_unitHyperbola _)
        (by rw [exampleP2Weight_def]; norm_num), lorentzInner_apply, rapidityVec_zero_apply,
      rapidityVec_one_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub, neg_le_neg_iff]
    rw [exampleP2Weight_def]; nlinarith [Real.one_le_cosh (exampleT0 / 2 + (k : ℝ) * exampleT0)]
  have h0 := mem_elemTConvexPolygon_iff.mp (by rw [← heq, exampleP1_def] at hmem2; exact hmem2) 0
  rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec, one_smul,
    mem_inwardHalfPlane_iff, lorentzInner_apply] at h0; norm_num at h0

end SubgroupsAndExample

/-! ### 3. Section 4 geometric bridge to support cones -/

section SupportConeBridge

/-- Fundamental unit normals `η_i = H_{∑_{j < i} φ_j} η` ordered along `unitHyperbola`
(`polymink3b.tex`, Section 4). -/
def fundamentalNormals {n : ℕ} (η : Fin 2 → ℝ) (φ : Fin n → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  (hypTransMatrix (∑ j : Fin n with j < i, φ j)).mulVec η

/-- Definitional unfolding of `fundamentalNormals`. -/
theorem fundamentalNormals_def {n : ℕ} (η : Fin 2 → ℝ) (φ : Fin n → ℝ) (i : Fin n) :
    fundamentalNormals η φ i =
      (hypTransMatrix (∑ j : Fin n with j < i, φ j)).mulVec η := by rfl

/-- At `i = 0`, `fundamentalNormals η φ 0` equals the starting normal `η`. -/
@[simp] theorem fundamentalNormals_zero {n : ℕ} [NeZero n] (η : Fin 2 → ℝ) (φ : Fin n → ℝ) :
    fundamentalNormals η φ 0 = η := by
  rw [fundamentalNormals_def, Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.not_lt_zero j,
    Finset.sum_empty, hypTransMatrix_zero, Matrix.one_mulVec]

/-- On `rapidityVec θ`, `fundamentalNormals` shifts the rapidity by `∑ j < i, φ j`. -/
theorem fundamentalNormals_rapidityVec {n : ℕ} (θ : ℝ) (φ : Fin n → ℝ) (i : Fin n) :
    fundamentalNormals (rapidityVec θ) φ i = rapidityVec (θ + ∑ j : Fin n with j < i, φ j) := by
  rw [fundamentalNormals_def, hypTransMatrix_mulVec_rapidityVec]

/-- Every `fundamentalNormals η φ i` belongs to `unitHyperbola` when `η ∈ unitHyperbola`. -/
theorem fundamentalNormals_mem_unitHyperbola {n : ℕ} {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    (φ : Fin n → ℝ) (i : Fin n) : fundamentalNormals η φ i ∈ unitHyperbola :=
  mem_unitHyperbola_hypTransMatrix hη

private lemma sum_lt_succ_of_lt {n : ℕ} (φ : Fin n → ℝ) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (∑ j : Fin n with j < ⟨(i : ℕ) + 1, hi⟩, φ j) = (∑ j : Fin n with j < i, φ j) + φ i := by
  rw [add_comm _ (φ i), ← Finset.sum_insert (by simp)]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]; omega

private lemma sum_lt_last_add {n : ℕ} (φ : Fin n → ℝ) {i : Fin n} (hi : (i : ℕ) + 1 = n) :
    (∑ j : Fin n with j < i, φ j) + φ i = ∑ j : Fin n, φ j := by
  rw [add_comm _ (φ i), ← Finset.sum_insert (by simp)]; congr 1; ext j; have := j.isLt
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
    Fin.lt_def, Fin.ext_iff]; omega

/-- When `(i : ℕ) + 1 < n`, `cyclicNext i` equals `⟨i + 1, hi⟩`. -/
theorem cyclicNext_eq_succ_of_lt {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    cyclicNext i = ⟨(i : ℕ) + 1, hi⟩ := by
  rcases n with _ | m; · exact i.elim0
  rw [cyclicNext_def, Fin.ext_iff, coe_finRotate]; split_ifs with h <;> [subst h; rfl]; simp at hi

/-- When `(i : ℕ) + 1 = n`, `cyclicNext i` wraps around to `0`. -/
theorem cyclicNext_eq_zero_of_eq {n : ℕ} [NeZero n] {i : Fin n} (hi : (i : ℕ) + 1 = n) :
    cyclicNext i = 0 := by
  rcases n with _ | m; · exact absurd rfl (NeZero.ne 0)
  rw [cyclicNext_def, Fin.ext_iff, coe_finRotate]
  split_ifs with h <;> [rfl; exact absurd (Fin.ext (by change (i : ℕ) = m; omega)) h]

private lemma fundamentalNormals_ne_of_lt {n : ℕ} {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {i j : Fin n} (hlt : i < j) :
    fundamentalNormals η φ i ≠ fundamentalNormals η φ j := by
  intro hij; obtain ⟨θ, rfl⟩ := exists_rapidityVec_of_mem_unitHyperbola hη
  have h0 := Real.sinh_injective (by
    simpa [fundamentalNormals_rapidityVec] using congrArg (fun v : Fin 2 → ℝ ↦ v 0) hij)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.ne, hk.trans hlt⟩ : (Finset.univ.filter fun k : Fin n ↦ k < i) ⊆
      (Finset.univ.filter fun k : Fin n ↦ k < j).erase i) fun k _ _ ↦ (hφ k).le
  have h2 := Finset.add_sum_erase (Finset.univ.filter fun k : Fin n ↦ k < j) φ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  linarith [hφ i]

/-- When all `φ i > 0` and `η ∈ unitHyperbola`, `fundamentalNormals η φ` is injective. -/
theorem fundamentalNormals_injective {n : ℕ} {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) : Function.Injective (fundamentalNormals η φ) :=
  fun _ _ hij ↦ (lt_trichotomy _ _).elim
    (fun h ↦ absurd hij (fundamentalNormals_ne_of_lt hη hφ h))
    fun h ↦ h.elim id fun h' ↦ absurd hij.symm (fundamentalNormals_ne_of_lt hη hφ h')

/-- Orthogonal-line membership `-⟪x, η⟫_L = h` for `η ∈ unitHyperbola` and `0 < h`. -/
theorem mem_orthLine_smul_iff_of_mem_unitHyperbola {η x : Fin 2 → ℝ} {h : ℝ}
    (hη : η ∈ unitHyperbola) (hh : 0 < h) : x ∈ orthLine (h • η) ↔ -lorentzInner x η = h := by
  rw [mem_orthLine_iff, lorentzInner_smul_right, lorentzInner_smul_left,
    lorentzInner_smul_right, (mem_unitHyperbola_iff.mp hη).1]
  exact ⟨fun e ↦ by nlinarith, fun e ↦ by rw [← e]; ring⟩

/-- Expression of `leftEdgeVertex` in the `(η, rightTangent η)` frame via `leftSignedDist`. -/
theorem leftEdgeVertex_eq_signedDist {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    (φ_prev h₀ h₁ : ℝ) : leftEdgeVertex η φ_prev h₀ h₁ =
      h₁ • η + (-leftSignedDist η φ_prev h₀ h₁) • rightTangent η := by
  rw [leftEdgeVertex_def, leftSignedDist_eq hη, neg_smul, sub_eq_add_neg]

/-- Expression of `edgeVertex` in the `(η, rightTangent η)` frame via `rightSignedDist`. -/
theorem edgeVertex_eq_signedDist {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) (φ h₁ h₂ : ℝ) :
    edgeVertex η φ h₁ h₂ = h₁ • η + rightSignedDist η φ h₁ h₂ • rightTangent η := by
  rw [edgeVertex_def, rightSignedDist_eq hη]

/-- Nonnegative formal edge length implies `-leftSignedDist ≤ rightSignedDist`. -/
theorem signedDist_neg_le {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ_prev φ h₀ h₁ h₂ : ℝ}
    (hlen : 0 ≤ (h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev +
      (h₁ * Real.cosh φ - h₂) / Real.sinh φ) :
    -leftSignedDist η φ_prev h₀ h₁ ≤ rightSignedDist η φ h₁ h₂ := by
  rw [leftSignedDist_eq hη, rightSignedDist_eq hη]; linarith

/-- Global `(k, i)`-indexed vertex `p_{i, i+1}` translated by `H_{k t}`. -/
def polygonVertex {n : ℕ} (t : ℝ) (η : Fin 2 → ℝ) (φ h : Fin n → ℝ) (k : ℤ) (i : Fin n) :
    Fin 2 → ℝ :=
  (hypTransMatrix ((k : ℝ) * t)).mulVec
    (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)))

/-- Definitional unfolding of `polygonVertex`. -/
theorem polygonVertex_def {n : ℕ} (t : ℝ) (η : Fin 2 → ℝ) (φ h : Fin n → ℝ) (k : ℤ)
    (i : Fin n) : polygonVertex t η φ h k i = (hypTransMatrix ((k : ℝ) * t)).mulVec
      (edgeVertex (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))) := by rfl

private lemma hypTransMatrix_mulVec_fundamentalNormals_next {n : ℕ} [NeZero n] {t : ℝ}
    (η : Fin 2 → ℝ) {φ : Fin n → ℝ} (hsum : ∑ i, φ i = t) (i : Fin n) :
    (hypTransMatrix (φ i)).mulVec (fundamentalNormals η φ i) =
      if (i : ℕ) + 1 < n then fundamentalNormals η φ (cyclicNext i)
      else (hypTransMatrix t).mulVec (fundamentalNormals η φ 0) := by
  split_ifs with hlt
  · rw [cyclicNext_eq_succ_of_lt hlt, fundamentalNormals_def, fundamentalNormals_def,
      Matrix.mulVec_mulVec, ← hypTransMatrix_add, sum_lt_succ_of_lt φ hlt, add_comm]
  · rw [fundamentalNormals_zero, fundamentalNormals_def, Matrix.mulVec_mulVec,
      ← hypTransMatrix_add, add_comm,
      sum_lt_last_add φ (Nat.le_antisymm i.isLt (Nat.not_lt.mp hlt)), hsum]

private lemma hypTransMatrix_mulVec_fundamentalNormals_prev {n : ℕ} [NeZero n] {t : ℝ}
    (η : Fin 2 → ℝ) {φ : Fin n → ℝ} (hsum : ∑ i, φ i = t) (i : Fin n) :
    (hypTransMatrix (-φ (cyclicPrev i))).mulVec (fundamentalNormals η φ i) =
      if i = 0 then (hypTransMatrix (-t)).mulVec (fundamentalNormals η φ (cyclicPrev 0))
      else fundamentalNormals η φ (cyclicPrev i) := by
  have hnext := hypTransMatrix_mulVec_fundamentalNormals_next η hsum (cyclicPrev i)
  rw [cyclicNext_cyclicPrev] at hnext; split_ifs at hnext with hlt
  · rw [ite_eq_right_iff.mpr fun hi0 ↦ by
      subst hi0; have hne := cyclicNext_eq_succ_of_lt hlt; rw [cyclicNext_cyclicPrev] at hne
      exact False.elim (Nat.succ_ne_zero _ (congrArg Fin.val hne).symm)]
    have hm := congrArg (hypTransMatrix (-φ (cyclicPrev i))).mulVec hnext
    rwa [mulVec_hypTransMatrix_neg_cancel, eq_comm] at hm
  · have hzero : i = 0 := by rw [← cyclicNext_cyclicPrev i,
      cyclicNext_eq_zero_of_eq (Nat.le_antisymm (cyclicPrev i).isLt (Nat.not_lt.mp hlt))]
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd hzero hne]; subst hzero
    rw [fundamentalNormals_zero] at hnext
    have hm := congrArg (hypTransMatrix (-φ (cyclicPrev 0))).mulVec hnext
    rw [mulVec_hypTransMatrix_neg_cancel] at hm
    rw [hm, fundamentalNormals_zero, Matrix.mulVec_mulVec, ← hypTransMatrix_add,
      Matrix.mulVec_mulVec, ← hypTransMatrix_add]; congr 2; ring

private lemma hypTransMatrix_edgeVertex (s : ℝ) (η : Fin 2 → ℝ) (φ h₁ h₂ : ℝ) :
    (hypTransMatrix s).mulVec (edgeVertex η φ h₁ h₂) =
      edgeVertex ((hypTransMatrix s).mulVec η) φ h₁ h₂ := by
  rw [edgeVertex_def, edgeVertex_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hypTransMatrix_mulVec_rightTangent]

/-- Identification of the `k`-shifted left edge vertex at `i` with `polygonVertex` at
`cyclicPrev i`. -/
theorem leftVertex_eq_polygonVertex {n : ℕ} [NeZero n] {t : ℝ} (η : Fin 2 → ℝ)
    {φ : Fin n → ℝ} (hsum : ∑ i, φ i = t) (hφ : ∀ i, 0 < φ i) (h : Fin n → ℝ)
    (k : ℤ) (i : Fin n) :
    (hypTransMatrix ((k : ℝ) * t)).mulVec (leftEdgeVertex (fundamentalNormals η φ i)
        (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i)) =
      polygonVertex t η φ h (if i = 0 then k - 1 else k) (cyclicPrev i) := by
  rw [leftEdgeVertex_eq_edgeVertex _ (hφ (cyclicPrev i)),
    hypTransMatrix_mulVec_fundamentalNormals_prev η hsum i, polygonVertex_def]
  split_ifs with hi0
  · subst hi0; rw [← hypTransMatrix_edgeVertex (-t), Matrix.mulVec_mulVec, ← hypTransMatrix_add,
      cyclicNext_cyclicPrev]; congr 2; push_cast; ring
  · rw [cyclicNext_cyclicPrev]

private def seqIdx {n : ℕ} [NeZero n] (m : ℤ) : ℤ × Fin n :=
  ⟨m / (n : ℤ), ⟨(m % (n : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg m
    (Int.natCast_pos.mpr (NeZero.pos n)).ne')).mpr
      (Int.emod_lt_of_pos m (Int.natCast_pos.mpr (NeZero.pos n)))⟩⟩

private lemma seqIdx_eq_iff {n : ℕ} [NeZero n] (m k : ℤ) (i : Fin n) :
    seqIdx (n := n) m = (k, i) ↔ m = k * (n : ℤ) + (i : ℤ) := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  have hsp : (seqIdx (n := n) m).1 * n + (seqIdx (n := n) m).2 = m := by
    dsimp [seqIdx]; rw [Int.toNat_of_nonneg (Int.emod_nonneg m hn.ne'), mul_comm,
      Int.mul_ediv_add_emod]
  refine ⟨fun h ↦ by rw [← hsp, h], fun hm ↦ Prod.ext ?_ (Fin.ext ?_)⟩ <;>
    dsimp [seqIdx] <;> rw [hm, mul_comm k n]
  · rw [Int.mul_add_ediv_left _ _ hn.ne',
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), add_zero]
  · rw [Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]

private lemma seqIdx_add_one {n : ℕ} [NeZero n] (m : ℤ) : seqIdx (n := n) (m + 1) =
    if ((seqIdx (n := n) m).2 : ℕ) + 1 < n then
      ((seqIdx (n := n) m).1, cyclicNext (seqIdx (n := n) m).2)
    else ((seqIdx (n := n) m).1 + 1, 0) := by
  have hs := (seqIdx_eq_iff (n := n) m (seqIdx (n := n) m).1 (seqIdx (n := n) m).2).mp rfl
  split_ifs with hlt
  · rw [seqIdx_eq_iff, cyclicNext_eq_succ_of_lt hlt]
    change m + 1 = (seqIdx (n := n) m).1 * (n : ℤ) + (((seqIdx (n := n) m).2 : ℕ) + 1 : ℕ)
    push_cast; linarith
  · have hcast : ((seqIdx (n := n) m).2 : ℤ) + 1 = n := by
      exact_mod_cast Nat.le_antisymm (seqIdx (n := n) m).2.isLt (Nat.not_lt.mp hlt)
    rw [seqIdx_eq_iff]; change m + 1 = ((seqIdx (n := n) m).1 + 1) * (n : ℤ) + ((0 : ℕ) : ℤ)
    push_cast; linarith

private lemma seqIdx_add_one_snd {n : ℕ} [NeZero n] (m : ℤ) :
    (seqIdx (n := n) (m + 1)).2 = cyclicNext (seqIdx (n := n) m).2 := by
  rw [seqIdx_add_one]; split_ifs with h <;> [rfl; exact (cyclicNext_eq_zero_of_eq
    (Nat.le_antisymm (seqIdx (n := n) m).2.isLt (Nat.not_lt.mp h))).symm]

private lemma seqIdx_sub_one_snd {n : ℕ} [NeZero n] (m : ℤ) :
    (seqIdx (n := n) (m - 1)).2 = cyclicPrev (seqIdx (n := n) m).2 := by
  symm; rw [cyclicPrev_eq_iff_eq_cyclicNext, ← seqIdx_add_one_snd (m - 1), sub_add_cancel]

private def seqNormal {n : ℕ} [NeZero n] (t : ℝ) (η : Fin 2 → ℝ) (φ : Fin n → ℝ) (m : ℤ) :
    Fin 2 → ℝ :=
  (hypTransMatrix (((seqIdx (n := n) m).1 : ℝ) * t)).mulVec
    (fundamentalNormals η φ (seqIdx (n := n) m).2)

private lemma seqNormal_add_one {n : ℕ} [NeZero n] {t : ℝ} (η : Fin 2 → ℝ) {φ : Fin n → ℝ}
    (hsum : ∑ i, φ i = t) (m : ℤ) : seqNormal t η φ (m + 1) =
      (hypTransMatrix (φ (seqIdx (n := n) m).2)).mulVec (seqNormal t η φ m) := by
  dsimp [seqNormal]; rw [seqIdx_add_one, Matrix.mulVec_mulVec, ← hypTransMatrix_add,
    add_comm (φ _), hypTransMatrix_add, ← Matrix.mulVec_mulVec,
    hypTransMatrix_mulVec_fundamentalNormals_next η hsum]
  split_ifs <;> [rfl; (rw [Matrix.mulVec_mulVec, ← hypTransMatrix_add]; push_cast; ring_nf)]

private lemma seqNormal_sub_one {n : ℕ} [NeZero n] {t : ℝ} (η : Fin 2 → ℝ) {φ : Fin n → ℝ}
    (hsum : ∑ i, φ i = t) (m : ℤ) : seqNormal t η φ (m - 1) =
      (hypTransMatrix (-φ (seqIdx (n := n) (m - 1)).2)).mulVec (seqNormal t η φ m) := by
  have h := seqNormal_add_one η hsum (m - 1); rw [sub_add_cancel] at h
  rw [h, mulVec_hypTransMatrix_neg_cancel]

private lemma nonneg_step_of_sinh_rel {a b d₀ d₁ d₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd01 : d₀ ≤ d₁) (hd1 : 0 ≤ d₁)
    (hr : Real.sinh (a + b) * d₁ ≤ Real.sinh a * d₂ + Real.sinh b * d₀) : d₁ ≤ d₂ := by
  have hsa := Real.sinh_pos_iff.mpr ha; have hsb := Real.sinh_pos_iff.mpr hb
  have hsab : Real.sinh a + Real.sinh b < Real.sinh (a + b) := by
    rw [Real.sinh_add]; nlinarith [Real.one_lt_cosh.mpr ha.ne', Real.one_lt_cosh.mpr hb.ne']
  have := mul_le_mul_of_nonneg_left hd01 hsb.le; have := mul_le_mul_of_nonneg_right hsab.le hd1
  exact le_of_mul_le_mul_left (by nlinarith : Real.sinh a * d₁ ≤ Real.sinh a * d₂) hsa

private lemma mem_tConvexPolygon_seqNormal_of_adjacent {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ)
    (hh : ∀ i, 0 < h i) {m₀ : ℤ} {x : Fin 2 → ℝ}
    (hx0 : x ∈ orthLine (h (seqIdx m₀).2 • seqNormal t η φ m₀))
    (hx_prev : x ∈ inwardHalfPlane (h (seqIdx (m₀ - 1)).2 • seqNormal t η φ (m₀ - 1)))
    (hx_next : x ∈ inwardHalfPlane (h (seqIdx (m₀ + 1)).2 • seqNormal t η φ (m₀ + 1))) :
    x ∈ tConvexPolygon t (fundamentalNormals η φ) h := by
  have hsn_hyp (m) : seqNormal t η φ m ∈ unitHyperbola :=
    mem_unitHyperbola_hypTransMatrix (fundamentalNormals_mem_unitHyperbola hη φ (seqIdx m).2)
  let d : ℤ → ℝ := fun m ↦ -lorentzInner x (seqNormal t η φ m) - h (seqIdx m).2
  have hd_mem (m) : 0 ≤ d m ↔ x ∈ inwardHalfPlane (h (seqIdx m).2 • seqNormal t η φ m) := by
    rw [mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola (hsn_hyp m) (hh _)]
    dsimp [d]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have hd0 : d m₀ = 0 := by
    have := (mem_orthLine_smul_iff_of_mem_unitHyperbola (hsn_hyp m₀) (hh _)).mp hx0
    dsimp [d]; linarith
  have hrel (m : ℤ) : Real.sinh (φ (seqIdx (m - 1)).2 + φ (seqIdx m).2) * d m ≤
      Real.sinh (φ (seqIdx (m - 1)).2) * d (m + 1) +
        Real.sinh (φ (seqIdx m).2) * d (m - 1) := by
    set a := φ (seqIdx (m - 1)).2; set b := φ (seqIdx m).2
    have hsa := Real.sinh_pos_iff.mpr (hφ (seqIdx (m - 1)).2)
    have hsb := Real.sinh_pos_iff.mpr (hφ (seqIdx m).2)
    have hvec : Real.sinh a • seqNormal t η φ (m + 1) + Real.sinh b • seqNormal t η φ (m - 1) =
        Real.sinh (a + b) • seqNormal t η φ m := by
      have hm0 := seqNormal_add_one η hsum (m - 1); rw [sub_add_cancel] at hm0
      rw [seqNormal_add_one η hsum m, hm0, Matrix.mulVec_mulVec, ← hypTransMatrix_add,
        add_comm b a]
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one, Real.sinh_add,
        Real.cosh_add]
      · linear_combination -(seqNormal t η φ (m - 1) 0 * Real.sinh b) * Real.cosh_sq_sub_sinh_sq a
      · linear_combination -(seqNormal t η φ (m - 1) 1 * Real.sinh b) * Real.cosh_sq_sub_sinh_sq a
    have hp := congrArg (fun v ↦ -lorentzInner x v) hvec
    rw [lorentzInner_def, map_add, ← lorentzInner_def, ← lorentzInner_def,
      lorentzInner_smul_right, lorentzInner_smul_right, lorentzInner_smul_right] at hp
    have hmul := mul_nonneg (mem_closedSupportCone_iff.mp hh_cone (seqIdx m).2)
      (mul_pos hsa hsb).le
    rw [formalEdgeLength_def, ← seqIdx_sub_one_snd m, ← seqIdx_add_one_snd m,
      div_add_div _ _ hsa.ne' hsb.ne', div_mul_cancel₀ _ (mul_ne_zero hsa.ne' hsb.ne'),
      show (h (seqIdx m).2 * Real.cosh a - h (seqIdx (m - 1)).2) * Real.sinh b +
        Real.sinh a * (h (seqIdx m).2 * Real.cosh b - h (seqIdx (m + 1)).2) =
        h (seqIdx m).2 * Real.sinh (a + b) - Real.sinh a * h (seqIdx (m + 1)).2 -
          Real.sinh b * h (seqIdx (m - 1)).2 by rw [Real.sinh_add]; ring] at hmul
    dsimp [d]; linarith
  have hfwd (j : ℕ) : 0 ≤ d (m₀ + j) ∧ d (m₀ + j) ≤ d (m₀ + (j + 1 : ℕ)) := by
    induction j with
    | zero => simpa using ⟨hd0.ge, hd0.symm ▸ (hd_mem _).mpr hx_next⟩
    | succ j ih => exact ⟨ih.1.trans ih.2, nonneg_step_of_sinh_rel (hφ _) (hφ _) ih.2
        (ih.1.trans ih.2) (by have hr := hrel (m₀ + (j + 1 : ℕ)); rwa [show m₀ +
          ((j + 1 : ℕ) : ℤ) - 1 = m₀ + j by omega, show m₀ + ((j + 1 : ℕ) : ℤ) + 1 =
            m₀ + (j + 2 : ℕ) by omega] at hr)⟩
  have hbwd (j : ℕ) : 0 ≤ d (m₀ - j) ∧ d (m₀ - j) ≤ d (m₀ - (j + 1 : ℕ)) := by
    induction j with
    | zero => simpa using ⟨hd0.ge, hd0.symm ▸ (hd_mem _).mpr hx_prev⟩
    | succ j ih => exact ⟨ih.1.trans ih.2, nonneg_step_of_sinh_rel (hφ _) (hφ _) ih.2
        (ih.1.trans ih.2) (by have hr := hrel (m₀ - (j + 1 : ℕ)); rwa [show m₀ -
          ((j + 1 : ℕ) : ℤ) + 1 = m₀ - j by omega, show m₀ - ((j + 1 : ℕ) : ℤ) - 1 =
            m₀ - (j + 2 : ℕ) by omega, add_comm (Real.sinh _ * d _), add_comm (φ _)] at hr)⟩
  rw [mem_tConvexPolygon_iff]; intro i; rw [mem_elemTConvexPolygon_iff]; intro k
  let m : ℤ := k * n + i
  have hmem : 0 ≤ d m := by
    rcases le_total m₀ m with hge | hle
    · lift m - m₀ to ℕ using sub_nonneg.mpr hge with j hj
      rw [show m = m₀ + j by linarith]; exact (hfwd j).1
    · lift m₀ - m to ℕ using sub_nonneg.mpr hle with j hj
      rw [show m = m₀ - j by linarith]; exact (hbwd j).1
  have hmem' := (hd_mem m).mp hmem; dsimp [seqNormal] at hmem'
  rw [(seqIdx_eq_iff m k i).mpr rfl] at hmem'; simpa [Matrix.mulVec_smul] using hmem'

/-- Parameterization of the segment between `leftEdgeVertex` and `edgeVertex` along
`rightTangent`. -/
theorem segment_eq_image_rightTangent {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ_prev φ h₀ h₁ h₂ : ℝ} (hlen : 0 ≤ (h₁ * Real.cosh φ_prev - h₀) / Real.sinh φ_prev +
      (h₁ * Real.cosh φ - h₂) / Real.sinh φ) :
    segment ℝ (leftEdgeVertex η φ_prev h₀ h₁) (edgeVertex η φ h₁ h₂) =
      (fun τ ↦ h₁ • η + τ • rightTangent η) ''
        Set.Icc (-leftSignedDist η φ_prev h₀ h₁) (rightSignedDist η φ h₁ h₂) := by
  set l := leftSignedDist η φ_prev h₀ h₁; set r := rightSignedDist η φ h₁ h₂
  have hle : -l ≤ r := signedDist_neg_le hη hlen
  rw [leftEdgeVertex_eq_signedDist hη, edgeVertex_eq_signedDist hη, segment_eq_image]
  ext x; simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨θ, _, h⟩ ↦ ⟨(1 - θ) * -l + θ * r, ⟨by nlinarith, by nlinarith⟩,
    by rw [← h]; module⟩, fun ⟨τ, ⟨hlo, hhi⟩, h⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← h, show τ = r by linarith, heq]; module⟩
  have hden : 0 < r - -l := sub_pos.mpr hlt
  refine ⟨(τ - -l) / (r - -l), ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le,
    div_le_one_of_le₀ (by linarith) hden.le⟩, ?_⟩
  rw [← h]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hden.ne']; ring

/-- Every boundary piece `tConvexPolygon t (fundamentalNormals η φ) h ∩ orthLine (...)` equals the
closed line segment between adjacent polygon vertices when `h ∈ closedSupportCone φ` and
`∀ i, 0 < h i`. -/
theorem tConvexPolygon_inter_orthLine_eq_segment {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    (k : ℤ) (i : Fin n) : tConvexPolygon t (fundamentalNormals η φ) h ∩
      orthLine ((hypTransMatrix ((k : ℝ) * t)).mulVec (h i • fundamentalNormals η φ i)) =
    segment ℝ (polygonVertex t η φ h (if i = 0 then k - 1 else k) (cyclicPrev i))
      (polygonVertex t η φ h k i) := by
  let m₀ : ℤ := k * (n : ℤ) + (i : ℤ)
  have hm₀ : seqIdx (n := n) m₀ = (k, i) := (seqIdx_eq_iff m₀ k i).mpr rfl
  let u : Fin 2 → ℝ := seqNormal t η φ m₀
  have hu : u ∈ unitHyperbola :=
    mem_unitHyperbola_hypTransMatrix (fundamentalNormals_mem_unitHyperbola hη φ _)
  have hu_eq : u = (hypTransMatrix ((k : ℝ) * t)).mulVec (fundamentalNormals η φ i) := by
    dsimp [u, seqNormal]; rw [hm₀]
  have hprev_eq : (hypTransMatrix (-φ (cyclicPrev i))).mulVec u = seqNormal t η φ (m₀ - 1) := by
    have hs := seqNormal_sub_one η hsum m₀; rw [seqIdx_sub_one_snd, hm₀] at hs; exact hs.symm
  have hnext_eq : (hypTransMatrix (φ i)).mulVec u = seqNormal t η φ (m₀ + 1) := by
    have hs := seqNormal_add_one η hsum m₀; rw [hm₀] at hs; exact hs.symm
  have hprev_idx : (seqIdx (n := n) (m₀ - 1)).2 = cyclicPrev i := by rw [seqIdx_sub_one_snd, hm₀]
  have hnext_idx : (seqIdx (n := n) (m₀ + 1)).2 = cyclicNext i := by rw [seqIdx_add_one_snd, hm₀]
  rw [← leftVertex_eq_polygonVertex η hsum hφ h k i,
    show (hypTransMatrix ((k : ℝ) * t)).mulVec (leftEdgeVertex (fundamentalNormals η φ i)
        (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i)) =
      leftEdgeVertex u (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i) by
      rw [leftEdgeVertex_def, leftEdgeVertex_def, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hypTransMatrix_mulVec_rightTangent, hu_eq],
    show polygonVertex t η φ h k i = edgeVertex u (φ i) (h i) (h (cyclicNext i)) by
      rw [polygonVertex_def, hypTransMatrix_edgeVertex, hu_eq],
    segment_eq_image_rightTangent hu
      (by simpa [formalEdgeLength_def] using mem_closedSupportCone_iff.mp hh_cone i),
    ← orthLine_inter_adjacent_inwardHalfPlanes hu (hφ (cyclicPrev i)) (hφ i)
      (hh (cyclicPrev i)) (hh i) (hh (cyclicNext i)), Matrix.mulVec_smul, ← hu_eq]
  ext x; simp only [Set.mem_inter_iff]; refine ⟨fun ⟨hxP, hxL⟩ ↦ ⟨⟨hxL, ?_⟩, ?_⟩, ?_⟩
  · rw [hprev_eq, ← hprev_idx]; have hm := mem_elemTConvexPolygon_iff.mp
      (mem_tConvexPolygon_iff.mp hxP (seqIdx (n := n) (m₀ - 1)).2) (seqIdx (n := n) (m₀ - 1)).1
    dsimp [seqNormal]; rwa [← Matrix.mulVec_smul]
  · rw [hnext_eq, ← hnext_idx]; have hm := mem_elemTConvexPolygon_iff.mp
      (mem_tConvexPolygon_iff.mp hxP (seqIdx (n := n) (m₀ + 1)).2) (seqIdx (n := n) (m₀ + 1)).1
    dsimp [seqNormal]; rwa [← Matrix.mulVec_smul]
  · rintro ⟨⟨hxL, hxPrev⟩, hxNext⟩
    refine ⟨mem_tConvexPolygon_seqNormal_of_adjacent hη hφ hsum hh_cone hh (m₀ := m₀) ?_
      (by rwa [hprev_idx, ← hprev_eq]) (by rwa [hnext_idx, ← hnext_eq]), hxL⟩
    dsimp [u, seqNormal] at hxL ⊢; rw [hm₀] at hxL ⊢; exact hxL

/-- Every vertex `polygonVertex t η φ h k i` belongs to
`tConvexPolygon t (fundamentalNormals η φ) h` when `h ∈ closedSupportCone φ` and
`∀ i, 0 < h i`. -/
theorem polygonVertex_mem_tConvexPolygon {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i)
    (k : ℤ) (i : Fin n) :
    polygonVertex t η φ h k i ∈ tConvexPolygon t (fundamentalNormals η φ) h := by
  have hm := right_mem_segment ℝ
    (polygonVertex t η φ h (if i = 0 then k - 1 else k) (cyclicPrev i))
    (polygonVertex t η φ h k i)
  rw [← tConvexPolygon_inter_orthLine_eq_segment hη hφ hsum hh_cone hh k i] at hm; exact hm.1

/-- The Lorentzian length of the `i`-th edge segment of
`tConvexPolygon t (fundamentalNormals η φ) h` equals `formalEdgeLength φ i h`. -/
theorem lorentzLength_polygonVertex_sub {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (k : ℤ) (i : Fin n) :
    Real.sqrt (lorentzInner (polygonVertex t η φ h k i - polygonVertex t η φ h
        (if i = 0 then k - 1 else k) (cyclicPrev i)) (polygonVertex t η φ h k i -
        polygonVertex t η φ h (if i = 0 then k - 1 else k) (cyclicPrev i))) =
      formalEdgeLength φ i h := by
  let u := (hypTransMatrix ((k : ℝ) * t)).mulVec (fundamentalNormals η φ i)
  have hu : u ∈ unitHyperbola :=
    mem_unitHyperbola_hypTransMatrix (fundamentalNormals_mem_unitHyperbola hη φ i)
  rw [show polygonVertex t η φ h k i - polygonVertex t η φ h (if i = 0 then k - 1 else k)
        (cyclicPrev i) = formalEdgeLength φ i h • rightTangent u by
      rw [polygonVertex_def, hypTransMatrix_edgeVertex, edgeVertex_def,
        ← leftVertex_eq_polygonVertex η hsum hφ h k i, leftEdgeVertex_def, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hypTransMatrix_mulVec_rightTangent,
        formalEdgeLength_def]; module,
    lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_rightTangent_self hu, mul_one,
    ← sq, Real.sqrt_sq (mem_closedSupportCone_iff.mp hh_cone i)]

private lemma mem_adjacent_Icc_of_mem_tConvexPolygon_inter_orthLine {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) (i : Fin n) {z : Fin 2 → ℝ}
    (hzP : z ∈ tConvexPolygon t (fundamentalNormals η φ) h)
    (hzL : z ∈ orthLine (h i • fundamentalNormals η φ i)) : ∃ τ ∈ Set.Icc
      (-leftSignedDist (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i)) (h i))
      (rightSignedDist (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i))),
      h i • fundamentalNormals η φ i + τ • rightTangent (fundamentalNormals η φ i) = z := by
  have hi_η := fundamentalNormals_mem_unitHyperbola hη φ i
  have hprev : z ∈ inwardHalfPlane (h (cyclicPrev i) •
      (hypTransMatrix (-φ (cyclicPrev i))).mulVec (fundamentalNormals η φ i)) := by
    rw [hypTransMatrix_mulVec_fundamentalNormals_prev η hsum i]; split_ifs with hi0
    · subst hi0; simpa [Matrix.mulVec_smul] using
        mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hzP (cyclicPrev 0)) (-1)
    · simpa using mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hzP (cyclicPrev i)) 0
  have hnext : z ∈ inwardHalfPlane (h (cyclicNext i) •
      (hypTransMatrix (φ i)).mulVec (fundamentalNormals η φ i)) := by
    rw [hypTransMatrix_mulVec_fundamentalNormals_next η hsum i]; split_ifs with hlt
    · simpa using mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hzP (cyclicNext i)) 0
    · rw [cyclicNext_eq_zero_of_eq (Nat.le_antisymm i.isLt (Nat.not_lt.mp hlt)),
        fundamentalNormals_zero]
      simpa [Matrix.mulVec_smul] using mem_elemTConvexPolygon_iff.mp
        (mem_tConvexPolygon_iff.mp hzP 0) 1
  change z ∈ (fun τ ↦ h i • fundamentalNormals η φ i +
    τ • rightTangent (fundamentalNormals η φ i)) '' Set.Icc _ _
  rw [← orthLine_inter_adjacent_inwardHalfPlanes hi_η (hφ (cyclicPrev i)) (hφ i)
    (hh (cyclicPrev i)) (hh i) (hh (cyclicNext i))]; exact ⟨⟨hzL, hprev⟩, hnext⟩

/-- Support-vector characterization of `closedSupportCone φ`: a positive vector `h` lies in
`closedSupportCone φ` iff every fundamental support line meets the polygon nonemptily. -/
theorem mem_closedSupportCone_iff_forall_inter_nonempty {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) :
    h ∈ closedSupportCone φ ↔ ∀ i : Fin n, (tConvexPolygon t (fundamentalNormals η φ) h ∩
      orthLine (h i • fundamentalNormals η φ i)).Nonempty := by
  refine ⟨fun hh_cone i ↦ ?_, fun hinter ↦ ?_⟩
  · have h0 := tConvexPolygon_inter_orthLine_eq_segment hη hφ hsum hh_cone hh 0 i
    rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec] at h0
    exact h0 ▸ ⟨polygonVertex t η φ h 0 i, right_mem_segment ℝ _ _⟩
  · rw [mem_closedSupportCone_iff]; intro i; obtain ⟨x, hxP, hxL⟩ := hinter i
    have hi_η := fundamentalNormals_mem_unitHyperbola hη φ i
    obtain ⟨τ, ⟨hlo, hhi⟩, -⟩ :=
      mem_adjacent_Icc_of_mem_tConvexPolygon_inter_orthLine hη hφ hsum hh i hxP hxL
    rw [leftSignedDist_eq hi_η] at hlo; rw [rightSignedDist_eq hi_η] at hhi
    rw [formalEdgeLength_def]; linarith

/-- Open support-vector characterization of `openSupportCone φ`: a positive vector `h` lies in
`openSupportCone φ` iff every fundamental support line cuts a nontrivial boundary edge. -/
theorem mem_openSupportCone_iff_forall_inter_nontrivial {n : ℕ} [NeZero n] {t : ℝ}
    {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hsum : ∑ i, φ i = t) {h : Fin n → ℝ} (hh : ∀ i, 0 < h i) :
    h ∈ openSupportCone φ ↔ ∀ i : Fin n, (tConvexPolygon t (fundamentalNormals η φ) h ∩
      orthLine (h i • fundamentalNormals η φ i)).Nontrivial := by
  refine ⟨fun hh_open i ↦ ?_, fun hnt ↦ ?_⟩
  · have hh_cone := openSupportCone_subset_closedSupportCone φ hh_open
    have h0 := tConvexPolygon_inter_orthLine_eq_segment hη hφ hsum hh_cone hh 0 i
    rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec] at h0
    rw [h0]; refine ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, fun heq ↦ ?_⟩
    have hlen := lorentzLength_polygonVertex_sub hη hφ hsum hh_cone 0 i
    rw [sub_eq_zero.mpr heq.symm, lorentzInner_apply] at hlen
    simp only [Pi.zero_apply, mul_zero, sub_self, Real.sqrt_zero] at hlen
    exact (mem_openSupportCone_iff.mp hh_open i).ne' hlen.symm
  · rw [mem_openSupportCone_iff]; intro i
    have hi_η := fundamentalNormals_mem_unitHyperbola hη φ i
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt i
    obtain ⟨τ₁, hτ₁, rfl⟩ :=
      mem_adjacent_Icc_of_mem_tConvexPolygon_inter_orthLine hη hφ hsum hh i hx.1 hx.2
    obtain ⟨τ₂, hτ₂, rfl⟩ :=
      mem_adjacent_Icc_of_mem_tConvexPolygon_inter_orthLine hη hφ hsum hh i hy.1 hy.2
    have hlt : -leftSignedDist (fundamentalNormals η φ i) (φ (cyclicPrev i)) (h (cyclicPrev i))
        (h i) < rightSignedDist (fundamentalNormals η φ i) (φ i) (h i) (h (cyclicNext i)) :=
      (lt_or_gt_of_ne fun heq ↦ hxy (by rw [heq])).elim (fun h12 ↦ hτ₁.1.trans_lt
        (h12.trans_le hτ₂.2)) fun h21 ↦ hτ₂.1.trans_lt (h21.trans_le hτ₁.2)
    rw [leftSignedDist_eq hi_η] at hlt; rw [rightSignedDist_eq hi_η] at hlt
    rw [formalEdgeLength_def]; linarith

/-- Recovery of the `i`-th support number `h i` as the infimum of `-lorentzInner x (η_i)` over the
polygon (`polymink3b.tex`, line 458). -/
theorem supportNumber_eq_sInf_neg_lorentzInner {n : ℕ} [NeZero n] {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh : ∀ i, 0 < h i) (i : Fin n) :
    h i = sInf {r : ℝ | ∃ x ∈ tConvexPolygon t (fundamentalNormals η φ) h,
      r = -lorentzInner x (fundamentalNormals η φ i)} := by
  have hi_η := fundamentalNormals_mem_unitHyperbola hη φ i
  obtain ⟨x₀, hx₀P, hx₀L⟩ :=
    (mem_closedSupportCone_iff_forall_inter_nonempty hη hφ hsum hh).mp hh_cone i
  have hmem : h i ∈ {r : ℝ | ∃ x ∈ tConvexPolygon t (fundamentalNormals η φ) h,
      r = -lorentzInner x (fundamentalNormals η φ i)} :=
    ⟨x₀, hx₀P, ((mem_orthLine_smul_iff_of_mem_unitHyperbola hi_η (hh i)).mp hx₀L).symm⟩
  refine le_antisymm (le_csInf ⟨h i, hmem⟩ ?_) (csInf_le ⟨h i, ?_⟩ hmem) <;>
    exact fun r ⟨x, hxP, hr⟩ ↦ by
      have hx_half := mem_elemTConvexPolygon_iff.mp (mem_tConvexPolygon_iff.mp hxP i) 0
      rw [Int.cast_zero, zero_mul, hypTransMatrix_zero, Matrix.one_mulVec,
        mem_inwardHalfPlane_smul_iff_of_mem_unitHyperbola hi_η (hh i)] at hx_half; linarith

/-- Uniqueness of support vector on `closedSupportCone φ \ {0}` (`polymink3b.tex`, line 458). -/
theorem tConvexPolygon_injective_on_closedSupportCone {n : ℕ} {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h h' : Fin n → ℝ} (hh_cone : h ∈ closedSupportCone φ) (hh_ne : h ≠ 0)
    (hh'_cone : h' ∈ closedSupportCone φ) (hh'_ne : h' ≠ 0) (heq : tConvexPolygon t
      (fundamentalNormals η φ) h = tConvexPolygon t (fundamentalNormals η φ) h') : h = h' := by
  rcases n with _ | m; · exact Subsingleton.elim h h'
  have hh := pos_of_mem_closedSupportCone_ne_zero hφ hh_cone hh_ne
  have hh' := pos_of_mem_closedSupportCone_ne_zero hφ hh'_cone hh'_ne
  ext i; rw [supportNumber_eq_sInf_neg_lorentzInner hη hφ hsum hh_cone hh i,
    supportNumber_eq_sInf_neg_lorentzInner hη hφ hsum hh'_cone hh' i, heq]

/-- Uniqueness of support vector on `openSupportCone φ` (`polymink3b.tex`, line 458). -/
theorem tConvexPolygon_injective_on_openSupportCone {n : ℕ} {t : ℝ} {η : Fin 2 → ℝ}
    (hη : η ∈ unitHyperbola) {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (hsum : ∑ i, φ i = t)
    {h h' : Fin n → ℝ} (hh_open : h ∈ openSupportCone φ) (hh'_open : h' ∈ openSupportCone φ)
    (heq : tConvexPolygon t (fundamentalNormals η φ) h =
      tConvexPolygon t (fundamentalNormals η φ) h') : h = h' := by
  rcases n with _ | m; · exact Subsingleton.elim h h'
  exact tConvexPolygon_injective_on_closedSupportCone hη hφ hsum
    (openSupportCone_subset_closedSupportCone φ hh_open)
    (fun h0 ↦ zero_notMem_openSupportCone φ (h0 ▸ hh_open))
    (openSupportCone_subset_closedSupportCone φ hh'_open)
    (fun h0 ↦ zero_notMem_openSupportCone φ (h0 ▸ hh'_open)) heq

private lemma hypTransMatrix_sub_mem_tConvexPolygon_iff {t : ℝ} {n : ℕ} (α β : ℝ)
    (φ h : Fin n → ℝ) (x : Fin 2 → ℝ) :
    (hypTransMatrix (β - α)).mulVec x ∈
        tConvexPolygon t (fundamentalNormals (rapidityVec β) φ) h ↔
      x ∈ tConvexPolygon t (fundamentalNormals (rapidityVec α) φ) h := by
  simp only [mem_tConvexPolygon_iff, mem_elemTConvexPolygon_iff, mem_inwardHalfPlane_iff]
  refine forall₂_congr fun i k ↦ ?_
  have ha : (hypTransMatrix (β - α)).mulVec ((hypTransMatrix ((k : ℝ) * t)).mulVec
        (h i • fundamentalNormals (rapidityVec α) φ i)) =
      (hypTransMatrix ((k : ℝ) * t)).mulVec (h i • fundamentalNormals (rapidityVec β) φ i) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hypTransMatrix_add,
      add_comm (β - α), hypTransMatrix_add, ← Matrix.mulVec_mulVec,
      show (hypTransMatrix (β - α)).mulVec (fundamentalNormals (rapidityVec α) φ i) =
          fundamentalNormals (rapidityVec β) φ i by
        rw [fundamentalNormals_rapidityVec, hypTransMatrix_mulVec_rapidityVec,
          fundamentalNormals_rapidityVec]; congr 1; ring, ← Matrix.mulVec_smul]
  rw [← ha, lorentzInner_hypTransMatrix, lorentzInner_hypTransMatrix]

/-- Changing the starting unit normal `η ∈ unitHyperbola` to `η' ∈ unitHyperbola` translates the
polygon by a hyperbolic translation `H_δ` (`polymink3b.tex`, lines 470–472). -/
theorem exists_hypTransMatrix_image_tConvexPolygon_fundamentalNormals (t : ℝ) {n : ℕ}
    {η η' : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) (hη' : η' ∈ unitHyperbola) (φ h : Fin n → ℝ) :
    ∃ δ : ℝ, η' = (hypTransMatrix δ).mulVec η ∧
      (hypTransMatrix δ).mulVec '' tConvexPolygon t (fundamentalNormals η φ) h =
        tConvexPolygon t (fundamentalNormals η' φ) h := by
  obtain ⟨α, rfl⟩ := exists_rapidityVec_of_mem_unitHyperbola hη
  obtain ⟨β, rfl⟩ := exists_rapidityVec_of_mem_unitHyperbola hη'
  refine ⟨β - α, by rw [hypTransMatrix_mulVec_rapidityVec, add_sub_cancel], ?_⟩
  ext y; exact ⟨fun ⟨x, hx, hx'⟩ ↦ hx' ▸ (hypTransMatrix_sub_mem_tConvexPolygon_iff α β φ h x).mpr
      hx, fun hy ↦ ⟨(hypTransMatrix (-(β - α))).mulVec y,
    (hypTransMatrix_sub_mem_tConvexPolygon_iff α β φ h _).mp
      (by rwa [mulVec_hypTransMatrix_cancel_neg]), mulVec_hypTransMatrix_cancel_neg _ _⟩⟩

private lemma finRotate_eq_succ {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    finRotate n i = ⟨(i : ℕ) + 1, hi⟩ :=
  cyclicNext_def i ▸ cyclicNext_eq_succ_of_lt hi

private lemma sum_lt_finRotate {m : ℕ} (φ : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    (∑ j : Fin (m + 2) with j < i, φ (finRotate (m + 2) j)) + φ 0 =
      if (i : ℕ) + 1 < m + 2 then ∑ j : Fin (m + 2) with j < finRotate (m + 2) i, φ j
      else ∑ j : Fin (m + 2), φ j := by
  induction i using Fin.induction with
  | zero =>
    have h01 : ((0 : Fin (m + 2)) : ℕ) + 1 < m + 2 := by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h01 h,
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.not_lt_zero j, Finset.sum_empty, zero_add,
      finRotate_eq_succ h01, show (Finset.univ.filter fun j : Fin (m + 2) ↦
          j < ⟨((0 : Fin (m + 2)) : ℕ) + 1, h01⟩) = {0} by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.lt_def]; simp, Finset.sum_singleton]
  | succ i ih =>
    have hi : (i.castSucc : ℕ) + 1 < m + 2 := Nat.succ_lt_succ i.isLt
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, finRotate_eq_succ hi] at ih
    have hstep := sum_lt_succ_of_lt (fun j ↦ φ (finRotate (m + 2) j)) (i := i.castSucc) hi
    rw [show (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (m + 2)) = i.succ from Fin.ext rfl] at hstep
    rw [hstep, add_right_comm, ih, finRotate_eq_succ hi,
      show (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (m + 2)) = i.succ from Fin.ext rfl]
    split_ifs with hlt
    · rw [finRotate_eq_succ hlt, sum_lt_succ_of_lt φ hlt]
    · exact sum_lt_last_add φ (Nat.le_antisymm i.succ.isLt (Nat.not_lt.mp hlt))

/-- Cyclic-shift invariance of `tConvexPolygon` (`polymink3b.tex`, lines 475–476). -/
theorem tConvexPolygon_fundamentalNormals_finRotate {n : ℕ} [NeZero n] {t : ℝ} (η : Fin 2 → ℝ)
    {φ : Fin n → ℝ} (hsum : ∑ i, φ i = t) (h : Fin n → ℝ) :
    tConvexPolygon t (fundamentalNormals (fundamentalNormals η φ (1 : Fin n)) (φ ∘ finRotate n))
        (h ∘ finRotate n) = tConvexPolygon t (fundamentalNormals η φ) h := by
  have := NeZero.pos n; by_cases hn1 : n = 1
  · subst hn1; rw [show (1 : Fin 1) = 0 from Subsingleton.elim _ _, fundamentalNormals_zero,
      show finRotate 1 = Equiv.refl (Fin 1) from Equiv.ext fun _ ↦ Subsingleton.elim _ _]; rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1_norm : fundamentalNormals η φ (1 : Fin (m + 2)) = (hypTransMatrix (φ 0)).mulVec η := by
    rw [fundamentalNormals_def, show (Finset.univ.filter fun j : Fin (m + 2) ↦ j < 1) = {0} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.lt_def]; simp, Finset.sum_singleton]
  have hnorm_rot (i : Fin (m + 2)) :
      fundamentalNormals (fundamentalNormals η φ (1 : Fin (m + 2))) (φ ∘ finRotate (m + 2)) i =
        if (i : ℕ) + 1 < m + 2 then fundamentalNormals η φ (finRotate (m + 2) i)
        else (hypTransMatrix t).mulVec (fundamentalNormals η φ 0) := by
    rw [fundamentalNormals_def, h1_norm, Matrix.mulVec_mulVec, ← hypTransMatrix_add]
    change (hypTransMatrix ((∑ j with j < i, φ (finRotate (m + 2) j)) + φ 0)).mulVec η = _
    rw [sum_lt_finRotate φ i, hsum]; split_ifs <;> [rfl; rw [fundamentalNormals_zero]]
  have helem_shift (v w) : elemTConvexPolygon t ((hypTransMatrix t).mulVec v) w =
      elemTConvexPolygon t v w := by
    ext y; simp only [mem_elemTConvexPolygon_iff]; refine ⟨fun H k ↦ ?_, fun H k ↦ ?_⟩
    · have hk := H (k - 1); rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hypTransMatrix_add,
        show ((k - 1 : ℤ) : ℝ) * t + t = (k : ℝ) * t by push_cast; ring, ← Matrix.mulVec_smul]
        at hk
    · have hk := H (k + 1); rw [Matrix.mulVec_smul] at hk ⊢
      rwa [Matrix.mulVec_mulVec, ← hypTransMatrix_add,
        show (k : ℝ) * t + t = ((k + 1 : ℤ) : ℝ) * t by push_cast; ring]
  have helem_eq (i : Fin (m + 2)) : elemTConvexPolygon t (fundamentalNormals
        (fundamentalNormals η φ (1 : Fin (m + 2))) (φ ∘ finRotate (m + 2)) i)
        ((h ∘ finRotate (m + 2)) i) =
      elemTConvexPolygon t (fundamentalNormals η φ (finRotate (m + 2) i))
        (h (finRotate (m + 2) i)) := by
    rw [Function.comp_apply, hnorm_rot]; split_ifs with hlt; · rfl
    have hi : i = Fin.last (m + 1) := Fin.ext (by
      have := Nat.not_lt.mp hlt; change (i : ℕ) = m + 1; omega)
    rw [hi, show finRotate (m + 2) (Fin.last (m + 1)) = 0 from Fin.ext (by
      rw [coe_finRotate]; split_ifs with h <;> [rfl; exact absurd rfl h]), helem_shift]
  rw [tConvexPolygon_def, tConvexPolygon_def]; simp_rw [helem_eq]
  exact (finRotate (m + 2)).surjective.iInter_comp fun j ↦
    elemTConvexPolygon t (fundamentalNormals η φ j) (h j)

end SupportConeBridge

end

end Papers.arxiv_1111_3511
