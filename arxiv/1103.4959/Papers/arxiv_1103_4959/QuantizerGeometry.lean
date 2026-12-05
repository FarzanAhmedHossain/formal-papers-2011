module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Chatterjee, Peter Hokayem,
   Federico Ramponi, John Lygeros, "On mean-square boundedness of stochastic linear systems with
   quantized observations", arXiv:1103.4959 (v2), https://arxiv.org/abs/1103.4959. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PseudoinverseNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Quantizer Geometry for Radial Sector Quantizers

This module formalizes the Euclidean geometry of radial saturation, rank-one orthogonal
projections, radial quantizers on $\mathbb{R}^d$, and a concrete two-dimensional $N$-sector
radial quantizer, corresponding to the geometric definitions and drift estimates in
Chatterjee, Hokayem, Ramponi, and Lygeros (`arXiv:1103.4959v2`). All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_1103_4959

noncomputable section

/-! ### Radial saturation -/

/-- Radial $r$-saturation $\mathrm{sat}_r(y) = \min\{r, \|y\|\} \frac{y}{\|y\|}$ on
$\mathbb{R}^d$, extended by $0$ at $y = 0$. -/
@[expose]
def radialSat {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  min r ‖y‖ • (‖y‖⁻¹ • y)

/-- Unfolding identity for `radialSat`. -/
theorem radialSat_def {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    radialSat r y = min r ‖y‖ • (‖y‖⁻¹ • y) :=
  rfl

/-- Radial saturation sends the origin to the origin. -/
@[simp]
theorem radialSat_zero {d : ℕ} (r : ℝ) :
    radialSat r (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [radialSat]

/-- Radial saturation acts as the identity inside the closed ball of radius $r$. -/
theorem radialSat_of_norm_le {d : ℕ} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ r) :
    radialSat r y = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    rw [radialSat_def, min_eq_right hy, smul_smul, mul_inv_cancel₀ hnorm, one_smul]

/-- Outside the closed ball of radius $r$, radial saturation scales $y$ by $r / \|y\|$. -/
theorem radialSat_of_lt_norm {d : ℕ} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : r < ‖y‖) :
    radialSat r y = (r / ‖y‖) • y := by
  rw [radialSat_def, min_eq_left hy.le, smul_smul, div_eq_mul_inv]

/-- Outside the closed ball of radius $r > 0$, radial saturation has Euclidean norm $r$. -/
theorem norm_radialSat_of_lt_norm {d : ℕ} {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin d)} (hy : r < ‖y‖) :
    ‖radialSat r y‖ = r := by
  have hynorm : 0 < ‖y‖ := lt_trans hr hy
  rw [radialSat_of_lt_norm hy, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hynorm.le),
    div_mul_cancel₀ _ hynorm.ne']

/-- Radial distance reduction $\|y - \mathrm{sat}_r(y)\| - \|y\| = -r$ for $\|y\| > r > 0$. -/
theorem norm_sub_radialSat_of_lt_norm {d : ℕ} {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin d)} (hy : r < ‖y‖) :
    ‖y - radialSat r y‖ - ‖y‖ = -r := by
  have hynorm : 0 < ‖y‖ := lt_trans hr hy
  have hcoeff : 0 ≤ 1 - r / ‖y‖ := by
    rw [sub_nonneg, div_le_one hynorm]
    exact hy.le
  have hsub : y - radialSat r y = (1 - r / ‖y‖) • y := by
    rw [radialSat_of_lt_norm hy, sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg hcoeff, sub_mul, one_mul,
    div_mul_cancel₀ _ hynorm.ne']
  ring

/-! ### Rank-one orthogonal projection and complement -/

/-- Orthogonal projection of $w$ onto the line spanned by $v$ in $\mathbb{R}^d$. -/
@[expose]
def vecProj {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (inner ℝ w v / ‖v‖ ^ 2) • v

/-- Component of $w$ orthogonal to $v$ in $\mathbb{R}^d$. -/
@[expose]
def vecProjPerp {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - vecProj v w

/-- Unfolding identity for `vecProj`. -/
theorem vecProj_def {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    vecProj v w = (inner ℝ w v / ‖v‖ ^ 2) • v :=
  rfl

/-- Unfolding identity for `vecProjPerp`. -/
theorem vecProjPerp_def {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    vecProjPerp v w = w - vecProj v w :=
  rfl

/-- Projection along the zero vector vanishes. -/
@[simp]
theorem vecProj_zero_left {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    vecProj 0 w = 0 := by
  simp [vecProj]

/-- Projection of the zero vector vanishes. -/
@[simp]
theorem vecProj_zero_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecProj v 0 = 0 := by
  simp [vecProj]

/-- Orthogonal complement along the zero vector is the identity. -/
@[simp]
theorem vecProjPerp_zero_left {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    vecProjPerp 0 w = w := by
  simp [vecProjPerp]

/-- Orthogonal complement of the zero vector vanishes. -/
@[simp]
theorem vecProjPerp_zero_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecProjPerp v 0 = 0 := by
  simp [vecProjPerp]

/-- Orthogonal decomposition $w = \mathrm{proj}_v(w) + \mathrm{proj}_v^\perp(w)$. -/
@[simp]
theorem vecProj_add_vecProjPerp {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    vecProj v w + vecProjPerp v w = w :=
  add_sub_cancel _ _

/-- For $v \neq 0$, $\mathrm{proj}_v^\perp(w)$ is orthogonal to $v$. -/
theorem inner_vecProjPerp_left {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (vecProjPerp v w) v = 0 := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [vecProjPerp_def, vecProj_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv2, sub_self]

/-- For $v \neq 0$, $\mathrm{proj}_v(w)$ and $\mathrm{proj}_v^\perp(w)$ are orthogonal. -/
theorem inner_vecProj_vecProjPerp {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (vecProj v w) (vecProjPerp v w) = 0 := by
  rw [vecProj_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm (vecProjPerp v w) v,
    inner_vecProjPerp_left hv w, mul_zero]

/-- Pythagorean identity $\|\mathrm{proj}_v(w)\|^2 + \|\mathrm{proj}_v^\perp(w)\|^2 = \|w\|^2$
for $v \neq 0$. -/
theorem norm_sq_vecProj_add_norm_sq_vecProjPerp {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖vecProj v w‖ ^ 2 + ‖vecProjPerp v w‖ ^ 2 = ‖w‖ ^ 2 := by
  have hsum : vecProj v w + vecProjPerp v w = w := vecProj_add_vecProjPerp v w
  have horth : inner ℝ (vecProj v w) (vecProjPerp v w) = 0 := inner_vecProj_vecProjPerp hv w
  have hpyth := norm_add_sq_real (vecProj v w) (vecProjPerp v w)
  rw [hsum, horth] at hpyth
  linarith

/-- Inner product expressed via norms and the unoriented angle between two vectors. -/
theorem inner_eq_mul_cos_angle {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w z = ‖w‖ * ‖z‖ * Real.cos (InnerProductGeometry.angle z w) := by
  rw [real_inner_comm, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm z w]
  ring

/-- Distance bound $\|\mathrm{sat}_r(z) - \mathrm{proj}_z(w)\| \le r (1 - \cos\varphi)$ when
$\|w\| = r < \|z\|$ and the angle between $z$ and $w$ is at most $\varphi \le \pi/2$. -/
theorem norm_radialSat_sub_vecProj_le {d : ℕ} {r φ : ℝ}
    {z w : EuclideanSpace ℝ (Fin d)} (hz : r < ‖z‖) (hw : ‖w‖ = r)
    (hangle : InnerProductGeometry.angle z w ≤ φ) (hphi : φ ≤ Real.pi / 2) :
    ‖radialSat r z - vecProj z w‖ ≤ r * (1 - Real.cos φ) := by
  have hr_nonneg : 0 ≤ r := hw ▸ norm_nonneg w
  rcases eq_or_lt_of_le hr_nonneg with rfl | hr
  · have hw0 : w = 0 := norm_eq_zero.mp hw
    simp [hw0, radialSat]
  · have hznorm : 0 < ‖z‖ := lt_trans hr hz
    let θ := InnerProductGeometry.angle z w
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg z w
    have hφpi : φ ≤ Real.pi := by linarith [Real.pi_pos]
    have hcos_le : Real.cos φ ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hφpi hangle
    have hinner_div : inner ℝ w z / ‖z‖ ^ 2 = (r / ‖z‖) * Real.cos θ := by
      rw [inner_eq_mul_cos_angle z w, hw]
      have hθeq : Real.cos (InnerProductGeometry.angle z w) = Real.cos θ := rfl
      rw [hθeq]
      field_simp [hznorm.ne']
    have hdiff : radialSat r z - vecProj z w = ((r / ‖z‖) * (1 - Real.cos θ)) • z := by
      rw [radialSat_of_lt_norm hz, vecProj_def, hinner_div, ← sub_smul]
      congr 1
      ring
    have hcoeff_nonneg : 0 ≤ (r / ‖z‖) * (1 - Real.cos θ) :=
      mul_nonneg (div_nonneg hr.le hznorm.le) (sub_nonneg.mpr (Real.cos_le_one θ))
    rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff_nonneg,
      mul_right_comm (r / ‖z‖) (1 - Real.cos θ) ‖z‖, div_mul_cancel₀ _ hznorm.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hcos_le 1) hr.le

/-- Orthogonal residual bound $\|\mathrm{proj}_z^\perp(w)\| \le r \sin\varphi$ when $z \neq 0$,
$\|w\| = r > 0$, and the angle between $z$ and $w$ is at most $\varphi \le \pi/2$. -/
theorem norm_vecProjPerp_le {d : ℕ} {r φ : ℝ}
    {z w : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hw : ‖w‖ = r) (hr : 0 < r)
    (hangle : InnerProductGeometry.angle z w ≤ φ) (hphi : φ ≤ Real.pi / 2) :
    ‖vecProjPerp z w‖ ≤ r * Real.sin φ := by
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let θ := InnerProductGeometry.angle z w
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg z w
  have hθpi2 : θ ≤ Real.pi / 2 := le_trans hangle hphi
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi2⟩
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hproj_eq : vecProj z w = ((r * Real.cos θ) / ‖z‖) • z := by
    rw [vecProj_def, inner_eq_mul_cos_angle z w, hw]
    have hθeq : Real.cos (InnerProductGeometry.angle z w) = Real.cos θ := rfl
    rw [hθeq]
    congr 1
    field_simp [hznorm.ne']
  have hproj_norm : ‖vecProj z w‖ = r * Real.cos θ := by
    rw [hproj_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg hr.le hcos_nonneg) hznorm.le),
      div_mul_cancel₀ _ hznorm.ne']
  have hpyth := norm_sq_vecProj_add_norm_sq_vecProjPerp hz w
  rw [hproj_norm, hw] at hpyth
  have hsq : ‖vecProjPerp z w‖ ^ 2 = (r * Real.sin θ) ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hperp_eq : ‖vecProjPerp z w‖ = r * Real.sin θ :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le hsin_nonneg)).mp hsq
  have hsin_le : Real.sin θ ≤ Real.sin φ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hphi hangle
  rw [hperp_eq]
  exact mul_le_mul_of_nonneg_left hsin_le hr.le

/-! ### Radial quantizer predicate and drift bound -/

/-- A radial quantizer on $\mathbb{R}^d$ with threshold radius $r > 0$ and maximal angular
distortion $\varphi \in [0, \pi/4)$. -/
structure IsRadialQuantizer {d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r φ : ℝ) : Prop where
  measurable : Measurable q
  radius_pos : 0 < r
  angle_nonneg : 0 ≤ φ
  angle_lt_pi_div_four : φ < Real.pi / 4
  radial_outside : ∀ z, r < ‖z‖ → q z = q (radialSat r z)
  norm_outside : ∀ z, r < ‖z‖ → ‖q z‖ = r
  angle_outside : ∀ z, r < ‖z‖ → InnerProductGeometry.angle z (q z) ≤ φ
  bdd_on_ball : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ R₀

/-- For $\varphi \in [0, \pi/4)$, the angular gain factor $\cos\varphi - \sin\varphi$ is
strictly positive. -/
theorem cos_sub_sin_pos_of_mem_Ico {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ < Real.pi / 4) :
    0 < Real.cos φ - Real.sin φ := by
  have hlt : Real.cos (Real.pi / 2 - φ) < Real.cos φ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_two_sub] at hlt
  linarith

/-- Any quantizer with finite range is automatically norm-bounded on the closed $r$-ball. -/
theorem IsRadialQuantizer.bdd_on_ball_of_finite_range {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (r : ℝ)
    (hfin : (Set.range q).Finite) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ R₀ := by
  classical
  let M : Finset ℝ := insert 0 (hfin.toFinset.image norm)
  have hM : M.Nonempty := Finset.insert_nonempty 0 _
  refine ⟨M.max' hM, Finset.le_max' M 0 (Finset.mem_insert_self 0 _), fun z _ => ?_⟩
  apply Finset.le_max' M ‖q z‖
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image_of_mem norm (hfin.mem_toFinset.mpr (Set.mem_range_self z))

/-- Construct an `IsRadialQuantizer` certificate when the quantizer has finite range. -/
theorem IsRadialQuantizer.ofFiniteRange {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r φ : ℝ}
    (hmeas : Measurable q) (hr : 0 < r) (hphi0 : 0 ≤ φ) (hphi : φ < Real.pi / 4)
    (hradial : ∀ z, r < ‖z‖ → q z = q (radialSat r z))
    (hnorm : ∀ z, r < ‖z‖ → ‖q z‖ = r)
    (hangle : ∀ z, r < ‖z‖ → InnerProductGeometry.angle z (q z) ≤ φ)
    (hfin : (Set.range q).Finite) :
    IsRadialQuantizer q r φ where
  measurable := hmeas
  radius_pos := hr
  angle_nonneg := hphi0
  angle_lt_pi_div_four := hphi
  radial_outside := hradial
  norm_outside := hnorm
  angle_outside := hangle
  bdd_on_ball := IsRadialQuantizer.bdd_on_ball_of_finite_range r hfin

/-- Fundamental radial contraction estimate $\|z - q(z)\| - \|z\| \le -r(\cos\varphi - \sin\varphi)$
for $\|z\| > r$. -/
theorem IsRadialQuantizer.norm_sub_sub_norm_le {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r φ : ℝ}
    (hq : IsRadialQuantizer q r φ) {z : EuclideanSpace ℝ (Fin d)} (hz : r < ‖z‖) :
    ‖z - q z‖ - ‖z‖ ≤ -r * (Real.cos φ - Real.sin φ) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans hq.radius_pos hz)
  have hphi_pi2 : φ ≤ Real.pi / 2 := by linarith [hq.angle_lt_pi_div_four, Real.pi_pos]
  have hdecomp : z - q z =
      (z - radialSat r z) + (radialSat r z - vecProj z (q z)) - vecProjPerp z (q z) := by
    have hq_decomp := vecProj_add_vecProjPerp z (q z)
    calc
      z - q z = z - (vecProj z (q z) + vecProjPerp z (q z)) := by rw [hq_decomp]
      _ = (z - radialSat r z) + (radialSat r z - vecProj z (q z)) - vecProjPerp z (q z) := by
          abel
  have htri : ‖z - q z‖ ≤
      ‖z - radialSat r z‖ + ‖radialSat r z - vecProj z (q z)‖ + ‖vecProjPerp z (q z)‖ := by
    calc
      ‖z - q z‖
          = ‖(z - radialSat r z) + (radialSat r z - vecProj z (q z)) - vecProjPerp z (q z)‖ := by
            rw [hdecomp]
      _ ≤ ‖(z - radialSat r z) + (radialSat r z - vecProj z (q z))‖ +
            ‖vecProjPerp z (q z)‖ := norm_sub_le _ _
      _ ≤ ‖z - radialSat r z‖ + ‖radialSat r z - vecProj z (q z)‖ + ‖vecProjPerp z (q z)‖ := by
            gcongr
            exact norm_add_le _ _
  have h1 := norm_sub_radialSat_of_lt_norm hq.radius_pos hz
  have h2 := norm_radialSat_sub_vecProj_le hz (hq.norm_outside z hz)
    (hq.angle_outside z hz) hphi_pi2
  have h3 := norm_vecProjPerp_le hz0 (hq.norm_outside z hz) hq.radius_pos
    (hq.angle_outside z hz) hphi_pi2
  linarith

/-- Orthogonal-invariance extension of the radial contraction estimate to $A^\kappa$ for any
orthogonal matrix $A \in O(d)$. -/
theorem IsRadialQuantizer.norm_pow_mul_sub_sub_norm_le {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r φ : ℝ}
    (hq : IsRadialQuantizer q r φ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) (κ : ℕ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : r < ‖z‖) :
    ‖(A ^ κ).toEuclideanLin z - (A ^ κ).toEuclideanLin (q z)‖ - ‖z‖ ≤
      -r * (Real.cos φ - Real.sin φ) := by
  rw [← map_sub, Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ (z - q z)]
  exact hq.norm_sub_sub_norm_le hz

/-! ### Two-dimensional $N$-sector radial quantizer -/

/-- Center angle $\theta_k = 2\pi k / N$ of the $k$-th sector in $\mathbb{R}^2$. -/
@[expose]
def sectorAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k : ℝ) / (N : ℝ)

/-- Unfolding identity for `sectorAngle`. -/
theorem sectorAngle_def (N : ℕ) (k : Fin N) :
    sectorAngle N k = 2 * Real.pi * (k : ℝ) / (N : ℝ) :=
  rfl

/-- Bin vector $r (\cos \theta_k, \sin \theta_k) \in \partial B_r \subset \mathbb{R}^2$
for the $k$-th sector. -/
@[expose]
def sectorBin2D (r : ℝ) (N : ℕ) (k : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  r • WithLp.toLp 2 ![Real.cos (sectorAngle N k), Real.sin (sectorAngle N k)]

/-- Unfolding identity for `sectorBin2D`. -/
theorem sectorBin2D_def (r : ℝ) (N : ℕ) (k : Fin N) :
    sectorBin2D r N k =
      r • WithLp.toLp 2 ![Real.cos (sectorAngle N k), Real.sin (sectorAngle N k)] :=
  rfl

/-- Each sector bin lies on the sphere of radius $r$ when $0 \le r$. -/
theorem norm_sectorBin2D {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (k : Fin N) :
    ‖sectorBin2D r N k‖ = r := by
  have hunit : ‖(WithLp.toLp 2
      ![Real.cos (sectorAngle N k), Real.sin (sectorAngle N k)] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  rw [sectorBin2D_def, norm_smul, Real.norm_of_nonneg hr, hunit, mul_one]

/-- Inner product of a two-dimensional vector $z$ with a sector bin. -/
private theorem inner_sectorBin2D (r : ℝ) (N : ℕ) (k : Fin N)
    (z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ z (sectorBin2D r N k) =
      r * (z 0 * Real.cos (sectorAngle N k) + z 1 * Real.sin (sectorAngle N k)) := by
  rw [sectorBin2D_def, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, mul_add]
  ring

/-- Finite set of sector indices maximizing $\langle z, \mathrm{bin}_k \rangle$. -/
@[expose]
def optimalSectorBinSet (r : ℝ) (N : ℕ) (z : EuclideanSpace ℝ (Fin 2)) : Finset (Fin N) :=
  Finset.univ.filter (fun k : Fin N =>
    ∀ j : Fin N, inner ℝ z (sectorBin2D r N j) ≤ inner ℝ z (sectorBin2D r N k))

/-- Nonemptiness of `optimalSectorBinSet` for $N > 0$. -/
theorem optimalSectorBinSet_nonempty (r : ℝ) {N : ℕ} (hN : 0 < N)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (optimalSectorBinSet r N z).Nonempty := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin N => inner ℝ z (sectorBin2D r N k))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hk₀ j (Finset.mem_univ j)⟩⟩

/-- Canonical nearest sector index in `Fin N` maximizing $\langle z, \mathrm{bin}_k \rangle$,
breaking ties by choosing the smallest index. -/
@[expose]
def bestSectorBin {r : ℝ} {N : ℕ} (hN : 0 < N)
    (z : EuclideanSpace ℝ (Fin 2)) : Fin N :=
  (optimalSectorBinSet r N z).min' (optimalSectorBinSet_nonempty r hN z)

/-- Maximality of `bestSectorBin` among all sector bins. -/
private theorem bestSectorBin_max {r : ℝ} {N : ℕ} (hN : 0 < N)
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    inner ℝ z (sectorBin2D r N j) ≤
      inner ℝ z (sectorBin2D r N (bestSectorBin (r := r) hN z)) := by
  have hmem := Finset.min'_mem (optimalSectorBinSet r N z) (optimalSectorBinSet_nonempty r hN z)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Tie-breaking characterization of `bestSectorBin`. -/
private theorem bestSectorBin_eq_iff {r : ℝ} {N : ℕ} (hN : 0 < N)
    (z : EuclideanSpace ℝ (Fin 2)) (k : Fin N) :
    bestSectorBin (r := r) hN z = k ↔
      (∀ j : Fin N, inner ℝ z (sectorBin2D r N j) ≤ inner ℝ z (sectorBin2D r N k)) ∧
      (∀ j : Fin N, j < k →
        inner ℝ z (sectorBin2D r N j) < inner ℝ z (sectorBin2D r N k)) := by
  constructor
  · rintro rfl
    refine ⟨bestSectorBin_max hN z, fun j hj => ?_⟩
    by_contra hnot
    push Not at hnot
    have hj_in : j ∈ optimalSectorBinSet r N z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
        le_trans (bestSectorBin_max hN z i) hnot⟩
    exact not_le_of_gt hj (Finset.min'_le _ j hj_in)
  · rintro ⟨hmax, hstrict⟩
    set b := bestSectorBin (r := r) hN z
    have hk_in : k ∈ optimalSectorBinSet r N z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩
    have hle : b ≤ k := Finset.min'_le _ k hk_in
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      exact not_le_of_gt (hstrict b hlt) (bestSectorBin_max hN z k)

/-- Positive radial scaling preserves `bestSectorBin`. -/
private theorem bestSectorBin_smul_of_pos {r : ℝ} {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 2)) :
    bestSectorBin (r := r) hN (c • z) = bestSectorBin (r := r) hN z := by
  rw [bestSectorBin_eq_iff]
  constructor
  · intro j
    rw [inner_smul_left, inner_smul_left]
    exact mul_le_mul_of_nonneg_left (bestSectorBin_max hN z j) hc.le
  · intro j hj
    rw [inner_smul_left, inner_smul_left]
    have hlt := ((bestSectorBin_eq_iff hN z (bestSectorBin (r := r) hN z)).mp rfl).2 j hj
    exact mul_lt_mul_of_pos_left hlt hc

/-- Borelian measurability of `bestSectorBin`. -/
private theorem measurable_bestSectorBin {r : ℝ} {N : ℕ} (hN : 0 < N) :
    Measurable (bestSectorBin (r := r) hN) := by
  refine measurable_to_countable fun z => ?_
  set k := bestSectorBin (r := r) hN z
  have hpre : bestSectorBin (r := r) hN ⁻¹' {k} =
      (⋂ j : Fin N, {x : EuclideanSpace ℝ (Fin 2) |
        inner ℝ x (sectorBin2D r N j) ≤ inner ℝ x (sectorBin2D r N k)}) ∩
      (⋂ (j : Fin N) (_ : j < k), {x : EuclideanSpace ℝ (Fin 2) |
        inner ℝ x (sectorBin2D r N j) < inner ℝ x (sectorBin2D r N k)}) := by
    ext x
    simp [bestSectorBin_eq_iff]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => ?_
    exact isClosed_le (Continuous.inner continuous_id continuous_const)
      (Continuous.inner continuous_id continuous_const) |>.measurableSet
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact isOpen_lt (Continuous.inner continuous_id continuous_const)
      (Continuous.inner continuous_id continuous_const) |>.measurableSet

/-- Two-dimensional $N$-sector radial quantizer: maps points in the open ball $B_r$ to $0$ and
points $z \notin B_r$ (i.e., $\|z\| \ge r$) to the nearest sector bin on $\partial B_r$. -/
@[expose]
def sectorQuantizer2D (r : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun z =>
    if hN : 0 < N then
      if r ≤ ‖z‖ then sectorBin2D r N (bestSectorBin (r := r) hN z) else 0
    else 0

/-- Unfolding identity for `sectorQuantizer2D`. -/
theorem sectorQuantizer2D_def (r : ℝ) (N : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    sectorQuantizer2D r N z =
      if hN : 0 < N then
        if r ≤ ‖z‖ then sectorBin2D r N (bestSectorBin (r := r) hN z) else 0
      else 0 :=
  rfl

/-- Inside the open ball $B_r$, `sectorQuantizer2D` outputs $0$. -/
theorem sectorQuantizer2D_of_norm_lt (r : ℝ) (N : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < r) :
    sectorQuantizer2D r N z = 0 := by
  rw [sectorQuantizer2D_def]
  split_ifs with hN hle
  · linarith
  · rfl
  · rfl

/-- Outside the open ball $B_r$ (for $N > 0$), `sectorQuantizer2D` outputs the optimal bin. -/
theorem sectorQuantizer2D_of_le_norm (r : ℝ) {N : ℕ} (hN : 0 < N)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : r ≤ ‖z‖) :
    sectorQuantizer2D r N z = sectorBin2D r N (bestSectorBin (r := r) hN z) := by
  simp [sectorQuantizer2D_def, hN, hz]

/-- `sectorQuantizer2D` is Borel measurable. -/
theorem measurable_sectorQuantizer2D (r : ℝ) (N : ℕ) :
    Measurable (sectorQuantizer2D r N) := by
  by_cases hN : 0 < N
  · have heq : sectorQuantizer2D r N =
        fun z => if r ≤ ‖z‖ then sectorBin2D r N (bestSectorBin (r := r) hN z) else 0 := by
      ext z
      simp [sectorQuantizer2D_def, hN]
    rw [heq]
    refine Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet ?_
      measurable_const
    exact (measurable_from_top (f := sectorBin2D r N)).comp (measurable_bestSectorBin hN)
  · have heq : sectorQuantizer2D r N = fun _ => 0 := by
      ext z
      simp [sectorQuantizer2D_def, hN]
    rw [heq]
    exact measurable_const

/-- `sectorQuantizer2D` takes at most $N + 1$ distinct values, so its range is finite. -/
theorem finite_range_sectorQuantizer2D (r : ℝ) (N : ℕ) :
    (Set.range (sectorQuantizer2D r N)).Finite := by
  refine (Set.Finite.insert 0 (Set.finite_range (sectorBin2D r N))).subset ?_
  rintro _ ⟨z, rfl⟩
  rw [sectorQuantizer2D_def]
  split_ifs
  · exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert _ _

/-- Polar representation of any unit vector in $\mathbb{R}^2$ with angle in $[0, 2\pi]$. -/
private theorem exists_angle_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 2 * Real.pi ∧ u 0 = Real.cos α ∧ u 1 = Real.sin α := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h1
    simpa [Fin.sum_univ_two] using h1.symm
  have hx1 : -1 ≤ u 0 := by nlinarith
  have hx2 : u 0 ≤ 1 := by nlinarith
  set θ₀ := Real.arccos (u 0)
  have hθ0_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg (u 0)
  have hθ0_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi (u 0)
  have hcos_θ₀ : Real.cos θ₀ = u 0 := Real.cos_arccos hx1 hx2
  have hsin_θ₀ : Real.sin θ₀ = |u 1| := by
    rw [Real.sin_arccos]
    have h1 : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ u 1
  · refine ⟨θ₀, hθ0_nonneg, by linarith [Real.pi_pos], hcos_θ₀.symm, ?_⟩
    rw [hsin_θ₀, abs_of_nonneg hy]
  · push Not at hy
    refine ⟨2 * Real.pi - θ₀, by linarith [Real.pi_pos], by linarith, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcos_θ₀]
    · rw [Real.sin_two_pi_sub, hsin_θ₀, abs_of_neg hy, neg_neg]

/-- Angular approximation bound for `sectorQuantizer2D`: every vector outside $B_r$ has angle at
most $\pi / N$ to its quantized bin. -/
theorem angle_sectorQuantizer2D_le {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : r < ‖z‖) :
    InnerProductGeometry.angle z (sectorQuantizer2D r N z) ≤ Real.pi / (N : ℝ) := by
  have hznorm : 0 < ‖z‖ := lt_trans hr hz
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set u : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hznorm.le), inv_mul_cancel₀ hznorm.ne']
  obtain ⟨α, hα0, hα2pi, hu0, hu1⟩ := exists_angle_of_norm_eq_one hu
  have hz_polar : ∀ k : Fin N,
      inner ℝ z (sectorBin2D r N k) = r * ‖z‖ * Real.cos (α - sectorAngle N k) := by
    intro k
    have hz0_eq : z 0 = ‖z‖ * Real.cos α := by
      have : u 0 = ‖z‖⁻¹ * z 0 := rfl
      rw [← hu0, this, mul_inv_cancel_left₀ hznorm.ne']
    have hz1_eq : z 1 = ‖z‖ * Real.sin α := by
      have : u 1 = ‖z‖⁻¹ * z 1 := rfl
      rw [← hu1, this, mul_inv_cancel_left₀ hznorm.ne']
    rw [inner_sectorBin2D, hz0_eq, hz1_eq, Real.cos_sub]
    ring
  set step : ℝ := 2 * Real.pi / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (mul_pos two_pos Real.pi_pos) hNpos
  set m : ℕ := Nat.floor (α / step + 1 / 2)
  have hm_nonneg : 0 ≤ α / step + 1 / 2 := add_nonneg (div_nonneg hα0 hstep_pos.le) (by norm_num)
  have hm_le : (m : ℝ) ≤ α / step + 1 / 2 := Nat.floor_le hm_nonneg
  have hm_lt : α / step + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_N : m ≤ N := by
    have hdiv_le : α / step ≤ (N : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      have : (N : ℝ) * step = 2 * Real.pi := by
        dsimp [step]
        field_simp [hNpos.ne']
      linarith
    have hlt_succ : (m : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_succ)
  have habs_m : |α - 2 * Real.pi * (m : ℝ) / (N : ℝ)| ≤ Real.pi / (N : ℝ) := by
    have h1 : -(1 / 2 : ℝ) ≤ α / step - (m : ℝ) := by linarith
    have h2 : α / step - (m : ℝ) ≤ 1 / 2 := by linarith
    have hmul1 : -(1 / 2 : ℝ) * step ≤ (α / step - (m : ℝ)) * step :=
      mul_le_mul_of_nonneg_right h1 hstep_pos.le
    have hmul2 : (α / step - (m : ℝ)) * step ≤ (1 / 2 : ℝ) * step :=
      mul_le_mul_of_nonneg_right h2 hstep_pos.le
    have hiden : (α / step - (m : ℝ)) * step = α - 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hstep_pos.ne']
      dsimp [step]
      ring
    have hhalf : (1 / 2 : ℝ) * step = Real.pi / (N : ℝ) := by
      dsimp [step]
      ring
    rw [abs_le]
    constructor <;> linarith
  have hex_bin : ∃ k₀ : Fin N,
      Real.cos (Real.pi / (N : ℝ)) ≤ Real.cos (α - sectorAngle N k₀) := by
    have hpi_le : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hN)
    rcases eq_or_lt_of_le hm_le_N with h_eq | hm_lt_N
    · refine ⟨⟨0, hN⟩, ?_⟩
      have h0 : sectorAngle N ⟨0, hN⟩ = 0 := by simp [sectorAngle]
      have habs2pi : |α - 2 * Real.pi| ≤ Real.pi / (N : ℝ) := by
        have hN2pi : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 2 * Real.pi :=
          mul_div_cancel_right₀ _ hNpos.ne'
        rw [h_eq] at habs_m
        simpa [hN2pi] using habs_m
      have hcos2 : Real.cos (Real.pi / (N : ℝ)) ≤ Real.cos |α - 2 * Real.pi| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi_le habs2pi
      rw [h0, sub_zero, ← Real.cos_sub_two_pi α, ← Real.cos_abs (α - 2 * Real.pi)]
      exact hcos2
    · refine ⟨⟨m, hm_lt_N⟩, ?_⟩
      have hcos2 : Real.cos (Real.pi / (N : ℝ)) ≤ Real.cos |α - sectorAngle N ⟨m, hm_lt_N⟩| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi_le habs_m
      rw [← Real.cos_abs (α - sectorAngle N ⟨m, hm_lt_N⟩)]
      exact hcos2
  obtain ⟨k₀, hk₀⟩ := hex_bin
  set kstar := bestSectorBin (r := r) hN z
  have hmax : inner ℝ z (sectorBin2D r N k₀) ≤ inner ℝ z (sectorBin2D r N kstar) :=
    bestSectorBin_max hN z k₀
  rw [hz_polar k₀, hz_polar kstar] at hmax
  have hcos_le : Real.cos (Real.pi / (N : ℝ)) ≤ Real.cos (α - sectorAngle N kstar) :=
    le_trans hk₀ (le_of_mul_le_mul_left hmax (mul_pos hr hznorm))
  rw [sectorQuantizer2D_of_le_norm r hN hz.le]
  set w := sectorBin2D r N kstar
  have hw_norm : ‖w‖ = r := norm_sectorBin2D hr.le N kstar
  have hcos_angle : Real.cos (InnerProductGeometry.angle z w) =
      Real.cos (α - sectorAngle N kstar) := by
    have h1 := inner_eq_mul_cos_angle z w
    rw [real_inner_comm, hz_polar kstar, hw_norm] at h1
    exact mul_left_cancel₀ (mul_pos hr hznorm).ne' h1.symm
  rw [← hcos_angle] at hcos_le
  by_contra hnot
  push Not at hnot
  have hpiN_nonneg : 0 ≤ Real.pi / (N : ℝ) := div_nonneg Real.pi_pos.le hNpos.le
  have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi hpiN_nonneg
    (InnerProductGeometry.angle_le_pi z w) hnot
  linarith

/-- For any $N \ge 5$ and $r > 0$, the two-dimensional $N$-sector quantizer is a radial
quantizer with radius $r$ and angle bound $\pi / N < \pi / 4$. -/
theorem isRadialQuantizer_sectorQuantizer2D {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 5 ≤ N) :
    IsRadialQuantizer (sectorQuantizer2D r N) r (Real.pi / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNcast : (5 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  refine IsRadialQuantizer.ofFiniteRange (measurable_sectorQuantizer2D r N) hr
    (div_nonneg Real.pi_pos.le (by linarith)) ?_ ?_ ?_
    (fun z hz => angle_sectorQuantizer2D_le hr hNpos hz)
    (finite_range_sectorQuantizer2D r N)
  · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  · intro z hz
    have hsat_norm : ‖radialSat r z‖ = r := norm_radialSat_of_lt_norm hr hz
    rw [sectorQuantizer2D_of_le_norm r hNpos hz.le,
      sectorQuantizer2D_of_le_norm r hNpos hsat_norm.ge,
      radialSat_of_lt_norm hz,
      bestSectorBin_smul_of_pos hNpos (div_pos hr (lt_trans hr hz))]
  · intro z hz
    rw [sectorQuantizer2D_of_le_norm r hNpos hz.le, norm_sectorBin2D hr.le]

/-- Specialization of the $N$-sector radial quantizer certificate to $N = 8$ sectors
($\varphi = \pi / 8$). -/
theorem isRadialQuantizer_sectorQuantizer2D_eight {r : ℝ} (hr : 0 < r) :
    IsRadialQuantizer (sectorQuantizer2D r 8) r (Real.pi / 8) := by
  simpa using isRadialQuantizer_sectorQuantizer2D hr (N := 8) (by omega)

end

end Papers.arxiv_1103_4959

end
