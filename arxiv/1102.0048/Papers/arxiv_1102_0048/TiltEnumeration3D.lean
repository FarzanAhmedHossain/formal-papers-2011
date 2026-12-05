module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.TiltSwing3D
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Suboptimality Analysis (Vertex-Vertex and Edge-Vertex)

Formalization of Section 3.4.2's configuration suboptimality analysis for the 3D tilt-and-swing
depth of field problem:
* Suboptimality of `vertex-vertex` and `edge-vertex` contact configurations under the line and
  plane distance conditions (`vertex_vertex_not_localMin`, `edge_vertex_not_localMin`, and
  their `(θ, φ)` angle variants).

## Main declarations

* Vertex-vertex and edge-vertex suboptimality (Section 3.4.2):
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.vvGradVec`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.cross3_nL_vvGradVec_eq_zero_iff`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.cross3_sub_focal_ne_zero_of_line_dist`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.exists_curve_vertex_vertex_deriv_ne_zero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.vertex_vertex_not_localMin`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.vertex_vertex_not_localMin_angles`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.edgeConstraintVec`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.edgeVertexCurve`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.hasDerivAt_edgeVertex_ratio_zero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.deriv_edgeVertex_ratio_zero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.triple_prod_sub_focal_ne_zero_of_plane_dist`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.edge_vertex_not_localMin`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.edge_vertex_not_localMin_angles`.

## Source correspondence

* Section 3.4.2, Eqs. (21)–(22) (`egpaper_for_review.tex`, lines 691–719): vertex-vertex
  and edge-vertex suboptimality curves and non-vanishing directional derivatives.

## Formalization notes

* In Section 3.4.2 (`egpaper_for_review.tex`, lines 698–715), the prose writes "three types of
  possible contact" while listing four (`vertex-vertex`, `edge-vertex`, `edge-edge`, `face-vertex`),
  and line 713 writes `\frac{d}{dt} n(\theta, \phi(t))` rather than
  `\frac{d}{dt} n(\theta(t), \phi(t))`.
* Non-vanishing of the directional derivatives along `γ_vv` and `γ_ev` requires the explicit 3D
  line-distance bound (`hdist`) and plane-distance bound (`hplane`) exceeding `f`
  (`cross3_sub_focal_ne_zero_of_line_dist`, `triple_prod_sub_focal_ne_zero_of_plane_dist`), the 3D
  counterparts of Eq. (15) not stated explicitly in Section 3.4.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

open Papers.arxiv_1102_0048.ViewCamera
open scoped Matrix RealInnerProductSpace

/-! ### Section 3.4.2 — Suboptimality of Vertex-Vertex and Edge-Vertex configurations -/

section Configurations

private lemma hasDerivAt_depthLambda {f : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hγ : HasDerivAt γ v t) (hX2 : X 2 ≠ 0) :
    HasDerivAt (fun s ↦ depthLambda f (γ s) X) (inner ℝ ((1 / X 2) • X) v) t := by
  have h1 : HasDerivAt (fun s ↦ inner ℝ ((1 / X 2) • X) (γ s) - f / X 2)
      (inner ℝ ((1 / X 2) • X) v) t := by
    simpa using ((hasDerivAt_const t ((1 / X 2) • X)).inner ℝ hγ).sub_const (f / X 2)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [depthLambda_def, real_inner_smul_left, real_inner_comm]; field_simp [hX2]

private lemma hasDerivAt_profile_pair {f c : ℝ} {a b : ℝ → ℝ} {a' b' : ℝ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (hsum : a 0 + b 0 ≠ 0) :
    HasDerivAt (fun t ↦ (f / c) * (a t - b t) / (a t + b t))
      ((2 * f / c) * (b 0 * a' - a 0 * b') / (a 0 + b 0) ^ 2) 0 := by
  have hq := ((ha.fun_sub hb).const_mul (f / c)).fun_div (ha.fun_add hb) hsum
  refine hq.congr_deriv ?_
  field_simp [hsum]; ring

private lemma orth3_norm_sq (u v w : EuclideanSpace ℝ (Fin 3))
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) (a b : ℝ) :
    ‖u + a • v + b • w‖ ^ 2 = ‖u‖ ^ 2 + a ^ 2 * ‖v‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huv, huw, hvw,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma eventually_extremum_eq {m : ℕ} {f : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    {S : Finset (Fin m)} {i₀ : Fin m}
    (hγ0 : γ 0 = nL) (hcont : ContinuousAt γ 0)
    (hS : ∀ i ∈ S, ∀ t, depthLambda f (γ t) (X i) = depthLambda f (γ t) (X i₀)) :
    ((∀ l, l ∉ S → depthLambda f nL (X l) < depthLambda f nL (X i₀)) →
      ∀ᶠ t in nhds 0,
        Finset.univ.sup' Finset.univ_nonempty (fun l ↦ depthLambda f (γ t) (X l)) =
          depthLambda f (γ t) (X i₀)) ∧
    ((∀ l, l ∉ S → depthLambda f nL (X i₀) < depthLambda f nL (X l)) →
      ∀ᶠ t in nhds 0,
        Finset.univ.inf' Finset.univ_nonempty (fun l ↦ depthLambda f (γ t) (X l)) =
          depthLambda f (γ t) (X i₀)) := by
  have hcl : ∀ l, ContinuousAt (fun t ↦ depthLambda f (γ t) (X l)) 0 := fun l ↦ by
    simp only [depthLambda_def]
    exact ((continuousAt_const.inner hcont).sub continuousAt_const).div_const _
  constructor <;> intro hstrict
  · have hev : ∀ l, ∀ᶠ t in nhds 0, depthLambda f (γ t) (X l) ≤ depthLambda f (γ t) (X i₀) :=
      fun l ↦ if hl : l ∈ S then Filter.Eventually.of_forall fun t ↦ le_of_eq (hS l hl t) else
        ((hcl l).sub (hcl i₀)).tendsto.eventually (isOpen_Iio.mem_nhds
          (show depthLambda f (γ 0) (X l) - depthLambda f (γ 0) (X i₀) < 0 by
            rw [hγ0]; exact sub_neg.mpr (hstrict l hl))) |>.mono fun _ h ↦ le_of_lt (sub_neg.mp h)
    filter_upwards [(Filter.eventually_all).mpr hev] with t ht
    exact le_antisymm (Finset.sup'_le _ _ fun l _ ↦ ht l)
      (Finset.le_sup' (fun l ↦ depthLambda f (γ t) (X l)) (Finset.mem_univ i₀))
  · have hev : ∀ l, ∀ᶠ t in nhds 0, depthLambda f (γ t) (X i₀) ≤ depthLambda f (γ t) (X l) :=
      fun l ↦ if hl : l ∈ S then Filter.Eventually.of_forall fun t ↦ le_of_eq (hS l hl t).symm else
        ((hcl i₀).sub (hcl l)).tendsto.eventually (isOpen_Iio.mem_nhds
          (show depthLambda f (γ 0) (X i₀) - depthLambda f (γ 0) (X l) < 0 by
            rw [hγ0]; exact sub_neg.mpr (hstrict l hl))) |>.mono fun _ h ↦ le_of_lt (sub_neg.mp h)
    filter_upwards [(Filter.eventually_all).mpr hev] with t ht
    exact le_antisymm (Finset.inf'_le (fun l ↦ depthLambda f (γ t) (X l)) (Finset.mem_univ i₀))
      (Finset.le_inf' _ _ fun l _ ↦ ht l)

private lemma not_isLocalMinOn_of_curve_hasDerivAt {m : ℕ} {f c d : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    (hγ0 : γ 0 = nL) (hnorm : ∀ t, ‖γ t‖ = 1) (hcont : ContinuousAt γ 0)
    (hXf : ∀ l, f < inner ℝ (X l) nL)
    (hderiv : HasDerivAt (fun t ↦ profileN3D f c X (γ t)) d 0) (hd : d ≠ 0) :
    ¬ IsLocalMinOn (profileN3D f c X)
        { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l, f < inner ℝ (X l) n } nL := by
  intro hmin
  have hev : ∀ᶠ t in nhds 0, ∀ l, f < inner ℝ (X l) (γ t) :=
    (Filter.eventually_all).mpr fun l ↦ (continuousAt_const.inner hcont).tendsto.eventually
      (isOpen_Ioi.mem_nhds (show f < inner ℝ (X l) (γ 0) by rw [hγ0]; exact hXf l))
  have htend : Filter.Tendsto γ (nhds 0)
      (nhdsWithin nL { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l, f < inner ℝ (X l) n }) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸ hcont.tendsto, hev.mono fun t ht ↦ ⟨hnorm t, ht⟩⟩
  have hloc : IsLocalMin (fun t ↦ profileN3D f c X (γ t)) 0 :=
    (hγ0 ▸ hmin).comp_of_tendsto (hγ0 ▸ htend)
  exact hd (hloc.hasDerivAt_eq_zero hderiv)

private lemma not_isLocalMinOn_angles_of_curve {m : ℕ} {f c d θ₀ φ₀ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hγ0 : γ 0 = lensNormal θ₀ φ₀) (hnorm : ∀ t, ‖γ t‖ = 1) (hcont : ContinuousAt γ 0)
    (hXf : ∀ l, f < inner ℝ (X l) (lensNormal θ₀ φ₀))
    (hderiv : HasDerivAt (fun t ↦ profileN3D f c X (γ t)) d 0) (hd : d ≠ 0) :
    ¬ IsLocalMinOn (fun p : ℝ × ℝ ↦ profileN3DAngles f c X p.1 p.2)
        { p : ℝ × ℝ | ∀ l, f < inner ℝ (X l) (lensNormal p.1 p.2) } (θ₀, φ₀) := by
  intro hmin
  have hcosθ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo hθ
  have hcosφ : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo hφ
  have hcoord : ∀ j : Fin 3, Continuous (fun n : EuclideanSpace ℝ (Fin 3) ↦ n j) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ)
  set p : ℝ → ℝ × ℝ := fun t ↦ (tiltAngleFromNormal (γ t), swingAngleFromNormal (γ t))
  have htilt0 : tiltAngleFromNormal (γ 0) = θ₀ := by
    rw [hγ0, tiltAngleFromNormal_def, lensNormal_apply_one, Real.arcsin_neg, neg_neg,
      Real.arcsin_sin (le_of_lt hθ.1) (le_of_lt hθ.2)]
  have hp0 : p 0 = (θ₀, φ₀) := by
    refine Prod.ext htilt0 ?_
    change swingAngleFromNormal (γ 0) = φ₀
    rw [swingAngleFromNormal_def, htilt0, hγ0, lensNormal_apply_zero, neg_mul, neg_div,
      mul_div_cancel_right₀ _ (ne_of_gt hcosθ), Real.arcsin_neg, neg_neg,
      Real.arcsin_sin (le_of_lt hφ.1) (le_of_lt hφ.2)]
  have hp_cont : ContinuousAt p 0 := by
    have htilt : ContinuousAt (fun n : EuclideanSpace ℝ (Fin 3) ↦ tiltAngleFromNormal n) (γ 0) :=
      (Real.continuous_arcsin.comp (hcoord 1)).neg.continuousAt
    have hswing : ContinuousAt (fun n : EuclideanSpace ℝ (Fin 3) ↦ swingAngleFromNormal n) (γ 0) :=
      (Real.continuous_arcsin.continuousAt.comp
        ((hcoord 0).continuousAt.div (Real.continuous_cos.continuousAt.comp htilt)
          (by
            change Real.cos (tiltAngleFromNormal (γ 0)) ≠ 0
            rw [htilt0]; exact ne_of_gt hcosθ))).neg
    exact (htilt.comp hcont).prodMk (hswing.comp hcont)
  have hev_γ2 : ∀ᶠ t in nhds 0, 0 < (γ t) 2 :=
    ((hcoord 2).continuousAt.comp hcont).tendsto.eventually
      (isOpen_Ioi.mem_nhds (show 0 < (γ 0) 2 by
        rw [hγ0, lensNormal_apply_two]; exact mul_pos hcosφ hcosθ))
  have hev_eq : ∀ᶠ t in nhds 0, lensNormal (p t).1 (p t).2 = γ t :=
    hev_γ2.mono fun t ht ↦ lensNormal_tilt_swing_eq (hnorm t) ht
  have hev_open : ∀ᶠ t in nhds 0, ∀ l, f < inner ℝ (X l) (lensNormal (p t).1 (p t).2) := by
    have hev_g : ∀ᶠ t in nhds 0, ∀ l, f < inner ℝ (X l) (γ t) :=
      (Filter.eventually_all).mpr fun l ↦ (continuousAt_const.inner hcont).tendsto.eventually
        (isOpen_Ioi.mem_nhds (show f < inner ℝ (X l) (γ 0) by rw [hγ0]; exact hXf l))
    filter_upwards [hev_eq, hev_g] with t hlt hgt l; exact hlt ▸ hgt l
  have htend : Filter.Tendsto p (nhds 0)
      (nhdsWithin (θ₀, φ₀) { q : ℝ × ℝ | ∀ l, f < inner ℝ (X l) (lensNormal q.1 q.2) }) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp0 ▸ hp_cont.tendsto, hev_open⟩
  have hloc : IsLocalMin (fun t ↦ profileN3DAngles f c X (p t).1 (p t).2) 0 :=
    (hp0 ▸ hmin).comp_of_tendsto (hp0 ▸ htend)
  exact hd (hloc.hasDerivAt_eq_zero (hderiv.congr_of_eventuallyEq
    (hev_eq.mono fun t ht ↦ by dsimp only; rw [profileN3DAngles_def, ht])))

/-- Vertex-vertex spherical gradient vector `λ_j (X_i / X_{i,3}) - λ_i (X_j / X_{j,3})`. -/
def vvGradVec (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  depthLambda f nL Xⱼ • ((1 / Xᵢ 2) • Xᵢ) - depthLambda f nL Xᵢ • ((1 / Xⱼ 2) • Xⱼ)

/-- Definitional unfolding of `vvGradVec`. -/
theorem vvGradVec_def (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    vvGradVec f nL Xᵢ Xⱼ =
      depthLambda f nL Xⱼ • ((1 / Xᵢ 2) • Xᵢ) -
        depthLambda f nL Xᵢ • ((1 / Xⱼ 2) • Xⱼ) := rfl

/-- `n_L × vvGradVec f nL Xᵢ Xⱼ = 0` if and only if `Xᵢ - f • n_L` and `Xⱼ - f • n_L` are
collinear (meaning the line `Xᵢ Xⱼ` passes through the focal point `F = f • n_L`). -/
theorem cross3_nL_vvGradVec_eq_zero_iff {f : ℝ} {nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hnL : ‖nL‖ = 1) (hXᵢ2 : Xᵢ 2 ≠ 0) (hXⱼ2 : Xⱼ 2 ≠ 0) (hXᵢf : inner ℝ Xᵢ nL ≠ f) :
    cross3 nL (vvGradVec f nL Xᵢ Xⱼ) = 0 ↔ cross3 (Xᵢ - f • nL) (Xⱼ - f • nL) = 0 := by
  have hYi : inner ℝ nL (Xᵢ - f • nL) = Xᵢ 2 * depthLambda f nL Xᵢ := by
    rw [real_inner_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnL, one_pow, mul_one, depthLambda_def]; field_simp [hXᵢ2]
  have hYj : inner ℝ nL (Xⱼ - f • nL) = Xⱼ 2 * depthLambda f nL Xⱼ := by
    rw [real_inner_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnL, one_pow, mul_one, depthLambda_def]; field_simp [hXⱼ2]
  have hbac : cross3 nL (cross3 (Xᵢ - f • nL) (Xⱼ - f • nL)) =
      (Xᵢ 2 * Xⱼ 2) • vvGradVec f nL Xᵢ Xⱼ -
        (f * (Xⱼ 2 * depthLambda f nL Xⱼ - Xᵢ 2 * depthLambda f nL Xᵢ)) • nL := by
    rw [cross3_cross3, hYj, hYi, vvGradVec_def, depthLambda_def, depthLambda_def]
    ext k; fin_cases k <;> simp <;> field_simp [hXᵢ2, hXⱼ2] <;> ring
  constructor
  · intro h0
    have hnL_ne : nL ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hnL; norm_num at hnL
    have hinner_G : inner ℝ nL (vvGradVec f nL Xᵢ Xⱼ) =
        f * (depthLambda f nL Xⱼ / Xᵢ 2 - depthLambda f nL Xᵢ / Xⱼ 2) := by
      have h1 : inner ℝ nL Xᵢ = Xᵢ 2 * depthLambda f nL Xᵢ + f := by
        rw [real_inner_comm, depthLambda_def]; field_simp [hXᵢ2]; ring
      have h2 : inner ℝ nL Xⱼ = Xⱼ 2 * depthLambda f nL Xⱼ + f := by
        rw [real_inner_comm, depthLambda_def]; field_simp [hXⱼ2]; ring
      rw [vvGradVec_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, h1, h2]
      field_simp [hXᵢ2, hXⱼ2]; ring
    have hG_col : vvGradVec f nL Xᵢ Xⱼ = inner ℝ nL (vvGradVec f nL Xᵢ Xⱼ) • nL := by
      have hcc := cross3_cross3 nL nL (vvGradVec f nL Xᵢ Xⱼ)
      rw [h0, real_inner_self_eq_norm_sq, hnL, one_pow, one_smul] at hcc
      have hc0 : cross3 nL (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by ext k; fin_cases k <;> simp
      rw [hc0] at hcc; exact (sub_eq_zero.mp hcc.symm).symm
    have hbac0 : cross3 nL (cross3 (Xᵢ - f • nL) (Xⱼ - f • nL)) = 0 := by
      rw [hbac, hG_col, hinner_G, smul_smul, ← sub_smul]
      have hsc : (Xᵢ 2 * Xⱼ 2) * (f * (depthLambda f nL Xⱼ / Xᵢ 2 -
          depthLambda f nL Xᵢ / Xⱼ 2)) -
          f * (Xⱼ 2 * depthLambda f nL Xⱼ - Xᵢ 2 * depthLambda f nL Xᵢ) = 0 := by
        field_simp [hXᵢ2, hXⱼ2]; ring
      rw [hsc, zero_smul]
    obtain ⟨α, hα⟩ := exists_smul_eq_of_cross3_eq_zero hnL_ne hbac0
    have hdot := inner_cross3_left (Xᵢ - f • nL) (Xⱼ - f • nL)
    rw [hα, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hnL, one_pow, mul_one, mul_eq_zero] at hdot
    rw [hα, hdot.resolve_right (sub_ne_zero.mpr hXᵢf), zero_smul]
  · intro h0
    have hbac0 : (Xᵢ 2 * Xⱼ 2) • vvGradVec f nL Xᵢ Xⱼ -
        (f * (Xⱼ 2 * depthLambda f nL Xⱼ - Xᵢ 2 * depthLambda f nL Xᵢ)) • nL = 0 := by
      rw [← hbac, h0]; ext k; fin_cases k <;> simp
    have hc := congrArg (cross3 nL) hbac0
    have hc0 : cross3 nL (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by ext k; fin_cases k <;> simp
    rw [sub_eq_add_neg, cross3_add_right, cross3_smul_right, ← neg_smul, cross3_smul_right,
      cross3_self, smul_zero, add_zero, hc0, smul_eq_zero] at hc
    exact hc.resolve_left (mul_ne_zero hXᵢ2 hXⱼ2)

/-- If the distance `‖Xᵢ × Xⱼ‖ / ‖Xᵢ - Xⱼ‖` from the origin to the line `Xᵢ Xⱼ` exceeds `f ≥ 0`,
then the focal point `f • n_L` cannot lie on that line: `(Xᵢ - f • n_L) × (Xⱼ - f • n_L) ≠ 0`. -/
theorem cross3_sub_focal_ne_zero_of_line_dist {f : ℝ} {nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 ≤ f) (hnL : ‖nL‖ = 1) (hdist : f < ‖cross3 Xᵢ Xⱼ‖ / ‖Xᵢ - Xⱼ‖) :
    cross3 (Xᵢ - f • nL) (Xⱼ - f • nL) ≠ 0 := by
  have hnorm_pos : 0 < ‖Xᵢ - Xⱼ‖ := lt_of_le_of_ne (norm_nonneg _)
    (fun h0 ↦ by rw [← h0, div_zero] at hdist; linarith)
  intro h0
  have hexp : cross3 (Xᵢ - f • nL) (Xⱼ - f • nL) = cross3 Xᵢ Xⱼ + f • cross3 nL (Xᵢ - Xⱼ) := by
    ext k; fin_cases k <;> simp <;> ring
  rw [hexp, add_eq_zero_iff_eq_neg] at h0
  have hnorm_eq : ‖cross3 Xᵢ Xⱼ‖ = f * ‖cross3 nL (Xᵢ - Xⱼ)‖ := by
    rw [h0, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf]
  have hlag := norm_cross3_sq_add_inner_sq nL (Xᵢ - Xⱼ)
  rw [hnL, one_pow, one_mul] at hlag
  have hle : ‖cross3 nL (Xᵢ - Xⱼ)‖ ≤ ‖Xᵢ - Xⱼ‖ := by
    have hsq : ‖cross3 nL (Xᵢ - Xⱼ)‖ ^ 2 ≤ ‖Xᵢ - Xⱼ‖ ^ 2 := by
      linarith [sq_nonneg (inner ℝ nL (Xᵢ - Xⱼ))]
    nlinarith [norm_nonneg (cross3 nL (Xᵢ - Xⱼ)), norm_nonneg (Xᵢ - Xⱼ)]
  have hlt := (lt_div_iff₀ hnorm_pos).mp hdist; nlinarith

/-- Under a vertex-vertex contact configuration and the pairwise line-distance condition, there
exists a smooth unit-sphere curve `γ_vv` through `n_L` along which `profileN3D` has strictly
nonzero derivative at `t = 0`. -/
theorem exists_curve_vertex_vertex_deriv_ne_zero {m : ℕ} {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {nL : EuclideanSpace ℝ (Fin 3)} {i j : Fin m}
    (hf : 0 < f) (hc : 0 < c) (hnL : ‖nL‖ = 1)
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) nL)
    (hmax : ∀ l, l ≠ i → depthLambda f nL (X l) < depthLambda f nL (X i))
    (hmin : ∀ l, l ≠ j → depthLambda f nL (X j) < depthLambda f nL (X l))
    (hdist : f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d : ℝ),
      γ 0 = nL ∧ (∀ t, ‖γ t‖ = 1) ∧ Continuous γ ∧
      HasDerivAt (fun t ↦ profileN3D f c X (γ t)) d 0 ∧ d ≠ 0 := by
  set G := vvGradVec f nL (X i) (X j)
  have hcross_ne : cross3 nL G ≠ 0 := by
    rw [ne_eq, cross3_nL_vvGradVec_eq_zero_iff hnL (ne_of_gt (hX2 i)) (ne_of_gt (hX2 j))
      (ne_of_gt (hXf i))]
    exact cross3_sub_focal_ne_zero_of_line_dist (le_of_lt hf) hnL hdist
  set w₀ := G - inner ℝ nL G • nL
  have hlag := norm_cross3_sq_add_inner_sq nL G; rw [hnL, one_pow, one_mul] at hlag
  have hw₀_sq : ‖w₀‖ ^ 2 = ‖cross3 nL G‖ ^ 2 := by
    have hcalc : ‖w₀‖ ^ 2 = ‖G‖ ^ 2 - inner ℝ nL G ^ 2 := by
      have hcomm : inner ℝ G nL = inner ℝ nL G := real_inner_comm nL G
      have hsub := norm_sub_sq_real G (inner ℝ nL G • nL)
      rw [real_inner_smul_right, hcomm, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hnL, one_pow, mul_one] at hsub
      dsimp only [w₀]; linarith
    linarith
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ hcross_ne <| by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hw₀_sq, h0, norm_zero, sq_eq_zero_iff]
  set w := (1 / ‖w₀‖) • w₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hw₀_pos)),
      one_div, inv_mul_cancel₀ (ne_of_gt hw₀_pos)]
  have hnLw : inner ℝ nL w = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hnL, one_pow, mul_one, sub_self, mul_zero]
  have hGw : inner ℝ G w = ‖w₀‖ := by
    have h1 : inner ℝ G w₀ = ‖w₀‖ ^ 2 := by
      have hcomm : inner ℝ G nL = inner ℝ nL G := real_inner_comm nL G
      have hexp : inner ℝ G w₀ = inner ℝ G G - inner ℝ nL G * inner ℝ G nL := by
        rw [show w₀ = G - inner ℝ nL G • nL from rfl, inner_sub_right, real_inner_smul_right]
      rw [hexp, real_inner_self_eq_norm_sq G, hcomm]
      have hcalc : ‖w₀‖ ^ 2 = ‖G‖ ^ 2 - inner ℝ nL G ^ 2 := by
        have hsub := norm_sub_sq_real G (inner ℝ nL G • nL)
        rw [real_inner_smul_right, hcomm, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hnL, one_pow, mul_one] at hsub
        dsimp only [w₀]; linarith
      linarith
    rw [real_inner_smul_right, h1, one_div, inv_mul_eq_div, sq,
      mul_div_cancel_right₀ _ (ne_of_gt hw₀_pos)]
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.cos t • nL + Real.sin t • w
  have hγ0 : γ 0 = nL := by simp [γ]
  have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t ↦ by
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      have h3 := orth3_norm_sq (0 : EuclideanSpace ℝ (Fin 3)) nL w
        (inner_zero_left _) (inner_zero_left _) hnLw (Real.cos t) (Real.sin t)
      simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        hnL, one_pow, mul_one, hw_norm] at h3
      change ‖Real.cos t • nL + Real.sin t • w‖ ^ 2 = 1
      rw [h3]; exact Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg (γ t)]
  have hγ_cont : Continuous γ :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hγ_deriv : HasDerivAt γ w 0 := by
    have h :=
      ((Real.hasDerivAt_cos 0).smul_const nL).fun_add ((Real.hasDerivAt_sin 0).smul_const w)
    refine h.congr_deriv ?_
    simp [Real.sin_zero, Real.cos_zero]
  have hsup := (eventually_extremum_eq (S := ({i} : Finset (Fin m))) hγ0 hγ_cont.continuousAt
    (fun l hl t ↦ by rw [Finset.mem_singleton.mp hl])).1
    (fun l hl ↦ hmax l (Finset.mem_singleton.not.mp hl))
  have hinf := (eventually_extremum_eq (S := ({j} : Finset (Fin m))) hγ0 hγ_cont.continuousAt
    (fun l hl t ↦ by rw [Finset.mem_singleton.mp hl])).2
    (fun l hl ↦ hmin l (Finset.mem_singleton.not.mp hl))
  have ha := hasDerivAt_depthLambda (f := f) hγ_deriv (ne_of_gt (hX2 i))
  have hb := hasDerivAt_depthLambda (f := f) hγ_deriv (ne_of_gt (hX2 j))
  have hlamᵢ_pos : 0 < depthLambda f nL (X i) := div_pos (sub_pos.mpr (hXf i)) (hX2 i)
  have hlamⱼ_pos : 0 < depthLambda f nL (X j) := div_pos (sub_pos.mpr (hXf j)) (hX2 j)
  have hq := hasDerivAt_profile_pair (f := f) (c := c) ha hb
    (by rw [hγ0]; exact ne_of_gt (add_pos hlamᵢ_pos hlamⱼ_pos))
  have hev_prof : (fun t ↦ profileN3D f c X (γ t)) =ᶠ[nhds 0]
      (fun t ↦ (f / c) * (depthLambda f (γ t) (X i) - depthLambda f (γ t) (X j)) /
        (depthLambda f (γ t) (X i) + depthLambda f (γ t) (X j))) := by
    filter_upwards [hsup, hinf] with t ht1 ht2; rw [profileN3D_def, ht1, ht2]
  have hnum : depthLambda f (γ 0) (X j) * inner ℝ ((1 / (X i) 2) • X i) w -
      depthLambda f (γ 0) (X i) * inner ℝ ((1 / (X j) 2) • X j) w = ‖w₀‖ := by
    rw [hγ0, ← hGw]; dsimp only [G]
    rw [vvGradVec_def, inner_sub_left]
    simp only [real_inner_smul_left]
  refine ⟨γ, _, hγ0, hγ_norm, hγ_cont, hq.congr_of_eventuallyEq hev_prof, ?_⟩
  rw [hnum, hγ0]
  exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hf))
    (ne_of_gt hc)) (ne_of_gt hw₀_pos)) (pow_ne_zero 2 (ne_of_gt (add_pos hlamᵢ_pos hlamⱼ_pos)))

/-- Vertex-vertex suboptimality on `S²`: a strict vertex-vertex contact configuration satisfying the
pairwise line-distance condition cannot be a local minimizer of `profileN3D`. -/
theorem vertex_vertex_not_localMin {m : ℕ} {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {nL : EuclideanSpace ℝ (Fin 3)} {i j : Fin m}
    (hf : 0 < f) (hc : 0 < c) (hnL : ‖nL‖ = 1)
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) nL)
    (hmax : ∀ l, l ≠ i → depthLambda f nL (X l) < depthLambda f nL (X i))
    (hmin : ∀ l, l ≠ j → depthLambda f nL (X j) < depthLambda f nL (X l))
    (hdist : f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖) :
    ¬ IsLocalMinOn (profileN3D f c X)
        { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l, f < inner ℝ (X l) n } nL := by
  obtain ⟨γ, d, hγ0, hnorm, hcont, hderiv, hd⟩ :=
    exists_curve_vertex_vertex_deriv_ne_zero hf hc hnL hX2 hXf hmax hmin hdist
  exact not_isLocalMinOn_of_curve_hasDerivAt hγ0 hnorm hcont.continuousAt hXf hderiv hd

/-- Vertex-vertex suboptimality in tilt/swing angles `(θ, φ) ∈ (-π/2, π/2)²`. -/
theorem vertex_vertex_not_localMin_angles {m : ℕ} {f c θ₀ φ₀ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)] {i j : Fin m}
    (hf : 0 < f) (hc : 0 < c)
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) (lensNormal θ₀ φ₀))
    (hmax : ∀ l, l ≠ i → depthLambda f (lensNormal θ₀ φ₀) (X l) <
      depthLambda f (lensNormal θ₀ φ₀) (X i))
    (hmin : ∀ l, l ≠ j → depthLambda f (lensNormal θ₀ φ₀) (X j) <
      depthLambda f (lensNormal θ₀ φ₀) (X l))
    (hdist : f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖) :
    ¬ IsLocalMinOn (fun p : ℝ × ℝ ↦ profileN3DAngles f c X p.1 p.2)
        { p : ℝ × ℝ | ∀ l, f < inner ℝ (X l) (lensNormal p.1 p.2) } (θ₀, φ₀) := by
  obtain ⟨γ, d, hγ0, hnorm, hcont, hderiv, hd⟩ := exists_curve_vertex_vertex_deriv_ne_zero
    hf hc (norm_lensNormal θ₀ φ₀) hX2 hXf hmax hmin hdist
  exact not_isLocalMinOn_angles_of_curve hθ hφ hγ0 hnorm hcont.continuousAt hXf hderiv hd

/-- Equal-depth constraint vector `X_i / X_{i,3} - X_j / X_{j,3}` in the `(X_1, X_2)` plane. -/
def edgeConstraintVec (Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Xᵢ 2) • Xᵢ - (1 / Xⱼ 2) • Xⱼ

/-- Definitional unfolding of `edgeConstraintVec`. -/
theorem edgeConstraintVec_def (Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    edgeConstraintVec Xᵢ Xⱼ = (1 / Xᵢ 2) • Xᵢ - (1 / Xⱼ 2) • Xⱼ := rfl

@[simp]
theorem edgeConstraintVec_apply_two {Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hXᵢ2 : Xᵢ 2 ≠ 0) (hXⱼ2 : Xⱼ 2 ≠ 0) : edgeConstraintVec Xᵢ Xⱼ 2 = 0 := by
  simp only [edgeConstraintVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hXᵢ2, hXⱼ2]; ring

/-- Difference of `depthLambda` values as an affine linear functional of `n_L`. -/
theorem depthLambda_sub_depthLambda_eq (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    depthLambda f nL Xᵢ - depthLambda f nL Xⱼ =
      inner ℝ (edgeConstraintVec Xᵢ Xⱼ) nL - (f / Xᵢ 2 - f / Xⱼ 2) := by
  rw [depthLambda_def, depthLambda_def, edgeConstraintVec_def, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]; ring

/-- Explicit unit-sphere curve `γ_ev(t)` preserving the edge equal-depth constraint
`depthLambda f (γ_ev t) Xᵢ = depthLambda f (γ_ev t) Xⱼ`. -/
def edgeVertexCurve (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := edgeConstraintVec Xᵢ Xⱼ
  let rhs := f / Xᵢ 2 - f / Xⱼ 2
  let nPar := (rhs / ‖w‖ ^ 2) • w
  nPar + Real.cos t • (nL - nPar) + Real.sin t • ((1 / ‖w‖) • cross3 nL w)

/-- Definitional unfolding of `edgeVertexCurve`. -/
theorem edgeVertexCurve_def (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    edgeVertexCurve f nL Xᵢ Xⱼ t =
      let w := edgeConstraintVec Xᵢ Xⱼ
      let rhs := f / Xᵢ 2 - f / Xⱼ 2
      let nPar := (rhs / ‖w‖ ^ 2) • w
      nPar + Real.cos t • (nL - nPar) + Real.sin t • ((1 / ‖w‖) • cross3 nL w) := rfl

@[simp]
theorem edgeVertexCurve_zero (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    edgeVertexCurve f nL Xᵢ Xⱼ 0 = nL := by
  simp only [edgeVertexCurve_def, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    add_sub_cancel]

/-- `edgeVertexCurve f nL Xᵢ Xⱼ` is continuous in `t`. -/
theorem continuous_edgeVertexCurve (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (edgeVertexCurve f nL Xᵢ Xⱼ) :=
  (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const)

/-- `edgeVertexCurve f nL Xᵢ Xⱼ` remains on the unit sphere `S²` for all `t`. -/
theorem norm_edgeVertexCurve {f : ℝ} {nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hnL : ‖nL‖ = 1) (hw : edgeConstraintVec Xᵢ Xⱼ ≠ 0)
    (heq : depthLambda f nL Xᵢ = depthLambda f nL Xⱼ) (t : ℝ) :
    ‖edgeVertexCurve f nL Xᵢ Xⱼ t‖ = 1 := by
  set w := edgeConstraintVec Xᵢ Xⱼ; set rhs := f / Xᵢ 2 - f / Xⱼ 2
  set T := cross3 nL w; set nPar := (rhs / ‖w‖ ^ 2) • w; set nPerp := nL - nPar
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hrhs : inner ℝ w nL = rhs := by
    have h := depthLambda_sub_depthLambda_eq f nL Xᵢ Xⱼ; rw [heq, sub_self] at h; linarith
  have hnLw : inner ℝ nL w = rhs := by rw [real_inner_comm]; exact hrhs
  have h1 : inner ℝ w nPerp = 0 := by
    rw [show nPerp = nL - nPar from rfl, inner_sub_right, hrhs,
      show nPar = (rhs / ‖w‖ ^ 2) • w from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero 2 hw_ne]; ring
  have hpar_perp : inner ℝ nPar nPerp = 0 := by
    rw [show nPar = (rhs / ‖w‖ ^ 2) • w from rfl, real_inner_smul_left, h1, mul_zero]
  have hpar_T : inner ℝ nPar ((1 / ‖w‖) • T) = 0 := by
    rw [show nPar = (rhs / ‖w‖ ^ 2) • w from rfl, real_inner_smul_left, real_inner_smul_right,
      show T = cross3 nL w from rfl, inner_cross3_right, mul_zero, mul_zero]
  have hperp_T : inner ℝ nPerp ((1 / ‖w‖) • T) = 0 := by
    rw [real_inner_smul_right, show nPerp = nL - nPar from rfl, inner_sub_left,
      show T = cross3 nL w from rfl, inner_cross3_left, zero_sub,
      show nPar = (rhs / ‖w‖ ^ 2) • w from rfl, real_inner_smul_left, inner_cross3_right,
      mul_zero, neg_zero, mul_zero]
  have hnL_sq : ‖nPar‖ ^ 2 + ‖nPerp‖ ^ 2 = 1 := by
    have hadd := norm_add_sq_real nPar nPerp
    rw [add_sub_cancel, hnL, one_pow, hpar_perp, mul_zero, add_zero] at hadd; exact hadd.symm
  have hT_norm : ‖(1 / ‖w‖) • T‖ ^ 2 = ‖nPerp‖ ^ 2 := by
    have hlag := norm_cross3_sq_add_inner_sq nL w; rw [hnL, one_pow, one_mul, hnLw] at hlag
    have hnPar_sq : ‖nPar‖ ^ 2 = rhs ^ 2 / ‖w‖ ^ 2 := by
      rw [show nPar = (rhs / ‖w‖ ^ 2) • w from rfl, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, div_pow]; field_simp [hw_ne]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow,
      show ‖T‖ ^ 2 = ‖w‖ ^ 2 - rhs ^ 2 by linarith,
      show ‖nPerp‖ ^ 2 = 1 - rhs ^ 2 / ‖w‖ ^ 2 by linarith]
    field_simp [hw_ne]
  have hsq : ‖edgeVertexCurve f nL Xᵢ Xⱼ t‖ ^ 2 = 1 := by
    rw [edgeVertexCurve_def]
    change ‖nPar + Real.cos t • nPerp + Real.sin t • ((1 / ‖w‖) • T)‖ ^ 2 = 1
    rw [orth3_norm_sq nPar nPerp ((1 / ‖w‖) • T) hpar_perp hpar_T hperp_T, hT_norm]
    linear_combination (Real.cos_sq_add_sin_sq t) * ‖nPerp‖ ^ 2 + hnL_sq
  nlinarith [norm_nonneg (edgeVertexCurve f nL Xᵢ Xⱼ t)]

/-- `edgeVertexCurve f nL Xᵢ Xⱼ t` satisfies `depthLambda f (γ t) Xᵢ = depthLambda f (γ t) Xⱼ`
for every `t : ℝ` when `depthLambda f nL Xᵢ = depthLambda f nL Xⱼ`. -/
theorem depthLambda_edgeVertexCurve_eq {f : ℝ} {nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hw : edgeConstraintVec Xᵢ Xⱼ ≠ 0) (heq : depthLambda f nL Xᵢ = depthLambda f nL Xⱼ)
    (t : ℝ) :
    depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xᵢ =
      depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xⱼ := by
  have hw_ne : ‖edgeConstraintVec Xᵢ Xⱼ‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hrhs : inner ℝ (edgeConstraintVec Xᵢ Xⱼ) nL = f / Xᵢ 2 - f / Xⱼ 2 := by
    have h := depthLambda_sub_depthLambda_eq f nL Xᵢ Xⱼ; rw [heq, sub_self] at h; linarith
  rw [← sub_eq_zero, depthLambda_sub_depthLambda_eq, edgeVertexCurve_def]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_cross3_right, hrhs]
  field_simp [pow_ne_zero 2 hw_ne]; ring

/-- Derivative of `edgeVertexCurve f nL Xᵢ Xⱼ` at `t = 0`. -/
theorem hasDerivAt_edgeVertexCurve_zero (f : ℝ) (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (edgeVertexCurve f nL Xᵢ Xⱼ)
      ((1 / ‖edgeConstraintVec Xᵢ Xⱼ‖) • cross3 nL (edgeConstraintVec Xᵢ Xⱼ)) 0 := by
  set w := edgeConstraintVec Xᵢ Xⱼ
  set nPar := ((f / Xᵢ 2 - f / Xⱼ 2) / ‖w‖ ^ 2) • w
  have h1 := ((hasDerivAt_const 0 nPar).fun_add
    ((Real.hasDerivAt_cos 0).smul_const (nL - nPar))).fun_add
    ((Real.hasDerivAt_sin 0).smul_const ((1 / ‖w‖) • cross3 nL w))
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp

private lemma edgeVertex_cross_expand (nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)) :
    cross3 nL (edgeConstraintVec Xᵢ Xⱼ) =
      (1 / Xᵢ 2) • cross3 nL Xᵢ - (1 / Xⱼ 2) • cross3 nL Xⱼ := by
  rw [edgeConstraintVec_def, sub_eq_add_neg, cross3_add_right, ← neg_smul, cross3_smul_right,
    cross3_smul_right, sub_eq_add_neg, neg_smul]

/-- Exact determinant derivative identity along the edge-vertex curve `γ_ev`:
`(d/dt)|_{t=0} (λ_i(γ_ev(t)) / λ_k(γ_ev(t)))` equals
`⟨X_i - f n_L, (X_j - f n_L) × (X_k - f n_L)⟩ / (‖w‖ X_{i,3} X_{j,3} X_{k,3} λ_k²)`. -/
theorem hasDerivAt_edgeVertex_ratio_zero {f : ℝ} {nL Xᵢ Xⱼ Xₖ : EuclideanSpace ℝ (Fin 3)}
    (hnL : ‖nL‖ = 1) (hXᵢ2 : Xᵢ 2 ≠ 0) (hXⱼ2 : Xⱼ 2 ≠ 0) (hXₖ2 : Xₖ 2 ≠ 0)
    (hw : edgeConstraintVec Xᵢ Xⱼ ≠ 0) (heq : depthLambda f nL Xᵢ = depthLambda f nL Xⱼ)
    (hlamₖ : depthLambda f nL Xₖ ≠ 0) :
    HasDerivAt (fun t ↦ depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xᵢ /
        depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xₖ)
      (inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) /
        (‖edgeConstraintVec Xᵢ Xⱼ‖ * Xᵢ 2 * Xⱼ 2 * Xₖ 2 * depthLambda f nL Xₖ ^ 2)) 0 := by
  set w := edgeConstraintVec Xᵢ Xⱼ
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hγ_deriv := hasDerivAt_edgeVertexCurve_zero f nL Xᵢ Xⱼ
  have hdiv := (hasDerivAt_depthLambda (f := f) hγ_deriv hXᵢ2).fun_div
    (hasDerivAt_depthLambda (f := f) hγ_deriv hXₖ2) (by simpa using hlamₖ)
  refine hdiv.congr_deriv ?_
  rw [edgeVertexCurve_zero]
  have htri : inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) =
      (inner ℝ Xᵢ nL - f) * inner ℝ nL (cross3 Xⱼ Xₖ) +
      (inner ℝ Xⱼ nL - f) * inner ℝ nL (cross3 Xₖ Xᵢ) +
      (inner ℝ Xₖ nL - f) * inner ℝ nL (cross3 Xᵢ Xⱼ) := by
    have hexp : inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) =
        inner ℝ Xᵢ (cross3 Xⱼ Xₖ) - f * (inner ℝ nL (cross3 Xⱼ Xₖ) +
          inner ℝ nL (cross3 Xₖ Xᵢ) + inner ℝ nL (cross3 Xᵢ Xⱼ)) := by
      rw [inner_euclid3, inner_euclid3, inner_euclid3, inner_euclid3, inner_euclid3]
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
    rw [hexp, triple_prod_expand_unit hnL Xᵢ Xⱼ Xₖ, real_inner_comm Xᵢ nL,
      real_inner_comm Xⱼ nL, real_inner_comm Xₖ nL]; ring
  have ha' : inner ℝ ((1 / Xᵢ 2) • Xᵢ) ((1 / ‖w‖) • cross3 nL w) =
      inner ℝ nL (cross3 Xᵢ Xⱼ) / (‖w‖ * Xᵢ 2 * Xⱼ 2) := by
    rw [real_inner_smul_left, real_inner_smul_right, edgeVertex_cross_expand, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_cross3_cyclic Xᵢ nL Xᵢ, cross3_self,
      inner_zero_right, mul_zero, zero_sub, inner_cross3_cyclic Xᵢ nL Xⱼ,
      ← neg_eq_iff_eq_neg.mpr (cross3_antisymm Xᵢ Xⱼ), inner_neg_right]
    field_simp [hw_ne, hXᵢ2, hXⱼ2]
  have hb' : inner ℝ ((1 / Xₖ 2) • Xₖ) ((1 / ‖w‖) • cross3 nL w) =
      -(inner ℝ nL (cross3 Xⱼ Xₖ) / (‖w‖ * Xⱼ 2 * Xₖ 2) +
        inner ℝ nL (cross3 Xₖ Xᵢ) / (‖w‖ * Xᵢ 2 * Xₖ 2)) := by
    rw [real_inner_smul_left, real_inner_smul_right, edgeVertex_cross_expand, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_cross3_cyclic Xₖ nL Xᵢ,
      inner_cross3_cyclic Xₖ nL Xⱼ, cross3_antisymm Xᵢ Xₖ, cross3_antisymm Xⱼ Xₖ,
      inner_neg_right, inner_neg_right]
    field_simp [hw_ne, hXᵢ2, hXⱼ2, hXₖ2]; ring
  rw [ha', hb', htri,
    show inner ℝ Xᵢ nL - f = Xᵢ 2 * depthLambda f nL Xᵢ by rw [depthLambda_def]; field_simp [hXᵢ2],
    show inner ℝ Xⱼ nL - f = Xⱼ 2 * depthLambda f nL Xᵢ by
      rw [heq, depthLambda_def]; field_simp [hXⱼ2],
    show inner ℝ Xₖ nL - f = Xₖ 2 * depthLambda f nL Xₖ by rw [depthLambda_def]; field_simp [hXₖ2]]
  field_simp [hw_ne, hXᵢ2, hXⱼ2, hXₖ2, hlamₖ]; ring

/-- `deriv` form of the edge-vertex ratio derivative identity at `t = 0`. -/
theorem deriv_edgeVertex_ratio_zero {f : ℝ} {nL Xᵢ Xⱼ Xₖ : EuclideanSpace ℝ (Fin 3)}
    (hnL : ‖nL‖ = 1) (hXᵢ2 : Xᵢ 2 ≠ 0) (hXⱼ2 : Xⱼ 2 ≠ 0) (hXₖ2 : Xₖ 2 ≠ 0)
    (hw : edgeConstraintVec Xᵢ Xⱼ ≠ 0) (heq : depthLambda f nL Xᵢ = depthLambda f nL Xⱼ)
    (hlamₖ : depthLambda f nL Xₖ ≠ 0) :
    deriv (fun t ↦ depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xᵢ /
        depthLambda f (edgeVertexCurve f nL Xᵢ Xⱼ t) Xₖ) 0 =
      inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) /
        (‖edgeConstraintVec Xᵢ Xⱼ‖ * Xᵢ 2 * Xⱼ 2 * Xₖ 2 * depthLambda f nL Xₖ ^ 2) :=
  (hasDerivAt_edgeVertex_ratio_zero hnL hXᵢ2 hXⱼ2 hXₖ2 hw heq hlamₖ).deriv

/-- If the distance from the origin to the plane `aff(Xᵢ, Xⱼ, Xₖ)` exceeds `f ≥ 0`, then the
focal point `f • n_L` does not lie on that plane and `edgeConstraintVec Xᵢ Xⱼ ≠ 0`. -/
theorem triple_prod_sub_focal_ne_zero_of_plane_dist {f : ℝ}
    {nL Xᵢ Xⱼ Xₖ : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 ≤ f) (hnL : ‖nL‖ = 1) (hXⱼ2 : Xⱼ 2 ≠ 0)
    (hdist : f < |inner ℝ Xᵢ (cross3 (Xⱼ - Xᵢ) (Xₖ - Xᵢ))| / ‖cross3 (Xⱼ - Xᵢ) (Xₖ - Xᵢ)‖) :
    inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) ≠ 0 ∧
      edgeConstraintVec Xᵢ Xⱼ ≠ 0 := by
  set N := cross3 (Xⱼ - Xᵢ) (Xₖ - Xᵢ)
  have hN_pos : 0 < ‖N‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [show N = 0 from h0, norm_zero, div_zero] at hdist; linarith
  have hdet_ne : inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) ≠ 0 := by
    intro h0
    have hexp : inner ℝ (Xᵢ - f • nL) (cross3 (Xⱼ - f • nL) (Xₖ - f • nL)) =
        inner ℝ Xᵢ N - f * inner ℝ nL N := by
      rw [inner_euclid3, inner_euclid3, inner_euclid3]
      simp [N, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
    rw [hexp, sub_eq_zero] at h0
    have hcs := abs_real_inner_le_norm nL N; rw [hnL, one_mul] at hcs
    have hlt := (lt_div_iff₀ hN_pos).mp hdist
    have habs : |inner ℝ Xᵢ N| = f * |inner ℝ nL N| := by rw [h0, abs_mul, abs_of_nonneg hf]
    nlinarith
  have hw_ne : edgeConstraintVec Xᵢ Xⱼ ≠ 0 := by
    intro hw0
    have hcol : Xⱼ = (Xⱼ 2 / Xᵢ 2) • Xᵢ := by
      have h := congrArg (fun v ↦ (-Xⱼ 2) • v) hw0
      rw [edgeConstraintVec_def, smul_sub, smul_smul, smul_smul, smul_zero, sub_eq_zero,
        show (-Xⱼ 2 * (1 / Xᵢ 2)) • Xᵢ = -((Xⱼ 2 / Xᵢ 2) • Xᵢ) by rw [← neg_smul]; congr 1; ring,
        show (-Xⱼ 2 * (1 / Xⱼ 2)) • Xⱼ = -Xⱼ by
          rw [show -Xⱼ 2 * (1 / Xⱼ 2) = -1 by field_simp [hXⱼ2], neg_one_smul],
        neg_inj] at h
      exact h.symm
    have hzero : inner ℝ Xᵢ N = 0 := by
      dsimp only [N]; rw [hcol, inner_euclid3]
      simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hzero, abs_zero, zero_div] at hdist; linarith
  exact ⟨hdet_ne, hw_ne⟩

private lemma exists_curve_edge_vertex_deriv_ne_zero {m : ℕ} {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {nL : EuclideanSpace ℝ (Fin 3)} {i j k : Fin m}
    (hf : 0 < f) (hc : 0 < c) (hnL : ‖nL‖ = 1)
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) nL)
    (heq : depthLambda f nL (X i) = depthLambda f nL (X j))
    (hcfg : (∀ l, l ≠ i → l ≠ j → depthLambda f nL (X l) < depthLambda f nL (X i)) ∧
        (∀ l, l ≠ k → depthLambda f nL (X k) < depthLambda f nL (X l)) ∨
      (∀ l, l ≠ i → l ≠ j → depthLambda f nL (X i) < depthLambda f nL (X l)) ∧
        (∀ l, l ≠ k → depthLambda f nL (X l) < depthLambda f nL (X k)))
    (hdist : f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
      ‖cross3 (X j - X i) (X k - X i)‖) :
    ∃ d : ℝ,
      HasDerivAt (fun t ↦ profileN3D f c X (edgeVertexCurve f nL (X i) (X j) t)) d 0 ∧ d ≠ 0 := by
  obtain ⟨hdet_ne, hw_ne⟩ := triple_prod_sub_focal_ne_zero_of_plane_dist
    (le_of_lt hf) hnL (ne_of_gt (hX2 j)) hdist
  set γ := edgeVertexCurve f nL (X i) (X j)
  have hγ0 : γ 0 = nL := edgeVertexCurve_zero f nL (X i) (X j)
  have hcont : ContinuousAt γ 0 := (continuous_edgeVertexCurve f nL (X i) (X j)).continuousAt
  have hγ_deriv := hasDerivAt_edgeVertexCurve_zero f nL (X i) (X j)
  have ha := hasDerivAt_depthLambda (f := f) hγ_deriv (ne_of_gt (hX2 i))
  have hk := hasDerivAt_depthLambda (f := f) hγ_deriv (ne_of_gt (hX2 k))
  have hlamᵢ_pos : 0 < depthLambda f nL (X i) := div_pos (sub_pos.mpr (hXf i)) (hX2 i)
  have hlamₖ_pos : 0 < depthLambda f nL (X k) := div_pos (sub_pos.mpr (hXf k)) (hX2 k)
  have hsum_ne : depthLambda f (γ 0) (X i) + depthLambda f (γ 0) (X k) ≠ 0 := by
    rw [hγ0]; exact ne_of_gt (add_pos hlamᵢ_pos hlamₖ_pos)
  have hratio := hasDerivAt_edgeVertex_ratio_zero hnL (ne_of_gt (hX2 i)) (ne_of_gt (hX2 j))
    (ne_of_gt (hX2 k)) hw_ne heq (ne_of_gt hlamₖ_pos)
  set w := edgeConstraintVec (X i) (X j); set v := (1 / ‖w‖) • cross3 nL w
  have hnum_ne : depthLambda f nL (X k) * inner ℝ ((1 / (X i) 2) • X i) v -
      depthLambda f nL (X i) * inner ℝ ((1 / (X k) 2) • X k) v ≠ 0 := by
    have hder_eq := hratio.unique
      (ha.fun_div hk (by rw [edgeVertexCurve_zero]; exact ne_of_gt hlamₖ_pos))
    rw [edgeVertexCurve_zero] at hder_eq
    have hlamk2 : depthLambda f nL (X k) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlamₖ_pos)
    have hrel : depthLambda f nL (X k) * inner ℝ ((1 / (X i) 2) • X i) v -
        depthLambda f nL (X i) * inner ℝ ((1 / (X k) 2) • X k) v =
        inner ℝ (X i - f • nL) (cross3 (X j - f • nL) (X k - f • nL)) /
          (‖w‖ * (X i) 2 * (X j) 2 * (X k) 2) := by
      have h := congrArg (· * depthLambda f nL (X k) ^ 2) hder_eq.symm
      field_simp [hlamk2] at h ⊢; linarith
    rw [hrel]
    exact div_ne_zero hdet_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (norm_ne_zero_iff.mpr hw_ne) (ne_of_gt (hX2 i))) (ne_of_gt (hX2 j))) (ne_of_gt (hX2 k)))
  have hS_eq : ∀ l ∈ ({i, j} : Finset (Fin m)), ∀ t,
      depthLambda f (γ t) (X l) = depthLambda f (γ t) (X i) := fun l hl t ↦ by
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · rfl
    · rw [Finset.mem_singleton.mp hl']; exact (depthLambda_edgeVertexCurve_eq hw_ne heq t).symm
  have hpair := eventually_extremum_eq (X := X) (f := f)
    (S := ({i, j} : Finset (Fin m))) hγ0 hcont hS_eq
  have hk_pair := eventually_extremum_eq (X := X) (f := f)
    (S := ({k} : Finset (Fin m))) hγ0 hcont (fun l hl t ↦ by rw [Finset.mem_singleton.mp hl])
  rcases hcfg with ⟨hmax, hmin⟩ | ⟨hmin, hmax⟩
  · have hev : (fun t ↦ profileN3D f c X (γ t)) =ᶠ[nhds 0]
        (fun t ↦ (f / c) * (depthLambda f (γ t) (X i) - depthLambda f (γ t) (X k)) /
          (depthLambda f (γ t) (X i) + depthLambda f (γ t) (X k))) := by
      filter_upwards [hpair.1 (fun l hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          exact hmax l hl.1 hl.2),
        hk_pair.2 (fun l hl ↦ hmin l (Finset.mem_singleton.not.mp hl))] with t ht1 ht2
      rw [profileN3D_def, ht1, ht2]
    refine ⟨_, (hasDerivAt_profile_pair (f := f) (c := c) ha hk hsum_ne).congr_of_eventuallyEq hev,
      ?_⟩
    rw [edgeVertexCurve_zero]
    exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hf))
      (ne_of_gt hc)) hnum_ne) (pow_ne_zero 2 (ne_of_gt (add_pos hlamᵢ_pos hlamₖ_pos)))
  · have hev : (fun t ↦ profileN3D f c X (γ t)) =ᶠ[nhds 0]
        (fun t ↦ (f / c) * (depthLambda f (γ t) (X k) - depthLambda f (γ t) (X i)) /
          (depthLambda f (γ t) (X k) + depthLambda f (γ t) (X i))) := by
      filter_upwards [hk_pair.1 (fun l hl ↦ hmax l (Finset.mem_singleton.not.mp hl)),
        hpair.2 (fun l hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          exact hmin l hl.1 hl.2)]
        with t ht1 ht2
      rw [profileN3D_def, ht1, ht2]
    refine ⟨_, (hasDerivAt_profile_pair (f := f) (c := c) hk ha
      (by rw [add_comm]; exact hsum_ne)).congr_of_eventuallyEq hev, ?_⟩
    rw [edgeVertexCurve_zero]
    have hnum_ne' : depthLambda f nL (X i) * inner ℝ ((1 / (X k) 2) • X k) v -
        depthLambda f nL (X k) * inner ℝ ((1 / (X i) 2) • X i) v ≠ 0 :=
      fun h0 ↦ hnum_ne (by linarith)
    exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hf))
      (ne_of_gt hc)) hnum_ne') (pow_ne_zero 2 (ne_of_gt (add_pos hlamₖ_pos hlamᵢ_pos)))

/-- Edge-vertex suboptimality on `S²`: an edge-vertex contact configuration satisfying the
triple plane-distance condition cannot be a local minimizer of `profileN3D`. -/
theorem edge_vertex_not_localMin {m : ℕ} {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {nL : EuclideanSpace ℝ (Fin 3)} {i j k : Fin m}
    (hf : 0 < f) (hc : 0 < c) (hnL : ‖nL‖ = 1)
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) nL)
    (heq : depthLambda f nL (X i) = depthLambda f nL (X j))
    (hcfg : (∀ l, l ≠ i → l ≠ j → depthLambda f nL (X l) < depthLambda f nL (X i)) ∧
        (∀ l, l ≠ k → depthLambda f nL (X k) < depthLambda f nL (X l)) ∨
      (∀ l, l ≠ i → l ≠ j → depthLambda f nL (X i) < depthLambda f nL (X l)) ∧
        (∀ l, l ≠ k → depthLambda f nL (X l) < depthLambda f nL (X k)))
    (hdist : f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
      ‖cross3 (X j - X i) (X k - X i)‖) :
    ¬ IsLocalMinOn (profileN3D f c X)
        { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l, f < inner ℝ (X l) n } nL := by
  obtain ⟨d, hderiv, hd⟩ := exists_curve_edge_vertex_deriv_ne_zero hf hc hnL hX2 hXf heq hcfg hdist
  obtain ⟨_, hw_ne⟩ := triple_prod_sub_focal_ne_zero_of_plane_dist
    (le_of_lt hf) hnL (ne_of_gt (hX2 j)) hdist
  exact not_isLocalMinOn_of_curve_hasDerivAt (edgeVertexCurve_zero f nL (X i) (X j))
    (norm_edgeVertexCurve hnL hw_ne heq) (continuous_edgeVertexCurve f nL (X i) (X j)).continuousAt
    hXf hderiv hd

/-- Edge-vertex suboptimality in tilt/swing angles `(θ, φ) ∈ (-π/2, π/2)²`. -/
theorem edge_vertex_not_localMin_angles {m : ℕ} {f c θ₀ φ₀ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)] {i j k : Fin m}
    (hf : 0 < f) (hc : 0 < c)
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hX2 : ∀ l, 0 < (X l) 2) (hXf : ∀ l, f < inner ℝ (X l) (lensNormal θ₀ φ₀))
    (heq : depthLambda f (lensNormal θ₀ φ₀) (X i) = depthLambda f (lensNormal θ₀ φ₀) (X j))
    (hcfg : (∀ l, l ≠ i → l ≠ j → depthLambda f (lensNormal θ₀ φ₀) (X l) <
          depthLambda f (lensNormal θ₀ φ₀) (X i)) ∧
        (∀ l, l ≠ k → depthLambda f (lensNormal θ₀ φ₀) (X k) <
          depthLambda f (lensNormal θ₀ φ₀) (X l)) ∨
      (∀ l, l ≠ i → l ≠ j → depthLambda f (lensNormal θ₀ φ₀) (X i) <
          depthLambda f (lensNormal θ₀ φ₀) (X l)) ∧
        (∀ l, l ≠ k → depthLambda f (lensNormal θ₀ φ₀) (X l) <
          depthLambda f (lensNormal θ₀ φ₀) (X k)))
    (hdist : f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
      ‖cross3 (X j - X i) (X k - X i)‖) :
    ¬ IsLocalMinOn (fun p : ℝ × ℝ ↦ profileN3DAngles f c X p.1 p.2)
        { p : ℝ × ℝ | ∀ l, f < inner ℝ (X l) (lensNormal p.1 p.2) } (θ₀, φ₀) := by
  obtain ⟨d, hderiv, hd⟩ := exists_curve_edge_vertex_deriv_ne_zero
    hf hc (norm_lensNormal θ₀ φ₀) hX2 hXf heq hcfg hdist
  obtain ⟨_, hw_ne⟩ := triple_prod_sub_focal_ne_zero_of_plane_dist
    (le_of_lt hf) (norm_lensNormal θ₀ φ₀) (ne_of_gt (hX2 j)) hdist
  exact not_isLocalMinOn_angles_of_curve hθ hφ
    (edgeVertexCurve_zero f (lensNormal θ₀ φ₀) (X i) (X j))
    (norm_edgeVertexCurve (norm_lensNormal θ₀ φ₀) hw_ne heq)
    (continuous_edgeVertexCurve f (lensNormal θ₀ φ₀) (X i) (X j)).continuousAt
    hXf hderiv hd

end Configurations

end Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

end
