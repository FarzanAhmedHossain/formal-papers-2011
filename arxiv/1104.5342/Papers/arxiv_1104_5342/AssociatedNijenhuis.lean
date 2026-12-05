module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.Preliminaries

/-!
# Associated Nijenhuis Tensor, `𝓕₃ ⊕ 𝓕₇` Characterization, and Curvature-Like Tensors

Formalization of the associated `(0, 3)`-tensor `Ñ` (Eq. (1.6)), its vanishing consequences,
its exact GMG class characterization, the repaired characterization of `𝓕₃ ⊕ 𝓕₇`, and
curvature-like / `φ`-Kähler-type `(0, 4)`-tensors from Section 1 of Marta Teofilova's paper
(`arXiv:1104.5342v1`).

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- **Associated Nijenhuis tensor `Ñ` and `𝓕₃ ⊕ 𝓕₇`**:
  `associatedNijenhuis03`, `contMDiff_associatedNijenhuis03`, `IsAssociatedNijenhuisZero`,
  `IsAssociatedNijenhuisZero.leeFormOmega_eq_zero`,
  `IsAssociatedNijenhuisZero.tensorF_φ_φ_ξ`, `IsAssociatedNijenhuisZero.tensorF_ξ_eq`,
  `isAssociatedNijenhuisZero_iff_isInGMGClassSet`,
  `isAssociatedNijenhuisZero_of_isInGMGClassSet`,
  `isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet`,
  `isAssociatedNijenhuisZero_and_tensorF_skew_ξ_iff_isInGMGClassSet`.
- **Curvature-like and `φ`-Kähler-type `(0, 4)`-tensors**:
  `loweredCurvature`, `IsCurvatureLike`, `IsPhiKahlerType`, `isCurvatureLike_loweredCurvature`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 1 (Preliminaries),
  Eq. (1.6), the `𝓕₃ ⊕ 𝓕₇` remark (`main.tex:194–196`), and curvature-like /
  `φ`-Kähler-type tensor definitions (`main.tex:199–214`).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

open TauCeti TauCeti.Manifold

section AssociatedNijenhuis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The **associated `(0, 3)`-tensor** `Ñ` of `N`:
`Ñ(u, v, w) = F(φ u, v, w) + F(φ v, u, w) - F(u, v, φ w) - F(v, u, φ w)
  + F(u, φ v, ξ) η(w) + F(v, φ u, ξ) η(w)`. -/
def associatedNijenhuis03 (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := LinearMap.toContinuousLinearMap
            { toFun w :=
                S.tensorF x (S.φ x u) v w + S.tensorF x (S.φ x v) u w -
                  S.tensorF x u v (S.φ x w) - S.tensorF x v u (S.φ x w) +
                  S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w +
                  S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w
              map_add' w₁ w₂ := by
                simp only [map_add]; ring
              map_smul' r w := by
                simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' v₁ v₂ := by
            ext w
            simp only [map_add, LinearMap.add_apply, add_apply,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            ring
          map_smul' r v := by
            ext w
            simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              RingHom.id_apply]
            ring }
      map_add' u₁ u₂ := by
        ext v w
        simp only [map_add, LinearMap.add_apply, add_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        ring
      map_smul' r u := by
        ext v w
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply]
        ring }

theorem associatedNijenhuis03_def (x : M) (u v w : TangentSpace I x) :
    associatedNijenhuis03 S x u v w =
      S.tensorF x (S.φ x u) v w + S.tensorF x (S.φ x v) u w -
        S.tensorF x u v (S.φ x w) - S.tensorF x v u (S.φ x w) +
        S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w +
        S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w := by
  simp only [associatedNijenhuis03, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

@[simp, grind =]
theorem associatedNijenhuis03_apply (x : M) (u v w : TangentSpace I x) :
    associatedNijenhuis03 S x u v w =
      S.tensorF x (S.φ x u) v w + S.tensorF x (S.φ x v) u w -
        S.tensorF x u v (S.φ x w) - S.tensorF x v u (S.φ x w) +
        S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w +
        S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w :=
  associatedNijenhuis03_def S x u v w

/-- Symmetry of `Ñ(u, v, w)` in its first two arguments. -/
theorem associatedNijenhuis03_comm_left (x : M) (u v w : TangentSpace I x) :
    associatedNijenhuis03 S x u v w = associatedNijenhuis03 S x v u w := by
  simp only [associatedNijenhuis03_apply]; ring

/-- Smoothness of `associatedNijenhuis03` as a section of the trilinear Hom bundle. -/
theorem contMDiff_associatedNijenhuis03 [T2Space M] :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (associatedNijenhuis03 S x)) :=
  contMDiff_trilinearForm (associatedNijenhuis03 S) fun {X Y Z} hX hY hZ ↦ by
    have h1 := contMDiff_tensorF_apply S (S.contMDiff_φ_apply hX) hY hZ
    have h2 := contMDiff_tensorF_apply S (S.contMDiff_φ_apply hY) hX hZ
    have h3 := contMDiff_tensorF_apply S hX hY (S.contMDiff_φ_apply hZ)
    have h4 := contMDiff_tensorF_apply S hY hX (S.contMDiff_φ_apply hZ)
    have h5 := (contMDiff_tensorF_apply S hX (S.contMDiff_φ_apply hY) S.contMDiff_ξ).mul
      (S.contMDiff_η_apply hZ)
    have h6 := (contMDiff_tensorF_apply S hY (S.contMDiff_φ_apply hX) S.contMDiff_ξ).mul
      (S.contMDiff_η_apply hZ)
    exact (((((h1.add h2).sub h3).sub h4).add h5).add h6).congr fun x ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; rfl

/-- Vanishing of the associated tensor `Ñ`. -/
def IsAssociatedNijenhuisZero : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), associatedNijenhuis03 S x u v w = 0

theorem isAssociatedNijenhuisZero_def :
    IsAssociatedNijenhuisZero S ↔
      ∀ (x : M) (u v w : TangentSpace I x), associatedNijenhuis03 S x u v w = 0 := Iff.rfl

@[simp, grind =]
theorem isAssociatedNijenhuisZero_iff :
    IsAssociatedNijenhuisZero S ↔
      ∀ (x : M) (u v w : TangentSpace I x), associatedNijenhuis03 S x u v w = 0 := Iff.rfl

/-- If `Ñ = 0`, then `ω = 0`. -/
theorem IsAssociatedNijenhuisZero.leeFormOmega_eq_zero
    {S : AlmostContactBMetricStructure I M} (hN : IsAssociatedNijenhuisZero S) (x : M) :
    S.leeFormOmega x = 0 := by
  ext z
  have h0 := hN x (S.ξ x) (S.φ x z) (S.ξ x)
  rw [associatedNijenhuis03_apply, S.φ_ξ, S.φ_apply_φ, S.η_ξ, mul_one] at h0
  simp only [map_zero, LinearMap.zero_apply, map_add, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, add_zero,
    neg_zero] at h0
  rw [S.leeFormOmega_apply, S.tensorF_comm_right x (S.ξ x) (S.ξ x) z, LinearMap.zero_apply]
  linarith

/-- If `Ñ = 0`, then `F(φ u, φ v, ξ) = F(v, u, ξ)`. -/
theorem IsAssociatedNijenhuisZero.tensorF_φ_φ_ξ
    {S : AlmostContactBMetricStructure I M} (hN : IsAssociatedNijenhuisZero S)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) = S.tensorF x v u (S.ξ x) := by
  have hω : ∀ z, S.tensorF x (S.ξ x) z (S.ξ x) = 0 := fun z ↦ by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hN.leeFormOmega_eq_zero x,
      LinearMap.zero_apply]
  have hA : ∀ a b, S.tensorF x (S.φ x a) (S.φ x b) (S.ξ x) +
      S.tensorF x (S.φ x b) (S.φ x a) (S.ξ x) =
      S.tensorF x a b (S.ξ x) + S.tensorF x b a (S.ξ x) := fun a b ↦ by
    have h0 := hN x (S.φ x a) b (S.ξ x)
    rw [associatedNijenhuis03_apply, S.φ_ξ, S.φ_apply_φ, S.η_ξ, mul_one, mul_one] at h0
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, hω, S.tensorF_ξ_ξ, mul_zero, add_zero, map_zero,
      sub_zero] at h0
    linarith
  have hC : ∀ a b, S.tensorF x (S.φ x a) (S.φ x b) (S.ξ x) + S.tensorF x (S.ξ x) a b +
      S.tensorF x a b (S.ξ x) = 0 := fun a b ↦ by
    have h0 := hN x (S.ξ x) a (S.φ x b)
    rw [associatedNijenhuis03_apply, S.φ_ξ, S.η_φ, mul_zero, mul_zero, add_zero, add_zero,
      S.φ_apply_φ, S.tensorF_comm_right x (S.φ x a) (S.ξ x) (S.φ x b)] at h0
    simp only [map_zero, LinearMap.zero_apply, zero_add, map_add, map_neg, map_smul, smul_eq_mul,
      hω, S.tensorF_ξ_ξ, mul_zero, add_zero, S.tensorF_comm_right x a (S.ξ x) b] at h0
    linarith
  have hAuv := hA u v
  have hCuv := hC u v
  have hCvu := hC v u
  rw [S.tensorF_comm_right x (S.ξ x) v u] at hCvu
  linarith

/-- If `Ñ = 0`, then `F(ξ, u, v) = -(F(u, v, ξ) + F(v, u, ξ))`. -/
theorem IsAssociatedNijenhuisZero.tensorF_ξ_eq
    {S : AlmostContactBMetricStructure I M} (hN : IsAssociatedNijenhuisZero S)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x (S.ξ x) u v = -(S.tensorF x u v (S.ξ x) + S.tensorF x v u (S.ξ x)) := by
  have hω : ∀ z, S.tensorF x (S.ξ x) z (S.ξ x) = 0 := fun z ↦ by
    rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hN.leeFormOmega_eq_zero x,
      LinearMap.zero_apply]
  have h0 := hN x (S.ξ x) u (S.φ x v)
  rw [associatedNijenhuis03_apply, S.φ_ξ, S.η_φ, mul_zero, mul_zero, add_zero, add_zero,
    S.φ_apply_φ, S.tensorF_comm_right x (S.φ x u) (S.ξ x) (S.φ x v)] at h0
  simp only [map_zero, LinearMap.zero_apply, zero_add, map_add, map_neg, map_smul, smul_eq_mul,
    hω, S.tensorF_ξ_ξ, mul_zero, add_zero, S.tensorF_comm_right x u (S.ξ x) v,
    hN.tensorF_φ_φ_ξ] at h0
  linarith

private lemma horizProj_φ_self (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.φ x u) = S.φ x u :=
  (S.toAlmostContact x).horizProj_φ u

private lemma horizProj_horizProj_self (x : M) (u : TangentSpace I x) :
    S.horizProj x (S.horizProj x u) = S.horizProj x u :=
  (S.toAlmostContact x).horizProj_horizProj u

private lemma tensorF_horizProj_φ_φ (x : M) (a b c : TangentSpace I x) :
    S.tensorF x (S.horizProj x a) (S.φ x b) (S.φ x c) =
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) := by
  have h := S.tensorF_φ_φ x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
  rw [S.η_horizProj, S.η_horizProj, zero_mul, zero_mul, sub_zero, sub_zero, S.φ_horizProj,
    S.φ_horizProj] at h
  exact h

private lemma horiz_associatedNijenhuis_eq (x : M) (u v w : TangentSpace I x) :
    let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
    let tnh := fun a b c ↦
      fh (S.φ x a) b c + fh (S.φ x b) a c - fh a b (S.φ x c) - fh b a (S.φ x c)
    4 * (fh u v w - S.gmgComponent 2 x u v w) = -(tnh (S.φ x v) u w + tnh (S.φ x w) u v) := by
  intro fh tnh
  have hφ := horizProj_φ_self S x
  have hh := horizProj_horizProj_self S x
  have hφ2 : ∀ a, S.φ x (S.φ x a) = -S.horizProj x a := fun a ↦ by
    rw [S.φ_apply_φ, S.horizProj_apply]; abel
  have hcomm (a b c : TangentSpace I x) : fh a b c = fh a c b := by
    simp only [fh, S.tensorF_comm_right]
  have hfhφ2 (a b c : TangentSpace I x) : fh (S.φ x (S.φ x a)) b c = -fh a b c := by
    simp only [fh, hφ2, map_neg, LinearMap.neg_apply, hh]
  have hφφ (a b c : TangentSpace I x) : fh a (S.φ x b) (S.φ x c) = fh a b c := by
    simpa only [fh, hφ] using tensorF_horizProj_φ_φ S x a b c
  have hcross : fh (S.φ x u) (S.φ x v) w + fh (S.φ x u) (S.φ x w) v = 0 := by
    have h1 := hφφ (S.φ x u) (S.φ x v) w
    rw [hφ2, show fh (S.φ x u) (-S.horizProj x v) (S.φ x w) = -fh (S.φ x u) v (S.φ x w) from by
      simp only [fh, hφ, map_neg, LinearMap.neg_apply, hh]] at h1
    rw [hcomm (S.φ x u) (S.φ x w) v, ← h1]
    ring
  dsimp only [tnh]
  simp only [hφφ, hfhφ2, S.gmgComponent_two]
  have hg : S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x w)) (S.horizProj x u) =
      fh (S.φ x v) (S.φ x w) u := by
    simp only [fh, hφ]
  have hg2 : S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x u)
      (S.horizProj x (S.φ x v)) = fh (S.φ x w) u (S.φ x v) := by
    simp only [fh, hφ]
  have hv_swap : fh v u w = fh v w u := hcomm v u w
  have hu_swap : fh u w v = fh u v w := hcomm u w v
  have hfv_swap : fh (S.φ x v) u (S.φ x w) = fh (S.φ x v) (S.φ x w) u :=
    hcomm (S.φ x v) u (S.φ x w)
  have hu_eq : S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) = fh u v w := rfl
  have hv_eq : S.tensorF x (S.horizProj x v) (S.horizProj x w) (S.horizProj x u) = fh v w u := rfl
  have hw_eq : S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.horizProj x v) = fh w u v := rfl
  rw [hg, hg2, hu_eq, hv_eq, hw_eq]
  linarith [hcross, hv_swap, hu_swap, hfv_swap]

private lemma metricTrace_eq_zero_of_comp_φ (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hξ : ∀ v, B (S.ξ x) v = 0)
    (hφ : ∀ u v, B (S.φ x u) (S.φ x v) = B u v) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) B = 0 := by
  let g := (S.metric x).toBilinForm
  have hnd := S.metric.nondegenerate x
  let L := g.metricOp hnd B
  have hLξ : L (S.ξ x) = 0 := by
    refine hnd.1 _ fun v ↦ ?_
    rw [LinearMap.BilinForm.apply_metricOp_apply, hξ v]
  have hLφ2 : L.comp (S.φ x ∘ₗ S.φ x) = -L := by
    ext u
    simp only [LinearMap.comp_apply, S.φ_apply_φ, map_add, map_neg, map_smul, hLξ, smul_zero,
      add_zero, LinearMap.neg_apply]
  have hL_eq : L = S.φ x ∘ₗ L ∘ₗ S.φ x :=
    ((LinearMap.BilinForm.eq_metricOp_iff hnd B (S.φ x ∘ₗ L ∘ₗ S.φ x)).mpr fun u v ↦ by
      simp only [LinearMap.comp_apply]
      change S.metric x (S.φ x (L (S.φ x u))) v = B u v
      rw [S.metric_φ_apply, show S.metric x (L (S.φ x u)) (S.φ x v) =
        g (g.metricOp hnd B (S.φ x u)) (S.φ x v) from rfl,
        LinearMap.BilinForm.apply_metricOp_apply, hφ u v]).symm
  have htr : LinearMap.trace ℝ (TangentSpace I x) L =
      -LinearMap.trace ℝ (TangentSpace I x) L := by
    conv_lhs => rw [hL_eq]
    change LinearMap.trace ℝ (TangentSpace I x) (S.φ x * (L ∘ₗ S.φ x)) = _
    rw [LinearMap.trace_mul_comm]
    change LinearMap.trace ℝ (TangentSpace I x) (L.comp (S.φ x ∘ₗ S.φ x)) = _
    rw [hLφ2, map_neg]
  rw [LinearMap.BilinForm.metricTrace_def]
  change LinearMap.trace ℝ (TangentSpace I x) L = 0
  linarith

private lemma metricTrace_horiz_comp_φ_eq_leeFormThetaStar (x : M) (w : TangentSpace I x) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x (S.horizProj x u) (S.φ x v) w)
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])) =
      S.leeFormThetaStar x w := by
  let g := (S.metric x).toBilinForm
  have hnd := S.metric.nondegenerate x
  let Bfull : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.BilinForm.compRight
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v w)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x)
  let Bhor : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x (S.horizProj x u) (S.φ x v) w)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
  let α : Module.Dual ℝ (TangentSpace I x) :=
    { toFun := fun v ↦ S.tensorF x (S.ξ x) (S.φ x v) w
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hdiff : Bfull - Bhor = (S.η x).smulRight α := by
    ext u v
    simp only [LinearMap.sub_apply, Bfull, Bhor, LinearMap.BilinForm.compRight_apply,
      LinearMap.mk₂_apply, S.horizProj_apply, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.smulRight_apply, α, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have htr_diff : g.metricTrace hnd ((S.η x).smulRight α) = 0 := by
    rw [LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x) hnd]
    have hsharp : g.metricSharp hnd (S.η x) = S.ξ x :=
      ((LinearMap.BilinForm.eq_metricSharp_iff hnd (S.ξ x) (S.η x)).mpr fun v ↦
        S.metric_ξ_apply x v).symm
    rw [hsharp]
    simp [α, S.φ_ξ]
  have hsub := congrArg (g.metricTrace hnd) hdiff
  rw [LinearMap.BilinForm.metricTrace_sub, htr_diff, sub_eq_zero] at hsub
  rw [← hsub, S.leeFormThetaStar_def]

private lemma leeFormTheta_φ_eq_zero_of_horiz_eq_gmg2 (x : M)
    (hfh : ∀ a b c : TangentSpace I x,
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) =
        S.gmgComponent 2 x a b c) (z : TangentSpace I x) :
    S.leeFormTheta x (S.φ x z) = 0 := by
  let g := (S.metric x).toBilinForm
  have hnd := S.metric.nondegenerate x
  have hsymm := S.metric.symm x
  let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
  have hφ := horizProj_φ_self S x
  have hφφ (a b c : TangentSpace I x) : fh a (S.φ x b) (S.φ x c) = fh a b c := by
    simpa only [fh, hφ] using tensorF_horizProj_φ_φ S x a b c
  have hfh_add1 (a₁ a₂ b c : TangentSpace I x) : fh (a₁ + a₂) b c = fh a₁ b c + fh a₂ b c := by
    simp only [fh, map_add, LinearMap.add_apply]
  have hfh_smul1 (r : ℝ) (a b c : TangentSpace I x) : fh (r • a) b c = r • fh a b c := by
    simp only [fh, map_smul, LinearMap.smul_apply]
  have hfh_add2 (a b₁ b₂ c : TangentSpace I x) : fh a (b₁ + b₂) c = fh a b₁ c + fh a b₂ c := by
    simp only [fh, map_add, LinearMap.add_apply]
  have hfh_smul2 (r : ℝ) (a b c : TangentSpace I x) : fh a (r • b) c = r • fh a b c := by
    simp only [fh, map_smul, LinearMap.smul_apply]
  have hfh_add3 (a b c₁ c₂ : TangentSpace I x) : fh a b (c₁ + c₂) = fh a b c₁ + fh a b c₂ := by
    simp only [fh, map_add]
  have hfh_smul3 (r : ℝ) (a b c : TangentSpace I x) : fh a b (r • c) = r • fh a b c := by
    simp only [fh, map_smul]
  let B1 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ fh u v (S.φ x z))
      (fun a₁ a₂ b ↦ hfh_add1 a₁ a₂ b _) (fun r a b ↦ hfh_smul1 r a b _)
      (fun a b₁ b₂ ↦ hfh_add2 a b₁ b₂ _) (fun r a b ↦ hfh_smul2 r a b _)
  let B2 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ fh v (S.φ x z) u)
      (fun a₁ a₂ b ↦ hfh_add3 b _ a₁ a₂) (fun r a b ↦ hfh_smul3 r b _ a)
      (fun a b₁ b₂ ↦ hfh_add1 b₁ b₂ _ a) (fun r a b ↦ hfh_smul1 r b _ a)
  let B3 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ fh (S.φ x z) u v)
      (fun a₁ a₂ b ↦ hfh_add2 _ a₁ a₂ b) (fun r a b ↦ hfh_smul2 r _ a b)
      (fun a b₁ b₂ ↦ hfh_add3 _ a b₁ b₂) (fun r a b ↦ hfh_smul3 r _ a b)
  let B4 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ fh (S.φ x v) (S.φ x (S.φ x z)) u)
      (fun a₁ a₂ b ↦ hfh_add3 _ _ a₁ a₂) (fun r a b ↦ hfh_smul3 r _ _ a)
      (fun a b₁ b₂ ↦ by rw [map_add, hfh_add1]) (fun r a b ↦ by rw [map_smul, hfh_smul1])
  let B5 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ fh (S.φ x (S.φ x z)) u (S.φ x v))
      (fun a₁ a₂ b ↦ hfh_add2 _ a₁ a₂ _) (fun r a b ↦ hfh_smul2 r _ a _)
      (fun a b₁ b₂ ↦ by rw [map_add, hfh_add3]) (fun r a b ↦ by rw [map_smul, hfh_smul3])
  have hB1 : B1 = LinearMap.BilinForm.comp
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v (S.φ x z))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (S.horizProj x) (S.horizProj x) := by
    ext u v
    simp only [B1, LinearMap.BilinForm.comp_apply, LinearMap.mk₂_apply, fh, hφ]
  have htr1 : g.metricTrace hnd B1 = S.leeFormTheta x (S.φ x z) := by
    rw [S.leeFormTheta_def, ← hB1]
  have hB2 : B2 = B1.flip := by
    ext u v
    simp only [B2, B1, LinearMap.BilinForm.flip_apply, LinearMap.mk₂_apply, fh,
      S.tensorF_comm_right]
  have htr2 : g.metricTrace hnd B2 = S.leeFormTheta x (S.φ x z) := by
    dsimp only [g] at htr1 ⊢
    rw [hB2, LinearMap.BilinForm.metricTrace_flip hsymm hnd, htr1]
  have htr3 : g.metricTrace hnd B3 = 0 :=
    metricTrace_eq_zero_of_comp_φ S x B3
      (fun v ↦ by simp only [B3, LinearMap.mk₂_apply, fh, S.horizProj_ξ, map_zero,
        LinearMap.zero_apply])
      (fun u v ↦ by simp only [B3, LinearMap.mk₂_apply, hφφ])
  have htr5 : g.metricTrace hnd B5 = 0 :=
    metricTrace_eq_zero_of_comp_φ S x B5
      (fun v ↦ by simp only [B5, LinearMap.mk₂_apply, fh, S.horizProj_ξ, map_zero,
        LinearMap.zero_apply])
      (fun u v ↦ by
        simp only [B5, LinearMap.mk₂_apply]
        have h := hφφ (S.φ x (S.φ x z)) u (S.φ x v)
        simpa only [fh, hφ] using h)
  have htr4 : g.metricTrace hnd B4 = S.leeFormTheta x (S.φ x z) := by
    let C : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.φ x (S.φ x z)))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    have hB4 : B4 = (C.compLeft (S.φ x)).flip := by
      ext u v
      simp only [B4, C, LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.compLeft_apply,
        LinearMap.mk₂_apply, fh, hφ]
      exact S.tensorF_comm_right x _ _ _
    let MOp := g.metricOp hnd C
    have hCL : g.metricOp hnd (C.compLeft (S.φ x)) = MOp ∘ₗ S.φ x :=
      ((LinearMap.BilinForm.eq_metricOp_iff hnd _ (MOp ∘ₗ S.φ x)).mpr fun u v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.BilinForm.compLeft_apply]
        exact LinearMap.BilinForm.apply_metricOp_apply g hnd C (S.φ x u) v).symm
    have hCR_op : g.metricOp hnd (C.compRight (S.φ x)) = S.φ x ∘ₗ MOp :=
      ((LinearMap.BilinForm.eq_metricOp_iff hnd _ (S.φ x ∘ₗ MOp)).mpr fun u v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.BilinForm.compRight_apply]
        change S.metric x (S.φ x (MOp u)) v = C u (S.φ x v)
        rw [S.metric_φ_apply]
        exact LinearMap.BilinForm.apply_metricOp_apply g hnd C u (S.φ x v)).symm
    have hCright : C.compRight (S.φ x) = LinearMap.mk₂ ℝ
        (fun u v ↦ S.tensorF x (S.horizProj x u) (S.φ x v) (S.φ x (S.φ x z)))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) := by
      ext u v
      simp only [C, LinearMap.BilinForm.compRight_apply, LinearMap.mk₂_apply, hφ]
    have htr_mul : LinearMap.trace ℝ (TangentSpace I x) (MOp ∘ₗ S.φ x) =
        LinearMap.trace ℝ (TangentSpace I x) (S.φ x ∘ₗ MOp) := by
      change LinearMap.trace ℝ _ (MOp * S.φ x) = LinearMap.trace ℝ _ (S.φ x * MOp)
      rw [LinearMap.trace_mul_comm]
    dsimp only [g] at MOp hCL hCR_op htr1 ⊢
    rw [hB4, LinearMap.BilinForm.metricTrace_flip hsymm hnd, LinearMap.BilinForm.metricTrace_def,
      hCL, htr_mul, ← hCR_op, ← LinearMap.BilinForm.metricTrace_def, hCright,
      metricTrace_horiz_comp_φ_eq_leeFormThetaStar, S.leeFormThetaStar_φ,
      show S.φ x (S.φ x (S.φ x z)) = -S.φ x z from by rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero],
      map_neg, neg_neg]
  have hcomb : (4 : ℝ) • B1 = (2 : ℝ) • B1 - B2 - B3 - B4 - B5 := by
    ext u v
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, B1, B2, B3, B4, B5,
      LinearMap.mk₂_apply]
    have huv := hfh u v (S.φ x z)
    rw [S.gmgComponent_two] at huv
    simp only [fh, hφ] at huv ⊢
    linarith
  have htr := congrArg (g.metricTrace hnd) hcomb
  simp only [LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    htr1, htr2, htr3, htr4, htr5] at htr
  linarith

private lemma gmgComponent_two_associatedNijenhuis_zero (x : M) (u v w : TangentSpace I x) :
    let g2 := fun a b c ↦ S.gmgComponent 2 x a b c
    g2 (S.φ x u) v w + g2 (S.φ x v) u w - g2 u v (S.φ x w) - g2 v u (S.φ x w) = 0 := by
  intro g2
  let fh := fun a b c ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c)
  have hφ := horizProj_φ_self S x
  have hh := horizProj_horizProj_self S x
  have hφ2 : ∀ a, S.φ x (S.φ x a) = -S.horizProj x a := fun a ↦ by
    rw [S.φ_apply_φ, S.horizProj_apply]; abel
  have hcomm (a b c : TangentSpace I x) : fh a b c = fh a c b := by
    simp only [fh, S.tensorF_comm_right]
  have hφφ (a b c : TangentSpace I x) : fh a (S.φ x b) (S.φ x c) = fh a b c := by
    simpa only [fh, hφ] using tensorF_horizProj_φ_φ S x a b c
  have hneg_l (a b c : TangentSpace I x) : fh (S.φ x (S.φ x a)) b c = -fh a b c := by
    simp only [fh, hφ2, map_neg, LinearMap.neg_apply, hh]
  have hneg_m (a b c : TangentSpace I x) : fh a (S.φ x (S.φ x b)) c = -fh a b c := by
    simp only [fh, hφ2, map_neg, LinearMap.neg_apply, hh]
  have hflip (a b c : TangentSpace I x) : fh a (S.φ x b) c = -fh a b (S.φ x c) := by
    have h := hφφ a (S.φ x b) c
    rw [hneg_m] at h; linarith
  have hflip_comm (a b c : TangentSpace I x) : fh a (S.φ x b) c = -fh a (S.φ x c) b := by
    rw [hflip, hcomm]
  have hg2_eq (a b c : TangentSpace I x) :
      4 * g2 a b c = 2 * fh a b c - fh b c a - fh c a b -
        fh (S.φ x b) (S.φ x c) a - fh (S.φ x c) a (S.φ x b) := by
    dsimp only [g2]; rw [S.gmgComponent_two]; simp only [fh, hφ]; ring
  have h4 : 4 * (g2 (S.φ x u) v w + g2 (S.φ x v) u w - g2 u v (S.φ x w) - g2 v u (S.φ x w)) =
      0 := by
    rw [mul_sub, mul_sub, mul_add, hg2_eq, hg2_eq, hg2_eq, hg2_eq]
    simp only [hneg_l, hneg_m, hφφ]
    have ht1 : fh v w (S.φ x u) = fh v (S.φ x u) w := by rw [hcomm v w (S.φ x u), hflip_comm]
    have ht2 : fh (S.φ x v) w u = fh (S.φ x v) u w := hcomm _ _ _
    have ht3 : fh u w (S.φ x v) = fh u (S.φ x v) w := by rw [hcomm u w (S.φ x v), hflip_comm]
    have ht4 : fh w (S.φ x v) u = -fh w (S.φ x u) v := hflip_comm _ _ _
    have ht5 : fh (S.φ x u) w v = fh (S.φ x u) v w := hcomm _ _ _
    have ht6 : fh (S.φ x w) v u = fh (S.φ x w) u v := hcomm _ _ _
    have ht7 : fh u v (S.φ x w) = -fh u (S.φ x v) w := by rw [hflip]; ring
    have ht8 : fh v (S.φ x w) u = -fh v (S.φ x u) w := hflip_comm _ _ _
    have ht9 : fh w u (S.φ x v) = -fh w (S.φ x u) v := by rw [hcomm w u (S.φ x v), hflip_comm]
    have ht10 : fh v u (S.φ x w) = -fh v (S.φ x u) w := by rw [hflip]; ring
    have ht11 : fh u (S.φ x w) v = -fh u (S.φ x v) w := hflip_comm _ _ _
    have ht12 : fh w v (S.φ x u) = fh w (S.φ x u) v := hcomm _ _ _
    linarith
  linarith

private lemma sum_gmgComponent_eq_add' (x : M) (a b c : TangentSpace I x) :
    S.gmgComponent 0 x a b c + S.gmgComponent 1 x a b c + S.gmgComponent 2 x a b c +
      S.gmgComponent 3 x a b c + S.gmgComponent 4 x a b c + S.gmgComponent 5 x a b c +
      S.gmgComponent 6 x a b c + S.gmgComponent 7 x a b c + S.gmgComponent 8 x a b c +
      S.gmgComponent 9 x a b c + S.gmgComponent 10 x a b c = S.tensorF x a b c := by
  have hsum := S.sum_gmgComponent_eq_tensorF x a b c
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change S.gmgComponent 0 x a b c + (S.gmgComponent 1 x a b c + (S.gmgComponent 2 x a b c +
    (S.gmgComponent 3 x a b c + (S.gmgComponent 4 x a b c + (S.gmgComponent 5 x a b c +
    (S.gmgComponent 6 x a b c + (S.gmgComponent 7 x a b c + (S.gmgComponent 8 x a b c +
    (S.gmgComponent 9 x a b c + S.gmgComponent 10 x a b c))))))))) = S.tensorF x a b c at hsum
  linarith

/-- Exact GMG characterization of `Ñ = 0`:
`IsAssociatedNijenhuisZero S` iff `S ∈ 𝓕₃ ⊕ 𝓕₇ ⊕ 𝓕₈ ⊕ 𝓕₁₀` and on horizontal vectors
`F(ξ, u_h, v_h) = -(F(u_h, v_h, ξ) + F(v_h, u_h, ξ))`. -/
theorem isAssociatedNijenhuisZero_iff_isInGMGClassSet :
    IsAssociatedNijenhuisZero S ↔
      S.IsInGMGClassSet {2, 6, 7, 9} ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.tensorF x (S.ξ x) (S.horizProj x u) (S.horizProj x v) =
            -(S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
              S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x)) := by
  constructor
  · intro hN
    refine ⟨?_, fun x u v ↦ hN.tensorF_ξ_eq x _ _⟩
    have hω := hN.leeFormOmega_eq_zero
    have hφξ := hN.tensorF_φ_φ_ξ
    have hfh : ∀ (x : M) (a b c : TangentSpace I x),
        S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) =
          S.gmgComponent 2 x a b c := fun x a b c ↦ by
      have heq := horiz_associatedNijenhuis_eq S x a b c
      dsimp only at heq
      have htnh : ∀ p q r : TangentSpace I x,
          S.tensorF x (S.horizProj x (S.φ x p)) (S.horizProj x q) (S.horizProj x r) +
            S.tensorF x (S.horizProj x (S.φ x q)) (S.horizProj x p) (S.horizProj x r) -
            S.tensorF x (S.horizProj x p) (S.horizProj x q) (S.horizProj x (S.φ x r)) -
            S.tensorF x (S.horizProj x q) (S.horizProj x p) (S.horizProj x (S.φ x r)) = 0 := by
        intro p q r
        have h0 := hN x (S.horizProj x p) (S.horizProj x q) (S.horizProj x r)
        rw [associatedNijenhuis03_apply, S.η_horizProj, mul_zero, mul_zero, add_zero, add_zero,
          S.φ_horizProj, S.φ_horizProj, S.φ_horizProj] at h0
        simp only [horizProj_φ_self]
        exact h0
      rw [htnh (S.φ x b) a c, htnh (S.φ x c) a b, add_zero, neg_zero] at heq
      linarith
    rw [S.isInGMGClassSet_iff]
    intro k hk x u v w
    have hθφ : ∀ z : TangentSpace I x, S.leeFormTheta x (S.φ x z) = 0 :=
      leeFormTheta_φ_eq_zero_of_horiz_eq_gmg2 S x (hfh x)
    have h0 : S.gmgComponent 0 x u v w = 0 := by
      rw [S.gmgComponent_zero, hθφ, hθφ, hθφ, hθφ]; ring
    have h1 : S.gmgComponent 1 x u v w = 0 := by
      rw [S.gmgComponent_one, hfh x u v w, h0]; ring
    have hθξ : S.leeFormTheta x (S.ξ x) = 0 := by
      let g := (S.metric x).toBilinForm
      have hnd := S.metric.nondegenerate x
      let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
        LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      have htrθ : g.metricTrace hnd B = S.leeFormTheta x (S.ξ x) := by
        rw [S.leeFormTheta_def]
        congr 1
      have hcomp_flip : B.comp (S.φ x) (S.φ x) = B.flip := by
        ext a b
        simp only [LinearMap.BilinForm.comp_apply, LinearMap.BilinForm.flip_apply, B,
          LinearMap.mk₂_apply, horizProj_φ_self]
        rw [hφξ x a b]
        have hωz : ∀ z, S.tensorF x (S.ξ x) z (S.ξ x) = 0 := fun z ↦ by
          rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hω, LinearMap.zero_apply]
        simp only [S.horizProj_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, hωz, S.tensorF_ξ_ξ, mul_zero, sub_zero]
      have htr_comp : g.metricTrace hnd (B.comp (S.φ x) (S.φ x)) = -g.metricTrace hnd B := by
        let L := g.metricOp hnd B
        have hLξ : L (S.ξ x) = 0 := by
          refine hnd.1 _ fun b ↦ ?_
          rw [LinearMap.BilinForm.apply_metricOp_apply]
          simp only [B, LinearMap.mk₂_apply, S.horizProj_ξ, map_zero, LinearMap.zero_apply]
        have hφ2 : L.comp (S.φ x ∘ₗ S.φ x) = -L := by
          ext a
          simp only [LinearMap.comp_apply, S.φ_apply_φ, map_add, map_neg, map_smul, hLξ,
            smul_zero, add_zero, LinearMap.neg_apply]
        have hOp : g.metricOp hnd (B.comp (S.φ x) (S.φ x)) = S.φ x ∘ₗ L ∘ₗ S.φ x :=
          ((LinearMap.BilinForm.eq_metricOp_iff hnd _ (S.φ x ∘ₗ L ∘ₗ S.φ x)).mpr fun a b ↦ by
            simp only [LinearMap.comp_apply, LinearMap.BilinForm.comp_apply]
            change S.metric x (S.φ x (L (S.φ x a))) b = B (S.φ x a) (S.φ x b)
            rw [S.metric_φ_apply]
            exact LinearMap.BilinForm.apply_metricOp_apply g hnd B (S.φ x a) (S.φ x b)).symm
        have htr_mul : LinearMap.trace ℝ (TangentSpace I x) (S.φ x ∘ₗ L ∘ₗ S.φ x) =
            LinearMap.trace ℝ (TangentSpace I x) (L.comp (S.φ x ∘ₗ S.φ x)) := by
          change LinearMap.trace ℝ (TangentSpace I x) (S.φ x * (L ∘ₗ S.φ x)) =
            LinearMap.trace ℝ (TangentSpace I x) ((L ∘ₗ S.φ x) * S.φ x)
          rw [LinearMap.trace_mul_comm]
        rw [LinearMap.BilinForm.metricTrace_def, hOp, htr_mul, hφ2, map_neg,
          ← LinearMap.BilinForm.metricTrace_def]
      have htr_eq : g.metricTrace hnd B = g.metricTrace hnd B.flip :=
        (LinearMap.BilinForm.metricTrace_flip (S.metric.symm x) hnd B).symm
      rw [← hcomp_flip, htr_comp] at htr_eq
      rw [← htrθ]; linarith
    have hθstarξ : S.leeFormThetaStar x (S.ξ x) = 0 := by
      let g := (S.metric x).toBilinForm
      have hnd := S.metric.nondegenerate x
      let Bfull : LinearMap.BilinForm ℝ (TangentSpace I x) :=
        LinearMap.BilinForm.compRight
          (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b (S.ξ x))
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x)
      have hskew : Bfull.flip = -Bfull := by
        ext a b
        simp only [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, Bfull,
          LinearMap.BilinForm.compRight_apply, LinearMap.mk₂_apply]
        have h := hφξ x (S.φ x a) b
        rw [S.φ_apply_φ] at h
        simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, smul_eq_mul,
          S.tensorF_comm_right x (S.ξ x) (S.φ x b) (S.ξ x),
          ← S.leeFormOmega_apply, hω, LinearMap.zero_apply, mul_zero, add_zero] at h
        linarith
      have htr := LinearMap.BilinForm.metricTrace_flip (S.metric.symm x) hnd Bfull
      rw [hskew, LinearMap.BilinForm.metricTrace_neg] at htr
      rw [S.leeFormThetaStar_def]
      change g.metricTrace hnd Bfull = 0
      linarith
    have h3 : S.gmgComponent 3 x u v w = 0 := by
      rw [S.gmgComponent_three, hθξ]; ring
    have h4 : S.gmgComponent 4 x u v w = 0 := by
      rw [S.gmgComponent_four, hθstarξ]; ring
    have hF_horiz : ∀ a b,
        S.tensorF x (S.horizProj x b) (S.horizProj x a) (S.ξ x) = S.tensorF x b a (S.ξ x) := by
      intro a b
      have hωz : ∀ z, S.tensorF x (S.ξ x) z (S.ξ x) = 0 := fun z ↦ by
        rw [S.tensorF_comm_right, ← S.leeFormOmega_apply, hω, LinearMap.zero_apply]
      simp only [S.horizProj_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hωz, S.tensorF_ξ_ξ, mul_zero, sub_zero]
    have hB : ∀ a b, S.tensorF x (S.horizProj x (S.φ x a)) (S.horizProj x (S.φ x b)) (S.ξ x) =
        S.tensorF x (S.horizProj x b) (S.horizProj x a) (S.ξ x) := fun a b ↦ by
      rw [horizProj_φ_self, horizProj_φ_self, hφξ, hF_horiz]
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd hk (by decide)
    · exact h3
    · exact h4
    · change S.gmgComponent 5 x u v w = 0
      rw [S.gmgComponent_five, h3, h4, hB u v, hB v u, hB u w, hB w u]; ring
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · change S.gmgComponent 8 x u v w = 0
      rw [S.gmgComponent_eight, hB u v, hB v u, hB u w, hB w u]; ring
    · exact absurd hk (by decide)
    · change S.gmgComponent 10 x u v w = 0
      rw [S.gmgComponent_ten, hω, LinearMap.zero_apply, LinearMap.zero_apply]; ring
  · rintro ⟨hS, hξrel⟩ x u v w
    have hS' := (S.isInGMGClassSet_iff _).1 hS
    have hω : ∀ z, S.tensorF x (S.ξ x) (S.ξ x) z = 0 := fun z ↦ by
      have h10 := hS' 10 (by decide) x (S.ξ x) (S.ξ x) z
      rw [S.gmgComponent_ten, S.η_ξ, one_mul, one_mul, S.leeFormOmega_apply, S.leeFormOmega_ξ,
        mul_zero, add_zero] at h10
      exact h10
    have hB_symm : ∀ a b,
        S.tensorF x (S.horizProj x (S.φ x b)) (S.horizProj x (S.φ x a)) (S.ξ x) =
          S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) := by
      intro a b
      have h5 := hS' 5 (by decide) x a b (S.ξ x)
      have h8 := hS' 8 (by decide) x a b (S.ξ x)
      have h3 := hS' 3 (by decide) x a b (S.ξ x)
      have h4 := hS' 4 (by decide) x a b (S.ξ x)
      rw [S.gmgComponent_five, h3, h4, S.η_ξ, mul_one, S.horizProj_ξ, S.φ_ξ] at h5
      simp only [map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_mul] at h5
      rw [S.gmgComponent_eight, S.η_ξ, mul_one, S.horizProj_ξ, S.φ_ξ] at h8
      simp only [map_zero, LinearMap.zero_apply, zero_add, sub_zero, zero_mul] at h8
      linarith
    have hh_neg (p : TangentSpace I x) :
        S.horizProj x (S.φ x (S.φ x p)) = -S.horizProj x p := by
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.horizProj_ξ, smul_zero, add_zero]
    have hswap (a b : TangentSpace I x) :
        S.tensorF x (S.φ x a) (S.horizProj x b) (S.ξ x) =
          -S.tensorF x (S.φ x b) (S.horizProj x a) (S.ξ x) := by
      have h := hB_symm (S.φ x a) b
      rw [hh_neg, map_neg, LinearMap.neg_apply, horizProj_φ_self, horizProj_φ_self] at h
      linarith
    have hswap_right (a b : TangentSpace I x) :
        S.tensorF x (S.horizProj x a) (S.φ x b) (S.ξ x) =
          -S.tensorF x (S.horizProj x b) (S.φ x a) (S.ξ x) := by
      have h := hB_symm a (S.φ x b)
      rw [hh_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, horizProj_φ_self,
        horizProj_φ_self] at h
      linarith
    have hfh : ∀ a b c : TangentSpace I x,
        S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) =
          S.gmgComponent 2 x a b c := fun a b c ↦ by
      have hsm := sum_gmgComponent_eq_add' S x (S.horizProj x a) (S.horizProj x b)
        (S.horizProj x c)
      have h2 : S.gmgComponent 2 x (S.horizProj x a) (S.horizProj x b) (S.horizProj x c) =
          S.gmgComponent 2 x a b c := by
        rw [S.gmgComponent_two, S.gmgComponent_two]
        simp only [horizProj_horizProj_self, S.φ_horizProj]
      rw [hS' 0 (by decide), hS' 1 (by decide), h2, hS' 3 (by decide), hS' 4 (by decide),
        hS' 5 (by decide), S.gmgComponent_horiz (by decide), S.gmgComponent_horiz (by decide),
        hS' 8 (by decide), S.gmgComponent_horiz (by decide), hS' 10 (by decide)] at hsm
      linarith
    have hhor := gmgComponent_two_associatedNijenhuis_zero S x u v w
    dsimp only at hhor
    rw [← hfh (S.φ x u) v w, ← hfh (S.φ x v) u w, ← hfh u v (S.φ x w), ← hfh v u (S.φ x w)]
      at hhor
    simp only [horizProj_φ_self] at hhor
    rw [associatedNijenhuis03_apply]
    conv_lhs =>
      rw [← S.horizProj_add_smul_ξ x u, ← S.horizProj_add_smul_ξ x v,
        ← S.horizProj_add_smul_ξ x w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.φ_ξ,
      S.η_ξ, S.η_horizProj, S.φ_horizProj, smul_zero, add_zero, zero_add, hω, S.tensorF_ξ_ξ,
      mul_zero, mul_one]
    have hhr (a b c : TangentSpace I x) : S.tensorF x a b c = S.tensorF x a c b :=
      S.tensorF_comm_right x a b c
    have hξu : S.tensorF x (S.ξ x) (S.horizProj x u) (S.φ x w) =
        -(S.tensorF x (S.horizProj x u) (S.φ x w) (S.ξ x) +
          S.tensorF x (S.φ x w) (S.horizProj x u) (S.ξ x)) := by
      simpa only [horizProj_φ_self] using hξrel x u (S.φ x w)
    have hξv : S.tensorF x (S.ξ x) (S.horizProj x v) (S.φ x w) =
        -(S.tensorF x (S.horizProj x v) (S.φ x w) (S.ξ x) +
          S.tensorF x (S.φ x w) (S.horizProj x v) (S.ξ x)) := by
      simpa only [horizProj_φ_self] using hξrel x v (S.φ x w)
    have hk1 : S.tensorF x (S.φ x u) (S.ξ x) (S.horizProj x w) =
        S.tensorF x (S.φ x u) (S.horizProj x w) (S.ξ x) := hhr _ _ _
    have hk2 : S.tensorF x (S.φ x v) (S.ξ x) (S.horizProj x w) =
        S.tensorF x (S.φ x v) (S.horizProj x w) (S.ξ x) := hhr _ _ _
    have hk3 : S.tensorF x (S.horizProj x u) (S.ξ x) (S.φ x w) =
        S.tensorF x (S.horizProj x u) (S.φ x w) (S.ξ x) := hhr _ _ _
    have hk4 : S.tensorF x (S.horizProj x v) (S.ξ x) (S.φ x w) =
        S.tensorF x (S.horizProj x v) (S.φ x w) (S.ξ x) := hhr _ _ _
    have hf17 : S.tensorF x (S.ξ x) (S.φ x u) (S.ξ x) = 0 := by rw [hhr, hω]
    have hf18 : S.tensorF x (S.ξ x) (S.φ x v) (S.ξ x) = 0 := by rw [hhr, hω]
    have ha_uv := hswap u v
    have ha_uw := hswap u w
    have ha_vw := hswap v w
    have hb_uv := hswap_right u v
    rw [hk1, hk2, hk3, hk4, hf17, hf18, hξu, hξv, ha_uv, ha_uw, ha_vw, hb_uv]
    linarith [hhor]

/-- Repaired characterization of `𝓕₃ ⊕ 𝓕₇`:
`Ñ = 0` together with `F(ξ, ·, ·) = 0` is equivalent to `S ∈ 𝓕₃ ⊕ 𝓕₇`. -/
theorem isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet :
    (IsAssociatedNijenhuisZero S ∧
        ∀ (x : M) (u v : TangentSpace I x), S.tensorF x (S.ξ x) u v = 0) ↔
      S.IsInGMGClassSet {2, 6} := by
  constructor
  · rintro ⟨hN, hξ⟩
    obtain ⟨hset, _⟩ := (isAssociatedNijenhuisZero_iff_isInGMGClassSet S).1 hN
    have hS' := (S.isInGMGClassSet_iff _).1 hset
    rw [S.isInGMGClassSet_iff]
    intro k hk x u v w
    by_cases hk7 : k = 7
    · subst hk7
      have hsym : S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
          S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) = 0 := by
        have := hN.tensorF_ξ_eq x (S.horizProj x u) (S.horizProj x v)
        rw [hξ] at this; linarith
      have hsym' : S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
          S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) = 0 := by
        have := hN.tensorF_ξ_eq x (S.horizProj x u) (S.horizProj x w)
        rw [hξ] at this; linarith
      have hφ1 : S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
          S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x) = 0 := by
        have := hN.tensorF_ξ_eq x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v))
        rw [hξ] at this; linarith
      have hφ2 : S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
          S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x) = 0 := by
        have := hN.tensorF_ξ_eq x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w))
        rw [hξ] at this; linarith
      have ha :
          S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) +
            S.tensorF x (S.horizProj x v) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x v)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x v)) (S.horizProj x (S.φ x u)) (S.ξ x) = 0 := by
        linarith
      have hb :
          S.tensorF x (S.horizProj x u) (S.horizProj x w) (S.ξ x) +
            S.tensorF x (S.horizProj x w) (S.horizProj x u) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x u)) (S.horizProj x (S.φ x w)) (S.ξ x) +
            S.tensorF x (S.horizProj x (S.φ x w)) (S.horizProj x (S.φ x u)) (S.ξ x) = 0 := by
        linarith
      rw [S.gmgComponent_seven, ha, hb]
      ring
    · by_cases hk9 : k = 9
      · subst hk9; rw [S.gmgComponent_nine, hξ, mul_zero]
      · exact hS' k (fun hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> apply hk <;> simp_all) x u v w
  · intro hS
    have hξ : ∀ (x : M) (u v : TangentSpace I x), S.tensorF x (S.ξ x) u v = 0 :=
      (S.isInGMGClassSet_erase_ten_erase_nine_iff).1 (hS.mono (by decide))
    refine ⟨(isAssociatedNijenhuisZero_iff_isInGMGClassSet S).2 ⟨hS.mono (by decide), ?_⟩, hξ⟩
    intro x u v
    have h6 : ∀ p q : TangentSpace I x,
        S.tensorF x p q (S.ξ x) = S.gmgComponent 6 x p q (S.ξ x) := fun p q ↦ by
      have hsm := sum_gmgComponent_eq_add' S x p q (S.ξ x)
      have hS' := (S.isInGMGClassSet_iff _).1 hS
      have h2 : S.gmgComponent 2 x p q (S.ξ x) = 0 := by
        rw [S.gmgComponent_two, S.horizProj_ξ]; simp
      rw [hS' 0 (by decide), hS' 1 (by decide), h2, hS' 3 (by decide), hS' 4 (by decide),
        hS' 5 (by decide), hS' 7 (by decide), hS' 8 (by decide), hS' 9 (by decide),
        hS' 10 (by decide)] at hsm
      linarith
    rw [hξ, h6, h6, S.gmgComponent_six, S.gmgComponent_six, S.η_ξ, mul_one, S.horizProj_ξ,
      S.φ_ξ, map_zero, horizProj_horizProj_self, horizProj_horizProj_self]
    simp only [map_zero, LinearMap.zero_apply, zero_mul, add_zero, sub_zero]
    ring

/-- Any manifold in `𝓕₃ ⊕ 𝓕₇` satisfies `Ñ = 0`. -/
theorem isAssociatedNijenhuisZero_of_isInGMGClassSet (hS : S.IsInGMGClassSet {2, 6}) :
    IsAssociatedNijenhuisZero S :=
  ((isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet S).2 hS).1

/-- Equivalent repaired characterization of `𝓕₃ ⊕ 𝓕₇`:
`Ñ = 0` together with skew-symmetry of `F(·, ·, ξ)` is equivalent to `S ∈ 𝓕₃ ⊕ 𝓕₇`. -/
theorem isAssociatedNijenhuisZero_and_tensorF_skew_ξ_iff_isInGMGClassSet :
    (IsAssociatedNijenhuisZero S ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.tensorF x u v (S.ξ x) = -S.tensorF x v u (S.ξ x)) ↔
      S.IsInGMGClassSet {2, 6} := by
  constructor
  · rintro ⟨hN, hskew⟩
    refine (isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet S).1 ⟨hN, fun x u v ↦ ?_⟩
    rw [hN.tensorF_ξ_eq, hskew x u v]; ring
  · intro hS
    have h9 := (isAssociatedNijenhuisZero_and_tensorF_ξ_iff_isInGMGClassSet S).2 hS
    refine ⟨h9.1, fun x u v ↦ ?_⟩
    have h0 := h9.1.tensorF_ξ_eq x u v
    rw [h9.2] at h0
    linarith

end AssociatedNijenhuis

section CurvatureLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The lowered `(0, 4)`-curvature tensor `R(x, y, z, u) = g(R(x, y)z, u)` of a covariant
derivative `cov` on `TM`. -/
def loweredCurvature [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun v :=
        { toFun w :=
            { toFun z := S.metric x (cov.curvatureTensor x u v w) z
              map_add' z₁ z₂ := by simp only [map_add]
              map_smul' r z := by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
          map_add' w₁ w₂ := by
            ext z
            simp only [map_add, add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          map_smul' r w := by
            ext z
            simp only [map_smul, smul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply] }
      map_add' v₁ v₂ := by
        ext w z
        simp only [map_add, add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' r v := by
        ext w z
        simp only [map_smul, smul_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext v w z
    simp only [map_add, add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_smul' r u := by
    ext v w z
    simp only [map_smul, smul_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply]

theorem loweredCurvature_def [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S cov x u v w z = S.metric x (cov.curvatureTensor x u v w) z := by
  simp only [loweredCurvature, LinearMap.coe_mk, AddHom.coe_mk]

@[simp, grind =]
theorem loweredCurvature_apply [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w z : TangentSpace I x) :
    loweredCurvature S cov x u v w z = S.metric x (cov.curvatureTensor x u v w) z :=
  loweredCurvature_def S cov x u v w z

/-- A `(0, 4)`-tensor field `L` is **curvature-like** if it is skew-symmetric in `(x, y)` and
in `(z, u)` and satisfies the first Bianchi identity
`L(x, y, z, u) + L(y, z, x, u) + L(z, x, y, u) = 0`. -/
def IsCurvatureLike
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x v u w z) ∧
  (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x u v z w) ∧
  (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z + L x v w u z + L x w u v z = 0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem isCurvatureLike_def
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) :
    IsCurvatureLike (I := I) L ↔
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x v u w z) ∧
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x u v z w) ∧
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z + L x v w u z + L x w u v z = 0) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp, grind =]
theorem isCurvatureLike_iff
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) :
    IsCurvatureLike (I := I) L ↔
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x v u w z) ∧
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z = -L x u v z w) ∧
      (∀ (x : M) (u v w z : TangentSpace I x), L x u v w z + L x v w u z + L x w u v z = 0) :=
  Iff.rfl

/-- A `(0, 4)`-tensor field `L` is of **`φ`-Kähler-type** if it is curvature-like and
satisfies `L(x, y, φ z, φ u) = -L(x, y, z, u)`. -/
def IsPhiKahlerType
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  IsCurvatureLike (I := I) L ∧
    ∀ (x : M) (u v w z : TangentSpace I x), L x u v (S.φ x w) (S.φ x z) = -L x u v w z

theorem isPhiKahlerType_def
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) :
    IsPhiKahlerType S L ↔
      IsCurvatureLike (I := I) L ∧
        ∀ (x : M) (u v w z : TangentSpace I x), L x u v (S.φ x w) (S.φ x z) = -L x u v w z :=
  Iff.rfl

@[simp, grind =]
theorem isPhiKahlerType_iff
    (L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ) :
    IsPhiKahlerType S L ↔
      IsCurvatureLike (I := I) L ∧
        ∀ (x : M) (u v w z : TangentSpace I x), L x u v (S.φ x w) (S.φ x z) = -L x u v w z :=
  Iff.rfl

/-- The lowered curvature tensor of the Levi-Civita connection `S.cov` is curvature-like. -/
theorem isCurvatureLike_loweredCurvature [T2Space M] :
    IsCurvatureLike (I := I) (loweredCurvature S S.cov) := by
  refine ⟨fun x u v w z ↦ ?_, fun x u v w z ↦ ?_, fun x u v w z ↦ ?_⟩
  · rw [loweredCurvature_apply, loweredCurvature_apply, S.cov.curvatureTensor_antisymm,
      LinearMap.neg_apply, map_neg, neg_apply]
  · rw [loweredCurvature_apply, loweredCurvature_apply,
      S.isLeviCivitaConnection.apply_curvatureTensor_eq_neg, S.metric.apply_comm]
  · rw [loweredCurvature_apply, loweredCurvature_apply, loweredCurvature_apply]
    have hcyc := S.cov.curvatureTensor_cyclic_eq_zero S.isLeviCivitaConnection.torsion x u v w
    have := congrArg (fun q ↦ S.metric x q z) hcyc
    simpa only [map_add, map_zero, add_apply, zero_apply] using this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Sum of two curvature-like `(0, 4)`-tensors is curvature-like. -/
theorem IsCurvatureLike.add
    {L₁ L₂ : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ}
    (h₁ : IsCurvatureLike (I := I) L₁) (h₂ : IsCurvatureLike (I := I) L₂) :
    IsCurvatureLike (I := I) (fun x ↦ L₁ x + L₂ x) := by
  refine ⟨fun x u v w z ↦ ?_, fun x u v w z ↦ ?_, fun x u v w z ↦ ?_⟩ <;>
    simp only [LinearMap.add_apply]
  · rw [h₁.1 x u v w z, h₂.1 x u v w z]; ring
  · rw [h₁.2.1 x u v w z, h₂.2.1 x u v w z]; ring
  · linarith [h₁.2.2 x u v w z, h₂.2.2 x u v w z]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise scalar multiple of a curvature-like `(0, 4)`-tensor is curvature-like. -/
theorem IsCurvatureLike.smul (c : M → ℝ)
    {L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ}
    (h : IsCurvatureLike (I := I) L) :
    IsCurvatureLike (I := I) (fun x ↦ c x • L x) := by
  refine ⟨fun x u v w z ↦ ?_, fun x u v w z ↦ ?_, fun x u v w z ↦ ?_⟩ <;>
    simp only [LinearMap.smul_apply, smul_eq_mul]
  · rw [h.1 x u v w z]; ring
  · rw [h.2.1 x u v w z]; ring
  · rw [← mul_add, ← mul_add, h.2.2 x u v w z, mul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Difference of two curvature-like `(0, 4)`-tensors is curvature-like. -/
theorem IsCurvatureLike.sub
    {L₁ L₂ : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ}
    (h₁ : IsCurvatureLike (I := I) L₁) (h₂ : IsCurvatureLike (I := I) L₂) :
    IsCurvatureLike (I := I) (fun x ↦ L₁ x - L₂ x) := by
  have h : (fun x ↦ L₁ x - L₂ x) = fun x ↦ L₁ x + (-1 : ℝ) • L₂ x := by
    ext x u v w z; simp [sub_eq_add_neg]
  rw [h]
  exact h₁.add (IsCurvatureLike.smul (fun _ ↦ -1) h₂)

/-- Sum of two `φ`-Kähler-type `(0, 4)`-tensors is of `φ`-Kähler-type. -/
theorem IsPhiKahlerType.add {S : AlmostContactBMetricStructure I M}
    {L₁ L₂ : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ}
    (h₁ : IsPhiKahlerType S L₁) (h₂ : IsPhiKahlerType S L₂) :
    IsPhiKahlerType S (fun x ↦ L₁ x + L₂ x) := by
  refine ⟨h₁.1.add h₂.1, fun x u v w z ↦ ?_⟩
  simp only [LinearMap.add_apply]
  rw [h₁.2 x u v w z, h₂.2 x u v w z]; ring

/-- Pointwise scalar multiple of a `φ`-Kähler-type `(0, 4)`-tensor is of `φ`-Kähler-type. -/
theorem IsPhiKahlerType.smul {S : AlmostContactBMetricStructure I M} (c : M → ℝ)
    {L : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] ℝ}
    (h : IsPhiKahlerType S L) :
    IsPhiKahlerType S (fun x ↦ c x • L x) := by
  refine ⟨IsCurvatureLike.smul c h.1, fun x u v w z ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [h.2 x u v w z]; ring

end CurvatureLike

end Papers.arxiv_1104_5342
