module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Verbitsky, "Curves on Oeljeklaus-Toma
   Manifolds", arXiv:1111.3828, https://arxiv.org/abs/1111.3828. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.SemipositiveFoliation
public import Papers.arxiv_1111_3828.Manifold
public import TauCeti.Geometry.Manifold.ContMDiff.Log

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Quotient

/-!
# The Exact Semipositive (1, 1)-Form on an Oeljeklaus--Toma Manifold

Formalization of Section 2.1 of Sima Verbitsky, "Curves on Oeljeklaus-Toma Manifolds"
(`arXiv:1111.3828`).

On the universal cover $\widetilde{M} = \mathbb{H}^s \times \mathbb{C}^t$, we construct the smooth
positive function $\varphi(z) = \prod_{w} (\mathrm{Im}\, z_w)^{-1}$ and its logarithm
$\log \varphi(z) = -\sum_{w} \log(\mathrm{Im}\, z_w)$, together with the twisted differential
$1$-form $\widetilde{\eta} = \frac{1}{2} d^c \log \varphi$ (`TauCeti.realHalfDC`) and the exact
$(1, 1)$-form $\widetilde{\omega} = \sqrt{-1}\partial\bar{\partial} \log \varphi =
d\widetilde{\eta}$ (`TauCeti.realIDelDelBar`).

Coordinate evaluation gives
$$
  \widetilde{\omega}_z(v, w)
  = \sum_{r} \frac{\mathrm{Re}(v_r)\mathrm{Im}(w_r)
      - \mathrm{Im}(v_r)\mathrm{Re}(w_r)}{2\,(\mathrm{Im}\, z_r)^2},
$$
so $\widetilde{\omega}$ is semipositive with pointwise kernel consisting of vectors with vanishing
real-place components, of constant real dimension $2t = 2 r_2(K)$. Under the affine action of
$\Gamma = U \ltimes \mathcal{O}_K$, $\log \varphi$ shifts by a real constant, so $\widetilde{\eta}$
and $\widetilde{\omega}$ are $\Gamma$-invariant and descend to an exact semipositive $(1, 1)$-form
$\omega = d\eta$ on the Oeljeklaus--Toma manifold $M = \widetilde{M}/\Gamma$, also of constant
kernel dimension $2t$.

## Main declarations

- **Universal cover potentials**:
  `Papers.arxiv_1111_3828.otPotential`,
  `Papers.arxiv_1111_3828.otPotential_apply`,
  `Papers.arxiv_1111_3828.otPotential_pos`,
  `Papers.arxiv_1111_3828.otLogPotential`,
  `Papers.arxiv_1111_3828.otLogPotential_apply`,
  `Papers.arxiv_1111_3828.otLogPotential_smul`.
- **Lifted forms on $\mathbb{H}^s \times \mathbb{C}^t$**:
  `Papers.arxiv_1111_3828.otTildeHalfDC`,
  `Papers.arxiv_1111_3828.otTildeHalfDC_eval`,
  `Papers.arxiv_1111_3828.otTildeForm`,
  `Papers.arxiv_1111_3828.mextDerivₗ_otTildeHalfDC`,
  `Papers.arxiv_1111_3828.isClosed_otTildeForm`,
  `Papers.arxiv_1111_3828.otTildeForm_eval₂`,
  `Papers.arxiv_1111_3828.isSemipositive_otTildeForm`,
  `Papers.arxiv_1111_3828.mem_ker_otTildeForm_iff`,
  `Papers.arxiv_1111_3828.finrank_ker_otTildeForm`.
- **Invariance and descent to $M$**:
  `Papers.arxiv_1111_3828.mpullback_otTildeHalfDC_smul`,
  `Papers.arxiv_1111_3828.mpullback_otTildeForm_smul`,
  `Papers.arxiv_1111_3828.otHalfDC`,
  `Papers.arxiv_1111_3828.otForm`,
  `Papers.arxiv_1111_3828.mpullback_quotientProj_otHalfDC`,
  `Papers.arxiv_1111_3828.mpullback_quotientProj_otForm`,
  `Papers.arxiv_1111_3828.mextDerivₗ_otHalfDC`,
  `Papers.arxiv_1111_3828.isClosed_otForm`,
  `Papers.arxiv_1111_3828.isSemipositive_otForm`,
  `Papers.arxiv_1111_3828.mfderiv_quotientProj_mem_ker_otForm_iff`,
  `Papers.arxiv_1111_3828.finrank_ker_otForm`.
-/

public section

open scoped Manifold ContDiff ComplexConjugate NumberField
open TauCeti

namespace Papers.arxiv_1111_3828

section Potentials

private noncomputable def coordImCLM (K : Type*) [Field K] (w : RealPlace K) :
    OTAmbientSpace K →L[ℝ] ℝ :=
  Complex.imCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealPlace K ↦ ℂ) w).comp
      (ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)))

private noncomputable def coordReCLM (K : Type*) [Field K] (w : RealPlace K) :
    OTAmbientSpace K →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RealPlace K ↦ ℂ) w).comp
      (ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)))

private lemma coordImCLM_apply {K : Type*} [Field K] (w : RealPlace K)
    (v : OTAmbientSpace K) :
    coordImCLM K w v = (v.1 w).im :=
  rfl

private lemma coordReCLM_apply {K : Type*} [Field K] (w : RealPlace K)
    (v : OTAmbientSpace K) :
    coordReCLM K w v = (v.1 w).re :=
  rfl

/-- The smooth positive potential `φ(z) = ∏ w : RealPlace K, (Im (z.1 w))⁻¹` on
`OTUniversalCover K`. -/
@[expose] noncomputable def otPotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, OTAmbientSpace K), OTUniversalCover K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ ∏ w : RealPlace K, (z.1.1 w).im⁻¹, by
    refine ContMDiff.prod fun w _ ↦ ?_
    have him : ContDiff ℝ ∞ (fun z : OTAmbientSpace K ↦ (z.1 w).im) :=
      (coordImCLM K w).contDiff
    exact (him.contMDiff.comp contMDiff_subtype_val).inv₀
      fun z ↦ (OTUniversalCover.im_pos z w).ne'⟩

/-- Evaluation of `otPotential` at a point of `OTUniversalCover K`. -/
@[simp]
theorem otPotential_apply {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    otPotential K z = ∏ w : RealPlace K, (z.1.1 w).im⁻¹ :=
  rfl

/-- Strict positivity of `otPotential` on `OTUniversalCover K`. -/
theorem otPotential_pos {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    0 < otPotential K z :=
  Finset.prod_pos fun w _ ↦ inv_pos.mpr (z.im_pos w)

/-- The smooth log-potential `log φ(z) = -∑ w : RealPlace K, Real.log (Im (z.1 w))` on
`OTUniversalCover K`. -/
@[expose] noncomputable def otLogPotential (K : Type*) [Field K] [NumberField K] :
    C^∞⟮𝓘(ℝ, OTAmbientSpace K), OTUniversalCover K; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.log (otPotential K z),
    ContMDiff.log (otPotential K).contMDiff fun z ↦ (otPotential_pos z).ne'⟩

/-- Evaluation of `otLogPotential` as `Real.log (otPotential K z)`. -/
@[simp]
theorem otLogPotential_apply {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    otLogPotential K z = Real.log (otPotential K z) :=
  rfl

/-- Coordinate sum formula `otLogPotential K z = -∑ w : RealPlace K, Real.log (Im (z.1 w))`. -/
theorem otLogPotential_eq_neg_sum {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    otLogPotential K z = -∑ w : RealPlace K, Real.log (z.1.1 w).im := by
  rw [otLogPotential_apply, otPotential_apply,
    Real.log_prod fun w _ ↦ (inv_pos.mpr (z.im_pos w)).ne']
  simp_rw [Real.log_inv, Finset.sum_neg_distrib]

/-- Under the action of `g : OTActionGroup K U σ`, `otLogPotential` shifts by a constant depending
only on `g` (Section 2.1, `main.tex:252-255`). -/
theorem otLogPotential_smul {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [hU : Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (g : OTActionGroup K U σ) (z : OTUniversalCover K) :
    otLogPotential K (g • z) =
      otLogPotential K z -
        ∑ w : RealPlace K, Real.log (realEmbed w ((g.val.unit : (𝓞 K)ˣ) : K)) := by
  rw [otLogPotential_eq_neg_sum, otLogPotential_eq_neg_sum]
  have hterm : ∀ w : RealPlace K,
      Real.log ((g • z).1.1 w).im =
        Real.log (realEmbed w ((g.val.unit : (𝓞 K)ˣ) : K)) + Real.log (z.1.1 w).im := by
    intro w
    have hu_pos : 0 < realEmbed w ((g.val.unit : (𝓞 K)ˣ) : K) :=
      (NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp (hU.out g.val.unit.2))) w.1 w.2
    have him : ((g • z).1.1 w).im = realEmbed w ((g.val.unit : (𝓞 K)ˣ) : K) * (z.1.1 w).im := by
      simp only [coe_smul, ambientSMul_apply, realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im,
        add_zero, Complex.mul_im, zero_mul, Complex.ofReal_re]
    rw [him, Real.log_mul hu_pos.ne' (z.im_pos w).ne']
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

end Potentials

section TildeForms

/-- The smooth real `1`-form `(1/2) d^c log φ` on `OTUniversalCover K`, using the twisted
differential `d^c = I⁻¹ d I` (Definition 2.3, `main.tex:261-263`). -/
noncomputable def otTildeHalfDC (K : Type*) [Field K] [NumberField K] :
    SmoothForm 𝓘(ℝ, OTAmbientSpace K) (OTUniversalCover K) ℝ 1 :=
  realHalfDC (OTAmbientSpace K) (otLogPotential K)

/-- The smooth real `(1, 1)`-form `ω̃ = i ∂ ∂bar log φ = (1/2) d d^c log φ` on
`OTUniversalCover K` (Section 2.1, `main.tex:246, 263`). -/
noncomputable def otTildeForm (K : Type*) [Field K] [NumberField K] :
    SmoothTwoForm 𝓘(ℝ, OTAmbientSpace K) (OTUniversalCover K) :=
  realIDelDelBar (OTAmbientSpace K) (otLogPotential K)

/-- Exactness `d otTildeHalfDC = otTildeForm` (`main.tex:263`). -/
theorem mextDerivₗ_otTildeHalfDC {K : Type*} [Field K] [NumberField K] :
    mextDerivₗ 𝓘(ℝ, OTAmbientSpace K) 1 (otTildeHalfDC K) = otTildeForm K :=
  (realIDelDelBar_def (otLogPotential K)).symm

/-- `otTildeForm` is exact in `exactForms`. -/
theorem otTildeForm_mem_exactForms {K : Type*} [Field K] [NumberField K] :
    otTildeForm K ∈ exactForms 𝓘(ℝ, OTAmbientSpace K) (OTUniversalCover K) 2 :=
  realIDelDelBar_mem_exactForms (otLogPotential K)

/-- `otTildeForm` is `d`-closed. -/
theorem isClosed_otTildeForm {K : Type*} [Field K] [NumberField K] : (otTildeForm K).IsClosed :=
  isClosed_realIDelDelBar (otLogPotential K)

/-- `otTildeForm` is a real `(1, 1)`-form (Definition 2.1, `main.tex:230-231`, repaired per
`README.md#formalization-notes`). -/
theorem isRealOneOne_otTildeForm {K : Type*} [Field K] [NumberField K] :
    (otTildeForm K).IsRealOneOne (OTAmbientSpace K) :=
  SmoothTwoForm.isRealOneOne_realIDelDelBar (otLogPotential K)

private noncomputable def ambLogPotential (K : Type*) [Field K] [NumberField K] :
    OTAmbientSpace K → ℝ :=
  fun z ↦ -∑ w : RealPlace K, Real.log (z.1 w).im

private lemma ambLogPotential_hasFDerivAt {K : Type*} [Field K] [NumberField K]
    {z : OTAmbientSpace K} (hz : z ∈ (otUniversalCoverOpens K : Set (OTAmbientSpace K))) :
    HasFDerivAt (ambLogPotential K)
      (∑ w : RealPlace K, (-((z.1 w).im)⁻¹) • coordImCLM K w) z := by
  have hterm : ∀ w : RealPlace K,
      HasFDerivAt (fun x : OTAmbientSpace K ↦ Real.log (x.1 w).im)
        (((z.1 w).im)⁻¹ • coordImCLM K w) z := fun w ↦ by
    have hlog := Real.hasDerivAt_log (hz w).ne'
    exact hlog.comp_hasFDerivAt z (coordImCLM K w).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum fun w (_ : w ∈ Finset.univ) ↦ hterm w
  have hneg := hsum.fun_neg
  refine hneg.congr_fderiv ?_
  rw [← Finset.sum_neg_distrib]
  simp only [neg_smul]

/-- Explicit pointwise evaluation of `otTildeHalfDC`:
`(otTildeHalfDC K)_z(v) = (1/2) ∑ w, (Im (z_w))⁻¹ Re (v_w)`. -/
theorem otTildeHalfDC_eval {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K)
    (v : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z) :
    (otTildeHalfDC K).1 z ![v] =
      (2⁻¹ : ℝ) * ∑ w : RealPlace K, ((z.1.1 w).im)⁻¹ * (v.1 w).re := by
  let v₀ : OTAmbientSpace K := v
  rw [otTildeHalfDC, realHalfDC_apply (E := OTAmbientSpace K) (otLogPotential K) z v,
    mvfderiv_apply_eq_mfderiv_apply]
  have hcomp_eq :
      (otLogPotential K : OTUniversalCover K → ℝ) = ambLogPotential K ∘ Subtype.val := by
    ext x
    exact otLogPotential_eq_neg_sum x
  have hfd := ambLogPotential_hasFDerivAt z.2
  have hmd_amb : MDifferentiableAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, ℝ) (ambLogPotential K) z.1 :=
    hfd.differentiableAt.mdifferentiableAt
  have hmd_val : MDifferentiableAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
      (Subtype.val : OTUniversalCover K → OTAmbientSpace K) z :=
    contMDiff_subtype_val.mdifferentiableAt (n := 1) (by simp)
  rw [hcomp_eq, mfderiv_comp z hmd_amb hmd_val, mfderiv_eq_fderiv,
    TauCeti.Manifold.mfderiv_subtype_val]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
  have hvJ : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1)
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, OTAmbientSpace K)) z)
        (SmoothAlmostComplexStructure.ofComplexManifold
          (OTAmbientSpace K) (OTUniversalCover K) z v)) = Complex.I • v₀ := by
    rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := OTAmbientSpace K) z v₀
  rw [hvJ, NormedSpace.fromTangentSpace_symm_apply, hfd.fderiv]
  change -(2⁻¹ : ℝ) * (∑ w : RealPlace K, (-((z.1.1 w).im)⁻¹) • coordImCLM K w)
      (Complex.I • v₀) =
    (2⁻¹ : ℝ) * ∑ w : RealPlace K, ((z.1.1 w).im)⁻¹ * (v₀.1 w).re
  rw [FunLike.coe_sum]
  simp only [Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordImCLM_apply,
    Prod.smul_fst, Pi.smul_apply, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add]
  simp_rw [neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]

/-- Explicit coordinate formula for `otTildeForm`:
`otTildeForm_z(v, w) = ∑ r, (Re(v_r) Im(w_r) - Im(v_r) Re(w_r)) / (2 (Im z_r)^2)`. -/
theorem otTildeForm_eval₂ {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K)
    (v w : OTAmbientSpace K) :
    (otTildeForm K).eval₂ z v w =
      ∑ r : RealPlace K, (2 * (z.1.1 r).im ^ 2)⁻¹ * ((v.1 r).re * (w.1 r).im -
        (v.1 r).im * (w.1 r).re) := by
  let baseAlt (r : RealPlace K) : OTAmbientSpace K [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (OTAmbientSpace K) ℝ (0 : Fin 1) (coordReCLM K r)
  let Θ : OTUniversalCover K → OTAmbientSpace K [⋀^Fin 1]→L[ℝ] ℝ := (otTildeHalfDC K).1
  let Θ_amb : OTAmbientSpace K → OTAmbientSpace K [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q ↦ ∑ r : RealPlace K, (2 * (q.1 r).im)⁻¹ • baseAlt r
  have hΘ_eq : ∀ q : OTUniversalCover K, Θ q = Θ_amb q.1 := by
    intro q
    ext u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    have h1 := otTildeHalfDC_eval q (u 0)
    rw [hu]
    change (otTildeHalfDC K).1 q ![u 0] = Θ_amb q.1 ![u 0]
    rw [h1]
    simp only [Θ_amb, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hbase : baseAlt r ![u 0] = ((u 0).1 r).re := by
      simp [baseAlt, coordReCLM_apply]
    rw [hbase]
    ring
  have hterm_cd : ∀ r : RealPlace K,
      ContDiffOn ℝ ∞ (fun q : OTAmbientSpace K ↦ (2 * (q.1 r).im)⁻¹ • baseAlt r)
        (otUniversalCoverOpens K : Set (OTAmbientSpace K)) := by
    intro r
    have hmul : ContDiffOn ℝ ∞ (fun q : OTAmbientSpace K ↦ 2 * (q.1 r).im)
        (otUniversalCoverOpens K : Set (OTAmbientSpace K)) :=
      (contDiff_const.mul (coordImCLM K r).contDiff).contDiffOn
    have hinv : ContDiffOn ℝ ∞ (fun q : OTAmbientSpace K ↦ (2 * (q.1 r).im)⁻¹)
        (otUniversalCoverOpens K : Set (OTAmbientSpace K)) :=
      hmul.inv fun q hq ↦ mul_ne_zero two_ne_zero (hq r).ne'
    exact hinv.smul contDiffOn_const
  have hΘ_amb_on : ContDiffOn ℝ ∞ Θ_amb (otUniversalCoverOpens K : Set (OTAmbientSpace K)) :=
    ContDiffOn.sum fun r _ ↦ hterm_cd r
  have hdΘ_amb : DifferentiableAt ℝ Θ_amb z.1 :=
    (hΘ_amb_on.differentiableOn (by simp)).differentiableAt
      ((otUniversalCoverOpens K).2.mem_nhds z.2)
  have hmext_eq : mextDeriv (I := 𝓘(ℝ, OTAmbientSpace K)) Θ z = extDeriv Θ_amb z.1 :=
    TauCeti.RoughForm.mextDeriv_comp_opens_eq_extDeriv (funext hΘ_eq) z
  let v' : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z := v
  let w' : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z := w
  have heval : (otTildeForm K).eval₂ z v w = ((otTildeForm K).1 z) ![v', w'] :=
    SmoothBundleForm.eval₂_apply (otTildeForm K) z v' w'
  rw [heval, otTildeForm, coe_realIDelDelBar]
  change (mextDeriv Θ z) ![v, w] = _
  rw [hmext_eq]
  change (extDeriv Θ_amb z.1) ![v, w] = _
  rw [extDeriv_apply_pair_of_differentiableAt hdΘ_amb v w]
  have hcoord : ∀ (u q : OTAmbientSpace K),
      Θ_amb q (fun _ ↦ u) = ∑ r : RealPlace K, (2 * (q.1 r).im)⁻¹ * (u.1 r).re := by
    intro u q
    simp [Θ_amb, baseAlt, coordReCLM_apply]
  have hinv_term : ∀ r : RealPlace K,
      HasFDerivAt (fun q : OTAmbientSpace K ↦ (2 * (q.1 r).im)⁻¹)
        ((-(2 * (z.1.1 r).im ^ 2)⁻¹) • coordImCLM K r) z.1 := by
    intro r
    have hzr_ne : (z.1.1 r).im ≠ 0 := (z.im_pos r).ne'
    have him2 : HasFDerivAt (fun q : OTAmbientSpace K ↦ 2 * (q.1 r).im)
        ((2 : ℝ) • coordImCLM K r) z.1 :=
      (coordImCLM K r).hasFDerivAt.const_mul 2
    refine ((hasFDerivAt_inv (mul_ne_zero two_ne_zero hzr_ne)).comp z.1 him2).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordImCLM_apply]
    field_simp
  have hd_u : ∀ u : OTAmbientSpace K,
      HasFDerivAt (fun q : OTAmbientSpace K ↦ Θ_amb q (fun _ ↦ u))
        (∑ r : RealPlace K, (-(2 * (z.1.1 r).im ^ 2)⁻¹ * (u.1 r).re) • coordImCLM K r) z.1 := by
    intro u
    have hfun : (fun q : OTAmbientSpace K ↦ Θ_amb q (fun _ ↦ u)) =
        fun q : OTAmbientSpace K ↦ ∑ r : RealPlace K, (2 * (q.1 r).im)⁻¹ * (u.1 r).re :=
      funext (hcoord u)
    rw [hfun]
    have hterm : ∀ r : RealPlace K,
        HasFDerivAt (fun q : OTAmbientSpace K ↦ (2 * (q.1 r).im)⁻¹ * (u.1 r).re)
          ((-(2 * (z.1.1 r).im ^ 2)⁻¹ * (u.1 r).re) • coordImCLM K r) z.1 := by
      intro r
      refine ((hinv_term r).mul_const (u.1 r).re).congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordImCLM_apply]
      ring
    exact HasFDerivAt.fun_sum fun r _ ↦ hterm r
  rw [(hd_u w).fderiv, (hd_u v).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    coordImCLM_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- `otTildeForm K` is a semipositive `(1, 1)`-form on `OTUniversalCover K` (Definition 2.2,
`main.tex:233-234, 246`). -/
theorem isSemipositive_otTildeForm {K : Type*} [Field K] [NumberField K] :
    (otTildeForm K).IsSemipositive (OTAmbientSpace K) := by
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨SmoothTwoForm.isRealOneOne_iff.mp isRealOneOne_otTildeForm, fun z v ↦ ?_⟩
  let v₀ : OTAmbientSpace K := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z v =
      ((Complex.I • v₀ : OTAmbientSpace K) : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := OTAmbientSpace K) z v₀
  rw [hJ, otTildeForm_eval₂ z v₀ (Complex.I • v₀)]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hc_pos : 0 ≤ (2 * (z.1.1 r).im ^ 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg two_pos.le (sq_nonneg _))
  simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  have hsq : 0 ≤ (v₀.1 r).re * (v₀.1 r).re - (v₀.1 r).im * -(v₀.1 r).im := by
    nlinarith [sq_nonneg (v₀.1 r).re, sq_nonneg (v₀.1 r).im]
  exact mul_nonneg hc_pos hsq

/-- Characterization of the pointwise kernel of `otTildeForm K`: a tangent vector `v` lies in
`ker (otTildeForm K)_z` iff its real-place components `(v : OTAmbientSpace K).1` vanish. -/
theorem mem_ker_otTildeForm_iff {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K)
    (v : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z) :
    v ∈ LinearMap.ker ((otTildeForm K).bilinFormAt z) ↔
      (v : OTAmbientSpace K).1 = 0 := by
  rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero isSemipositive_otTildeForm z v]
  let v₀ : OTAmbientSpace K := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z v =
      ((Complex.I • v₀ : OTAmbientSpace K) : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := OTAmbientSpace K) z v₀
  rw [hJ, otTildeForm_eval₂ z v₀ (Complex.I • v₀)]
  have hterm : ∀ r : RealPlace K,
      (2 * (z.1.1 r).im ^ 2)⁻¹ *
        ((v₀.1 r).re * (Complex.I * v₀.1 r).im - (v₀.1 r).im * (Complex.I * v₀.1 r).re) =
      (2 * (z.1.1 r).im ^ 2)⁻¹ * ((v₀.1 r).re ^ 2 + (v₀.1 r).im ^ 2) := fun r ↦ by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    ring
  have hterm_nn : ∀ r : RealPlace K,
      0 ≤ (2 * (z.1.1 r).im ^ 2)⁻¹ * ((v₀.1 r).re ^ 2 + (v₀.1 r).im ^ 2) := fun r ↦
    mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (sq_nonneg _)))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∑ r : RealPlace K, (2 * (z.1.1 r).im ^ 2)⁻¹ *
      ((v₀.1 r).re * (Complex.I * v₀.1 r).im - (v₀.1 r).im * (Complex.I * v₀.1 r).re)) = 0 ↔
    v₀.1 = 0
  simp_rw [hterm]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hterm_nn r)]
  constructor
  · intro h
    funext r
    have hr := h r (Finset.mem_univ r)
    have hpos : 0 < (2 * (z.1.1 r).im ^ 2)⁻¹ :=
      inv_pos.mpr (mul_pos two_pos (pow_pos (z.im_pos r) 2))
    have hsum0 : (v₀.1 r).re ^ 2 + (v₀.1 r).im ^ 2 = 0 :=
      (mul_eq_zero.mp hr).resolve_left hpos.ne'
    have hre_sq : (v₀.1 r).re ^ 2 = 0 := by nlinarith [sq_nonneg (v₀.1 r).im]
    have him_sq : (v₀.1 r).im ^ 2 = 0 := by nlinarith [sq_nonneg (v₀.1 r).re]
    exact Complex.ext (sq_eq_zero_iff.mp hre_sq) (sq_eq_zero_iff.mp him_sq)
  · intro h r _
    rw [h]
    simp

/-- The kernel of `otTildeForm K` has constant real dimension `2 * nrComplexPlaces K`. -/
theorem finrank_ker_otTildeForm {K : Type*} [Field K] [NumberField K] (z : OTUniversalCover K) :
    Module.finrank ℝ (LinearMap.ker ((otTildeForm K).bilinFormAt z)) =
      2 * NumberField.InfinitePlace.nrComplexPlaces K := by
  let e : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z ≃ₗ[ℝ] OTAmbientSpace K :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker ((otTildeForm K).bilinFormAt z) =
      (LinearMap.range (LinearMap.inr ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ))).comap
        e.toLinearMap := by
    ext v
    rw [mem_ker_otTildeForm_iff z v, Submodule.mem_comap, LinearMap.mem_range]
    exact ⟨fun h ↦ ⟨(e v).2, Prod.ext h.symm rfl⟩, fun ⟨w, hw⟩ ↦ by
      have hw' : e v = (0, w) := hw.symm
      change (e v).1 = 0
      rw [hw']⟩
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.snd h),
    Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card (ComplexPlace K)) 2]

end TildeForms

section InvarianceAndDescent

/-- Left translation by `g : OTActionGroup K U σ` preserves `otTildeHalfDC K` (since `log φ`
shifts by a constant; Section 2.1, `main.tex:252-255, 263`). -/
theorem mpullback_otTildeHalfDC_smul {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [hU : Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] (g : OTActionGroup K U σ) :
    SmoothForm.mpullback (g • · : OTUniversalCover K → OTUniversalCover K)
      (contMDiff_const_smul g) (otTildeHalfDC K) = otTildeHalfDC K := by
  let φ : C^∞⟮𝓘(ℝ, OTAmbientSpace K), OTUniversalCover K; 𝓘(ℝ, ℝ), ℝ⟯ :=
    otLogPotential K
  let c : ℝ := -∑ w : RealPlace K, Real.log (realEmbed w ((g.val.unit : (𝓞 K)ˣ) : K))
  ext z v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, SmoothForm.coe_mpullback, mpullback_apply]
  have hfun : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
      (g • · : OTUniversalCover K → OTUniversalCover K) z (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (g • · : OTUniversalCover K → OTUniversalCover K) z (v 0)] := by
    ext i
    fin_cases i
    rfl
  rw [hfun]
  rw [otTildeHalfDC, realHalfDC_apply, realHalfDC_apply]
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) (g • z)
      (mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (g • · : OTUniversalCover K → OTUniversalCover K) z (v 0)) =
      mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (g • · : OTUniversalCover K → OTUniversalCover K) z
        (SmoothAlmostComplexStructure.ofComplexManifold
          (OTAmbientSpace K) (OTUniversalCover K) z (v 0)) := by
    have hg_hol : ContMDiff 𝓘(ℂ, OTAmbientSpace K) 𝓘(ℂ, OTAmbientSpace K) ∞
        (g • · : OTUniversalCover K → OTUniversalCover K) :=
      contMDiff_const_smul g
    have hps := (isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hg_hol.mdifferentiable (by simp)))
    exact ((isPseudoholomorphic_iff.mp hps z).mfderiv_apply_commute (v 0)).symm
  rw [hJ, ← mvfderiv_comp_apply z
    (φ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_const_smul (I := 𝓘(ℝ, OTAmbientSpace K)) (n := ∞) g).mdifferentiableAt
      (by simp))]
  have hcomp_eq : (φ ∘ (g • · : OTUniversalCover K → OTUniversalCover K)) =
      fun x ↦ φ x + c := by
    ext x
    exact (otLogPotential_smul g x).trans (sub_eq_add_neg _ _)
  have hψ_deriv : mvfderiv 𝓘(ℝ, OTAmbientSpace K) (φ ∘ (g • ·)) z =
      mvfderiv 𝓘(ℝ, OTAmbientSpace K) φ z := by
    rw [hcomp_eq]
    have hd1 : MDifferentiableAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, ℝ) (⇑φ) z :=
      φ.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, ℝ) (fun _ ↦ c) z :=
      (ContMDiffMap.const c :
        C^∞⟮𝓘(ℝ, OTAmbientSpace K), OTUniversalCover K; 𝓘(ℝ, ℝ), ℝ⟯).contMDiff.mdifferentiableAt
          (n := ∞) (by simp)
    change mvfderiv 𝓘(ℝ, OTAmbientSpace K) (⇑φ + fun _ ↦ c) z = _
    rw [mvfderiv_add hd1 hd2, mvfderiv_const, add_zero]
  rw [hψ_deriv]

/-- Left translation by `g : OTActionGroup K U σ` preserves `otTildeForm K`
(Section 2.1, `main.tex:255-257`). -/
theorem mpullback_otTildeForm_smul {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] (g : OTActionGroup K U σ) :
    SmoothForm.mpullback (g • · : OTUniversalCover K → OTUniversalCover K)
      (contMDiff_const_smul g) (otTildeForm K) = otTildeForm K := by
  rw [← mextDerivₗ_otTildeHalfDC, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_otTildeHalfDC_smul g]

/-- The descended smooth real `1`-form `η` on `OeljeklausTomaManifold K U σ` with
`quotientProj^* η = otTildeHalfDC K` (Definition 2.3, `main.tex:261-263`). -/
noncomputable def otHalfDC (K : Type*) [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ)
    (σ : ComplexEmbeddingChoice K)
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    SmoothForm 𝓘(ℝ, OTAmbientSpace K) (OeljeklausTomaManifold K U σ) ℝ 1 :=
  SmoothForm.descend (otTildeHalfDC K) mpullback_otTildeHalfDC_smul

/-- The descended smooth real `(1, 1)`-form `ω` on `OeljeklausTomaManifold K U σ` with
`quotientProj^* ω = otTildeForm K` (Section 2.1, `main.tex:257`). -/
noncomputable def otForm (K : Type*) [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ)
    (σ : ComplexEmbeddingChoice K)
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    SmoothTwoForm 𝓘(ℝ, OTAmbientSpace K) (OeljeklausTomaManifold K U σ) :=
  SmoothForm.descend (otTildeForm K) mpullback_otTildeForm_smul

/-- Pullback of `otHalfDC K U σ` along `quotientProj` equals `otTildeHalfDC K`. -/
@[simp]
theorem mpullback_quotientProj_otHalfDC {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    SmoothForm.mpullback (quotientProj (K := K) (U := U) (σ := σ))
        (isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)).contMDiff
        (otHalfDC K U σ) =
      otTildeHalfDC K :=
  SmoothForm.mpullback_quotientMk_descend

/-- Pullback of `otForm K U σ` along `quotientProj` equals `otTildeForm K`. -/
@[simp]
theorem mpullback_quotientProj_otForm {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    SmoothForm.mpullback (quotientProj (K := K) (U := U) (σ := σ))
        (isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)).contMDiff
        (otForm K U σ) =
      otTildeForm K :=
  SmoothForm.mpullback_quotientMk_descend

/-- Exactness `mextDerivₗ 𝓘(ℝ, OTAmbientSpace K) 1 (otHalfDC K U σ) = otForm K U σ`
(`main.tex:263`). -/
theorem mextDerivₗ_otHalfDC {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    mextDerivₗ 𝓘(ℝ, OTAmbientSpace K) 1 (otHalfDC K U σ) = otForm K U σ := by
  rw [otForm, SmoothForm.eq_descend_iff, ← SmoothForm.mextDerivₗ_mpullback]
  have hpb :
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel (OTActionGroup K U σ) (OTUniversalCover K)))
          TauCeti.isLocalDiffeomorph_quotientMk.contMDiff (otHalfDC K U σ) =
        otTildeHalfDC K :=
    mpullback_quotientProj_otHalfDC (K := K) (U := U) (σ := σ)
  rw [hpb, mextDerivₗ_otTildeHalfDC]

/-- `otForm K U σ` lies in `exactForms` on `OeljeklausTomaManifold K U σ` (`main.tex:263`). -/
theorem otForm_mem_exactForms {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    otForm K U σ ∈ exactForms 𝓘(ℝ, OTAmbientSpace K) (OeljeklausTomaManifold K U σ) 2 := by
  rw [exactForms_succ, LinearMap.mem_range]
  exact ⟨otHalfDC K U σ, mextDerivₗ_otHalfDC⟩

/-- `otForm K U σ` is `d`-closed on `OeljeklausTomaManifold K U σ`. -/
theorem isClosed_otForm {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    (otForm K U σ).IsClosed := by
  rw [otForm, SmoothForm.isClosed_descend_iff]
  exact isClosed_otTildeForm

/-- `otForm K U σ` is a real `(1, 1)`-form on `OeljeklausTomaManifold K U σ` (Definition 2.1,
`main.tex:230-231, 257`, repaired per `README.md#formalization-notes`). -/
theorem isRealOneOne_otForm {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    (otForm K U σ).IsRealOneOne (OTAmbientSpace K) := by
  rw [SmoothTwoForm.isRealOneOne_def, SmoothTwoForm.invariant_iff]
  intro y v w
  obtain ⟨z, rfl⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  have hinv := hlocR.isInvertible_mfderiv (by simp) z
  obtain ⟨v₀, rfl⟩ := hinv.surjective v
  obtain ⟨w₀, rfl⟩ := hinv.surjective w
  have hq_hol := contMDiff_quotientProj (K := K) (U := U) (σ := σ)
  have hJ := (isPseudoholomorphic_iff.mp
    (isPseudoholomorphic_ofComplexManifold_iff.mpr (hq_hol.mdifferentiable (by simp))) z)
  rw [← hJ.mfderiv_apply_commute v₀, ← hJ.mfderiv_apply_commute w₀]
  have hpb1 := SmoothForm.eval₂_mpullback (quotientProj (K := K) (U := U) (σ := σ))
    hlocR.contMDiff (otForm K U σ) z
    (SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z v₀)
    (SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z w₀)
  have hpb2 := SmoothForm.eval₂_mpullback (quotientProj (K := K) (U := U) (σ := σ))
    hlocR.contMDiff (otForm K U σ) z v₀ w₀
  rw [mpullback_quotientProj_otForm] at hpb1 hpb2
  rw [← hpb1, ← hpb2]
  exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp isRealOneOne_otTildeForm)
    z v₀ w₀

/-- `otForm K U σ` is a semipositive `(1, 1)`-form on `OeljeklausTomaManifold K U σ`
(Definition 2.2, `main.tex:233-234, 257`). -/
theorem isSemipositive_otForm {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    (otForm K U σ).IsSemipositive (OTAmbientSpace K) := by
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨SmoothTwoForm.isRealOneOne_iff.mp isRealOneOne_otForm, fun y v ↦ ?_⟩
  obtain ⟨z, rfl⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  obtain ⟨v₀, rfl⟩ := (hlocR.isInvertible_mfderiv (by simp) z).surjective v
  have hq_hol := contMDiff_quotientProj (K := K) (U := U) (σ := σ)
  have hJ := (isPseudoholomorphic_iff.mp
    (isPseudoholomorphic_ofComplexManifold_iff.mpr (hq_hol.mdifferentiable (by simp))) z)
  rw [← hJ.mfderiv_apply_commute v₀]
  have hpb := SmoothForm.eval₂_mpullback (quotientProj (K := K) (U := U) (σ := σ))
    hlocR.contMDiff (otForm K U σ) z v₀
    (SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z v₀)
  rw [mpullback_quotientProj_otForm] at hpb
  rw [← hpb]
  exact isSemipositive_otTildeForm.eval₂_nonneg z v₀

/-- Under the tangent map of `quotientProj`, a tangent vector `v₀` at `z` maps into
`ker (otForm K U σ)_(quotientProj z)` iff `v₀` lies in `ker (otTildeForm K)_z`. -/
theorem mfderiv_quotientProj_mem_ker_otForm_iff {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    (z : OTUniversalCover K) (v₀ : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z) :
    mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (quotientProj (K := K) (U := U) (σ := σ)) z v₀ ∈
        LinearMap.ker
          ((otForm K U σ).bilinFormAt (quotientProj (K := K) (U := U) (σ := σ) z)) ↔
      v₀ ∈ LinearMap.ker ((otTildeForm K).bilinFormAt z) := by
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  have hq_hol := contMDiff_quotientProj (K := K) (U := U) (σ := σ)
  rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero isSemipositive_otForm,
    SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero isSemipositive_otTildeForm]
  have hJ := (isPseudoholomorphic_iff.mp
    (isPseudoholomorphic_ofComplexManifold_iff.mpr (hq_hol.mdifferentiable (by simp))) z)
  rw [← hJ.mfderiv_apply_commute v₀]
  have hpb := SmoothForm.eval₂_mpullback (quotientProj (K := K) (U := U) (σ := σ))
    hlocR.contMDiff (otForm K U σ) z v₀
    (SmoothAlmostComplexStructure.ofComplexManifold
      (OTAmbientSpace K) (OTUniversalCover K) z v₀)
  rw [mpullback_quotientProj_otForm] at hpb
  rw [← hpb]

/-- The pointwise kernel of `otForm K U σ` has constant real dimension `2 * nrComplexPlaces K`.
-/
theorem finrank_ker_otForm {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)]
    (y : OeljeklausTomaManifold K U σ) :
    Module.finrank ℝ (LinearMap.ker ((otForm K U σ).bilinFormAt y)) =
      2 * NumberField.InfinitePlace.nrComplexPlaces K := by
  obtain ⟨z, rfl⟩ := quotientProj_surjective (K := K) (U := U) (σ := σ) y
  have hlocR := isLocalDiffeomorph_real_quotientProj (K := K) (U := U) (σ := σ)
  let L : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z ≃L[ℝ]
      TangentSpace 𝓘(ℝ, OTAmbientSpace K) (quotientProj (K := K) (U := U) (σ := σ) z) :=
    hlocR.mfderivToContinuousLinearEquiv (by simp) z
  have hL : ∀ v₀ : TangentSpace 𝓘(ℝ, OTAmbientSpace K) z,
      L v₀ = mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
        (quotientProj (K := K) (U := U) (σ := σ)) z v₀ := by
    intro v₀
    change (hlocR.mfderivToContinuousLinearEquiv (by simp) z :
        TangentSpace 𝓘(ℝ, OTAmbientSpace K) z →L[ℝ]
          TangentSpace 𝓘(ℝ, OTAmbientSpace K)
            (quotientProj (K := K) (U := U) (σ := σ) z)) v₀ = _
    rw [IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe]
  have hmap :
      (LinearMap.ker ((otTildeForm K).bilinFormAt z)).map L.toLinearEquiv.toLinearMap =
        LinearMap.ker
          ((otForm K U σ).bilinFormAt (quotientProj (K := K) (U := U) (σ := σ) z)) := by
    ext u
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v₀, hv₀, rfl⟩
      exact (hL v₀).symm ▸
        (mfderiv_quotientProj_mem_ker_otForm_iff (U := U) (σ := σ) z v₀).mpr hv₀
    · intro hu
      obtain ⟨v₀, rfl⟩ := L.surjective u
      refine ⟨v₀, ?_, rfl⟩
      have hu' :
          mfderiv 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K)
              (quotientProj (K := K) (U := U) (σ := σ)) z v₀ ∈
            LinearMap.ker
              ((otForm K U σ).bilinFormAt (quotientProj (K := K) (U := U) (σ := σ) z)) := by
        simpa only [hL v₀] using hu
      exact (mfderiv_quotientProj_mem_ker_otForm_iff (U := U) (σ := σ) z v₀).mp hu'
  rw [← hmap, LinearEquiv.finrank_map_eq, finrank_ker_otTildeForm]

end InvarianceAndDescent

end Papers.arxiv_1111_3828
