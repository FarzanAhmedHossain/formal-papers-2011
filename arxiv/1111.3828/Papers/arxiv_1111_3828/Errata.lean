module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Verbitsky, "Curves on Oeljeklaus-Toma
   Manifolds", arXiv:1111.3828, https://arxiv.org/abs/1111.3828. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Papers.arxiv_1111_3828.Witnesses

import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Source Statement Discrepancies and Counterexamples

Compiling counterexamples on genuine mathematical carriers documenting three verbatim statement
discrepancies in `main.tex` (`arXiv:1111.3828`), matching
`README.md#formalization-notes`:

1. **Definition 1.1 (`main.tex:173`)**: omitting the word *monic* from the definition of the ring
   of algebraic integers admits non-integral rational numbers such as `1 / 2 : ℚ`, which is a root
   of the nonzero integer polynomial `2 X - 1 ∈ ℤ[X]`
   (`half_root_of_nonzero_int_poly_not_isIntegral`).
2. **Definition 2.1 (`main.tex:230–231`)**: the verbatim condition
   $\omega(I u, v) = -\omega(u, I v) = \sqrt{-1}\,\omega(u, v)$ forces any alternating
   $\mathbb{R}$-bilinear $2$-form $\omega$ on a complex vector space to vanish identically
   (`alternating_map_eq_zero_of_def21_verbatim`), whereas the paper's own form `otTildeForm` is
   nonzero (`otTildeForm_cubic23_ne_zero`) and instead satisfies the standard $(1, 1)$-form
   identity $\omega(I u, I v) = \omega(u, v)$ (equivalently $\omega(I u, v) = -\omega(u, I v)$).
3. **Definition 2.8 (`main.tex:284`)**: defining the zero foliation of an arbitrary semipositive
   $(1, 1)$-form without requiring closedness and constant kernel rank fails to produce a vector
   subbundle of $TM$. On $\mathbb{C} \times \mathbb{C}$, the exact (hence closed) semipositive
   $(1, 1)$-form $\omega = \frac{1}{2} d d^c |z_1|^4$ (`quarticSemipositiveForm`) has pointwise
   zero-kernel dimension $4$ at $(0, 0)$ (`finrank_ker_quarticSemipositiveForm_zero`) and $2$ at
   $(1, 0)$ (`finrank_ker_quarticSemipositiveForm_one`), so the rank jumps across the connected
   manifold $\mathbb{C} \times \mathbb{C}$.

## Main declarations

- `Papers.arxiv_1111_3828.half_root_of_nonzero_int_poly_not_isIntegral`
- `Papers.arxiv_1111_3828.alternating_map_eq_zero_of_def21_verbatim`
- `Papers.arxiv_1111_3828.otTildeForm_cubic23_ne_zero`
- `Papers.arxiv_1111_3828.quarticTransversePotential`
- `Papers.arxiv_1111_3828.quarticSemipositiveForm`
- `Papers.arxiv_1111_3828.isClosed_quarticSemipositiveForm`
- `Papers.arxiv_1111_3828.quarticSemipositiveForm_eval₂`
- `Papers.arxiv_1111_3828.isSemipositive_quarticSemipositiveForm`
- `Papers.arxiv_1111_3828.finrank_ker_quarticSemipositiveForm_zero`
- `Papers.arxiv_1111_3828.finrank_ker_quarticSemipositiveForm_one`
- `Papers.arxiv_1111_3828.quarticSemipositiveForm_kernel_rank_not_constant`
-/

public section

open scoped Manifold ContDiff NumberField Polynomial
open TauCeti

namespace Papers.arxiv_1111_3828

/-! ### Definition 1.1: Omission of Monicity -/

/-- `1 / 2 : ℚ` is a root of the nonzero integer polynomial `2 * X - 1 : ℤ[X]`, yet is not
integral over `ℤ`. Thus the verbatim definition of algebraic integers ("roots of polynomials with
integer coefficients") requires the word *monic*. -/
theorem half_root_of_nonzero_int_poly_not_isIntegral :
    ∃ p : ℤ[X], p ≠ 0 ∧ Polynomial.aeval (1 / 2 : ℚ) p = 0 ∧ ¬ IsIntegral ℤ (1 / 2 : ℚ) := by
  refine ⟨2 * Polynomial.X - 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h
    norm_num at h0
  · simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, map_one]
    norm_num
  · intro hint
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have h2 : (2 * z : ℤ) = 1 := by
      have hq : ((2 * z : ℤ) : ℚ) = (1 : ℚ) := by
        push_cast
        have hz' : (z : ℚ) = 1 / 2 := hz
        linarith
      exact_mod_cast hq
    omega

/-! ### Definition 2.1: Overconstrained (1, 1)-Form Equation -/

/-- Any alternating `ℝ`-bilinear `2`-form `σ : V [⋀^Fin 2]→ₗ[ℝ] ℂ` on a complex vector space `V`
satisfying the overconstrained equation
`σ(I u, v) = -σ(u, I v) = √(-1) * σ(u, v)` for all `u, v ∈ V` must vanish identically. -/
theorem alternating_map_eq_zero_of_def21_verbatim {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] (σ : V [⋀^Fin 2]→ₗ[ℝ] ℂ)
    (hσ : ∀ u v : V,
      σ ![Complex.I • u, v] = -σ ![u, Complex.I • v] ∧
        σ ![Complex.I • u, v] = Complex.I * σ ![u, v]) :
    σ = 0 := by
  ext f
  have hf : f = ![f 0, f 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hf, zero_apply]
  have h1 := (hσ (f 0) (f 1)).1
  have h2 := (hσ (f 0) (f 1)).2
  have h3 := (hσ (f 1) (f 0)).2
  have hswap1 : σ ![Complex.I • f 1, f 0] = -σ ![f 0, Complex.I • f 1] := by
    have hs := σ.map_swap ![f 0, Complex.I • f 1] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : ![f 0, Complex.I • f 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) =
        ![Complex.I • f 1, f 0] := by
      ext i
      fin_cases i <;> rfl
    simpa only [hsw] using hs
  have hswap2 : σ ![f 1, f 0] = -σ ![f 0, f 1] := by
    have hs := σ.map_swap ![f 0, f 1] (show (0 : Fin 2) ≠ 1 by decide)
    have hsw : ![f 0, f 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![f 1, f 0] := by
      ext i
      fin_cases i <;> rfl
    simpa only [hsw] using hs
  rw [hswap1, hswap2] at h3
  have hC : -σ ![f 0, Complex.I • f 1] = Complex.I * σ ![f 0, f 1] := h1.symm.trans h2
  have h2I : (2 * Complex.I) * σ ![f 0, f 1] = 0 := by
    calc (2 * Complex.I) * σ ![f 0, f 1]
        = Complex.I * σ ![f 0, f 1] - Complex.I * -σ ![f 0, f 1] := by ring
      _ = -σ ![f 0, Complex.I • f 1] - (-σ ![f 0, Complex.I • f 1]) := by rw [← hC, ← h3]
      _ = 0 := sub_self _
  have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact (mul_eq_zero.mp h2I).resolve_left hne

/-- On the concrete signature-`(1, 1)` universal cover `OTUniversalCover NumberField.Cubic23Field`,
the paper's own `(1, 1)`-form `otTildeForm` is strictly positive on `(v, I v)` for a nonzero real
tangent vector `v`, hence nonzero. -/
theorem otTildeForm_cubic23_ne_zero :
    otTildeForm NumberField.Cubic23Field ≠ 0 := by
  intro hzero
  let z := OTUniversalCover.basePoint (K := NumberField.Cubic23Field)
  let v : OTAmbientSpace NumberField.Cubic23Field := (fun _ ↦ (1 : ℂ), fun _ ↦ 0)
  have heval := otTildeForm_eval₂ (K := NumberField.Cubic23Field) z v (Complex.I • v)
  have hz_im : ∀ w : RealPlace NumberField.Cubic23Field, (z.1.1 w).im = 1 := fun _ ↦ Complex.I_im
  have hpos : 0 < (otTildeForm NumberField.Cubic23Field).eval₂ z v (Complex.I • v) := by
    rw [heval]
    have hterm : ∀ w : RealPlace NumberField.Cubic23Field,
        (2 * (z.1.1 w).im ^ 2)⁻¹ *
          ((v.1 w).re * ((Complex.I • v).1 w).im - (v.1 w).im * ((Complex.I • v).1 w).re) =
          1 / 2 := by
      intro w
      simp only [v, hz_im w, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_one,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (RealPlace NumberField.Cubic23Field) = 1 :=
      NumberField.nrRealPlaces_cubic23Field
    rw [hcard]
    norm_num
  have h0 : (otTildeForm NumberField.Cubic23Field).eval₂ z v (Complex.I • v) = 0 := by
    let v' : TangentSpace 𝓘(ℝ, OTAmbientSpace NumberField.Cubic23Field) z := v
    let w' : TangentSpace 𝓘(ℝ, OTAmbientSpace NumberField.Cubic23Field) z := Complex.I • v
    change (otTildeForm NumberField.Cubic23Field).eval₂ z v' w' = 0
    rw [hzero, SmoothBundleForm.eval₂_apply]
    simp
  linarith

/-! ### Definition 2.8: Non-Constant Kernel Rank for `i ∂ ∂bar |z₁|⁴` -/

/-- Smooth quartic transverse potential `ψ(z₁, z₂) = |z₁|⁴ = (z₁.re² + z₁.im²)²` on `ℂ × ℂ`. -/
def quarticTransversePotential : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p ↦ (p.1.re * p.1.re + p.1.im * p.1.im) * (p.1.re * p.1.re + p.1.im * p.1.im),
    by
      have hsq : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1.re * p.1.re + p.1.im * p.1.im) :=
        ((Complex.reCLM.contDiff.comp contDiff_fst).mul
            (Complex.reCLM.contDiff.comp contDiff_fst)).add
          ((Complex.imCLM.contDiff.comp contDiff_fst).mul
            (Complex.imCLM.contDiff.comp contDiff_fst))
      exact (hsq.mul hsq).contMDiff⟩

/-- Coordinate evaluation of `quarticTransversePotential`. -/
@[simp]
theorem quarticTransversePotential_apply (p : ℂ × ℂ) :
    quarticTransversePotential p =
      (p.1.re * p.1.re + p.1.im * p.1.im) * (p.1.re * p.1.re + p.1.im * p.1.im) := by
  rfl

/-- Exact smooth `(1, 1)`-form `ω = (1/2) d d^c |z₁|⁴ = 8 |z₁|² dx₁ ∧ dy₁` on `ℂ × ℂ`. -/
noncomputable def quarticSemipositiveForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  realIDelDelBar (ℂ × ℂ) quarticTransversePotential

/-- `quarticSemipositiveForm` is `d`-closed on `ℂ × ℂ`. -/
theorem isClosed_quarticSemipositiveForm : quarticSemipositiveForm.IsClosed :=
  isClosed_realIDelDelBar quarticTransversePotential

/-- Explicit evaluation of `quarticSemipositiveForm`:
`ω_p(v, w) = 8 (p₁.re² + p₁.im²) (v₁.re w₁.im - v₁.im w₁.re)`. -/
theorem quarticSemipositiveForm_eval₂ (p v w : ℂ × ℂ) :
    quarticSemipositiveForm.eval₂ p v w =
      8 * (p.1.re * p.1.re + p.1.im * p.1.im) * (v.1.re * w.1.im - v.1.im * w.1.re) := by
  have hψ_fn : (quarticTransversePotential : ℂ × ℂ → ℝ) =
      fun q ↦ (q.1.re * q.1.re + q.1.im * q.1.im) * (q.1.re * q.1.re + q.1.im * q.1.im) :=
    funext quarticTransversePotential_apply
  let reL : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let imL : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hre : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.re) reL q := fun q ↦
    (Complex.reCLM.hasFDerivAt (x := q.1)).comp q hasFDerivAt_fst
  have him : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.im) imL q := fun q ↦
    (Complex.imCLM.hasFDerivAt (x := q.1)).comp q hasFDerivAt_fst
  have hsq : ∀ q : ℂ × ℂ, HasFDerivAt (fun x : ℂ × ℂ ↦ x.1.re * x.1.re + x.1.im * x.1.im)
      ((q.1.re • reL + q.1.re • reL) + (q.1.im • imL + q.1.im • imL)) q := fun q ↦
    ((hre q).fun_mul (hre q)).fun_add ((him q).fun_mul (him q))
  have hΘ : ∀ (q u : ℂ × ℂ),
      (realHalfDC (ℂ × ℂ) quarticTransversePotential).1 q ![u] =
        2 * (q.1.re * q.1.re + q.1.im * q.1.im) * (q.1.re * u.1.im - q.1.im * u.1.re) := by
    intro q u
    rw [realHalfDC_apply (E := ℂ × ℂ) quarticTransversePotential q u,
      mvfderiv_eq_fderiv_apply, hψ_fn]
    have huJ : (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) q u : ℂ × ℂ) =
        Complex.I • u :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) q u
    have hdψ := (hsq q).fun_mul (hsq q)
    rw [huJ, hdψ.fderiv]
    simp only [add_apply, smul_apply, reL, imL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Complex.reCLM_apply, Complex.imCLM_apply, Prod.smul_fst,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add]
    ring
  let Θ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
    (realHalfDC (ℂ × ℂ) quarticTransversePotential).1
  have hdΘ : Differentiable ℝ Θ :=
    (isSmoothForm_modelSpace_iff.1
      (realHalfDC (ℂ × ℂ) quarticTransversePotential).isSmoothForm).differentiable (by simp)
  let v' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := v
  let w' : TangentSpace 𝓘(ℝ, ℂ × ℂ) p := w
  have heval : quarticSemipositiveForm.eval₂ p v w =
      (quarticSemipositiveForm.1 p) ![v', w'] :=
    SmoothBundleForm.eval₂_apply quarticSemipositiveForm p v' w'
  rw [heval, quarticSemipositiveForm, coe_realIDelDelBar]
  change (mextDeriv Θ p) ![v, w] = _
  rw [mextDeriv_eq_extDeriv Θ p]
  change (extDeriv Θ p) ![v, w] = _
  rw [extDeriv_apply_pair_of_differentiableAt (hdΘ p) v w]
  have hcoord : ∀ (u q : ℂ × ℂ),
      Θ q (fun _ ↦ u) =
        2 * (q.1.re * q.1.re + q.1.im * q.1.im) * (q.1.re * u.1.im - q.1.im * u.1.re) := by
    intro u q
    have hu : (fun _ : Fin 1 ↦ u) = ![u] := funext fun i ↦ match i with | ⟨0, _⟩ => rfl
    rw [hu]
    exact hΘ q u
  have hd_u : ∀ u : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ ↦ Θ q (fun _ ↦ u))
      ((2 * (p.1.re * p.1.re + p.1.im * p.1.im)) • (u.1.im • reL - u.1.re • imL) +
        (u.1.im * p.1.re - u.1.re * p.1.im) •
          ((2 : ℝ) • ((p.1.re • reL + p.1.re • reL) + (p.1.im • imL + p.1.im • imL)))) p := by
    intro u
    have hfun : (fun q : ℂ × ℂ ↦ Θ q (fun _ ↦ u)) =
        fun q : ℂ × ℂ ↦
          (2 * (q.1.re * q.1.re + q.1.im * q.1.im)) * (u.1.im * q.1.re - u.1.re * q.1.im) := by
      ext q
      rw [hcoord u q]
      ring
    rw [hfun]
    have h1 : HasFDerivAt (fun q : ℂ × ℂ ↦ 2 * (q.1.re * q.1.re + q.1.im * q.1.im))
        ((2 : ℝ) • ((p.1.re • reL + p.1.re • reL) + (p.1.im • imL + p.1.im • imL))) p :=
      (hsq p).const_mul 2
    have h2 : HasFDerivAt (fun q : ℂ × ℂ ↦ u.1.im * q.1.re - u.1.re * q.1.im)
        (u.1.im • reL - u.1.re • imL) p :=
      ((hre p).const_mul u.1.im).sub ((him p).const_mul u.1.re)
    exact h1.fun_mul h2
  rw [(hd_u w).fderiv, (hd_u v).fderiv]
  simp only [add_apply, sub_apply, smul_apply, reL, imL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

/-- `quarticSemipositiveForm` is a semipositive `(1, 1)`-form on `ℂ × ℂ`. -/
theorem isSemipositive_quarticSemipositiveForm :
    quarticSemipositiveForm.IsSemipositive (ℂ × ℂ) := by
  rw [SmoothTwoForm.isSemipositive_iff]
  refine ⟨invariant_realIDelDelBar quarticTransversePotential, fun p v ↦ ?_⟩
  let v₀ : ℂ × ℂ := v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v =
      ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
  rw [hJ, quarticSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
  simp only [Prod.smul_fst, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  have h1 : 0 ≤ p.1.re * p.1.re + p.1.im * p.1.im := by
    nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im]
  have h2 : 0 ≤ v₀.1.re * v₀.1.re - v₀.1.im * -v₀.1.im := by
    nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
  nlinarith

/-- At `p = (0, 0) : ℂ × ℂ`, the pointwise zero kernel of `quarticSemipositiveForm` has real
dimension `4`. -/
theorem finrank_ker_quarticSemipositiveForm_zero :
    Module.finrank ℝ (LinearMap.ker (quarticSemipositiveForm.bilinFormAt ((0, 0) : ℂ × ℂ))) =
      4 := by
  let p0 : ℂ × ℂ := (0, 0)
  have htop : LinearMap.ker (quarticSemipositiveForm.bilinFormAt p0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero
      isSemipositive_quarticSemipositiveForm p0 v]
    let v₀ : ℂ × ℂ := v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p0 v =
        ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p0) :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p0 v₀
    rw [hJ, quarticSemipositiveForm_eval₂ p0 v₀ (Complex.I • v₀)]
    simp [p0]
  rw [htop, finrank_top]
  change Module.finrank ℝ (ℂ × ℂ) = 4
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- At `p = (1, 0) : ℂ × ℂ`, the pointwise zero kernel of `quarticSemipositiveForm` has real
dimension `2`. -/
theorem finrank_ker_quarticSemipositiveForm_one :
    Module.finrank ℝ (LinearMap.ker (quarticSemipositiveForm.bilinFormAt ((1, 0) : ℂ × ℂ))) =
      2 := by
  let p : ℂ × ℂ := (1, 0)
  let e : TangentSpace 𝓘(ℝ, ℂ × ℂ) p ≃ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker (quarticSemipositiveForm.bilinFormAt p) =
      (LinearMap.range (LinearMap.inr ℝ ℂ ℂ)).comap e.toLinearMap := by
    ext v
    rw [SmoothTwoForm.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero
      isSemipositive_quarticSemipositiveForm p v, Submodule.mem_comap, LinearMap.mem_range]
    let v₀ : ℂ × ℂ := v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v =
        ((Complex.I • v₀ : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) p v₀
    rw [hJ, quarticSemipositiveForm_eval₂ p v₀ (Complex.I • v₀)]
    simp only [p, Prod.smul_fst, smul_eq_mul, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    change 8 * (1 + 0) * (v₀.1.re * v₀.1.re - v₀.1.im * -v₀.1.im) = 0 ↔
      ∃ y : ℂ, ((0 : ℂ), y) = v₀
    constructor
    · intro h
      have hre : v₀.1.re = 0 := by nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
      have him : v₀.1.im = 0 := by nlinarith [sq_nonneg v₀.1.re, sq_nonneg v₀.1.im]
      exact ⟨v₀.2, Prod.ext (Complex.ext hre him).symm rfl⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      simp
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.snd h)]
  exact Complex.finrank_real_complex

/-- Even for an exact (hence closed) semipositive `(1, 1)`-form on the connected complex manifold
`ℂ × ℂ`, the pointwise zero-kernel dimension can jump (`4 ≠ 2`), so defining a zero-foliation
subbundle requires closedness and constant kernel rank. -/
theorem quarticSemipositiveForm_kernel_rank_not_constant :
    Module.finrank ℝ (LinearMap.ker (quarticSemipositiveForm.bilinFormAt ((0, 0) : ℂ × ℂ))) ≠
      Module.finrank ℝ (LinearMap.ker (quarticSemipositiveForm.bilinFormAt ((1, 0) : ℂ × ℂ))) := by
  rw [finrank_ker_quarticSemipositiveForm_zero, finrank_ker_quarticSemipositiveForm_one]
  decide

end Papers.arxiv_1111_3828
