module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Parks, J. E. Gray, "Variance Control
   in Weak Value Measurement Pointers", arXiv:1104.3639 (v1), https://arxiv.org/abs/1104.3639,
   DOI: https://doi.org/10.1103/PhysRevA.84.012116. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral

/-!
# Schwartz Pointer Subspace, Canonical Operators, Translations, and Hermite Modes

Constructs the Schwartz pointer domain in $L^2(\mathbb{R}; \mathbb{C})$, position, momentum,
and oscillator operators, $L^2$-differentiable translations, and complexified Hermite eigenmodes.

## Main declarations

- `schwartzLpMap`, `schwartzSubspace`, `schwartzEquivSubspace`: Schwartz submodule of
  $L^2(\mathbb{R}; \mathbb{C})$ and linear equivalence with $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `schwartzPosOp`, `schwartzDerivOp`, `schwartzMomOp`, `schwartzHarmonicOscOp`: canonical
  operators, symmetry, and CCR $[q, p] = i\hbar I$.
- `schwartzTranslate`, `hasDerivAt_schwartzTranslate`, `hasDerivAt_schwartzPosOp_translate`,
  `hasDerivAt_schwartzPosOpSq_translate`, `hasDerivAt_schwartzMomOp_translate`,
  `hasDerivAt_schwartzMomOpSq_translate`: translations $S(s)$ and $L^2$ derivatives at $s = 0$.
- `hermiteSchwartzComplex`, `hermiteMode`: complexified Hermite modes and unit-scale eigenmodes.

## Source correspondence

Provides the concrete $L^2(\mathbb{R}; \mathbb{C})$ Schwartz pointer domain and translation
operator $\widehat{S}(s) = e^{-is\widehat{p}/\hbar}$ underlying Sections 2–3 of
`main.tex` (`arXiv:1104.3639v1`, `L139–173`, `L320–321`).
-/

public section

namespace Papers.arxiv_1104_3639

open MeasureTheory
open scoped InnerProductSpace SchwartzMap

section SchwartzSubspace

/-- Embedding of $\mathcal{S}(\mathbb{R}, \mathbb{C})$ into $L^2(\mathbb{R}; \mathbb{C})$. -/
noncomputable def schwartzLpMap : 𝓢(ℝ, ℂ) →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap
/-- Definitional expansion of `schwartzLpMap`. -/
lemma schwartzLpMap_def :
    schwartzLpMap = (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap := by rfl
/-- Applying `schwartzLpMap` yields the `Lp` equivalence class. -/
@[simp, grind =] lemma schwartzLpMap_apply (f : 𝓢(ℝ, ℂ)) :
    schwartzLpMap f = f.toLp 2 (volume : Measure ℝ) := by rfl

/-- The embedding `schwartzLpMap` into $L^2(\mathbb{R}; \mathbb{C})$ is injective. -/
theorem schwartzLpMap_injective : Function.Injective schwartzLpMap :=
  SchwartzMap.injective_toLp 2 (volume : Measure ℝ)

/-- The Schwartz pointer domain as a complex submodule of $L^2(\mathbb{R}; \mathbb{C})$. -/
noncomputable def schwartzSubspace : Submodule ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range schwartzLpMap
/-- Definitional expansion of `schwartzSubspace`. -/
lemma schwartzSubspace_def : schwartzSubspace = LinearMap.range schwartzLpMap := by rfl
/-- Membership characterization for `schwartzSubspace`. -/
@[simp, grind =] lemma mem_schwartzSubspace_iff
    (φ : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    φ ∈ schwartzSubspace ↔ ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 (volume : Measure ℝ) = φ := by
  rw [schwartzSubspace_def, LinearMap.mem_range]; rfl

/-- Complex linear equivalence between $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and
`schwartzSubspace`. -/
noncomputable def schwartzEquivSubspace : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] schwartzSubspace :=
  LinearEquiv.ofBijective
    (schwartzLpMap.codRestrict schwartzSubspace fun f ↦
      (mem_schwartzSubspace_iff (schwartzLpMap f)).mpr ⟨f, rfl⟩)
    ⟨fun _ _ h ↦ schwartzLpMap_injective (congrArg Subtype.val h), fun φ ↦ by
      obtain ⟨f, hf⟩ := (mem_schwartzSubspace_iff φ.1).mp φ.2; exact ⟨f, Subtype.ext hf⟩⟩
/-- Definitional characterization of `schwartzEquivSubspace` on elements. -/
lemma schwartzEquivSubspace_def (f : 𝓢(ℝ, ℂ)) :
    schwartzEquivSubspace f = ⟨f.toLp 2 (volume : Measure ℝ),
      (mem_schwartzSubspace_iff (f.toLp 2 (volume : Measure ℝ))).mpr ⟨f, rfl⟩⟩ := by rfl
/-- Coercing `schwartzEquivSubspace f` to $L^2(\mathbb{R}; \mathbb{C})$ gives `toLp`. -/
@[simp, grind =] lemma schwartzEquivSubspace_apply (f : 𝓢(ℝ, ℂ)) :
    (schwartzEquivSubspace f : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) =
      f.toLp 2 (volume : Measure ℝ) := by rfl
/-- Re-embedding `schwartzEquivSubspace.symm φ` recovers the underlying $L^2$ vector `φ`. -/
@[simp, grind =] lemma schwartzEquivSubspace_symm_toLp (φ : schwartzSubspace) :
    (schwartzEquivSubspace.symm φ).toLp 2 (volume : Measure ℝ) =
      (φ : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [← schwartzEquivSubspace_apply, LinearEquiv.apply_symm_apply]

/-- Inner product of two Schwartz functions inside `schwartzSubspace`. -/
theorem inner_schwartzSubspace (f g : 𝓢(ℝ, ℂ)) :
    ⟪schwartzEquivSubspace f, schwartzEquivSubspace g⟫_ℂ =
      ∫ x : ℝ, starRingEnd ℂ (f x) * g x := by
  rw [Submodule.coe_inner, schwartzEquivSubspace_apply, schwartzEquivSubspace_apply,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 (volume : Measure ℝ), g.coeFn_toLp 2 (volume : Measure ℝ)]
    with x hfx hgx; rw [hfx, hgx, RCLike.inner_apply, mul_comm]

/-- Inner product on `schwartzSubspace` expressed via `schwartzEquivSubspace.symm`. -/
theorem inner_schwartzSubspace_symm (φ ψ : schwartzSubspace) :
    ⟪φ, ψ⟫_ℂ = ∫ x : ℝ,
      starRingEnd ℂ (schwartzEquivSubspace.symm φ x) * schwartzEquivSubspace.symm ψ x := by
  simpa using
    inner_schwartzSubspace (schwartzEquivSubspace.symm φ) (schwartzEquivSubspace.symm ψ)

/-- Squared $L^2$ norm of `schwartzEquivSubspace f`. -/
theorem norm_sq_schwartzEquivSubspace (f : 𝓢(ℝ, ℂ)) :
    ‖schwartzEquivSubspace f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hnorm : ‖schwartzEquivSubspace f‖ = (∫ x : ℝ, ‖f x‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    change ‖f.toLp 2 (volume : Measure ℝ)‖ = _
    rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]; simp [ENNReal.toReal_ofNat]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

end SchwartzSubspace

section CanonicalOperators

/-- Position multiplication operator on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def schwartzPosCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
/-- Definitional expansion of `schwartzPosCLM`. -/
lemma schwartzPosCLM_def :
    schwartzPosCLM = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by rfl
/-- Pointwise evaluation of `schwartzPosCLM`. -/
@[simp, grind =] lemma schwartzPosCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzPosCLM f x = (x : ℂ) * f x := by
  have htg : Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth
  rw [schwartzPosCLM_def, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

/-- Differentiation operator on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def schwartzDerivCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ
/-- Definitional expansion of `schwartzDerivCLM`. -/
lemma schwartzDerivCLM_def : schwartzDerivCLM = SchwartzMap.derivCLM ℂ ℂ := by rfl
/-- Pointwise evaluation of `schwartzDerivCLM`. -/
@[simp, grind =] lemma schwartzDerivCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzDerivCLM f x = deriv f x := by rfl

/-- Canonical position operator $\hat{q}$ on `schwartzSubspace`. -/
noncomputable def schwartzPosOp : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  schwartzEquivSubspace.toLinearMap ∘ₗ
    schwartzPosCLM.toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap
/-- Definitional expansion of `schwartzPosOp`. -/
lemma schwartzPosOp_def : schwartzPosOp = schwartzEquivSubspace.toLinearMap ∘ₗ
    schwartzPosCLM.toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap := by rfl
/-- Evaluation of `schwartzPosOp` on `φ : schwartzSubspace`. -/
@[simp, grind =] lemma schwartzPosOp_apply (φ : schwartzSubspace) :
    schwartzPosOp φ = schwartzEquivSubspace (schwartzPosCLM (schwartzEquivSubspace.symm φ)) := by
  rfl
/-- Action of `schwartzPosOp` on embedded Schwartz functions. -/
lemma schwartzPosOp_schwartzEquivSubspace (f : 𝓢(ℝ, ℂ)) :
    schwartzPosOp (schwartzEquivSubspace f) = schwartzEquivSubspace (schwartzPosCLM f) := by simp

/-- Canonical differentiation operator $d/dx$ on `schwartzSubspace`. -/
noncomputable def schwartzDerivOp : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  schwartzEquivSubspace.toLinearMap ∘ₗ
    schwartzDerivCLM.toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap
/-- Definitional expansion of `schwartzDerivOp`. -/
lemma schwartzDerivOp_def : schwartzDerivOp = schwartzEquivSubspace.toLinearMap ∘ₗ
    schwartzDerivCLM.toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap := by rfl
/-- Evaluation of `schwartzDerivOp` on `φ : schwartzSubspace`. -/
@[simp, grind =] lemma schwartzDerivOp_apply (φ : schwartzSubspace) :
    schwartzDerivOp φ =
      schwartzEquivSubspace (schwartzDerivCLM (schwartzEquivSubspace.symm φ)) := by rfl
/-- Action of `schwartzDerivOp` on embedded Schwartz functions. -/
lemma schwartzDerivOp_schwartzEquivSubspace (f : 𝓢(ℝ, ℂ)) :
    schwartzDerivOp (schwartzEquivSubspace f) =
      schwartzEquivSubspace (schwartzDerivCLM f) := by simp

/-- Canonical momentum operator $\hat{p} = -i\hbar\,\frac{d}{dx}$ on `schwartzSubspace`. -/
noncomputable def schwartzMomOp (ħ : ℝ) : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  (-Complex.I * (ħ : ℂ)) • schwartzDerivOp
/-- Definitional expansion of `schwartzMomOp`. -/
lemma schwartzMomOp_def (ħ : ℝ) :
    schwartzMomOp ħ = (-Complex.I * (ħ : ℂ)) • schwartzDerivOp := by rfl
/-- Evaluation of `schwartzMomOp ħ` on `φ : schwartzSubspace`. -/
@[simp, grind =] lemma schwartzMomOp_apply (ħ : ℝ) (φ : schwartzSubspace) :
    schwartzMomOp ħ φ = (-Complex.I * (ħ : ℂ)) • schwartzDerivOp φ := by rfl

/-- Rescaling momentum by $i/\hbar$ recovers differentiation when $\hbar \neq 0$. -/
lemma smul_schwartzMomOp_eq_schwartzDerivOp {ħ : ℝ} (hħ : ħ ≠ 0) :
    (Complex.I / (ħ : ℂ)) • schwartzMomOp ħ = schwartzDerivOp := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  rw [schwartzMomOp_def, smul_smul, show (Complex.I / (ħ : ℂ)) * (-Complex.I * (ħ : ℂ)) = 1 by
    field_simp [hħc]; simp [Complex.I_sq], one_smul]

/-- Rescaling momentum by $-i/\hbar$ gives minus differentiation when $\hbar \neq 0$. -/
lemma neg_smul_schwartzMomOp_eq_neg_schwartzDerivOp {ħ : ℝ} (hħ : ħ ≠ 0) :
    (-Complex.I / (ħ : ℂ)) • schwartzMomOp ħ = -schwartzDerivOp := by
  rw [neg_div, neg_smul, smul_schwartzMomOp_eq_schwartzDerivOp hħ]

/-- Harmonic oscillator Hamiltonian $\frac{1}{2m}\hat{p}^2 + \frac{1}{2}m\omega^2\hat{q}^2$. -/
noncomputable def schwartzHarmonicOscOp (m ω ħ : ℝ) : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  (1 / (2 * m : ℂ)) • (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) +
    ((m * ω ^ 2 / 2 : ℝ) : ℂ) • (schwartzPosOp ∘ₗ schwartzPosOp)
/-- Definitional expansion of `schwartzHarmonicOscOp`. -/
lemma schwartzHarmonicOscOp_def (m ω ħ : ℝ) :
    schwartzHarmonicOscOp m ω ħ = (1 / (2 * m : ℂ)) • (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) +
      ((m * ω ^ 2 / 2 : ℝ) : ℂ) • (schwartzPosOp ∘ₗ schwartzPosOp) := by rfl
/-- Evaluation of `schwartzHarmonicOscOp` on `φ : schwartzSubspace`. -/
@[simp, grind =] lemma schwartzHarmonicOscOp_apply (m ω ħ : ℝ) (φ : schwartzSubspace) :
    schwartzHarmonicOscOp m ω ħ φ = (1 / (2 * m : ℂ)) • schwartzMomOp ħ (schwartzMomOp ħ φ) +
      ((m * ω ^ 2 / 2 : ℝ) : ℂ) • schwartzPosOp (schwartzPosOp φ) := by rfl

/-- The canonical position operator `schwartzPosOp` is symmetric on `schwartzSubspace`. -/
theorem schwartzPosOp_isSymmetric : schwartzPosOp.IsSymmetric := fun u v ↦ by
  simp only [schwartzPosOp_apply, inner_schwartzSubspace_symm, LinearEquiv.symm_apply_apply,
    schwartzPosCLM_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp; ring)

private lemma deriv_postcomp_conj (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x = starRingEnd ℂ (deriv f x) := by
  change deriv (fun y : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f y)) x = _
  simpa [Function.comp_def] using
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv

/-- The canonical momentum operator `schwartzMomOp ħ` is symmetric on `schwartzSubspace`. -/
theorem schwartzMomOp_isSymmetric (ħ : ℝ) : (schwartzMomOp ħ).IsSymmetric := fun u v ↦ by
  let f := schwartzEquivSubspace.symm u; let g := schwartzEquivSubspace.symm v
  let fConj := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  rw [← LinearEquiv.apply_symm_apply schwartzEquivSubspace u,
    ← LinearEquiv.apply_symm_apply schwartzEquivSubspace v]
  simp only [schwartzMomOp_apply, schwartzDerivOp_schwartzEquivSubspace, inner_smul_left,
    inner_smul_right, inner_schwartzSubspace, schwartzDerivCLM_apply]
  rw [show (∫ x : ℝ, starRingEnd ℂ (f x) * deriv g x) = ∫ x : ℝ, fConj x * deriv g x from
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [fConj]),
    show (∫ x : ℝ, starRingEnd ℂ (deriv f x) * g x) = ∫ x : ℝ, deriv fConj x * g x from
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [fConj]; rw [deriv_postcomp_conj]),
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fConj g]; simp

/-- The harmonic oscillator Hamiltonian `schwartzHarmonicOscOp m ω ħ` is symmetric. -/
theorem schwartzHarmonicOscOp_isSymmetric (m ω ħ : ℝ) :
    (schwartzHarmonicOscOp m ω ħ).IsSymmetric := by
  have hm : (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ).IsSymmetric := fun _ _ ↦
    (schwartzMomOp_isSymmetric ħ _ _).trans (schwartzMomOp_isSymmetric ħ _ _)
  have hq : (schwartzPosOp ∘ₗ schwartzPosOp).IsSymmetric := fun _ _ ↦
    (schwartzPosOp_isSymmetric _ _).trans (schwartzPosOp_isSymmetric _ _)
  rw [schwartzHarmonicOscOp_def]
  exact (hm.smul (by simp [map_ofNat])).add (hq.smul (Complex.conj_ofReal _))

private lemma deriv_mul_coe_real (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ (y : ℂ) * f y) x = f x + (x : ℂ) * deriv f x := by
  simpa [Pi.mul_def] using (((hasDerivAt_id x).ofReal_comp).mul (f.hasDerivAt x)).deriv

/-- Position-derivative commutator $[q, d/dx] = -\mathrm{id}$ on `schwartzSubspace`. -/
theorem commutatorOp_schwartzPosOp_schwartzDerivOp :
    QuantumInformation.commutatorOp schwartzPosOp schwartzDerivOp = -LinearMap.id := by
  refine LinearMap.ext fun φ ↦ ?_
  rw [← LinearEquiv.apply_symm_apply schwartzEquivSubspace φ]
  simp only [QuantumInformation.commutatorOp_apply, schwartzPosOp_schwartzEquivSubspace,
    schwartzDerivOp_schwartzEquivSubspace, LinearMap.neg_apply, LinearMap.id_apply]
  rw [← map_neg, ← map_sub]; congr 1; refine SchwartzMap.ext fun x ↦ ?_
  simp only [sub_apply, neg_apply, schwartzPosCLM_apply, schwartzDerivCLM_apply]
  rw [show (⇑(schwartzPosCLM (schwartzEquivSubspace.symm φ)) : ℝ → ℂ) =
    fun y : ℝ ↦ (y : ℂ) * schwartzEquivSubspace.symm φ y from funext fun _ ↦
    schwartzPosCLM_apply _ _, deriv_mul_coe_real]; ring

/-- Canonical commutation relation $[q, p] = i\hbar\,\mathrm{id}$ on `schwartzSubspace`. -/
theorem commutatorOp_schwartzPosOp_schwartzMomOp (ħ : ℝ) :
    QuantumInformation.commutatorOp schwartzPosOp (schwartzMomOp ħ) =
      (Complex.I * (ħ : ℂ)) • LinearMap.id := by
  rw [schwartzMomOp_def, QuantumInformation.commutatorOp_smul_right,
    commutatorOp_schwartzPosOp_schwartzDerivOp, smul_neg, ← neg_smul]; congr 1; ring

/-- Position commutes with quadratic potentials $c q^2$ on `schwartzSubspace`. -/
theorem commutatorOp_schwartzPosOp_potential (c : ℂ) :
    QuantumInformation.commutatorOp schwartzPosOp (c • (schwartzPosOp ∘ₗ schwartzPosOp)) = 0 := by
  simp [QuantumInformation.commutatorOp_smul_right, QuantumInformation.commutatorOp_comp_right,
    QuantumInformation.commutatorOp_self]

end CanonicalOperators

section TranslationFamily

/-- Translation operator $f \mapsto (x \mapsto f(x - s))$ on Schwartz space. -/
noncomputable def schwartzTranslateCLM (s : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ s
/-- Definitional expansion of `schwartzTranslateCLM`. -/
lemma schwartzTranslateCLM_def (s : ℝ) :
    schwartzTranslateCLM s = SchwartzMap.compSubConstCLM ℂ s := by rfl
/-- Pointwise evaluation of `schwartzTranslateCLM`. -/
@[simp, grind =] lemma schwartzTranslateCLM_apply (s : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzTranslateCLM s f x = f (x - s) := by rfl
/-- Translation by $0$ on Schwartz space is the identity. -/
@[simp] lemma schwartzTranslateCLM_zero :
    schwartzTranslateCLM 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM_zero
/-- Composing translations adds the shifts on Schwartz space. -/
lemma schwartzTranslateCLM_comp (s t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    schwartzTranslateCLM t (schwartzTranslateCLM s f) = schwartzTranslateCLM (s + t) f :=
  SchwartzMap.compSubConstCLM_comp f s t

/-- Translation operator $S(s)$ lifted to `schwartzSubspace`. -/
noncomputable def schwartzTranslate (s : ℝ) : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  schwartzEquivSubspace.toLinearMap ∘ₗ
    (schwartzTranslateCLM s).toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap
/-- Definitional expansion of `schwartzTranslate`. -/
lemma schwartzTranslate_def (s : ℝ) : schwartzTranslate s = schwartzEquivSubspace.toLinearMap ∘ₗ
    (schwartzTranslateCLM s).toLinearMap ∘ₗ schwartzEquivSubspace.symm.toLinearMap := by rfl
/-- Evaluation of `schwartzTranslate s` on `φ : schwartzSubspace`. -/
@[simp, grind =] lemma schwartzTranslate_apply (s : ℝ) (φ : schwartzSubspace) :
    schwartzTranslate s φ =
      schwartzEquivSubspace (schwartzTranslateCLM s (schwartzEquivSubspace.symm φ)) := by rfl
/-- Action of `schwartzTranslate s` on embedded Schwartz functions. -/
lemma schwartzTranslate_schwartzEquivSubspace (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    schwartzTranslate s (schwartzEquivSubspace f) =
      schwartzEquivSubspace (schwartzTranslateCLM s f) := by simp
/-- Translation by $0$ on `schwartzSubspace` is the identity operator. -/
@[simp] lemma schwartzTranslate_zero : schwartzTranslate 0 = LinearMap.id := by ext φ; simp
/-- Composition law for `schwartzTranslate`. -/
lemma schwartzTranslate_comp (s t : ℝ) :
    schwartzTranslate t ∘ₗ schwartzTranslate s = schwartzTranslate (s + t) := by
  ext φ; simp [schwartzTranslateCLM_comp]
/-- Pointwise composition law for `schwartzTranslate`. -/
lemma schwartzTranslate_add (s t : ℝ) (φ : schwartzSubspace) :
    schwartzTranslate t (schwartzTranslate s φ) = schwartzTranslate (s + t) φ :=
  DFunLike.congr_fun (schwartzTranslate_comp s t) φ

/-- Translations preserve the inner product on `schwartzSubspace`. -/
theorem inner_schwartzTranslate (s : ℝ) (φ ψ : schwartzSubspace) :
    ⟪schwartzTranslate s φ, schwartzTranslate s ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [inner_schwartzSubspace_symm, inner_schwartzSubspace_symm φ ψ]
  simp only [schwartzTranslate_apply, LinearEquiv.symm_apply_apply, schwartzTranslateCLM_apply]
  exact integral_sub_right_eq_self (fun x ↦
    starRingEnd ℂ (schwartzEquivSubspace.symm φ x) * schwartzEquivSubspace.symm ψ x) s

/-- Translations are isometric on `schwartzSubspace`. -/
theorem norm_schwartzTranslate (s : ℝ) (φ : schwartzSubspace) :
    ‖schwartzTranslate s φ‖ = ‖φ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (by
    simpa [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K] using inner_schwartzTranslate s φ φ))

private lemma second_order_taylor_bound (f : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x s : ℝ), |s| ≤ 1 / 2 →
      ‖f (x - s) - f x + (s : ℂ) * deriv f x‖ ≤ C * s ^ 2 / (1 + |x|) ^ 2 := by
  let f₂ := schwartzDerivCLM (schwartzDerivCLM f)
  obtain ⟨C₀, _, hC₀⟩ := f₂.decay 0 0; obtain ⟨C₂, _, hC₂⟩ := f₂.decay 2 0
  let M : ℝ := 2 * C₀ + 2 * C₂
  have hdecay : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖f₂ y‖ ≤ M := fun y ↦ by
    have h0 : ‖f₂ y‖ ≤ C₀ := by simpa [iteratedFDeriv_zero_eq_comp] using hC₀ y
    have h2 : |y| ^ 2 * ‖f₂ y‖ ≤ C₂ := by simpa [iteratedFDeriv_zero_eq_comp] using hC₂ y
    exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|y| - 1)] :
      (1 + |y|) ^ 2 ≤ 2 + 2 * |y| ^ 2) (norm_nonneg _)).trans (by linarith)
  have hM : 0 ≤ M := (mul_nonneg (sq_nonneg _) (norm_nonneg (f₂ 0))).trans (hdecay 0)
  refine ⟨4 * M, by positivity, fun x s hs ↦ ?_⟩
  let B := Metric.closedBall x |s|
  have hB : Convex ℝ B := convex_closedBall x |s|
  have hxB : x ∈ B := Metric.mem_closedBall_self (abs_nonneg s)
  have hf2 : ∀ y ∈ B, ‖deriv (schwartzDerivCLM f) y‖ ≤ 4 * M / (1 + |x|) ^ 2 := fun y hy ↦ by
    have h1 : |y - x| ≤ |s| := by simpa [B, dist_eq_norm] using hy
    have : |x| ≤ |y - x| + |y| := by simpa [abs_sub_comm] using abs_add_le (x - y) y
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg x, abs_nonneg y] :
      (1 + |x|) ^ 2 ≤ 4 * (1 + |y|) ^ 2) (norm_nonneg (f₂ y))).trans (by linarith [hdecay y])
  let r : ℝ → ℂ := fun u ↦ f u - f x - ((u : ℂ) - (x : ℂ)) * deriv f x
  have hrd : ∀ u : ℝ, HasDerivAt r (deriv f u - deriv f x) u := fun u ↦
    ((f.hasDerivAt u).sub_const (f x)).sub
      (by simpa using (((hasDerivAt_id u).sub_const x).ofReal_comp).mul_const (deriv f x))
  have hrem := hB.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun u _ ↦ (hrd u).differentiableAt) (fun u hu ↦ by
      rw [(hrd u).deriv]
      have hle : ‖deriv f u - deriv f x‖ ≤ (4 * M / (1 + |x|) ^ 2) * ‖u - x‖ := by
        simpa [schwartzDerivCLM_apply] using hB.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun y _ ↦ (schwartzDerivCLM f).differentiableAt) hf2 hxB hu
      exact hle.trans (mul_le_mul_of_nonneg_left (by simpa [B, dist_eq_norm] using hu)
        (by positivity)))
    hxB (by simp [B, Metric.mem_closedBall, Real.norm_eq_abs] : x - s ∈ B)
  rw [show r x = 0 by simp [r], show r (x - s) = f (x - s) - f x + (s : ℂ) * deriv f x by
    simp [r], sub_zero, show ‖(x - s) - x‖ = |s| by simp [Real.norm_eq_abs]] at hrem
  exact hrem.trans_eq (by rw [mul_assoc, ← sq, sq_abs]; ring)

private lemma hasDerivAt_schwartzTranslate_aux (f : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ schwartzEquivSubspace (schwartzTranslateCLM s f))
      (-schwartzEquivSubspace (schwartzDerivCLM f)) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  obtain ⟨C, _, hC⟩ := second_order_taylor_bound f
  have hint := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 4) (by norm_num)
  let I : ℝ := ∫ x : ℝ, (1 + ‖x‖) ^ (-(4 : ℝ)); let K : ℝ := Real.sqrt (C ^ 2 * I)
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min (1 / 2) (ε / (K + 1)),
    lt_min (by norm_num) (div_pos hε (by positivity)), fun s hs ↦ ?_⟩
  have hs' : |s| < min (1 / 2) (ε / (K + 1)) := by simpa [Real.dist_eq] using hs
  have hK1 : 0 < K + 1 := by positivity
  have hs_eps : K * |s| ≤ ε :=
    (mul_le_mul_of_nonneg_left (hs'.le.trans (min_le_right _ _)) (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1)
        (div_nonneg hε.le hK1.le)).trans_eq (mul_div_cancel₀ ε hK1.ne'))
  let g : 𝓢(ℝ, ℂ) := schwartzTranslateCLM s f - f + (s : ℂ) • schwartzDerivCLM f
  have hpt : ∀ x : ℝ, ‖g x‖ ^ 2 ≤ C ^ 2 * s ^ 4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun x ↦ by
    rw [show g x = f (x - s) - f x + (s : ℂ) * deriv f x by simp [g]]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hC x s (hs'.le.trans (min_le_left _ _)))
      2).trans_eq ?_
    rw [Real.rpow_neg (by positivity), Real.norm_eq_abs, div_pow, mul_pow, ← pow_mul]
    norm_cast; ring
  have hsq : ‖schwartzEquivSubspace g‖ ^ 2 ≤ (K * s ^ 2) ^ 2 := by
    rw [norm_sq_schwartzEquivSubspace, mul_pow, Real.sq_sqrt (by positivity)]
    have hg := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp
      (g.memLp 2 (volume : Measure ℝ))
    exact (integral_mono hg (hint.const_mul _) hpt).trans_eq (by rw [integral_const_mul]; ring)
  rw [show schwartzEquivSubspace (schwartzTranslateCLM s f) -
      schwartzEquivSubspace (schwartzTranslateCLM 0 f) -
      (s - 0) • (-schwartzEquivSubspace (schwartzDerivCLM f)) = schwartzEquivSubspace g by
    simp only [schwartzTranslateCLM_zero, ContinuousLinearMap.id_apply, sub_zero, smul_neg,
      sub_neg_eq_add, map_add, map_sub, map_smul, ← algebraMap_smul ℂ s, Complex.coe_algebraMap,
      g]]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans (by
    rw [← sq_abs s, sq, ← mul_assoc]
    simpa [Real.norm_eq_abs, sub_zero] using mul_le_mul_of_nonneg_right hs_eps (abs_nonneg s))

/-- Exact $L^2(\mathbb{R}; \mathbb{C})$ differentiability of `schwartzTranslate s φ` at $0$. -/
theorem hasDerivAt_schwartzTranslate (φ : schwartzSubspace) :
    HasDerivAt (fun s : ℝ ↦ schwartzTranslate s φ) (-(schwartzDerivOp φ)) 0 := by
  rw [← LinearEquiv.apply_symm_apply schwartzEquivSubspace φ]
  simpa [schwartzTranslate_schwartzEquivSubspace, schwartzDerivOp_schwartzEquivSubspace] using
    hasDerivAt_schwartzTranslate_aux (schwartzEquivSubspace.symm φ)

/-- Momentum form of `hasDerivAt_schwartzTranslate` for $\hbar \neq 0$. -/
theorem hasDerivAt_schwartzTranslate_mom (φ : schwartzSubspace) {ħ : ℝ} (hħ : ħ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ schwartzTranslate s φ)
      ((-Complex.I / (ħ : ℂ)) • schwartzMomOp ħ φ) 0 := by
  rw [show (-Complex.I / (ħ : ℂ)) • schwartzMomOp ħ φ = -(schwartzDerivOp φ) from
    DFunLike.congr_fun (neg_smul_schwartzMomOp_eq_neg_schwartzDerivOp hħ) φ]
  exact hasDerivAt_schwartzTranslate φ

/-- Commutation relation between `schwartzPosOp` and `schwartzTranslate s`. -/
theorem schwartzPosOp_schwartzTranslate (s : ℝ) (φ : schwartzSubspace) :
    schwartzPosOp (schwartzTranslate s φ) =
      schwartzTranslate s (schwartzPosOp φ) + (s : ℂ) • schwartzTranslate s φ := by
  rw [← LinearEquiv.apply_symm_apply schwartzEquivSubspace φ]
  simp only [schwartzPosOp_schwartzEquivSubspace, schwartzTranslate_schwartzEquivSubspace]
  rw [← map_smul, ← map_add]; congr 1; refine SchwartzMap.ext fun x ↦ ?_
  simp only [add_apply, smul_apply, schwartzPosCLM_apply, schwartzTranslateCLM_apply, smul_eq_mul]
  push_cast; ring

/-- `schwartzDerivOp` commutes with `schwartzTranslate s`. -/
theorem schwartzDerivOp_schwartzTranslate (s : ℝ) (φ : schwartzSubspace) :
    schwartzDerivOp (schwartzTranslate s φ) = schwartzTranslate s (schwartzDerivOp φ) := by
  rw [← LinearEquiv.apply_symm_apply schwartzEquivSubspace φ]
  simp only [schwartzDerivOp_schwartzEquivSubspace, schwartzTranslate_schwartzEquivSubspace]
  congr 1; refine SchwartzMap.ext fun x ↦ ?_
  simp only [schwartzDerivCLM_apply, schwartzTranslateCLM_apply]
  change deriv ((schwartzEquivSubspace.symm φ) ∘ fun y : ℝ ↦ y - s) x = _
  simpa using (((schwartzEquivSubspace.symm φ).hasDerivAt (x - s)).scomp x
    ((hasDerivAt_id x).sub_const s)).deriv

/-- `schwartzMomOp ħ` commutes with `schwartzTranslate s`. -/
theorem schwartzMomOp_schwartzTranslate (ħ s : ℝ) (φ : schwartzSubspace) :
    schwartzMomOp ħ (schwartzTranslate s φ) = schwartzTranslate s (schwartzMomOp ħ φ) := by
  simp only [schwartzMomOp_apply, schwartzDerivOp_schwartzTranslate, map_smul]

private lemma schwartzDerivOp_schwartzPosOp (ψ : schwartzSubspace) :
    schwartzDerivOp (schwartzPosOp ψ) = schwartzPosOp (schwartzDerivOp ψ) + ψ := by
  have hc := DFunLike.congr_fun commutatorOp_schwartzPosOp_schwartzDerivOp ψ
  simp only [QuantumInformation.commutatorOp_apply, LinearMap.neg_apply,
    LinearMap.id_apply] at hc
  rw [← sub_eq_iff_eq_add', ← neg_sub (schwartzPosOp (schwartzDerivOp ψ)), hc, neg_neg]

private lemma hasDerivAt_pos_comm_translate (T : schwartzSubspace →ₗ[ℂ] schwartzSubspace)
    (φ : schwartzSubspace)
    (hT : HasDerivAt (fun s : ℝ ↦ T (schwartzTranslate s φ)) (T (-(schwartzDerivOp φ))) 0)
    (hT' : HasDerivAt (fun s : ℝ ↦ T (schwartzTranslate s (schwartzPosOp φ)))
      (T (-(schwartzDerivOp (schwartzPosOp φ)))) 0) :
    HasDerivAt (fun s : ℝ ↦ (T ∘ₗ schwartzPosOp) (schwartzTranslate s φ))
      ((T ∘ₗ schwartzPosOp) (-(schwartzDerivOp φ))) 0 := by
  have hsum := hT'.add ((by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0).smul hT)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, LinearMap.comp_apply, schwartzPosOp_schwartzTranslate, map_add,
      map_smul]; rfl
  · simp only [Complex.ofReal_zero, zero_smul, one_smul, zero_add, schwartzTranslate_zero,
      LinearMap.id_apply, LinearMap.comp_apply, schwartzDerivOp_schwartzPosOp, map_neg, map_add]
    abel

/-- Exact $L^2(\mathbb{R}; \mathbb{C})$ differentiability of `q (S(s) φ)` at $s = 0$. -/
theorem hasDerivAt_schwartzPosOp_translate (φ : schwartzSubspace) :
    HasDerivAt (fun s : ℝ ↦ schwartzPosOp (schwartzTranslate s φ))
      (schwartzPosOp (-(schwartzDerivOp φ))) 0 :=
  hasDerivAt_pos_comm_translate LinearMap.id φ
    (hasDerivAt_schwartzTranslate φ) (hasDerivAt_schwartzTranslate (schwartzPosOp φ))

/-- Exact $L^2(\mathbb{R}; \mathbb{C})$ differentiability of `q² (S(s) φ)` at $s = 0$. -/
theorem hasDerivAt_schwartzPosOpSq_translate (φ : schwartzSubspace) :
    HasDerivAt (fun s : ℝ ↦ (schwartzPosOp ∘ₗ schwartzPosOp) (schwartzTranslate s φ))
      ((schwartzPosOp ∘ₗ schwartzPosOp) (-(schwartzDerivOp φ))) 0 :=
  hasDerivAt_pos_comm_translate schwartzPosOp φ (hasDerivAt_schwartzPosOp_translate φ)
    (hasDerivAt_schwartzPosOp_translate (schwartzPosOp φ))

private lemma hasDerivAt_commute_translate (T : schwartzSubspace →ₗ[ℂ] schwartzSubspace)
    (φ : schwartzSubspace)
    (hT : ∀ s : ℝ, T (schwartzTranslate s φ) = schwartzTranslate s (T φ))
    (hD : schwartzDerivOp (T φ) = T (schwartzDerivOp φ)) :
    HasDerivAt (fun s : ℝ ↦ T (schwartzTranslate s φ)) (T (-(schwartzDerivOp φ))) 0 :=
  ((hasDerivAt_schwartzTranslate (T φ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hT)).congr_deriv (by rw [hD, map_neg])

/-- Exact $L^2(\mathbb{R}; \mathbb{C})$ differentiability of `p (S(s) φ)` at $s = 0$. -/
theorem hasDerivAt_schwartzMomOp_translate (ħ : ℝ) (φ : schwartzSubspace) :
    HasDerivAt (fun s : ℝ ↦ schwartzMomOp ħ (schwartzTranslate s φ))
      (schwartzMomOp ħ (-(schwartzDerivOp φ))) 0 :=
  hasDerivAt_commute_translate (schwartzMomOp ħ) φ
    (fun s ↦ schwartzMomOp_schwartzTranslate ħ s φ) (by simp [schwartzMomOp_apply])

/-- Exact $L^2(\mathbb{R}; \mathbb{C})$ differentiability of `p² (S(s) φ)` at $s = 0$. -/
theorem hasDerivAt_schwartzMomOpSq_translate (ħ : ℝ) (φ : schwartzSubspace) :
    HasDerivAt (fun s : ℝ ↦ (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) (schwartzTranslate s φ))
      ((schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) (-(schwartzDerivOp φ))) 0 :=
  hasDerivAt_commute_translate (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) φ
    (fun s ↦ by simp only [LinearMap.comp_apply, schwartzMomOp_schwartzTranslate])
    (by simp [schwartzMomOp_apply])

end TranslationFamily

section HermiteModes

/-- Complexified `n`-th Hermite function in $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def hermiteSchwartzComplex (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM
/-- Definitional expansion of `hermiteSchwartzComplex`. -/
lemma hermiteSchwartzComplex_def (n : ℕ) :
    hermiteSchwartzComplex n =
      (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := by rfl
/-- Pointwise evaluation of `hermiteSchwartzComplex`. -/
@[simp, grind =] lemma hermiteSchwartzComplex_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzComplex n x = (TauCeti.hermiteFunction n x : ℂ) := by
  simp [hermiteSchwartzComplex_def]

/-- The `n`-th Hermite mode in `schwartzSubspace`. -/
noncomputable def hermiteMode (n : ℕ) : schwartzSubspace :=
  schwartzEquivSubspace (hermiteSchwartzComplex n)
/-- Definitional expansion of `hermiteMode`. -/
lemma hermiteMode_def (n : ℕ) :
    hermiteMode n = schwartzEquivSubspace (hermiteSchwartzComplex n) := by rfl
/-- Recovering `hermiteSchwartzComplex n` from `hermiteMode n`. -/
@[simp, grind =] lemma schwartzEquivSubspace_symm_hermiteMode (n : ℕ) :
    schwartzEquivSubspace.symm (hermiteMode n) = hermiteSchwartzComplex n := by
  simp [hermiteMode_def]

/-- Coercing `hermiteMode n` to $L^2(\mathbb{R}; \mathbb{C})$ equals
`TauCeti.hermiteFunctionLp ℂ n`. -/
theorem coe_hermiteMode_eq_hermiteFunctionLp (n : ℕ) :
    (hermiteMode n : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) =
      TauCeti.hermiteFunctionLp ℂ n := by
  rw [hermiteMode_def, schwartzEquivSubspace_apply]; refine MeasureTheory.Lp.ext ?_
  filter_upwards [(hermiteSchwartzComplex n).coeFn_toLp 2 (volume : Measure ℝ),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [hx1, hx2, hermiteSchwartzComplex_apply]; rfl

/-- Orthonormality of Hermite modes in `schwartzSubspace`. -/
theorem inner_hermiteMode (m n : ℕ) :
    ⟪hermiteMode m, hermiteMode n⟫_ℂ = if m = n then 1 else 0 := by
  rw [Submodule.coe_inner, coe_hermiteMode_eq_hermiteFunctionLp,
    coe_hermiteMode_eq_hermiteFunctionLp, TauCeti.inner_hermiteFunctionLp]

/-- The Hermite modes form an orthonormal family in `schwartzSubspace`. -/
theorem orthonormal_hermiteMode : Orthonormal ℂ hermiteMode :=
  orthonormal_iff_ite.mpr inner_hermiteMode

/-- Every Hermite mode has unit norm in `schwartzSubspace`. -/
theorem norm_hermiteMode (n : ℕ) : ‖hermiteMode n‖ = 1 :=
  orthonormal_hermiteMode.norm_eq_one n

/-- Every Hermite mode is a normalized quantum state in `schwartzSubspace`. -/
theorem isNormalizedState_hermiteMode (n : ℕ) :
    QuantumInformation.IsNormalizedState (hermiteMode n) := norm_hermiteMode n

/-- Position ladder action on `hermiteMode n`. -/
theorem schwartzPosOp_hermiteMode (n : ℕ) :
    schwartzPosOp (hermiteMode n) =
      (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • hermiteMode (n + 1) +
        (Real.sqrt ((n : ℝ) / 2) : ℂ) • hermiteMode (n - 1) := by
  simp only [hermiteMode_def]
  rw [schwartzPosOp_schwartzEquivSubspace, ← map_smul, ← map_smul, ← map_add]
  congr 1; refine SchwartzMap.ext fun x ↦ ?_
  have h := DFunLike.congr_fun (TauCeti.mul_hermiteSchwartzMap n) x
  simp only [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    TauCeti.hermiteSchwartzMap_apply, add_apply, smul_apply, smul_eq_mul] at h
  simp only [schwartzPosCLM_apply, hermiteSchwartzComplex_apply, add_apply, smul_apply,
    smul_eq_mul]; exact_mod_cast h

private lemma deriv_hermiteSchwartzComplex (n : ℕ) (x : ℝ) :
    deriv (hermiteSchwartzComplex n) x = ((deriv (TauCeti.hermiteSchwartzMap n) x : ℝ) : ℂ) := by
  change deriv (fun y : ℝ ↦ ((TauCeti.hermiteSchwartzMap n y : ℝ) : ℂ)) x = _
  simpa using ((TauCeti.hermiteSchwartzMap n).hasDerivAt x).ofReal_comp.deriv

/-- Derivative ladder action on `hermiteMode n`. -/
theorem schwartzDerivOp_hermiteMode (n : ℕ) :
    schwartzDerivOp (hermiteMode n) =
      (Real.sqrt ((n : ℝ) / 2) : ℂ) • hermiteMode (n - 1) -
        (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • hermiteMode (n + 1) := by
  simp only [hermiteMode_def]
  rw [schwartzDerivOp_schwartzEquivSubspace, ← map_smul, ← map_smul, ← map_sub]
  congr 1; refine SchwartzMap.ext fun x ↦ ?_
  simp [deriv_hermiteSchwartzComplex]

/-- Momentum ladder action on `hermiteMode n`. -/
theorem schwartzMomOp_hermiteMode (ħ : ℝ) (n : ℕ) :
    schwartzMomOp ħ (hermiteMode n) = (-Complex.I * (ħ : ℂ)) •
      ((Real.sqrt ((n : ℝ) / 2) : ℂ) • hermiteMode (n - 1) -
        (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) • hermiteMode (n + 1)) := by
  rw [schwartzMomOp_apply, schwartzDerivOp_hermiteMode]

/-- Harmonic oscillator eigenvalue equation for unit parameters ($m = \omega = \hbar = 1$):
$H \psi_n = (n + 1/2)\psi_n$. -/
theorem schwartzHarmonicOscOp_hermiteMode_one (n : ℕ) :
    schwartzHarmonicOscOp 1 1 1 (hermiteMode n) = ((n : ℂ) + 1 / 2) • hermiteMode n := by
  have hmom : schwartzMomOp 1 ∘ₗ schwartzMomOp 1 = -(schwartzDerivOp ∘ₗ schwartzDerivOp) :=
    LinearMap.ext fun φ ↦ by simp [schwartzMomOp_apply, smul_smul]
  have hfactor : schwartzPosOp ∘ₗ schwartzPosOp - schwartzDerivOp ∘ₗ schwartzDerivOp =
      (schwartzPosOp - schwartzDerivOp) ∘ₗ (schwartzPosOp + schwartzDerivOp) + LinearMap.id :=
    LinearMap.ext fun φ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_add, schwartzDerivOp_schwartzPosOp]; abel
  have hadd : (schwartzPosOp + schwartzDerivOp) (hermiteMode n) =
      (2 * (Real.sqrt ((n : ℝ) / 2) : ℂ)) • hermiteMode (n - 1) := by
    simp only [LinearMap.add_apply, schwartzPosOp_hermiteMode, schwartzDerivOp_hermiteMode]
    module
  have hsub : ∀ m : ℕ, (schwartzPosOp - schwartzDerivOp) (hermiteMode m) =
      (2 * (Real.sqrt (((m : ℝ) + 1) / 2) : ℂ)) • hermiteMode (m + 1) := fun m ↦ by
    simp only [LinearMap.sub_apply, schwartzPosOp_hermiteMode, schwartzDerivOp_hermiteMode]
    module
  have hladder : ((schwartzPosOp - schwartzDerivOp) ∘ₗ
      (schwartzPosOp + schwartzDerivOp)) (hermiteMode n) = (2 * (n : ℂ)) • hermiteMode n := by
    rw [LinearMap.comp_apply, hadd, map_smul, hsub, smul_smul]
    cases n with | zero => simp | succ k => ?_
    rw [Nat.add_sub_cancel]; congr 1; push_cast
    exact_mod_cast show (2 * Real.sqrt (((k : ℝ) + 1) / 2)) *
      (2 * Real.sqrt (((k : ℝ) + 1) / 2)) = 2 * ((k : ℝ) + 1) by
      nlinarith [Real.mul_self_sqrt (show 0 ≤ ((k : ℝ) + 1) / 2 by positivity)]
  have hhalf : schwartzHarmonicOscOp 1 1 1 (hermiteMode n) = (1 / (2 : ℂ)) •
      (schwartzPosOp ∘ₗ schwartzPosOp - schwartzDerivOp ∘ₗ schwartzDerivOp) (hermiteMode n) := by
    rw [schwartzHarmonicOscOp_def, hmom]
    simp only [Complex.ofReal_one, one_pow, mul_one, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.comp_apply]; push_cast; module
  rw [hhalf, hfactor, LinearMap.add_apply, hladder, LinearMap.id_apply, show (2 * (n : ℂ)) •
      hermiteMode n + hermiteMode n = (2 * (n : ℂ) + 1) • hermiteMode n by module, smul_smul,
    show (1 / (2 : ℂ)) * (2 * (n : ℂ) + 1) = (n : ℂ) + 1 / 2 by ring]

end HermiteModes

end Papers.arxiv_1104_3639
