module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Convolution
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Fourier Analysis, Convolution Kernels, Dirichlet Form, and Two-Point LSI

This module formalizes Section 1, Lemma 1 (`lem:noise-deriv`), Lemma 3 (`lem:noise-energy`),
Lemma 4 (`lem:dirichlet-convexity`), and the Section 2.3 two-point log-Sobolev inequality of
Punyashloka Biswal, *"Hypercontractivity and its applications"* (`arXiv:1101.2913`).
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform inner product `⟨f, g⟩ = 𝔼_x f(x) g(x)` on functions `(ι → Bool) → ℝ`. -/
@[expose] noncomputable def cubeInner (f g : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x : ι → Bool, f x * g x

/-- The variance `Var(f) = 𝔼_x (f(x) - 𝔼 f)^2` on the uniform hypercube. -/
@[expose] noncomputable def cubeVar (f : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x : ι → Bool, (f x - 𝔼 y : ι → Bool, f y) ^ 2

/-- The entropy functional `Ent(f) = 𝔼[f log f] - (𝔼 f) log(𝔼 f)` on the uniform hypercube,
with the standard convention `0 log 0 = 0`. -/
@[expose] noncomputable def cubeEnt (f : (ι → Bool) → ℝ) : ℝ :=
  (𝔼 x : ι → Bool, f x * Real.log (f x)) - (𝔼 x : ι → Bool, f x) * Real.log (𝔼 x : ι → Bool, f x)

/-- The Dirichlet form `𝔻(f, g) = (1/2) 𝔼_{x ~ y} (f(x) - f(y))(g(x) - g(y))` on the hypercube,
averaging uniformly over all coordinates `i : ι` and vertices `x : ι → Bool`. -/
@[expose] noncomputable def cubeDirichlet (f g : (ι → Bool) → ℝ) : ℝ :=
  𝔼 i : ι, 𝔼 x : ι → Bool,
    (f x - f (Function.update x i (!x i))) * (g x - g (Function.update x i (!x i))) / 2

/-- The Dirac delta kernel for normalized convolution on the Boolean hypercube, satisfying
`δ(0) = 2 ^ |ι|` and `δ(x) = 0` for `x ≠ 0`, so that `f * δ = f` and `δ̂(S) = 1`. -/
noncomputable def diracDelta : (ι → Bool) → ℝ :=
  fun x ↦ if x = 0 then (2 : ℝ) ^ Fintype.card ι else 0

/-- The `i`-th edge convolution kernel `h_i` on the Boolean hypercube, normalized by `2 ^ |ι|`
for the uniform expectation convolution so that `ĥ_i(S) = 1_{i ∈ S}` and
`(f * h_i)(x) = (f(x) - f(x ⊕ e_i)) / 2`. -/
noncomputable def edgeFn (i : ι) : (ι → Bool) → ℝ :=
  fun x ↦
    if x = 0 then (2 : ℝ) ^ Fintype.card ι / 2
    else if x = Pi.single i true then -((2 : ℝ) ^ Fintype.card ι / 2)
    else 0

/-- The Bonami–Gross–Beckner noise kernel `BG_ρ(x) = ∏ i, (1 + ρ x_i)` on the hypercube. -/
noncomputable def bgKernel (ρ : ℝ) : (ι → Bool) → ℝ :=
  fun x ↦ ∏ i : ι, (1 + ρ * signVal (x i))

/-- Characterization of `cubeInner` as uniform expectation of the pointwise product. -/
public theorem cubeInner_eq_expect (f g : (ι → Bool) → ℝ) :
    cubeInner f g = 𝔼 x : ι → Bool, f x * g x :=
  rfl

/-- Characterization of `cubeVar` as expected squared deviation from the mean. -/
public theorem cubeVar_eq_expect_sub_sq (f : (ι → Bool) → ℝ) :
    cubeVar f = 𝔼 x : ι → Bool, (f x - 𝔼 y : ι → Bool, f y) ^ 2 :=
  rfl

/-- Characterization of `cubeEnt` in terms of uniform expectations. -/
public theorem cubeEnt_eq_expect_mul_log (f : (ι → Bool) → ℝ) :
    cubeEnt f =
      (𝔼 x : ι → Bool, f x * Real.log (f x)) -
        (𝔼 x : ι → Bool, f x) * Real.log (𝔼 x : ι → Bool, f x) :=
  rfl

/-- Characterization of `cubeDirichlet` as average squared single-coordinate flip difference. -/
public theorem cubeDirichlet_eq_expect_flip (f g : (ι → Bool) → ℝ) :
    cubeDirichlet f g =
      𝔼 i : ι, 𝔼 x : ι → Bool,
        (f x - f (Function.update x i (!x i))) * (g x - g (Function.update x i (!x i))) / 2 :=
  rfl

end Definitions

section Predicates

/-- A constant `α` satisfies the hypercube log-Sobolev inequality on `ι → Bool` if
`𝔻(f, f) ≥ α * Ent(f ^ 2)` for every real function `f`. -/
@[expose] def SatisfiesCubeLSI (ι : Type*) [Fintype ι] [DecidableEq ι] (α : ℝ) : Prop :=
  ∀ f : (ι → Bool) → ℝ, α * cubeEnt (fun x ↦ f x ^ 2) ≤ cubeDirichlet f f

/-- The log-Sobolev constant of the `n`-dimensional discrete cube `{-1, 1}^n`, defined as the
supremum of all valid log-Sobolev constants `α`. -/
@[expose] noncomputable def cubeLogSobolevConst (n : ℕ) : ℝ :=
  sSup {α : ℝ | SatisfiesCubeLSI (Fin n) α}

/-- Characterization of `cubeLogSobolevConst` as the supremum of valid log-Sobolev constants. -/
public theorem cubeLogSobolevConst_eq_sSup (n : ℕ) :
    cubeLogSobolevConst n = sSup {α : ℝ | SatisfiesCubeLSI (Fin n) α} :=
  rfl

/-- A constant `lam` satisfies the hypercube Poincaré inequality on `ι → Bool` if
`𝔻(f, f) ≥ lam * Var(f)` for every real function `f`. -/
@[expose] def SatisfiesCubePoincare (ι : Type*) [Fintype ι] [DecidableEq ι] (lam : ℝ) : Prop :=
  ∀ f : (ι → Bool) → ℝ, lam * cubeVar f ≤ cubeDirichlet f f

/-- The `p`-to-`q` hypercontractive contraction condition `‖T_ρ‖_{p → q} ≤ 1`, meaning
`‖T_ρ f‖_q ≤ ‖f‖_p` for every real function `f` on `ι → Bool`. -/
@[expose] def NoiseOpContracts (ι : Type*) [Fintype ι] [DecidableEq ι] (ρ p q : ℝ) : Prop :=
  ∀ f : (ι → Bool) → ℝ, lpNorm q (noiseOp ρ f) ≤ lpNorm p f

end Predicates

/-! ### Basic properties of convolution kernels, inner product, and Dirichlet form -/

section HelpersNoFintype

variable {ι : Type*} [DecidableEq ι]

private theorem piSingle_true_ne_zero (i : ι) : (Pi.single i true : ι → Bool) ≠ 0 := by
  intro h
  have := congr_fun h i
  simp at this

private theorem add_piSingle_true (x : ι → Bool) (i : ι) :
    x + Pi.single i true = Function.update x i (!x i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
    cases x j <;> rfl
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, Function.update_of_ne hj]
    cases x j <;> rfl

private theorem chi_piSingle_true (S : Finset ι) (i : ι) :
    chi ℝ S (Pi.single i true) = if i ∈ S then -1 else 1 := by
  rw [chi_eq_prod_signVal]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi]
    have h1 : signVal ((Pi.single i true : ι → Bool) i) = -1 := by simp
    have h2 : ∏ j ∈ S.erase i, signVal ((Pi.single i true : ι → Bool) j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rfl
    rw [h1, h2, mul_one]
  · simp only [hi, ↓reduceIte]
    exact Finset.prod_eq_one fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [Pi.single_eq_of_ne hne]
      rfl

end HelpersNoFintype

section BasicAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the hypercube inner product. -/
public theorem cubeInner_comm (f g : (ι → Bool) → ℝ) :
    cubeInner f g = cubeInner g f := by
  simp only [cubeInner, mul_comm]

/-- Left linearity of the hypercube inner product with respect to addition. -/
public theorem cubeInner_add_left (f₁ f₂ g : (ι → Bool) → ℝ) :
    cubeInner (fun x ↦ f₁ x + f₂ x) g = cubeInner f₁ g + cubeInner f₂ g := by
  simp only [cubeInner, add_mul, expect_add_distrib]

/-- Right scalar multiplication in the hypercube inner product. -/
public theorem cubeInner_const_mul_right (c : ℝ) (f g : (ι → Bool) → ℝ) :
    cubeInner f (fun x ↦ c * g x) = c * cubeInner f g := by
  simp only [cubeInner, mul_left_comm, ← mul_expect]

/-- Plancherel's identity for `cubeInner`: `⟨f, g⟩ = ∑_S f̂(S) ĝ(S)`. -/
public theorem cubeInner_eq_sum_fourierCoeff (f g : (ι → Bool) → ℝ) :
    cubeInner f g = ∑ S : Finset ι, fourierCoeff f S * fourierCoeff g S := by
  simpa only [cubeInner] using expect_mul_eq_sum_fourierCoeff_mul f g

/-- Fourier coefficients of `diracDelta` are identically `1`. -/
public theorem fourierCoeff_diracDelta (S : Finset ι) :
    fourierCoeff (diracDelta (ι := ι)) S = 1 := by
  rw [fourierCoeff_eq_sum]
  simp only [diracDelta, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, chi_zero, mul_one]
  exact div_self (by positivity)

/-- `diracDelta` is the identity for convolution on the Boolean cube. -/
public theorem convolution_diracDelta (f : (ι → Bool) → ℝ) :
    convolution f diracDelta = f := by
  apply fourierCoeff_injective
  ext S
  rw [fourierCoeff_convolution, fourierCoeff_diracDelta, mul_one]

/-- Fourier coefficients of the edge kernel `edgeFn i`: `ĥ_i(S) = 1` if `i ∈ S`, else `0`. -/
public theorem fourierCoeff_edgeFn (i : ι) (S : Finset ι) :
    fourierCoeff (edgeFn i) S = if i ∈ S then 1 else 0 := by
  rw [fourierCoeff_eq_sum]
  have hne : (Pi.single i true : ι → Bool) ≠ 0 := piSingle_true_ne_zero i
  have hsum :
      ∑ x : ι → Bool, edgeFn i x * chi ℝ S x =
        ((2 : ℝ) ^ Fintype.card ι / 2) * chi ℝ S 0 +
          (-((2 : ℝ) ^ Fintype.card ι / 2)) * chi ℝ S (Pi.single i true) := by
    rw [← Finset.sum_subset (s₁ := {0, Pi.single i true}) (by simp)]
    · rw [Finset.sum_pair hne.symm]
      simp [edgeFn, hne]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [edgeFn, hx.1, hx.2]
  rw [hsum, chi_zero, chi_piSingle_true]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    field_simp [hpow]
    ring
  · simp only [hi, ↓reduceIte]
    ring

/-- Convolution with `edgeFn i` gives the half-difference `(f(x) - f(x ⊕ e_i)) / 2`. -/
public theorem convolution_edgeFn_apply (f : (ι → Bool) → ℝ) (i : ι) (x : ι → Bool) :
    convolution f (edgeFn i) x = (f x - f (Function.update x i (!x i))) / 2 := by
  rw [convolution_comm, convolution, Finset.expect_eq_sum_div_card]
  have hne : (Pi.single i true : ι → Bool) ≠ 0 := piSingle_true_ne_zero i
  have hsum :
      ∑ y : ι → Bool, edgeFn i y * f (x + y) =
        ((2 : ℝ) ^ Fintype.card ι / 2) * f (x + 0) +
          (-((2 : ℝ) ^ Fintype.card ι / 2)) * f (x + Pi.single i true) := by
    rw [← Finset.sum_subset (s₁ := {0, Pi.single i true}) (by simp)]
    · rw [Finset.sum_pair hne.symm]
      simp [edgeFn, hne]
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [edgeFn, hy.1, hy.2]
  rw [hsum, add_zero, add_piSingle_true]
  have hcard : ((Finset.univ : Finset (ι → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp [Fintype.card_bool]
  rw [hcard]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp [hpow]
  ring

/-- `edgeFn i` acts as an orthogonal projection: `⟨f * h_i, g⟩ = ⟨f * h_i, g * h_i⟩`. -/
public theorem cubeInner_convolution_edgeFn_left (f g : (ι → Bool) → ℝ) (i : ι) :
    cubeInner (convolution f (edgeFn i)) g =
      cubeInner (convolution f (edgeFn i)) (convolution g (edgeFn i)) := by
  rw [cubeInner_eq_sum_fourierCoeff, cubeInner_eq_sum_fourierCoeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_convolution, fourierCoeff_convolution, fourierCoeff_edgeFn]
  split_ifs <;> ring

/-- Relation between `cubeDirichlet` and edge projections:
`𝔻(f, g) = (2 / n) ∑_i ⟨f * h_i, g * h_i⟩` (`main.tex:106`). -/
public theorem cubeDirichlet_eq_sum_edgeFn (f g : (ι → Bool) → ℝ) :
    cubeDirichlet f g =
      (2 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, cubeInner (convolution f (edgeFn i)) (convolution g (edgeFn i)) := by
  rw [cubeDirichlet, Finset.expect_eq_sum_div_card]
  have hterm (i : ι) :
      𝔼 x : ι → Bool,
          (f x - f (Function.update x i (!x i))) *
            (g x - g (Function.update x i (!x i))) / 2 =
        2 * cubeInner (convolution f (edgeFn i)) (convolution g (edgeFn i)) := by
    rw [cubeInner, mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [convolution_edgeFn_apply, convolution_edgeFn_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.card_univ]
  ring

/-- Fourier formula for `cubeDirichlet`: `𝔻(f, g) = (2 / n) ∑_S |S| f̂(S) ĝ(S)`. -/
public theorem cubeDirichlet_eq_sum_fourierCoeff (f g : (ι → Bool) → ℝ) :
    cubeDirichlet f g =
      (2 / (Fintype.card ι : ℝ)) *
        ∑ S : Finset ι, (#S : ℝ) * (fourierCoeff f S * fourierCoeff g S) := by
  rw [cubeDirichlet_eq_sum_edgeFn]
  congr 1
  simp_rw [cubeInner_eq_sum_fourierCoeff, fourierCoeff_convolution, fourierCoeff_edgeFn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS :
      ∑ i : ι, (fourierCoeff f S * if i ∈ S then 1 else 0) *
          (fourierCoeff g S * if i ∈ S then 1 else 0) =
        ∑ i : ι, if i ∈ S then fourierCoeff f S * fourierCoeff g S else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hS, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The Dirichlet energy `𝔻(f, f)` is `(2 / n)` times total influence. -/
public theorem cubeDirichlet_self_eq_totalInfluence (f : (ι → Bool) → ℝ) :
    cubeDirichlet f f = (2 / (Fintype.card ι : ℝ)) * totalInfluence f := by
  rw [cubeDirichlet_eq_sum_fourierCoeff, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Symmetry of the Dirichlet form. -/
public theorem cubeDirichlet_comm (f g : (ι → Bool) → ℝ) :
    cubeDirichlet f g = cubeDirichlet g f := by
  simp only [cubeDirichlet, mul_comm]

/-- Nonnegativity of Dirichlet energy `𝔻(f, f) ≥ 0`. -/
public theorem cubeDirichlet_self_nonneg (f : (ι → Bool) → ℝ) :
    0 ≤ cubeDirichlet f f := by
  rw [cubeDirichlet_self_eq_totalInfluence]
  exact mul_nonneg (by positivity) (totalInfluence_nonneg f)

omit [DecidableEq ι] in
/-- Expansion of the Bonami–Gross–Beckner kernel `BG_ρ(x) = ∑_S ρ ^ |S| χ_S(x)`. -/
public theorem bgKernel_eq_sum (ρ : ℝ) (x : ι → Bool) :
    bgKernel ρ x = ∑ S : Finset ι, ρ ^ #S * chi ℝ S x := by
  classical
  have hcomm : bgKernel ρ x = ∏ i : ι, (ρ * signVal (x i) + 1) := by
    rw [bgKernel]
    exact Finset.prod_congr rfl fun i _ ↦ add_comm _ _
  rw [hcomm, Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ _i ∈ Sᶜ, (1 : ℝ) = 1 := Finset.prod_const_one
  rw [h1, mul_one, Finset.prod_mul_distrib, Finset.prod_const, chi_eq_prod_signVal]

/-- Fourier coefficients of `BG_ρ`: `BĜ_ρ(S) = ρ ^ |S|`. -/
public theorem fourierCoeff_bgKernel (ρ : ℝ) (S : Finset ι) :
    fourierCoeff (bgKernel ρ) S = ρ ^ #S := by
  have h : bgKernel ρ = fun x ↦ ∑ T : Finset ι, ρ ^ #T * chi ℝ T x :=
    funext (bgKernel_eq_sum ρ)
  rw [h, fourierCoeff_sum_mul_chi]

/-- Convolution with `BG_ρ` equals the noise operator `T_ρ` (`Cslib.BitString.noiseOp`). -/
public theorem convolution_bgKernel (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    convolution (bgKernel ρ) f = noiseOp ρ f := by
  apply fourierCoeff_injective
  ext S
  rw [fourierCoeff_convolution, fourierCoeff_bgKernel, fourierCoeff_noiseOp]

/-- Semigroup property for `BG_ρ`: `BG_σ * BG_ρ = BG_{σ ρ}`. -/
public theorem convolution_bgKernel_bgKernel (σ ρ : ℝ) :
    convolution (bgKernel (ι := ι) σ) (bgKernel (ι := ι) ρ) = bgKernel (ι := ι) (σ * ρ) := by
  apply fourierCoeff_injective
  ext S
  rw [fourierCoeff_convolution, fourierCoeff_bgKernel, fourierCoeff_bgKernel,
    fourierCoeff_bgKernel, mul_pow]

omit [DecidableEq ι] in
/-- At `ρ = 1`, `BG_1` equals the Dirac delta `diracDelta`. -/
public theorem bgKernel_one : bgKernel (ι := ι) 1 = diracDelta (ι := ι) := by
  classical
  apply fourierCoeff_injective
  ext S
  rw [fourierCoeff_bgKernel, one_pow, fourierCoeff_diracDelta]

/-! ### Lemma 1 (`lem:noise-deriv`) and Lemma 3 (`lem:noise-energy`) -/

omit [DecidableEq ι] in
/-- **Lemma 1 (`lem:noise-deriv`, `main.tex:82–85`)**, unguarded polynomial derivative form. -/
public theorem hasDerivAt_bgKernel_mul (ρ : ℝ) (x : ι → Bool) :
    HasDerivAt (fun r ↦ bgKernel r x)
      (∑ S : Finset ι, (#S : ℝ) * ρ ^ (#S - 1) * chi ℝ S x) ρ := by
  have hfun : (fun r ↦ bgKernel r x) = fun r ↦ ∑ S : Finset ι, r ^ #S * chi ℝ S x :=
    funext fun r ↦ bgKernel_eq_sum r x
  rw [hfun]
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun S _ ↦
    (hasDerivAt_pow (#S) ρ).mul_const (chi ℝ S x)

/-- **Lemma 1 (`lem:noise-deriv`, `main.tex:82–85`)**: for `ρ ≠ 0`,
`d/dρ (BG_ρ) = (1 / ρ) * (BG_ρ * ∑_i h_i)`. -/
public theorem hasDerivAt_bgKernel {ρ : ℝ} (hρ : ρ ≠ 0) (x : ι → Bool) :
    HasDerivAt (fun r ↦ bgKernel r x)
      ((1 / ρ) * convolution (bgKernel ρ) (fun y ↦ ∑ i : ι, edgeFn i y) x) ρ := by
  convert hasDerivAt_bgKernel_mul ρ x using 1
  have hconv :
      (1 / ρ) * convolution (bgKernel ρ) (fun y ↦ ∑ i : ι, edgeFn i y) x =
        ∑ S : Finset ι,
          ((1 / ρ) * fourierCoeff (convolution (bgKernel ρ) (fun y ↦ ∑ i : ι, edgeFn i y)) S) *
            chi ℝ S x := by
    rw [← sum_fourierCoeff_mul_chi (convolution (bgKernel ρ) (fun y ↦ ∑ i : ι, edgeFn i y)) x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hconv]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_convolution, fourierCoeff_bgKernel]
  have hedge : fourierCoeff (fun y ↦ ∑ i : ι, edgeFn i y) S = (#S : ℝ) := by
    rw [fourierCoeff]
    simp_rw [Finset.sum_mul]
    rw [Finset.expect_sum_comm]
    have hterm (i : ι) : 𝔼 y : ι → Bool, edgeFn i y * chi ℝ S y = if i ∈ S then 1 else 0 :=
      fourierCoeff_edgeFn i S
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hedge]
  cases hS : #S with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hρ]

/-- Derivative of `T_ρ f(x)` with respect to `ρ`. -/
public theorem hasDerivAt_noiseOp (f : (ι → Bool) → ℝ) (ρ : ℝ) (x : ι → Bool) :
    HasDerivAt (fun r ↦ noiseOp r f x)
      (∑ S : Finset ι, (#S : ℝ) * ρ ^ (#S - 1) * fourierCoeff f S * chi ℝ S x) ρ := by
  have hfun : (fun r ↦ noiseOp r f x) =
      fun r ↦ ∑ S : Finset ι, r ^ #S * fourierCoeff f S * chi ℝ S x :=
    funext fun r ↦ by
      rw [noiseOp_eq_sum]
  rw [hfun]
  simpa [mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) fun S _ ↦
    ((hasDerivAt_pow (#S) ρ).mul_const (fourierCoeff f S)).mul_const (chi ℝ S x)

/-- **Lemma 3 (`lem:noise-energy`, `main.tex:178–181`)**: for any `f, g : (ι → Bool) → ℝ` and
`ρ ≠ 0`, `⟨g, d/dρ (T_ρ f)⟩ = (n / (2 ρ)) * 𝔻(g, T_ρ f)`. -/
public theorem cubeInner_deriv_noiseOp [Nonempty ι] (f g : (ι → Bool) → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    cubeInner g (fun x ↦ deriv (fun r ↦ noiseOp r f x) ρ) =
      ((Fintype.card ι : ℝ) / (2 * ρ)) * cubeDirichlet g (noiseOp ρ f) := by
  have hderiv (x : ι → Bool) :
      deriv (fun r ↦ noiseOp r f x) ρ =
        ∑ S : Finset ι, (#S : ℝ) * ρ ^ (#S - 1) * fourierCoeff f S * chi ℝ S x :=
    (hasDerivAt_noiseOp f ρ x).deriv
  have hlhs :
      cubeInner g (fun x ↦ deriv (fun r ↦ noiseOp r f x) ρ) =
        ∑ S : Finset ι, (#S : ℝ) * ρ ^ (#S - 1) * fourierCoeff f S * fourierCoeff g S := by
    rw [cubeInner_eq_sum_fourierCoeff]
    have hcoeff (S : Finset ι) :
        fourierCoeff (fun x ↦ deriv (fun r ↦ noiseOp r f x) ρ) S =
          (#S : ℝ) * ρ ^ (#S - 1) * fourierCoeff f S := by
      have hfn :
          (fun x ↦ deriv (fun r ↦ noiseOp r f x) ρ) =
            fun x ↦ ∑ T : Finset ι, ((#T : ℝ) * ρ ^ (#T - 1) * fourierCoeff f T) * chi ℝ T x :=
        funext hderiv
      rw [hfn, fourierCoeff_sum_mul_chi]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hcoeff]
    ring
  rw [hlhs, cubeDirichlet_eq_sum_fourierCoeff]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc,
    show (Fintype.card ι : ℝ) / (2 * ρ) * (2 / (Fintype.card ι : ℝ)) = 1 / ρ by
      field_simp [hρ, hcard],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_noiseOp]
  cases hS : #S with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hρ]

end BasicAPI

/-! ### Lemma 4 (`lem:dirichlet-convexity`) -/

section DirichletConvexity

/-- Pointwise integral Cauchy–Schwarz convexity inequality underlying Lemma 4
(`lem:dirichlet-convexity`, `main.tex:198–202`): for `q > 1` and `a, b ≥ 0`,
`(4 (q - 1) / q ^ 2) * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤ (a ^ (q - 1) - b ^ (q - 1)) * (a - b)`.
-/
public theorem rpow_sub_mul_sub_ge {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * (q - 1) / q ^ 2 * (a ^ (q / 2) - b ^ (q / 2)) ^ 2 ≤
      (a ^ (q - 1) - b ^ (q - 1)) * (a - b) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  suffices h : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      4 * (q - 1) / q ^ 2 * (x ^ (q / 2) - y ^ (q / 2)) ^ 2 ≤
        (x ^ (q - 1) - y ^ (q - 1)) * (x - y) by
    rcases le_total b a with hba | hab
    · exact h a b hb hba
    · have := h b a ha hab
      nlinarith
  intro x y hy hyx
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hy with rfl | hypos
  · have hx0 : 0 < x := hlt
    have hq2_ne : q / 2 ≠ 0 := by positivity
    rw [Real.zero_rpow hq2_ne, Real.zero_rpow hq1.ne', sub_zero, sub_zero, sub_zero]
    have hsq_eq : (x ^ (q / 2)) ^ 2 = x ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1; push_cast; ring
    have hmul_eq : x ^ (q - 1) * x = x ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [hsq_eq, hmul_eq]
    have hcoeff : 4 * (q - 1) / q ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (q - 2)]
    nlinarith [Real.rpow_nonneg hx0.le q]
  · have hmem : ∀ t ∈ Set.uIcc y x, t ≠ 0 := by
      intro t ht
      rw [Set.uIcc_of_le hlt.le] at ht
      linarith [ht.1]
    have hcont_f : ContinuousOn (fun t : ℝ ↦ t ^ (q / 2 - 1)) (Set.uIcc y x) :=
      fun t ht ↦
        (Real.continuousAt_rpow_const t (q / 2 - 1) (Or.inl (hmem t ht))).continuousWithinAt
    have hcont_f2 : ContinuousOn (fun t : ℝ ↦ t ^ (q - 2)) (Set.uIcc y x) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (q - 2) (Or.inl (hmem t ht))).continuousWithinAt
    have hInt_fg :
        ∫ t in y..x, t ^ (q / 2 - 1) = (2 / q) * (x ^ (q / 2) - y ^ (q / 2)) := by
      have hderiv : ∀ t ∈ Set.uIcc y x,
          HasDerivAt (fun u : ℝ ↦ (2 / q) * u ^ (q / 2)) (t ^ (q / 2 - 1)) t := by
        intro t ht
        have hd := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl (hmem t ht))).const_mul (2 / q)
        convert hd using 1
        field_simp [hq0.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable]
      ring
    have hInt_ff :
        ∫ t in y..x, (t ^ (q / 2 - 1)) ^ 2 = (1 / (q - 1)) * (x ^ (q - 1) - y ^ (q - 1)) := by
      have hsq : ∀ t ∈ Set.uIcc y x, (t ^ (q / 2 - 1)) ^ 2 = t ^ (q - 2) := by
        intro t ht
        rw [Set.uIcc_of_le hlt.le] at ht
        have ht0 : 0 ≤ t := by linarith [ht.1]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
        congr 1
        norm_num
        ring
      rw [intervalIntegral.integral_congr hsq]
      have hderiv : ∀ t ∈ Set.uIcc y x,
          HasDerivAt (fun u : ℝ ↦ (1 / (q - 1)) * u ^ (q - 1)) (t ^ (q - 2)) t := by
        intro t ht
        have hd :=
          (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl (hmem t ht))).const_mul (1 / (q - 1))
        convert hd using 1
        have hexp : q - 1 - 1 = q - 2 := by ring
        rw [hexp]
        field_simp [hq1.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f2.intervalIntegrable]
      ring
    set Iff := ∫ t in y..x, (t ^ (q / 2 - 1)) ^ 2
    set Ifg := ∫ t in y..x, t ^ (q / 2 - 1)
    set Igg := x - y
    have hIgg : 0 < Igg := sub_pos.mpr hlt
    have hcs : Ifg ^ 2 ≤ Iff * Igg := by
      have hquad : 0 ≤ ∫ t in y..x, (Igg * t ^ (q / 2 - 1) - Ifg) ^ 2 :=
        intervalIntegral.integral_nonneg hlt.le fun t _ ↦ sq_nonneg _
      have hf_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (q / 2 - 1)) MeasureTheory.volume y x :=
        hcont_f.intervalIntegrable
      have hf2_int :
          IntervalIntegrable (fun t : ℝ ↦ (t ^ (q / 2 - 1)) ^ 2) MeasureTheory.volume y x :=
        (hcont_f.pow 2).intervalIntegrable
      have hexp :
          ∫ t in y..x, (Igg * t ^ (q / 2 - 1) - Ifg) ^ 2 =
            Igg ^ 2 * Iff - 2 * Igg * Ifg ^ 2 + Ifg ^ 2 * Igg := by
        have hrew : (fun t : ℝ ↦ (Igg * t ^ (q / 2 - 1) - Ifg) ^ 2) =
            fun t ↦ (Igg ^ 2 * (t ^ (q / 2 - 1)) ^ 2 - 2 * Igg * Ifg * t ^ (q / 2 - 1)) +
              Ifg ^ 2 := by
          ext t; ring
        rw [hrew,
          intervalIntegral.integral_add
            ((hf2_int.const_mul _).sub (hf_int.const_mul _))
            intervalIntegrable_const,
          intervalIntegral.integral_sub (hf2_int.const_mul _) (hf_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        change Igg ^ 2 * Iff - 2 * Igg * Ifg * Ifg + Igg * Ifg ^ 2 = _
        ring
      rw [hexp] at hquad
      nlinarith
    rw [hInt_fg, hInt_ff] at hcs
    have hmul : 4 * (q - 1) / q ^ 2 * (x ^ (q / 2) - y ^ (q / 2)) ^ 2 =
        (q - 1) * ((2 / q) * (x ^ (q / 2) - y ^ (q / 2))) ^ 2 := by
      field_simp [hq0.ne']
      ring
    rw [hmul]
    have h2 : (q - 1) * (1 / (q - 1) * (x ^ (q - 1) - y ^ (q - 1)) * (x - y)) =
        (x ^ (q - 1) - y ^ (q - 1)) * (x - y) := by
      field_simp [hq1.ne']
    nlinarith [mul_le_mul_of_nonneg_left hcs hq1.le]

/-- **Lemma 4 (`lem:dirichlet-convexity`, `main.tex:193–196`)**: for any nonnegative
`f : (ι → Bool) → ℝ` and `q > 1` (in particular `q ≥ 2`),
`𝔻(f, f ^ (q - 1)) ≥ (4 (q - 1) / q ^ 2) * 𝔻(f ^ (q / 2), f ^ (q / 2))`. -/
public theorem cubeDirichlet_rpow_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) {q : ℝ} (hq : 1 < q) :
    4 * (q - 1) / q ^ 2 * cubeDirichlet (fun x ↦ f x ^ (q / 2)) (fun x ↦ f x ^ (q / 2)) ≤
      cubeDirichlet f (fun x ↦ f x ^ (q - 1)) := by
  simp only [cubeDirichlet, mul_expect]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  refine Finset.expect_le_expect fun x _ ↦ ?_
  have hpt := rpow_sub_mul_sub_ge hq (hf x) (hf (Function.update x i (!x i)))
  have h1 :
      (f x ^ (q / 2) - f (Function.update x i (!x i)) ^ (q / 2)) *
          (f x ^ (q / 2) - f (Function.update x i (!x i)) ^ (q / 2)) =
        (f x ^ (q / 2) - f (Function.update x i (!x i)) ^ (q / 2)) ^ 2 := by ring
  rw [h1]
  linarith

end DirichletConvexity

/-! ### Entropy properties and the Two-Point Log-Sobolev Inequality (§2.3) -/

section TwoPointLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaling homogeneity of `cubeEnt`: `Ent(c f) = c Ent(f)` for `c ≥ 0`. -/
public theorem cubeEnt_const_mul {c : ℝ} (hc : 0 ≤ c) (f : (ι → Bool) → ℝ) :
    cubeEnt (fun x ↦ c * f x) = c * cubeEnt f := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [cubeEnt]
  · simp only [cubeEnt, ← mul_expect]
    have hlog (x : ι → Bool) :
        c * f x * Real.log (c * f x) = c * (f x * Real.log (f x)) + c * Real.log c * f x := by
      by_cases hfx : f x = 0
      · simp [hfx]
      · rw [Real.log_mul hcpos.ne' hfx]
        ring
    simp_rw [hlog, Finset.expect_add_distrib, ← mul_expect]
    by_cases hmean : (𝔼 x : ι → Bool, f x) = 0
    · simp [hmean]
    · rw [Real.log_mul hcpos.ne' hmean]
      ring

/-- `cubeEnt` is invariant under replacing `f` by `|f|` on squares. -/
public theorem cubeEnt_sq_abs (f : (ι → Bool) → ℝ) :
    cubeEnt (fun x ↦ |f x| ^ 2) = cubeEnt (fun x ↦ f x ^ 2) := by
  simp only [sq_abs]

/-- `cubeDirichlet |f| |f| ≤ cubeDirichlet f f`. -/
public theorem cubeDirichlet_abs_le (f : (ι → Bool) → ℝ) :
    cubeDirichlet (fun x ↦ |f x|) (fun x ↦ |f x|) ≤ cubeDirichlet f f := by
  simp only [cubeDirichlet]
  refine Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
  have h := abs_abs_sub_abs_le_abs_sub (f x) (f (Function.update x i (!x i)))
  have hsq : (|f x| - |f (Function.update x i (!x i))|) ^ 2 ≤
      (f x - f (Function.update x i (!x i))) ^ 2 := by
    have h1 := sq_abs (|f x| - |f (Function.update x i (!x i))|)
    have h2 := sq_abs (f x - f (Function.update x i (!x i)))
    have h3 : |(|f x| - |f (Function.update x i (!x i))|)| ^ 2 ≤
        |f x - f (Function.update x i (!x i))| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith
  nlinarith

/-- Auxiliary calculus inequality for Section 2.3 (`main.tex:212–220`):
for `s ∈ [0, 1]`,
`2 s ^ 2 ≥ (1/2) (1+s)^2 log((1+s)^2) + (1/2) (1-s)^2 log((1-s)^2) - (1+s^2) log(1+s^2)`. -/
private theorem twoPoint_phi_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 + s) ^ 2 * Real.log ((1 + s) ^ 2) + (1 - s) ^ 2 * Real.log ((1 - s) ^ 2)) / 2 -
        (1 + s ^ 2) * Real.log (1 + s ^ 2) ≤ 2 * s ^ 2 := by
  rcases eq_or_lt_of_le hs1 with rfl | hslt
  · have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    norm_num [hlog4]
    linarith
  · let φ : ℝ → ℝ := fun t ↦
      2 * t ^ 2 - (1 + t) ^ 2 * Real.log (1 + t) - (1 - t) ^ 2 * Real.log (1 - t) +
        (1 + t ^ 2) * Real.log (1 + t ^ 2)
    let φ' : ℝ → ℝ := fun t ↦
      4 * t + 2 * t * Real.log (1 + t ^ 2) + 2 * (1 - t) * Real.log (1 - t) -
        2 * (1 + t) * Real.log (1 + t)
    have hφ_eq (t : ℝ) :
        2 * t ^ 2 - (((1 + t) ^ 2 * Real.log ((1 + t) ^ 2) +
            (1 - t) ^ 2 * Real.log ((1 - t) ^ 2)) / 2 -
            (1 + t ^ 2) * Real.log (1 + t ^ 2)) = φ t := by
      simp only [φ, Real.log_pow]
      push_cast
      ring
    have hφ_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ⟨ht0, ht1⟩
      have h1p : (1 + t : ℝ) ≠ 0 := by linarith
      have h1m : (1 - t : ℝ) ≠ 0 := by linarith
      have h1s : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 2 using 1
        norm_num
        ring
      have hlin_p : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hlin_m : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hsq_u : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_add 1 using 1
        norm_num
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2 * Real.log (1 + u))
          (2 * (1 + t) * Real.log (1 + t) + (1 + t)) t := by
        have hpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2) (2 * (1 + t)) t := by
          convert hlin_p.pow 2 using 1
          ring
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
          hlin_p.log h1p
        convert hpow.mul hlog using 1
        field_simp [h1p]
      have hd3 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2 * Real.log (1 - u))
          (-(2 * (1 - t) * Real.log (1 - t)) - (1 - t)) t := by
        have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-(2 * (1 - t))) t := by
          convert hlin_m.pow 2 using 1
          ring
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
          hlin_m.log h1m
        convert hpow.mul hlog using 1
        field_simp [h1m]
        ring
      have hd4 : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) * Real.log (1 + u ^ 2))
          (2 * t * Real.log (1 + t ^ 2) + 2 * t) t := by
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u ^ 2)) (2 * t / (1 + t ^ 2)) t :=
          hsq_u.log h1s
        convert hsq_u.mul hlog using 1
        field_simp [h1s]
      convert ((hd1.sub hd2).sub hd3).add hd4 using 1
      simp only [φ']
      ring
    have hφ'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt φ' (4 * t ^ 2 / (1 + t ^ 2) + 2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2))) t := by
      intro t ⟨ht0, ht1⟩
      have h1p : (1 + t : ℝ) ≠ 0 := by linarith
      have h1m : (1 - t : ℝ) ≠ 0 := by linarith
      have h1s : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have hlin_p : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hlin_m : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hsq_u : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_add 1 using 1
        norm_num
      have hd1 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
        simpa using (hasDerivAt_id' t).const_mul 4
      have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.log (1 + u ^ 2))
          (2 * Real.log (1 + t ^ 2) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
        have ha : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul 2
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u ^ 2)) (2 * t / (1 + t ^ 2)) t :=
          hsq_u.log h1s
        convert ha.mul hlog using 1
        field_simp [h1s]
        ring
      have hd3 : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u) * Real.log (1 - u))
          (-2 * Real.log (1 - t) - 2) t := by
        have ha : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u)) (-2) t := by
          convert hlin_m.const_mul 2 using 1; ring
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
          hlin_m.log h1m
        convert ha.mul hlog using 1
        field_simp [h1m]
        ring
      have hd4 : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u) * Real.log (1 + u))
          (2 * Real.log (1 + t) + 2) t := by
        have ha : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u)) 2 t := by
          convert hlin_p.const_mul 2 using 1; ring
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
          hlin_p.log h1p
        convert ha.mul hlog using 1
        field_simp [h1p]
      convert ((hd1.add hd2).add hd3).sub hd4 using 1
      have hlog_eq : Real.log ((1 + t ^ 2) / (1 - t ^ 2)) =
          Real.log (1 + t ^ 2) - Real.log (1 + t) - Real.log (1 - t) := by
        rw [Real.log_div h1s (by nlinarith),
          show (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) by ring,
          Real.log_mul h1p h1m]
        ring
      rw [hlog_eq]
      ring
    have hφ'_mono : MonotoneOn φ' (Set.Ico 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
        (fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφ'_deriv t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ⟨ht0, ht1⟩ : 0 ≤ t ∧ t < 1 := interior_subset ht
      have h1 : 0 ≤ 4 * t ^ 2 / (1 + t ^ 2) := by positivity
      have h2 : 1 ≤ (1 + t ^ 2) / (1 - t ^ 2) := by
        rw [one_le_div (by nlinarith)]
        nlinarith
      linarith [Real.log_nonneg h2]
    have hφ'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ' t := by
      intro t ht
      have h0 : φ' 0 = 0 := by simp [φ']
      rw [← h0]
      exact hφ'_mono ⟨le_rfl, zero_lt_one⟩ ht ht.1
    have hφ_mono : MonotoneOn φ (Set.Ico 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
        (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ hφ'_nonneg t (interior_subset ht))
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hge : 0 ≤ φ s := by
      rw [← hφ0]
      exact hφ_mono ⟨le_rfl, zero_lt_one⟩ ⟨hs0, hslt⟩ hs0
    linarith [hφ_eq s]

private theorem cubeDirichlet_finOne (f : (Fin 1 → Bool) → ℝ) :
    cubeDirichlet f f = (f (fun _ ↦ false) - f (fun _ ↦ true)) ^ 2 / 2 := by
  rw [cubeDirichlet, Fintype.expect_unique]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; ext i; fin_cases i; exact hx
    · right; ext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h; exact Bool.false_ne_true (congr_fun h 0)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, huniv, Finset.sum_pair hne]
  have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
  rw [hcard]
  have hu1 : Function.update (fun _ : Fin 1 ↦ false) default (!(fun _ : Fin 1 ↦ false) default) =
      fun _ ↦ true := by
    ext i; fin_cases i; simp
  have hu2 : Function.update (fun _ : Fin 1 ↦ true) default (!(fun _ : Fin 1 ↦ true) default) =
      fun _ ↦ false := by
    ext i; fin_cases i; simp
  rw [hu1, hu2]
  ring

private theorem cubeEnt_finOne (g : (Fin 1 → Bool) → ℝ) :
    cubeEnt g =
      (g (fun _ ↦ false) * Real.log (g (fun _ ↦ false)) +
        g (fun _ ↦ true) * Real.log (g (fun _ ↦ true))) / 2 -
      ((g (fun _ ↦ false) + g (fun _ ↦ true)) / 2) *
        Real.log ((g (fun _ ↦ false) + g (fun _ ↦ true)) / 2) := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · left; ext i; fin_cases i; exact hx
    · right; ext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
    intro h; exact Bool.false_ne_true (congr_fun h 0)
  simp only [cubeEnt, Finset.expect_eq_sum_div_card, huniv, Finset.sum_pair hne,
    Finset.card_pair hne, Nat.cast_ofNat]

/-- **Two-point log-Sobolev inequality (§2.3, `main.tex:205–220`, sharp constant `α = 1`)**:
for every `f : (Fin 1 → Bool) → ℝ`, `Ent(f ^ 2) ≤ 𝔻(f, f)`. -/
public theorem twoPoint_logSobolev : SatisfiesCubeLSI (Fin 1) 1 := by
  intro f
  rw [one_mul]
  calc cubeEnt (fun x ↦ f x ^ 2)
      = cubeEnt (fun x ↦ |f x| ^ 2) := (cubeEnt_sq_abs f).symm
    _ ≤ cubeDirichlet (fun x ↦ |f x|) (fun x ↦ |f x|) := by
        set a := |f (fun _ ↦ false)|
        set b := |f (fun _ ↦ true)|
        have ha : 0 ≤ a := abs_nonneg _
        have hb : 0 ≤ b := abs_nonneg _
        rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | habpos
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          rw [cubeEnt_finOne, cubeDirichlet_finOne]
          change (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
            ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2
          simp [ha0, hb0]
        · set c := (a + b) / 2
          have hc : 0 < c := by positivity
          set s := (a - b) / (a + b)
          have hsc : a = c * (1 + s) ∧ b = c * (1 - s) := by
            constructor <;> (simp only [c, s]; field_simp [habpos.ne']; ring)
          have hs_abs : |s| ≤ 1 := by
            rw [abs_le]
            constructor
            · simp only [s]; rw [le_div_iff₀ habpos]; linarith
            · simp only [s]; rw [div_le_iff₀ habpos]; linarith
          have hsym :
              ((1 + s) ^ 2 * Real.log ((1 + s) ^ 2) + (1 - s) ^ 2 * Real.log ((1 - s) ^ 2)) / 2 -
                (1 + s ^ 2) * Real.log (1 + s ^ 2) ≤ 2 * s ^ 2 := by
            rcases le_total 0 s with hs0 | hs0
            · exact twoPoint_phi_nonneg hs0 (abs_le.mp hs_abs).2
            · have h :=
                twoPoint_phi_nonneg (neg_nonneg.mpr hs0) (by linarith [(abs_le.mp hs_abs).1])
              convert h using 1 <;> ring_nf
          have hdir : cubeDirichlet (fun x ↦ |f x|) (fun x ↦ |f x|) = c ^ 2 * (2 * s ^ 2) := by
            rw [cubeDirichlet_finOne]
            change (a - b) ^ 2 / 2 = _
            rw [hsc.1, hsc.2]
            ring
          have hent : cubeEnt (fun x ↦ |f x| ^ 2) =
              c ^ 2 * (((1 + s) ^ 2 * Real.log ((1 + s) ^ 2) +
                (1 - s) ^ 2 * Real.log ((1 - s) ^ 2)) / 2 -
                (1 + s ^ 2) * Real.log (1 + s ^ 2)) := by
            have hscaled : (fun x ↦ |f x| ^ 2) =
                fun x ↦ c ^ 2 * ((|f x| / c) ^ 2) := by
              ext x; field_simp [hc.ne']
            rw [hscaled, cubeEnt_const_mul (sq_nonneg c), cubeEnt_finOne]
            congr 1
            have hfa : |f (fun _ ↦ false)| / c = 1 + s := by
              change a / c = 1 + s; rw [hsc.1]; field_simp [hc.ne']
            have hfb : |f (fun _ ↦ true)| / c = 1 - s := by
              change b / c = 1 - s; rw [hsc.2]; field_simp [hc.ne']
            rw [hfa, hfb]
            have hmid : ((1 + s) ^ 2 + (1 - s) ^ 2) / 2 = 1 + s ^ 2 := by ring
            rw [hmid]
          rw [hent, hdir]
          exact mul_le_mul_of_nonneg_left hsym (sq_nonneg c)
    _ ≤ cubeDirichlet f f := cubeDirichlet_abs_le f

/-- Counterexample refuting the prose constant `α = 2` on the two-point space (`main.tex:208`):
for `f(false) = 2, f(true) = 0`, `𝔻(f, f) = 2 < 4 log 2 = 2 Ent(f ^ 2)`. -/
public theorem twoPoint_logSobolev_two_false : ¬ SatisfiesCubeLSI (Fin 1) 2 := by
  intro h
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ 1 + signVal (x 0)
  have hspec := h f
  rw [cubeDirichlet_finOne, cubeEnt_finOne] at hspec
  have hff : f (fun _ ↦ false) = 2 := by simp [f]; norm_num
  have hft : f (fun _ ↦ true) = 0 := by simp [f]
  rw [hff, hft] at hspec
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have : Real.exp (1 / 2) < 2 := by
      have hlt := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) this
  norm_num [hlog4] at hspec
  linarith

end TwoPointLSI

end Papers.arxiv_1101_2913
