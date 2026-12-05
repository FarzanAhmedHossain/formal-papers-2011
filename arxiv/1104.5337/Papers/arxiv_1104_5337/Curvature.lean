module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Connections

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Tensors of Complex Connections on Conformal Kähler Norden Manifolds

Formalizes the curvature results from Marta Teofilova, *"Complex connections on conformal Kähler
manifolds with Norden metric"* (`arXiv:1104.5337v1`):

- Lowered deformation tensor `Q(x, y, z) = g(Q(x, y), z)`, its covariant derivative `∇Q`,
  and the curvature relation `(3.12)` between `R'` and `R`.
- Proposition 3.1 (eqs. `(3.9)`–`(3.10)`): the Kähler curvature-like tensor `R⁰` of `∇⁰` on any
  `𝒲₁`-manifold with closed `θ*`.
- Proposition 3.2 (eq. `(3.11)`): invariance of the Weyl tensor under `∇ → ∇⁰` for `2n ≥ 4`.
- Formulas `(3.13)` and `(3.14)` expressing `R'` in terms of `R⁰`, `A₁`, `A₂`, `π₁ - π₂`, and
  `π₃` on conformal Kähler manifolds with Norden metric (`𝒲₁⁰`).
- Theorem 3.4 (eqs. `(3.15)`–`(3.16)`) and its sharp characterization: `R'` is Kähler
  curvature-like iff `A₁ - A₂ ∈ span{g, g̃}` (for `2n ≥ 4`), yielding `λ₇ = -λ₅`, `λ₈ = -λ₆`
  under linear independence modulo `span{g, g̃}`.
- Corollary 3.1, the two-parameter `𝒲₁` remark (`dθ* = 0` only), Corollary 3.2 (Weyl invariance),
  and Theorem 3.5 (eq. `(3.17)`) on Bochner tensor invariance for `2n ≥ 6`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Norden Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

section CurvatureSection3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Lowered Deformation Tensor `Q`, Its Covariant Derivative `∇Q`, and Eq. `(3.12)` -/

/-- The lowered `(0, 3)`-deformation tensor `Q(u, v, w) = g(Q(u, v), w)`. -/
def deformationTensorLower (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (deformationTensor S c x).toLinearMap₁₂.compr₂ (S.metric x).toBilinForm
theorem deformationTensorLower_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) : deformationTensorLower S c x =
      (deformationTensor S c x).toLinearMap₁₂.compr₂ (S.metric x).toBilinForm := by rfl
@[simp, grind =] theorem deformationTensorLower_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w : TangentSpace I x) :
    deformationTensorLower S c x u v w = S.metric x (deformationTensor S c x u v) w := by rfl

private theorem deformationTensorLower_expand (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w : TangentSpace I x) :
    deformationTensorLower S c x u v w =
      (1 / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x (S.J x v) * S.metric x u w -
          S.metric x u v * S.leeFormTheta x (S.J x w)) +
        (1 / (S.halfDim : ℝ)) * ((c.lam1 * S.leeFormTheta x u * S.metric x v w +
            c.lam2 * S.leeFormTheta x u * S.metric x v (S.J x w) +
            c.lam3 * S.leeFormTheta x (S.J x u) * S.metric x v w +
            c.lam4 * S.leeFormTheta x (S.J x u) * S.metric x v (S.J x w)) +
          (c.lam5 * (S.leeFormTheta x v * S.metric x u w -
              S.leeFormTheta x (S.J x v) * S.metric x u (S.J x w)) +
            c.lam6 * (S.leeFormTheta x v * S.metric x u (S.J x w) +
              S.leeFormTheta x (S.J x v) * S.metric x u w) +
            c.lam7 * (S.metric x u v * S.leeFormTheta x w -
              S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w)) +
            c.lam8 * (S.metric x u (S.J x v) * S.leeFormTheta x w +
              S.metric x u v * S.leeFormTheta x (S.J x w)))) := by
  simp only [deformationTensorLower_apply, deformationTensor_apply, map_add, map_sub, map_smul,
    add_apply, sub_apply, smul_apply, smul_eq_mul, S.metric_J_apply, S.metric_leeVector_apply]
  ring

private theorem tensorF_eq_of_isW1 (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1)
    (hn : 1 ≤ S.halfDim) (x : M) (a b d : TangentSpace I x) : S.tensorF x a b d =
    (1 / (2 * (S.halfDim : ℝ))) * (S.metric x a b * S.leeFormTheta x d +
      S.metric x a (S.J x b) * S.leeFormTheta x (S.J x d) + S.metric x a d * S.leeFormTheta x b +
      S.metric x a (S.J x d) * S.leeFormTheta x (S.J x b)) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have := S.isW1_iff.mp hW1 x a b d; field_simp [hn0]; linarith

private theorem mdθ (S : AlmostComplexNordenStructure I M)
    {A : Π y : M, TangentSpace I y} {x : M} (hA : MDiffAt (T% A) x) :
    MDiffAt (fun y ↦ S.leeFormTheta y (A y)) x := by
  have hθ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (S.leeFormThetaCLM y)) x :=
    (S.contMDiff_leeFormThetaCLM x).mdifferentiableAt (by simp)
  have hclm := hθ.clm_bundle_apply hA; rw [mdifferentiableAt_totalSpace] at hclm
  simpa using hclm.2
private theorem mdθJ (S : AlmostComplexNordenStructure I M)
    {A : Π y : M, TangentSpace I y} {x : M} (hA : MDiffAt (T% A) x) :
    MDiffAt (fun y ↦ S.leeFormTheta y (S.J y (A y))) x := mdθ S (S.mdifferentiableAt_J_apply hA)
private theorem mdgJ (S : AlmostComplexNordenStructure I M) {A B : Π y : M, TangentSpace I y}
    {x : M} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
    MDiffAt (fun y ↦ S.metric y (A y) (S.J y (B y))) x :=
  S.metric.mdifferentiableAt_apply hA (S.mdifferentiableAt_J_apply hB)
private theorem mvθ (S : AlmostComplexNordenStructure I M) {A : Π y : M, TangentSpace I y}
    {x : M} (hA : MDiffAt (T% A) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.leeFormTheta y (A y)) x u =
      S.covDerivTheta x u (A x) + S.leeFormTheta x (S.cov A x u) := by
  linarith [S.covDerivTheta_apply hA u]
private theorem mvθJ (S : AlmostComplexNordenStructure I M) {A : Π y : M, TangentSpace I y}
    {x : M} (hA : MDiffAt (T% A) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.leeFormTheta y (S.J y (A y))) x u =
      S.covDerivThetaStar x u (A x) + S.leeFormTheta x (S.J x (S.cov A x u)) := by
  linarith [S.covDerivThetaStar_apply hA u]
private theorem mvgJ (S : AlmostComplexNordenStructure I M) {A B : Π y : M, TangentSpace I y}
    {x : M} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.metric y (A y) (S.J y (B y))) x u =
      S.tensorF x u (B x) (A x) + S.metric x (S.cov A x u) (S.J x (B x)) +
        S.metric x (A x) (S.J x (S.cov B x u)) := by
  have hm := S.isMetricCompatible.mvfderiv_eq hA (S.mdifferentiableAt_J_apply hB) u
  rw [eq_add_of_sub_eq (S.covDerivJ_apply hB u).symm, map_add,
    S.metric.apply_comm x (A x) (S.covDerivJ x u (B x)), ← S.tensorF_apply_eq] at hm
  linarith

section
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
private theorem md_cmul (c : ℝ) {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    MDiffAt (fun y ↦ c * f y) x := mdifferentiableAt_const.mul hf
private theorem md_add {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) :
    MDiffAt (fun y ↦ f y + g y) x := hf.add hg
private theorem md_sub {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) :
    MDiffAt (fun y ↦ f y - g y) x := hf.sub hg
private theorem md_mul {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x) :
    MDiffAt (fun y ↦ f y * g y) x := hf.mul hg
private theorem mv_add {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ f y + g y) x u =
    mvfderiv I f x u + mvfderiv I g x u := by
  simpa using congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_fun_add hf hg)
private theorem mv_sub {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ f y - g y) x u =
    mvfderiv I f x u - mvfderiv I g x u := by
  simpa using congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_fun_sub hf hg)
private theorem mv_mul {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ f y * g y) x u =
    mvfderiv I f x u * g x + f x * mvfderiv I g x u := by
  rw [mvfderiv_fun_mul hf hg]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
private theorem mv_cmul (c : ℝ) {f : M → ℝ} {x : M} (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * f y) x u = c * mvfderiv I f x u := by
  change mvfderiv I (fun y ↦ c • f y) x u = _
  rw [TauCeti.mvfderiv_const_smul hf c, smul_apply, smul_eq_mul]
private theorem mv_lin2 (a b : ℝ) {f g : M → ℝ} {x : M} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ a * f y + b * g y) x u =
    a * mvfderiv I f x u + b * mvfderiv I g x u := by
  rw [mv_add (md_cmul a hf) (md_cmul b hg), mv_cmul a hf, mv_cmul b hg]
private theorem mv_lin4 (a₁ a₂ a₃ a₄ : ℝ) {f₁ f₂ f₃ f₄ : M → ℝ} {x : M}
    (h₁ : MDiffAt f₁ x) (h₂ : MDiffAt f₂ x) (h₃ : MDiffAt f₃ x) (h₄ : MDiffAt f₄ x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ a₁ * f₁ y + a₂ * f₂ y + a₃ * f₃ y + a₄ * f₄ y) x u =
      a₁ * mvfderiv I f₁ x u + a₂ * mvfderiv I f₂ x u +
        a₃ * mvfderiv I f₃ x u + a₄ * mvfderiv I f₄ x u := by
  have m₁ := md_cmul a₁ h₁; have m₂ := md_cmul a₂ h₂
  have m₃ := md_cmul a₃ h₃; have m₄ := md_cmul a₄ h₄
  rw [mv_add (md_add (md_add m₁ m₂) m₃) m₄, mv_add (md_add m₁ m₂) m₃, mv_add m₁ m₂,
    mv_cmul a₁ h₁, mv_cmul a₂ h₂, mv_cmul a₃ h₃, mv_cmul a₄ h₄]
end

private def covDerivDeformationLowerRaw (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w z : TangentSpace I x) : ℝ :=
  (1 / (2 * (S.halfDim : ℝ))) * (S.covDerivThetaStar x u w * S.metric x v z -
      S.metric x v w * S.covDerivThetaStar x u z) + (1 / (S.halfDim : ℝ)) *
    ((c.lam1 * S.covDerivTheta x u v * S.metric x w z + c.lam2 * (S.covDerivTheta x u v *
      S.metric x w (S.J x z) + S.leeFormTheta x v * S.tensorF x u z w) +
      c.lam3 * S.covDerivThetaStar x u v * S.metric x w z + c.lam4 * (S.covDerivThetaStar x u v *
      S.metric x w (S.J x z) + S.leeFormTheta x (S.J x v) * S.tensorF x u z w)) +
      (c.lam5 * (S.covDerivTheta x u w * S.metric x v z - (S.covDerivThetaStar x u w *
        S.metric x v (S.J x z) + S.leeFormTheta x (S.J x w) * S.tensorF x u z v)) +
      c.lam6 * (S.covDerivTheta x u w * S.metric x v (S.J x z) + S.leeFormTheta x w *
        S.tensorF x u z v + S.covDerivThetaStar x u w * S.metric x v z) +
      c.lam7 * (S.metric x v w * S.covDerivTheta x u z - (S.tensorF x u w v *
        S.leeFormTheta x (S.J x z) + S.metric x v (S.J x w) * S.covDerivThetaStar x u z)) +
      c.lam8 * (S.tensorF x u w v * S.leeFormTheta x z + S.metric x v (S.J x w) *
        S.covDerivTheta x u z + S.metric x v w * S.covDerivThetaStar x u z)))

private theorem mvfderiv_deformationTensorLower_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) {V W Z : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ deformationTensorLower S c y (V y) (W y) (Z y)) x u =
      covDerivDeformationLowerRaw S c x u (V x) (W x) (Z x) +
        deformationTensorLower S c x (S.cov V x u) (W x) (Z x) +
        deformationTensorLower S c x (V x) (S.cov W x u) (Z x) +
        deformationTensorLower S c x (V x) (W x) (S.cov Z x u) := by
  have hθV := mdθ S hV; have hθW := mdθ S hW; have hθZ := mdθ S hZ
  have hθJV := mdθJ S hV; have hθJW := mdθJ S hW; have hθJZ := mdθJ S hZ
  have hgVW := S.metric.mdifferentiableAt_apply hV hW
  have hgVZ := S.metric.mdifferentiableAt_apply hV hZ
  have hgWZ := S.metric.mdifferentiableAt_apply hW hZ
  have hgVJW := mdgJ S hV hW; have hgVJZ := mdgJ S hV hZ; have hgWJZ := mdgJ S hW hZ
  have ht1 := md_mul hθV hgWZ; have ht2 := md_mul hθV hgWJZ; have ht3 := md_mul hθJV hgWZ
  have ht4 := md_mul hθJV hgWJZ; have ht5a := md_mul hθW hgVZ; have ht5b := md_mul hθJW hgVJZ
  have ht6a := md_mul hθW hgVJZ; have ht6b := md_mul hθJW hgVZ; have ht7a := md_mul hθZ hgVW
  have ht7b := md_mul hθJZ hgVJW; have ht8a := md_mul hθZ hgVJW; have ht8b := md_mul hθJZ hgVW
  let f0 : M → ℝ := fun y ↦ S.leeFormTheta y (S.J y (W y)) * S.metric y (V y) (Z y) -
    S.leeFormTheta y (S.J y (Z y)) * S.metric y (V y) (W y)
  let f14 : M → ℝ := fun y ↦ c.lam1 * (S.leeFormTheta y (V y) * S.metric y (W y) (Z y)) +
    c.lam2 * (S.leeFormTheta y (V y) * S.metric y (W y) (S.J y (Z y))) +
    c.lam3 * (S.leeFormTheta y (S.J y (V y)) * S.metric y (W y) (Z y)) +
    c.lam4 * (S.leeFormTheta y (S.J y (V y)) * S.metric y (W y) (S.J y (Z y)))
  let f58 : M → ℝ := fun y ↦ c.lam5 * (S.leeFormTheta y (W y) * S.metric y (V y) (Z y) -
      S.leeFormTheta y (S.J y (W y)) * S.metric y (V y) (S.J y (Z y))) +
    c.lam6 * (S.leeFormTheta y (W y) * S.metric y (V y) (S.J y (Z y)) +
      S.leeFormTheta y (S.J y (W y)) * S.metric y (V y) (Z y)) +
    c.lam7 * (S.leeFormTheta y (Z y) * S.metric y (V y) (W y) -
      S.leeFormTheta y (S.J y (Z y)) * S.metric y (V y) (S.J y (W y))) +
    c.lam8 * (S.leeFormTheta y (Z y) * S.metric y (V y) (S.J y (W y)) +
      S.leeFormTheta y (S.J y (Z y)) * S.metric y (V y) (W y))
  have hf14 : MDiffAt f14 x :=
    md_add (md_add (md_add (md_cmul _ ht1) (md_cmul _ ht2)) (md_cmul _ ht3)) (md_cmul _ ht4)
  have hf58 : MDiffAt f58 x := md_add (md_add (md_add (md_cmul _ (md_sub ht5a ht5b))
    (md_cmul _ (md_add ht6a ht6b))) (md_cmul _ (md_sub ht7a ht7b))) (md_cmul _ (md_add ht8a ht8b))
  have hfun : (fun y ↦ deformationTensorLower S c y (V y) (W y) (Z y)) =
      fun y ↦ (1 / (2 * (S.halfDim : ℝ))) * f0 y + (1 / (S.halfDim : ℝ)) * (f14 y + f58 y) := by
    funext y; rw [deformationTensorLower_expand]; dsimp only [f0, f14, f58]; ring
  rw [hfun, mv_lin2 _ _ (md_sub ht6b ht8b) (md_add hf14 hf58) u, mv_add hf14 hf58 u]
  dsimp only [f0, f14, f58]
  rw [mv_sub ht6b ht8b u, mv_lin4 _ _ _ _ ht1 ht2 ht3 ht4 u,
    mv_lin4 _ _ _ _ (md_sub ht5a ht5b) (md_add ht6a ht6b) (md_sub ht7a ht7b) (md_add ht8a ht8b) u,
    mv_sub ht5a ht5b u, mv_add ht6a ht6b u, mv_sub ht7a ht7b u, mv_add ht8a ht8b u,
    mv_mul hθV hgWZ u, mv_mul hθV hgWJZ u, mv_mul hθJV hgWZ u, mv_mul hθJV hgWJZ u,
    mv_mul hθW hgVZ u, mv_mul hθJW hgVJZ u, mv_mul hθW hgVJZ u, mv_mul hθJW hgVZ u,
    mv_mul hθZ hgVW u, mv_mul hθJZ hgVJW u, mv_mul hθZ hgVJW u, mv_mul hθJZ hgVW u,
    mvθ S hV u, mvθ S hW u, mvθ S hZ u, mvθJ S hV u, mvθJ S hW u, mvθJ S hZ u,
    S.isMetricCompatible.mvfderiv_eq hV hW u, S.isMetricCompatible.mvfderiv_eq hV hZ u,
    S.isMetricCompatible.mvfderiv_eq hW hZ u, mvgJ S hV hW u, mvgJ S hV hZ u, mvgJ S hW hZ u]
  simp only [covDerivDeformationLowerRaw, deformationTensorLower_expand,
    S.metric.apply_comm x (S.cov V x u) (W x), S.metric.apply_comm x (S.cov V x u) (Z x),
    S.metric.apply_comm x (S.cov W x u) (Z x), S.metric.apply_comm x (V x) (S.cov W x u),
    S.metric.apply_comm x (V x) (S.cov Z x u), S.metric.apply_comm x (W x) (S.cov Z x u),
    S.metric_J_comm x (S.cov V x u) (W x), S.metric_J_comm x (S.cov V x u) (Z x),
    S.metric_J_comm x (S.cov W x u) (Z x), S.metric_J_comm x (V x) (S.cov W x u),
    S.metric_J_comm x (V x) (S.cov Z x u), S.metric_J_comm x (W x) (S.cov Z x u)]
  ring

private def mk4 {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → V → V → V → ℝ)
    (ha1 : ∀ x₁ x₂ y z u, f (x₁ + x₂) y z u = f x₁ y z u + f x₂ y z u)
    (hs1 : ∀ (c : ℝ) x y z u, f (c • x) y z u = c * f x y z u)
    (ha2 : ∀ x y₁ y₂ z u, f x (y₁ + y₂) z u = f x y₁ z u + f x y₂ z u)
    (hs2 : ∀ (c : ℝ) x y z u, f x (c • y) z u = c * f x y z u)
    (ha3 : ∀ x y z₁ z₂ u, f x y (z₁ + z₂) u = f x y z₁ u + f x y z₂ u)
    (hs3 : ∀ (c : ℝ) x y z u, f x y (c • z) u = c * f x y z u)
    (ha4 : ∀ x y z u₁ u₂, f x y z (u₁ + u₂) = f x y z u₁ + f x y z u₂)
    (hs4 : ∀ (c : ℝ) x y z u, f x y z (c • u) = c * f x y z u) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ LinearMap.mk₂ ℝ (f x y) (ha3 x y) (fun c z u ↦ hs3 c x y z u)
      (ha4 x y) (fun c z u ↦ hs4 c x y z u))
    (fun x₁ x₂ y ↦ by ext z u; exact ha1 x₁ x₂ y z u)
    (fun c x y ↦ by ext z u; exact hs1 c x y z u)
    (fun x y₁ y₂ ↦ by ext z u; exact ha2 x y₁ y₂ z u)
    (fun c x y ↦ by ext z u; exact hs2 c x y z u)

/-- The covariant derivative `(∇_u Q)(v, w, z)` of the lowered deformation tensor `Q`. -/
def covDerivDeformationLower (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  mk4 (covDerivDeformationLowerRaw S c x)
    (fun _ _ _ _ _ ↦ by
      simp only [covDerivDeformationLowerRaw, map_add, add_apply, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [covDerivDeformationLowerRaw, map_smul, smul_apply,
      LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [covDerivDeformationLowerRaw, map_add, add_apply]; ring)
    (fun _ _ _ _ _ ↦ by
      simp only [covDerivDeformationLowerRaw, map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by
      simp only [covDerivDeformationLowerRaw, map_add, add_apply, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [covDerivDeformationLowerRaw, map_smul, smul_apply,
      LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [covDerivDeformationLowerRaw, map_add,
      LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by
      simp only [covDerivDeformationLowerRaw, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
theorem covDerivDeformationLower_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w z : TangentSpace I x) : covDerivDeformationLower S c x u v w z =
      mvfderiv I (fun p ↦ deformationTensorLower S c p
          (extend E v p) (extend E w p) (extend E z p)) x u -
        deformationTensorLower S c x (S.cov (extend E v) x u) w z -
        deformationTensorLower S c x v (S.cov (extend E w) x u) z -
        deformationTensorLower S c x v w (S.cov (extend E z) x u) := by
  have hm := mvfderiv_deformationTensorLower_apply S c (mdifferentiableAt_extend I E v)
    (mdifferentiableAt_extend I E w) (mdifferentiableAt_extend I E z) u
  simp only [extend_apply_self] at hm
  change covDerivDeformationLowerRaw S c x u v w z = _; linarith
theorem covDerivDeformationLower_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) {V W Z : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) : covDerivDeformationLower S c x u (V x) (W x) (Z x) =
      mvfderiv I (fun y ↦ deformationTensorLower S c y (V y) (W y) (Z y)) x u -
        deformationTensorLower S c x (S.cov V x u) (W x) (Z x) -
        deformationTensorLower S c x (V x) (S.cov W x u) (Z x) -
        deformationTensorLower S c x (V x) (W x) (S.cov Z x u) := by
  have hm := mvfderiv_deformationTensorLower_apply S c hV hW hZ u
  change covDerivDeformationLowerRaw S c x u (V x) (W x) (Z x) = _; linarith

/-- Explicit formula for `(∇_u Q)(v, w, z)` on any `𝒲₁`-manifold with `S.halfDim ≥ 1` in terms
of `∇θ`, `θ`, `g`, and `J`. -/
theorem covDerivDeformationLower_eq (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M)
    (u v w z : TangentSpace I x) :
    covDerivDeformationLower S c x u v w z =
      let n : ℝ := S.halfDim; let θ := S.leeFormTheta x; let g := S.metric x; let J := S.J x
      let Dθ := S.covDerivTheta x
      let F := fun a b d ↦ (1 / (2 * n)) *
        (g a b * θ d + g a (J b) * θ (J d) + g a d * θ b + g a (J d) * θ (J b))
      let Dθs := fun a b ↦ Dθ a (J b) + F a b (S.leeVector x)
      (1 / (2 * n)) * (Dθs u w * g v z - g v w * Dθs u z) + (1 / n) *
        ((c.lam1 * Dθ u v * g w z + c.lam2 * (Dθ u v * g w (J z) + θ v * F u z w) +
            c.lam3 * Dθs u v * g w z + c.lam4 * (Dθs u v * g w (J z) + θ (J v) * F u z w)) +
          (c.lam5 * (Dθ u w * g v z - (Dθs u w * g v (J z) + θ (J w) * F u z v)) +
            c.lam6 * (Dθ u w * g v (J z) + θ w * F u z v + Dθs u w * g v z) +
            c.lam7 * (g v w * Dθ u z - (F u w v * θ (J z) + g v (J w) * Dθs u z)) +
            c.lam8 * (F u w v * θ z + g v (J w) * Dθ u z + g v w * Dθs u z))) := by
  change covDerivDeformationLowerRaw S c x u v w z = _
  simp only [covDerivDeformationLowerRaw, S.covDerivThetaStar_eq, tensorF_eq_of_isW1 S hW1 hn x]

private theorem md_flip (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (x : M) :
    MDiffAt (T% fun y ↦ deformationTensorFlip S c y (A y) (B y)) x :=
  ((contMDiff_deformationTensor_apply S c hB hA).congr fun y ↦
    congrArg (TotalSpace.mk' E y) (deformationTensorFlip_apply S c y (A y) (B y))).mdifferentiable
      (by simp) x

section Curvature
variable [T2Space M]
open scoped Papers.arxiv_1104_5337

/-- **Formula `(3.12)`**: relation between the lowered `(0, 4)`-curvature tensor `R'` of `∇'`
and the Riemann curvature tensor `R` of `∇`. -/
theorem complexCurvTensor4_eq_add_deformation (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    complexCurvTensor4 S c x u v w z = S.curvTensor4 x u v w z +
      covDerivDeformationLower S c x u v w z - covDerivDeformationLower S c x v u w z +
      S.metric x (deformationTensor S c x u (deformationTensor S c x v w)) z -
      S.metric x (deformationTensor S c x v (deformationTensor S c x u w)) z := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let W := extend E z; have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E z
  have hX_md := (hX.mdifferentiable (by simp)) x; have hY_md := (hY.mdifferentiable (by simp)) x
  have hZ_md := (hZ.mdifferentiable (by simp)) x
  have hXZ_md := ((S.cov.contMDiff_apply hX hZ).mdifferentiable (by simp)) x
  have hYZ_md := ((S.cov.contMDiff_apply hY hZ).mdifferentiable (by simp)) x
  have hcov_Y := S.isMetricCompatible.mvfderiv_eq
    ((contMDiff_deformationTensor_apply S c hY hZ).mdifferentiable (by simp) x) hW (X x)
  have hcov_X := S.isMetricCompatible.mvfderiv_eq
    ((contMDiff_deformationTensor_apply S c hX hZ).mdifferentiable (by simp) x) hW (Y x)
  have hcd_Y := covDerivDeformationLower_apply S c hY_md hZ_md hW (X x)
  have hcd_X := covDerivDeformationLower_apply S c hX_md hZ_md hW (Y x)
  dsimp only [W] at hcov_Y hcov_X hcd_Y hcd_X; rw [extend_apply_self] at hcov_Y hcov_X hcd_Y hcd_X
  rw [complexCurvTensor4_apply, S.curvTensor4_apply,
    (complexConnection S c).curvatureTensor_apply x hX hY hZ, complexConnection_def,
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero S.cov
      S.isLeviCivitaConnection.torsion (deformationTensorFlip S c) hX_md hY_md hXZ_md hYZ_md
      (md_flip S c hZ hX x) (md_flip S c hZ hY x), ← S.cov.curvatureTensor_apply x hX hY hZ]
  simp only [map_add, map_sub, add_apply, sub_apply, deformationTensorFlip_apply]
  change _ = _ + _ - _ + _ - _; simp only [deformationTensorLower_apply] at hcd_Y hcd_X; linarith

/-! ### 2. Proposition 3.1 (Eqs. `(3.9)` and `(3.10)`): Curvature of `∇⁰` -/

/-- The symmetric `(0, 2)`-tensor `P` appearing in the decomposition of `R⁰`:
`P(u, v) = (∇_u θ)(J v) + (1 / (2n)) θ(u) θ(v) + (θ(Ω) / (4n)) g(u, v)`
`+ (θ(J Ω) / (2n)) g(u, J v)`. -/
def canonTensorP (S : AlmostComplexNordenStructure I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.covDerivTheta x u (S.J x v) +
      (1 / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x u * S.leeFormTheta x v) +
      (S.leeFormTheta x (S.leeVector x) / (4 * (S.halfDim : ℝ))) * S.metric x u v +
      (S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) *
        S.metric x u (S.J x v))
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
omit [T2Space M] in
theorem canonTensorP_def (S : AlmostComplexNordenStructure I M) (x : M)
    (u v : TangentSpace I x) : canonTensorP S x u v = S.covDerivTheta x u (S.J x v) +
      (1 / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x u * S.leeFormTheta x v) +
      (S.leeFormTheta x (S.leeVector x) / (4 * (S.halfDim : ℝ))) * S.metric x u v +
      (S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) *
        S.metric x u (S.J x v) := by rfl
omit [T2Space M] in
@[simp, grind =] theorem canonTensorP_apply (S : AlmostComplexNordenStructure I M) (x : M)
    (u v : TangentSpace I x) : canonTensorP S x u v = S.covDerivTheta x u (S.J x v) +
      (1 / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x u * S.leeFormTheta x v) +
      (S.leeFormTheta x (S.leeVector x) / (4 * (S.halfDim : ℝ))) * S.metric x u v +
      (S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) *
        S.metric x u (S.J x v) := by rfl
omit [T2Space M] in
/-- On any `𝒲₁`-manifold with closed `θ*`, `canonTensorP` is symmetric. -/
theorem canonTensorP_isSymm (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1)
    (hθs : S.leeFormThetaStarForm.IsClosed) (x : M) : (canonTensorP S x).IsSymm := by
  have hsymθs := (isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree
    S.leeFormThetaStarForm).mp hθs x
  refine ⟨fun u v ↦ ?_⟩
  have h1 : S.covDerivThetaStar x u v = S.covDerivThetaStar x v u := by
    simpa only [S.covDerivThetaStar_def] using hsymθs u v
  rw [S.covDerivThetaStar_eq x u v, S.covDerivThetaStar_eq x v u,
    hW1.tensorF_symm_leeVector x u v] at h1
  simp only [canonTensorP_apply, add_right_cancel h1, S.metric.apply_comm x u v,
    S.metric_J_comm x u v]; ring

omit [T2Space M] in
private theorem canon0_quad (S : AlmostComplexNordenStructure I M) (x : M)
    (u v w z : TangentSpace I x) :
    S.metric x (deformationTensor S canon0Coeff x u (deformationTensor S canon0Coeff x v w)) z =
      (1 / (2 * (S.halfDim : ℝ))) ^ 2 *
        ((S.leeFormTheta x (S.J x w) * S.leeFormTheta x (S.J x v) +
            S.metric x v w * S.leeFormTheta x (S.leeVector x)) * S.metric x u z -
          (S.leeFormTheta x (S.J x w) * S.metric x u v -
            S.metric x v w * S.leeFormTheta x (S.J x u)) * S.leeFormTheta x (S.J x z)) := by
  simp only [canon0Coeff_def, deformationTensor_apply, naturalCoeff_lam1, naturalCoeff_lam2,
    naturalCoeff_lam3, naturalCoeff_lam4, naturalCoeff_lam5, naturalCoeff_lam6,
    naturalCoeff_lam7, naturalCoeff_lam8, neg_zero, zero_smul, add_zero, smul_zero, map_sub,
    map_smul, sub_apply, smul_apply, smul_eq_mul, S.J_apply_J, map_neg, S.metric_leeVector_apply,
    S.metric_J_apply, S.metric_apply_leeVector, S.metric_J_comm x u (S.leeVector x)]; ring

/-- **Proposition 3.1 (eq. `(3.9)`)**: on a `𝒲₁`-manifold with `2n ≥ 2`, the curvature `R⁰` of
`∇⁰` satisfies `R⁰ = R - (1 / (2n)) • ψ₁(g, P)`. -/
theorem canonCurvTensor4_eq (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1)
    (hn : 1 ≤ S.halfDim) (x : M) : canonCurvTensor4 S x = S.curvTensor4 x -
      (1 / (2 * (S.halfDim : ℝ))) • psi1 (S.metric x).toBilinForm (canonTensorP S x) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  ext u v w z
  rw [canonCurvTensor4_def, complexCurvTensor4_eq_add_deformation,
    covDerivDeformationLower_eq S hW1 hn, covDerivDeformationLower_eq S hW1 hn,
    canon0_quad, canon0_quad]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, psi1_apply,
    ContinuousLinearMap.toBilinForm_apply, canonTensorP_apply, canon0Coeff_def,
    naturalCoeff_lam1, naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4,
    naturalCoeff_lam5, naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8, neg_zero,
    zero_mul, mul_zero, add_zero, S.metric_leeVector_apply, S.metric_apply_leeVector,
    S.metric.apply_comm x v u, S.metric_J_comm x v u, S.metric_J_comm x u (S.leeVector x),
    S.metric_J_comm x v (S.leeVector x)]; field_simp [hn0]; ring

private theorem curvatureTensor_apply_J_of_isAlmostComplex
    (S : AlmostComplexNordenStructure I M)
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞]
    (hac : IsAlmostComplexConnection S.toAlmostComplex cov') (x : M)
    (u v w : TangentSpace I x) :
    cov'.curvatureTensor x u v (S.J x w) = S.J x (cov'.curvatureTensor x u v w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hcomm {W : Π y : M, TangentSpace I y} {y : M} (hW : MDiffAt (T% W) y)
      (a : TangentSpace I y) : cov' (fun q ↦ S.J q (W q)) y a = S.J y (cov' W y a) := by
    rw [show (fun q ↦ S.J q (W q)) = fun q ↦ S.toAlmostComplex q (W q) from
      funext fun q ↦ S.J_apply q (W q), S.J_apply]
    exact (isAlmostComplexConnection_iff_apply S.toAlmostComplex cov').mp hac hW a
  rw [cov'.curvatureTensor_apply x hX hY (S.contMDiff_J_apply hZ),
    cov'.curvatureTensor_apply x hX hY hZ, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply,
    show (fun y ↦ cov' (fun q ↦ S.J q (Z q)) y (X y)) = fun y ↦ S.J y (cov' Z y (X y)) from
      funext fun y ↦ hcomm ((hZ.mdifferentiable (by simp)) y) (X y),
    show (fun y ↦ cov' (fun q ↦ S.J q (Z q)) y (Y y)) = fun y ↦ S.J y (cov' Z y (Y y)) from
      funext fun y ↦ hcomm ((hZ.mdifferentiable (by simp)) y) (Y y),
    hcomm (((cov'.contMDiff_apply hY hZ).mdifferentiable (by simp)) x) (X x),
    hcomm (((cov'.contMDiff_apply hX hZ).mdifferentiable (by simp)) x) (Y x),
    hcomm ((hZ.mdifferentiable (by simp)) x) (mlieBracket I X Y x), map_sub, map_sub]

/-- On any `𝒲₁`-manifold with `S.halfDim ≥ 1`, every connection `∇'` in the eight-parameter
family satisfies the Kähler identity `R'(u, v, J w, J z) = -R'(u, v, w, z)`. -/
private theorem complexCurvTensor4_apply_J_J (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M)
    (u v w z : TangentSpace I x) :
    complexCurvTensor4 S c x u v (S.J x w) (S.J x z) = -complexCurvTensor4 S c x u v w z := by
  have hac := isAlmostComplexConnection_complexConnection S hW1 hn c
  rw [complexCurvTensor4_apply, complexCurvTensor4_apply,
    curvatureTensor_apply_J_of_isAlmostComplex S (complexConnection S c) hac x u v w,
    S.metric_J_J]

/-- On any `𝒲₁`-manifold with closed `θ*` and `2n ≥ 2`, `R⁰` is a Kähler curvature-like tensor. -/
theorem isKahlerCurvatureLikeTensor_canonCurvTensor4 (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hθs : S.leeFormThetaStarForm.IsClosed) (hn : 1 ≤ S.halfDim) (x : M) :
    IsKahlerCurvatureLikeTensor (S.toAlmostComplex.almostComplexStructureAt x)
      (canonCurvTensor4 S x) := by
  rw [isKahlerCurvatureLikeTensor_iff]; refine ⟨?_, fun u v w z ↦ ?_⟩
  · rw [canonCurvTensor4_eq S hW1 hn x]
    exact (S.isCurvatureLikeTensor_curvTensor4 x).sub
      ((isCurvatureLikeTensor_psi1 (S.metric.symm x) (canonTensorP_isSymm S hW1 hθs x)).smul _)
  · rw [canonCurvTensor4_def]
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply]
    exact complexCurvTensor4_apply_J_J S hW1 hn canon0Coeff x u v w z

/-! ### 3. Proposition 3.2 (Eq. `(3.11)`): Weyl Tensor Invariance under `∇ → ∇⁰` -/

/-- **Proposition 3.2**: on a `𝒲₁`-manifold with `2n ≥ 4`, the Weyl conformal curvature tensor is
invariant under `∇ → ∇⁰`, i.e., `W(R⁰) = W(R)`. -/
theorem weylTensor_canonCurvTensor4 (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 2 ≤ S.halfDim) (x : M) :
    weylTensor (S.metric x).toBilinForm (S.metric.nondegenerate x) (canonCurvTensor4 S x) =
      S.weylTensor4 x := by
  have : Nonempty M := ⟨x⟩; have hdim : 3 ≤ Module.finrank ℝ (TangentSpace I x) := by
    change 3 ≤ Module.finrank ℝ E; rw [← S.two_mul_halfDim]; omega
  rw [canonCurvTensor4_eq S hW1 (by omega) x, weylTensor_sub, weylTensor_smul,
    weylTensor_psi1_eq_zero (S.metric.nondegenerate x) hdim (canonTensorP S x),
    S.weylTensor4_eq_weylTensor x]; ext u v w z; simp

end Curvature

/-! ### 4. Formulas `(3.13)` and `(3.14)` (`main.tex:512-542`) -/

section BilinearForms

private theorem covDerivTheta_symm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (x : M) (u v : TangentSpace I x) :
    S.covDerivTheta x u v = S.covDerivTheta x v u :=
  (S.isConformalKahlerNorden_iff_covDeriv.mp hCK).2.1 x u v
private theorem covDerivTheta_J_symm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (x : M) (u v : TangentSpace I x) :
    S.covDerivTheta x u (S.J x v) = S.covDerivTheta x v (S.J x u) :=
  (S.isConformalKahlerNorden_iff_covDeriv.mp hCK).2.2 x u v
private theorem covDerivThetaStar_symm (S : AlmostComplexNordenStructure I M)
    (hθs : S.leeFormThetaStarForm.IsClosed) (x : M) (u v : TangentSpace I x) :
    S.covDerivThetaStar x u v = S.covDerivThetaStar x v u := by
  simpa only [S.covDerivThetaStar_def] using
    (isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree S.leeFormThetaStarForm).mp hθs x u v

/-- The symmetric hybrid `(0, 2)`-tensor `S₃(u, v) = θ(u) θ(J v) + θ(J u) θ(v)` from `(3.16)`. -/
def curvatureS3 (S : AlmostComplexNordenStructure I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.leeFormTheta x).smulRight (S.leeFormThetaStar x) +
    (S.leeFormThetaStar x).smulRight (S.leeFormTheta x)
theorem curvatureS3_def (S : AlmostComplexNordenStructure I M) (x : M) :
    curvatureS3 S x = (S.leeFormTheta x).smulRight (S.leeFormThetaStar x) +
      (S.leeFormThetaStar x).smulRight (S.leeFormTheta x) := by rfl
@[simp, grind =] theorem curvatureS3_apply (S : AlmostComplexNordenStructure I M) (x : M)
    (u v : TangentSpace I x) :
    curvatureS3 S x u v = S.leeFormTheta x u * S.leeFormTheta x (S.J x v) +
      S.leeFormTheta x (S.J x u) * S.leeFormTheta x v := by
  simp only [curvatureS3, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, S.leeFormThetaStar_apply]
theorem curvatureS3_isSymm (S : AlmostComplexNordenStructure I M) (x : M) :
    (curvatureS3 S x).IsSymm := ⟨fun _ _ ↦ by simp only [curvatureS3_apply]; ring⟩
theorem curvatureS3_isHybrid (S : AlmostComplexNordenStructure I M) (x : M) :
    IsHybridBilin (S.toAlmostComplex.almostComplexStructureAt x) (curvatureS3 S x) := by
  rw [isHybridBilin_iff]; intro u v; simp only [curvatureS3_apply, S.J_apply_J, map_neg,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply]; ring

/-- The symmetric hybrid `(0, 2)`-tensor `A₁` from `(3.14)` (`main.tex:531-536`). -/
def curvatureA1 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := S.halfDim; let T2 := (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
    (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)
  (c.lam7 / n) • (S.covDerivTheta x).toBilinForm +
    (c.lam8 / n) • (S.covDerivTheta x).toBilinForm.compRight (S.J x) +
    (c.lam7 ^ 2 / n ^ 2 + c.lam8 * (1 - 2 * c.lam8) / (2 * n ^ 2)) • T2 +
    (c.lam7 * (4 * c.lam8 - 1) / (2 * n ^ 2)) • curvatureS3 S x
theorem curvatureA1_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    curvatureA1 S c x = (c.lam7 / (S.halfDim : ℝ)) • (S.covDerivTheta x).toBilinForm +
      (c.lam8 / (S.halfDim : ℝ)) • (S.covDerivTheta x).toBilinForm.compRight (S.J x) +
      (c.lam7 ^ 2 / (S.halfDim : ℝ) ^ 2 + c.lam8 * (1 - 2 * c.lam8) /
          (2 * (S.halfDim : ℝ) ^ 2)) • ((S.leeFormTheta x).smulRight (S.leeFormTheta x) -
        (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)) +
      (c.lam7 * (4 * c.lam8 - 1) / (2 * (S.halfDim : ℝ) ^ 2)) • curvatureS3 S x := by rfl
@[simp, grind =] theorem curvatureA1_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v : TangentSpace I x) : curvatureA1 S c x u v =
      (c.lam7 / (S.halfDim : ℝ)) * (S.covDerivTheta x u v + (c.lam7 / (S.halfDim : ℝ)) *
        (S.leeFormTheta x u * S.leeFormTheta x v - S.leeFormTheta x (S.J x u) *
          S.leeFormTheta x (S.J x v))) +
      (c.lam8 / (S.halfDim : ℝ)) * (S.covDerivTheta x u (S.J x v) +
        ((1 - 2 * c.lam8) / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x u * S.leeFormTheta x v -
          S.leeFormTheta x (S.J x u) * S.leeFormTheta x (S.J x v))) +
      (c.lam7 * (4 * c.lam8 - 1) / (2 * (S.halfDim : ℝ) ^ 2)) * (S.leeFormTheta x u *
        S.leeFormTheta x (S.J x v) + S.leeFormTheta x (S.J x u) * S.leeFormTheta x v) := by
  simp only [curvatureA1_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.compRight_apply,
    LinearMap.smulRight_apply, S.leeFormThetaStar_apply, curvatureS3_apply]; ring
theorem curvatureA1_isSymm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    (curvatureA1 S c x).IsSymm := ⟨fun u v ↦ by simp only [curvatureA1_apply,
  covDerivTheta_symm S hCK x u v, covDerivTheta_J_symm S hCK x u v]; ring⟩
theorem curvatureA1_isHybrid (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    IsHybridBilin (S.toAlmostComplex.almostComplexStructureAt x) (curvatureA1 S c x) := by
  rw [isHybridBilin_iff]; intro u v; simp only [curvatureA1_apply, S.J_apply_J, map_neg,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    covDerivTheta_symm S hCK x u v, covDerivTheta_J_symm S hCK x u v]; ring

/-- The symmetric hybrid `(0, 2)`-tensor `A₂` from `(3.14)` (`main.tex:537-542`). -/
def curvatureA2 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := S.halfDim; let T2 := (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
    (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)
  (-c.lam5 / n) • (S.covDerivTheta x).toBilinForm -
    (c.lam6 / n) • (S.covDerivTheta x).toBilinForm.compRight (S.J x) +
    (c.lam5 ^ 2 / n ^ 2 - c.lam6 * (1 + 2 * c.lam6) / (2 * n ^ 2)) • T2 +
    (c.lam5 * (4 * c.lam6 + 1) / (2 * n ^ 2)) • curvatureS3 S x
theorem curvatureA2_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    curvatureA2 S c x = (-c.lam5 / (S.halfDim : ℝ)) • (S.covDerivTheta x).toBilinForm -
      (c.lam6 / (S.halfDim : ℝ)) • (S.covDerivTheta x).toBilinForm.compRight (S.J x) +
      (c.lam5 ^ 2 / (S.halfDim : ℝ) ^ 2 - c.lam6 * (1 + 2 * c.lam6) /
          (2 * (S.halfDim : ℝ) ^ 2)) • ((S.leeFormTheta x).smulRight (S.leeFormTheta x) -
        (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)) +
      (c.lam5 * (4 * c.lam6 + 1) / (2 * (S.halfDim : ℝ) ^ 2)) • curvatureS3 S x := by rfl
@[simp, grind =] theorem curvatureA2_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v : TangentSpace I x) : curvatureA2 S c x u v =
      -(c.lam5 / (S.halfDim : ℝ)) * (S.covDerivTheta x u v - (c.lam5 / (S.halfDim : ℝ)) *
        (S.leeFormTheta x u * S.leeFormTheta x v - S.leeFormTheta x (S.J x u) *
          S.leeFormTheta x (S.J x v))) -
      (c.lam6 / (S.halfDim : ℝ)) * (S.covDerivTheta x u (S.J x v) +
        ((1 + 2 * c.lam6) / (2 * (S.halfDim : ℝ))) * (S.leeFormTheta x u * S.leeFormTheta x v -
          S.leeFormTheta x (S.J x u) * S.leeFormTheta x (S.J x v))) +
      (c.lam5 * (4 * c.lam6 + 1) / (2 * (S.halfDim : ℝ) ^ 2)) * (S.leeFormTheta x u *
        S.leeFormTheta x (S.J x v) + S.leeFormTheta x (S.J x u) * S.leeFormTheta x v) := by
  simp only [curvatureA2_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.compRight_apply,
    LinearMap.smulRight_apply, S.leeFormThetaStar_apply, curvatureS3_apply]; ring
theorem curvatureA2_isSymm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    (curvatureA2 S c x).IsSymm := ⟨fun u v ↦ by simp only [curvatureA2_apply,
  covDerivTheta_symm S hCK x u v, covDerivTheta_J_symm S hCK x u v]; ring⟩
theorem curvatureA2_isHybrid (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    IsHybridBilin (S.toAlmostComplex.almostComplexStructureAt x) (curvatureA2 S c x) := by
  rw [isHybridBilin_iff]; intro u v; simp only [curvatureA2_apply, S.J_apply_J, map_neg,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    covDerivTheta_symm S hCK x u v, covDerivTheta_J_symm S hCK x u v]; ring

/-- The symmetric hybrid `(0, 2)`-tensor `S₁` from `(3.16)` (`main.tex:572-576`). -/
def curvatureS1 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := S.halfDim; let gx := (S.metric x).toBilinForm
  let T2 := (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
    (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)
  (S.covDerivTheta x).toBilinForm + (c.lam7 / n) • T2 -
    (c.lam7 * S.leeFormTheta x (S.leeVector x) / (2 * n)) • gx +
    (c.lam7 * S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * n)) •
      associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x) gx
theorem curvatureS1_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    curvatureS1 S c x = (S.covDerivTheta x).toBilinForm + (c.lam7 / (S.halfDim : ℝ)) •
      ((S.leeFormTheta x).smulRight (S.leeFormTheta x) - (S.leeFormThetaStar x).smulRight
        (S.leeFormThetaStar x)) - (c.lam7 * S.leeFormTheta x (S.leeVector x) /
      (2 * (S.halfDim : ℝ))) • (S.metric x).toBilinForm + (c.lam7 * S.leeFormTheta x
        (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) • associatedNordenMetric
      (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm := by rfl
@[simp, grind =] theorem curvatureS1_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v : TangentSpace I x) : curvatureS1 S c x u v =
      S.covDerivTheta x u v + (c.lam7 / (S.halfDim : ℝ)) * (S.leeFormTheta x u *
        S.leeFormTheta x v - S.leeFormTheta x (S.J x u) * S.leeFormTheta x (S.J x v)) -
      (c.lam7 * S.leeFormTheta x (S.leeVector x) / (2 * (S.halfDim : ℝ))) * S.metric x u v +
      (c.lam7 * S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) *
        S.metric x u (S.J x v) := by
  simp only [curvatureS1_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
    S.leeFormThetaStar_apply, associatedNordenMetric_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply]
theorem curvatureS1_isSymm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    (curvatureS1 S c x).IsSymm := ⟨fun u v ↦ by simp only [curvatureS1_apply,
  covDerivTheta_symm S hCK x u v, S.metric.apply_comm x u v, S.metric_J_comm x u v]; ring⟩
theorem curvatureS1_isHybrid (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    IsHybridBilin (S.toAlmostComplex.almostComplexStructureAt x) (curvatureS1 S c x) := by
  rw [isHybridBilin_iff]; intro u v; simp only [curvatureS1_apply, S.J_apply_J, map_neg,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    covDerivTheta_J_symm S hCK x u v, S.metric_J_comm x u v, S.metric.apply_comm x u v]; ring

/-- The symmetric hybrid `(0, 2)`-tensor `S₂` from `(3.16)` (`main.tex:577-580`). -/
def curvatureS2 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := S.halfDim; let gx := (S.metric x).toBilinForm
  let T2 := (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
    (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)
  (S.covDerivTheta x).toBilinForm.compRight (S.J x) + ((1 - 2 * c.lam8) / (2 * n)) • T2 +
    (c.lam8 * S.leeFormTheta x (S.leeVector x) / (2 * n)) • gx +
    ((1 - c.lam8) * S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * n)) •
      associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x) gx
theorem curvatureS2_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    curvatureS2 S c x = (S.covDerivTheta x).toBilinForm.compRight (S.J x) +
      ((1 - 2 * c.lam8) / (2 * (S.halfDim : ℝ))) • ((S.leeFormTheta x).smulRight
        (S.leeFormTheta x) - (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x)) +
      (c.lam8 * S.leeFormTheta x (S.leeVector x) / (2 * (S.halfDim : ℝ))) •
        (S.metric x).toBilinForm + ((1 - c.lam8) * S.leeFormTheta x (S.J x (S.leeVector x)) /
      (2 * (S.halfDim : ℝ))) • associatedNordenMetric
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm := by rfl
@[simp, grind =] theorem curvatureS2_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v : TangentSpace I x) : curvatureS2 S c x u v =
      S.covDerivTheta x u (S.J x v) + ((1 - 2 * c.lam8) / (2 * (S.halfDim : ℝ))) *
        (S.leeFormTheta x u * S.leeFormTheta x v - S.leeFormTheta x (S.J x u) *
          S.leeFormTheta x (S.J x v)) +
      (c.lam8 * S.leeFormTheta x (S.leeVector x) / (2 * (S.halfDim : ℝ))) * S.metric x u v +
      ((1 - c.lam8) * S.leeFormTheta x (S.J x (S.leeVector x)) / (2 * (S.halfDim : ℝ))) *
        S.metric x u (S.J x v) := by
  simp only [curvatureS2_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.compRight_apply,
    LinearMap.smulRight_apply, S.leeFormThetaStar_apply, associatedNordenMetric_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply]
theorem curvatureS2_isSymm (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    (curvatureS2 S c x).IsSymm := ⟨fun u v ↦ by simp only [curvatureS2_apply,
  covDerivTheta_J_symm S hCK x u v, S.metric.apply_comm x u v, S.metric_J_comm x u v]; ring⟩
theorem curvatureS2_isHybrid (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) :
    IsHybridBilin (S.toAlmostComplex.almostComplexStructureAt x) (curvatureS2 S c x) := by
  rw [isHybridBilin_iff]; intro u v; simp only [curvatureS2_apply, S.J_apply_J, map_neg,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    covDerivTheta_symm S hCK x u v, S.metric_J_comm x u v, S.metric.apply_comm x u v]; ring

private def tailCoeff (c : ComplexCoeff) : ComplexCoeff :=
  ⟨0, 0, 0, 0, c.lam5, c.lam6, c.lam7, c.lam8⟩
private def headDeform (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (u y : TangentSpace I x) : TangentSpace I x := (1 / (S.halfDim : ℝ)) •
  ((c.lam1 * S.leeFormTheta x u + c.lam3 * S.leeFormTheta x (S.J x u)) • y +
    (c.lam2 * S.leeFormTheta x u + c.lam4 * S.leeFormTheta x (S.J x u)) • S.J x y)
private def pure58Deform (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (u y : TangentSpace I x) : TangentSpace I x := (1 / (S.halfDim : ℝ)) •
  (c.lam5 • (S.leeFormTheta x y • u - S.leeFormTheta x (S.J x y) • S.J x u) +
    c.lam6 • (S.leeFormTheta x y • S.J x u + S.leeFormTheta x (S.J x y) • u) +
    c.lam7 • (S.metric x u y • S.leeVector x - S.metric x u (S.J x y) • S.J x (S.leeVector x)) +
    c.lam8 • (S.metric x u (S.J x y) • S.leeVector x + S.metric x u y • S.J x (S.leeVector x)))
private theorem deformationTensor_canon0Coeff_apply (S : AlmostComplexNordenStructure I M)
    (x : M) (u y : TangentSpace I x) : deformationTensor S canon0Coeff x u y =
    (1 / (2 * (S.halfDim : ℝ))) • (S.leeFormTheta x (S.J x y) • u -
      S.metric x u y • S.J x (S.leeVector x)) := by simp [canon0Coeff_def]
private theorem deformationTensor_eq_tail_add_head (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u y : TangentSpace I x) : deformationTensor S c x u y =
    deformationTensor S (tailCoeff c) x u y + headDeform S c x u y := by
  simp only [deformationTensor_apply, tailCoeff, headDeform]; module
private theorem deformationTensor_tail_eq_canon_add_pure58 (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u y : TangentSpace I x) :
    deformationTensor S (tailCoeff c) x u y =
      deformationTensor S canon0Coeff x u y + pure58Deform S c x u y := by
  simp only [deformationTensor_apply, tailCoeff, canon0Coeff_def, naturalCoeff_lam1,
    naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4, naturalCoeff_lam5,
    naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8, pure58Deform]; module
private theorem head_quad_symm (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (u v w : TangentSpace I x) :
    headDeform S c x u (headDeform S c x v w) = headDeform S c x v (headDeform S c x u w) := by
  simp only [headDeform, map_add, map_smul, smul_add, smul_smul, S.J_apply_J]; module
private theorem pure58_head_quad_symm (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w z : TangentSpace I x) :
    S.metric x (pure58Deform S c x u (headDeform S c x v w)) z +
        S.metric x (headDeform S c x u (pure58Deform S c x v w)) z -
      (S.metric x (pure58Deform S c x v (headDeform S c x u w)) z +
        S.metric x (headDeform S c x v (pure58Deform S c x u w)) z) = 0 := by
  simp only [pure58Deform, headDeform, map_add, map_sub, map_smul, map_neg, add_apply, sub_apply,
    neg_apply, smul_apply, smul_eq_mul, S.J_apply_J, S.metric_J_apply, S.metric_leeVector_apply,
    S.metric.apply_comm x v w, S.metric.apply_comm x u w, S.metric_J_comm x v w,
    S.metric_J_comm x u w]; ring

private def bilinN {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)
    (g B : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  mk4 (fun u v w z ↦
      g v w * B u z - g u w * B v z - g v (J w) * B u (J z) + g u (J w) * B v (J z))
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
private theorem bilinN_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : AlmostComplexStructure V) (g B : LinearMap.BilinForm ℝ V) (u v w z : V) :
    bilinN J g B u v w z =
      g v w * B u z - g u w * B v z - g v (J w) * B u (J z) + g u (J w) * B v (J z) := rfl
private theorem exists_metric_self_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : ∃ e : V, g e e ≠ 0 := by
  by_contra! hz; have hg0 : g = 0 := by
    ext u v; have h1 := hz (u + v)
    simp only [map_add, LinearMap.add_apply, hz u, hz v, hg.apply_comm v u,
      LinearMap.zero_apply] at h1 ⊢; linarith
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  exact hu ((hg.nondegenerate.1 u) fun w ↦ by simp [hg0])
private theorem eq_add_smul_metric_of_bilinN {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {J : AlmostComplexStructure V} {g B : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hBs : B.IsSymm) (hBh : IsHybridBilin J B)
    (hN : ∀ u v w z : V, bilinN J g B u v w z + bilinN J g B u v z w = 0) :
    ∃ a b : ℝ, B = a • g + b • associatedNordenMetric J g := by
  obtain ⟨e, he⟩ := exists_metric_self_ne_zero hg
  let d : ℝ := g e e ^ 2 + g e (J e) ^ 2
  have hd : d ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (sq_nonneg _)).ne'
  have mul0 {r : ℝ} (h : d * r = 0) : r = 0 := (mul_eq_zero.mp h).resolve_left hd
  let a : ℝ := (B e e * g e e + B e (J e) * g e (J e)) / d
  let b : ℝ := (B e e * g e (J e) - B e (J e) * g e e) / d
  let B' : LinearMap.BilinForm ℝ V := B - a • g - b • associatedNordenMetric J g
  have hB's : B'.IsSymm := ⟨fun u v ↦ by simp only [B', LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, associatedNordenMetric_apply, hBs.eq u v,
    hg.apply_comm u v, hg.isSymm_associatedNordenMetric.eq u v]⟩
  have hB'h : IsHybridBilin J B' :=
    (hBh.sub (hg.isHybridBilin.smul a)).sub (hg.isHybridBilin_associatedNordenMetric.smul b)
  have ⟨hB'ee, hB'eJe⟩ : B' e e = 0 ∧ B' e (J e) = 0 := by
    simp only [B', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      associatedNordenMetric_apply, J.apply_apply, map_neg, a, b]
    constructor <;> (field_simp [hd]; ring)
  have hB'Jee : B' (J e) e = 0 := by rw [hB's.eq, hB'eJe]
  have hB'JeJe : B' (J e) (J e) = 0 := by rw [hB'h.apply_J_J hB's, hB'ee, neg_zero]
  have hN' (u v w z : V) : bilinN J g B' u v w z + bilinN J g B' u v z w = 0 := by
    have h0 := hN u v w z; simp only [bilinN_apply] at h0
    simp only [bilinN_apply, B', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      associatedNordenMetric_apply, J.apply_apply, map_neg]; linear_combination h0
  have hU_e (t : V) (ht1 : g e t = 0) (ht2 : g e (J t) = 0) : B' t e = 0 ∧ B' t (J e) = 0 := by
    have h1 := hN' e t e e; have h2 := hN' (J e) t e e
    rw [hg.apply_comm e t] at ht1; rw [hg.apply_comm e (J t), hg.apply_left] at ht2
    simp only [bilinN_apply, ht1, ht2, hB'ee, hB'eJe, hB'Jee, hB'JeJe, hg.apply_left e e,
      hg.apply_J_J e e] at h1 h2
    exact ⟨mul0 (by linear_combination -g e e * h1 / 2 - g e (J e) * h2 / 2),
      mul0 (by linear_combination g e (J e) * h1 / 2 - g e e * h2 / 2)⟩
  have hU_U (u z : V) (hu1 : g e u = 0) (hu2 : g e (J u) = 0) (hz1 : g e z = 0)
      (hz2 : g e (J z) = 0) : B' u z = 0 := by
    have h1 := hN' u e e z; have h2 := hN' u e e (J z)
    rw [hg.apply_comm e u] at hu1; rw [hg.apply_comm e (J u), hg.apply_left] at hu2
    simp only [bilinN_apply, hu1, hu2, hz1, hz2, hB'ee, hB'eJe, J.apply_apply, map_neg] at h1 h2
    exact mul0 (by linear_combination g e e * h1 + g e (J e) * h2)
  refine ⟨a, b, eq_of_sub_eq_zero ?_⟩; rw [sub_add_eq_sub_sub]; change B' = 0; ext u v
  let c₁ (w : V) := (g e w * g e e + g e (J w) * g e (J e)) / d
  let c₂ (w : V) := (g e w * g e (J e) - g e (J w) * g e e) / d
  let proj (w : V) : V := w - c₁ w • e - c₂ w • J e
  have hproj (w : V) : g e (proj w) = 0 ∧ g e (J (proj w)) = 0 := by
    simp only [proj, c₁, c₂, map_sub, map_smul, smul_eq_mul, J.apply_apply, map_neg]
    constructor <;> (field_simp [hd]; ring)
  have ⟨hu1, hu2⟩ := hproj u; have ⟨hv1, hv2⟩ := hproj v
  have hue := hU_e (proj u) hu1 hu2; have hve := hU_e (proj v) hv1 hv2
  rw [show u = proj u + c₁ u • e + c₂ u • J e by dsimp only [proj]; abel,
    show v = proj v + c₁ v • e + c₂ v • J e by dsimp only [proj]; abel]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hU_U (proj u) (proj v) hu1 hu2 hv1 hv2, hue.1, hue.2, hB's.eq e (proj v), hve.1,
    hB's.eq (J e) (proj v), hve.2, hB'ee, hB'eJe, hB'Jee, hB'JeJe, LinearMap.zero_apply,
    mul_zero, add_zero]

/-- On a Norden space of dimension `2n ≥ 6`, `(ψ₁ - ψ₂)(S) = 0` iff `S = 0` for any symmetric
hybrid `(0, 2)`-tensor `S`. -/
theorem psi1_sub_psi2_eq_zero_iff_of_six_le_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V)
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    psi1 g S - psi2 J g S = 0 ↔ S = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext x y z u; simp [h]⟩
  have hn1 : 4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (Module.finrank ℝ V / 2 : ℕ) := by
      exact_mod_cast (by omega : 3 ≤ Module.finrank ℝ V / 2)
    linarith
  have htr := congrArg (curvScalar g hg.nondegenerate) h
  rw [curvScalar_psi1_sub_psi2 hg hS hSh, curvScalar_zero] at htr
  replace htr := (mul_eq_zero.mp htr).resolve_left hn1
  have htrs := congrArg (curvScalarStar J g hg.nondegenerate) h
  rw [curvScalarStar_psi1_sub_psi2 hg hS hSh, curvScalarStar_zero] at htrs
  replace htrs := (mul_eq_zero.mp htrs).resolve_left hn1
  have hric := congrArg (curvRicci g hg.nondegenerate) h
  rw [curvRicci_psi1_sub_psi2 hg hS hSh, curvRicci_zero, htr, htrs] at hric
  simp only [zero_smul, add_zero, sub_zero] at hric
  exact (smul_eq_zero.mp hric).resolve_left
    (by linarith [show (6 : ℝ) ≤ Module.finrank ℝ V from by exact_mod_cast hdim])

private theorem covDerivDeformationLower_sub_tail (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    (covDerivDeformationLower S c x u v w z - covDerivDeformationLower S c x v u w z) -
      (covDerivDeformationLower S (tailCoeff c) x u v w z -
        covDerivDeformationLower S (tailCoeff c) x v u w z) = (1 / (S.halfDim : ℝ)) *
      (c.lam2 * (S.leeFormTheta x v * S.tensorF x u z w -
          S.leeFormTheta x u * S.tensorF x v z w) + c.lam4 * (S.leeFormTheta x (S.J x v) *
          S.tensorF x u z w - S.leeFormTheta x (S.J x u) * S.tensorF x v z w)) := by
  change (covDerivDeformationLowerRaw S c x u v w z - covDerivDeformationLowerRaw S c x v u w z) -
    (covDerivDeformationLowerRaw S (tailCoeff c) x u v w z -
      covDerivDeformationLowerRaw S (tailCoeff c) x v u w z) = _
  simp only [covDerivDeformationLowerRaw, tailCoeff, covDerivTheta_symm S hCK x u v,
    covDerivThetaStar_symm S hCK.isClosed_thetaStar x u v]; ring
private theorem covDerivDeformationLower_tail_sub_canon0 (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    covDerivDeformationLower S (tailCoeff c) x u v w z -
      covDerivDeformationLower S canon0Coeff x u v w z = (1 / (S.halfDim : ℝ)) *
      (c.lam5 * (S.covDerivTheta x u w * S.metric x v z - (S.covDerivThetaStar x u w *
          S.metric x v (S.J x z) + S.leeFormTheta x (S.J x w) * S.tensorF x u z v)) +
        c.lam6 * (S.covDerivTheta x u w * S.metric x v (S.J x z) +
          S.leeFormTheta x w * S.tensorF x u z v + S.covDerivThetaStar x u w * S.metric x v z) +
        c.lam7 * (S.metric x v w * S.covDerivTheta x u z - (S.tensorF x u w v *
          S.leeFormTheta x (S.J x z) + S.metric x v (S.J x w) * S.covDerivThetaStar x u z)) +
        c.lam8 * (S.tensorF x u w v * S.leeFormTheta x z +
          S.metric x v (S.J x w) * S.covDerivTheta x u z +
          S.metric x v w * S.covDerivThetaStar x u z)) := by
  change covDerivDeformationLowerRaw S (tailCoeff c) x u v w z -
    covDerivDeformationLowerRaw S canon0Coeff x u v w z = _
  simp only [covDerivDeformationLowerRaw, tailCoeff, canon0Coeff_def, naturalCoeff_lam1,
    naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4, naturalCoeff_lam5,
    naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8]; ring

private def curvBilinPair (S : AlmostComplexNordenStructure I M) (x : M)
    (A1 A2 : TangentSpace I x → TangentSpace I x → ℝ) (u v w z : TangentSpace I x) : ℝ :=
  S.metric x v w * A1 u z - S.metric x u w * A1 v z + S.metric x u z * A2 v w -
    S.metric x v z * A2 u w - S.metric x v (S.J x w) * A1 u (S.J x z) +
    S.metric x u (S.J x w) * A1 v (S.J x z) - S.metric x u (S.J x z) * A2 v (S.J x w) +
    S.metric x v (S.J x z) * A2 u (S.J x w)
private def quadA1 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (a b : TangentSpace I x) : ℝ :=
  ((c.lam7 ^ 2 - c.lam8 ^ 2) / (S.halfDim : ℝ) ^ 2) * (S.leeFormTheta x a * S.leeFormTheta x b -
    S.leeFormTheta x (S.J x a) * S.leeFormTheta x (S.J x b)) +
    (2 * c.lam7 * c.lam8 / (S.halfDim : ℝ) ^ 2) * curvatureS3 S x a b
private def quadA2 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (a b : TangentSpace I x) : ℝ :=
  ((c.lam5 ^ 2 - c.lam6 ^ 2) / (S.halfDim : ℝ) ^ 2) * (S.leeFormTheta x a * S.leeFormTheta x b -
    S.leeFormTheta x (S.J x a) * S.leeFormTheta x (S.J x b)) +
    (2 * c.lam5 * c.lam6 / (S.halfDim : ℝ) ^ 2) * curvatureS3 S x a b
private def linA1 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (a b : TangentSpace I x) : ℝ := (c.lam7 / (S.halfDim : ℝ)) * S.covDerivTheta x a b +
  (c.lam8 / (S.halfDim : ℝ)) * S.covDerivTheta x a (S.J x b) +
  (c.lam8 / (2 * (S.halfDim : ℝ) ^ 2)) * (S.leeFormTheta x a * S.leeFormTheta x b -
    S.leeFormTheta x (S.J x a) * S.leeFormTheta x (S.J x b)) -
  (c.lam7 / (2 * (S.halfDim : ℝ) ^ 2)) * curvatureS3 S x a b
private def linA2 (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M)
    (a b : TangentSpace I x) : ℝ := -(c.lam5 / (S.halfDim : ℝ)) * S.covDerivTheta x a b -
  (c.lam6 / (S.halfDim : ℝ)) * S.covDerivTheta x a (S.J x b) -
  (c.lam6 / (2 * (S.halfDim : ℝ) ^ 2)) * (S.leeFormTheta x a * S.leeFormTheta x b -
    S.leeFormTheta x (S.J x a) * S.leeFormTheta x (S.J x b)) +
  (c.lam5 / (2 * (S.halfDim : ℝ) ^ 2)) * curvatureS3 S x a b

private theorem pure58_quad_curv_eq (S : AlmostComplexNordenStructure I M) (hn : 1 ≤ S.halfDim)
    (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    S.metric x (pure58Deform S c x u (pure58Deform S c x v w)) z -
      S.metric x (pure58Deform S c x v (pure58Deform S c x u w)) z =
      curvBilinPair S x (quadA1 S c x) (quadA2 S c x) u v w z +
        (((c.lam5 * c.lam7 - c.lam6 * c.lam8) / (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x
          (S.leeVector x) + ((c.lam5 * c.lam8 + c.lam6 * c.lam7) / (S.halfDim : ℝ) ^ 2) *
          S.leeFormTheta x (S.J x (S.leeVector x))) * (pi1 (S.metric x).toBilinForm -
            pi2 (S.toAlmostComplex.almostComplexStructureAt x)
              (S.metric x).toBilinForm) u v w z -
        (((c.lam5 * c.lam8 + c.lam6 * c.lam7) / (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x
          (S.leeVector x) - ((c.lam5 * c.lam7 - c.lam6 * c.lam8) / (S.halfDim : ℝ) ^ 2) *
          S.leeFormTheta x (S.J x (S.leeVector x))) *
          pi3 (S.toAlmostComplex.almostComplexStructureAt x)
            (S.metric x).toBilinForm u v w z := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [curvBilinPair, quadA1, quadA2, pure58Deform, curvatureS3_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, pi1_def, pi2_def, pi3_def, psi1_apply, psi2_apply,
    ContinuousLinearMap.toBilinForm_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    associatedNordenMetric_apply, map_add, map_sub, map_smul, map_neg, add_apply, sub_apply,
    smul_apply, smul_eq_mul, S.J_apply_J, S.metric_J_apply, S.metric.apply_comm x v u,
    S.metric_J_comm x v u, S.metric_J_comm x u (S.leeVector x),
    S.metric_J_comm x v (S.leeVector x), S.metric_leeVector_apply, S.metric_apply_leeVector]
  field_simp [hn0]; ring
private theorem pure58_lin_curv_eq (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1)
    (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M) (u v w z : TangentSpace I x) :
    (covDerivDeformationLower S (tailCoeff c) x u v w z -
        covDerivDeformationLower S canon0Coeff x u v w z) -
      (covDerivDeformationLower S (tailCoeff c) x v u w z -
        covDerivDeformationLower S canon0Coeff x v u w z) +
      (S.metric x (deformationTensor S canon0Coeff x u (pure58Deform S c x v w)) z +
        S.metric x (pure58Deform S c x u (deformationTensor S canon0Coeff x v w)) z -
        (S.metric x (deformationTensor S canon0Coeff x v (pure58Deform S c x u w)) z +
          S.metric x (pure58Deform S c x v (deformationTensor S canon0Coeff x u w)) z)) =
      curvBilinPair S x (linA1 S c x) (linA2 S c x) u v w z +
        ((c.lam7 - c.lam5) / (2 * (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x
          (S.J x (S.leeVector x))) * (pi1 (S.metric x).toBilinForm -
            pi2 (S.toAlmostComplex.almostComplexStructureAt x)
              (S.metric x).toBilinForm) u v w z +
        ((c.lam6 - c.lam8) / (2 * (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x
          (S.J x (S.leeVector x))) * pi3 (S.toAlmostComplex.almostComplexStructureAt x)
            (S.metric x).toBilinForm u v w z := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [covDerivDeformationLower_tail_sub_canon0, covDerivDeformationLower_tail_sub_canon0]
  simp only [curvBilinPair, linA1, linA2, S.covDerivThetaStar_eq, tensorF_eq_of_isW1 S hW1 hn x,
    deformationTensor_canon0Coeff_apply, pure58Deform, curvatureS3_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, pi1_def, pi2_def, pi3_def, psi1_apply, psi2_apply,
    ContinuousLinearMap.toBilinForm_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
    associatedNordenMetric_apply, map_add, map_sub, map_smul, map_neg, add_apply, sub_apply,
    smul_apply, smul_eq_mul, S.J_apply_J, S.metric_J_apply, S.metric.apply_comm x v u,
    S.metric_J_comm x v u, S.metric_J_comm x u (S.leeVector x),
    S.metric_J_comm x v (S.leeVector x), S.metric_leeVector_apply, S.metric_apply_leeVector]
  field_simp [hn0]; ring

end BilinearForms

section CurvatureResults
variable [T2Space M]

private theorem complexCurvTensor4_eq_tail (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M)
    (u v w z : TangentSpace I x) :
    complexCurvTensor4 S c x u v w z = complexCurvTensor4 S (tailCoeff c) x u v w z := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hQ := deformationTensor_eq_tail_add_head S c x
  have hqt := deformationTensor_tail_eq_canon_add_pure58 S c x
  have hadd a y₁ y₂ : headDeform S c x a (y₁ + y₂) =
      headDeform S c x a y₁ + headDeform S c x a y₂ := by
    simp only [headDeform, map_add, smul_add]; module
  have hsplit (a b : TangentSpace I x) :
      S.metric x (deformationTensor S c x a (deformationTensor S c x b w)) z =
        S.metric x (deformationTensor S (tailCoeff c) x a (deformationTensor S (tailCoeff c) x
          b w)) z + S.metric x (deformationTensor S canon0Coeff x a (headDeform S c x b w)) z +
        S.metric x (headDeform S c x a (deformationTensor S canon0Coeff x b w)) z +
        S.metric x (pure58Deform S c x a (headDeform S c x b w)) z +
        S.metric x (headDeform S c x a (pure58Deform S c x b w)) z +
        S.metric x (headDeform S c x a (headDeform S c x b w)) z := by
    rw [hQ b w, hQ a, map_add, map_add, map_add, add_apply, add_apply, hadd, map_add, add_apply,
      hqt a (headDeform S c x b w), show headDeform S c x a (deformationTensor S (tailCoeff c) x b
        w) = headDeform S c x a (deformationTensor S canon0Coeff x b w) +
        headDeform S c x a (pure58Deform S c x b w) by rw [hqt b w, hadd]]
    simp only [map_add, add_apply]; ring
  have hcan : S.metric x (deformationTensor S canon0Coeff x u (headDeform S c x v w)) z +
        S.metric x (headDeform S c x u (deformationTensor S canon0Coeff x v w)) z -
      (S.metric x (deformationTensor S canon0Coeff x v (headDeform S c x u w)) z +
        S.metric x (headDeform S c x v (deformationTensor S canon0Coeff x u w)) z) =
      -((covDerivDeformationLower S c x u v w z - covDerivDeformationLower S c x v u w z) -
        (covDerivDeformationLower S (tailCoeff c) x u v w z -
          covDerivDeformationLower S (tailCoeff c) x v u w z)) := by
    rw [covDerivDeformationLower_sub_tail S hCK c x u v w z,
      tensorF_eq_of_isW1 S hCK.isW1 hn x u, tensorF_eq_of_isW1 S hCK.isW1 hn x v]
    simp only [deformationTensor_canon0Coeff_apply, headDeform, map_add, map_sub, map_smul,
      map_neg, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, S.J_apply_J,
      S.metric_J_apply, S.metric_leeVector_apply, S.metric.apply_comm x v w,
      S.metric.apply_comm x u w, S.metric_J_comm x v w, S.metric_J_comm x u w]
    field_simp [hn0]; ring
  rw [complexCurvTensor4_eq_add_deformation, complexCurvTensor4_eq_add_deformation,
    hsplit u v, hsplit v u, head_quad_symm S c x u v w]
  linarith [pure58_head_quad_symm S c x u v w z]

/-- **Formulas `(3.13)` and `(3.14)` (`main.tex:512-542`)**: expression of `R'` in terms of `R⁰`,
`A₁`, `A₂`, `π₁ - π₂`, and `π₃` on a conformal Kähler Norden manifold with `S.halfDim ≥ 1`. -/
theorem complexCurvTensor4_eq_canon_add (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M)
    (u v w z : TangentSpace I x) : complexCurvTensor4 S c x u v w z =
      canonCurvTensor4 S x u v w z +
        S.metric x v w * curvatureA1 S c x u z - S.metric x u w * curvatureA1 S c x v z +
        S.metric x u z * curvatureA2 S c x v w - S.metric x v z * curvatureA2 S c x u w -
        S.metric x v (S.J x w) * curvatureA1 S c x u (S.J x z) +
        S.metric x u (S.J x w) * curvatureA1 S c x v (S.J x z) -
        S.metric x u (S.J x z) * curvatureA2 S c x v (S.J x w) +
        S.metric x v (S.J x z) * curvatureA2 S c x u (S.J x w) +
        (((c.lam5 * c.lam7 - c.lam6 * c.lam8) / (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x
          (S.leeVector x) + ((c.lam7 - c.lam5 + 2 * (c.lam5 * c.lam8 + c.lam6 * c.lam7)) /
          (2 * (S.halfDim : ℝ) ^ 2)) * S.leeFormTheta x (S.J x (S.leeVector x))) *
          (pi1 (S.metric x).toBilinForm - pi2 (S.toAlmostComplex.almostComplexStructureAt x)
            (S.metric x).toBilinForm) u v w z - (((c.lam5 * c.lam8 + c.lam6 * c.lam7) /
          (S.halfDim : ℝ) ^ 2) * S.leeFormTheta x (S.leeVector x) - ((c.lam6 - c.lam8 + 2 *
          (c.lam5 * c.lam7 - c.lam6 * c.lam8)) / (2 * (S.halfDim : ℝ) ^ 2)) * S.leeFormTheta x
          (S.J x (S.leeVector x))) * pi3 (S.toAlmostComplex.almostComplexStructureAt x)
          (S.metric x).toBilinForm u v w z := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hqt := deformationTensor_tail_eq_canon_add_pure58 S c x
  have hsplit (a b : TangentSpace I x) : S.metric x (deformationTensor S (tailCoeff c) x a
      (deformationTensor S (tailCoeff c) x b w)) z - S.metric x (deformationTensor S canon0Coeff
      x a (deformationTensor S canon0Coeff x b w)) z =
      S.metric x (deformationTensor S canon0Coeff x a (pure58Deform S c x b w)) z +
      S.metric x (pure58Deform S c x a (deformationTensor S canon0Coeff x b w)) z +
      S.metric x (pure58Deform S c x a (pure58Deform S c x b w)) z := by
    rw [hqt b w, map_add, map_add, hqt a, hqt a]; simp only [map_add, add_apply]; ring
  have hdiff : complexCurvTensor4 S c x u v w z - canonCurvTensor4 S x u v w z =
      ((covDerivDeformationLower S (tailCoeff c) x u v w z - covDerivDeformationLower S
        canon0Coeff x u v w z) - (covDerivDeformationLower S (tailCoeff c) x v u w z -
        covDerivDeformationLower S canon0Coeff x v u w z) + (S.metric x (deformationTensor S
        canon0Coeff x u (pure58Deform S c x v w)) z + S.metric x (pure58Deform S c x u
        (deformationTensor S canon0Coeff x v w)) z - (S.metric x (deformationTensor S canon0Coeff
        x v (pure58Deform S c x u w)) z + S.metric x (pure58Deform S c x v (deformationTensor S
        canon0Coeff x u w)) z))) + (S.metric x (pure58Deform S c x u (pure58Deform S c x v w)) z
        - S.metric x (pure58Deform S c x v (pure58Deform S c x u w)) z) := by
    rw [complexCurvTensor4_eq_tail S hCK hn c x u v w z, complexCurvTensor4_eq_add_deformation,
      canonCurvTensor4_def, complexCurvTensor4_eq_add_deformation]
    linear_combination (hsplit u v) - (hsplit v u)
  rw [eq_add_of_sub_eq' hdiff, pure58_lin_curv_eq S hCK.isW1 hn c x u v w z,
    pure58_quad_curv_eq S hn c x u v w z]
  simp only [curvBilinPair, quadA1, quadA2, linA1, linA2, curvatureA1_apply, curvatureA2_apply,
    curvatureS3_apply]; field_simp [hn0]; ring

/-! ### 5. Theorem 3.4 (Eqs. `(3.15)`–`(3.16)`), Span Criterion & Repaired Converse -/

/-- **Formula `(3.15)` (`main.tex:558-568`)**: on a conformal Kähler Norden manifold with
`S.halfDim ≥ 1`, when `λ₇ = -λ₅` and `λ₈ = -λ₆`, the curvature tensor `R'` decomposes into
`R⁰` plus `ψ₁ - ψ₂` terms of `S₁, S₂, S₃` and `π₁ - π₂`, `π₃`. -/
theorem complexCurvTensor4_eq_sixParam (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 1 ≤ S.halfDim) {c : ComplexCoeff}
    (h75 : c.lam7 = -c.lam5) (h86 : c.lam8 = -c.lam6) (x : M) : complexCurvTensor4 S c x =
      canonCurvTensor4 S x + (c.lam7 / (S.halfDim : ℝ)) • (psi1 (S.metric x).toBilinForm
        (curvatureS1 S c x) - psi2 (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (curvatureS1 S c x)) + (c.lam8 / (S.halfDim : ℝ)) •
        (psi1 (S.metric x).toBilinForm (curvatureS2 S c x) - psi2
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm
        (curvatureS2 S c x)) + (c.lam7 * (4 * c.lam8 - 1) / (2 * (S.halfDim : ℝ) ^ 2)) •
        (psi1 (S.metric x).toBilinForm (curvatureS3 S x) - psi2
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm
        (curvatureS3 S x)) + (c.lam7 * (1 - 2 * c.lam8) * S.leeFormTheta x
        (S.J x (S.leeVector x)) / (S.halfDim : ℝ) ^ 2) • (pi1 (S.metric x).toBilinForm -
        pi2 (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm) +
        (2 * c.lam7 * c.lam8 * S.leeFormTheta x (S.leeVector x) / (S.halfDim : ℝ) ^ 2) •
        pi3 (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  ext u v w z; rw [complexCurvTensor4_eq_canon_add S hCK hn c x u v w z]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    psi1_apply, psi2_apply, pi1_def, pi2_def, pi3_def, ContinuousLinearMap.toBilinForm_apply,
    associatedNordenMetric_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ← S.J_apply, curvatureA1_apply, curvatureA2_apply, curvatureS1_apply, curvatureS2_apply,
    curvatureS3_apply, S.J_apply_J, map_neg, h75, h86]; field_simp [hn0]; ring

/-- **Theorem 3.4 ("if" direction, `main.tex:549-554`)**: when `λ₇ = -λ₅` and `λ₈ = -λ₆`
on a conformal Kähler Norden manifold with `S.halfDim ≥ 1`, `R'` is Kähler curvature-like. -/
theorem isKahlerCurvatureLikeTensor_complexCurvTensor4_of_sixParam
    (S : AlmostComplexNordenStructure I M) (hCK : S.IsConformalKahlerNorden)
    (hn : 1 ≤ S.halfDim) {c : ComplexCoeff} (h75 : c.lam7 = -c.lam5)
    (h86 : c.lam8 = -c.lam6) (x : M) :
    IsKahlerCurvatureLikeTensor (S.toAlmostComplex.almostComplexStructureAt x)
      (complexCurvTensor4 S c x) := by
  rw [complexCurvTensor4_eq_sixParam S hCK hn h75 h86 x]; have hg := S.isNordenMetric x
  have h0 := isKahlerCurvatureLikeTensor_canonCurvTensor4 S hCK.isW1 hCK.isClosed_thetaStar hn x
  exact ((((h0.add ((isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg (curvatureS1_isSymm S hCK c x)
    (curvatureS1_isHybrid S hCK c x)).smul _)).add ((isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg
    (curvatureS2_isSymm S hCK c x) (curvatureS2_isHybrid S hCK c x)).smul _)).add
    ((isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg (curvatureS3_isSymm S x)
    (curvatureS3_isHybrid S x)).smul _)).add ((isKahlerCurvatureLikeTensor_pi1_sub_pi2 hg).smul
    _)).add ((isKahlerCurvatureLikeTensor_pi3 hg).smul _)

/-- **Sharp characterization of Theorem 3.4**: on a conformal Kähler Norden manifold with
`S.halfDim ≥ 1`, `R'` is Kähler curvature-like at `x` iff `A₁ - A₂ ∈ span{g, g̃}` at `x`. -/
theorem isKahlerCurvatureLikeTensor_complexCurvTensor4_iff_span
    (S : AlmostComplexNordenStructure I M) (hCK : S.IsConformalKahlerNorden)
    (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M) :
    IsKahlerCurvatureLikeTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (complexCurvTensor4 S c x) ↔ ∃ a b : ℝ, curvatureA1 S c x - curvatureA2 S c x =
      a • (S.metric x).toBilinForm + b • associatedNordenMetric
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm := by
  let Jx := S.toAlmostComplex.almostComplexStructureAt x
  let gx := (S.metric x).toBilinForm; let B := curvatureA1 S c x - curvatureA2 S c x
  let α : ℝ := ((c.lam5 * c.lam7 - c.lam6 * c.lam8) / (S.halfDim : ℝ) ^ 2) *
      S.leeFormTheta x (S.leeVector x) + ((c.lam7 - c.lam5 + 2 * (c.lam5 * c.lam8 +
      c.lam6 * c.lam7)) / (2 * (S.halfDim : ℝ) ^ 2)) * S.leeFormTheta x (S.J x (S.leeVector x))
  let β : ℝ := ((c.lam5 * c.lam8 + c.lam6 * c.lam7) / (S.halfDim : ℝ) ^ 2) *
      S.leeFormTheta x (S.leeVector x) - ((c.lam6 - c.lam8 + 2 * (c.lam5 * c.lam7 -
      c.lam6 * c.lam8)) / (2 * (S.halfDim : ℝ) ^ 2)) * S.leeFormTheta x (S.J x (S.leeVector x))
  let K := canonCurvTensor4 S x + (psi1 gx (curvatureA2 S c x) - psi2 Jx gx (curvatureA2 S c x)) +
    α • (pi1 gx - pi2 Jx gx) - β • pi3 Jx gx
  have hdec : complexCurvTensor4 S c x = K + bilinN Jx gx B := by
    ext u v w z; rw [complexCurvTensor4_eq_canon_add S hCK hn c x u v w z]
    simp only [K, bilinN_apply, B, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, psi1_apply, psi2_apply, ContinuousLinearMap.toBilinForm_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply, Jx, gx, α, β]
    ring
  have hg := S.isNordenMetric x
  have hK : IsKahlerCurvatureLikeTensor Jx K := ((((isKahlerCurvatureLikeTensor_canonCurvTensor4 S
    hCK.isW1 hCK.isClosed_thetaStar hn x).add (isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg
    (curvatureA2_isSymm S hCK c x) (curvatureA2_isHybrid S hCK c x))).add
    ((isKahlerCurvatureLikeTensor_pi1_sub_pi2 hg).smul _)).sub
    ((isKahlerCurvatureLikeTensor_pi3 hg).smul _))
  constructor
  · intro hR; have hNB := hR.sub hK
    rw [show complexCurvTensor4 S c x - K = bilinN Jx gx B by rw [hdec]; abel] at hNB
    have : Nonempty M := ⟨x⟩; have : Nontrivial (TangentSpace I x) :=
      Module.nontrivial_of_finrank_pos
        (by change 0 < Module.finrank ℝ E; rw [← S.two_mul_halfDim]; omega)
    exact eq_add_smul_metric_of_bilinN hg
      ((curvatureA1_isSymm S hCK c x).sub (curvatureA2_isSymm S hCK c x))
      ((curvatureA1_isHybrid S hCK c x).sub (curvatureA2_isHybrid S hCK c x))
      fun u v w z ↦ by have := hNB.isCurvatureLikeTensor.antisymm_right u v w z; linarith
  · rintro ⟨a, b, hab⟩
    have hNB_eq : bilinN Jx gx B = a • (pi1 gx - pi2 Jx gx) - b • pi3 Jx gx := by
      ext u v w z; rw [show B = a • gx + b • associatedNordenMetric Jx gx from hab]
      simp only [bilinN_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, pi1_def, pi2_def, pi3_def, psi1_apply, psi2_apply,
        associatedNordenMetric_apply, Jx.apply_apply, map_neg, gx]; ring
    rw [hdec, hNB_eq]; exact hK.add (((isKahlerCurvatureLikeTensor_pi1_sub_pi2 hg).smul _).sub
      ((isKahlerCurvatureLikeTensor_pi3 hg).smul _))

/-- **Repaired Theorem 3.4 ("only if" direction, `main.tex:549-554`)**: in dimension
`2n ≥ 4`, if `{∇θ, ∇θ ∘ J, θ⊗θ - θ*⊗θ*, S₃}` are linearly independent modulo `span{g, g̃}`
at some point `x : M` and `R'` is Kähler curvature-like everywhere, then `λ₇ = -λ₅`, `λ₈ = -λ₆`.
-/
theorem sixParam_of_isKahlerCurvatureLikeTensor (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 2 ≤ S.halfDim)
    (hli : ∃ x : M, LinearIndependent ℝ (fun i : Fin 4 ↦ Submodule.Quotient.mk
      (p := Submodule.span ℝ
        {(S.metric x).toBilinForm,
          associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
            (S.metric x).toBilinForm})
      (![(S.covDerivTheta x).toBilinForm, (S.covDerivTheta x).toBilinForm.compRight (S.J x),
        (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
          (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x), curvatureS3 S x] i)))
    {c : ComplexCoeff} (hR : ∀ x : M, IsKahlerCurvatureLikeTensor
      (S.toAlmostComplex.almostComplexStructureAt x) (complexCurvTensor4 S c x)) :
    c.lam7 = -c.lam5 ∧ c.lam8 = -c.lam6 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
  obtain ⟨x, hxli⟩ := hli; obtain ⟨a, b, hab⟩ :=
    (isKahlerCurvatureLikeTensor_complexCurvTensor4_iff_span S hCK hn1 c x).mp (hR x)
  let T : Fin 4 → LinearMap.BilinForm ℝ (TangentSpace I x) :=
    ![(S.covDerivTheta x).toBilinForm, (S.covDerivTheta x).toBilinForm.compRight (S.J x),
      (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
        (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x), curvatureS3 S x]
  let n : ℝ := S.halfDim
  let w : Fin 4 → ℝ := ![(c.lam7 + c.lam5) / n, (c.lam8 + c.lam6) / n,
    (c.lam7 ^ 2 - c.lam5 ^ 2) / n ^ 2 +
      (c.lam8 * (1 - 2 * c.lam8) + c.lam6 * (1 + 2 * c.lam6)) / (2 * n ^ 2),
    c.lam7 * (4 * c.lam8 - 1) / (2 * n ^ 2) - c.lam5 * (4 * c.lam6 + 1) / (2 * n ^ 2)]
  have hsum : curvatureA1 S c x - curvatureA2 S c x = ∑ i : Fin 4, w i • T i := by
    rw [Fin.sum_univ_four, curvatureA1_def, curvatureA2_def]
    simp only [T, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, n]; ext u v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  let P := Submodule.span ℝ {(S.metric x).toBilinForm,
    associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
      (S.metric x).toBilinForm}
  have hmk : ∑ i : Fin 4, w i • Submodule.Quotient.mk (p := P) (T i) = 0 := by
    change ∑ i : Fin 4, w i • P.mkQ (T i) = 0; simp_rw [← map_smul]
    rw [← map_sum, ← LinearMap.mem_ker, Submodule.ker_mkQ, ← hsum, hab]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _
      _))) (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _))))
  have hw := Fintype.linearIndependent_iff.mp hxli w hmk
  exact ⟨by linarith [(div_eq_zero_iff.mp (hw 0)).resolve_right hn0],
    by linarith [(div_eq_zero_iff.mp (hw 1)).resolve_right hn0]⟩

/-! ### 6. Corollary 3.1, Remark (`main.tex:594`), Corollary 3.2 & Theorem 3.5 -/

/-- **Corollary 3.1 ("if" direction, `main.tex:587-592`)**: if `λ₅ = λ₆ = λ₇ = λ₈ = 0` on
a conformal Kähler Norden manifold with `S.halfDim ≥ 1`, then `R' = R⁰`. -/
theorem complexCurvTensor4_eq_canon_of_zero (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 1 ≤ S.halfDim) {c : ComplexCoeff}
    (h5 : c.lam5 = 0) (h6 : c.lam6 = 0) (h7 : c.lam7 = 0) (h8 : c.lam8 = 0) :
    complexCurvTensor4 S c = canonCurvTensor4 S := by
  ext x u v w z; rw [complexCurvTensor4_eq_canon_add S hCK hn c x u v w z]; simp [h5, h6, h7, h8]

/-- **Repaired Corollary 3.1 ("only if" direction, `main.tex:587-592`)**: in dimension
`2n ≥ 6`, if `{∇θ, ∇θ ∘ J, θ⊗θ - θ*⊗θ*, S₃, g, g̃}` are linearly independent at some point
`x : M` and `R' = R⁰`, then `λ₅ = λ₆ = λ₇ = λ₈ = 0`. -/
theorem zero_params_of_complexCurvTensor4_eq_canon (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 3 ≤ S.halfDim)
    (hli : ∃ x : M, LinearIndependent ℝ (![(S.covDerivTheta x).toBilinForm,
      (S.covDerivTheta x).toBilinForm.compRight (S.J x),
      (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
        (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x), curvatureS3 S x,
      (S.metric x).toBilinForm, associatedNordenMetric
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm]))
    {c : ComplexCoeff} (heq : complexCurvTensor4 S c = canonCurvTensor4 S) :
    c.lam5 = 0 ∧ c.lam6 = 0 ∧ c.lam7 = 0 ∧ c.lam8 = 0 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
  obtain ⟨x, hxli⟩ := hli
  let T6 : Fin 6 → LinearMap.BilinForm ℝ (TangentSpace I x) :=
    ![(S.covDerivTheta x).toBilinForm, (S.covDerivTheta x).toBilinForm.compRight (S.J x),
      (S.leeFormTheta x).smulRight (S.leeFormTheta x) -
        (S.leeFormThetaStar x).smulRight (S.leeFormThetaStar x), curvatureS3 S x,
      (S.metric x).toBilinForm, associatedNordenMetric
        (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm]
  have hli4 : LinearIndependent ℝ (fun i : Fin 4 ↦ Submodule.Quotient.mk
      (p := Submodule.span ℝ {T6 4, T6 5}) (![T6 0, T6 1, T6 2, T6 3] i)) := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    have hw' : (Submodule.span ℝ {T6 4, T6 5}).mkQ
        (∑ i : Fin 4, w i • ![T6 0, T6 1, T6 2, T6 3] i) = 0 := by
      simpa only [map_sum, map_smul, Submodule.mkQ_apply] using hw
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_span_pair] at hw'
    obtain ⟨a, b, hab⟩ := hw'
    let w6 : Fin 6 → ℝ := fun | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => -a | 5 => -b
    have hzero6 := Fintype.linearIndependent_iff.mp hxli w6 (by
      rw [Fin.sum_univ_six]; rw [Fin.sum_univ_four] at hab; dsimp only [w6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hab; rw [← hab]; module)
    intro i; fin_cases i; exacts [hzero6 0, hzero6 1, hzero6 2, hzero6 3]
  obtain ⟨h75, h86⟩ := sixParam_of_isKahlerCurvatureLikeTensor S hCK (by omega) ⟨x, hli4⟩
    (fun y ↦ by
      rw [congrFun heq y]; exact isKahlerCurvatureLikeTensor_canonCurvTensor4 S
        hCK.isW1 hCK.isClosed_thetaStar hn1 y)
  let Jx := S.toAlmostComplex.almostComplexStructureAt x
  let gx := (S.metric x).toBilinForm; let gtx := associatedNordenMetric Jx gx
  let α : ℝ := c.lam7 * (1 - 2 * c.lam8) * S.leeFormTheta x (S.J x (S.leeVector x)) /
    (S.halfDim : ℝ) ^ 2
  let β : ℝ := 2 * c.lam7 * c.lam8 * S.leeFormTheta x (S.leeVector x) / (S.halfDim : ℝ) ^ 2
  let Stot : LinearMap.BilinForm ℝ (TangentSpace I x) := (c.lam7 / (S.halfDim : ℝ)) •
      curvatureS1 S c x + (c.lam8 / (S.halfDim : ℝ)) • curvatureS2 S c x + (c.lam7 *
      (4 * c.lam8 - 1) / (2 * (S.halfDim : ℝ) ^ 2)) • curvatureS3 S x + (α / 2) • gx -
      (β / 2) • gtx
  have hStot_sym : Stot.IsSymm := ((((((curvatureS1_isSymm S hCK c x).smul _).add
    ((curvatureS2_isSymm S hCK c x).smul _)).add ((curvatureS3_isSymm S x).smul _)).add
    ((S.metric.symm x).smul _)).sub ((S.isNordenMetric x).isSymm_associatedNordenMetric.smul _))
  have hStot_hyb : IsHybridBilin Jx Stot := (((((curvatureS1_isHybrid S hCK c x).smul _).add
    ((curvatureS2_isHybrid S hCK c x).smul _)).add ((curvatureS3_isHybrid S x).smul _)).add
    ((S.isNordenMetric x).isHybridBilin.smul _)).sub
    ((S.isNordenMetric x).isHybridBilin_associatedNordenMetric.smul _)
  have hpsi : psi1 gx Stot - psi2 Jx gx Stot = 0 := by
    have h6 := complexCurvTensor4_eq_sixParam S hCK hn1 h75 h86 x; rw [congrFun heq x] at h6
    have hpi12 : pi1 gx - pi2 Jx gx = (1 / 2 : ℝ) • (psi1 gx gx - psi2 Jx gx gx) := by
      ext u v w z; simp [pi1_def, pi2_def]; ring
    have hpi3 : pi3 Jx gx = (-1 / 2 : ℝ) • (psi1 gx gtx - psi2 Jx gx gtx) := by
      rw [psi1_sub_psi2_associated Jx gx, smul_smul]
      norm_num
    dsimp only [Jx, gx, gtx, α, β] at hpi12 hpi3; rw [hpi12, hpi3, smul_smul, smul_smul] at h6
    ext u v w z; have hv := congrArg (fun T ↦ T u v w z) h6
    simp only [Stot, Jx, gx, gtx, α, β, psi1_add_right, psi1_sub_right, psi1_smul_right,
      psi2_add_right, psi2_sub_right, psi2_smul_right, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hv ⊢; linarith
  have : Nonempty M := ⟨x⟩; have hStot0 := (psi1_sub_psi2_eq_zero_iff_of_six_le_finrank
    (S.isNordenMetric x) (by change 6 ≤ Module.finrank ℝ E; rw [← S.two_mul_halfDim]; omega)
    hStot_sym hStot_hyb).mp hpsi
  let n : ℝ := S.halfDim
  let w6 : Fin 6 → ℝ := fun
    | 0 => c.lam7 / n | 1 => c.lam8 / n
    | 2 => c.lam7 ^ 2 / n ^ 2 + c.lam8 * (1 - 2 * c.lam8) / (2 * n ^ 2)
    | 3 => c.lam7 * (4 * c.lam8 - 1) / (2 * n ^ 2)
    | 4 => (-(c.lam7 ^ 2) + c.lam8 ^ 2) * S.leeFormTheta x (S.leeVector x) / (2 * n ^ 2) + α / 2
    | 5 => (c.lam7 ^ 2 + c.lam8 * (1 - c.lam8)) * S.leeFormTheta x (S.J x (S.leeVector x)) /
      (2 * n ^ 2) - β / 2
  have h45 : T6 4 = gx ∧ T6 5 = gtx := ⟨rfl, rfl⟩
  have hw6 := Fintype.linearIndependent_iff.mp hxli w6 (show ∑ i : Fin 6, w6 i • T6 i = 0 from by
    rw [← hStot0, Fin.sum_univ_six, h45.1, h45.2]; dsimp only [T6, w6, Stot, Jx, gx, gtx, n]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, curvatureS1_def,
      curvatureS2_def]; ext u v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
  have hlam7 : c.lam7 = 0 := div_eq_zero_iff.mp (hw6 0) |>.resolve_right hn0
  have hlam8 : c.lam8 = 0 := div_eq_zero_iff.mp (hw6 1) |>.resolve_right hn0
  exact ⟨by linarith, by linarith, hlam7, hlam8⟩

/-- **Remark (`main.tex:594-598`)**: for `λ₁ = λ₂ = λ₅ = λ₆ = λ₇ = λ₈ = 0`, the two-parameter
family `(0, 0, λ₃, λ₄, 0, 0, 0, 0)` has `R' = R⁰` on any `𝒲₁`-manifold with closed `θ*` and
`S.halfDim ≥ 1` (without assuming `dθ = 0`). -/
theorem twoParamZeroCurv_eq_canon (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hθs : S.leeFormThetaStarForm.IsClosed) (hn : 1 ≤ S.halfDim)
    (lam3 lam4 : ℝ) :
    complexCurvTensor4 S (ComplexCoeff.mk 0 0 lam3 lam4 0 0 0 0) = canonCurvTensor4 S := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  ext x u v w z; let c : ComplexCoeff := ComplexCoeff.mk 0 0 lam3 lam4 0 0 0 0
  have hQ (a b : TangentSpace I x) : deformationTensor S c x a b =
      deformationTensor S canon0Coeff x a b + headDeform S c x a b := by
    rw [deformationTensor_eq_tail_add_head S c x a b,
      show tailCoeff c = canon0Coeff by ext <;> simp [tailCoeff, c, canon0Coeff_def]]
  have hsplit (a b : TangentSpace I x) : S.metric x (deformationTensor S c x a
      (deformationTensor S c x b w)) z = S.metric x (deformationTensor S canon0Coeff x a
      (deformationTensor S canon0Coeff x b w)) z + S.metric x (deformationTensor S canon0Coeff x a
      (headDeform S c x b w)) z + S.metric x (headDeform S c x a (deformationTensor S canon0Coeff
      x b w)) z + S.metric x (headDeform S c x a (headDeform S c x b w)) z := by
    rw [hQ b w, map_add, map_add, hQ a, hQ a]; simp only [map_add, add_apply]; ring
  have hcd (a b : TangentSpace I x) : covDerivDeformationLower S c x a b w z =
      covDerivDeformationLower S canon0Coeff x a b w z + (1 / (S.halfDim : ℝ)) *
      (lam3 * S.covDerivThetaStar x a b * S.metric x w z + lam4 * (S.covDerivThetaStar x a b *
        S.metric x w (S.J x z) + S.leeFormTheta x (S.J x b) * S.tensorF x a z w)) := by
    apply eq_add_of_sub_eq'; change covDerivDeformationLowerRaw S c x a b w z -
      covDerivDeformationLowerRaw S canon0Coeff x a b w z = _
    simp only [covDerivDeformationLowerRaw, c, canon0Coeff_def, naturalCoeff_lam1,
      naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4, naturalCoeff_lam5,
      naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8]; ring
  rw [complexCurvTensor4_eq_add_deformation, canonCurvTensor4_def,
    complexCurvTensor4_eq_add_deformation, hsplit u v, hsplit v u, hcd u v, hcd v u,
    covDerivThetaStar_symm S hθs x u v, tensorF_eq_of_isW1 S hW1 hn x u,
    tensorF_eq_of_isW1 S hW1 hn x v, head_quad_symm S c x u v w]
  simp only [deformationTensor_canon0Coeff_apply, headDeform, c, map_add, map_sub, map_smul,
    map_neg, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, S.J_apply_J,
    S.metric_J_apply, S.metric_leeVector_apply, S.metric.apply_comm x v w,
    S.metric.apply_comm x u w, S.metric_J_comm x v w, S.metric_J_comm x u w]
  field_simp [hn0]; ring

/-- **Corollary 3.2 (`main.tex:601-606`)**: on a conformal Kähler Norden manifold with `2n ≥ 4`, if
`λ₅ = λ₆ = λ₇ = λ₈ = 0`, then `W(R') = W(R)`. -/
theorem weylTensor_complexCurvTensor4_eq (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 2 ≤ S.halfDim) {c : ComplexCoeff}
    (h5 : c.lam5 = 0) (h6 : c.lam6 = 0) (h7 : c.lam7 = 0) (h8 : c.lam8 = 0) (x : M) :
    weylTensor (S.metric x).toBilinForm (S.metric.nondegenerate x)
        (complexCurvTensor4 S c x) = S.weylTensor4 x := by
  rw [congrFun (complexCurvTensor4_eq_canon_of_zero S hCK (by omega) h5 h6 h7 h8) x]
  exact weylTensor_canonCurvTensor4 S hCK.isW1 hn x

/-- **Theorem 3.5 (eq. `(3.17)`, `main.tex:619-627`)**: on a conformal Kähler Norden manifold
with `2n ≥ 6`, the Bochner curvature tensor is invariant under `∇⁰ → ∇'` whenever `λ₇ = -λ₅`
and `λ₈ = -λ₆`, i.e., `B(R') = B(R⁰)`. -/
theorem bochnerTensor_complexCurvTensor4_eq (S : AlmostComplexNordenStructure I M)
    (hCK : S.IsConformalKahlerNorden) (hn : 3 ≤ S.halfDim) {c : ComplexCoeff}
    (h75 : c.lam7 = -c.lam5) (h86 : c.lam8 = -c.lam6) (x : M) :
    bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (complexCurvTensor4 S c x) =
      bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (canonCurvTensor4 S x) := by
  have : Nonempty M := ⟨x⟩; have hdim6 : 6 ≤ Module.finrank ℝ (TangentSpace I x) := by
    change 6 ≤ Module.finrank ℝ E; rw [← S.two_mul_halfDim]; omega
  have hg := S.isNordenMetric x; rw [complexCurvTensor4_eq_sixParam S hCK (by omega) h75 h86 x]
  simp only [bochnerTensor_add, bochnerTensor_smul, bochnerTensor_psi1_sub_psi2_eq_zero hg hdim6
    (curvatureS1_isSymm S hCK c x) (curvatureS1_isHybrid S hCK c x),
    bochnerTensor_psi1_sub_psi2_eq_zero hg hdim6 (curvatureS2_isSymm S hCK c x)
    (curvatureS2_isHybrid S hCK c x), bochnerTensor_psi1_sub_psi2_eq_zero hg hdim6
    (curvatureS3_isSymm S x) (curvatureS3_isHybrid S x),
    bochnerTensor_pi1_sub_pi2_eq_zero hg hdim6, bochnerTensor_pi3_eq_zero hg hdim6,
    smul_zero, add_zero]

end CurvatureResults
end CurvatureSection3
end Papers.arxiv_1104_5337
