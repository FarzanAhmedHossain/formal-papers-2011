module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Curvature
public import Papers.arxiv_1104_5337.LieGroup

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curvature and Flatness on the 4D Lie Group Model `(G, J, g)` (`arXiv:1104.5337v1` §5)

Formalizes the curvature and flatness results from Section 5 of Marta Teofilova, *"Complex
connections on conformal Kähler manifolds with Norden metric"* (`arXiv:1104.5337v1`) on the
connected four-dimensional Lie group `(Semidirect4 lam mu, lieNorden lam mu)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden
  Set TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

/-! ### 1. Flatness of the Canonical Connection `∇⁰` (`R⁰ = 0`) -/

section CanonicalFlatness

private def lieToProd (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun p := p
  invFun q := q
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem lieToProd_lieCanon0Alg (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieToProd lam mu (lieCanon0Alg lam mu a b) =
      ((mu * (lieToProd lam mu a).1.re + lam * (lieToProd lam mu a).1.im) •
          (Complex.I * (lieToProd lam mu b).1),
        (mu * (lieToProd lam mu a).1.re + lam * (lieToProd lam mu a).1.im) •
          (Complex.I * (lieToProd lam mu b).2)) := by
  rw [lieCanon0Alg_apply]; rfl

private theorem lieToProd_bracket (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieToProd lam mu ⁅a, b⁆ =
      (0, Semidirect4.alpha lam mu *
        ((lieToProd lam mu a).1 * (lieToProd lam mu b).2 -
          (lieToProd lam mu a).2 * (lieToProd lam mu b).1)) := by
  rw [bracket_semidirect4]; rfl

/-- Bilinear `LinearMap` packaging `lieCanon0Alg lam mu` for the algebraic curvature formula. -/
def lieCanon0AlgLinear (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →ₗ[ℝ]
        GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
  LinearMap.mk₂ ℝ (lieCanon0Alg lam mu)
    (fun _ _ _ ↦ by
      apply (lieToProd lam mu).injective
      simp only [map_add, lieToProd_lieCanon0Alg, Prod.fst_add, Complex.add_re, Complex.add_im]
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
    (fun _ _ _ ↦ by
      apply (lieToProd lam mu).injective
      simp only [map_smul, lieToProd_lieCanon0Alg, Prod.smul_fst, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
    (fun _ _ _ ↦ by
      apply (lieToProd lam mu).injective
      simp only [map_add, lieToProd_lieCanon0Alg, Prod.fst_add, Prod.snd_add]
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
    (fun _ _ _ ↦ by
      apply (lieToProd lam mu).injective
      simp only [map_smul, lieToProd_lieCanon0Alg, Prod.smul_fst, Prod.smul_snd]
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)

theorem lieCanon0AlgLinear_def (lam mu : ℝ) :
    lieCanon0AlgLinear lam mu =
      LinearMap.mk₂ ℝ (lieCanon0Alg lam mu)
        (fun _ _ _ ↦ by
          apply (lieToProd lam mu).injective
          simp only [map_add, lieToProd_lieCanon0Alg, Prod.fst_add, Complex.add_re, Complex.add_im]
          apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
        (fun _ _ _ ↦ by
          apply (lieToProd lam mu).injective
          simp only [map_smul, lieToProd_lieCanon0Alg, Prod.smul_fst, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
        (fun _ _ _ ↦ by
          apply (lieToProd lam mu).injective
          simp only [map_add, lieToProd_lieCanon0Alg, Prod.fst_add, Prod.snd_add]
          apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring)
        (fun _ _ _ ↦ by
          apply (lieToProd lam mu).injective
          simp only [map_smul, lieToProd_lieCanon0Alg, Prod.smul_fst, Prod.smul_snd]
          apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring) := by
  rfl

@[simp, grind =] theorem lieCanon0AlgLinear_apply (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieCanon0AlgLinear lam mu a b = lieCanon0Alg lam mu a b := by
  rfl

/-- The algebraic curvature endomorphism of `∇⁰` on `(Semidirect4 lam mu, lieNorden lam mu)`
vanishes identically. -/
theorem algCurvEndo_lieCanon0AlgLinear_eq_zero (lam mu : ℝ)
    (a b c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    algCurvEndo (lieCanon0AlgLinear lam mu) a b c = 0 := by
  apply (lieToProd lam mu).injective
  rw [algCurvEndo_apply, map_zero, map_sub, map_sub, lieCanon0AlgLinear_apply,
    lieCanon0AlgLinear_apply, lieCanon0AlgLinear_apply, lieCanon0AlgLinear_apply,
    lieCanon0AlgLinear_apply, Prod.ext_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [lieToProd_lieCanon0Alg, lieToProd_bracket, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, Complex.sub_re, Complex.sub_im, Complex.zero_re,
    Complex.zero_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- The curvature tensor `R⁰` of `canonConnection0 (lieNorden lam mu)` vanishes identically
(`R⁰ = 0`, `main.tex:834`). -/
theorem canonCurvTensor4_lieNorden_eq_zero (lam mu : ℝ) (p : Semidirect4 lam mu) :
    canonCurvTensor4 (lieNorden lam mu) p = 0 := by
  have : LieGroup 𝓘(ℝ, ℂ × ℂ) 1 (Semidirect4 lam mu) := LieGroup.of_le (n := ∞) (by simp)
  ext u v w z
  let a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (p⁻¹ * ·) p u
  let b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (p⁻¹ * ·) p v
  let c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (p⁻¹ * ·) p w
  have ha : mulInvariantVectorField a p = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hb : mulInvariantVectorField b p = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  have hc : mulInvariantVectorField c p = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  rw [canonCurvTensor4_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, ← ha, ← hb, ← hc,
    curvatureTensor_mulInvariantVectorField (lieCanon0AlgLinear lam mu)
      (fun x y q ↦ by
        rw [lieCanon0AlgLinear_apply]
        exact lieNorden_canonConnection0_mulInvariantVectorField lam mu x y q) a b c p]
  have halg : lieCanon0AlgLinear lam mu a (lieCanon0AlgLinear lam mu b c) -
      lieCanon0AlgLinear lam mu b (lieCanon0AlgLinear lam mu a c) -
      lieCanon0AlgLinear lam mu ⁅a, b⁆ c =
      algCurvEndo (lieCanon0AlgLinear lam mu) b c a :=
    (algCurvEndo_apply (lieCanon0AlgLinear lam mu) b c a).symm
  rw [halg, algCurvEndo_lieCanon0AlgLinear_eq_zero, mulInvariantVectorField_zero, Pi.zero_apply,
    map_zero, zero_apply]

end CanonicalFlatness

/-! ### 2. Riemann Tensor Formula `(5.10)`: `R = (1 / 4) ψ₁(A)` (`main.tex:835-839`) -/

section RiemannFormula

/-- The `(0, 2)`-tensor `A(x, y) = (∇_x θ)(J y) + (1 / 4) θ(x) θ(y)` (`main.tex:837-838`) on
`(Semidirect4 lam mu, lieNorden lam mu)`. -/
def lieTensorA (lam mu : ℝ) (p : Semidirect4 lam mu) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ (lieNorden lam mu).covDerivTheta p x ((lieNorden lam mu).J p y) +
      (1 / 4 : ℝ) * (lieNorden lam mu).leeFormTheta p x *
        (lieNorden lam mu).leeFormTheta p y)
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

theorem lieTensorA_def (lam mu : ℝ) (p : Semidirect4 lam mu) :
    lieTensorA lam mu p =
      LinearMap.mk₂ ℝ
        (fun x y ↦ (lieNorden lam mu).covDerivTheta p x ((lieNorden lam mu).J p y) +
          (1 / 4 : ℝ) * (lieNorden lam mu).leeFormTheta p x *
            (lieNorden lam mu).leeFormTheta p y)
        (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [map_add]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring) := by
  rfl

@[simp, grind =] theorem lieTensorA_apply (lam mu : ℝ) (p : Semidirect4 lam mu)
    (x y : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    lieTensorA lam mu p x y =
      (lieNorden lam mu).covDerivTheta p x ((lieNorden lam mu).J p y) +
        (1 / 4 : ℝ) * (lieNorden lam mu).leeFormTheta p x *
          (lieNorden lam mu).leeFormTheta p y := by
  rfl

/-- On `(Semidirect4 lam mu, lieNorden lam mu)`, `lieTensorA` coincides with `canonTensorP`. -/
theorem lieTensorA_eq_canonTensorP (lam mu : ℝ) (p : Semidirect4 lam mu) :
    lieTensorA lam mu p = canonTensorP (lieNorden lam mu) p := by
  ext x y
  rw [lieTensorA_apply, canonTensorP_apply, lieNorden_halfDim,
    lieNorden_theta_leeVector, lieNorden_theta_J_leeVector]
  norm_num
  ring

/-- **Formula `(5.10)` (`main.tex:837`)**: on `(Semidirect4 lam mu, lieNorden lam mu)`, the Riemann
`(0, 4)`-curvature tensor satisfies `R = (1 / 4) ψ₁(g, A)`. -/
theorem lieNorden_curvTensor4_eq (lam mu : ℝ) (p : Semidirect4 lam mu) :
    (lieNorden lam mu).curvTensor4 p =
      (1 / 4 : ℝ) • psi1 ((lieNorden lam mu).metric p).toBilinForm (lieTensorA lam mu p) := by
  have hcan := canonCurvTensor4_eq (lieNorden lam mu) (lieNorden_isW1 lam mu)
    (by rw [lieNorden_halfDim]; norm_num) p
  rw [canonCurvTensor4_lieNorden_eq_zero, lieNorden_halfDim, ← lieTensorA_eq_canonTensorP] at hcan
  have heq : (lieNorden lam mu).curvTensor4 p =
      (1 / (2 * ((2 : ℕ) : ℝ))) •
        psi1 ((lieNorden lam mu).metric p).toBilinForm (lieTensorA lam mu p) :=
    eq_of_sub_eq_zero hcan.symm
  rw [heq]
  congr 1
  norm_num

end RiemannFormula

/-! ### 3. Four-Dimensional Vanishing of `(ψ₁ - ψ₂)(S)` -/

section FourDimVanishing

private theorem exists_metric_self_ne_zero_norden {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : ∃ v : V, g v v ≠ 0 := by
  by_contra! hz
  have hg0 : g = 0 := by
    ext u v
    have h1 := hz (u + v)
    simp only [map_add, LinearMap.add_apply, hz u, hz v, hg.apply_comm v u,
      LinearMap.zero_apply] at h1 ⊢
    linarith
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  exact hu ((hg.nondegenerate.1 u) fun w ↦ by simp [hg0])

private theorem exists_norden_unit {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) :
    ∃ e : V, g e e = 1 ∧ g e (J e) = 0 := by
  obtain ⟨v, hv⟩ := exists_metric_self_ne_zero_norden hg
  let z : ℂ := ⟨g v v, -g v (J v)⟩
  have hz : z ≠ 0 := fun h ↦ hv (congrArg Complex.re h)
  obtain ⟨w, hw⟩ := Complex.isSquare z⁻¹
  have hwwz : w * w * z = 1 := by
    rw [← hw, inv_mul_cancel₀ hz]
  refine ⟨w.re • v + w.im • J v, ?_, ?_⟩
  · have hre : g (w.re • v + w.im • J v) (w.re • v + w.im • J v) = (w * w * z).re := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hg.apply_comm (J v) v, hg.apply_J_J v v, Complex.mul_re, Complex.mul_im, z]
      ring
    rw [hre, hwwz, Complex.one_re]
  · have him : g (w.re • v + w.im • J v) (J (w.re • v + w.im • J v)) = -(w * w * z).im := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        J.apply_apply, map_neg, hg.apply_comm (J v) v, hg.apply_J_J v v,
        Complex.mul_re, Complex.mul_im, z]
      ring
    rw [him, hwwz, Complex.one_im, neg_zero]

/-- On any four-dimensional Norden vector space, `(ψ₁ - ψ₂)(S) = 0` for every symmetric hybrid
bilinear form `S` whose `g`-trace and `g̃`-trace both vanish. -/
theorem psi1_sub_psi2_eq_zero_of_finrank_eq_four_of_trace_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g)
    (hdim : Module.finrank ℝ V = 4) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) (htr : g.metricTrace hg.nondegenerate S = 0)
    (htrs : g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) = 0) :
    psi1 g S - psi2 J g S = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by linarith)
  obtain ⟨e₁, he₁1, he₁J⟩ := exists_norden_unit hg
  let φ : V →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (g e₁ v, g (J e₁) v)
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun r v ↦ by simp [map_smul, smul_eq_mul] }
  let U : Submodule ℝ V := LinearMap.ker φ
  have hUJ : ∀ v : V, v ∈ U → J v ∈ U := by
    intro v hv
    have hv' : g e₁ v = 0 ∧ g (J e₁) v = 0 := Prod.ext_iff.mp (LinearMap.mem_ker.mp hv)
    rw [LinearMap.mem_ker]
    change (g e₁ (J v), g (J e₁) (J v)) = (0, 0)
    exact Prod.ext (by rw [← hg.apply_left, hv'.2]) (by rw [hg.apply_J_J, hv'.1, neg_zero])
  let JU : AlmostComplexStructure U :=
    { toLinearMap :=
        { toFun := fun v ↦ ⟨J v.1, hUJ v.1 v.2⟩
          map_add' := fun u v ↦ Subtype.ext (J.toLinearMap.map_add u.1 v.1)
          map_smul' := fun r v ↦ Subtype.ext (J.toLinearMap.map_smul r v.1) }
      square_neg := by
        ext v
        exact congrArg (fun x : V ↦ x) (J.apply_apply v.1) }
  let gU : LinearMap.BilinForm ℝ U := g.comp U.subtype U.subtype
  have hgU_nd : gU.Nondegenerate := by
    have hleft : ∀ u : U, (∀ w : U, gU u w = 0) → u = 0 := by
      intro u hu
      have hu' : g e₁ u.1 = 0 ∧ g (J e₁) u.1 = 0 := Prod.ext_iff.mp (LinearMap.mem_ker.mp u.2)
      refine Subtype.ext (hg.nondegenerate.1 u.1 fun x ↦ ?_)
      let px : V := x - (g e₁ x) • e₁ + (g (J e₁) x) • J e₁
      have hpxU : px ∈ U := by
        rw [LinearMap.mem_ker]
        change (g e₁ px, g (J e₁) px) = (0, 0)
        refine Prod.ext ?_ ?_
        · simp only [px, map_add, map_sub, map_smul, smul_eq_mul, he₁1, he₁J]
          ring
        · simp only [px, map_add, map_sub, map_smul, smul_eq_mul, hg.apply_comm (J e₁) e₁,
            he₁J, hg.apply_J_J e₁ e₁, he₁1]
          ring
      have h0 : g u.1 px = 0 := hu ⟨px, hpxU⟩
      simp only [px, map_add, map_sub, map_smul, smul_eq_mul, hg.apply_comm u.1 e₁, hu'.1,
        hg.apply_comm u.1 (J e₁), hu'.2, mul_zero, sub_zero, add_zero] at h0
      exact h0
    exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (hg.apply_comm v.1 u.1).trans (hv u)⟩
  have hgU : IsNordenMetric JU gU := by
    rw [isNordenMetric_iff]
    exact ⟨⟨fun u v ↦ hg.apply_comm u.1 v.1⟩, hgU_nd, fun u v ↦ hg.apply_J_J u.1 v.1⟩
  have hU_nontriv : Nontrivial U := by
    have hrank := φ.finrank_range_add_finrank_ker
    have hle : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      Submodule.finrank_le _
    have hprod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    change Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ U = Module.finrank ℝ V at hrank
    exact Module.nontrivial_of_finrank_pos (by linarith)
  obtain ⟨e₂', he₂1, he₂J⟩ := exists_norden_unit hgU
  let e₂ : V := e₂'.1
  have he₂_orth : g e₁ e₂ = 0 ∧ g (J e₁) e₂ = 0 :=
    Prod.ext_iff.mp (LinearMap.mem_ker.mp e₂'.2)
  have he₂_orth1 : g e₁ e₂ = 0 := he₂_orth.1
  have he₂_orthJ1 : g (J e₁) e₂ = 0 := he₂_orth.2
  have he₂1' : g e₂ e₂ = 1 := he₂1
  have he₂J' : g e₂ (J e₂) = 0 := he₂J
  have hg1 : g (J e₁) e₁ = 0 := by rw [hg.apply_comm, he₁J]
  have hg2 : g (J e₁) (J e₁) = -1 := by rw [hg.apply_J_J, he₁1]
  have hg3 : g e₂ e₁ = 0 := by rw [hg.apply_comm, he₂_orth1]
  have hg4 : g e₂ (J e₁) = 0 := by rw [hg.apply_comm, he₂_orthJ1]
  have hg5 : g e₁ (J e₂) = 0 := by rw [← hg.apply_left, he₂_orthJ1]
  have hg6 : g (J e₂) e₁ = 0 := by rw [hg.apply_comm, hg5]
  have hg7 : g (J e₁) (J e₂) = 0 := by rw [hg.apply_J_J, he₂_orth1, neg_zero]
  have hg8 : g (J e₂) (J e₁) = 0 := by rw [hg.apply_comm, hg7]
  have hg9 : g (J e₂) e₂ = 0 := by rw [hg.apply_comm, he₂J']
  have hg10 : g (J e₂) (J e₂) = -1 := by rw [hg.apply_J_J, he₂1']
  let v₄ : Fin 4 → V := ![e₁, J e₁, e₂, J e₂]
  let ε : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hε : ∀ i : Fin 4, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hv₄ : ∀ i j : Fin 4, g (v₄ i) (v₄ j) = if i = j then ε i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v₄, ε, he₁1, he₁J, he₂1', he₂J', he₂_orth1, he₂_orthJ1,
        hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  have hli : LinearIndependent ℝ v₄ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (g (v₄ i)) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hv₄, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    have he0 : ε i ≠ 0 := fun hz ↦ by
      have h1 := hε i; rw [hz, zero_pow (by norm_num)] at h1; norm_num at h1
    exact (mul_eq_zero.mp h0).resolve_right he0
  let b : Module.Basis (Fin 4) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = e₁ := by simp [b, v₄]
  have hb1 : b 1 = J e₁ := by simp [b, v₄]
  have hb2 : b 2 = e₂ := by simp [b, v₄]
  have hb3 : b 3 = J e₂ := by simp [b, v₄]
  have hb_gram : ∀ i j : Fin 4, g (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
    simpa [b] using hv₄ i j
  have hS_e22 : S e₂ e₂ = -S e₁ e₁ := by
    rw [g.metricTrace_eq_sum_pseudoOrthonormal hg.nondegenerate S b ε hε hb_gram,
      Fin.sum_univ_four] at htr
    simp only [hb0, hb1, hb2, hb3, ε, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      hSh.apply_J_J hS e₁ e₁, hSh.apply_J_J hS e₂ e₂] at htr
    linarith
  have hS_e2J2 : S e₂ (J e₂) = -S e₁ (J e₁) := by
    rw [g.metricTrace_eq_sum_pseudoOrthonormal hg.nondegenerate
      (S.compRight J.toLinearMap) b ε hε hb_gram, Fin.sum_univ_four] at htrs
    simp only [hb0, hb1, hb2, hb3, ε, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      LinearMap.BilinForm.compRight_apply, one_mul] at htrs
    change S e₁ (J e₁) + -1 * S (J e₁) (J (J e₁)) + S e₂ (J e₂) +
        -1 * S (J e₂) (J (J e₂)) = 0 at htrs
    rw [J.apply_apply, J.apply_apply, map_neg, map_neg,
      hS.eq (J e₁) e₁, hS.eq (J e₂) e₂] at htrs
    linarith
  have hcoord (v : V) :
      v = b.repr v 0 • e₁ + b.repr v 1 • J e₁ + b.repr v 2 • e₂ + b.repr v 3 • J e₂ := by
    conv_lhs => rw [← b.sum_repr v, Fin.sum_univ_four]
    simp [hb0, hb1, hb2, hb3, add_assoc]
  have hJcoord (v : V) :
      J v = (-b.repr v 1) • e₁ + b.repr v 0 • J e₁ +
        (-b.repr v 3) • e₂ + b.repr v 2 • J e₂ := by
    conv_lhs => rw [hcoord v]
    simp only [map_add, map_smul, J.apply_apply, smul_neg, neg_smul]
    abel
  have hg_comb (a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ : ℝ) :
      g (a₀ • e₁ + a₁ • J e₁ + a₂ • e₂ + a₃ • J e₂)
        (c₀ • e₁ + c₁ • J e₁ + c₂ • e₂ + c₃ • J e₂) =
        a₀ * c₀ - a₁ * c₁ + a₂ * c₂ - a₃ * c₃ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      he₁1, he₁J, he₂1', he₂J', he₂_orth1, he₂_orthJ1, hg1, hg2, hg3, hg4, hg5, hg6, hg7,
      hg8, hg9, hg10]
    ring
  have hS_comb (a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ : ℝ) :
      S (a₀ • e₁ + a₁ • J e₁ + a₂ • e₂ + a₃ • J e₂)
        (c₀ • e₁ + c₁ • J e₁ + c₂ • e₂ + c₃ • J e₂) =
        (a₀ * c₀ - a₁ * c₁ - a₂ * c₂ + a₃ * c₃) * S e₁ e₁ +
          (a₀ * c₁ + a₁ * c₀ - a₂ * c₃ - a₃ * c₂) * S e₁ (J e₁) +
          (a₀ * c₂ + a₂ * c₀ - a₁ * c₃ - a₃ * c₁) * S e₁ e₂ +
          (a₀ * c₃ + a₃ * c₀ + a₁ * c₂ + a₂ * c₁) * S e₁ (J e₂) := by
    have h1 : S (J e₁) e₁ = S e₁ (J e₁) := hS.eq _ _
    have h2 : S (J e₁) (J e₁) = -S e₁ e₁ := hSh.apply_J_J hS _ _
    have h3 : S (J e₂) e₂ = -S e₁ (J e₁) := (hS.eq _ _).trans hS_e2J2
    have h4 : S (J e₂) (J e₂) = S e₁ e₁ := by rw [hSh.apply_J_J hS, hS_e22, neg_neg]
    have h5 : S e₂ e₁ = S e₁ e₂ := hS.eq _ _
    have h6 : S (J e₂) e₁ = S e₁ (J e₂) := hS.eq _ _
    have h7 : S (J e₁) e₂ = S e₁ (J e₂) := hSh.apply_J_left hS _ _
    have h8 : S e₂ (J e₁) = S e₁ (J e₂) := (hS.eq _ _).trans h7
    have h9 : S (J e₁) (J e₂) = -S e₁ e₂ := hSh.apply_J_J hS _ _
    have h10 : S (J e₂) (J e₁) = -S e₁ e₂ := (hS.eq _ _).trans h9
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hS_e22, hS_e2J2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    ring
  have hg_val (v w : V) :
      g v w = b.repr v 0 * b.repr w 0 - b.repr v 1 * b.repr w 1 +
        b.repr v 2 * b.repr w 2 - b.repr v 3 * b.repr w 3 := by
    conv_lhs => rw [hcoord v, hcoord w]
    exact hg_comb _ _ _ _ _ _ _ _
  have hgJ_val (v w : V) :
      g v (J w) = b.repr v 0 * (-b.repr w 1) - b.repr v 1 * b.repr w 0 +
        b.repr v 2 * (-b.repr w 3) - b.repr v 3 * b.repr w 2 := by
    conv_lhs => rw [hcoord v, hJcoord w]
    exact hg_comb _ _ _ _ _ _ _ _
  have hS_val (v w : V) :
      S v w = (b.repr v 0 * b.repr w 0 - b.repr v 1 * b.repr w 1 -
          b.repr v 2 * b.repr w 2 + b.repr v 3 * b.repr w 3) * S e₁ e₁ +
        (b.repr v 0 * b.repr w 1 + b.repr v 1 * b.repr w 0 -
          b.repr v 2 * b.repr w 3 - b.repr v 3 * b.repr w 2) * S e₁ (J e₁) +
        (b.repr v 0 * b.repr w 2 + b.repr v 2 * b.repr w 0 -
          b.repr v 1 * b.repr w 3 - b.repr v 3 * b.repr w 1) * S e₁ e₂ +
        (b.repr v 0 * b.repr w 3 + b.repr v 3 * b.repr w 0 +
          b.repr v 1 * b.repr w 2 + b.repr v 2 * b.repr w 1) * S e₁ (J e₂) := by
    conv_lhs => rw [hcoord v, hcoord w]
    exact hS_comb _ _ _ _ _ _ _ _
  have hSJ_val (v w : V) :
      S v (J w) = (b.repr v 0 * (-b.repr w 1) - b.repr v 1 * b.repr w 0 -
          b.repr v 2 * (-b.repr w 3) + b.repr v 3 * b.repr w 2) * S e₁ e₁ +
        (b.repr v 0 * b.repr w 0 + b.repr v 1 * (-b.repr w 1) -
          b.repr v 2 * b.repr w 2 - b.repr v 3 * (-b.repr w 3)) * S e₁ (J e₁) +
        (b.repr v 0 * (-b.repr w 3) + b.repr v 2 * (-b.repr w 1) -
          b.repr v 1 * b.repr w 2 - b.repr v 3 * b.repr w 0) * S e₁ e₂ +
        (b.repr v 0 * b.repr w 2 + b.repr v 3 * (-b.repr w 1) +
          b.repr v 1 * (-b.repr w 3) + b.repr v 2 * b.repr w 0) * S e₁ (J e₂) := by
    conv_lhs => rw [hcoord v, hJcoord w]
    exact hS_comb _ _ _ _ _ _ _ _
  ext x y z u
  simp only [LinearMap.sub_apply, psi1_apply, psi2_apply, LinearMap.zero_apply]
  rw [hgJ_val y z, hgJ_val x z, hgJ_val x u, hgJ_val y u,
    hSJ_val x u, hSJ_val y u, hSJ_val y z, hSJ_val x z,
    hg_val y z, hg_val x z, hg_val x u, hg_val y u,
    hS_val x u, hS_val y u, hS_val y z, hS_val x z]
  ring

private def lieLeftEquiv (lam mu : ℝ) (p : Semidirect4 lam mu) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) p :=
  have : ContMDiffMul 𝓘(ℝ, ℂ × ℂ) 1 (Semidirect4 lam mu) := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a p
    invFun := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (p⁻¹ * ·) p
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a p
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a b ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

private theorem lieEps_vals :
    lieEps 0 = 1 ∧ lieEps 1 = 1 ∧ lieEps 2 = -1 ∧ lieEps 3 = -1 := by
  have heq (lam mu : ℝ) (i : Fin 4) :
      4 * mu * ((if i = 0 then lieEps i else 0) + if i = 3 then lieEps i else 0) +
        4 * lam * ((if i = 1 then lieEps i else 0) - if i = 2 then lieEps i else 0) =
        (lieNorden lam mu).leeFormTheta 1 (mulInvariantVectorField (lieE i) 1) := by
    have hv := AlmostComplexNordenStructure.metric_apply_leeVector (lieNorden lam mu) 1
      (mulInvariantVectorField (lieE i) 1)
    rw [lieNorden_leeVector_eq, lieNorden_def,
      leftInvariantAlmostComplexNorden_metric_mulInvariant, ← lieNorden_def] at hv
    simp only [map_add, map_sub, map_smul, smul_eq_mul, ← lieE_zero, ← lieE_one,
      ← lieE_two, ← lieE_three, lieMetric0CLM_lieE] at hv
    exact hv
  have ht01 := (lieNorden_theta_components 0 1 1).1
  have ht10 := (lieNorden_theta_components 1 0 1).1
  have h0 := heq 0 1 0
  have h1 := heq 1 0 1
  have h2 := heq 1 0 2
  have h3 := heq 0 1 3
  simp only [ht01.1, ht01.2.2.2, ht10.2.1, ht10.2.2.1] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem lieNorden_metricTrace_eq (lam mu : ℝ) (p : Semidirect4 lam mu)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p)) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p) B =
      B (mulInvariantVectorField (lieE 0) p) (mulInvariantVectorField (lieE 0) p) +
        B (mulInvariantVectorField (lieE 1) p) (mulInvariantVectorField (lieE 1) p) -
        B (mulInvariantVectorField (lieE 2) p) (mulInvariantVectorField (lieE 2) p) -
        B (mulInvariantVectorField (lieE 3) p) (mulInvariantVectorField (lieE 3) p) := by
  let b := (lieBasis (lam := lam) (mu := mu)).map (lieLeftEquiv lam mu p)
  have hb (i : Fin 4) : b i = mulInvariantVectorField (lieE i) p := by
    rw [Module.Basis.map_apply, lieBasis_apply]; rfl
  have hgram (i j : Fin 4) :
      ((lieNorden lam mu).metric p).toBilinForm (b i) (b j) = if i = j then lieEps i else 0 := by
    rw [ContinuousLinearMap.toBilinForm_apply, hb i, hb j, lieNorden_def,
      leftInvariantAlmostComplexNorden_metric_mulInvariant, lieMetric0CLM_lieE]
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ B b lieEps lieEps_sq hgram,
    Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3, lieEps_vals.1, lieEps_vals.2.1,
    lieEps_vals.2.2.1, lieEps_vals.2.2.2]
  ring

private theorem lieNorden_metricTrace_compRight_J_eq (lam mu : ℝ) (p : Semidirect4 lam mu)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p)) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p)
        (B.compRight ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p).toLinearMap) =
      B (mulInvariantVectorField (lieE 0) p) (mulInvariantVectorField (lieE 2) p) +
        B (mulInvariantVectorField (lieE 1) p) (mulInvariantVectorField (lieE 3) p) +
        B (mulInvariantVectorField (lieE 2) p) (mulInvariantVectorField (lieE 0) p) +
        B (mulInvariantVectorField (lieE 3) p) (mulInvariantVectorField (lieE 1) p) := by
  have hJ (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p).toLinearMap
          (mulInvariantVectorField a p) = mulInvariantVectorField (lieJ0 a) p := by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      ← AlmostComplexNordenStructure.J_apply, lieNorden_def,
      leftInvariantAlmostComplexNorden_J_mulInvariant]
  have hneg (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      mulInvariantVectorField (-a) p = -mulInvariantVectorField a p := by
    rw [← neg_one_smul ℝ a, mulInvariantVectorField_smul, Pi.smul_apply, neg_one_smul]
  rw [lieNorden_metricTrace_eq]
  simp only [LinearMap.BilinForm.compRight_apply, hJ, lieE_zero, lieE_one, lieE_two, lieE_three,
    lieJ0_lieE1, lieJ0_lieE2, lieJ0_lieE3, lieJ0_lieE4, hneg, map_neg]
  ring

private theorem lieNorden_theta_lieE (lam mu : ℝ) (p : Semidirect4 lam mu) :
    let X : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) p := fun i ↦ mulInvariantVectorField (lieE i) p
    (lieNorden lam mu).leeFormTheta p (X 0) = 4 * mu ∧
      (lieNorden lam mu).leeFormTheta p (X 1) = 4 * lam ∧
      (lieNorden lam mu).leeFormTheta p (X 2) = 4 * lam ∧
      (lieNorden lam mu).leeFormTheta p (X 3) = -(4 * mu) ∧
      (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p (X 0)) = 4 * lam ∧
      (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p (X 1)) = -(4 * mu) ∧
      (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p (X 2)) = -(4 * mu) ∧
      (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p (X 3)) = -(4 * lam) := by
  have hc := lieNorden_theta_components lam mu p
  simp only [AlmostComplexNordenStructure.leeFormThetaStar_apply] at hc
  exact ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

private theorem lieNorden_curvatureS1_eq (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    curvatureS1 (lieNorden lam mu) c p u v =
      (c.lam7 / 2) * ((lieNorden lam mu).leeFormTheta p u *
          (lieNorden lam mu).leeFormTheta p v -
        (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p u) *
          (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p v)) := by
  rw [curvatureS1_apply, lieNorden_covDerivTheta_eq_zero, zero_apply, zero_apply,
    lieNorden_halfDim, lieNorden_theta_leeVector, lieNorden_theta_J_leeVector]
  norm_num

private theorem lieNorden_curvatureS2_eq (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    curvatureS2 (lieNorden lam mu) c p u v =
      ((1 - 2 * c.lam8) / 4) * ((lieNorden lam mu).leeFormTheta p u *
          (lieNorden lam mu).leeFormTheta p v -
        (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p u) *
          (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p v)) := by
  rw [curvatureS2_apply, lieNorden_covDerivTheta_eq_zero, zero_apply, zero_apply,
    lieNorden_halfDim, lieNorden_theta_leeVector, lieNorden_theta_J_leeVector]
  norm_num

private theorem lieNorden_leeFormTheta_J_mulInvariant (lam mu : ℝ) (p : Semidirect4 lam mu)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    (lieNorden lam mu).leeFormTheta p ((lieNorden lam mu).J p (mulInvariantVectorField a p)) =
      4 * (lam * a.1.re - mu * a.1.im) := by
  rw [← AlmostComplexNordenStructure.leeFormThetaStar_apply,
    lieNorden_leeFormThetaStar_mulInvariant lam mu a p]

/-- Explicit left-invariant formula for `curvatureS1` on `(Semidirect4 lam mu, lieNorden lam mu)`.
-/
theorem lieNorden_curvatureS1_mulInvariant (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    curvatureS1 (lieNorden lam mu) c p (mulInvariantVectorField a p)
        (mulInvariantVectorField b p) =
      8 * c.lam7 * ((mu * a.1.re + lam * a.1.im) * (mu * b.1.re + lam * b.1.im) -
        (lam * a.1.re - mu * a.1.im) * (lam * b.1.re - mu * b.1.im)) := by
  rw [lieNorden_curvatureS1_eq, lieNorden_leeFormTheta_mulInvariant lam mu a p,
    lieNorden_leeFormTheta_mulInvariant lam mu b p,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p a,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p b]
  ring

/-- Explicit left-invariant formula for `curvatureS2` on `(Semidirect4 lam mu, lieNorden lam mu)`.
-/
theorem lieNorden_curvatureS2_mulInvariant (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    curvatureS2 (lieNorden lam mu) c p (mulInvariantVectorField a p)
        (mulInvariantVectorField b p) =
      4 * (1 - 2 * c.lam8) * ((mu * a.1.re + lam * a.1.im) * (mu * b.1.re + lam * b.1.im) -
        (lam * a.1.re - mu * a.1.im) * (lam * b.1.re - mu * b.1.im)) := by
  rw [lieNorden_curvatureS2_eq, lieNorden_leeFormTheta_mulInvariant lam mu a p,
    lieNorden_leeFormTheta_mulInvariant lam mu b p,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p a,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p b]
  ring

/-- Explicit left-invariant formula for `curvatureS3` on `(Semidirect4 lam mu, lieNorden lam mu)`.
-/
theorem lieNorden_curvatureS3_mulInvariant (lam mu : ℝ) (p : Semidirect4 lam mu)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    curvatureS3 (lieNorden lam mu) p (mulInvariantVectorField a p)
        (mulInvariantVectorField b p) =
      16 * ((mu * a.1.re + lam * a.1.im) * (lam * b.1.re - mu * b.1.im) +
        (lam * a.1.re - mu * a.1.im) * (mu * b.1.re + lam * b.1.im)) := by
  rw [curvatureS3_apply, lieNorden_leeFormTheta_mulInvariant lam mu a p,
    lieNorden_leeFormTheta_mulInvariant lam mu b p,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p a,
    lieNorden_leeFormTheta_J_mulInvariant lam mu p b]
  ring

/-- The `g`-trace of `curvatureS1` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS1 (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p) (curvatureS1 (lieNorden lam mu) c p) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_eq, lieNorden_curvatureS1_eq, lieNorden_curvatureS1_eq,
    lieNorden_curvatureS1_eq, lieNorden_curvatureS1_eq, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

/-- The `g̃`-trace of `curvatureS1` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS1_compRight_J (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p)
        ((curvatureS1 (lieNorden lam mu) c p).compRight
          ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p).toLinearMap) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_compRight_J_eq, lieNorden_curvatureS1_eq, lieNorden_curvatureS1_eq,
    lieNorden_curvatureS1_eq, lieNorden_curvatureS1_eq, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

/-- The `g`-trace of `curvatureS2` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS2 (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p) (curvatureS2 (lieNorden lam mu) c p) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_eq, lieNorden_curvatureS2_eq, lieNorden_curvatureS2_eq,
    lieNorden_curvatureS2_eq, lieNorden_curvatureS2_eq, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

/-- The `g̃`-trace of `curvatureS2` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS2_compRight_J (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p)
        ((curvatureS2 (lieNorden lam mu) c p).compRight
          ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p).toLinearMap) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_compRight_J_eq, lieNorden_curvatureS2_eq, lieNorden_curvatureS2_eq,
    lieNorden_curvatureS2_eq, lieNorden_curvatureS2_eq, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

/-- The `g`-trace of `curvatureS3` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS3 (lam mu : ℝ) (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p) (curvatureS3 (lieNorden lam mu) p) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_eq, curvatureS3_apply, curvatureS3_apply, curvatureS3_apply,
    curvatureS3_apply, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

/-- The `g̃`-trace of `curvatureS3` vanishes on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem metricTrace_lieNorden_curvatureS3_compRight_J (lam mu : ℝ) (p : Semidirect4 lam mu) :
    ((lieNorden lam mu).metric p).toBilinForm.metricTrace
        ((lieNorden lam mu).metric.nondegenerate p)
        ((curvatureS3 (lieNorden lam mu) p).compRight
          ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p).toLinearMap) = 0 := by
  have ht := lieNorden_theta_lieE lam mu p
  rw [lieNorden_metricTrace_compRight_J_eq, curvatureS3_apply, curvatureS3_apply,
    curvatureS3_apply, curvatureS3_apply, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  ring

private theorem lieNorden_finrank_eq_four (lam mu : ℝ) (p : Semidirect4 lam mu) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p) = 4 := by
  change Module.finrank ℝ (ℂ × ℂ) = 4
  have h := (lieNorden lam mu).two_mul_halfDim
  rw [lieNorden_halfDim] at h
  exact h.symm

/-- Vanishing of `(ψ₁ - ψ₂)(S₁)` on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem psi1_sub_psi2_lieNorden_curvatureS1 (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    psi1 ((lieNorden lam mu).metric p).toBilinForm (curvatureS1 (lieNorden lam mu) c p) -
      psi2 ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p)
        ((lieNorden lam mu).metric p).toBilinForm (curvatureS1 (lieNorden lam mu) c p) = 0 :=
  psi1_sub_psi2_eq_zero_of_finrank_eq_four_of_trace_eq_zero
    ((lieNorden lam mu).isNordenMetric p) (lieNorden_finrank_eq_four lam mu p)
    (curvatureS1_isSymm (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu) c p)
    (curvatureS1_isHybrid (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu) c p)
    (metricTrace_lieNorden_curvatureS1 lam mu c p)
    (metricTrace_lieNorden_curvatureS1_compRight_J lam mu c p)

/-- Vanishing of `(ψ₁ - ψ₂)(S₂)` on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem psi1_sub_psi2_lieNorden_curvatureS2 (lam mu : ℝ) (c : ComplexCoeff)
    (p : Semidirect4 lam mu) :
    psi1 ((lieNorden lam mu).metric p).toBilinForm (curvatureS2 (lieNorden lam mu) c p) -
      psi2 ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p)
        ((lieNorden lam mu).metric p).toBilinForm (curvatureS2 (lieNorden lam mu) c p) = 0 :=
  psi1_sub_psi2_eq_zero_of_finrank_eq_four_of_trace_eq_zero
    ((lieNorden lam mu).isNordenMetric p) (lieNorden_finrank_eq_four lam mu p)
    (curvatureS2_isSymm (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu) c p)
    (curvatureS2_isHybrid (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu) c p)
    (metricTrace_lieNorden_curvatureS2 lam mu c p)
    (metricTrace_lieNorden_curvatureS2_compRight_J lam mu c p)

/-- Vanishing of `(ψ₁ - ψ₂)(S₃)` on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem psi1_sub_psi2_lieNorden_curvatureS3 (lam mu : ℝ) (p : Semidirect4 lam mu) :
    psi1 ((lieNorden lam mu).metric p).toBilinForm (curvatureS3 (lieNorden lam mu) p) -
      psi2 ((lieNorden lam mu).toAlmostComplex.almostComplexStructureAt p)
        ((lieNorden lam mu).metric p).toBilinForm (curvatureS3 (lieNorden lam mu) p) = 0 :=
  psi1_sub_psi2_eq_zero_of_finrank_eq_four_of_trace_eq_zero
    ((lieNorden lam mu).isNordenMetric p) (lieNorden_finrank_eq_four lam mu p)
    (curvatureS3_isSymm (lieNorden lam mu) p) (curvatureS3_isHybrid (lieNorden lam mu) p)
    (metricTrace_lieNorden_curvatureS3 lam mu p)
    (metricTrace_lieNorden_curvatureS3_compRight_J lam mu p)

end FourDimVanishing

/-! ### 4. Six-Parameter Flatness (`R' = 0`) and Nonzero `S₁, S₂, S₃`, `R'` (`main.tex:841-848`) -/

section SixParamFlatnessAndCounterexamples

/-- **Repaired Proposition 5.2 (`main.tex:845-848`)**: on `(Semidirect4 lam mu, lieNorden lam mu)`,
every complex connection `∇'` in the six-parameter family (`λ₇ = -λ₅`, `λ₈ = -λ₆`) is flat
(`R' = 0`). -/
theorem complexCurvTensor4_lieNorden_eq_zero_of_sixParam (lam mu : ℝ) {c : ComplexCoeff}
    (h75 : c.lam7 = -c.lam5) (h86 : c.lam8 = -c.lam6) (p : Semidirect4 lam mu) :
    complexCurvTensor4 (lieNorden lam mu) c p = 0 := by
  rw [complexCurvTensor4_eq_sixParam (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu)
      (by rw [lieNorden_halfDim]; norm_num) h75 h86 p,
    canonCurvTensor4_lieNorden_eq_zero, psi1_sub_psi2_lieNorden_curvatureS1,
    psi1_sub_psi2_lieNorden_curvatureS2, psi1_sub_psi2_lieNorden_curvatureS3,
    lieNorden_theta_leeVector, lieNorden_theta_J_leeVector]
  simp

/-- Explicit nonzero components of `curvatureS1` at `1 : Semidirect4 lam mu`, refuting `S₁ = 0`
at `main.tex:842`. -/
theorem lieNorden_curvatureS1_apply (lam mu : ℝ) (c : ComplexCoeff) :
    curvatureS1 (lieNorden lam mu) c 1 lieE₁ lieE₁ = 8 * c.lam7 * (mu ^ 2 - lam ^ 2) ∧
      curvatureS1 (lieNorden lam mu) c 1 lieE₁ lieE₂ = 16 * c.lam7 * lam * mu := by
  have ht := lieNorden_theta_lieE lam mu 1
  simp only [mulInvariantVectorField_one, lieE_zero, lieE_one] at ht
  rw [lieNorden_curvatureS1_eq, lieNorden_curvatureS1_eq, ht.1, ht.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1]
  exact ⟨by ring, by ring⟩

/-- Explicit nonzero components of `curvatureS2` at `1 : Semidirect4 lam mu`, refuting `S₂ = 0`
at `main.tex:842`. -/
theorem lieNorden_curvatureS2_apply (lam mu : ℝ) (c : ComplexCoeff) :
    curvatureS2 (lieNorden lam mu) c 1 lieE₁ lieE₁ = 4 * (1 - 2 * c.lam8) * (mu ^ 2 - lam ^ 2) ∧
      curvatureS2 (lieNorden lam mu) c 1 lieE₁ lieE₂ = 8 * (1 - 2 * c.lam8) * lam * mu := by
  have ht := lieNorden_theta_lieE lam mu 1
  simp only [mulInvariantVectorField_one, lieE_zero, lieE_one] at ht
  rw [lieNorden_curvatureS2_eq, lieNorden_curvatureS2_eq, ht.1, ht.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1]
  exact ⟨by ring, by ring⟩

/-- Explicit nonzero components of `curvatureS3` at `1 : Semidirect4 lam mu`, refuting `S₃ = 0`
at `main.tex:842`. -/
theorem lieNorden_curvatureS3_apply (lam mu : ℝ) :
    curvatureS3 (lieNorden lam mu) 1 lieE₁ lieE₁ = 32 * lam * mu ∧
      curvatureS3 (lieNorden lam mu) 1 lieE₁ lieE₂ = 16 * (lam ^ 2 - mu ^ 2) := by
  have ht := lieNorden_theta_lieE lam mu 1
  simp only [mulInvariantVectorField_one, lieE_zero, lieE_one] at ht
  rw [curvatureS3_apply, curvatureS3_apply, ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1]
  exact ⟨by ring, by ring⟩

private theorem eq_zero_of_sq_sub_eq_zero {lam mu : ℝ}
    (h1 : mu ^ 2 - lam ^ 2 = 0) (h2 : lam * mu = 0) : lam = 0 ∧ mu = 0 := by
  have hsq : (lam ^ 2 + mu ^ 2) ^ 2 = (mu ^ 2 - lam ^ 2) ^ 2 + 4 * (lam * mu) ^ 2 := by ring
  rw [h1, h2] at hsq
  norm_num at hsq
  have hpair := (add_eq_zero_iff_of_nonneg (sq_nonneg lam) (sq_nonneg mu)).mp hsq
  exact ⟨sq_eq_zero_iff.mp hpair.1, sq_eq_zero_iff.mp hpair.2⟩

/-- Whenever `(λ, μ) ≠ (0, 0)` and `λ₇ ≠ 0`, `curvatureS1` is nonzero at every point. -/
theorem lieNorden_curvatureS1_ne_zero {lam mu : ℝ} (h : lam ≠ 0 ∨ mu ≠ 0)
    {c : ComplexCoeff} (h7 : c.lam7 ≠ 0) (p : Semidirect4 lam mu) :
    curvatureS1 (lieNorden lam mu) c p ≠ 0 := by
  intro hz
  have ht := lieNorden_theta_lieE lam mu p
  have h1 := lieNorden_curvatureS1_eq lam mu c p (mulInvariantVectorField (lieE 0) p)
    (mulInvariantVectorField (lieE 0) p)
  have h2 := lieNorden_curvatureS1_eq lam mu c p (mulInvariantVectorField (lieE 0) p)
    (mulInvariantVectorField (lieE 1) p)
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, ht.1, ht.2.2.2.2.1] at h1
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, ht.1, ht.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1] at h2
  have hsq : mu ^ 2 - lam ^ 2 = 0 := by
    have hmul : 8 * c.lam7 * (mu ^ 2 - lam ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h7)
  have hpr : lam * mu = 0 := by
    have hmul : 16 * c.lam7 * (lam * mu) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h7)
  obtain ⟨hlam, hmu⟩ := eq_zero_of_sq_sub_eq_zero hsq hpr
  exact h.elim (fun h0 ↦ h0 hlam) (fun h0 ↦ h0 hmu)

/-- Whenever `(λ, μ) ≠ (0, 0)` and `λ₈ ≠ 1 / 2`, `curvatureS2` is nonzero at every point. -/
theorem lieNorden_curvatureS2_ne_zero {lam mu : ℝ} (h : lam ≠ 0 ∨ mu ≠ 0)
    {c : ComplexCoeff} (h8 : c.lam8 ≠ 1 / 2) (p : Semidirect4 lam mu) :
    curvatureS2 (lieNorden lam mu) c p ≠ 0 := by
  intro hz
  have h8' : 1 - 2 * c.lam8 ≠ 0 := fun h0 ↦ h8 (by linarith)
  have ht := lieNorden_theta_lieE lam mu p
  have h1 := lieNorden_curvatureS2_eq lam mu c p (mulInvariantVectorField (lieE 0) p)
    (mulInvariantVectorField (lieE 0) p)
  have h2 := lieNorden_curvatureS2_eq lam mu c p (mulInvariantVectorField (lieE 0) p)
    (mulInvariantVectorField (lieE 1) p)
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, ht.1, ht.2.2.2.2.1] at h1
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, ht.1, ht.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1] at h2
  have hsq : mu ^ 2 - lam ^ 2 = 0 := by
    have hmul : 4 * (1 - 2 * c.lam8) * (mu ^ 2 - lam ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h8')
  have hpr : lam * mu = 0 := by
    have hmul : 8 * (1 - 2 * c.lam8) * (lam * mu) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h8')
  obtain ⟨hlam, hmu⟩ := eq_zero_of_sq_sub_eq_zero hsq hpr
  exact h.elim (fun h0 ↦ h0 hlam) (fun h0 ↦ h0 hmu)

/-- Whenever `(λ, μ) ≠ (0, 0)`, `curvatureS3` is nonzero at every point. -/
theorem lieNorden_curvatureS3_ne_zero {lam mu : ℝ} (h : lam ≠ 0 ∨ mu ≠ 0)
    (p : Semidirect4 lam mu) : curvatureS3 (lieNorden lam mu) p ≠ 0 := by
  intro hz
  have ht := lieNorden_theta_lieE lam mu p
  have h1 : curvatureS3 (lieNorden lam mu) p (mulInvariantVectorField (lieE 0) p)
      (mulInvariantVectorField (lieE 0) p) = 0 := by
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  have h2 : curvatureS3 (lieNorden lam mu) p (mulInvariantVectorField (lieE 0) p)
      (mulInvariantVectorField (lieE 1) p) = 0 := by
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [curvatureS3_apply, ht.1, ht.2.2.2.2.1] at h1
  rw [curvatureS3_apply, ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1] at h2
  have hsq : mu ^ 2 - lam ^ 2 = 0 := by
    have : -16 * (mu ^ 2 - lam ^ 2) = 4 * mu * -(4 * mu) + 4 * lam * (4 * lam) := by ring
    rw [h2] at this; linarith
  have hpr : lam * mu = 0 := by
    have : 32 * (lam * mu) = 4 * mu * (4 * lam) + 4 * lam * (4 * mu) := by ring
    rw [h1] at this; linarith
  obtain ⟨hlam, hmu⟩ := eq_zero_of_sq_sub_eq_zero hsq hpr
  exact h.elim (fun h0 ↦ h0 hlam) (fun h0 ↦ h0 hmu)

/-- Explicit curvature component `R'(e₁, e₂, e₁, e₂)` at `1 : Semidirect4 lam mu` for the
eight-parameter family of complex connections `∇'`. -/
theorem lieNorden_complexCurvTensor4_e1_e2_e1_e2 (lam mu : ℝ) (c : ComplexCoeff) :
    complexCurvTensor4 (lieNorden lam mu) c 1 lieE₁ lieE₂ lieE₁ lieE₂ =
      (4 * (c.lam5 ^ 2 - c.lam7 ^ 2) -
          2 * (c.lam6 * (1 + 2 * c.lam6) + c.lam8 * (1 - 2 * c.lam8))) * (lam ^ 2 - mu ^ 2) +
        4 * (c.lam7 * (4 * c.lam8 - 1) - c.lam5 * (4 * c.lam6 + 1)) * lam * mu := by
  have hg (i j : Fin 4) : (lieNorden lam mu).metric 1 (lieE i) (lieE j) =
      if i = j then lieEps i else 0 := by
    rw [← mulInvariantVectorField_one (lieE i), ← mulInvariantVectorField_one (lieE j),
      lieNorden_def, leftInvariantAlmostComplexNorden_metric_mulInvariant, lieMetric0CLM_lieE]
  have hJ0 : (lieNorden lam mu).J 1 (lieE 0) = lieE 2 := by
    rw [← mulInvariantVectorField_one (lieE 0), lieNorden_def,
      leftInvariantAlmostComplexNorden_J_mulInvariant, mulInvariantVectorField_one,
      lieE_zero, lieE_two, lieJ0_lieE1]
  have hJ1 : (lieNorden lam mu).J 1 (lieE 1) = lieE 3 := by
    rw [← mulInvariantVectorField_one (lieE 1), lieNorden_def,
      leftInvariantAlmostComplexNorden_J_mulInvariant, mulInvariantVectorField_one,
      lieE_one, lieE_three, lieJ0_lieE2]
  have ht := lieNorden_theta_lieE lam mu 1
  simp only [mulInvariantVectorField_one] at ht
  rw [← lieE_zero, ← lieE_one,
    complexCurvTensor4_eq_canon_add (lieNorden lam mu) (lieNorden_isConformalKahlerNorden lam mu)
      (by rw [lieNorden_halfDim]; norm_num) c 1 (lieE 0) (lieE 1) (lieE 0) (lieE 1),
    canonCurvTensor4_lieNorden_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply, LinearMap.zero_apply, lieNorden_theta_leeVector,
    lieNorden_theta_J_leeVector, hJ0, hJ1, hg 1 0, hg 0 0, hg 0 1, hg 1 1, hg 1 2, hg 0 2,
    hg 0 3, hg 1 3]
  simp only [Fin.reduceEq, ↓reduceIte, lieEps_vals.1, lieEps_vals.2.1, curvatureA1_apply,
    curvatureA2_apply, lieNorden_covDerivTheta_eq_zero, zero_apply,
    lieNorden_halfDim, hJ0, hJ1, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1]
  norm_num; ring

/-- Counterexample refuting literal eight-parameter flatness in Proposition 5.2
(`main.tex:845`): for `c = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩` and `(λ, μ) = (1, 0)`,
`R'(e₁, e₂, e₁, e₂) = 2 ≠ 0`. -/
theorem lieNorden_complexCurvTensor4_ne_zero_example :
    let c : ComplexCoeff := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
    complexCurvTensor4 (lieNorden 1 0) c 1 lieE₁ lieE₂ lieE₁ lieE₂ = 2 ∧
      complexCurvTensor4 (lieNorden 1 0) c 1 ≠ 0 := by
  intro c
  have hv : complexCurvTensor4 (lieNorden 1 0) c 1 lieE₁ lieE₂ lieE₁ lieE₂ = 2 := by
    rw [lieNorden_complexCurvTensor4_e1_e2_e1_e2]
    norm_num [c]
  refine ⟨hv, fun h0 ↦ ?_⟩
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply] at hv
  norm_num at hv

end SixParamFlatnessAndCounterexamples

end Papers.arxiv_1104_5337
