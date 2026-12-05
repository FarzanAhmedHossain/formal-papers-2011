/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v1, https://arxiv.org/abs/1105.4374v1. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1105_4374.DomainSmirnov

import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Bremermann Reproducing Kernels and Poincaré Metrics on Generalized Polydiscs (Remark 2.6)

Formalizes the Bremermann reproducing kernel `genPolydiscSzegoKernel` / `warschawskiSzegoKernel`
(Eq. (2.4), `main.tex`, lines 789–797) and the Poincaré
metric `genPolydiscPoincareMetric` (lines 819–822), proving their exact invariance under the
choice of conformal product map $\Phi$ (`genPolydiscSzegoKernel_congr`,
`genPolydiscPoincareMetric_congr`) and the $E^2(\Omega^n)$ reproducing formula against
`genPolydiscBoundaryMeasure` (`integral_genPolydiscBoundaryMeasure_warschawskiSzegoKernel`).

## Source correspondence

* `main.tex` (Remark 2.6, lines 789–797 and 819–822).

## Formalization notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 3: Bremermann Reproducing Kernel Eq. (2.4) and Poincaré Metric -/

theorem differentiableOn_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiableOn_const]
  | insert a t ha ih =>
      have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
        funext fun _ ↦ Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod_bp {ι X R : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → X → R} {U : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
      have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
        funext fun _ ↦ Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BremermannAndPoincare

/-- **Bremermann's reproducing kernel** (Eq. (2.4), `main.tex:791-796`):
$$K_{\Omega^n}(z, \zeta) = K_n(\Phi(z), \Phi(\zeta))
  \prod_{k=1}^n s_k(z_k) \overline{s_k(\zeta_k)},$$
where $\Phi = (\varphi_1, \dots, \varphi_n) : \Omega^n \to \mathbf{U}^n$ is a conformal product map
and $s_k$ is any holomorphic square root of $\varphi_k'$ (`(s k z) ^ 2 = deriv (φ k) z`). -/
def genPolydiscSzegoKernel {n : ℕ} (φ s : Fin n → ℂ → ℂ) (z ζ : Fin n → ℂ) : ℂ :=
  polydiscSzegoKernel n (prodConformalMap φ z) (prodConformalMap φ ζ) *
    ∏ k : Fin n, s k (z k) * starRingEnd ℂ (s k (ζ k))

theorem genPolydiscSzegoKernel_def {n : ℕ} (φ s : Fin n → ℂ → ℂ) (z ζ : Fin n → ℂ) :
    genPolydiscSzegoKernel φ s z ζ =
      polydiscSzegoKernel n (prodConformalMap φ z) (prodConformalMap φ ζ) *
        ∏ k : Fin n, s k (z k) * starRingEnd ℂ (s k (ζ k)) := by rfl

private lemma szegoFactor_congr_one {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {φ₁ s₁ φ₂ s₂ : ℂ → ℂ} (hφ₁ : IsConformalDiskMap Ω φ₁) (hφ₂ : IsConformalDiskMap Ω φ₂)
    (hs₁d : DifferentiableOn ℂ s₁ Ω) (hs₁sq : ∀ x ∈ Ω, s₁ x ^ 2 = deriv φ₁ x)
    (hs₂d : DifferentiableOn ℂ s₂ Ω) (hs₂sq : ∀ x ∈ Ω, s₂ x ^ 2 = deriv φ₂ x)
    {z ζ : ℂ} (hz : z ∈ Ω) (hζ : ζ ∈ Ω) :
    (1 - φ₂ z * starRingEnd ℂ (φ₂ ζ))⁻¹ * (s₂ z * starRingEnd ℂ (s₂ ζ)) =
      (1 - φ₁ z * starRingEnd ℂ (φ₁ ζ))⁻¹ * (s₁ z * starRingEnd ℂ (s₁ ζ)) := by
  obtain ⟨hφ₁d, hφ₁b⟩ := isConformalDiskMap_iff.mp hφ₁
  obtain ⟨hφ₂d, hφ₂b⟩ := isConformalDiskMap_iff.mp hφ₂
  let ψ₁ := Function.invFunOn φ₁ Ω
  let ψ₂ := Function.invFunOn φ₂ Ω
  have hψ₁d := hφ₁.differentiableOn_invFunOn hΩ
  have hψ₂d := hφ₂.differentiableOn_invFunOn hΩ
  have hψ₁b := hφ₁.bijOn_invFunOn
  have hψ₂b := hφ₂.bijOn_invFunOn
  obtain ⟨u₀, a₀, -, hTeq⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hφ₂d.comp hψ₁d hψ₁b.mapsTo) (hφ₁d.comp hψ₂d hψ₂b.mapsTo)
    (hφ₂b.mapsTo.comp hψ₁b.mapsTo) (hφ₁b.mapsTo.comp hψ₂b.mapsTo)
    (fun w hw ↦ by
      simp only [Function.comp_apply]
      rw [hφ₂b.injOn.leftInvOn_invFunOn (hψ₁b.mapsTo hw),
        hφ₁b.surjOn.rightInvOn_invFunOn hw])
    (fun w hw ↦ by
      simp only [Function.comp_apply]
      rw [hφ₁b.injOn.leftInvOn_invFunOn (hψ₂b.mapsTo hw),
        hφ₂b.surjOn.rightInvOn_invFunOn hw])
  let u : ℂ := u₀; let a : ℂ := a₀
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have ha : ‖a‖ < 1 := a₀.norm_lt_one
  let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
  have hφ₂_eq : ∀ x ∈ Ω, φ₂ x = T (φ₁ x) := fun x hx ↦ by
    have h := hTeq (Complex.UnitDisc.mk (φ₁ x) (mem_ball_zero_iff.mp (hφ₁b.mapsTo hx)))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h
    simpa only [Function.comp_apply, Complex.UnitDisc.coe_mk,
      hφ₁b.injOn.leftInvOn_invFunOn hx] using h
  have hden : ∀ x ∈ Ω, 1 - starRingEnd ℂ a * φ₁ x ≠ 0 := fun x hx h0 ↦ by
    have h1 : ‖starRingEnd ℂ a * φ₁ x‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, ha, mem_ball_zero_iff.mp (hφ₁b.mapsTo hx)]
  have hder₂ : ∀ x ∈ Ω, deriv φ₂ x =
      u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * φ₁ x) ^ 2) * deriv φ₁ x :=
    fun x hx ↦ by
      have hdT := (TauCeti.hasDerivAt_unitDiscMoebiusFormula a (φ₁ x) (hden x hx)).const_mul u
      have hc := (hdT.comp x (hφ₁d.differentiableAt (hΩ.mem_nhds hx)).hasDerivAt)
        |>.congr_of_eventuallyEq (by filter_upwards [hΩ.mem_nhds hx] with y hy; exact hφ₂_eq y hy)
      exact hc.deriv
  -- Rational-holomorphic model square root `sm` on `Ω`:
  let v : ℂ := Complex.exp (Complex.log u / 2)
  have hu_nz : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hv_sq : v ^ 2 = u := by
    dsimp [v]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hu_nz]
  have hv_norm : v * starRingEnd ℂ v = 1 := by
    have hn : ‖v‖ = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv_sq, hu]
      nlinarith [norm_nonneg v]
    rw [Complex.mul_conj', hn]; norm_num
  let c : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a, ha])
  have hc_sq : (c : ℂ) ^ 2 = 1 - starRingEnd ℂ a * a := by
    dsimp [c]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [norm_nonneg a, ha]),
      mul_comm (starRingEnd ℂ a), Complex.mul_conj']
    push_cast; rfl
  let sm : ℂ → ℂ := fun x ↦ (v * (c : ℂ) / (1 - starRingEnd ℂ a * φ₁ x)) * s₁ x
  have hsm_sq : ∀ x ∈ Ω, sm x ^ 2 = deriv φ₂ x := fun x hx ↦ by
    dsimp [sm]; rw [mul_pow, div_pow, mul_pow, hv_sq, hc_sq, hs₁sq x hx, hder₂ x hx]
    field_simp [hden x hx]
  have hsm_nz : ∀ x ∈ Ω, sm x ≠ 0 := fun x hx ↦ by
    have hsq_nz : sm x ^ 2 ≠ 0 := by rw [hsm_sq x hx]; exact hφ₂.deriv_ne_zero hΩ hx
    exact fun h0 ↦ hsq_nz (by rw [h0, zero_pow two_ne_zero])
  have hsm_cont : ContinuousOn sm Ω :=
    ((continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hφ₁d.continuousOn))
      hden).mul hs₁d.continuousOn)
  -- On connected `Ω`, `q = s₂ / sm` is continuous with `q ^ 2 = 1`, hence constant `±1`:
  let q : ℂ → ℂ := fun x ↦ s₂ x / sm x
  have hq_cont : ContinuousOn q Ω := hs₂d.continuousOn.div hsm_cont hsm_nz
  have hq_pm : ∀ x ∈ Ω, q x = 1 ∨ q x = -1 := fun x hx ↦ by
    have hsq : q x ^ 2 = 1 := by
      dsimp [q]; rw [div_pow, hs₂sq x hx, hsm_sq x hx,
        div_self (hφ₂.deriv_ne_zero hΩ hx)]
    have hfac : (q x - 1) * (q x + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h2)
  have hq_const : q z = q ζ := by
    let U₁ : Set ℂ := {w : ℂ | w ≠ -1}
    let U₂ : Set ℂ := {w : ℂ | w ≠ 1}
    have hU₁ : IsOpen U₁ := isClosed_singleton.isOpen_compl
    have hU₂ : IsOpen U₂ := isClosed_singleton.isOpen_compl
    obtain ⟨V₁, hV₁o, hV₁eq⟩ := continuousOn_iff'.mp hq_cont U₁ hU₁
    obtain ⟨V₂, hV₂o, hV₂eq⟩ := continuousOn_iff'.mp hq_cont U₂ hU₂
    have hcov : Ω ⊆ V₁ ∪ V₂ := fun x hx ↦ by
      rcases hq_pm x hx with h1 | hm1
      · left
        have hx' : x ∈ q ⁻¹' U₁ ∩ Ω := ⟨by dsimp [U₁]; rw [h1]; norm_num, hx⟩
        rw [hV₁eq] at hx'; exact hx'.1
      · right
        have hx' : x ∈ q ⁻¹' U₂ ∩ Ω := ⟨by dsimp [U₂]; rw [hm1]; norm_num, hx⟩
        rw [hV₂eq] at hx'; exact hx'.1
    have hdisj : ¬ (Ω ∩ (V₁ ∩ V₂)).Nonempty := by
      rintro ⟨x, hxΩ, hx₁, hx₂⟩
      have hm1 : x ∈ q ⁻¹' U₁ ∩ Ω := by rw [hV₁eq]; exact ⟨hx₁, hxΩ⟩
      have hm2 : x ∈ q ⁻¹' U₂ ∩ Ω := by rw [hV₂eq]; exact ⟨hx₂, hxΩ⟩
      rcases hq_pm x hxΩ with h1 | hneg1
      · exact hm2.1 h1
      · exact hm1.1 hneg1
    by_contra hne_q
    rcases hq_pm z hz with hqz1 | hqzm1 <;> rcases hq_pm ζ hζ with hqζ1 | hqζm1
    · exact hne_q (hqz1.trans hqζ1.symm)
    · have hz1 : z ∈ Ω ∩ V₁ :=
        ⟨hz, ((Set.ext_iff.mp hV₁eq z).mp ⟨by dsimp [U₁]; rw [hqz1]; norm_num, hz⟩).1⟩
      have hζ2 : ζ ∈ Ω ∩ V₂ :=
        ⟨hζ, ((Set.ext_iff.mp hV₂eq ζ).mp ⟨by dsimp [U₂]; rw [hqζm1]; norm_num, hζ⟩).1⟩
      exact hdisj (hconn V₁ V₂ hV₁o hV₂o hcov ⟨z, hz1⟩ ⟨ζ, hζ2⟩)
    · have hζ1 : ζ ∈ Ω ∩ V₁ :=
        ⟨hζ, ((Set.ext_iff.mp hV₁eq ζ).mp ⟨by dsimp [U₁]; rw [hqζ1]; norm_num, hζ⟩).1⟩
      have hz2 : z ∈ Ω ∩ V₂ :=
        ⟨hz, ((Set.ext_iff.mp hV₂eq z).mp ⟨by dsimp [U₂]; rw [hqzm1]; norm_num, hz⟩).1⟩
      exact hdisj (hconn V₁ V₂ hV₁o hV₂o hcov ⟨ζ, hζ1⟩ ⟨z, hz2⟩)
    · exact hne_q (hqzm1.trans hqζm1.symm)
  have hqq_conj : q z * starRingEnd ℂ (q ζ) = 1 := by
    rw [← hq_const]
    rcases hq_pm z hz with hqz | hqz <;> simp [hqz]
  have hs₂_z : s₂ z = q z * sm z := by dsimp [q]; rw [div_mul_cancel₀ _ (hsm_nz z hz)]
  have hs₂_ζ : s₂ ζ = q ζ * sm ζ := by dsimp [q]; rw [div_mul_cancel₀ _ (hsm_nz ζ hζ)]
  have hs₂_prod : s₂ z * starRingEnd ℂ (s₂ ζ) =
      ((1 - starRingEnd ℂ a * a) /
        ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) *
      (s₁ z * starRingEnd ℂ (s₁ ζ)) := by
    rw [hs₂_z, hs₂_ζ, map_mul]
    have hsm_prod : sm z * starRingEnd ℂ (sm ζ) =
        ((1 - starRingEnd ℂ a * a) /
          ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) *
        (s₁ z * starRingEnd ℂ (s₁ ζ)) := by
      dsimp [sm]
      simp only [map_mul, map_div₀, map_sub, map_one, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hcc : (c : ℂ) * (c : ℂ) = 1 - starRingEnd ℂ a * a := by simpa [sq] using hc_sq
      have hd_ζ_c : 1 - a * starRingEnd ℂ (φ₁ ζ) ≠ 0 := fun h0 ↦
        hden ζ hζ (by simpa [Complex.conj_conj] using congrArg (starRingEnd ℂ) h0)
      calc v * (c : ℂ) / (1 - starRingEnd ℂ a * φ₁ z) * s₁ z *
            (starRingEnd ℂ v * (c : ℂ) / (1 - a * starRingEnd ℂ (φ₁ ζ)) * starRingEnd ℂ (s₁ ζ))
          = ((v * starRingEnd ℂ v) * ((c : ℂ) * (c : ℂ)) /
              ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) *
            (s₁ z * starRingEnd ℂ (s₁ ζ)) := by field_simp [hden z hz, hd_ζ_c]
        _ = ((1 - starRingEnd ℂ a * a) /
              ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) *
            (s₁ z * starRingEnd ℂ (s₁ ζ)) := by rw [hv_norm, one_mul, hcc]
    calc q z * sm z * (starRingEnd ℂ (q ζ) * starRingEnd ℂ (sm ζ))
        = (q z * starRingEnd ℂ (q ζ)) * (sm z * starRingEnd ℂ (sm ζ)) := by ring
      _ = ((1 - starRingEnd ℂ a * a) /
            ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) *
          (s₁ z * starRingEnd ℂ (s₁ ζ)) := by rw [hqq_conj, one_mul, hsm_prod]
  have hd_ζ_conj : 1 - a * starRingEnd ℂ (φ₁ ζ) ≠ 0 := by
    have h := congrArg (starRingEnd ℂ) (a₁ := 1 - starRingEnd ℂ a * φ₁ ζ) (a₂ := 0)
    intro h0
    apply hden ζ hζ
    have hc := congrArg (starRingEnd ℂ) h0
    simpa using hc
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj', hu]; norm_num
  have h1_sub_T : 1 - φ₂ z * starRingEnd ℂ (φ₂ ζ) =
      ((1 - starRingEnd ℂ a * a) * (1 - φ₁ z * starRingEnd ℂ (φ₁ ζ))) /
        ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ))) := by
    rw [hφ₂_eq z hz, hφ₂_eq ζ hζ]
    dsimp [T]
    simp only [map_mul, map_div₀, map_sub, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hlhs : 1 - u * ((φ₁ z - a) / (1 - starRingEnd ℂ a * φ₁ z)) *
        (starRingEnd ℂ u * ((starRingEnd ℂ (φ₁ ζ) - starRingEnd ℂ a) /
          (1 - a * starRingEnd ℂ (φ₁ ζ)))) =
        1 - ((φ₁ z - a) * (starRingEnd ℂ (φ₁ ζ) - starRingEnd ℂ a)) /
          ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ))) := by
      calc _ = 1 - (u * starRingEnd ℂ u) *
            (((φ₁ z - a) * (starRingEnd ℂ (φ₁ ζ) - starRingEnd ℂ a)) /
              ((1 - starRingEnd ℂ a * φ₁ z) * (1 - a * starRingEnd ℂ (φ₁ ζ)))) := by
            field_simp [hden z hz, hd_ζ_conj]
        _ = _ := by rw [hu_conj, one_mul]
    rw [hlhs, one_sub_div (mul_ne_zero (hden z hz) hd_ζ_conj)]
    congr 1; ring
  have ha_nz : 1 - starRingEnd ℂ a * a ≠ 0 := by
    rw [mul_comm, Complex.mul_conj']
    exact_mod_cast (sub_pos.mpr (by nlinarith [norm_nonneg a, ha])).ne'
  have h1_φ₁_nz : 1 - φ₁ z * starRingEnd ℂ (φ₁ ζ) ≠ 0 := fun h0 ↦ by
    have h1 : ‖φ₁ z * starRingEnd ℂ (φ₁ ζ)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg (φ₁ z), norm_nonneg (φ₁ ζ),
      mem_ball_zero_iff.mp (hφ₁b.mapsTo hz), mem_ball_zero_iff.mp (hφ₁b.mapsTo hζ)]
  rw [h1_sub_T, hs₂_prod]
  field_simp [hden z hz, hd_ζ_conj, ha_nz, h1_φ₁_nz]

/-- **Exact conformal invariance of Bremermann's kernel** (`main.tex:796-797`):
on any open connected factor domains $\Omega_k$, `genPolydiscSzegoKernel φ s z ζ` is completely
independent of both the conformal mappings $\varphi_k : \Omega_k \to \mathbf{U}$ and the
holomorphic square-root branches $s_k$ of $\varphi_k'$. -/
theorem genPolydiscSzegoKernel_congr {n : ℕ} {Ω : Fin n → Set ℂ}
    (hΩ : ∀ k, IsOpen (Ω k)) (hconn : ∀ k, IsPreconnected (Ω k))
    {φ₁ s₁ φ₂ s₂ : Fin n → ℂ → ℂ}
    (hφ₁ : ∀ k, IsConformalDiskMap (Ω k) (φ₁ k))
    (hφ₂ : ∀ k, IsConformalDiskMap (Ω k) (φ₂ k))
    (hs₁d : ∀ k, DifferentiableOn ℂ (s₁ k) (Ω k))
    (hs₁sq : ∀ k, ∀ x ∈ Ω k, s₁ k x ^ 2 = deriv (φ₁ k) x)
    (hs₂d : ∀ k, DifferentiableOn ℂ (s₂ k) (Ω k))
    (hs₂sq : ∀ k, ∀ x ∈ Ω k, s₂ k x ^ 2 = deriv (φ₂ k) x)
    {z ζ : Fin n → ℂ} (hz : z ∈ genPolydisc Ω) (hζ : ζ ∈ genPolydisc Ω) :
    genPolydiscSzegoKernel φ₁ s₁ z ζ = genPolydiscSzegoKernel φ₂ s₂ z ζ := by
  simp only [genPolydiscSzegoKernel_def, polydiscSzegoKernel_def, prodConformalMap_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (szegoFactor_congr_one (hΩ k) (hconn k) (hφ₁ k) (hφ₂ k) (hs₁d k) (hs₁sq k)
    (hs₂d k) (hs₂sq k) (mem_genPolydisc_iff.mp hz k) (mem_genPolydisc_iff.mp hζ k)).symm

/-- Canonical Warschawski realization of Bremermann's kernel $K_{\Omega^n}(z, \zeta)$ using
`M : ∀ k, WarschawskiRiemannMap (Ω k)`. -/
def warschawskiSzegoKernel {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) (z ζ : Fin n → ℂ) : ℂ :=
  genPolydiscSzegoKernel (fun k ↦ (M k).invMap)
    (fun k x ↦ (M k).derivRpow (-1 / 2) ((M k).invMap x)) z ζ

theorem warschawskiSzegoKernel_def {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) (z ζ : Fin n → ℂ) :
    warschawskiSzegoKernel M z ζ =
      genPolydiscSzegoKernel (fun k ↦ (M k).invMap)
        (fun k x ↦ (M k).derivRpow (-1 / 2) ((M k).invMap x)) z ζ := by
  rfl

theorem warschawskiSzegoKernel_eq_genPolydiscSzegoKernel {n : ℕ} {Ω : Fin n → Set ℂ}
    (hΩ : ∀ k, IsOpen (Ω k)) (hconn : ∀ k, IsPreconnected (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ s : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    (hsd : ∀ k, DifferentiableOn ℂ (s k) (Ω k))
    (hssq : ∀ k, ∀ x ∈ Ω k, s k x ^ 2 = deriv (φ k) x)
    {z ζ : Fin n → ℂ} (hz : z ∈ genPolydisc Ω) (hζ : ζ ∈ genPolydisc Ω) :
    warschawskiSzegoKernel M z ζ = genPolydiscSzegoKernel φ s z ζ := by
  refine genPolydiscSzegoKernel_congr hΩ hconn
    (fun k ↦ (M k).isConformalDiskMap_invMap) hφ (fun k ↦ ?_) (fun k x hx ↦ ?_) hsd hssq hz hζ
  · exact ((M k).differentiableOn_derivRpow (-1 / 2)).comp
      (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).1
      (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
  · have hw : (M k).invMap x ∈ ball (0 : ℂ) 1 :=
      (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo hx
    have hinv_eq : ∀ y ∈ Ω k, (M k).invMap y = Function.invFunOn (M k).map (ball (0 : ℂ) 1) y :=
      fun y hy ↦ by
        obtain ⟨w, hw', rfl⟩ := (M k).bijOn_ball.surjOn hy
        rw [(M k).leftInvOn_invMap (ball_subset_closedBall hw'),
          (M k).bijOn_ball.injOn.leftInvOn_invFunOn hw']
    have hd_inv : deriv (M k).invMap x = (deriv (M k).map ((M k).invMap x))⁻¹ := by
      have hd0 := TauCeti.hasDerivAt_invFunOn (M k).differentiableOn_map isOpen_ball
        (M k).bijOn_ball.injOn hw
      rw [(M k).rightInvOn_invMap (subset_closure hx)] at hd0
      exact (hd0.congr_of_eventuallyEq (by
        filter_upwards [(hΩ k).mem_nhds hx] with y hy; exact hinv_eq y hy)).deriv
    rw [(M k).derivRpow_def, sq, ← Complex.exp_add,
      show ((-1 / 2 : ℝ) : ℂ) * (M k).logDeriv ((M k).invMap x) +
          ((-1 / 2 : ℝ) : ℂ) * (M k).logDeriv ((M k).invMap x) =
        -(M k).logDeriv ((M k).invMap x) by push_cast; ring,
      Complex.exp_neg, (M k).exp_logDeriv _ (ball_subset_closedBall hw),
      (M k).derivExt_eq_deriv _ hw, hd_inv]

/-- **Bremermann's reproducing property on $E^2(\Omega^n)$** (`main.tex:789-796`):
for any $C^{1,\alpha}$ generalized polydisc $\Omega^n$ and $f$ with conformal pullback
$g(w) = f(\Psi(w)) \prod_k \psi_k'(w_k)^{1/2} \in H^2(\mathbf{U}^n)$, integrating
$\overline{K_{\Omega^n}(\cdot, \zeta)} f^*$ over $\partial \Omega^n$ reproduces $f(\zeta)$. -/
theorem integral_genPolydiscBoundaryMeasure_warschawskiSzegoKernel {n : ℕ} {α : ℝ}
    {Ω : Fin n → Set ℂ} (hα0 : 0 < α) (hα1 : α < 1)
    (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (genPolydisc Ω))
    (hb : SatisfiesPolydiscHardyBound 2 n (fun w ↦
      f (prodConformalMap (fun k ↦ (M k).map) w) *
        ∏ k : Fin n, (M k).derivRpow (1 / 2) (w k)))
    {ζ : Fin n → ℂ} (hζ : ζ ∈ genPolydisc Ω) :
    let fStar : (Fin n → ℂ) → ℂ := fun z ↦
      limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦
        f (fun k ↦ (M k).map ((r : ℂ) * (M k).invMap (z k))))
    ∫ z, starRingEnd ℂ (warschawskiSzegoKernel M z ζ) * fStar z
      ∂genPolydiscBoundaryMeasure hα0 hα1 hΩ = f ζ := by
  intro fStar
  have hd : DifferentiableOn ℂ (fun w : Fin n → ℂ ↦
      f (prodConformalMap (fun k ↦ (M k).map) w) *
        ∏ k : Fin n, (M k).derivRpow (1 / 2) (w k)) (unitPolydisc n) :=
    (hf.comp (genPolydisc_ball_zero_one n ▸
        differentiableOn_prodConformalMap fun k ↦ (M k).differentiableOn_map)
      (genPolydisc_ball_zero_one n ▸
        (bijOn_prodConformalMap fun k ↦ (M k).bijOn_ball).mapsTo)).mul
      (differentiableOn_finset_prod fun k _ ↦
        ((M k).differentiableOn_derivRpow (1 / 2)).comp (differentiable_apply k).differentiableOn
          fun _ hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k))
  let g : PolydiscHardy 2 n := PolydiscHardy.mkOfDifferentiableOn _ hd hb
  let F : (Fin n → AddCircle (1 : ℝ)) → (Fin n → ℂ) :=
    fun θ k ↦ (M k).map (circleChar (θ k))
  have hFc : Continuous F :=
    continuous_pi fun k ↦ (M k).continuousOn_map.comp_continuous
      (continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleChar]
  have hFinj : Function.Injective F := fun θ₁ θ₂ h ↦ funext fun k ↦
    AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
      rw [← circleChar_eq_toCircle, ← circleChar_eq_toCircle]
      exact (M k).injOn_closedBall (by rw [mem_closedBall_zero_iff, norm_circleChar])
        (by rw [mem_closedBall_zero_iff, norm_circleChar]) (congrFun h k)
  have hemb : MeasurableEmbedding F :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hFc hFinj
      fun s hs ↦ (hs.isCompact.image hFc).isClosed).measurableEmbedding
  rw [genPolydiscBoundaryMeasure_eq_map_torus hα0 hα1 hΩ M, hemb.integral_map]
  let wNN : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0 :=
    fun θ ↦ ∏ k : Fin n, ‖(M k).derivExt (circleChar (θ k))‖₊
  have hw_meas : Measurable wNN := Finset.measurable_prod Finset.univ fun k _ ↦
    (((M k).continuousOn_derivExt.comp_continuous
      (continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        dsimp only [Function.comp_apply]
        rw [mem_closedBall_zero_iff, norm_circleChar]).nnNorm).measurable
  have hcoe : (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ∏ k : Fin n, ‖(M k).derivExt (circleChar (θ k))‖ₑ) =
      fun θ ↦ (wNN θ : ℝ≥0∞) := funext fun _ ↦ (map_prod ENNReal.ofNNRealHom _ Finset.univ).symm
  rw [hcoe, integral_withDensity_eq_integral_smul hw_meas]
  simp_rw [NNReal.smul_def]
  let η : Fin n → ℂ := fun k ↦ (M k).invMap (ζ k)
  have hη : η ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun k ↦
    mem_ball_zero_iff.mp
      ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
        (mem_genPolydisc_iff.mp hζ k))
  have hrep := inner_polydiscSzegoKernelVec_eq hη g
  rw [inner_eq_integral_radialBoundaryValue] at hrep
  have hK_bdy : ∀ θ : Fin n → AddCircle (1 : ℝ),
      radialBoundaryValue (polydiscSzegoKernelVec n hη) θ =
        polydiscSzegoKernel n (torusPoint θ) η := fun θ ↦ by
    refine hasRadialLimit_of_continuousOn_closedBall (polydiscSzegoKernelVec n hη)
      (G := fun w ↦ polydiscSzegoKernel n w η) ?_
      (fun w hw ↦ polydiscSzegoKernelVec_apply_of_mem n hη hw) θ
    rw [funext fun w ↦ polydiscSzegoKernel_def n w η]
    exact continuousOn_finset_prod_bp Finset.univ fun k _ ↦ (continuousOn_const.sub
      ((continuous_apply k).continuousOn.mul continuousOn_const)).inv₀ fun w hw h0 ↦ by
        have h1 : ‖w k * starRingEnd ℂ (η k)‖ = 1 := by
          simp only [Pi.sub_apply, Pi.mul_apply] at h0
          rw [← sub_eq_zero.mp h0, norm_one]
        rw [norm_mul, Complex.norm_conj] at h1
        nlinarith [norm_nonneg (w k), norm_nonneg (η k),
          mem_closedBall_zero_iff.mp (mem_univ_pi.mp hw k), mem_unitPolydisc_iff.mp hη k]
  have hg_η : g η = f ζ * ∏ k : Fin n, (M k).derivRpow (1 / 2) (η k) := by
    dsimp [g]
    rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hη]
    congr 1; congr 1; ext k
    rw [prodConformalMap_apply]
    exact (M k).rightInvOn_invMap (subset_closure (mem_genPolydisc_iff.mp hζ k))
  have hprod_nz : (∏ k : Fin n, (M k).derivRpow (-1 / 2) (η k)) *
      (∏ k : Fin n, (M k).derivRpow (1 / 2) (η k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [(M k).derivRpow_def, (M k).derivRpow_def, ← Complex.exp_add]
    have h0 : ((-1 / 2 : ℝ) : ℂ) * (M k).logDeriv (η k) +
        ((1 / 2 : ℝ) : ℂ) * (M k).logDeriv (η k) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hint_eq : ∫ θ, (wNN θ : ℝ) •
        (starRingEnd ℂ (warschawskiSzegoKernel M (F θ) ζ) * fStar (F θ))
      ∂polydiscTorusMeasure n =
      (∏ k : Fin n, (M k).derivRpow (-1 / 2) (η k)) *
        ∫ θ, starRingEnd ℂ (radialBoundaryValue (polydiscSzegoKernelVec n hη) θ) *
          radialBoundaryValue g θ ∂polydiscTorusMeasure n := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_hasRadialLimit g] with θ hθ
    have hcc : ∀ k, circleChar (θ k) ∈ closedBall (0 : ℂ) 1 := fun k ↦ by
      rw [mem_closedBall_zero_iff, norm_circleChar]
    have hs_lim : Tendsto (fun r : ℝ ↦ ∏ k : Fin n,
        (M k).derivRpow (1 / 2) ((r : ℂ) * circleChar (θ k)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k)))) := by
      have hc : ContinuousOn (fun r : ℝ ↦ ∏ k : Fin n,
          (M k).derivRpow (1 / 2) ((r : ℂ) * circleChar (θ k))) (Icc 0 1) :=
        continuousOn_finset_prod_bp Finset.univ fun k _ ↦
          ((M k).continuousOn_derivRpow (1 / 2)).comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr ↦ by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
      simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using
        (hc.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
            Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self⟩)
    have hp_nz : (∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _
    have hf_lim : Tendsto (fun r : ℝ ↦ f (fun k ↦ (M k).map ((r : ℂ) * circleChar (θ k))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (radialBoundaryValue g θ /
          ∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k)))) := by
      refine (hθ.div hs_lim hp_nz).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      dsimp only [Pi.div_apply, g]
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
      have harg : prodConformalMap (fun k ↦ (M k).map)
          (polydiscRadialPoint (fun _ ↦ r) θ) =
          fun k ↦ (M k).map ((r : ℂ) * circleChar (θ k)) := by
        ext k; rw [prodConformalMap_apply, polydiscRadialPoint_apply,
          ← PolydiscHardyCore.circleChar_def]
      have hpr : (∏ k : Fin n, (M k).derivRpow (1 / 2) (polydiscRadialPoint (fun _ ↦ r) θ k)) =
          ∏ k : Fin n, (M k).derivRpow (1 / 2) ((r : ℂ) * circleChar (θ k)) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def]
      rw [harg, hpr, mul_div_cancel_right₀ _
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _)]
    have hfStar_val : fStar (F θ) =
        radialBoundaryValue g θ /
          ∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k)) := by
      dsimp [fStar, F]
      simp_rw [fun k ↦ (M k).leftInvOn_invMap (hcc k)]
      exact hf_lim.limUnder_eq
    have hinv_F : prodConformalMap (fun k ↦ (M k).invMap) (F θ) = torusPoint θ := by
      ext k; rw [prodConformalMap_apply]
      dsimp only [F]
      rw [(M k).leftInvOn_invMap (hcc k), torusPoint_apply]
    -- Check the algebraic cancellation on each factor `k : Fin n`:
    have hfac_cancel : ((wNN θ : ℝ) : ℂ) *
        starRingEnd ℂ (∏ k : Fin n, (M k).derivRpow (-1 / 2) (circleChar (θ k)) *
          starRingEnd ℂ ((M k).derivRpow (-1 / 2) (η k))) /
        (∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k))) =
        ∏ k : Fin n, (M k).derivRpow (-1 / 2) (η k) := by
      have hw_coe : ((wNN θ : ℝ) : ℂ) =
          ∏ k : Fin n, ((‖(M k).derivExt (circleChar (θ k))‖ : ℝ) : ℂ) := by
        simp [wNN, NNReal.coe_prod, Complex.ofReal_prod]
      rw [hw_coe, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      -- `‖derivExt‖ * conj (derivRpow (-1/2)) / derivRpow (1/2) = 1`:
      have hunit : ((‖(M k).derivExt (circleChar (θ k))‖ : ℝ) : ℂ) *
          starRingEnd ℂ ((M k).derivRpow (-1 / 2) (circleChar (θ k))) =
          (M k).derivRpow (1 / 2) (circleChar (θ k)) := by
        have hnorm_half : ((‖(M k).derivExt (circleChar (θ k))‖ : ℝ) : ℂ) =
            ((M k).derivRpow (1 / 2) (circleChar (θ k)) *
              starRingEnd ℂ ((M k).derivRpow (1 / 2) (circleChar (θ k)))) := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow,
            (M k).norm_derivRpow (1 / 2) (hcc k)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        rw [hnorm_half]
        have hprod1 : (M k).derivRpow (1 / 2) (circleChar (θ k)) *
            (M k).derivRpow (-1 / 2) (circleChar (θ k)) = 1 := by
          rw [(M k).derivRpow_def, (M k).derivRpow_def, ← Complex.exp_add]
          have h0 : ((1 / 2 : ℝ) : ℂ) * (M k).logDeriv (circleChar (θ k)) +
              ((-1 / 2 : ℝ) : ℂ) * (M k).logDeriv (circleChar (θ k)) = 0 := by push_cast; ring
          rw [h0, Complex.exp_zero]
        have hconj1 := congrArg (starRingEnd ℂ) hprod1
        rw [map_mul, map_one] at hconj1
        calc (M k).derivRpow (1 / 2) (circleChar (θ k)) *
              starRingEnd ℂ ((M k).derivRpow (1 / 2) (circleChar (θ k))) *
              starRingEnd ℂ ((M k).derivRpow (-1 / 2) (circleChar (θ k)))
            = (M k).derivRpow (1 / 2) (circleChar (θ k)) *
                (starRingEnd ℂ ((M k).derivRpow (1 / 2) (circleChar (θ k))) *
                  starRingEnd ℂ ((M k).derivRpow (-1 / 2) (circleChar (θ k)))) := by ring
          _ = (M k).derivRpow (1 / 2) (circleChar (θ k)) := by rw [hconj1, mul_one]
      calc ((‖(M k).derivExt (circleChar (θ k))‖ : ℝ) : ℂ) *
            (starRingEnd ℂ ((M k).derivRpow (-1 / 2) (circleChar (θ k))) *
              (M k).derivRpow (-1 / 2) (η k)) /
            (M k).derivRpow (1 / 2) (circleChar (θ k))
          = (((‖(M k).derivExt (circleChar (θ k))‖ : ℝ) : ℂ) *
              starRingEnd ℂ ((M k).derivRpow (-1 / 2) (circleChar (θ k))) /
              (M k).derivRpow (1 / 2) (circleChar (θ k))) *
            (M k).derivRpow (-1 / 2) (η k) := by ring
        _ = (M k).derivRpow (-1 / 2) (η k) := by
            rw [hunit, div_self ((M k).derivRpow_ne_zero _ _), one_mul]
    have hη_eq : prodConformalMap (fun k ↦ (M k).invMap) ζ = η := by
      ext k; exact prodConformalMap_apply _ _ k
    rw [Complex.real_smul, warschawskiSzegoKernel_def, genPolydiscSzegoKernel_def,
      hinv_F, hη_eq,
      map_mul, hK_bdy θ, hfStar_val]
    have hinv_F_coord : (∏ k : Fin n,
          (M k).derivRpow (-1 / 2) ((M k).invMap (F θ k)) *
            starRingEnd ℂ ((M k).derivRpow (-1 / 2) ((M k).invMap (ζ k)))) =
        ∏ k : Fin n, (M k).derivRpow (-1 / 2) (circleChar (θ k)) *
          starRingEnd ℂ ((M k).derivRpow (-1 / 2) (η k)) :=
      Finset.prod_congr rfl fun k _ ↦ by
        dsimp [F, η]; rw [(M k).leftInvOn_invMap (hcc k)]
    rw [hinv_F_coord]
    calc ((wNN θ : ℝ) : ℂ) *
          (starRingEnd ℂ (polydiscSzegoKernel n (torusPoint θ) η) *
            starRingEnd ℂ (∏ k : Fin n, (M k).derivRpow (-1 / 2) (circleChar (θ k)) *
              starRingEnd ℂ ((M k).derivRpow (-1 / 2) (η k))) *
            (radialBoundaryValue g θ /
              ∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k))))
        = (((wNN θ : ℝ) : ℂ) *
            starRingEnd ℂ (∏ k : Fin n, (M k).derivRpow (-1 / 2) (circleChar (θ k)) *
              starRingEnd ℂ ((M k).derivRpow (-1 / 2) (η k))) /
            (∏ k : Fin n, (M k).derivRpow (1 / 2) (circleChar (θ k)))) *
          (starRingEnd ℂ (polydiscSzegoKernel n (torusPoint θ) η) * radialBoundaryValue g θ) := by
          ring
      _ = (∏ k : Fin n, (M k).derivRpow (-1 / 2) (η k)) *
          (starRingEnd ℂ (polydiscSzegoKernel n (torusPoint θ) η) * radialBoundaryValue g θ) := by
          rw [hfac_cancel]
  rw [hint_eq, hrep, hg_η, ← mul_assoc, mul_comm _ (f ζ), mul_assoc, hprod_nz, mul_one]

/-- **Poincaré metric density** $\lambda_{\Omega^n}(z)$ on $\Omega^n$ (`main.tex:820-822`):
$$\lambda_{\Omega^n}(z) = K_n(\Phi(z), \Phi(z)) \prod_{k=1}^n |\varphi_k'(z_k)|.$$ -/
def genPolydiscPoincareMetric {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) : ℝ :=
  (polydiscSzegoKernel n (prodConformalMap φ z) (prodConformalMap φ z)).re *
    ∏ k : Fin n, ‖deriv (φ k) (z k)‖

theorem genPolydiscPoincareMetric_def {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) :
    genPolydiscPoincareMetric φ z =
      (polydiscSzegoKernel n (prodConformalMap φ z) (prodConformalMap φ z)).re *
        ∏ k : Fin n, ‖deriv (φ k) (z k)‖ := by rfl

/-- Closed product formula $\lambda_{\Omega^n}(z) = \prod_{k=1}^n (1 - |\varphi_k(z_k)|^2)^{-1}
|\varphi_k'(z_k)|$. -/
theorem genPolydiscPoincareMetric_eq_prod {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) :
    genPolydiscPoincareMetric φ z =
      ∏ k : Fin n, (1 - ‖φ k (z k)‖ ^ 2)⁻¹ * ‖deriv (φ k) (z k)‖ := by
  rw [genPolydiscPoincareMetric_def, Finset.prod_mul_distrib]
  congr 1
  have hdiag : polydiscSzegoKernel n (prodConformalMap φ z) (prodConformalMap φ z) =
      ((∏ k : Fin n, (1 - ‖φ k (z k)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [polydiscSzegoKernel_def, prodConformalMap_apply, Complex.ofReal_prod,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Complex.mul_conj']
  rw [hdiag, Complex.ofReal_re]

/-- Strict positivity $\lambda_{\Omega^n}(z) > 0$ on $\Omega^n$. -/
theorem genPolydiscPoincareMetric_pos {n : ℕ} {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    {φ : Fin n → ℂ → ℂ} (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    {z : Fin n → ℂ} (hz : z ∈ genPolydisc Ω) :
    0 < genPolydiscPoincareMetric φ z := by
  rw [genPolydiscPoincareMetric_eq_prod]
  refine Finset.prod_pos fun k _ ↦ mul_pos (inv_pos.mpr ?_)
    (norm_pos_iff.mpr ((hφ k).deriv_ne_zero (hΩ k) (mem_genPolydisc_iff.mp hz k)))
  have hw : ‖φ k (z k)‖ < 1 :=
    mem_ball_zero_iff.mp ((isConformalDiskMap_iff.mp (hφ k)).2.mapsTo
      (mem_genPolydisc_iff.mp hz k))
  nlinarith [norm_nonneg (φ k (z k))]

/-- **Exact conformal invariance of the Poincaré metric** (`main.tex:821-822`):
$\lambda_{\Omega^n}(z)$ does not depend on the choice of conformal mappings
$\varphi_k : \Omega_k \to \mathbf{U}$. -/
theorem genPolydiscPoincareMetric_congr {n : ℕ} {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    {φ₁ φ₂ : Fin n → ℂ → ℂ}
    (hφ₁ : ∀ k, IsConformalDiskMap (Ω k) (φ₁ k))
    (hφ₂ : ∀ k, IsConformalDiskMap (Ω k) (φ₂ k))
    {z : Fin n → ℂ} (hz : z ∈ genPolydisc Ω) :
    genPolydiscPoincareMetric φ₁ z = genPolydiscPoincareMetric φ₂ z := by
  simp only [genPolydiscPoincareMetric_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hzk : z k ∈ Ω k := mem_genPolydisc_iff.mp hz k
  obtain ⟨hφ₁d, hφ₁b⟩ := isConformalDiskMap_iff.mp (hφ₁ k)
  obtain ⟨hφ₂d, hφ₂b⟩ := isConformalDiskMap_iff.mp (hφ₂ k)
  let ψ₁ := Function.invFunOn (φ₁ k) (Ω k)
  let ψ₂ := Function.invFunOn (φ₂ k) (Ω k)
  obtain ⟨u₀, a₀, -, hTeq⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hφ₂d.comp ((hφ₁ k).differentiableOn_invFunOn (hΩ k)) (hφ₁ k).bijOn_invFunOn.mapsTo)
    (hφ₁d.comp ((hφ₂ k).differentiableOn_invFunOn (hΩ k)) (hφ₂ k).bijOn_invFunOn.mapsTo)
    (hφ₂b.mapsTo.comp (hφ₁ k).bijOn_invFunOn.mapsTo)
    (hφ₁b.mapsTo.comp (hφ₂ k).bijOn_invFunOn.mapsTo)
    (fun w hw ↦ by
      simp only [Function.comp_apply]
      rw [hφ₂b.injOn.leftInvOn_invFunOn ((hφ₁ k).bijOn_invFunOn.mapsTo hw),
        hφ₁b.surjOn.rightInvOn_invFunOn hw])
    (fun w hw ↦ by
      simp only [Function.comp_apply]
      rw [hφ₁b.injOn.leftInvOn_invFunOn ((hφ₂ k).bijOn_invFunOn.mapsTo hw),
        hφ₂b.surjOn.rightInvOn_invFunOn hw])
  let u : ℂ := u₀; let a : ℂ := a₀
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have ha : ‖a‖ < 1 := a₀.norm_lt_one
  let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
  have hφ₂_eq : ∀ x ∈ Ω k, φ₂ k x = T (φ₁ k x) := fun x hx ↦ by
    have h := hTeq (Complex.UnitDisc.mk (φ₁ k x) (mem_ball_zero_iff.mp (hφ₁b.mapsTo hx)))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h
    simpa only [Function.comp_apply, Complex.UnitDisc.coe_mk,
      hφ₁b.injOn.leftInvOn_invFunOn hx] using h
  set w := φ₁ k (z k)
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp (hφ₁b.mapsTo hzk)
  have hden : 1 - starRingEnd ℂ a * w ≠ 0 := fun h0 ↦ by
    have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  have hder : deriv (φ₂ k) (z k) =
      u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2) * deriv (φ₁ k) (z k) := by
    have hdT := (TauCeti.hasDerivAt_unitDiscMoebiusFormula a w hden).const_mul u
    exact ((hdT.comp (z k) (hφ₁d.differentiableAt ((hΩ k).mem_nhds hzk)).hasDerivAt)
      |>.congr_of_eventuallyEq
        (by filter_upwards [(hΩ k).mem_nhds hzk] with y hy; exact hφ₂_eq y hy)).deriv
  -- Schwarz–Pick identity `1 - ‖T w‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - conj a * w‖ ^ 2`:
  have hT_norm_sq : 1 - ‖T w‖ ^ 2 =
      ((1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖1 - starRingEnd ℂ a * w‖ ^ 2 := by
    dsimp [T]
    rw [norm_mul, hu, one_mul, norm_div, div_pow]
    have hden_sq_pos : 0 < ‖1 - starRingEnd ℂ a * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
    rw [eq_div_iff hden_sq_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden_sq_pos.ne']
    have h1 : ∀ c : ℂ, ‖c‖ ^ 2 = (c * starRingEnd ℂ c).re := fun c ↦ by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsub_eq : (1 - starRingEnd ℂ a * w) * starRingEnd ℂ (1 - starRingEnd ℂ a * w) -
        (w - a) * starRingEnd ℂ (w - a) =
        (1 - a * starRingEnd ℂ a) * (1 - w * starRingEnd ℂ w) := by
      simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [h1 (1 - starRingEnd ℂ a * w), h1 (w - a), h1 a, h1 w, ← Complex.sub_re, hsub_eq]
    simp only [Complex.mul_conj', ← Complex.ofReal_pow]
    norm_cast
  have hnum_a : ‖1 - starRingEnd ℂ a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg a, ha])]
  rw [hφ₂_eq (z k) hzk, hT_norm_sq, hder, norm_mul, norm_mul, hu, one_mul, norm_div,
    hnum_a, norm_pow]
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a, ha]
  have hw1 : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
  have hd1 : ‖1 - starRingEnd ℂ a * w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  field_simp [ha1, hw1, hd1]

end BremermannAndPoincare

end Papers.arxiv_1105_4374

end
