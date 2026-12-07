/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v3, https://arxiv.org/abs/1105.4374v3. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.KelloggWarschawski.Basic
public import Papers.arxiv_1105_4374.Defs

import PaperLib.Analysis.Complex.KelloggWarschawski.BiLipschitz
import PaperLib.Analysis.Complex.KelloggWarschawski.BoundaryLift
import PaperLib.Analysis.Complex.KelloggWarschawski.DerivBounds
import PaperLib.Analysis.Complex.KelloggWarschawski.InteriorBase
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Generalized Polydiscs, Conformal Product Maps, and Smooth Boundary Measures

Formalizes the geometric and distinguished-boundary measure foundations of Remark 2.6
(`main.tex`, lines 762–788) from Marković's `arXiv:1105.4374v3`:

1. **Generalized polydiscs, distinguished boundary, and conformal product maps**:
   `genPolydisc`, `distinguishedBoundary`, `IsConformalDiskMap`, `prodConformalMap`, and
   Carathéodory–Warschawski maps `WarschawskiRiemannMap` on $C^{1,\alpha}$ Jordan domains.
2. **Smooth boundary reparametrization and distinguished-boundary arc-length measure**:
   `weightedCircleMeasure_eq_curveArcLengthMeasure`, `warschawskiBoundaryMeasure`,
   `lintegral_unitDiscAutomorphism_circleChar`, and `genPolydiscBoundaryMeasure` (independent
   of the Carathéodory–Riemann map and equal to $(2\pi)^{-n} |dz_1| \cdots |dz_n|$ along $C^1$
   regular $2\pi$-periodic Jordan curves).

## Main declarations

* `genPolydisc`, `distinguishedBoundary`, `IsConformalDiskMap`, `prodConformalMap`,
  `WarschawskiRiemannMap`, `warschawskiRiemannMapOfCkHolder`.
* `weightedCircleMeasure_eq_curveArcLengthMeasure`, `warschawskiBoundaryMeasure`,
  `lintegral_unitDiscAutomorphism_circleChar`, `genPolydiscBoundaryMeasure`,
  `genPolydiscBoundaryMeasure_eq_map_torus`, `genPolydiscBoundaryMeasure_eq_map_arcLength`,
  `integral_genPolydiscBoundaryMeasure_eq_torus`,
  `integral_genPolydiscBoundaryMeasure_eq_arcLength`,
  `ae_mem_distinguishedBoundary_genPolydiscBoundaryMeasure`.

## Source correspondence

* `main.tex` (Remark 2.6, lines 762–788).

## Formalization notes

None for the geometric and boundary-measure results in this module (the norm-equality
discrepancy on non-unit discs in lines 779–781 is formalized in `DomainSmirnov`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 1: Generalized Polydiscs, Product Biholomorphisms, and Warschawski Maps -/

section GeneralizedPolydiscGeometry

/-- The generalized polydisc $\Omega^n = \prod_{k=1}^n \Omega_k \subseteq \mathbb{C}^n$. -/
def genPolydisc {n : ℕ} (Ω : Fin n → Set ℂ) : Set (Fin n → ℂ) := Set.univ.pi Ω

theorem genPolydisc_def {n : ℕ} (Ω : Fin n → Set ℂ) : genPolydisc Ω = Set.univ.pi Ω := by rfl

@[simp, grind =]
theorem mem_genPolydisc_iff {n : ℕ} {Ω : Fin n → Set ℂ} {z : Fin n → ℂ} :
    z ∈ genPolydisc Ω ↔ ∀ k : Fin n, z k ∈ Ω k := by simp [genPolydisc]

@[simp]
theorem genPolydisc_ball_zero_one (n : ℕ) :
    genPolydisc (fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1) = unitPolydisc n := by
  ext z; simp [genPolydisc]

theorem isOpen_genPolydisc {n : ℕ} {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k)) :
    IsOpen (genPolydisc Ω) := isOpen_set_pi Set.finite_univ fun k _ ↦ hΩ k

theorem measurableSet_genPolydisc {n : ℕ} {Ω : Fin n → Set ℂ} (hΩ : ∀ k, MeasurableSet (Ω k)) :
    MeasurableSet (genPolydisc Ω) := MeasurableSet.univ_pi hΩ

theorem isPreconnected_genPolydisc {n : ℕ} {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsPreconnected (Ω k)) :
    IsPreconnected (genPolydisc Ω) := isPreconnected_univ_pi hΩ

/-- The distinguished boundary $\partial \Omega^n = \prod_{k=1}^n \partial \Omega_k$. -/
def distinguishedBoundary {n : ℕ} (Ω : Fin n → Set ℂ) : Set (Fin n → ℂ) :=
  Set.univ.pi fun k ↦ frontier (Ω k)

theorem distinguishedBoundary_def {n : ℕ} (Ω : Fin n → Set ℂ) :
    distinguishedBoundary Ω = Set.univ.pi fun k ↦ frontier (Ω k) := by rfl

@[simp, grind =]
theorem mem_distinguishedBoundary_iff {n : ℕ} {Ω : Fin n → Set ℂ} {z : Fin n → ℂ} :
    z ∈ distinguishedBoundary Ω ↔ ∀ k : Fin n, z k ∈ frontier (Ω k) := by
  simp [distinguishedBoundary]

@[simp]
theorem distinguishedBoundary_ball_zero_one (n : ℕ) :
    distinguishedBoundary (fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1) = polydiscTorus n := by
  ext z; simp [distinguishedBoundary, frontier_ball (0 : ℂ) one_ne_zero]

/-- A conformal bijection $\varphi : \Omega \to \mathbf{U}$ from $\Omega$ onto `ball 0 1`. -/
def IsConformalDiskMap (Ω : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ Ω ∧ Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1)

theorem isConformalDiskMap_def (Ω : Set ℂ) (φ : ℂ → ℂ) :
    IsConformalDiskMap Ω φ ↔ DifferentiableOn ℂ φ Ω ∧ Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1) := by
  rfl

@[simp, grind =]
theorem isConformalDiskMap_iff {Ω : Set ℂ} {φ : ℂ → ℂ} :
    IsConformalDiskMap Ω φ ↔ DifferentiableOn ℂ φ Ω ∧ Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1) := by
  rfl

theorem IsConformalDiskMap.deriv_ne_zero {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ : IsConformalDiskMap Ω φ) (hΩ : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω) : deriv φ z ≠ 0 := by
  have hcomp := (TauCeti.hasDerivAt_invFunOn hφ.1 hΩ hφ.2.injOn hz).comp z
    (hφ.1.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have hid : HasDerivAt (Function.invFunOn φ Ω ∘ φ) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
    (by filter_upwards [hΩ.mem_nhds hz] with w hw; exact hφ.2.injOn.leftInvOn_invFunOn hw)
  have hmul : (deriv φ z)⁻¹ * deriv φ z = 1 := hcomp.unique hid
  intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul

theorem IsConformalDiskMap.differentiableOn_invFunOn {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ : IsConformalDiskMap Ω φ) (hΩ : IsOpen Ω) :
    DifferentiableOn ℂ (Function.invFunOn φ Ω) (Metric.ball (0 : ℂ) 1) := by
  have h := DifferentiableOn.invFunOn hφ.1 hΩ hφ.2.injOn; rwa [hφ.2.image_eq] at h

theorem IsConformalDiskMap.bijOn_invFunOn {Ω : Set ℂ} {φ : ℂ → ℂ} (hφ : IsConformalDiskMap Ω φ) :
    Set.BijOn (Function.invFunOn φ Ω) (Metric.ball (0 : ℂ) 1) Ω :=
  hφ.2.symm ⟨hφ.2.surjOn.rightInvOn_invFunOn, hφ.2.injOn.leftInvOn_invFunOn⟩

theorem IsConformalDiskMap.deriv_invFunOn {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ : IsConformalDiskMap Ω φ) (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (Function.invFunOn φ Ω) w = (deriv φ (Function.invFunOn φ Ω w))⁻¹ := by
  have hd := TauCeti.hasDerivAt_invFunOn hφ.1 hΩ hφ.2.injOn (hφ.bijOn_invFunOn.mapsTo hw)
  rw [hφ.2.surjOn.rightInvOn_invFunOn hw] at hd; exact hd.deriv

theorem exists_isConformalDiskMap_of_isSimplyConnected {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩsc : IsSimplyConnected Ω) (hΩne : Ω ≠ Set.univ) :
    ∃ φ : ℂ → ℂ, IsConformalDiskMap Ω φ := by
  obtain ⟨φ, hbij, hdiff, -⟩ := TauCeti.riemannMapping hΩo hΩsc hΩne; exact ⟨φ, hdiff, hbij⟩

theorem exists_isConformalDiskMap_apply_eq_zero {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩsc : IsSimplyConnected Ω) (hΩne : Ω ≠ Set.univ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    ∃ φ : ℂ → ℂ, IsConformalDiskMap Ω φ ∧ φ ζ = 0 := by
  obtain ⟨φ₀, hbij₀, hdiff₀, -⟩ := TauCeti.riemannMapping hΩo hΩsc hΩne
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (φ₀ ζ) (mem_ball_zero_iff.mp (hbij₀.mapsTo hζ))
  let M : ℂ → ℂ := fun w ↦ (1 : Circle) * ((w - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * w))
  have hM_bij : Set.BijOn M (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.bijOn_ball_of_unitDiscEquiv (TauCeti.unitDiscStandardAutomorphismEquiv 1 a) fun z ↦
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply 1 a z
  exact ⟨M ∘ φ₀, ⟨(TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula 1 a).comp hdiff₀
    hbij₀.mapsTo, hM_bij.comp hbij₀⟩, by simp [M, a]⟩

/-- Coordinatewise product conformal mapping $\Phi(z) = (\varphi_1(z_1), \dots, \varphi_n(z_n))$. -/
def prodConformalMap {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) : Fin n → ℂ := fun k ↦ φ k (z k)

theorem prodConformalMap_def {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) :
    prodConformalMap φ z = fun k ↦ φ k (z k) := by rfl

@[simp, grind =]
theorem prodConformalMap_apply {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin n → ℂ) (k : Fin n) :
    prodConformalMap φ z k = φ k (z k) := by rfl

theorem differentiableOn_prodConformalMap {n : ℕ} {Ω : Fin n → Set ℂ} {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, DifferentiableOn ℂ (φ k) (Ω k)) :
    DifferentiableOn ℂ (prodConformalMap φ) (genPolydisc Ω) :=
  differentiableOn_pi.mpr fun k ↦ (hφ k).comp (differentiable_apply k).differentiableOn
    fun _ hz ↦ mem_genPolydisc_iff.mp hz k

theorem bijOn_prodConformalMap {n : ℕ} {Ω Ω' : Fin n → Set ℂ} {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, Set.BijOn (φ k) (Ω k) (Ω' k)) :
    Set.BijOn (prodConformalMap φ) (genPolydisc Ω) (genPolydisc Ω') := by
  refine ⟨fun z hz ↦ mem_genPolydisc_iff.mpr fun k ↦ (hφ k).mapsTo (mem_genPolydisc_iff.mp hz k),
    fun z₁ hz₁ z₂ hz₂ heq ↦ funext fun k ↦ (hφ k).injOn (mem_genPolydisc_iff.mp hz₁ k)
      (mem_genPolydisc_iff.mp hz₂ k) (congrFun heq k), fun w hw ↦ ?_⟩
  choose z hz hfz using fun k ↦ (hφ k).surjOn (mem_genPolydisc_iff.mp hw k)
  exact ⟨z, mem_genPolydisc_iff.mpr hz, funext hfz⟩

theorem bijOn_prodConformalMap_unitPolydisc {n : ℕ} {Ω : Fin n → Set ℂ} {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) :
    Set.BijOn (prodConformalMap φ) (genPolydisc Ω) (unitPolydisc n) :=
  genPolydisc_ball_zero_one n ▸ bijOn_prodConformalMap fun k ↦ (hφ k).2

theorem differentiableOn_prodConformalMap_invFunOn {n : ℕ} {Ω : Fin n → Set ℂ}
    {φ : Fin n → ℂ → ℂ} (hΩ : ∀ k, IsOpen (Ω k)) (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) :
    DifferentiableOn ℂ (prodConformalMap fun k ↦ Function.invFunOn (φ k) (Ω k))
      (unitPolydisc n) :=
  genPolydisc_ball_zero_one n ▸
    differentiableOn_prodConformalMap fun k ↦ (hφ k).differentiableOn_invFunOn (hΩ k)

theorem bijOn_prodConformalMap_invFunOn {n : ℕ} {Ω : Fin n → Set ℂ}
    {φ : Fin n → ℂ → ℂ} (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) :
    Set.BijOn (prodConformalMap fun k ↦ Function.invFunOn (φ k) (Ω k))
      (unitPolydisc n) (genPolydisc Ω) :=
  genPolydisc_ball_zero_one n ▸ bijOn_prodConformalMap fun k ↦ (hφ k).bijOn_invFunOn

theorem leftInvOn_prodConformalMap_invFunOn {n : ℕ} {Ω : Fin n → Set ℂ}
    {φ : Fin n → ℂ → ℂ} (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) :
    Set.LeftInvOn (prodConformalMap fun k ↦ Function.invFunOn (φ k) (Ω k))
      (prodConformalMap φ) (genPolydisc Ω) :=
  fun _ hz ↦ funext fun k ↦ (hφ k).2.injOn.leftInvOn_invFunOn (mem_genPolydisc_iff.mp hz k)

theorem rightInvOn_prodConformalMap_invFunOn {n : ℕ} {Ω : Fin n → Set ℂ}
    {φ : Fin n → ℂ → ℂ} (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) :
    Set.RightInvOn (prodConformalMap fun k ↦ Function.invFunOn (φ k) (Ω k))
      (prodConformalMap φ) (unitPolydisc n) :=
  fun _ hw ↦ funext fun k ↦ (hφ k).2.surjOn.rightInvOn_invFunOn
    (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k))

/-- A Carathéodory–Warschawski inverse Riemann map $\psi : \overline{\mathbf{U}} \to \overline{D}$
with continuous nonvanishing boundary derivative extension `derivExt` and logarithm `logDeriv`. -/
structure WarschawskiRiemannMap (D : Set ℂ) where
  /-- Conformal bijection from the unit disc onto `D`, continuous and injective on the
  closed disc. -/
  map : ℂ → ℂ
  /-- Continuous boundary extension of `deriv map` on the closed unit disc. -/
  derivExt : ℂ → ℂ
  /-- Continuous holomorphic logarithm of `derivExt` on the closed unit disc. -/
  logDeriv : ℂ → ℂ
  continuousOn_map : ContinuousOn map (Metric.closedBall (0 : ℂ) 1)
  differentiableOn_map : DifferentiableOn ℂ map (Metric.ball (0 : ℂ) 1)
  bijOn_ball : Set.BijOn map (Metric.ball (0 : ℂ) 1) D
  injOn_closedBall : Set.InjOn map (Metric.closedBall (0 : ℂ) 1)
  continuousOn_derivExt : ContinuousOn derivExt (Metric.closedBall (0 : ℂ) 1)
  derivExt_eq_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, derivExt w = deriv map w
  continuousOn_logDeriv : ContinuousOn logDeriv (Metric.closedBall (0 : ℂ) 1)
  differentiableOn_logDeriv : DifferentiableOn ℂ logDeriv (Metric.ball (0 : ℂ) 1)
  exp_logDeriv : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Complex.exp (logDeriv w) = derivExt w

/-- Holomorphic $q$-th power $(\psi'(w))^q = \exp(q \cdot \mathrm{logDeriv}(w))$. -/
def WarschawskiRiemannMap.derivRpow {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) (w : ℂ) : ℂ := Complex.exp ((q : ℂ) * M.logDeriv w)

theorem WarschawskiRiemannMap.derivRpow_def {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) (w : ℂ) : M.derivRpow q w = Complex.exp ((q : ℂ) * M.logDeriv w) := by rfl

@[simp, grind =]
theorem WarschawskiRiemannMap.derivRpow_apply {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) (w : ℂ) : M.derivRpow q w = Complex.exp ((q : ℂ) * M.logDeriv w) := by rfl

theorem WarschawskiRiemannMap.continuousOn_derivRpow {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) : ContinuousOn (M.derivRpow q) (Metric.closedBall (0 : ℂ) 1) :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul M.continuousOn_logDeriv)

theorem WarschawskiRiemannMap.differentiableOn_derivRpow {D : Set ℂ}
    (M : WarschawskiRiemannMap D) (q : ℝ) :
    DifferentiableOn ℂ (M.derivRpow q) (Metric.ball (0 : ℂ) 1) :=
  fun w hw ↦ ((M.differentiableOn_logDeriv w hw).const_mul (q : ℂ)).cexp

theorem WarschawskiRiemannMap.derivRpow_ne_zero {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) (w : ℂ) : M.derivRpow q w ≠ 0 := Complex.exp_ne_zero _

theorem WarschawskiRiemannMap.derivExt_ne_zero {D : Set ℂ} (M : WarschawskiRiemannMap D)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : M.derivExt w ≠ 0 :=
  M.exp_logDeriv w hw ▸ Complex.exp_ne_zero _

theorem WarschawskiRiemannMap.norm_derivRpow {D : Set ℂ} (M : WarschawskiRiemannMap D)
    (q : ℝ) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖M.derivRpow q w‖ = ‖M.derivExt w‖ ^ q := by
  rw [M.derivRpow_def, Complex.norm_exp, Complex.re_ofReal_mul, ← M.exp_logDeriv w hw,
    Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _) q, Real.log_exp, mul_comm]

theorem WarschawskiRiemannMap.norm_derivRpow_rpow {D : Set ℂ} (M : WarschawskiRiemannMap D)
    {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖M.derivRpow (1 / p) w‖ ^ p = ‖M.derivExt w‖ := by
  rw [M.norm_derivRpow (1 / p) hw, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem WarschawskiRiemannMap.exists_derivExt_bounds {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    ∃ c > 0, ∃ C > 0, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      c ≤ ‖M.derivExt w‖ ∧ ‖M.derivExt w‖ ≤ C := by
  obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn ⟨0, by simp⟩
    M.continuousOn_derivExt.norm
  obtain ⟨w₂, hw₂, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    M.continuousOn_derivExt.norm
  exact ⟨‖M.derivExt w₁‖, norm_pos_iff.mpr (M.derivExt_ne_zero hw₁), ‖M.derivExt w₂‖,
    norm_pos_iff.mpr (M.derivExt_ne_zero hw₂), fun w hw ↦ ⟨hmin hw, hmax hw⟩⟩

/-- Inverse Riemann map $\varphi = \psi^{-1} : \overline{D} \to \overline{\mathbf{U}}$. -/
def WarschawskiRiemannMap.invMap {D : Set ℂ} (M : WarschawskiRiemannMap D) : ℂ → ℂ :=
  Function.invFunOn M.map (Metric.closedBall (0 : ℂ) 1)

theorem WarschawskiRiemannMap.invMap_def {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    M.invMap = Function.invFunOn M.map (Metric.closedBall (0 : ℂ) 1) := by rfl

theorem WarschawskiRiemannMap.bijOn_closedBall {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    Set.BijOn M.map (Metric.closedBall (0 : ℂ) 1) (closure D) := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball 0 one_ne_zero
  have h := TauCeti.bijOn_closure_closure_image (f := M.map) (F := M.map) isBounded_ball
    (hcl ▸ M.continuousOn_map) (fun _ _ ↦ rfl) (hcl ▸ M.injOn_closedBall)
  rwa [hcl, M.bijOn_ball.image_eq] at h

theorem WarschawskiRiemannMap.bijOn_sphere {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    Set.BijOn M.map (Metric.sphere (0 : ℂ) 1) (frontier D) := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball 0 one_ne_zero
  have himg := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball
    M.differentiableOn_map M.bijOn_ball.injOn (hcl ▸ M.continuousOn_map) (fun _ _ ↦ rfl)
  rw [frontier_ball 0 one_ne_zero, M.bijOn_ball.image_eq] at himg
  exact ⟨fun w hw ↦ himg ▸ Set.mem_image_of_mem M.map hw,
    M.injOn_closedBall.mono sphere_subset_closedBall, fun z hz ↦ by rwa [← himg] at hz⟩

theorem WarschawskiRiemannMap.leftInvOn_invMap {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    Set.LeftInvOn M.invMap M.map (Metric.closedBall (0 : ℂ) 1) :=
  M.injOn_closedBall.leftInvOn_invFunOn

theorem WarschawskiRiemannMap.rightInvOn_invMap {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    Set.RightInvOn M.invMap M.map (closure D) := M.bijOn_closedBall.surjOn.rightInvOn_invFunOn

theorem WarschawskiRiemannMap.bijOn_invMap_closure {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    Set.BijOn M.invMap (closure D) (Metric.closedBall (0 : ℂ) 1) :=
  M.bijOn_closedBall.symm ⟨M.rightInvOn_invMap, M.leftInvOn_invMap⟩

theorem WarschawskiRiemannMap.isConformalDiskMap_invMap {D : Set ℂ}
    (M : WarschawskiRiemannMap D) : IsConformalDiskMap D M.invMap := by
  have hbij : Set.BijOn M.invMap D (Metric.ball (0 : ℂ) 1) := M.bijOn_ball.symm
    ⟨M.rightInvOn_invMap.mono subset_closure, M.leftInvOn_invMap.mono ball_subset_closedBall⟩
  have hdiff₀ := DifferentiableOn.invFunOn M.differentiableOn_map isOpen_ball M.bijOn_ball.injOn
  rw [M.bijOn_ball.image_eq] at hdiff₀
  refine ⟨hdiff₀.congr fun z hz ↦ ?_, hbij⟩
  obtain ⟨w, hw, rfl⟩ := M.bijOn_ball.surjOn hz
  rw [M.leftInvOn_invMap (ball_subset_closedBall hw), M.bijOn_ball.injOn.leftInvOn_invFunOn hw]

/-- Construct a `WarschawskiRiemannMap D` for any $C^{1,\alpha}$ Jordan domain $D$ (`0 < α < 1`). -/
def warschawskiRiemannMapOfCkHolder {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : Complex.IsCkHolderJordanDomain 1 α D) :
    WarschawskiRiemannMap D :=
  let hJ := hD.isJordanDomain
  let hex := TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
    hJ.isOpen hJ.isConnected hJ.isBounded hJ.isJordanCurve_frontier
  let ψ := Classical.choose hex
  let hψ := Classical.choose_spec hex
  let hψinj : Set.InjOn ψ (Metric.closedBall (0 : ℂ) 1) :=
    TauCeti.IsJordanDomain.injOn_closedBall_of_conformal hψ.2.1 hψ.2.2.1.injOn hψ.1
      (fun _ _ ↦ rfl) (by rwa [hψ.2.2.1.image_eq])
  let hkw := Complex.kelloggWarschawski_interior_derivExt hα0 hα1 hD hψ.1 hψ.2.1 hψ.2.2.1 hψinj
  let F := Classical.choose hkw
  let hF := Classical.choose_spec hkw
  let hFnz : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, F w ≠ 0 := by
    obtain ⟨c, hc, _, _, hbd⟩ := hF.2.2.1
    exact fun w hw ↦ norm_pos_iff.mp (lt_of_lt_of_le hc (hbd w hw).1)
  let hlog := Complex.exists_log_closedBall hF.1
    ((hψ.2.1.analyticOnNhd isOpen_ball).deriv.differentiableOn.congr fun w hw ↦ hF.2.1 w hw) hFnz
  let hL := Classical.choose_spec hlog
  ⟨ψ, F, Classical.choose hlog, hψ.1, hψ.2.1, hψ.2.2.1, hψinj, hF.1, hF.2.1, hL.1, hL.2.1, hL.2.2⟩

/-- Global bi-Lipschitz bounds on `closedBall 0 1` for `M.map` and on `closure D` for `M.invMap`. -/
theorem WarschawskiRiemannMap.exists_bilipschitz_closedBall_and_closure {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : Complex.IsCkHolderJordanDomain 1 α D)
    (M : WarschawskiRiemannMap D) :
    (∃ c > 0, ∃ C > 0,
      ∀ w₁ ∈ Metric.closedBall (0 : ℂ) 1, ∀ w₂ ∈ Metric.closedBall (0 : ℂ) 1,
        c * ‖w₁ - w₂‖ ≤ ‖M.map w₁ - M.map w₂‖ ∧ ‖M.map w₁ - M.map w₂‖ ≤ C * ‖w₁ - w₂‖) ∧
    (∃ c' > 0, ∃ C' > 0, ∀ z₁ ∈ closure D, ∀ z₂ ∈ closure D,
      c' * ‖z₁ - z₂‖ ≤ ‖M.invMap z₁ - M.invMap z₂‖ ∧
        ‖M.invMap z₁ - M.invMap z₂‖ ≤ C' * ‖z₁ - z₂‖) := by
  obtain ⟨c, hc, C, hC, hbilip⟩ := Complex.exists_bilipschitz_of_isCkHolderJordanDomain
    hα0 hα1 hD M.continuousOn_map M.differentiableOn_map M.bijOn_ball M.injOn_closedBall
  refine ⟨⟨c, hc, C, hC, hbilip⟩,
    ⟨C⁻¹, inv_pos.mpr hC, c⁻¹, inv_pos.mpr hc, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := hbilip _ (M.bijOn_invMap_closure.mapsTo hz₁) _
    (M.bijOn_invMap_closure.mapsTo hz₂)
  rw [M.rightInvOn_invMap hz₁, M.rightInvOn_invMap hz₂] at hlo hhi
  exact ⟨(inv_mul_le_iff₀ hC).mpr hhi, (le_inv_mul_iff₀ hc).mpr hlo⟩

end GeneralizedPolydiscGeometry

/-! ### Section 2: Smooth Boundary Reparametrization and Distinguished-Boundary Measure -/

section SmoothBoundaryMeasure

private lemma unitDiscAutomorphism_props {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1) :
    let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * w ≠ 0) ∧
    DifferentiableOn ℂ T (Metric.ball (0 : ℂ) 1) ∧
    ContinuousOn T (Metric.closedBall (0 : ℂ) 1) ∧
    Set.BijOn T (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo T (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      HasDerivAt T (u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2)) w) ∧
    ContinuousOn (deriv T) (Metric.closedBall (0 : ℂ) 1) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1, deriv T w ≠ 0) := by
  intro T
  let u₀ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let a₀ : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  have hden : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * w ≠ 0 := fun w hw h0 ↦ by
    have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg w, mem_closedBall_zero_iff.mp hw]
  have hder : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      HasDerivAt T (u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2)) w :=
    fun w hw ↦ (TauCeti.hasDerivAt_unitDiscMoebiusFormula a w (hden w hw)).const_mul u
  have hTc : ContinuousOn T (Metric.closedBall (0 : ℂ) 1) :=
    fun w hw ↦ (hder w hw).continuousAt.continuousWithinAt
  have hTb : Set.BijOn T (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.bijOn_ball_of_unitDiscEquiv (TauCeti.unitDiscStandardAutomorphismEquiv u₀ a₀) fun z ↦
      TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u₀ a₀ z
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball 0 one_ne_zero
  have hdT_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      deriv T w = u * ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) ^ 2) :=
    fun w hw ↦ (hder w hw).deriv
  have hdTc : ContinuousOn (deriv T) (Metric.closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun w hw ↦ pow_ne_zero 2 (hden w hw))).congr hdT_eq
  have ha_nz : 1 - starRingEnd ℂ a * a ≠ 0 := by
    rw [mul_comm, Complex.mul_conj']
    exact_mod_cast (sub_pos.mpr (by nlinarith [norm_nonneg a])).ne'
  refine ⟨hden, fun w hw ↦ (hder w (ball_subset_closedBall hw)).differentiableAt
      |>.differentiableWithinAt, hTc, hTb,
    by rw [← hcl]; exact hTb.mapsTo.closure_of_continuousOn (hcl ▸ hTc), hder, hdTc, fun w hw ↦ ?_⟩
  rw [hdT_eq w hw]
  exact mul_ne_zero (norm_pos_iff.mp (by linarith)) (div_ne_zero ha_nz (pow_ne_zero 2 (hden w hw)))

private lemma hasDerivAt_boundaryLift_of_warschawski {γ : ℝ → ℂ} {s : ℝ → ℝ}
    {f F : ℂ → ℂ} (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    (hFeq : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = deriv f w)
    (hcd : ContDiff ℝ 1 γ) (hreg : ∀ t : ℝ, deriv γ t ≠ 0)
    (hs_eq : ∀ θ : ℝ, f (Complex.exp (Complex.I * (θ : ℂ))) = γ (s θ))
    (hs_lip : ∃ C > 0, ∀ θ₁ θ₂ : ℝ, |s θ₁ - s θ₂| ≤ C * |θ₁ - θ₂|)
    (hs_inj : Function.Injective s) (θ₀ : ℝ) :
    ∃ s' : ℝ, HasDerivAt s s' θ₀ ∧
      |s'| * ‖deriv γ (s θ₀)‖ = ‖F (Complex.exp (Complex.I * (θ₀ : ℂ)))‖ := by
  obtain ⟨C, hC, hL⟩ := hs_lip
  have hs_cont : Continuous s := (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y).continuous
  have hf_der := Complex.hasDerivAt_comp_exp_of_continuousOn_deriv hfc hfd hFc hFeq θ₀
  have hγ_der : HasDerivAt γ (deriv γ (s θ₀)) (s θ₀) :=
    ((hcd.differentiable one_ne_zero).differentiableAt).hasDerivAt
  let qC : ℂ := (Complex.I * Complex.exp (Complex.I * (θ₀ : ℂ)) *
    F (Complex.exp (Complex.I * (θ₀ : ℂ)))) / deriv γ (s θ₀)
  have hs_nhds : Tendsto s (𝓝[≠] θ₀) (𝓝[≠] (s θ₀)) := tendsto_nhdsWithin_iff.mpr
    ⟨hs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun θ hθ heq ↦ hθ (hs_inj heq)⟩
  have hγ_lim := (hasDerivAt_iff_tendsto_slope.mp hγ_der).comp hs_nhds
  have hquot_lim : Tendsto (fun θ : ℝ ↦ ((slope s θ₀ θ : ℝ) : ℂ)) (𝓝[≠] θ₀) (𝓝 qC) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hf_der).div hγ_lim (hreg (s θ₀))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hγ_lim.eventually_ne (hreg (s θ₀))] with θ hθ hγ_ne
    rw [Pi.div_apply]; dsimp only [Function.comp_def, slope_def_module] at hγ_ne ⊢
    have hsC : (s θ : ℂ) - s θ₀ ≠ 0 := by exact_mod_cast sub_ne_zero.mpr fun h ↦ hθ (hs_inj h)
    have hθC : (θ : ℂ) - θ₀ ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hθ
    have hmul_eq : (θ - θ₀)⁻¹ • (f (Complex.exp (Complex.I * (θ : ℂ))) -
        f (Complex.exp (Complex.I * (θ₀ : ℂ)))) =
        ((s θ - s θ₀)⁻¹ • (γ (s θ) - γ (s θ₀))) * (((θ - θ₀)⁻¹ * (s θ - s θ₀) : ℝ) : ℂ) := by
      rw [hs_eq θ, hs_eq θ₀, Complex.real_smul, Complex.real_smul]; push_cast; field_simp [hsC, hθC]
    rw [hmul_eq, mul_div_cancel_left₀ _ hγ_ne, smul_eq_mul]
  have him_zero : qC.im = 0 := tendsto_nhds_unique
    (((Complex.continuous_im.tendsto qC).comp hquot_lim).congr fun _ ↦ Complex.ofReal_im _)
    tendsto_const_nhds
  refine ⟨qC.re, hasDerivAt_iff_tendsto_slope.mpr
    ((Complex.continuous_re.tendsto qC).comp hquot_lim), ?_⟩
  have hnorm := congrArg norm (div_mul_cancel₀
    (Complex.I * Complex.exp (Complex.I * (θ₀ : ℂ)) * F (Complex.exp (Complex.I * (θ₀ : ℂ))))
    (hreg (s θ₀)))
  have hexp : ‖Complex.exp (Complex.I * (θ₀ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [show _ / deriv γ (s θ₀) = qC from rfl,
    ← (Complex.ext rfl him_zero.symm : ((qC.re : ℝ) : ℂ) = qC), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, one_mul, hexp, one_mul] at hnorm
  exact hnorm

private lemma lintegral_Ioo_periodic_eq_Ico {T : ℝ} (hT : 0 < T) {H : ℝ → ℝ≥0∞}
    (hper : Function.Periodic H T) (a : ℝ) :
    ∫⁻ u in Set.Ioo a (a + T), H u = ∫⁻ t in Set.Ico 0 T, H t := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let Hbar : AddCircle T → ℝ≥0∞ := Function.Periodic.lift hper
  have hlift : ∀ x : ℝ, Hbar (x : AddCircle T) = H x := Function.Periodic.lift_coe hper
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  calc ∫⁻ u in Set.Ioc a (a + T), H u
      = ∫⁻ u in Set.Ioc a (a + T), Hbar (u : AddCircle T) := by simp_rw [hlift]
    _ = ∫⁻ b : AddCircle T, Hbar b := AddCircle.lintegral_preimage T a Hbar
    _ = ∫⁻ u in Set.Ioc 0 (0 + T), Hbar (u : AddCircle T) :=
          (AddCircle.lintegral_preimage T 0 Hbar).symm
    _ = ∫⁻ t in Set.Ioc 0 T, H t := by rw [zero_add]; simp_rw [hlift]

private lemma lintegral_unitCircleMeasure_eq_Ioo_two_pi (G : ℂ → ℝ≥0∞) :
    ∫⁻ θ : AddCircle (1 : ℝ), G (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ t in Set.Ioo (0 : ℝ) (2 * Real.pi), G (Complex.exp (Complex.I * (t : ℂ))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hhaar : PolydiscHardyCore.unitCircleMeasure = (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul]
  rw [hhaar, ← AddCircle.lintegral_preimage 1 0
      (fun θ : AddCircle (1 : ℝ) ↦ G (PolydiscHardyCore.circleChar θ)), zero_add,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hφ_img : (fun x : ℝ ↦ 2 * Real.pi * x) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo 0 (2 * Real.pi) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨mul_pos Real.two_pi_pos hx.1,
        by nlinarith [Real.pi_pos, hx.2]⟩,
      fun hy ↦ ⟨y / (2 * Real.pi), ⟨div_pos hy.1 Real.two_pi_pos,
        (div_lt_one Real.two_pi_pos).mpr hy.2⟩, mul_div_cancel₀ _ Real.two_pi_pos.ne'⟩⟩
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (fun x _ ↦ by simpa [mul_one] using
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).hasDerivWithinAt (s := Set.Ioo (0 : ℝ) 1))
    (fun _ _ _ _ h ↦ mul_left_cancel₀ Real.two_pi_pos.ne' h)
    (fun t ↦ G (Complex.exp (Complex.I * (t : ℂ))))
  rw [hφ_img] at hchg; rw [hchg]; simp_rw [abs_of_pos Real.two_pi_pos]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real]; congr 2; push_cast; ring

/-- **1D Smooth Boundary Reparametrization Theorem**. -/
theorem weightedCircleMeasure_eq_curveArcLengthMeasure {α : ℝ} {D : Set ℂ} {f F : ℂ → ℂ}
    {γ : ℝ → ℂ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : Complex.IsCkHolderJordanDomain 1 α D)
    (hfc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hfd : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfbij : Set.BijOn f (Metric.ball (0 : ℂ) 1) D)
    (hfinj : Set.InjOn f (Metric.closedBall (0 : ℂ) 1))
    (hFc : ContinuousOn F (Metric.closedBall (0 : ℂ) 1))
    (hFeq : ∀ w ∈ Metric.ball (0 : ℂ) 1, F w = deriv f w)
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0) (hinj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)))
    (hrange : Set.range γ = frontier D) :
    ((PolydiscHardyCore.unitCircleMeasure.withDensity
        (fun θ ↦ ‖F (PolydiscHardyCore.circleChar θ)‖ₑ)).map
      (fun θ ↦ f (PolydiscHardyCore.circleChar θ))) =
    (((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).withDensity
        (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv γ t‖))).map γ := by
  obtain ⟨s, ε, hε_cases, hs_eq, hs_per, ⟨_, _, Cs, hCs, hs_bilip⟩, hs_mono⟩ :=
    Complex.exists_bilipschitz_boundary_lift hα0 hα1 hD hfc hfd hfbij hfinj
      hper hcd hreg hinj hrange
  have hs_inj : Function.Injective s := fun x y hxy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have := hs_mono x y hlt; rw [hxy, sub_self, mul_zero] at this; exact (lt_irrefl 0 this).elim
    · rfl
    · have := hs_mono y x hgt; rw [hxy, sub_self, mul_zero] at this; exact (lt_irrefl 0 this).elim
  have hs_cont : Continuous s := (LipschitzWith.of_dist_le_mul (K := ⟨Cs, hCs.le⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact (hs_bilip x y).2).continuous
  choose s' hs'_der hs'_norm using fun θ ↦ hasDerivAt_boundaryLift_of_warschawski hfc hfd hFc hFeq
    hcd hreg hs_eq ⟨Cs, hCs, fun x y ↦ (hs_bilip x y).2⟩ hs_inj θ
  have hf_meas : Measurable (fun θ : AddCircle (1 : ℝ) ↦ f (PolydiscHardyCore.circleChar θ)) :=
    (hfc.comp_continuous PolydiscHardyCore.continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).measurable
  have hγ_meas : Measurable γ := hcd.continuous.measurable
  ext S hS
  rw [Measure.map_apply hf_meas hS, Measure.map_apply hγ_meas hS,
    withDensity_apply _ (hf_meas hS), withDensity_apply _ (hγ_meas hS),
    ← lintegral_indicator (hf_meas hS), ← lintegral_indicator (hγ_meas hS)]
  have hlhs : (∫⁻ θ : AddCircle (1 : ℝ),
        ((fun τ ↦ f (PolydiscHardyCore.circleChar τ)) ⁻¹' S).indicator
          (fun θ ↦ ‖F (PolydiscHardyCore.circleChar θ)‖ₑ) θ ∂PolydiscHardyCore.unitCircleMeasure) =
      ∫⁻ θ, (fun z ↦ ‖F z‖ₑ * S.indicator 1 (f z)) (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure :=
    lintegral_congr fun θ ↦ by
      by_cases hmem : f (PolydiscHardyCore.circleChar θ) ∈ S <;> simp [hmem]
  rw [hlhs, lintegral_unitCircleMeasure_eq_Ioo_two_pi (fun z ↦ ‖F z‖ₑ * S.indicator 1 (f z))]
  have hrew : ∀ t : ℝ, ‖F (Complex.exp (Complex.I * (t : ℂ)))‖ₑ *
      S.indicator 1 (f (Complex.exp (Complex.I * (t : ℂ)))) =
      ENNReal.ofReal |s' t| * (‖deriv γ (s t)‖ₑ * S.indicator 1 (γ (s t))) := fun t ↦ by
    rw [hs_eq t, ← ofReal_norm, ← hs'_norm t, ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm,
      mul_assoc]
  simp_rw [hrew]
  rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t _ ↦ (hs'_der t).hasDerivWithinAt) hs_inj.injOn
    (fun u ↦ ‖deriv γ u‖ₑ * S.indicator 1 (γ u))]
  obtain ⟨a₀, himg_s⟩ : ∃ a₀ : ℝ,
      s '' Set.Ioo (0 : ℝ) (2 * Real.pi) = Set.Ioo a₀ (a₀ + 2 * Real.pi) := by
    rcases hε_cases with rfl | rfl
    · refine ⟨s 0, ?_⟩
      have hsm : StrictMono s := fun x y hxy ↦ by linarith [hs_mono x y hxy]
      have hs2π : s (2 * Real.pi) = s 0 + 2 * Real.pi := by simpa using hs_per 0
      ext u; simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ ⟨hsm ht.1, hs2π ▸ hsm ht.2⟩, fun hu ↦ ?_⟩
      obtain ⟨t, ht, hst⟩ := intermediate_value_Icc Real.two_pi_pos.le hs_cont.continuousOn
        ⟨hu.1.le, by rw [hs2π]; exact hu.2.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦ by subst h0; linarith [hu.1],
        lt_of_le_of_ne ht.2 fun h2 ↦ by subst h2; linarith [hu.2, hs2π]⟩, hst⟩
    · refine ⟨s 0 - 2 * Real.pi, ?_⟩
      have hsa : StrictAnti s := fun x y hxy ↦ by linarith [hs_mono x y hxy]
      have hs2π : s (2 * Real.pi) = s 0 - 2 * Real.pi := by
        have h := hs_per 0; rw [zero_add] at h; linarith
      ext u; simp only [Set.mem_image, Set.mem_Ioo, sub_add_cancel]
      refine ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ ⟨hs2π ▸ hsa ht.2, hsa ht.1⟩, fun hu ↦ ?_⟩
      obtain ⟨t, ht, hst⟩ := intermediate_value_Icc' Real.two_pi_pos.le hs_cont.continuousOn
        ⟨by rw [hs2π]; exact hu.1.le, hu.2.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦ by subst h0; linarith [hu.2],
        lt_of_le_of_ne ht.2 fun h2 ↦ by subst h2; linarith [hu.1, hs2π]⟩, hst⟩
  have hper_H : Function.Periodic (fun u : ℝ ↦ ‖deriv γ u‖ₑ * S.indicator 1 (γ u))
      (2 * Real.pi) := fun u ↦ by
    have hd_per : deriv γ (u + 2 * Real.pi) = deriv γ u := by
      simpa [funext hper] using (deriv_comp_add_const γ (2 * Real.pi) u).symm
    dsimp only; rw [hd_per, hper u]
  rw [himg_s, lintegral_Ioo_periodic_eq_Ico Real.two_pi_pos hper_H a₀,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
  by_cases hmem : γ t ∈ S
  · have hpre : t ∈ γ ⁻¹' S := hmem
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Set.indicator_of_mem hpre,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), ofReal_norm]
  · have hpre : t ∉ γ ⁻¹' S := hmem
    simp [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]

/-- Normalized arc-length boundary measure $(2\pi)^{-1} |dz|$ on `frontier D` via `M`. -/
def warschawskiBoundaryMeasure {D : Set ℂ} (M : WarschawskiRiemannMap D) : Measure ℂ :=
  (PolydiscHardyCore.unitCircleMeasure.withDensity
      (fun θ ↦ ‖M.derivExt (PolydiscHardyCore.circleChar θ)‖ₑ)).map
    (fun θ ↦ M.map (PolydiscHardyCore.circleChar θ))

theorem warschawskiBoundaryMeasure_def {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    warschawskiBoundaryMeasure M =
      (PolydiscHardyCore.unitCircleMeasure.withDensity
          (fun θ ↦ ‖M.derivExt (PolydiscHardyCore.circleChar θ)‖ₑ)).map
        (fun θ ↦ M.map (PolydiscHardyCore.circleChar θ)) := by rfl

theorem warschawskiBoundaryMeasure_eq_curveArcLengthMeasure {α : ℝ} {D : Set ℂ} {γ : ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : Complex.IsCkHolderJordanDomain 1 α D)
    (M : WarschawskiRiemannMap D)
    (hper : Function.Periodic γ (2 * Real.pi)) (hcd : ContDiff ℝ 1 γ)
    (hreg : ∀ t : ℝ, deriv γ t ≠ 0) (hinj : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)))
    (hrange : Set.range γ = frontier D) :
    warschawskiBoundaryMeasure M =
      (((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).withDensity
          (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv γ t‖))).map γ :=
  weightedCircleMeasure_eq_curveArcLengthMeasure hα0 hα1 hD
    M.continuousOn_map M.differentiableOn_map M.bijOn_ball M.injOn_closedBall
    M.continuousOn_derivExt M.derivExt_eq_deriv hper hcd hreg hinj hrange

theorem warschawskiBoundaryMeasure_congr {α : ℝ} {D : Set ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : Complex.IsCkHolderJordanDomain 1 α D)
    (M₁ M₂ : WarschawskiRiemannMap D) :
    warschawskiBoundaryMeasure M₁ = warschawskiBoundaryMeasure M₂ := by
  obtain ⟨_, γ, hper, hcd, hreg, _, hinj, hrange⟩ := Complex.isCkHolderJordanDomain_iff.mp hD
  rw [warschawskiBoundaryMeasure_eq_curveArcLengthMeasure hα0 hα1 hD M₁ hper hcd hreg hinj hrange,
    warschawskiBoundaryMeasure_eq_curveArcLengthMeasure hα0 hα1 hD M₂ hper hcd hreg hinj hrange]

instance instSigmaFiniteWarschawskiBoundaryMeasure {D : Set ℂ} (M : WarschawskiRiemannMap D) :
    IsFiniteMeasure (warschawskiBoundaryMeasure M) := by
  rw [warschawskiBoundaryMeasure_def]
  have hf_meas : Measurable (fun θ : AddCircle (1 : ℝ) ↦ M.map (PolydiscHardyCore.circleChar θ)) :=
    (M.continuousOn_map.comp_continuous PolydiscHardyCore.continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).measurable
  obtain ⟨_, _, C, _, hbd⟩ := M.exists_derivExt_bounds
  refine ⟨?_⟩
  rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ θ, ‖M.derivExt (PolydiscHardyCore.circleChar θ)‖ₑ ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫⁻ _, ENNReal.ofReal C ∂PolydiscHardyCore.unitCircleMeasure := lintegral_mono fun θ ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbd _ (by
          rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar])).2
    _ < ⊤ := by simp

/-- Circle Jacobian formula for any Möbius automorphism of the unit disc. -/
theorem lintegral_unitDiscAutomorphism_circleChar {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ : AddCircle (1 : ℝ),
        ‖deriv (fun w : ℂ ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w)))
            (PolydiscHardyCore.circleChar θ)‖ₑ *
          g (u * ((PolydiscHardyCore.circleChar θ - a) /
            (1 - starRingEnd ℂ a * PolydiscHardyCore.circleChar θ)))
        ∂PolydiscHardyCore.unitCircleMeasure =
      ∫⁻ θ : AddCircle (1 : ℝ), g (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  obtain ⟨_, hTd, hTc, hTb, _, _, hdTc, _⟩ := unitDiscAutomorphism_props hu ha
  let T : ℂ → ℂ := fun w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))
  have hD_ball : Complex.IsCkHolderJordanDomain 1 (1 / 2) (Metric.ball (0 : ℂ) 1) :=
    Complex.isCkHolderJordanDomain_ball 1 (by norm_num) (by norm_num)
  have hT_inj : Set.InjOn T (Metric.closedBall (0 : ℂ) 1) :=
    TauCeti.IsJordanDomain.injOn_closedBall_of_conformal hTd hTb.injOn hTc (fun _ _ ↦ rfl)
      (by rw [hTb.image_eq]; exact TauCeti.isJordanDomain_ball 0 one_pos)
  obtain ⟨_, γ, hper, hcd, hreg, _, hinj, hrange⟩ := Complex.isCkHolderJordanDomain_iff.mp hD_ball
  have hmeas_eq : ((PolydiscHardyCore.unitCircleMeasure.withDensity
        (fun θ ↦ ‖deriv T (PolydiscHardyCore.circleChar θ)‖ₑ)).map
      (fun θ ↦ T (PolydiscHardyCore.circleChar θ))) =
      (PolydiscHardyCore.unitCircleMeasure.withDensity 1).map PolydiscHardyCore.circleChar := by
    rw [weightedCircleMeasure_eq_curveArcLengthMeasure (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hD_ball hTc hTd hTb hT_inj hdTc
        (fun _ _ ↦ rfl) hper hcd hreg hinj hrange,
      show (1 : AddCircle (1 : ℝ) → ℝ≥0∞) = fun _ ↦ ‖(1 : ℂ)‖ₑ by ext; simp,
      weightedCircleMeasure_eq_curveArcLengthMeasure (f := fun z ↦ z)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hD_ball
        continuousOn_id differentiableOn_id (Set.bijOn_id _) (Set.injOn_id _)
        continuousOn_const (fun w _ ↦ (congrFun deriv_id'' w).symm) hper hcd hreg hinj hrange]
  have hT_meas : Measurable (fun θ : AddCircle (1 : ℝ) ↦ T (PolydiscHardyCore.circleChar θ)) :=
    (hTc.comp_continuous PolydiscHardyCore.continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).measurable
  have hdT_meas : Measurable (fun θ ↦ ‖deriv T (PolydiscHardyCore.circleChar θ)‖ₑ) :=
    (hdTc.comp_continuous PolydiscHardyCore.continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).measurable.eNorm
  have hl := congrArg (fun μ : Measure ℂ ↦ ∫⁻ z, g z ∂μ) hmeas_eq
  rwa [lintegral_map hg hT_meas, lintegral_withDensity_eq_lintegral_mul₀ hdT_meas.aemeasurable
      (g := fun θ ↦ g (T (PolydiscHardyCore.circleChar θ))) (hg.comp hT_meas).aemeasurable,
    withDensity_one, lintegral_map hg PolydiscHardyCore.continuous_circleChar.measurable] at hl

private lemma ennreal_finset_prod_ofReal {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    ENNReal.ofReal (∏ i ∈ s, u i) = ∏ i ∈ s, ENNReal.ofReal (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hu a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

private lemma pi_withDensity_ofReal_prod {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ k, IsFiniteMeasure (μ k)]
    (w : Fin n → X → ℝ) (hw_nn : ∀ k x, 0 ≤ w k x) (hw_int : ∀ k, Integrable (w k) (μ k)) :
    (Measure.pi fun k ↦ (μ k).withDensity (fun x ↦ ENNReal.ofReal (w k x))) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ k : Fin n, ENNReal.ofReal (w k (x k))) := by
  let _ : ∀ k, IsFiniteMeasure ((μ k).withDensity (fun x ↦ ENNReal.ofReal (w k x))) := fun k ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int k) (Eventually.of_forall (hw_nn k))]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → X,
      (Set.univ.pi s).indicator (fun y ↦ ∏ k : Fin n, ENNReal.ofReal (w k (y k))) x =
        ENNReal.ofReal (∏ k : Fin n, (s k).indicator (w k) (x k)) := fun x ↦ by
    rw [ennreal_finset_prod_ofReal Finset.univ _ fun k _ ↦
      Set.indicator_nonneg (fun y _ ↦ hw_nn k y) _]
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [Set.indicator_of_mem (hx k trivial)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨k₀, hk₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by rw [Set.indicator_of_notMem hk₀, ENNReal.ofReal_zero])).symm
  simp_rw [hind]
  have hint_prod : Integrable (fun x : Fin n → X ↦ ∏ k : Fin n, (s k).indicator (w k) (x k))
      (Measure.pi μ) := MeasureTheory.Integrable.fintype_prod fun k ↦ (hw_int k).indicator (hs k)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun _ ↦
      Finset.prod_nonneg fun k _ ↦ Set.indicator_nonneg (fun y _ ↦ hw_nn k y) _),
    MeasureTheory.integral_fintype_prod_eq_prod (fun k x ↦ (s k).indicator (w k) x),
    ennreal_finset_prod_ofReal Finset.univ _ fun k _ ↦
      integral_nonneg fun _ ↦ Set.indicator_nonneg (fun z _ ↦ hw_nn k z) _]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((hw_int k).indicator (hs k))
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun z _ ↦ hw_nn k z) _),
    withDensity_apply _ (hs k), ← lintegral_indicator (hs k)]
  exact lintegral_congr fun y ↦ by by_cases hy : y ∈ s k <;> simp [hy]

/-- Normalized distinguished-boundary arc-length measure $(2\pi)^{-n} |dz_1| \cdots |dz_n|$ on a
$C^{1,\alpha}$ generalized polydisc $\Omega^n = \prod_{k=1}^n \Omega_k$ (`0 < α < 1`). -/
def genPolydiscBoundaryMeasure {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k)) :
    Measure (Fin n → ℂ) :=
  Measure.pi fun k ↦ warschawskiBoundaryMeasure (warschawskiRiemannMapOfCkHolder hα0 hα1 (hΩ k))

theorem genPolydiscBoundaryMeasure_def {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k)) :
    genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      Measure.pi fun k ↦
        warschawskiBoundaryMeasure (warschawskiRiemannMapOfCkHolder hα0 hα1 (hΩ k)) := by
  rfl

/-- Independence of `genPolydiscBoundaryMeasure` from the chosen `WarschawskiRiemannMap`s `M`. -/
theorem genPolydiscBoundaryMeasure_eq_pi_warschawski {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) :
    genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      Measure.pi fun k ↦ warschawskiBoundaryMeasure (M k) := by
  rw [genPolydiscBoundaryMeasure_def]
  exact congrArg Measure.pi (funext fun k ↦ warschawskiBoundaryMeasure_congr hα0 hα1.le (hΩ k) _ _)

/-- Pushforward formula for `genPolydiscBoundaryMeasure` via any `WarschawskiRiemannMap`s `M`. -/
theorem genPolydiscBoundaryMeasure_eq_map_torus {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) :
    genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      ((polydiscTorusMeasure n).withDensity
          (fun θ ↦ ∏ k : Fin n, ‖(M k).derivExt (PolydiscHardyCore.circleChar (θ k))‖ₑ)).map
        (fun θ k ↦ (M k).map (PolydiscHardyCore.circleChar (θ k))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [genPolydiscBoundaryMeasure_eq_pi_warschawski hα0 hα1 hΩ M]
  let ν : Fin n → Measure (AddCircle (1 : ℝ)) := fun k ↦
    PolydiscHardyCore.unitCircleMeasure.withDensity
      (fun θ ↦ ENNReal.ofReal ‖(M k).derivExt (PolydiscHardyCore.circleChar θ)‖)
  have hf_meas : ∀ k, Measurable (fun θ : AddCircle (1 : ℝ) ↦
      (M k).map (PolydiscHardyCore.circleChar θ)) := fun k ↦
    ((M k).continuousOn_map.comp_continuous PolydiscHardyCore.continuous_circleChar fun _ ↦ by
      rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).measurable
  have hν_eq : ∀ k, warschawskiBoundaryMeasure (M k) =
      (ν k).map (fun θ ↦ (M k).map (PolydiscHardyCore.circleChar θ)) := fun k ↦ by
    simp only [warschawskiBoundaryMeasure_def, ν, ofReal_norm]
  simp_rw [hν_eq]
  let _ : ∀ k, SigmaFinite ((ν k).map (fun θ ↦ (M k).map (PolydiscHardyCore.circleChar θ))) :=
    fun k ↦ by rw [← hν_eq k]; infer_instance
  rw [← Measure.pi_map_pi fun k ↦ (hf_meas k).aemeasurable]
  congr 1
  have hw_int : ∀ k, Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖(M k).derivExt (PolydiscHardyCore.circleChar θ)‖) PolydiscHardyCore.unitCircleMeasure :=
    fun k ↦ (((M k).continuousOn_derivExt.comp_continuous PolydiscHardyCore.continuous_circleChar
      fun _ ↦ by rw [mem_closedBall_zero_iff, PolydiscHardyCore.norm_circleChar]).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [pi_withDensity_ofReal_prod (fun _ : Fin n ↦ PolydiscHardyCore.unitCircleMeasure)
    (fun k θ ↦ ‖(M k).derivExt (PolydiscHardyCore.circleChar θ)‖) (fun _ _ ↦ norm_nonneg _) hw_int,
    polydiscTorusMeasure_def, ← PolydiscHardyCore.unitCircleMeasure_def]
  simp only [ofReal_norm]

/-- **Multi-dimensional Smooth Arc-Length Formula**. -/
theorem genPolydiscBoundaryMeasure_eq_map_arcLength {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    {γ : Fin n → ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) (hcd : ∀ k, ContDiff ℝ 1 (γ k))
    (hreg : ∀ k t, deriv (γ k) t ≠ 0) (hinj : ∀ k, Set.InjOn (γ k) (Set.Ico 0 (2 * Real.pi)))
    (hrange : ∀ k, Set.range (γ k) = frontier (Ω k)) :
    genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      (((Measure.pi fun _ : Fin n ↦
          (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) (2 * Real.pi)))).withDensity
        (fun t ↦ ∏ k : Fin n, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv (γ k) (t k)‖))).map
        (fun t k ↦ γ k (t k)) := by
  let M : ∀ k, WarschawskiRiemannMap (Ω k) :=
    fun k ↦ warschawskiRiemannMapOfCkHolder hα0 hα1 (hΩ k)
  rw [genPolydiscBoundaryMeasure_def]
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  let _ : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hγ_eq : ∀ k, warschawskiBoundaryMeasure (M k) =
      (μI.withDensity (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv (γ k) t‖))).map (γ k) :=
    fun k ↦ warschawskiBoundaryMeasure_eq_curveArcLengthMeasure hα0 hα1.le (hΩ k) (M k)
      (hper k) (hcd k) (hreg k) (hinj k) (hrange k)
  change (Measure.pi fun k ↦ warschawskiBoundaryMeasure (M k)) = _
  simp_rw [hγ_eq]
  let _ : ∀ k, SigmaFinite
      ((μI.withDensity (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv (γ k) t‖))).map (γ k)) :=
    fun k ↦ by rw [← hγ_eq k]; infer_instance
  rw [← Measure.pi_map_pi fun k ↦ (hcd k).continuous.measurable.aemeasurable]
  congr 1
  refine pi_withDensity_ofReal_prod (fun _ : Fin n ↦ μI)
    (fun k t ↦ (2 * Real.pi)⁻¹ * ‖deriv (γ k) t‖)
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (norm_nonneg _)) fun k ↦ ?_
  exact (((contDiff_one_iff_deriv.mp (hcd k)).2.norm.const_mul (2 * Real.pi)⁻¹).continuousOn
    |>.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

/-- Bochner integral against `genPolydiscBoundaryMeasure` via any `WarschawskiRiemannMap`s `M`. -/
theorem integral_genPolydiscBoundaryMeasure_eq_torus {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Fin n → ℂ) → E}
    (hg : AEStronglyMeasurable g (genPolydiscBoundaryMeasure hα0 hα1 hΩ)) :
    ∫ z, g z ∂genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      ∫ θ, (∏ k : Fin n, ‖(M k).derivExt (PolydiscHardyCore.circleChar (θ k))‖) •
          g (fun k ↦ (M k).map (PolydiscHardyCore.circleChar (θ k)))
        ∂polydiscTorusMeasure n := by
  have heq := genPolydiscBoundaryMeasure_eq_map_torus hα0 hα1 hΩ M
  have hmap_meas : Measurable (fun θ : Fin n → AddCircle (1 : ℝ) ↦
      fun k ↦ (M k).map (PolydiscHardyCore.circleChar (θ k))) :=
    (continuous_pi fun k ↦ (M k).continuousOn_map.comp_continuous
      (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        simp [PolydiscHardyCore.norm_circleChar]).measurable
  let wNN : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0 :=
    fun θ ↦ ∏ k : Fin n, ‖(M k).derivExt (PolydiscHardyCore.circleChar (θ k))‖₊
  have hw_meas : Measurable wNN := Finset.measurable_prod Finset.univ fun k _ ↦
    (((M k).continuousOn_derivExt.comp_continuous
      (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        simp [PolydiscHardyCore.norm_circleChar]).nnNorm).measurable
  have hcoe : (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ∏ k : Fin n, ‖(M k).derivExt (PolydiscHardyCore.circleChar (θ k))‖ₑ) =
      fun θ ↦ (wNN θ : ℝ≥0∞) := funext fun _ ↦ (map_prod ENNReal.ofNNRealHom _ Finset.univ).symm
  rw [heq] at hg ⊢
  rw [integral_map hmap_meas.aemeasurable hg, hcoe, integral_withDensity_eq_integral_smul hw_meas]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [NNReal.smul_def]; simp only [wNN, NNReal.coe_prod, coe_nnNorm])

/-- Bochner integral against `genPolydiscBoundaryMeasure` along $C^1$ Jordan curves `γ_k`. -/
theorem integral_genPolydiscBoundaryMeasure_eq_arcLength {n : ℕ} {α : ℝ} {Ω : Fin n → Set ℂ}
    {γ : Fin n → ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) (hcd : ∀ k, ContDiff ℝ 1 (γ k))
    (hreg : ∀ k t, deriv (γ k) t ≠ 0) (hinj : ∀ k, Set.InjOn (γ k) (Set.Ico 0 (2 * Real.pi)))
    (hrange : ∀ k, Set.range (γ k) = frontier (Ω k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Fin n → ℂ) → E}
    (hg : AEStronglyMeasurable g (genPolydiscBoundaryMeasure hα0 hα1 hΩ)) :
    ∫ z, g z ∂genPolydiscBoundaryMeasure hα0 hα1 hΩ =
      ((2 * Real.pi)⁻¹ ^ n) •
        ∫ t in Set.univ.pi (fun _ : Fin n ↦ Set.Ico (0 : ℝ) (2 * Real.pi)),
          (∏ k : Fin n, ‖deriv (γ k) (t k)‖) • g (fun k ↦ γ k (t k)) := by
  have heq := genPolydiscBoundaryMeasure_eq_map_arcLength hα0 hα1 hΩ hper hcd hreg hinj hrange
  have hγ_meas : Measurable (fun t : Fin n → ℝ ↦ fun k ↦ γ k (t k)) :=
    (continuous_pi fun k ↦ (hcd k).continuous.comp (continuous_apply k)).measurable
  let wNN : (Fin n → ℝ) → ℝ≥0 :=
    fun t ↦ ∏ k : Fin n, Real.toNNReal ((2 * Real.pi)⁻¹ * ‖deriv (γ k) (t k)‖)
  have hw_meas : Measurable wNN := Finset.measurable_prod Finset.univ fun k _ ↦
    measurable_real_toNNReal.comp (measurable_const.mul
      (((contDiff_one_iff_deriv.mp (hcd k)).2.norm.comp (continuous_apply k)).measurable))
  have hcoe : (fun t : Fin n → ℝ ↦
        ∏ k : Fin n, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖deriv (γ k) (t k)‖)) =
      fun t ↦ (wNN t : ℝ≥0∞) := funext fun _ ↦ (map_prod ENNReal.ofNNRealHom _ Finset.univ).symm
  rw [heq] at hg ⊢
  rw [integral_map hγ_meas.aemeasurable hg, hcoe, integral_withDensity_eq_integral_smul hw_meas,
    ← Measure.restrict_pi_pi]
  change _ = ((2 * Real.pi)⁻¹ ^ n) • ∫ t in Set.univ.pi _, _ ∂Measure.pi (fun _ ↦ volume)
  rw [← integral_smul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun t _ ↦ ?_
  rw [NNReal.smul_def]
  have hw_val : (wNN t : ℝ) = (2 * Real.pi)⁻¹ ^ n * ∏ k : Fin n, ‖deriv (γ k) (t k)‖ := by
    simp only [wNN, NNReal.coe_prod, Real.coe_toNNReal']
    simp_rw [fun k ↦ max_eq_left
      (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (norm_nonneg (deriv (γ k) (t k))))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hw_val, mul_smul]

theorem ae_mem_distinguishedBoundary_genPolydiscBoundaryMeasure {n : ℕ} {α : ℝ}
    {Ω : Fin n → Set ℂ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k)) :
    ∀ᵐ z ∂genPolydiscBoundaryMeasure hα0 hα1 hΩ, z ∈ distinguishedBoundary Ω := by
  let M : ∀ k, WarschawskiRiemannMap (Ω k) :=
    fun k ↦ warschawskiRiemannMapOfCkHolder hα0 hα1 (hΩ k)
  rw [ae_iff, genPolydiscBoundaryMeasure_eq_map_torus hα0 hα1 hΩ M]
  have hmap_meas : Measurable (fun θ : Fin n → AddCircle (1 : ℝ) ↦
      fun k ↦ (M k).map (PolydiscHardyCore.circleChar (θ k))) :=
    (continuous_pi fun k ↦ (M k).continuousOn_map.comp_continuous
      (PolydiscHardyCore.continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        simp [PolydiscHardyCore.norm_circleChar]).measurable
  have hcl : IsClosed (distinguishedBoundary Ω) :=
    distinguishedBoundary_def Ω ▸ isClosed_set_pi fun _ _ ↦ isClosed_frontier
  change ((polydiscTorusMeasure n).withDensity _).map _ (distinguishedBoundary Ω)ᶜ = 0
  rw [Measure.map_apply hmap_meas hcl.measurableSet.compl]
  have hempty : (fun θ : Fin n → AddCircle (1 : ℝ) ↦
      fun k ↦ (M k).map (PolydiscHardyCore.circleChar (θ k))) ⁻¹'
        (distinguishedBoundary Ω)ᶜ = ∅ := by
    ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, mem_distinguishedBoundary_iff,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact fun k ↦ (M k).bijOn_sphere.mapsTo (by
      rw [mem_sphere_zero_iff_norm, PolydiscHardyCore.norm_circleChar])
  simp [hempty]

end SmoothBoundaryMeasure

end Papers.arxiv_1105_4374
