module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo, Xuecheng Pang, "A Non explicit
   counterexample to a problem of quasi-normality", arXiv:1111.0841 (v1),
   https://arxiv.org/abs/1111.0841. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MeromorphicNormal.Marty
public import PaperLib.Analysis.Complex.MeromorphicNormal.QuasiNormal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Pole-Escape Higher-Derivative Quotients, Divergent-to-Infinity Limits, and Normality Necessity

This module formalizes the higher-derivative meromorphic quotient machinery, bounded-degree
polynomial sharpness, the pole-escape convergence lemma for sequences diverging chordally to `∞`,
and the necessity direction of the higher-derivative normality criterion in Shahar Nevo and
Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality* (`arXiv:1111.0841v1`,
2011-11-03), under standard Lean axioms.

## Main declarations
* `recipIteratedQuot`, `differentiableOn_recipIteratedQuot`,
  `tendstoLocallyUniformlyOn_recipIteratedQuot`, `recipIteratedQuot_eq_iteratedDeriv_div_pow`.
* `meromorphicHigherQuotNorm`, `continuousOn_meromorphicHigherQuotNorm`,
  `IsLocallyBoundedHigherQuotOn`, `isLocallyBoundedHigherQuotOn_iff_extended`.
* `meromorphicHigherQuotNorm_boundedDegreePoly_eq_zero`,
  `boundedDegreePoly_higherQuot_and_quasiNormal`.
* `eventually_recipIteratedQuot_of_tendstoChordallyOn_infty`,
  `tendstoLocallyUniformlyOn_recipIteratedQuot_of_tendstoChordallyOn_infty`,
  `tendstoLocallyUniformlyOn_higherDeriv_div_pow_of_tendstoChordallyOn_infty`.
* `poleEscapeHigherQuot`, `norm_higherQuot_le_sup_sphere_of_pole`,
  `isLocallyBoundedHigherQuotOn_of_isNormalMeromorphicOn`.

## Source correspondence
In `main.tex` (`arXiv:1111.0841v1`): eq. `(2)` (lines 234–235), polynomial family
`\hat{\mathcal{F}}_k` (lines 239–250), Lemma 2 (lines 326–352), and the `(⇒)` proof of Theorem 2
(lines 354–401, Cases 1.1, 1.2, and 2, eq. `(6)`).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Function Metric OnePoint Polynomial Set Topology
open scoped Manifold

/-! ### Section 1: Reciprocal iterated differential operator `recipIteratedQuot` -/

/-- Inductive differential operator expressing `f^(ℓ) / f^(ℓ + 1)` as a holomorphic polynomial in
`h = 1 / f` and its derivatives (`1` at `0` and `(h Q_ℓ)' - (ℓ + 2) h' Q_ℓ` at `ℓ + 1`). -/
noncomputable def recipIteratedQuot : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, _ => fun _ ↦ 1
  | ℓ + 1, h => fun z ↦ deriv (fun w ↦ h w * recipIteratedQuot ℓ h w) z -
      ((ℓ : ℂ) + 2) * deriv h z * recipIteratedQuot ℓ h z

theorem recipIteratedQuot_zero (h : ℂ → ℂ) : recipIteratedQuot 0 h = fun _ ↦ 1 := by rfl
@[simp, grind =]
theorem recipIteratedQuot_zero_apply (h : ℂ → ℂ) (z : ℂ) : recipIteratedQuot 0 h z = 1 := by rfl

/-- Step recurrence for `recipIteratedQuot (ℓ + 1)`. -/
theorem recipIteratedQuot_succ (ℓ : ℕ) (h : ℂ → ℂ) (z : ℂ) :
    recipIteratedQuot (ℓ + 1) h z = deriv (fun w ↦ h w * recipIteratedQuot ℓ h w) z -
      ((ℓ : ℂ) + 2) * deriv h z * recipIteratedQuot ℓ h z := by rfl
@[simp, grind =]
theorem recipIteratedQuot_one_apply (h : ℂ → ℂ) (z : ℂ) : recipIteratedQuot 1 h z = -deriv h z := by
  rw [recipIteratedQuot_succ]; simp only [recipIteratedQuot_zero_apply, mul_one]; push_cast; ring
theorem recipIteratedQuot_one (h : ℂ → ℂ) : recipIteratedQuot 1 h = fun z ↦ -deriv h z :=
  funext (recipIteratedQuot_one_apply h)

/-- Local germ invariance of `recipIteratedQuot` under eventual equality in `𝓝 z`. -/
theorem recipIteratedQuot_congr (ℓ : ℕ) {h₁ h₂ : ℂ → ℂ} {z : ℂ} (h : h₁ =ᶠ[𝓝 z] h₂) :
    recipIteratedQuot ℓ h₁ z = recipIteratedQuot ℓ h₂ z := by
  induction ℓ generalizing z with
  | zero => rfl
  | succ m ih =>
    have hp : (fun w ↦ h₁ w * recipIteratedQuot m h₁ w) =ᶠ[𝓝 z]
        fun w ↦ h₂ w * recipIteratedQuot m h₂ w := by
      filter_upwards [h, h.eventually_nhds] with w hw hwn; rw [hw, ih hwn]
    rw [recipIteratedQuot_succ, recipIteratedQuot_succ, hp.deriv_eq, h.deriv_eq, ih h]

/-- Vanishing of `recipIteratedQuot ℓ` on the identically zero function for `1 ≤ ℓ`. -/
@[simp, grind =]
theorem recipIteratedQuot_const_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : ℂ) :
    recipIteratedQuot ℓ (fun _ ↦ (0 : ℂ)) z = 0 := by
  rcases ℓ with _ | m; · omega
  rw [recipIteratedQuot_succ, show (fun w ↦ (0 : ℂ) * recipIteratedQuot m (fun _ ↦ 0) w) =
    fun _ ↦ 0 from funext fun _ ↦ zero_mul _]; simp

/-- Holomorphy of `recipIteratedQuot ℓ h` on any open planar set `U` where `h` is holomorphic. -/
theorem differentiableOn_recipIteratedQuot (ℓ : ℕ) {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (recipIteratedQuot ℓ h) U := by
  induction ℓ with
  | zero => exact differentiableOn_const 1
  | succ m ih =>
    exact (((hh.mul ih).deriv hU).sub (((hh.deriv hU).const_mul ((m : ℂ) + 2)).mul ih)).congr
      fun z _ ↦ (recipIteratedQuot_succ m h z).symm

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {l : Filter ι} (c : ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun (_ : ι) (_ : ℂ) ↦ c) (fun _ ↦ c) l U :=
  Metric.tendstoLocallyUniformlyOn_iff.mpr fun _ hε _ _ ↦
    ⟨U, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩

/-- Locally uniform continuity of `recipIteratedQuot ℓ` on open planar sets `U`. -/
theorem tendstoLocallyUniformlyOn_recipIteratedQuot {ι : Type*} {l : Filter ι} (ℓ : ℕ)
    {H : ι → ℂ → ℂ} {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : ∀ᶠ i in l, DifferentiableOn ℂ (H i) U) (hconv : TendstoLocallyUniformlyOn H h l U) :
    TendstoLocallyUniformlyOn (fun i ↦ recipIteratedQuot ℓ (H i)) (recipIteratedQuot ℓ h) l U := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ _ _ ↦ ⟨U, self_mem_nhdsWithin, eventually_bot⟩
  have hh : DifferentiableOn ℂ h U := hconv.differentiableOn hH hU
  induction ℓ with
  | zero => exact tendstoLocallyUniformlyOn_const_fun 1 U
  | succ m ih =>
    have hQ := differentiableOn_recipIteratedQuot m hU hh
    have ht1 := (hconv.mul₀ ih hh.continuousOn hQ.continuousOn).deriv
      (hH.mono fun i hi ↦ hi.mul (differentiableOn_recipIteratedQuot m hU hi)) hU
    have ht2 := ((tendstoLocallyUniformlyOn_const_fun ((m : ℂ) + 2) U).mul₀ (hconv.deriv hH hU)
      continuousOn_const (hh.deriv hU).continuousOn).mul₀ ih
      (continuousOn_const.mul (hh.deriv hU).continuousOn) hQ.continuousOn
    exact ((ht1.sub ht2).congr_right fun z _ ↦ (recipIteratedQuot_succ m h z).symm).congr
      fun i z _ ↦ (recipIteratedQuot_succ m (H i) z).symm

private lemma differentiableOn_iteratedDeriv_open (m : ℕ) {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) : DifferentiableOn ℂ (iteratedDeriv m f) V := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hV

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_open {ι : Type*} {l : Filter ι} (m : ℕ)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hconv : TendstoLocallyUniformlyOn F f l U) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv m (F i)) (iteratedDeriv m f) l U := by
  induction m with
  | zero => simpa using hconv
  | succ m ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (hF.mono fun _ hi ↦ differentiableOn_iteratedDeriv_open m hU hi) hU

/-- Agreement of `recipIteratedQuot ℓ h` with `f^(ℓ) / f^(ℓ + 1)` on open `V` when `h = f⁻¹`. -/
theorem recipIteratedQuot_eq_iteratedDeriv_div_pow (ℓ : ℕ) {f h : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (hne : ∀ z ∈ V, f z ≠ 0)
    (hh : EqOn h (fun z ↦ (f z)⁻¹) V) {z : ℂ} (hz : z ∈ V) :
    recipIteratedQuot ℓ h z = iteratedDeriv ℓ f z / f z ^ (ℓ + 1) := by
  have hdh : ∀ w ∈ V, deriv h w = -deriv f w / f w ^ 2 := fun w hw ↦ by
    have hev : h =ᶠ[𝓝 w] fun y ↦ (f y)⁻¹ := Eventually.mono (hV.mem_nhds hw) hh
    rw [hev.deriv_eq, deriv_fun_inv'' (hf.differentiableAt (hV.mem_nhds hw)) (hne w hw)]
  induction ℓ generalizing z with
  | zero => simp [div_self (hne z hz)]
  | succ k ih =>
    rw [recipIteratedQuot_succ, hdh z hz, ih hz]
    have hp : (fun w ↦ h w * recipIteratedQuot k h w) =ᶠ[𝓝 z]
        fun w ↦ iteratedDeriv k f w / f w ^ (k + 2) := by
      filter_upwards [hV.mem_nhds hz] with w hw
      rw [hh hw, ih hw, pow_succ (f w) (k + 1), inv_mul_eq_div, div_div]
    have hfk := (differentiableOn_iteratedDeriv_open k hV hf).differentiableAt (hV.mem_nhds hz)
    have hfd := hf.differentiableAt (hV.mem_nhds hz)
    have hfz := hne z hz
    rw [hp.deriv_eq, deriv_fun_div hfk (hfd.fun_pow (k + 2)) (pow_ne_zero (k + 2) hfz),
      show deriv (iteratedDeriv k f) z = iteratedDeriv (k + 1) f z from
        (congrFun iteratedDeriv_succ z).symm, deriv_fun_pow hfd (k + 2), pow_succ' (f z) (k + 1)]
    push_cast; field_simp [hfz, pow_ne_zero (k + 1) hfz]; ring

/-! ### Section 2: Higher-derivative quotient modulus and extension across poles -/

/-- Extended higher-derivative quotient modulus `|f^(k)(z)| / (1 + |f(z)|^(k + 1))` on
`ℂ → OnePoint ℂ`, equal to `‖recipIteratedQuot k (OnePoint.invChart ∘ f) z‖` at `f z = ∞`. -/
noncomputable def meromorphicHigherQuotNorm (k : ℕ) (f : ℂ → OnePoint ℂ) (z : ℂ) : ℝ :=
  (f z).elim ‖recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z‖
    (fun u ↦ ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ / (1 + ‖u‖ ^ (k + 1)))

theorem meromorphicHigherQuotNorm_def (k : ℕ) (f : ℂ → OnePoint ℂ) (z : ℂ) :
    meromorphicHigherQuotNorm k f z = (f z).elim
      ‖recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z‖
      (fun u ↦ ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ /
        (1 + ‖u‖ ^ (k + 1))) := by rfl

@[simp, grind =]
theorem meromorphicHigherQuotNorm_of_eq_infty {k : ℕ} {f : ℂ → OnePoint ℂ} {z : ℂ} (h : f z = ∞) :
    meromorphicHigherQuotNorm k f z = ‖recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z‖ :=
  by rw [meromorphicHigherQuotNorm_def, h]; rfl

/-- Evaluation of `meromorphicHigherQuotNorm` at any regular point `f z ≠ ∞`. -/
theorem meromorphicHigherQuotNorm_of_ne_infty {k : ℕ} {f : ℂ → OnePoint ℂ} {z : ℂ} (h : f z ≠ ∞) :
    meromorphicHigherQuotNorm k f z = ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ /
      (1 + ‖OnePoint.affineChart (f z)‖ ^ (k + 1)) := by
  induction hfz : f z using OnePoint.rec with
  | infty => exact absurd hfz h | coe _ => simp [meromorphicHigherQuotNorm_def, hfz]

@[simp]
theorem meromorphicHigherQuotNorm_coe_comp (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    meromorphicHigherQuotNorm k (fun w ↦ (g w : OnePoint ℂ)) z =
      ‖iteratedDeriv k g z‖ / (1 + ‖g z‖ ^ (k + 1)) := by simp [meromorphicHigherQuotNorm_def]

@[simp]
theorem meromorphicHigherQuotNorm_nonneg (k : ℕ) (f : ℂ → OnePoint ℂ) (z : ℂ) :
    0 ≤ meromorphicHigherQuotNorm k f z := by
  rw [meromorphicHigherQuotNorm_def]; induction f z using OnePoint.rec with
  | infty => exact norm_nonneg _ | coe u => change 0 ≤ _ / (1 + ‖u‖ ^ (k + 1)); positivity

private lemma invChart_eq_inv_affineChart (x : OnePoint ℂ) :
    OnePoint.invChart x = (OnePoint.affineChart x)⁻¹ :=
  (affineChart_recipSphere x).symm.trans (affineChart_recipSphere_eq_inv x)
private lemma affineChart_ne_zero_of_ne_infty_of_ne_zero {x : OnePoint ℂ} (hfin : x ≠ ∞)
    (h0 : x ≠ ((0 : ℂ) : OnePoint ℂ)) : OnePoint.affineChart x ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hfin | coe u => exact fun hu ↦ h0 (by simpa using hu)
private lemma recipIteratedQuot_invChart_eq_of_ne_infty_of_ne_zero (k : ℕ) {f : ℂ → OnePoint ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z : ℂ} (hz : z ∈ U)
    (hfin : f z ≠ ∞) (hne0 : f z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z =
      iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z /
        OnePoint.affineChart (f z) ^ (k + 1) := by
  have hf_cont : ContinuousAt f z := ((hf z hz).mdifferentiableAt (hU.mem_nhds hz)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hz)
    (inter_mem (hf_cont.eventually (isOpen_ne.mem_nhds hfin))
      (hf_cont.eventually (isOpen_ne.mem_nhds hne0))))
  exact recipIteratedQuot_eq_iteratedDeriv_div_pow k isOpen_ball
    (differentiableOn_affineChart_comp isOpen_ball (hf.mono fun w hw ↦ (hball hw).1)
      fun w hw ↦ (hball hw).2.1)
    (fun w hw ↦ affineChart_ne_zero_of_ne_infty_of_ne_zero (hball hw).2.1 (hball hw).2.2)
    (fun w _ ↦ invChart_eq_inv_affineChart (f w)) (mem_ball_self hr)

/-- Reciprocal-chart representation of `meromorphicHigherQuotNorm k f z` whenever `f z ≠ 0`. -/
theorem meromorphicHigherQuotNorm_of_ne_zero (k : ℕ) {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) {z : ℂ} (hz : z ∈ D)
    (hfz0 : f z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    meromorphicHigherQuotNorm k f z = ‖recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z‖ /
      (1 + ‖OnePoint.invChart (f z)‖ ^ (k + 1)) := by
  by_cases hfin : f z = ∞
  · rw [meromorphicHigherQuotNorm_of_eq_infty hfin, hfin, OnePoint.invChart_infty, norm_zero,
      zero_pow (Nat.succ_ne_zero k), add_zero, div_one]
  · rw [meromorphicHigherQuotNorm_of_ne_infty hfin,
      recipIteratedQuot_invChart_eq_of_ne_infty_of_ne_zero k hD hf hz hfin hfz0,
      invChart_eq_inv_affineChart (f z), norm_div, norm_pow, norm_inv, inv_pow]
    have hp : ‖OnePoint.affineChart (f z)‖ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1)
      (norm_ne_zero_iff.mpr (affineChart_ne_zero_of_ne_infty_of_ne_zero hfin hfz0))
    field_simp [hp, (by positivity : 1 + ‖OnePoint.affineChart (f z)‖ ^ (k + 1) ≠ 0),
      (by positivity : 1 + (‖OnePoint.affineChart (f z)‖ ^ (k + 1))⁻¹ ≠ 0)]; ring

/-- Continuity of `meromorphicHigherQuotNorm k f` at every point of `D`, including poles of `f`. -/
theorem continuousAt_meromorphicHigherQuotNorm (k : ℕ) {f : ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hz₀ : z₀ ∈ D) :
    ContinuousAt (meromorphicHigherQuotNorm k f) z₀ := by
  have hf_cont : ContinuousAt f z₀ := ((hf z₀ hz₀).mdifferentiableAt (hD.mem_nhds hz₀)).continuousAt
  have hden_ne (u : ℂ) : (1 : ℝ) + ‖u‖ ^ (k + 1) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (norm_nonneg u) _))
  by_cases hfin : f z₀ = ∞
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hz₀)
      (hf_cont.eventually (isOpen_ne.mem_nhds (hfin ▸ OnePoint.infty_ne_coe 0))))
    have hh_diff : DifferentiableOn ℂ (fun w ↦ OnePoint.invChart (f w)) (ball z₀ r) := by
      simpa only [invChart_eq_inv_affineChart] using differentiableOn_inv_affineChart_comp
        isOpen_ball (hf.mono fun w hw ↦ (hball hw).1) fun w hw ↦ (hball hw).2
    have hmem : ball z₀ r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self hr)
    exact (((differentiableOn_recipIteratedQuot k isOpen_ball hh_diff).continuousOn.continuousAt
      hmem).norm.div (continuousAt_const.add ((hh_diff.continuousOn.continuousAt hmem).norm.pow _))
      (hden_ne _)).congr (Eventually.mono hmem fun z hz ↦
        (meromorphicHigherQuotNorm_of_ne_zero k hD hf (hball hz).1 (hball hz).2).symm)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hD.mem_nhds hz₀) (hf_cont.eventually (isOpen_ne.mem_nhds hfin)))
    have hg_diff := differentiableOn_affineChart_comp isOpen_ball
      (hf.mono fun w hw ↦ (hball hw).1) fun w hw ↦ (hball hw).2
    have hmem : ball z₀ r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self hr)
    exact (((differentiableOn_iteratedDeriv_open k isOpen_ball hg_diff).continuousOn.continuousAt
      hmem).norm.div (continuousAt_const.add ((hg_diff.continuousOn.continuousAt hmem).norm.pow _))
      (hden_ne _)).congr (Eventually.mono hmem fun z hz ↦
        (meromorphicHigherQuotNorm_of_ne_infty (hball hz).2).symm)

/-- Continuity of `meromorphicHigherQuotNorm k f` across an open domain `D`. -/
theorem continuousOn_meromorphicHigherQuotNorm (k : ℕ) {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    ContinuousOn (meromorphicHigherQuotNorm k f) D :=
  fun _ hz ↦ (continuousAt_meromorphicHigherQuotNorm k hD hf hz).continuousWithinAt

/-- Local uniform boundedness on `D` of `|f^(k)(z)| / (1 + |f(z)|^(k + 1))` on `{z | f z ≠ ∞}`. -/
def IsLocallyBoundedHigherQuotOn (k : ℕ) (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) : Prop :=
  ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, f z ≠ ∞ →
    ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ /
      (1 + ‖OnePoint.affineChart (f z)‖ ^ (k + 1)) ≤ M
theorem isLocallyBoundedHigherQuotOn_def (k : ℕ) (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) :
    IsLocallyBoundedHigherQuotOn k ℱ D ↔ ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K,
      f z ≠ ∞ → ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ /
        (1 + ‖OnePoint.affineChart (f z)‖ ^ (k + 1)) ≤ M := by rfl
@[simp, grind =]
theorem isLocallyBoundedHigherQuotOn_iff {k : ℕ} {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} :
    IsLocallyBoundedHigherQuotOn k ℱ D ↔ ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K,
      f z ≠ ∞ → ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z‖ /
        (1 + ‖OnePoint.affineChart (f z)‖ ^ (k + 1)) ≤ M := by rfl

/-- Equivalence between regular-locus and extended local uniform boundedness across poles. -/
theorem isLocallyBoundedHigherQuotOn_iff_extended {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    IsLocallyBoundedHigherQuotOn k ℱ D ↔
      ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, meromorphicHigherQuotNorm k f z ≤ M := by
  refine ⟨fun h K hKD hK ↦ ?_, fun h K hKD hK ↦ ?_⟩
  · obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hD hKD
    obtain ⟨M, hM⟩ := h (cthickening δ K) hKδ hK.cthickening
    refine ⟨max M 0, fun f hf z₀ hz₀ ↦ ?_⟩
    have hball_cth := ball_subset_closedBall.trans (closedBall_subset_cthickening hz₀ δ)
    by_cases hall_inf : ∀ z ∈ ball z₀ δ, f z = ∞
    · have hev_zero : (fun w ↦ OnePoint.invChart (f w)) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw; simp [hall_inf w hw]
      rw [meromorphicHigherQuotNorm_of_eq_infty (hall_inf z₀ (mem_ball_self hδ)),
        recipIteratedQuot_congr k hev_zero, recipIteratedQuot_const_zero hk, norm_zero]
      exact le_max_right M 0
    · push Not at hall_inf; obtain ⟨w₀, hw₀_ball, hw₀_fin⟩ := hall_inf
      by_contra hgt; rw [not_le] at hgt
      have hU_mem := inter_mem (isOpen_ball.mem_nhds (mem_ball_self hδ))
        ((continuousAt_meromorphicHigherQuotNorm k hD (hℱ f hf) (hKD hz₀)).eventually
          (lt_mem_nhds hgt))
      obtain ⟨z₁, ⟨hz₁_ball, hz₁_gt⟩, hz₁_fin⟩ :
          ∃ z ∈ ball z₀ δ ∩ {z | max M 0 < meromorphicHigherQuotNorm k f z}, f z ≠ ∞ := by
        by_contra hall_U_inf; push Not at hall_U_inf
        exact hw₀_fin (eqOn_const_of_mdifferentiableOn_of_eventuallyEq isOpen_ball
          (convex_ball z₀ δ).isPreconnected ((hℱ f hf).mono (hball_cth.trans hKδ))
          (mem_ball_self hδ) (Eventually.mono hU_mem hall_U_inf) w₀ hw₀_ball)
      change max M 0 < meromorphicHigherQuotNorm k f z₁ at hz₁_gt
      rw [meromorphicHigherQuotNorm_of_ne_infty hz₁_fin] at hz₁_gt
      exact not_lt_of_ge ((hM f hf z₁ (hball_cth hz₁_ball) hz₁_fin).trans (le_max_left M 0)) hz₁_gt
  · obtain ⟨M, hM⟩ := h K hKD hK
    exact ⟨M, fun f hf z hz hfin ↦ meromorphicHigherQuotNorm_of_ne_infty hfin ▸ hM f hf z hz⟩

/-! ### Section 3: Bounded-degree polynomial sharpness and quasi-normality -/

/-- Polynomials of degree at most `k - 1` (`1 ≤ k`) have identically zero `k`-th higher-derivative
quotient across `ℂ`. -/
@[simp, grind =]
theorem meromorphicHigherQuotNorm_boundedDegreePoly_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {f : ℂ → OnePoint ℂ} (hf : f ∈ boundedDegreePolySphereFamily (k - 1)) (z : ℂ) :
    meromorphicHigherQuotNorm k f z = 0 := by
  obtain ⟨P, hP_deg, hfP⟩ := mem_boundedDegreePolySphereFamily_iff.mp hf
  rw [funext hfP, meromorphicHigherQuotNorm_coe_comp,
    Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P k (by omega)]; simp

/-- For `2 ≤ k` and nonempty open `D`, polynomials of degree at most `k - 1` have locally bounded
`k`-th quotient on `D`, fail to be normal, and have exact quasi-normality order `k - 1` on `D`. -/
theorem boundedDegreePoly_higherQuot_and_quasiNormal {k : ℕ} (hk : 2 ≤ k) {D : Set ℂ}
    (hD : IsOpen D) (hne : D.Nonempty) :
    IsLocallyBoundedHigherQuotOn k (boundedDegreePolySphereFamily (k - 1)) D ∧
      ¬ IsNormalMeromorphicOn (boundedDegreePolySphereFamily (k - 1)) D ∧
      IsQuasiNormalOfExactOrderOn (boundedDegreePolySphereFamily (k - 1)) D (k - 1) := by
  have hqn := isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily_sub_one hk hD hne
  refine ⟨(isLocallyBoundedHigherQuotOn_iff_extended (by omega) hD
      fun _ hf ↦ mdifferentiableOn_of_mem_boundedDegreePolySphereFamily hf D).mpr
    fun _ _ _ ↦ ⟨0, fun _ hf z _ ↦
      (meromorphicHigherQuotNorm_boundedDegreePoly_eq_zero (by omega) hf z).le⟩, hqn.2, hqn.1⟩

/-! ### Section 4: Pole-escape convergence when `f_n` diverges chordally to `∞` -/

/-- On any relatively compact open subset `U` (`IsCompact (closure U)`, `closure U ⊆ D`), if `f_n`
converges chordally to `∞` on `D`, then eventually `f_n` omits `0` on `closure U`,
`recipIteratedQuot ℓ (OnePoint.invChart ∘ f_n)` is holomorphic on `U`, and agrees with
`f_n^(ℓ)(z) / f_n(z)^(ℓ + 1)` at every regular point `f_n z ≠ ∞` in `U`. -/
theorem eventually_recipIteratedQuot_of_tendstoChordallyOn_infty (ℓ : ℕ)
    {f : ℕ → ℂ → OnePoint ℂ} {D U : Set ℂ} (hD : IsOpen D) (hU : IsOpen U)
    (hclU_cpt : IsCompact (closure U)) (hclU_sub : closure U ⊆ D)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) D)
    (hconv : TendstoChordallyOn f (fun _ ↦ (∞ : OnePoint ℂ)) atTop D) :
    ∀ᶠ n in atTop, (∀ z ∈ closure U, f n z ≠ ((0 : ℂ) : OnePoint ℂ)) ∧
      DifferentiableOn ℂ (recipIteratedQuot ℓ (fun w ↦ OnePoint.invChart (f n w))) U ∧
      ∀ z ∈ U, f n z ≠ ∞ → recipIteratedQuot ℓ (fun w ↦ OnePoint.invChart (f n w)) z =
        iteratedDeriv ℓ (fun w ↦ OnePoint.affineChart (f n w)) z /
          OnePoint.affineChart (f n z) ^ (ℓ + 1) := by
  have hUD : U ⊆ D := subset_closure.trans hclU_sub
  filter_upwards [hconv.eventually_ne_zero_of_infty_of_isCompact hclU_sub hclU_cpt] with n hne0
  have hh_diff : DifferentiableOn ℂ (fun w ↦ OnePoint.invChart (f n w)) U := by
    simpa only [invChart_eq_inv_affineChart] using differentiableOn_inv_affineChart_comp
      hU ((hf n).mono hUD) fun z hz ↦ hne0 z (subset_closure hz)
  exact ⟨hne0, differentiableOn_recipIteratedQuot ℓ hU hh_diff, fun z hz hfin ↦
    recipIteratedQuot_invChart_eq_of_ne_infty_of_ne_zero ℓ hD (hf n) (hUD hz) hfin
      (hne0 z (subset_closure hz))⟩

/-- If meromorphic maps `f_n : ℂ → OnePoint ℂ` on open `D` converge chordally to `∞` on `D`, then
`recipIteratedQuot ℓ (OnePoint.invChart ∘ f_n)` converges locally uniformly to `0` on `D`. -/
theorem tendstoLocallyUniformlyOn_recipIteratedQuot_of_tendstoChordallyOn_infty {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {f : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) D)
    (hconv : TendstoChordallyOn f (fun _ ↦ (∞ : OnePoint ℂ)) atTop D) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ recipIteratedQuot ℓ (fun w ↦ OnePoint.invChart (f n w)) z)
      (fun _ ↦ 0) atTop D := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε z₀ hz₀
  obtain ⟨r, hr, hcb_D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hz₀)
  have hball_D : ball z₀ r ⊆ D := ball_subset_closedBall.trans hcb_D
  have hev_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun w ↦ OnePoint.invChart (f n w)) (ball z₀ r) :=
    (hconv.eventually_ne_zero_of_infty_of_isCompact hcb_D (isCompact_closedBall z₀ r)).mono
      fun n hne0 ↦ (differentiableOn_inv_affineChart_comp isOpen_ball ((hf n).mono hball_D)
        fun z hz ↦ hne0 z (ball_subset_closedBall hz)).congr
          fun w _ ↦ invChart_eq_inv_affineChart (f n w)
  have hinv_conv : TendstoLocallyUniformlyOn (fun n w ↦ OnePoint.invChart (f n w))
      (0 : ℂ → ℂ) atTop (ball z₀ r) := by
    simpa only [invChart_eq_inv_affineChart] using
      (hconv.mono hball_D).tendstoLocallyUniformlyOn_inv_affineChart
  have hQ_conv := (tendstoLocallyUniformlyOn_recipIteratedQuot ℓ isOpen_ball hev_diff
    hinv_conv).congr_right fun z _ ↦ recipIteratedQuot_const_zero hℓ z
  obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hQ_conv ε hε z₀ (mem_ball_self hr)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨ball z₀ (min r δ),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hδ))), ?_⟩
  filter_upwards [hev] with n hn y hy
  exact hn y (hsub ⟨ball_subset_ball (min_le_right r δ) hy, ball_subset_ball (min_le_left r δ) hy⟩)

/-- Pointwise affine-chart version: if meromorphic maps `f_n : ℂ → OnePoint ℂ` on open `D` converge
chordally to `∞` on `D`, then `iteratedDeriv ℓ (OnePoint.affineChart ∘ f_n) z /
OnePoint.affineChart (f_n z) ^ (ℓ + 1)` converges locally uniformly to `0` on `D` (`1 ≤ ℓ`). -/
theorem tendstoLocallyUniformlyOn_higherDeriv_div_pow_of_tendstoChordallyOn_infty {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {f : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) D)
    (hconv : TendstoChordallyOn f (fun _ ↦ (∞ : OnePoint ℂ)) atTop D) :
    TendstoLocallyUniformlyOn (fun n z ↦ iteratedDeriv ℓ (fun w ↦ OnePoint.affineChart (f n w)) z /
      OnePoint.affineChart (f n z) ^ (ℓ + 1)) (fun _ ↦ 0) atTop D := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε z₀ hz₀
  obtain ⟨r, hr, hcb_D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hz₀)
  have hcl : closure (ball z₀ r) = closedBall z₀ r := closure_ball z₀ hr.ne'
  have hev_ag := eventually_recipIteratedQuot_of_tendstoChordallyOn_infty ℓ hD isOpen_ball
    (hcl ▸ isCompact_closedBall z₀ r) (hcl ▸ hcb_D) hf hconv
  obtain ⟨t, ht, hev_Q⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
    (tendstoLocallyUniformlyOn_recipIteratedQuot_of_tendstoChordallyOn_infty hℓ hD hf hconv)
    ε hε z₀ hz₀
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨ball z₀ (min r δ),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr hδ))), ?_⟩
  filter_upwards [hev_Q, hev_ag] with n hn ⟨_, _, hag⟩ y hy
  have hy_r : y ∈ ball z₀ r := ball_subset_ball (min_le_left r δ) hy
  by_cases hfin : f n y = ∞
  · simp [hfin, zero_pow (Nat.succ_ne_zero ℓ), hε]
  · rw [← hag y hy_r hfin]
    exact hn y (hsub ⟨ball_subset_ball (min_le_right r δ) hy, hcb_D (ball_subset_closedBall hy_r)⟩)

/-! ### Section 5: Maximum Modulus Principle near poles and necessity of local boundedness -/

/-- Reciprocal-chart holomorphic quotient `recipIteratedQuot k (OnePoint.invChart ∘ f) z /
(1 + OnePoint.invChart (f z) ^ (k + 1))`, extending `f^(k)(z) / (1 + f(z)^(k + 1))` across poles. -/
noncomputable def poleEscapeHigherQuot (k : ℕ) (f : ℂ → OnePoint ℂ) (z : ℂ) : ℂ :=
  recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z / (1 + OnePoint.invChart (f z) ^ (k + 1))
theorem poleEscapeHigherQuot_def (k : ℕ) (f : ℂ → OnePoint ℂ) :
    poleEscapeHigherQuot k f = fun z ↦ recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z /
      (1 + OnePoint.invChart (f z) ^ (k + 1)) := by rfl
@[simp, grind =]
theorem poleEscapeHigherQuot_apply (k : ℕ) (f : ℂ → OnePoint ℂ) (z : ℂ) :
    poleEscapeHigherQuot k f z = recipIteratedQuot k (fun w ↦ OnePoint.invChart (f w)) z /
      (1 + OnePoint.invChart (f z) ^ (k + 1)) := by rfl

private lemma norm_one_add_pow_ge_half {w : ℂ} {m : ℕ} (hm : 1 ≤ m) (hw : ‖w‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + w ^ m‖ := by
  have h1 : ‖w ^ m‖ ≤ (1 / 2 : ℝ) ^ 1 := (norm_pow w m).le.trans
    ((pow_le_pow_left₀ (norm_nonneg w) hw m).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hm))
  have htri := norm_sub_norm_le (1 : ℂ) (-(w ^ m))
  rw [sub_neg_eq_add, norm_one, norm_neg] at htri; rw [pow_one] at h1; linarith
private lemma le_biSup_of_bddAbove {S : Set ℂ} {φ : ℂ → ℝ} (hbdd : BddAbove (φ '' S))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ S) : φ ζ₀ ≤ ⨆ ζ ∈ S, φ ζ := by
  let ψ : ℂ → ℝ := fun ζ ↦ ⨆ (_ : ζ ∈ S), φ ζ
  have hψ_m {ζ : ℂ} (h : ζ ∈ S) : ψ ζ = φ ζ := by
    dsimp [ψ]; rw [iSup, show range (fun _ : ζ ∈ S ↦ φ ζ) = {φ ζ} by ext; simp [h], csSup_singleton]
  have hψ_n {ζ : ℂ} (h : ζ ∉ S) : ψ ζ = 0 := by
    dsimp [ψ]; rw [iSup, show range (fun _ : ζ ∈ S ↦ φ ζ) = ∅ by ext; simp [h], Real.sSup_empty]
  obtain ⟨B, hB⟩ := hbdd; refine (hψ_m hζ₀).symm.trans_le (le_ciSup ⟨max B 0, ?_⟩ ζ₀)
  rintro _ ⟨ζ, rfl⟩; by_cases h : ζ ∈ S
  · exact (hψ_m h).trans_le ((hB (mem_image_of_mem φ h)).trans (le_max_left B 0))
  · exact (hψ_n h).trans_le (le_max_right B 0)

private lemma poleEscapeHigherQuot_eq_of_ne_infty_of_ne_zero (k : ℕ) {f : ℂ → OnePoint ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z : ℂ} (hz : z ∈ U)
    (hfin : f z ≠ ∞) (hne0 : f z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    poleEscapeHigherQuot k f z = iteratedDeriv k (fun w ↦ OnePoint.affineChart (f w)) z /
      (1 + OnePoint.affineChart (f z) ^ (k + 1)) := by
  rw [poleEscapeHigherQuot_apply,
    recipIteratedQuot_invChart_eq_of_ne_infty_of_ne_zero k hU hf hz hfin hne0,
    invChart_eq_inv_affineChart (f z), inv_pow]
  have hp := pow_ne_zero (k + 1) (affineChart_ne_zero_of_ne_infty_of_ne_zero hfin hne0)
  rw [div_div, mul_add, mul_one, mul_inv_cancel₀ hp, add_comm]

/-- Maximum Modulus Principle pole-escape estimate near an isolated pole `z₀` of a nonconstant-`∞`
chordal limit `g`: on a small disc `ball z₀ r` where `|f_n| ≥ 2` off poles, `poleEscapeHigherQuot`
is holomorphic, agrees with `f_n^(k) / (1 + f_n^(k + 1))` at regular points, dominates
`meromorphicHigherQuotNorm` on `closedBall z₀ (r / 2)`, and is eventually bounded on
`closedBall z₀ (r / 2)` by `(⨆ ζ ∈ sphere z₀ (r / 2), ‖g^(k)(ζ) / (1 + g(ζ)^(k + 1))‖) + 1`. -/
theorem norm_higherQuot_le_sup_sphere_of_pole (k : ℕ) {f : ℕ → ℂ → OnePoint ℂ}
    {g : ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) D) (hconv : TendstoChordallyOn f g atTop D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hgz₀ : g z₀ = ∞) (hnc : ¬ ∀ z ∈ D, g z = ∞) :
    ∃ r > 0, closedBall z₀ r ⊆ D ∧
      (∀ z ∈ ball z₀ r \ {z₀}, g z ≠ ∞ ∧ 2 ≤ ‖OnePoint.affineChart (g z)‖) ∧
      ∀ᶠ n in atTop, (∀ z ∈ ball z₀ r, f n z ≠ ∞ → 2 ≤ ‖OnePoint.affineChart (f n z)‖) ∧
        DifferentiableOn ℂ (poleEscapeHigherQuot k (f n)) (ball z₀ r) ∧
        (∀ z ∈ ball z₀ r, f n z ≠ ∞ → poleEscapeHigherQuot k (f n) z =
          iteratedDeriv k (fun w ↦ OnePoint.affineChart (f n w)) z /
            (1 + OnePoint.affineChart (f n z) ^ (k + 1))) ∧
        (∀ z ∈ closedBall z₀ (r / 2),
          meromorphicHigherQuotNorm k (f n) z ≤ ‖poleEscapeHigherQuot k (f n) z‖) ∧
        (∀ z ∈ closedBall z₀ (r / 2), ‖poleEscapeHigherQuot k (f n) z‖ ≤
          (⨆ ζ ∈ sphere z₀ (r / 2), ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ /
            (1 + OnePoint.affineChart (g ζ) ^ (k + 1))‖) + 1) := by
  have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D := hconv.mdifferentiableOn hD (Eventually.of_forall hf)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hz₀)
    (((hg z₀ hz₀).mdifferentiableAt (hD.mem_nhds hz₀)).continuousAt.eventually
      (isOpen_ne.mem_nhds (hgz₀ ▸ OnePoint.infty_ne_coe 0))))
  have hδ₀_D : ball z₀ δ₀ ⊆ D := fun z hz ↦ (hball₀ hz).1
  have hδ₀_ne0 : ∀ z ∈ ball z₀ δ₀, g z ≠ ((0 : ℂ) : OnePoint ℂ) := fun z hz ↦ (hball₀ hz).2
  let h_lim : ℂ → ℂ := fun w ↦ OnePoint.invChart (g w)
  have hh_lim_diff : DifferentiableOn ℂ h_lim (ball z₀ δ₀) := by
    simpa only [h_lim, invChart_eq_inv_affineChart] using
      differentiableOn_inv_affineChart_comp isOpen_ball (hg.mono hδ₀_D) hδ₀_ne0
  have hh_not_ev0 : ¬ (∀ᶠ z in 𝓝 z₀, h_lim z = 0) := fun hev0 ↦ hnc <| by
    refine eqOn_const_of_mdifferentiableOn_of_eventuallyEq hD hconn hg hz₀ ?_
    filter_upwards [hev0, isOpen_ball.mem_nhds (mem_ball_self hδ₀)] with z hz0 hz_ball
    by_contra hne_inf; exact affineChart_ne_zero_of_ne_infty_of_ne_zero hne_inf (hδ₀_ne0 z hz_ball)
      (inv_eq_zero.mp (by simpa [h_lim, invChart_eq_inv_affineChart] using hz0))
  have hpunct_ne0 : ∀ᶠ z in 𝓝[≠] z₀, h_lim z ≠ 0 :=
    (((hh_lim_diff.analyticOnNhd isOpen_ball) z₀
      (mem_ball_self hδ₀)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hh_not_ev0
  have hh_small : {z : ℂ | ‖h_lim z‖ < 1 / 3} ∈ 𝓝 z₀ := by
    have hz₀_val : ‖h_lim z₀‖ = 0 := by simp [h_lim, hgz₀]
    exact (hh_lim_diff.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ₀))).norm.eventually
      (hz₀_val ▸ gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 3))
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((isOpen_ball.eventually_mem (mem_ball_self hδ₀)).and hh_small).and
      (eventually_nhdsWithin_iff.mp hpunct_ne0))
  let r := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcb_r_ball₀ : closedBall z₀ r ⊆ ball z₀ r₀ := closedBall_subset_ball (half_lt_self hr₀)
  have hcb_r₀_δ₀ : closedBall z₀ r₀ ⊆ ball z₀ δ₀ := fun z hz ↦ (hr₀_prop hz).1.1
  have hcb_r₀_D : closedBall z₀ r₀ ⊆ D := hcb_r₀_δ₀.trans hδ₀_D
  have hcb_r_D : closedBall z₀ r ⊆ D := (hcb_r_ball₀.trans ball_subset_closedBall).trans hcb_r₀_D
  have hg_punct : ∀ z ∈ ball z₀ r \ {z₀}, g z ≠ ∞ ∧ 2 ≤ ‖OnePoint.affineChart (g z)‖ := by
    rintro z ⟨hz_ball, hz_ne⟩
    have hz_r₀ := ball_subset_closedBall (hcb_r_ball₀ (ball_subset_closedBall hz_ball))
    have hg_fin : g z ≠ ∞ := fun hinf ↦ (hr₀_prop hz_r₀).2 hz_ne (by simp [h_lim, hinf])
    have hhl_lt : ‖h_lim z‖ < 1 / 3 := (hr₀_prop hz_r₀).1.2
    rw [show h_lim z = (OnePoint.affineChart (g z))⁻¹ from invChart_eq_inv_affineChart (g z),
      norm_inv] at hhl_lt
    have hu_pos := norm_pos_iff.mpr
      (affineChart_ne_zero_of_ne_infty_of_ne_zero hg_fin (hδ₀_ne0 z (hcb_r₀_δ₀ hz_r₀)))
    exact ⟨hg_fin, by linarith [(inv_lt_iff_one_lt_mul₀' hu_pos).mp hhl_lt]⟩
  have hrec_conv := tendstoChordallyOn_recipSphere_iff.mpr (hconv.mono hcb_r₀_D)
  have hrec_g_cont := continuous_recipSphere.comp_continuousOn (hg.continuousOn.mono hcb_r₀_D)
  have hrec_g_fin : ∀ z ∈ closedBall z₀ r₀, recipSphere (g z) ≠ ∞ := fun z hz ↦
    recipSphere_eq_infty_iff.not.mpr (hδ₀_ne0 z (hcb_r₀_δ₀ hz))
  have hev_fn_ne0 : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ r₀, f n z ≠ ((0 : ℂ) : OnePoint ℂ) := by
    filter_upwards [hrec_conv.eventually_ne_infty_of_isCompact hrec_g_cont hrec_g_fin
      Subset.rfl (isCompact_closedBall z₀ r₀)] with n hfin z hz
    exact recipSphere_eq_infty_iff.not.mp (hfin z hz)
  have hinv_loc : TendstoLocallyUniformlyOn (fun n w ↦ OnePoint.invChart (f n w))
      h_lim atTop (ball z₀ r₀) := by
    simpa only [affineChart_recipSphere, h_lim] using
      (hrec_conv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn_affineChart
        (hrec_g_cont.mono ball_subset_closedBall)
        fun z hz ↦ hrec_g_fin z (ball_subset_closedBall hz)
  have hev_inv_diff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun w ↦ OnePoint.invChart (f n w)) (ball z₀ r₀) :=
    hev_fn_ne0.mono fun n hne0 ↦ (differentiableOn_inv_affineChart_comp isOpen_ball
      ((hf n).mono (ball_subset_closedBall.trans hcb_r₀_D))
      fun z hz ↦ hne0 z (ball_subset_closedBall hz)).congr
        fun w _ ↦ invChart_eq_inv_affineChart (f n w)
  have hinv_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hinv_loc
    (closedBall z₀ r) hcb_r_ball₀ (isCompact_closedBall z₀ r)
  have hQ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    (tendstoLocallyUniformlyOn_recipIteratedQuot k isOpen_ball hev_inv_diff hinv_loc)
    (closedBall z₀ r) hcb_r_ball₀ (isCompact_closedBall z₀ r)
  let S := sphere z₀ (r / 2)
  have hS_ball : S ⊆ ball z₀ r :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hS_r₀ (ζ : ℂ) (hζ : ζ ∈ S) : ζ ∈ closedBall z₀ r₀ :=
    ball_subset_closedBall (hcb_r_ball₀ (ball_subset_closedBall (hS_ball hζ)))
  obtain ⟨ζ_max, -, hB_max⟩ := (isCompact_sphere z₀ (r / 2)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (half_pos hr).le)
    (((differentiableOn_recipIteratedQuot k isOpen_ball hh_lim_diff).mono
      fun ζ hζ ↦ hcb_r₀_δ₀ (hS_r₀ ζ hζ)).continuousOn.norm)
  let B : ℝ := max ‖recipIteratedQuot k h_lim ζ_max‖ 1
  have hN_lim_le (ζ : ℂ) (hζ : ζ ∈ S) : ‖recipIteratedQuot k h_lim ζ‖ ≤ B :=
    (hB_max hζ).trans (le_max_left _ _)
  let φ_sph : ℂ → ℝ := fun ζ ↦ ‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ /
    (1 + OnePoint.affineChart (g ζ) ^ (k + 1))‖
  have hφ_eq (ζ : ℂ) (hζ : ζ ∈ S) : poleEscapeHigherQuot k g ζ =
      iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ /
        (1 + OnePoint.affineChart (g ζ) ^ (k + 1)) :=
    poleEscapeHigherQuot_eq_of_ne_infty_of_ne_zero k hD hg
      (hcb_r_D (ball_subset_closedBall (hS_ball hζ)))
      (hg_punct ζ ⟨hS_ball hζ, ne_of_mem_sphere hζ (half_pos hr).ne'⟩).1
      (hδ₀_ne0 ζ (hcb_r₀_δ₀ (hS_r₀ ζ hζ)))
  have hφ_bdd : BddAbove (φ_sph '' S) := by
    refine ⟨2 * B, ?_⟩; rintro _ ⟨ζ, hζ, rfl⟩
    have hden := norm_one_add_pow_ge_half (Nat.succ_pos k)
      ((hr₀_prop (hS_r₀ ζ hζ)).1.2.le.trans (by norm_num))
    have heq : φ_sph ζ = ‖recipIteratedQuot k h_lim ζ‖ / ‖(1 : ℂ) + h_lim ζ ^ (k + 1)‖ := by
      dsimp [φ_sph]; rw [← hφ_eq ζ hζ, poleEscapeHigherQuot_apply, norm_div]
    rw [heq]; exact (div_le_div₀ (by positivity [le_max_right ‖recipIteratedQuot k h_lim ζ_max‖ 1])
      (hN_lim_le ζ hζ) (by positivity) hden).trans_eq (by ring)
  let K_prod : Set (ℂ × ℂ) := closedBall (0 : ℂ) (B + 1) ×ˢ closedBall (0 : ℂ) (1 / 2)
  have hΨ_uc : UniformContinuousOn (fun p : ℂ × ℂ ↦ p.1 / (1 + p.2 ^ (k + 1))) K_prod :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      (continuousOn_fst.div (continuousOn_const.add (continuousOn_snd.pow (k + 1))) fun p hp h0 ↦ by
        have hge := norm_one_add_pow_ge_half (Nat.succ_pos k)
          (by simpa [mem_closedBall_zero_iff] using hp.2)
        rw [h0, norm_zero] at hge; linarith)
  obtain ⟨δ_u, hδ_u, huc⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc 1 zero_lt_one
  let ε_u : ℝ := min (1 / 6) (min 1 (δ_u / 2))
  have hε_u : 0 < ε_u := lt_min (by positivity) (lt_min zero_lt_one (half_pos hδ_u))
  refine ⟨r, hr, hcb_r_D, hg_punct, ?_⟩
  filter_upwards [hev_fn_ne0, Metric.tendstoUniformlyOn_iff.mp hinv_unif ε_u hε_u,
    Metric.tendstoUniformlyOn_iff.mp hQ_unif ε_u hε_u] with n hne0 hinv_close hQ_close
  have hne0_r (z : ℂ) (hz : z ∈ closedBall z₀ r) : f n z ≠ ((0 : ℂ) : OnePoint ℂ) :=
    hne0 z (ball_subset_closedBall (hcb_r_ball₀ hz))
  have hhn_le_half (z : ℂ) (hz : z ∈ closedBall z₀ r) : ‖OnePoint.invChart (f n z)‖ ≤ 1 / 2 := by
    have hd : ‖h_lim z - OnePoint.invChart (f n z)‖ < 1 / 6 :=
      (by simpa [dist_eq_norm] using hinv_close z hz : _ < ε_u).trans_le (min_le_left _ _)
    have htri := norm_sub_norm_le (OnePoint.invChart (f n z)) (h_lim z)
    rw [norm_sub_rev] at htri; linarith [(hr₀_prop (ball_subset_closedBall (hcb_r_ball₀ hz))).1.2]
  have hfn_ge_two (z : ℂ) (hz : z ∈ ball z₀ r) (hfin : f n z ≠ ∞) :
      2 ≤ ‖OnePoint.affineChart (f n z)‖ := by
    have hle := hhn_le_half z (ball_subset_closedBall hz)
    rw [invChart_eq_inv_affineChart, norm_inv] at hle
    have hu_pos := norm_pos_iff.mpr
      (affineChart_ne_zero_of_ne_infty_of_ne_zero hfin (hne0_r z (ball_subset_closedBall hz)))
    have hmul := mul_le_mul_of_nonneg_right hle hu_pos.le
    rw [inv_mul_cancel₀ hu_pos.ne'] at hmul; linarith
  have hhn_diff : DifferentiableOn ℂ (fun w ↦ OnePoint.invChart (f n w)) (ball z₀ r) := by
    simpa only [invChart_eq_inv_affineChart] using differentiableOn_inv_affineChart_comp isOpen_ball
      ((hf n).mono (ball_subset_closedBall.trans hcb_r_D))
      fun z hz ↦ hne0_r z (ball_subset_closedBall hz)
  have hpole_diff : DifferentiableOn ℂ (poleEscapeHigherQuot k (f n)) (ball z₀ r) :=
    (differentiableOn_recipIteratedQuot k isOpen_ball hhn_diff).div
      ((differentiableOn_const (1 : ℂ)).add (hhn_diff.pow (k + 1))) fun z hz h0 ↦ by
        have hge := norm_one_add_pow_ge_half (Nat.succ_pos k)
          (hhn_le_half z (ball_subset_closedBall hz))
        rw [h0, norm_zero] at hge; linarith
  have hpole_eq (z : ℂ) (hz : z ∈ ball z₀ r) (hfin : f n z ≠ ∞) : poleEscapeHigherQuot k (f n) z =
      iteratedDeriv k (fun w ↦ OnePoint.affineChart (f n w)) z /
        (1 + OnePoint.affineChart (f n z) ^ (k + 1)) :=
    poleEscapeHigherQuot_eq_of_ne_infty_of_ne_zero k hD (hf n)
      (hcb_r_D (ball_subset_closedBall hz)) hfin (hne0_r z (ball_subset_closedBall hz))
  have hcb_r2_ball : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have hdom (z : ℂ) (hz : z ∈ closedBall z₀ (r / 2)) :
      meromorphicHigherQuotNorm k (f n) z ≤ ‖poleEscapeHigherQuot k (f n) z‖ := by
    have hz_b := ball_subset_closedBall (hcb_r2_ball hz)
    rw [meromorphicHigherQuotNorm_of_ne_zero k hD (hf n) (hcb_r_D hz_b) (hne0_r z hz_b),
      poleEscapeHigherQuot_apply, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (lt_of_lt_of_le (by positivity) (norm_one_add_pow_ge_half (Nat.succ_pos k)
        (hhn_le_half z hz_b)))
      (by simpa only [norm_one, norm_pow] using
        norm_add_le (1 : ℂ) (OnePoint.invChart (f n z) ^ (k + 1)))
  have hsph_le (ζ : ℂ) (hζ : ζ ∈ S) :
      ‖poleEscapeHigherQuot k (f n) ζ‖ ≤ (⨆ ζ' ∈ S, φ_sph ζ') + 1 := by
    have hζ_cb : ζ ∈ closedBall z₀ r := ball_subset_closedBall (hS_ball hζ)
    have hε_1 : ε_u ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_δ : ε_u < δ_u :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_u)
    have hp0 : (recipIteratedQuot k h_lim ζ, h_lim ζ) ∈ K_prod :=
      ⟨mem_closedBall_zero_iff.mpr (by linarith [hN_lim_le ζ hζ]),
        mem_closedBall_zero_iff.mpr ((hr₀_prop (hS_r₀ ζ hζ)).1.2.le.trans (by norm_num))⟩
    have hpn : (recipIteratedQuot k (fun w ↦ OnePoint.invChart (f n w)) ζ,
        OnePoint.invChart (f n ζ)) ∈ K_prod := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr (hhn_le_half ζ hζ_cb)⟩
      have h1 : ‖recipIteratedQuot k h_lim ζ -
          recipIteratedQuot k (fun w ↦ OnePoint.invChart (f n w)) ζ‖ < ε_u := by
        rw [← dist_eq_norm]; exact hQ_close ζ hζ_cb
      have htri := norm_sub_norm_le
        (recipIteratedQuot k (fun w ↦ OnePoint.invChart (f n w)) ζ) (recipIteratedQuot k h_lim ζ)
      rw [norm_sub_rev] at htri; linarith [hN_lim_le ζ hζ]
    have hquot_lt : ‖poleEscapeHigherQuot k g ζ - poleEscapeHigherQuot k (f n) ζ‖ < 1 := by
      simpa [poleEscapeHigherQuot_apply, dist_eq_norm] using huc _ hp0 _ hpn
        (max_lt ((hQ_close ζ hζ_cb).trans hε_δ) ((hinv_close ζ hζ_cb).trans hε_δ))
    have htri := norm_sub_norm_le (poleEscapeHigherQuot k (f n) ζ) (poleEscapeHigherQuot k g ζ)
    rw [norm_sub_rev] at htri
    have h0 : ‖poleEscapeHigherQuot k g ζ‖ = φ_sph ζ := by rw [hφ_eq ζ hζ]
    linarith [le_biSup_of_bddAbove hφ_bdd hζ]
  exact ⟨hfn_ge_two, hpole_diff, hpole_eq, hdom, fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hpole_diff.diffContOnCl_ball hcb_r2_ball)
      (by rwa [frontier_ball z₀ (half_pos hr).ne']) (by rwa [closure_ball z₀ (half_pos hr).ne'])⟩

/-- Necessity direction of the higher-derivative normality criterion: if a meromorphic family `ℱ`
on an open planar set `D` is normal on `D`, then `IsLocallyBoundedHigherQuotOn k ℱ D` (`k ≥ 1`). -/
theorem isLocallyBoundedHigherQuotOn_of_isNormalMeromorphicOn {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} (hD : IsOpen D)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hnorm : IsNormalMeromorphicOn ℱ D) :
    IsLocallyBoundedHigherQuotOn k ℱ D := by
  rw [isLocallyBoundedHigherQuotOn_iff_extended hk hD hℱ]; intro K hKD hK; by_contra hunb
  have hstep (n : ℕ) : ∃ fn ∈ ℱ, ∃ z ∈ K, (n : ℝ) < meromorphicHigherQuotNorm k fn z := by
    by_contra hle; push Not at hle; exact hunb ⟨n, hle⟩
  choose g_seq hg_mem w_seq hw_mem hgt using hstep
  obtain ⟨φ, g_lim, hφ, hg_lim_diff, hconv_φ⟩ := isNormalMeromorphicOn_iff.mp hnorm g_seq hg_mem
  obtain ⟨z₀, hz₀K, τ, hτ, hz_lim⟩ := hK.tendsto_subseq fun m ↦ hw_mem (φ m)
  let f_seq : ℕ → ℂ → OnePoint ℂ := fun j ↦ g_seq (φ (τ j))
  let z_seq : ℕ → ℂ := fun j ↦ w_seq (φ (τ j))
  change Tendsto z_seq atTop (𝓝 z₀) at hz_lim
  have hf_seq (j : ℕ) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f_seq j) D := hℱ _ (hg_mem (φ (τ j)))
  have hatTop : Tendsto (fun j ↦ meromorphicHigherQuotNorm k (f_seq j) (z_seq j)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.cast_le.mpr ((hφ.comp hτ).id_le j)).trans (hgt (φ (τ j))).le)
      tendsto_natCast_atTop_atTop
  obtain ⟨r₀, hr₀, hB₀_D⟩ := Metric.isOpen_iff.mp hD z₀ (hKD hz₀K)
  have hconv_B₀ : TendstoChordallyOn f_seq g_lim atTop (ball z₀ r₀) :=
    (hconv_φ.comp_tendsto_index hτ.tendsto_atTop).mono hB₀_D
  have hf_B₀ (j : ℕ) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f_seq j) (ball z₀ r₀) := (hf_seq j).mono hB₀_D
  obtain ⟨M, hev_bdd⟩ : ∃ M : ℝ,
      ∀ᶠ j in atTop, meromorphicHigherQuotNorm k (f_seq j) (z_seq j) ≤ M := by
    by_cases hgz₀ : g_lim z₀ = ∞
    · by_cases hall_inf : ∀ z ∈ ball z₀ r₀, g_lim z = ∞
      · have hconv_inf := hconv_B₀.congr_right hall_inf
        have hQ_diag := (tendstoLocallyUniformlyOn_recipIteratedQuot_of_tendstoChordallyOn_infty hk
          isOpen_ball hf_B₀ hconv_inf).tendsto_comp continuousWithinAt_const (mem_ball_self hr₀)
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z_seq hz_lim
            (hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr₀))))
        have hev_ne0 := hconv_inf.eventually_ne_zero_of_infty_of_isCompact
          (closedBall_subset_ball (half_lt_self hr₀)) (isCompact_closedBall z₀ (r₀ / 2))
        refine ⟨1, ?_⟩
        filter_upwards [hz_lim.eventually (closedBall_mem_nhds z₀ (half_pos hr₀)), hev_ne0,
          hQ_diag.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with j hzj hne0 hQj
        rw [meromorphicHigherQuotNorm_of_ne_zero k hD (hf_seq j)
          (hB₀_D (closedBall_subset_ball (half_lt_self hr₀) hzj)) (hne0 (z_seq j) hzj)]
        exact (div_le_self (norm_nonneg _)
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) (k + 1)))).trans hQj.le
      · obtain ⟨r, hr, -, -, hev_mmp⟩ := norm_higherQuot_le_sup_sphere_of_pole k isOpen_ball
          (convex_ball z₀ r₀).isPreconnected hf_B₀ hconv_B₀ (mem_ball_self hr₀) hgz₀ hall_inf
        refine ⟨(⨆ ζ ∈ sphere z₀ (r / 2), ‖iteratedDeriv k
          (fun w ↦ OnePoint.affineChart (g_lim w)) ζ /
            (1 + OnePoint.affineChart (g_lim ζ) ^ (k + 1))‖) + 1, ?_⟩
        filter_upwards [hz_lim.eventually (closedBall_mem_nhds z₀ (half_pos hr)), hev_mmp]
          with j hzj ⟨_, _, _, hdom, hmmp⟩
        exact (hdom (z_seq j) hzj).trans (hmmp (z_seq j) hzj)
    · obtain ⟨δ, hδ, hcb_δ⟩ := nhds_basis_closedBall.eventually_iff.mp
        ((isOpen_ball.eventually_mem (mem_ball_self hr₀)).and
          (((hg_lim_diff z₀ (hKD hz₀K)).mdifferentiableAt (hD.mem_nhds (hKD hz₀K)))
            |>.continuousAt.eventually (isOpen_ne.mem_nhds hgz₀)))
      have hcb_δ_B₀ : closedBall z₀ δ ⊆ ball z₀ r₀ := fun z hz ↦ (hcb_δ hz).1
      have hcb_δ_fin (z : ℂ) (hz : z ∈ closedBall z₀ δ) : g_lim z ≠ ∞ := (hcb_δ hz).2
      have hball_δ_B₀ : ball z₀ δ ⊆ ball z₀ r₀ := ball_subset_closedBall.trans hcb_δ_B₀
      have hball_δ_D : ball z₀ δ ⊆ D := hball_δ_B₀.trans hB₀_D
      have hev_fin := (hconv_B₀.mono hcb_δ_B₀).eventually_ne_infty_of_isCompact
        (hg_lim_diff.continuousOn.mono (hcb_δ_B₀.trans hB₀_D)) hcb_δ_fin
        Subset.rfl (isCompact_closedBall z₀ δ)
      have hconv_k := tendstoLocallyUniformlyOn_iteratedDeriv_open k isOpen_ball
        (hev_fin.mono fun j hfin ↦ differentiableOn_affineChart_comp isOpen_ball
          ((hf_seq j).mono hball_δ_D) fun z hz ↦ hfin z (ball_subset_closedBall hz))
        ((hconv_B₀.mono hball_δ_B₀).tendstoLocallyUniformlyOn_affineChart
          (hg_lim_diff.continuousOn.mono hball_δ_D)
          fun z hz ↦ hcb_δ_fin z (ball_subset_closedBall hz))
      have hgk_diff := differentiableOn_iteratedDeriv_open k isOpen_ball
        (differentiableOn_affineChart_comp isOpen_ball (hg_lim_diff.mono hball_δ_D)
          fun z hz ↦ hcb_δ_fin z (ball_subset_closedBall hz))
      have hk_diag := hconv_k.tendsto_comp (hgk_diff.continuousOn z₀ (mem_ball_self hδ))
        (mem_ball_self hδ) (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z_seq hz_lim
          (hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))))
      refine ⟨‖iteratedDeriv k (fun w ↦ OnePoint.affineChart (g_lim w)) z₀‖ + 1, ?_⟩
      filter_upwards [hz_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ)), hev_fin,
        hk_diag.norm.eventually (gt_mem_nhds (lt_add_one _))] with j hzj hfin hkj
      rw [meromorphicHigherQuotNorm_of_ne_infty (hfin (z_seq j) (ball_subset_closedBall hzj))]
      exact (div_le_self (norm_nonneg _)
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) (k + 1)))).trans hkj.le
  obtain ⟨j, hj_le, hj_gt⟩ := (hev_bdd.and (hatTop.eventually_gt_atTop M)).exists; linarith

end Papers.arxiv_1111_0841

end
