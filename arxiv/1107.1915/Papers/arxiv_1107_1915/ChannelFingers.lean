module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Durán, Giovani L. Vasconcelos,
   "Interface growth in the channel geometry and tripolar Loewner evolutions", arXiv:1107.1915
   (v1), https://arxiv.org/abs/1107.1915, DOI: https://doi.org/10.1103/PhysRevE.84.051602.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_1107_1915.Defs

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Bornology.Basic

/-!
# Channel and Multifinger Tripolar Loewner Evolutions

Formalization of single-finger, multifinger, and measure-driven tripolar Loewner evolutions in
the semi-infinite half-channel `Complex.halfChannel`, following M. A. Durán and
G. L. Vasconcelos, *Interface growth in the channel geometry and tripolar Loewner evolutions*,
`arXiv:1107.1915v1` (Phys. Rev. E **84**, 051602, 2011), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».transformedChannelMap_id_of_initial`,
  `Papers.«arxiv-1107.1915».transformedChannelMap_comp_on_upperHalfPlane`,
  `Papers.«arxiv-1107.1915».transformedChannelMap_semigroup`:
  empty-channel initial identity and semigroup composition under `φ(z) = sin((π / 2) z)`.
* `Papers.«arxiv-1107.1915».uhpElementarySlitPerturbation`,
  `Papers.«arxiv-1107.1915».tendsto_tripolarNormalized_slit_perturbation`:
  infinitesimal vertical-slit normalization limit deriving the upper-half-plane tripolar Loewner
  vector field.
* `Papers.«arxiv-1107.1915».hasDerivAt_halfChannelToUpperHalfPlane_comp_channelLoewner`,
  `Papers.«arxiv-1107.1915».hasDerivAt_upperHalfPlaneToHalfChannel_comp_uhpLoewner`:
  two-way ODE conjugation between channel and upper-half-plane tripolar Loewner flows.
* `Papers.«arxiv-1107.1915».tendsto_tripolarChannelFingerField_sub_pole`,
  `Papers.«arxiv-1107.1915».hasDerivAt_transformedDrivingPoint_of_channelDriving`,
  `Papers.«arxiv-1107.1915».hasDerivAt_channelDriving_of_transformedDrivingPoint`:
  Laurent-drift derivation and conjugation equivalence for the single-finger driving ODE.
* `Papers.«arxiv-1107.1915».tripolarChannelFingerField_one`,
  `Papers.«arxiv-1107.1915».tripolarChannelFingerField_neg_one`,
  `Papers.«arxiv-1107.1915».tripolarUHPFingerField_one`,
  `Papers.«arxiv-1107.1915».tripolarUHPFingerField_neg_one`,
  `Papers.«arxiv-1107.1915».tendsto_tripolarChannelFingerField_atTop_im_filter`,
  `Papers.«arxiv-1107.1915».tendsto_tripolarChannelFingerField_atTop_im`,
  `Papers.«arxiv-1107.1915».hasDerivAt_channelCapacity_of_loewner`,
  `Papers.«arxiv-1107.1915».channelCapacity_eq_integral`,
  `Papers.«arxiv-1107.1915».channelCapacity_eq_integral_of_loewner`,
  `Papers.«arxiv-1107.1915».tendsto_tripolarUHPFingerField_div_cobounded`,
  `Papers.«arxiv-1107.1915».tendsto_halfChannelToUpperHalfPlane_shift_div`,
  `Papers.«arxiv-1107.1915».tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic`,
  `Papers.«arxiv-1107.1915».tendsto_transformedChannelMap_div_cobounded`,
  `Papers.«arxiv-1107.1915».tendsto_transformedChannelMap_div_cobounded_standard`:
  corner fixed points `±1`, hydrodynamic capacity integral `C(t) = (π / 2) ∫_0^t d(s) ds` derived
  from Eq. (1) and Eq. (11), and general `O(1 / ‖z‖)` hydrodynamic infinity-scaling asymptotics.
* `Papers.«arxiv-1107.1915».tripolarChannelMultiFingerField`,
  `Papers.«arxiv-1107.1915».hasDerivAt_halfChannelToUpperHalfPlane_comp_multiChannel`,
  `Papers.«arxiv-1107.1915».tendsto_multiChannelFingerField_sub_pole`,
  `Papers.«arxiv-1107.1915».tripolarUHPMultiDrivingField_two_zero`,
  `Papers.«arxiv-1107.1915».tripolarUHPMultiDrivingField_two_one`,
  `Papers.«arxiv-1107.1915».errata_eq121_counterexample`:
  multifinger Loewner conjugation, Laurent-drift derivation of the driving system, specialization
  to two fingers, and counterexample witnessing the printed subscript discrepancy.
* `Papers.«arxiv-1107.1915».centerline_invariant_eq_exp`,
  `Papers.«arxiv-1107.1915».centerline_tip_trajectory_invariant`:
  exact single-finger centerline solution and explicit hyperbolic tip trajectory.
* `Papers.«arxiv-1107.1915».tripolarLoewnerChainField_one`,
  `Papers.«arxiv-1107.1915».tripolarLoewnerChainField_neg_one`,
  `Papers.«arxiv-1107.1915».tripolarLoewnerChain_diracSum_eq_multiFingerField`:
  corner preservation and reduction of discrete Dirac-sum tripolar Loewner chains to multifinger
  evolutions.

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`, Sec. II.A & II.C):

* `\label{eq:f0}`, `\label{eq:sin}`, `\label{eq:sinz}`, `\label{eq:gtil}`, `\label{eq:c5}`
  (`preprint_pre.tex:84-118`): `transformedChannelMap_id_of_initial`,
  `transformedChannelMap_comp_on_upperHalfPlane`, `transformedChannelMap_semigroup`.
* `\label{eq:f81}`, `\label{eq:f10}` (`preprint_pre.tex:120-134`):
  `uhpElementarySlitPerturbation`, `hasSlitGrowthFactor_transformedVertexHeight`,
  `tendsto_tripolarNormalized_slit_perturbation`.
* `\label{eq:f81}` ↔ `\label{eq:f11}` (`preprint_pre.tex:120-145`):
  `hasDerivAt_halfChannelToUpperHalfPlane_comp_channelLoewner`,
  `hasDerivAt_upperHalfPlaneToHalfChannel_comp_uhpLoewner`.
* `\label{eq:f12b}`, `\label{eq:f12}` (`preprint_pre.tex:135-150`):
  `tendsto_tripolarChannelFingerField_sub_pole`,
  `hasDerivAt_transformedDrivingPoint_of_channelDriving`,
  `hasDerivAt_channelDriving_of_transformedDrivingPoint`.
* Eq. (1) and hydrodynamic capacity / asymptotics (`preprint_pre.tex:76-80, 151-155`):
  `tripolarChannelFingerField_one`, `tripolarChannelFingerField_neg_one`,
  `tripolarUHPFingerField_one`, `tripolarUHPFingerField_neg_one`,
  `tendsto_tripolarChannelFingerField_atTop_im_filter`,
  `tendsto_tripolarChannelFingerField_atTop_im`, `hasDerivAt_channelCapacity_of_loewner`,
  `channelCapacity_eq_integral`, `channelCapacity_eq_integral_of_loewner`,
  `channelCapacity_const_one`, `tendsto_tripolarUHPFingerField_div_cobounded`,
  `tendsto_halfChannelToUpperHalfPlane_shift_div`,
  `tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic`,
  `tendsto_transformedChannelMap_div_cobounded`,
  `tendsto_transformedChannelMap_div_cobounded_standard`.
* Eqs. (13)–(14) (`preprint_pre.tex:159-172`): `tripolarChannelMultiFingerField`,
  `hasDerivAt_halfChannelToUpperHalfPlane_comp_multiChannel`,
  `tendsto_multiChannelFingerField_sub_pole`, `tripolarUHPMultiDrivingField_two_zero`,
  `tripolarUHPMultiDrivingField_two_one`, `errata_eq121_counterexample`.
* Single-finger centerline solution (`preprint_pre.tex:183`):
  `tripolarChannelDrivingField_zero`, `tripolarUHPDrivingField_zero`,
  `hasDerivAt_centerline_invariant`, `centerline_invariant_eq_exp`,
  `centerline_tip_trajectory_invariant`.
* Eq. (25) (`preprint_pre.tex:266-270`): `tripolarLoewnerChainField_one`,
  `tripolarLoewnerChainField_neg_one`, `tripolarLoewnerChain_diracSum_eq_multiFingerField`.

## Formalization notes

In Eq. (14) (`preprint_pre.tex:170`), the interaction sum over `j ≠ i` prints `d_i(t)` in the
numerator instead of `d_j(t)`; `errata_eq121_counterexample` proves that the printed formula
disagrees with the two-finger driving velocity (Eq. (15)) and the Laurent-drift derivation
(`tendsto_multiChannelFingerField_sub_pole`). See `Papers/arxiv-1107.1915/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter MeasureTheory Set Topology
open scoped Real ENNReal

/-! ### Section 1: Initial Condition and Semigroup Conjugation -/

/-- Under the empty-channel initial condition `g 0 z = z`, the conjugated map `g̃ 0` acts as the
identity on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem transformedChannelMap_id_of_initial {g : ℝ → ℂ → ℂ}
    (hg : SatisfiesEmptyChannelInitialCondition g) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    transformedChannelMap (g 0) w = w := by
  rw [transformedChannelMap_apply]
  rw [satisfiesEmptyChannelInitialCondition_iff] at hg
  have hz : Complex.upperHalfPlaneToHalfChannel w ∈ Complex.halfChannel :=
    Complex.upperHalfPlaneToHalfChannel_mem_halfChannel hw
  rw [hg _ hz]
  exact Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hw

/-- Conjugation `F ↦ φ ∘ F ∘ φ⁻¹` commutes with composition on `UpperHalfPlane.upperHalfPlaneSet`
whenever the inner map `G` keeps `Complex.halfChannel` inside the strip `-1 < Re z < 1`. -/
theorem transformedChannelMap_comp_on_upperHalfPlane {F G : ℂ → ℂ}
    (hG : ∀ z ∈ Complex.halfChannel, (G z).re ∈ Ioo (-1 : ℝ) 1) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    transformedChannelMap (F ∘ G) w =
      transformedChannelMap F (transformedChannelMap G w) := by
  rw [transformedChannelMap_apply, transformedChannelMap_apply, transformedChannelMap_apply]
  have hz : Complex.upperHalfPlaneToHalfChannel w ∈ Complex.halfChannel :=
    Complex.upperHalfPlaneToHalfChannel_mem_halfChannel hw
  have hleft :=
    Complex.upperHalfPlaneToHalfChannel_halfChannelToUpperHalfPlane (hG _ hz)
  simp only [Function.comp_apply, hleft]

/-- Semigroup composition `g̃_t = F̃ ∘ g̃_{t+τ}` on `UpperHalfPlane.upperHalfPlaneSet` deduced from
`g_t = F ∘ g_{t+τ}` on `Complex.halfChannel`. -/
theorem transformedChannelMap_semigroup {g : ℝ → ℂ → ℂ} {F : ℂ → ℂ} {t τ : ℝ}
    (hmap : ∀ z ∈ Complex.halfChannel, g (t + τ) z ∈ Complex.halfChannel)
    (hcomp : ∀ z ∈ Complex.halfChannel, g t z = F (g (t + τ) z)) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    transformedChannelMap (g t) w =
      transformedChannelMap F (transformedChannelMap (g (t + τ)) w) := by
  have hz : Complex.upperHalfPlaneToHalfChannel w ∈ Complex.halfChannel :=
    Complex.upperHalfPlaneToHalfChannel_mem_halfChannel hw
  have h1 : transformedChannelMap (g t) w = transformedChannelMap (F ∘ g (t + τ)) w := by
    rw [transformedChannelMap_apply, transformedChannelMap_apply]
    simp only [Function.comp_apply, hcomp _ hz]
  rw [h1]
  exact transformedChannelMap_comp_on_upperHalfPlane
    (fun z hzm ↦ (Complex.mem_halfChannel_iff.mp (hmap z hzm)).1) hw

/-! ### Section 2: Infinitesimal Vertical-Slit Tripolar Normalization -/

/-- Elementary chordal vertical-slit perturbation `ζ ↦ ζ - ε / (ζ - ã)` in the upper half-plane
prior to tripolar affine normalization fixing `±1`. -/
noncomputable def uhpElementarySlitPerturbation (aTilde ε : ℝ) (ζ : ℂ) : ℂ :=
  ζ - (ε : ℂ) / (ζ - (aTilde : ℂ))

theorem uhpElementarySlitPerturbation_def (aTilde ε : ℝ) :
    uhpElementarySlitPerturbation aTilde ε =
      fun ζ : ℂ ↦ ζ - (ε : ℂ) / (ζ - (aTilde : ℂ)) := by
  rfl

@[simp]
theorem uhpElementarySlitPerturbation_apply (aTilde ε : ℝ) (ζ : ℂ) :
    uhpElementarySlitPerturbation aTilde ε ζ = ζ - (ε : ℂ) / (ζ - (aTilde : ℂ)) := by
  rfl

/-- Exact algebraic increment `ζ - F̃(ζ)` of the tripolar-normalized elementary slit perturbation
fixing `-1` and `1`. -/
theorem sub_tripolarNormalizedMap_uhpElementarySlitPerturbation {aTilde ε : ℝ} {ζ : ℂ}
    (ha1 : (aTilde : ℂ) ≠ 1) (ha2 : (aTilde : ℂ) ≠ -1) (hζ : ζ ≠ (aTilde : ℂ))
    (hden : 1 - (aTilde : ℂ) ^ 2 - (ε : ℂ) ≠ 0) :
    ζ - tripolarNormalizedMap (uhpElementarySlitPerturbation aTilde ε) ζ =
      ((ε : ℂ) / (1 - (aTilde : ℂ) ^ 2 - (ε : ℂ))) * ((1 - ζ ^ 2) / (ζ - (aTilde : ℂ))) := by
  have h1 : (1 : ℂ) - (aTilde : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have h2 : (-1 : ℂ) - (aTilde : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha2)
  have hsub : ζ - (aTilde : ℂ) ≠ 0 := sub_ne_zero.mpr hζ
  rw [tripolarNormalizedMap_apply, uhpElementarySlitPerturbation_apply,
    uhpElementarySlitPerturbation_apply, uhpElementarySlitPerturbation_apply]
  have hden2 : -2 + (aTilde : ℂ) ^ 2 * 2 + (ε : ℂ) * 2 ≠ 0 := by
    intro h0; apply hden; linear_combination -(1 / 2 : ℂ) * h0
  have hden3 : -1 + (aTilde : ℂ) ^ 2 + (ε : ℂ) ≠ 0 := by
    intro h0; apply hden; linear_combination -h0
  have hdiff_eq :
      (1 - (ε : ℂ) / (1 - (aTilde : ℂ))) - (-1 - (ε : ℂ) / (-1 - (aTilde : ℂ))) =
        (-2 + (aTilde : ℂ) ^ 2 * 2 + (ε : ℂ) * 2) /
          ((1 - (aTilde : ℂ)) * (-1 - (aTilde : ℂ))) := by
    field_simp [h1, h2]
    ring
  rw [hdiff_eq]
  field_simp [h1, h2, hsub, hden, hden2, hden3]
  ring

/-- The transformed vertical slit height `h̃(τ) = (π / 2) cos(π a / 2) h(τ)` satisfies
`h̃(τ)² / (2 τ) → (π² / 4) (1 - ã²) d` as `τ → 0⁺`. -/
theorem hasSlitGrowthFactor_transformedVertexHeight {h : ℝ → ℝ} {a d : ℝ}
    (hd : HasSlitGrowthFactor h d) :
    HasSlitGrowthFactor (fun τ : ℝ ↦ transformedVertexHeight a (h τ))
      (π ^ 2 / 4 * (1 - transformedDrivingPoint a ^ 2) * d) := by
  rw [hasSlitGrowthFactor_iff] at hd ⊢
  have hident : (fun τ : ℝ ↦ transformedVertexHeight a (h τ) ^ 2 / (2 * τ)) =
      fun τ : ℝ ↦ π ^ 2 / 4 * (1 - transformedDrivingPoint a ^ 2) * (h τ ^ 2 / (2 * τ)) := by
    ext τ
    rw [transformedVertexHeight_apply, transformedDrivingPoint_apply]
    have hcos : Real.cos (π / 2 * a) ^ 2 = 1 - Real.sin (π / 2 * a) ^ 2 := Real.cos_sq' _
    calc (π / 2 * Real.cos (π / 2 * a) * h τ) ^ 2 / (2 * τ)
        = π ^ 2 / 4 * Real.cos (π / 2 * a) ^ 2 * (h τ ^ 2 / (2 * τ)) := by ring
      _ = π ^ 2 / 4 * (1 - Real.sin (π / 2 * a) ^ 2) * (h τ ^ 2 / (2 * τ)) := by rw [hcos]
  rw [hident]
  exact hd.const_mul _

/-- Infinitesimal vertical-slit limit deriving the upper-half-plane tripolar Loewner vector field
from the tripolar-normalized slit perturbation as `τ → 0⁺`. -/
theorem tendsto_tripolarNormalized_slit_perturbation {h : ℝ → ℝ} {a d : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hd : HasSlitGrowthFactor h d) {ζ : ℂ}
    (hζ : ζ ≠ (transformedDrivingPoint a : ℂ)) :
    Tendsto (fun τ : ℝ ↦
      (ζ - tripolarNormalizedMap
        (uhpElementarySlitPerturbation (transformedDrivingPoint a)
          (transformedVertexHeight a (h τ) ^ 2 / 2)) ζ) / (τ : ℂ))
      (𝓝[>] 0) (𝓝 (tripolarUHPFingerField d (transformedDrivingPoint a) ζ)) := by
  set aTilde : ℝ := transformedDrivingPoint a
  set ε : ℝ → ℝ := fun τ ↦ transformedVertexHeight a (h τ) ^ 2 / 2
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (π / 2 * a) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ha.1, ha.2]
  have h1a : 0 < 1 - aTilde ^ 2 := by
    have hcos : Real.cos (π / 2 * a) ^ 2 = 1 - aTilde ^ 2 := by
      rw [show aTilde = Real.sin (π / 2 * a) from transformedDrivingPoint_apply a]
      exact Real.cos_sq' _
    nlinarith [sq_pos_of_pos hcos_pos]
  have ha_lt1 : aTilde < 1 := by nlinarith [sq_nonneg aTilde]
  have ha_gt1 : -1 < aTilde := by nlinarith [sq_nonneg aTilde]
  have ha1_c : (aTilde : ℂ) ≠ 1 := by exact_mod_cast ne_of_lt ha_lt1
  have ha2_c : (aTilde : ℂ) ≠ -1 := by exact_mod_cast ne_of_gt ha_gt1
  have hε_div : Tendsto (fun τ : ℝ ↦ ε τ / τ) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 4 * (1 - aTilde ^ 2) * d)) := by
    have hgt := hasSlitGrowthFactor_transformedVertexHeight (a := a) hd
    rw [hasSlitGrowthFactor_iff] at hgt
    simpa [ε, aTilde, div_div, mul_comm] using hgt
  have hε_zero : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun τ : ℝ ↦ τ * (ε τ / τ)) (𝓝[>] 0)
        (𝓝 (0 * (π ^ 2 / 4 * (1 - aTilde ^ 2) * d))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hε_div
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    field_simp [hτ0]
  have hden_lim : Tendsto (fun τ : ℝ ↦ 1 - aTilde ^ 2 - ε τ) (𝓝[>] 0)
      (𝓝 (1 - aTilde ^ 2)) := by
    simpa using (tendsto_const_nhds.sub hε_zero)
  have hcoeff_real : Tendsto (fun τ : ℝ ↦ (ε τ / τ) / (1 - aTilde ^ 2 - ε τ)) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 4 * d)) := by
    have hdiv := hε_div.div hden_lim (ne_of_gt h1a)
    convert hdiv using 1
    have h1a0 : 1 - aTilde ^ 2 ≠ 0 := ne_of_gt h1a
    field_simp [h1a0]
  have hcoeff_cplx :
      Tendsto (fun τ : ℝ ↦ (((ε τ / τ) / (1 - aTilde ^ 2 - ε τ) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((π ^ 2 / 4 * d : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp hcoeff_real
  have hfull := hcoeff_cplx.mul_const ((1 - ζ ^ 2) / (ζ - (aTilde : ℂ)))
  rw [← tripolarUHPFingerField_apply] at hfull
  refine hfull.congr' ?_
  have hev_den : ∀ᶠ τ : ℝ in 𝓝[>] 0, 1 - aTilde ^ 2 - ε τ ≠ 0 :=
    hden_lim.eventually (isOpen_ne.mem_nhds (ne_of_gt h1a))
  filter_upwards [self_mem_nhdsWithin, hev_den] with τ hτ hden_r
  have hτ_c : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hτ)
  have hden_c : 1 - (aTilde : ℂ) ^ 2 - (ε τ : ℂ) ≠ 0 := by exact_mod_cast hden_r
  rw [sub_tripolarNormalizedMap_uhpElementarySlitPerturbation ha1_c ha2_c hζ hden_c]
  push_cast
  field_simp [hτ_c, hden_c]

/-! ### Section 3: Channel-to-UHP Loewner ODE Equivalence -/

/-- Forward ODE conjugation: if `g_t(z)` solves the channel tripolar Loewner ODE, then
`g̃_t(z̃) = sin((π / 2) g_t(z))` solves the upper-half-plane tripolar Loewner ODE. -/
theorem hasDerivAt_halfChannelToUpperHalfPlane_comp_channelLoewner {g : ℝ → ℂ → ℂ}
    {d a : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (hg : HasDerivAt (fun s : ℝ ↦ g s z) (tripolarChannelFingerField (d t) (a t) (g t z)) t)
    (hne : sin ((π / 2 : ℂ) * g t z) ≠ (Real.sin (π / 2 * a t) : ℂ)) :
    HasDerivAt (fun s : ℝ ↦ Complex.halfChannelToUpperHalfPlane (g s z))
      (tripolarUHPFingerField (d t) (transformedDrivingPoint (a t))
        (Complex.halfChannelToUpperHalfPlane (g t z))) t := by
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ Complex.halfChannelToUpperHalfPlane (g s z))
        (((π / 2 : ℂ) * cos ((π / 2 : ℂ) * g t z)) *
          tripolarChannelFingerField (d t) (a t) (g t z)) t :=
    (Complex.hasDerivAt_halfChannelToUpperHalfPlane (g t z)).comp t hg
  convert hcomp using 1
  rw [tripolarUHPFingerField_apply, tripolarChannelFingerField_apply,
    transformedDrivingPoint_apply, Complex.halfChannelToUpperHalfPlane_apply]
  set ζ : ℂ := (π / 2 : ℂ) * g t z
  have hsub : sin ζ - (Real.sin (π / 2 * a t) : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hcos_sq : cos ζ ^ 2 = 1 - sin ζ ^ 2 := by
    have := sin_sq_add_cos_sq ζ
    linear_combination this
  push_cast
  calc (π : ℂ) ^ 2 / 4 * (d t : ℂ) *
        ((1 - sin ζ ^ 2) / (sin ζ - sin ((π : ℂ) / 2 * (a t : ℂ))))
      = (π : ℂ) ^ 2 / 4 * (d t : ℂ) *
          (cos ζ ^ 2 / (sin ζ - sin ((π : ℂ) / 2 * (a t : ℂ)))) := by
          rw [hcos_sq]
    _ = ((π : ℂ) / 2 * cos ζ) *
          (((π : ℂ) / 2 * (d t : ℂ)) *
            (cos ζ / (sin ζ - sin ((π : ℂ) / 2 * (a t : ℂ))))) := by
          field_simp [hsub]
          ring

/-- Inverse ODE conjugation: if `g̃_t(w)` lies in `UpperHalfPlane.upperHalfPlaneSet` and solves the
upper-half-plane tripolar Loewner ODE, then `g_t(z) = (2 / π) arcsin(g̃_t(sin((π / 2) z)))` solves
the channel tripolar Loewner ODE. -/
theorem hasDerivAt_upperHalfPlaneToHalfChannel_comp_uhpLoewner {gTilde : ℝ → ℂ → ℂ}
    {d a : ℝ → ℝ} {t : ℝ} {z : ℂ}
    (hgTilde_mem : gTilde t (Complex.halfChannelToUpperHalfPlane z) ∈
      UpperHalfPlane.upperHalfPlaneSet)
    (hgTilde : HasDerivAt (fun s : ℝ ↦ gTilde s (Complex.halfChannelToUpperHalfPlane z))
      (tripolarUHPFingerField (d t) (transformedDrivingPoint (a t))
        (gTilde t (Complex.halfChannelToUpperHalfPlane z))) t) :
    HasDerivAt (fun s : ℝ ↦
      Complex.upperHalfPlaneToHalfChannel (gTilde s (Complex.halfChannelToUpperHalfPlane z)))
      (tripolarChannelFingerField (d t) (a t)
        (Complex.upperHalfPlaneToHalfChannel (gTilde t (Complex.halfChannelToUpperHalfPlane z))))
      t := by
  set w : ℂ := gTilde t (Complex.halfChannelToUpperHalfPlane z)
  set gVal : ℂ := Complex.upperHalfPlaneToHalfChannel w
  have hd_psi := Complex.hasDerivAt_upperHalfPlaneToHalfChannel hgTilde_mem
  have hd_phi := Complex.hasDerivAt_halfChannelToUpperHalfPlane gVal
  have hopen_uhp : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const continuous_im
  have hev_id : Complex.halfChannelToUpperHalfPlane ∘ Complex.upperHalfPlaneToHalfChannel =ᶠ[𝓝 w]
      id := by
    filter_upwards [hopen_uhp.mem_nhds hgTilde_mem] with u hu
    exact Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hu
  have hd_id :
      HasDerivAt (Complex.halfChannelToUpperHalfPlane ∘ Complex.upperHalfPlaneToHalfChannel)
        (((π / 2 : ℂ) * cos ((π / 2 : ℂ) * gVal)) * ((2 / π : ℂ) / sqrt (1 - w ^ 2))) w :=
    hd_phi.comp w hd_psi
  have hinv_prod :
      ((π / 2 : ℂ) * cos ((π / 2 : ℂ) * gVal)) * ((2 / π : ℂ) / sqrt (1 - w ^ 2)) = 1 :=
    (hd_id.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id w)
  have hfactor_ne : (π / 2 : ℂ) * cos ((π / 2 : ℂ) * gVal) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hinv_prod
  have hsin_eq : sin ((π / 2 : ℂ) * gVal) = w := by
    dsimp [gVal]
    rw [← Complex.halfChannelToUpperHalfPlane_apply]
    exact Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hgTilde_mem
  have hw_ne_a : w ≠ (Real.sin (π / 2 * a t) : ℂ) := by
    intro h0
    have him : 0 < w.im := hgTilde_mem
    rw [h0, ofReal_im] at him
    exact lt_irrefl 0 him
  have hsub : w - (Real.sin (π / 2 * a t) : ℂ) ≠ 0 := sub_ne_zero.mpr hw_ne_a
  have hcos_sq : cos ((π / 2 : ℂ) * gVal) ^ 2 = 1 - w ^ 2 := by
    rw [← hsin_eq]
    have := sin_sq_add_cos_sq ((π / 2 : ℂ) * gVal)
    linear_combination this
  have hcomp :
      HasDerivAt (fun s : ℝ ↦
        Complex.upperHalfPlaneToHalfChannel (gTilde s (Complex.halfChannelToUpperHalfPlane z)))
        (((2 / π : ℂ) / sqrt (1 - w ^ 2)) *
          tripolarUHPFingerField (d t) (transformedDrivingPoint (a t)) w) t :=
    hd_psi.comp t hgTilde
  convert hcomp using 1
  apply mul_left_cancel₀ hfactor_ne
  rw [← mul_assoc, hinv_prod, one_mul, tripolarUHPFingerField_apply,
    tripolarChannelFingerField_apply, transformedDrivingPoint_apply, hsin_eq]
  push_cast
  calc ((π : ℂ) / 2 * cos ((π : ℂ) / 2 * gVal)) *
        (((π : ℂ) / 2 * (d t : ℂ)) *
          (cos ((π : ℂ) / 2 * gVal) / (w - sin ((π : ℂ) / 2 * (a t : ℂ)))))
      = (π : ℂ) ^ 2 / 4 * (d t : ℂ) *
          (cos ((π : ℂ) / 2 * gVal) ^ 2 / (w - sin ((π : ℂ) / 2 * (a t : ℂ)))) := by
          field_simp [hsub]
          ring
    _ = (π : ℂ) ^ 2 / 4 * (d t : ℂ) *
          ((1 - w ^ 2) / (w - sin ((π : ℂ) / 2 * (a t : ℂ)))) := by
          rw [hcos_sq]

/-! ### Section 4: Laurent-Drift Derivation and Conjugation of Driving ODEs -/

private lemma tendsto_one_sub_cos_div_sq_nhdsNE_zero :
    Tendsto (fun z : ℂ ↦ (1 - cos z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  have hhalf : Tendsto (fun z : ℂ ↦ z / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun z : ℂ ↦ z / 2) := continuous_id.div_const 2
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_ne_zero hz two_ne_zero
  have hlim := ((Complex.tendsto_sin_div_nhdsNE_zero.comp hhalf).pow 2).const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * (1 : ℂ) ^ 2 = 1 / 2 := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hcos2 : cos z = 1 - 2 * sin (z / 2) ^ 2 := by
    have h1 := Complex.cos_two_mul (z / 2)
    have h2 : 2 * (z / 2) = z := by ring
    have h3 := sin_sq_add_cos_sq (z / 2)
    rw [h2] at h1
    linear_combination h1 + 2 * h3
  dsimp only [Function.comp_def]
  rw [hcos2]
  field_simp [hz, hz2]
  ring

private lemma tendsto_sin_sub_id_div_sq_nhdsNE_zero :
    Tendsto (fun z : ℂ ↦ (sin z - z) / z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Tendsto (fun z : ℂ ↦ ‖z‖ * Real.exp ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ ↦ ‖z‖ * Real.exp ‖z‖) :=
      continuous_norm.mul (Real.continuous_exp.comp continuous_norm)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hbound
  by_cases hz : z = 0
  · subst hz; simp
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hrem1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-z * I) 3
  have hrem2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (z * I) 3
  have hnorm1 : ‖-z * I‖ = ‖z‖ := by simp
  have hnorm2 : ‖z * I‖ = ‖z‖ := by simp
  rw [hnorm1] at hrem1
  rw [hnorm2] at hrem2
  have hdiff : sin z - z =
      (((exp (-z * I) - ∑ m ∈ Finset.range 3, (-z * I) ^ m / m.factorial) -
        (exp (z * I) - ∑ m ∈ Finset.range 3, (z * I) ^ m / m.factorial)) * I) / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add]
    rw [sin]
    have hfact2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
    rw [hfact2]
    calc (exp (-z * I) - exp (z * I)) * I / 2 - z
        = ((exp (-z * I) - (1 + -z * I + (-z * I) ^ 2 / 2) -
            (exp (z * I) - (1 + z * I + (z * I) ^ 2 / 2))) * I) / 2 +
            (-z * I * I - z) := by ring
      _ = ((exp (-z * I) - (1 + -z * I + (-z * I) ^ 2 / 2) -
            (exp (z * I) - (1 + z * I + (z * I) ^ 2 / 2))) * I) / 2 := by
          have hI : -z * I * I - z = 0 := by
            calc -z * I * I - z = -z * (I * I) - z := by ring
              _ = 0 := by simp
          rw [hI, add_zero]
  have hnorm_num : ‖sin z - z‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
    rw [hdiff, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    have htri := norm_sub_le
      (exp (-z * I) - ∑ m ∈ Finset.range 3, (-z * I) ^ m / m.factorial)
      (exp (z * I) - ∑ m ∈ Finset.range 3, (z * I) ^ m / m.factorial)
    linarith
  rw [norm_div, norm_pow]
  calc ‖sin z - z‖ / ‖z‖ ^ 2
      ≤ (‖z‖ ^ 3 * Real.exp ‖z‖) / ‖z‖ ^ 2 := by gcongr
    _ = ‖z‖ * Real.exp ‖z‖ := by
        field_simp [hz2]

/-- Laurent constant-term (non-singular drift) limit of the channel tripolar Loewner vector field
at `g = a`:
`lim_{g → a} (tripolarChannelFingerField d a g - d / (g - a)) = -(π / 4) d tan(π a / 2)`. -/
theorem tendsto_tripolarChannelFingerField_sub_pole {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (d : ℝ) :
    Tendsto (fun g : ℂ ↦ tripolarChannelFingerField d a g - (d : ℂ) / (g - (a : ℂ)))
      (𝓝[≠] (a : ℂ)) (𝓝 (tripolarChannelDrivingField d a : ℂ)) := by
  have hpi := Real.pi_pos
  have hpi2_ne : (π / 2 : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  have hcos_pos : 0 < Real.cos (π / 2 * a) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ha.1, ha.2]
  have hcos_ne_r : Real.cos (π / 2 * a) ≠ 0 := ne_of_gt hcos_pos
  set α : ℂ := ((π / 2 * a : ℝ) : ℂ)
  have hsin_α : sin α = (Real.sin (π / 2 * a) : ℂ) := (ofReal_sin _).symm
  have hcos_α : cos α = (Real.cos (π / 2 * a) : ℂ) := (ofReal_cos _).symm
  have hcos_α_ne : cos α ≠ 0 := by rw [hcos_α]; exact ofReal_ne_zero.mpr hcos_ne_r
  let uOf : ℂ → ℂ := fun g ↦ (π / 2 : ℂ) * (g - (a : ℂ))
  have huOf_tendsto : Tendsto uOf (𝓝[≠] (a : ℂ)) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous uOf := continuous_const.mul (continuous_id.sub continuous_const)
      have h0 : uOf (a : ℂ) = 0 := by simp [uOf]
      simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (a : ℂ))
    · filter_upwards [self_mem_nhdsWithin] with g hg
      exact mul_ne_zero hpi2_ne (sub_ne_zero.mpr hg)
  let N : ℂ → ℂ := fun u ↦
    (1 - cos u) * sin α + (u * cos u - sin u) * cos α - u * sin u * sin α
  let D : ℂ → ℂ := fun u ↦ (sin α * ((cos u - 1) / u) + cos α * (sin u / u))
  have hN_lim : Tendsto (fun u : ℂ ↦ N u / u ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℂ) * sin α)) := by
    have h1 := tendsto_one_sub_cos_div_sq_nhdsNE_zero.mul_const (sin α)
    have h2a : Tendsto (fun u : ℂ ↦ (cos u - 1) / u) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := Complex.tendsto_one_sub_cos_div_nhdsNE_zero.neg
      convert h0 using 1
      · ext u; ring
      · congr 1; ring
    have h2b := tendsto_sin_sub_id_div_sq_nhdsNE_zero.neg
    have h2 := (h2a.add h2b).mul_const (cos α)
    have h3 := (Complex.tendsto_sin_div_nhdsNE_zero.mul_const (sin α)).neg
    convert (h1.add h2).add h3 using 1
    · ext u
      dsimp [N]
      by_cases hu : u = 0
      · subst hu; simp
      · field_simp [hu]
        ring
    · congr 1; ring
  have hD_lim : Tendsto D (𝓝[≠] 0) (𝓝 (cos α)) := by
    have h1 : Tendsto (fun u : ℂ ↦ (cos u - 1) / u) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := Complex.tendsto_one_sub_cos_div_nhdsNE_zero.neg
      convert h0 using 1
      · ext u; ring
      · congr 1; ring
    have h2 := (h1.const_mul (sin α)).add
      (Complex.tendsto_sin_div_nhdsNE_zero.const_mul (cos α))
    convert h2 using 1
    congr 1; ring
  have hQ_lim : Tendsto (fun u : ℂ ↦ (N u / u ^ 2) / D u) (𝓝[≠] 0)
      (𝓝 ((-(1 / 2 : ℂ) * sin α) / cos α)) :=
    hN_lim.div hD_lim hcos_α_ne
  have hcomp_lim :=
    (hQ_lim.comp huOf_tendsto).const_mul ((π / 2 * d : ℝ) : ℂ)
  have htarget :
      ((π / 2 * d : ℝ) : ℂ) * ((-(1 / 2 : ℂ) * sin α) / cos α) =
        (tripolarChannelDrivingField d a : ℂ) := by
    rw [tripolarChannelDrivingField_apply, hsin_α, hcos_α, Real.tan_eq_sin_div_cos]
    push_cast
    field_simp [ofReal_ne_zero.mpr hcos_ne_r]
    ring
  rw [htarget] at hcomp_lim
  refine hcomp_lim.congr' ?_
  have hev_D : ∀ᶠ u : ℂ in 𝓝[≠] 0, D u ≠ 0 :=
    hD_lim.eventually (isOpen_ne.mem_nhds hcos_α_ne)
  filter_upwards [self_mem_nhdsWithin, huOf_tendsto hev_D] with g hg hDu
  have hg_sub : g - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hg
  have hu_ne : uOf g ≠ 0 := mul_ne_zero hpi2_ne hg_sub
  have harg : (π / 2 : ℂ) * g = α + uOf g := by
    dsimp [α, uOf]; push_cast; ring
  have hsin_diff : sin ((π / 2 : ℂ) * g) - (Real.sin (π / 2 * a) : ℂ) = uOf g * D (uOf g) := by
    rw [harg, Complex.sin_add, ← hsin_α]
    dsimp [D]
    field_simp [hu_ne]
    ring
  have hsin_diff_ne : sin ((π / 2 : ℂ) * g) - (Real.sin (π / 2 * a) : ℂ) ≠ 0 := by
    rw [hsin_diff]
    exact mul_ne_zero hu_ne hDu
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [tripolarChannelFingerField_apply, hsin_diff, harg, Complex.cos_add]
  have hpole : (d : ℂ) / (g - (a : ℂ)) = ((π / 2 * d : ℝ) : ℂ) / uOf g := by
    dsimp [uOf]
    push_cast
    field_simp [hpi2_ne, hg_sub]
  rw [hpole]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu_ne) hDu)
  have h1 :
      ((π / 2 * d : ℝ) : ℂ) * (N (uOf g) / uOf g ^ 2 / D (uOf g)) *
        (uOf g ^ 2 * D (uOf g)) =
      ((π / 2 * d : ℝ) : ℂ) * N (uOf g) := by
    rw [mul_assoc ((π / 2 * d : ℝ) : ℂ), mul_comm (uOf g ^ 2) (D (uOf g)),
      ← mul_assoc (N (uOf g) / uOf g ^ 2 / D (uOf g)), div_mul_cancel₀ _ hDu,
      div_mul_cancel₀ _ (pow_ne_zero 2 hu_ne)]
  have h2 :
      (((π / 2 * d : ℝ) : ℂ) *
          ((cos α * cos (uOf g) - sin α * sin (uOf g)) / (uOf g * D (uOf g))) -
        ((π / 2 * d : ℝ) : ℂ) / uOf g) * (uOf g ^ 2 * D (uOf g)) =
      ((π / 2 * d : ℝ) : ℂ) *
        (uOf g * (cos α * cos (uOf g) - sin α * sin (uOf g)) - uOf g * D (uOf g)) := by
    have hc1 :
        (cos α * cos (uOf g) - sin α * sin (uOf g)) / (uOf g * D (uOf g)) *
          (uOf g ^ 2 * D (uOf g)) =
        uOf g * (cos α * cos (uOf g) - sin α * sin (uOf g)) := by
      rw [show uOf g ^ 2 * D (uOf g) = (uOf g * D (uOf g)) * uOf g by ring,
        ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hu_ne hDu), mul_comm]
    have hc2 :
        ((π / 2 * d : ℝ) : ℂ) / uOf g * (uOf g ^ 2 * D (uOf g)) =
        ((π / 2 * d : ℝ) : ℂ) * (uOf g * D (uOf g)) := by
      rw [show uOf g ^ 2 * D (uOf g) = uOf g * (uOf g * D (uOf g)) by ring,
        ← mul_assoc, div_mul_cancel₀ _ hu_ne]
    rw [sub_mul, mul_assoc ((π / 2 * d : ℝ) : ℂ), hc1, hc2, ← mul_sub]
  rw [h1, h2]
  dsimp [N, D]
  field_simp [hu_ne]
  ring

/-- Forward conjugation of the driving ODE: if `a(t) ∈ (-1, 1)` satisfies `a' = -(π/4) d tan(πa/2)`,
then `ã(t) = sin(π a(t) / 2)` satisfies `ã' = -(π² / 8) d ã`. -/
theorem hasDerivAt_transformedDrivingPoint_of_channelDriving {a d : ℝ → ℝ} {t : ℝ}
    (ha : a t ∈ Ioo (-1 : ℝ) 1)
    (hda : HasDerivAt a (tripolarChannelDrivingField (d t) (a t)) t) :
    HasDerivAt (fun s : ℝ ↦ transformedDrivingPoint (a s))
      (tripolarUHPDrivingField (d t) (transformedDrivingPoint (a t))) t := by
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (π / 2 * a t) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ha.1, ha.2]
  have hcos_ne : Real.cos (π / 2 * a t) ≠ 0 := ne_of_gt hcos_pos
  have hlin : HasDerivAt (fun x : ℝ ↦ π / 2 * x) (π / 2) (a t) := by
    simpa using (hasDerivAt_id (a t)).const_mul (π / 2)
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (π / 2 * x))
      (Real.cos (π / 2 * a t) * (π / 2)) (a t) :=
    (Real.hasDerivAt_sin (π / 2 * a t)).comp (a t) hlin
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ transformedDrivingPoint (a s))
        (Real.cos (π / 2 * a t) * (π / 2) * tripolarChannelDrivingField (d t) (a t)) t := by
    convert hsin.comp t hda using 1
    ext s
    exact transformedDrivingPoint_apply (a s)
  convert hcomp using 1
  rw [tripolarUHPDrivingField_apply, tripolarChannelDrivingField_apply,
    transformedDrivingPoint_apply, Real.tan_eq_sin_div_cos]
  calc -(π ^ 2 / 8) * d t * Real.sin (π / 2 * a t)
      = (π / 2) * (-(π / 4) * d t * Real.sin (π / 2 * a t)) := by ring
    _ = (π / 2) * (-(π / 4) * d t *
          (Real.cos (π / 2 * a t) * (Real.sin (π / 2 * a t) / Real.cos (π / 2 * a t)))) := by
        rw [mul_div_cancel₀ _ hcos_ne]
    _ = Real.cos (π / 2 * a t) * (π / 2) *
          (-(π / 4) * d t * (Real.sin (π / 2 * a t) / Real.cos (π / 2 * a t))) := by ring

/-- Inverse conjugation of the driving ODE: if `ã(t) ∈ (-1, 1)` solves `ã' = -(π² / 8) d ã`, then
`a(t) = (2 / π) arcsin(ã(t))` solves `a' = -(π / 4) d tan(π a / 2)`. -/
theorem hasDerivAt_channelDriving_of_transformedDrivingPoint {aTilde d : ℝ → ℝ} {t : ℝ}
    (haT : aTilde t ∈ Ioo (-1 : ℝ) 1)
    (hdT : HasDerivAt aTilde (tripolarUHPDrivingField (d t) (aTilde t)) t) :
    HasDerivAt (fun s : ℝ ↦ 2 / π * Real.arcsin (aTilde s))
      (tripolarChannelDrivingField (d t) (2 / π * Real.arcsin (aTilde t))) t := by
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have harc :=
    (Real.hasDerivAt_arcsin (by linarith [haT.1]) (by linarith [haT.2])).comp t hdT
  have hscaled :
      HasDerivAt (fun s : ℝ ↦ 2 / π * Real.arcsin (aTilde s))
        (2 / π * (1 / √(1 - aTilde t ^ 2) * tripolarUHPDrivingField (d t) (aTilde t))) t :=
    harc.const_mul (2 / π)
  convert hscaled using 1
  rw [tripolarChannelDrivingField_apply, tripolarUHPDrivingField_apply]
  have harg : π / 2 * (2 / π * Real.arcsin (aTilde t)) = Real.arcsin (aTilde t) := by
    field_simp [hpi_ne]
  rw [harg]
  have hθ_lt : Real.arcsin (aTilde t) < π / 2 := Real.arcsin_lt_pi_div_two.mpr haT.2
  have hθ_gt : -(π / 2) < Real.arcsin (aTilde t) := by
    have h1 := Real.arcsin_lt_arcsin (le_refl (-1 : ℝ)) haT.1 (le_of_lt haT.2)
    rwa [Real.arcsin_neg_one] at h1
  have hcos_pos : 0 < Real.cos (Real.arcsin (aTilde t)) :=
    Real.cos_pos_of_mem_Ioo ⟨hθ_gt, hθ_lt⟩
  have hcos_ne : Real.cos (Real.arcsin (aTilde t)) ≠ 0 := ne_of_gt hcos_pos
  have hsin_arc : Real.sin (Real.arcsin (aTilde t)) = aTilde t :=
    Real.sin_arcsin (le_of_lt haT.1) (le_of_lt haT.2)
  have hsqrt_ne : √(1 - aTilde t ^ 2) ≠ 0 := by
    rw [← Real.cos_arcsin]
    exact hcos_ne
  rw [Real.tan_eq_sin_div_cos, hsin_arc, Real.cos_arcsin]
  calc -(π / 4) * d t * (aTilde t / √(1 - aTilde t ^ 2))
      = 2 / π * (1 / √(1 - aTilde t ^ 2) * (-(π ^ 2 / 8) * d t * aTilde t)) := by
        field_simp [hpi_ne, hsqrt_ne]
        ring

/-! ### Section 5: Boundary Fixed Points, Hydrodynamic Capacity, and Infinity Asymptotics -/

/-- The channel tripolar vector field vanishes at the right channel corner `z = 1`. -/
theorem tripolarChannelFingerField_one (d a : ℝ) :
    tripolarChannelFingerField d a 1 = 0 := by
  rw [tripolarChannelFingerField_apply, mul_one, Complex.cos_pi_div_two]
  simp

/-- The channel tripolar vector field vanishes at the left channel corner `z = -1`. -/
theorem tripolarChannelFingerField_neg_one (d a : ℝ) :
    tripolarChannelFingerField d a (-1) = 0 := by
  rw [tripolarChannelFingerField_apply]
  have hneg : (π / 2 : ℂ) * (-1 : ℂ) = -(π / 2 : ℂ) := by ring
  rw [hneg, Complex.cos_neg, Complex.cos_pi_div_two]
  simp

/-- The upper-half-plane tripolar vector field vanishes at `w = 1`. -/
theorem tripolarUHPFingerField_one (d aTilde : ℝ) :
    tripolarUHPFingerField d aTilde 1 = 0 := by
  simp [tripolarUHPFingerField_apply]

/-- The upper-half-plane tripolar vector field vanishes at `w = -1`. -/
theorem tripolarUHPFingerField_neg_one (d aTilde : ℝ) :
    tripolarUHPFingerField d aTilde (-1) = 0 := by
  simp [tripolarUHPFingerField_apply]

/-- Uniform high-ordinate limit of the channel tripolar Loewner vector field as `Im w → +∞`
(independent of `Re w`): `tripolarChannelFingerField d a w → -i (π / 2) d`. -/
theorem tendsto_tripolarChannelFingerField_atTop_im_filter (d a : ℝ) :
    Tendsto (tripolarChannelFingerField d a) (comap Complex.im atTop)
      (𝓝 (-I * ((π / 2 * d : ℝ) : ℂ))) := by
  let u : ℂ → ℂ := fun w ↦ exp (I * ((π / 2 : ℝ) : ℂ) * w)
  have hu : Tendsto u (comap Complex.im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : ∀ w : ℂ, ‖u w‖ = Real.exp (-(π / 2 * w.im)) := fun w ↦ by
      rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]
    simp_rw [hre]
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (half_pos Real.pi_pos) tendsto_comap))
  have hnum : Tendsto (fun w : ℂ ↦ u w ^ 2 + 1) (comap Complex.im atTop) (𝓝 1) := by
    simpa using (hu.pow 2).add_const (1 : ℂ)
  have hden : Tendsto (fun w : ℂ ↦ (1 - u w ^ 2) * I - 2 * (Real.sin (π / 2 * a) : ℂ) * u w)
      (comap Complex.im atTop) (𝓝 I) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℂ))).sub (hu.pow 2)).mul_const I).sub
      (hu.const_mul (2 * (Real.sin (π / 2 * a) : ℂ)))
    convert h1 using 1
    congr 1; ring
  have hquot := (hnum.div hden I_ne_zero).const_mul ((π / 2 * d : ℝ) : ℂ)
  have hlim_eq : ((π / 2 * d : ℝ) : ℂ) * (1 / I) = -I * ((π / 2 * d : ℝ) : ℂ) := by
    rw [one_div, inv_I]; ring
  rw [hlim_eq] at hquot
  refine hquot.congr fun w ↦ Eq.symm ?_
  dsimp only [Pi.div_apply]
  rw [tripolarChannelFingerField_apply]
  set ζ : ℂ := (π / 2 : ℂ) * w
  have hζI : ζ * I = I * ((π / 2 : ℝ) : ℂ) * w := by dsimp [ζ]; push_cast; ring
  have hexp_pos : exp (ζ * I) = u w := by rw [hζI]
  have hexp_sq : exp (ζ * I) * exp (ζ * I) = u w ^ 2 := by rw [hexp_pos, sq]
  have hexp_cancel : exp (-ζ * I) * exp (ζ * I) = 1 := by rw [← exp_add]; simp
  have hexp_ne : exp (ζ * I) ≠ 0 := exp_ne_zero _
  congr 1
  rw [cos, sin]
  calc ((exp (ζ * I) + exp (-ζ * I)) / 2) /
        (((exp (-ζ * I) - exp (ζ * I)) * I / 2) - (Real.sin (π / 2 * a) : ℂ))
      = (exp (ζ * I) * exp (ζ * I) + exp (-ζ * I) * exp (ζ * I)) /
          ((exp (-ζ * I) * exp (ζ * I) - exp (ζ * I) * exp (ζ * I)) * I -
            2 * (Real.sin (π / 2 * a) : ℂ) * exp (ζ * I)) := by field_simp [hexp_ne]
    _ = (u w ^ 2 + 1) / ((1 - u w ^ 2) * I - 2 * (Real.sin (π / 2 * a) : ℂ) * u w) := by
          rw [hexp_sq, hexp_cancel, hexp_pos]

/-- High-ordinate limit of the channel tripolar vector field along vertical rays `x + i y`:
as `y → +∞`, `tripolarChannelFingerField d a (x + i y) → -i (π / 2) d`. -/
theorem tendsto_tripolarChannelFingerField_atTop_im (d a x : ℝ) :
    Tendsto (fun y : ℝ ↦ tripolarChannelFingerField d a ((x : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (-I * ((π / 2 * d : ℝ) : ℂ))) :=
  (tendsto_tripolarChannelFingerField_atTop_im_filter d a).comp
    (tendsto_comap_iff.mpr <| by
      have h : (Complex.im ∘ fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) = id := by ext y; simp
      rw [h]; exact tendsto_id)

/-- Hydrodynamic capacity integral `C(t) = (π / 2) ∫_0^t d(s) ds` from `C(0) = 0` and
`C'(s) = (π / 2) d(s)`. -/
theorem channelCapacity_eq_integral {C d : ℝ → ℝ} {t : ℝ} (hC0 : C 0 = 0)
    (hCderiv : ∀ s ∈ uIcc 0 t, HasDerivAt C (π / 2 * d s) s)
    (hdInt : IntervalIntegrable d volume 0 t) :
    C t = π / 2 * ∫ s in (0 : ℝ)..t, d s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hCderiv (hdInt.const_mul (π / 2))
  rw [intervalIntegral.integral_const_mul, hC0, sub_zero] at hftc
  exact hftc.symm

/-- Standard time parametrization `C(t) = π t / 2` corresponding to unit growth factor
`d(s) = 1`. -/
theorem channelCapacity_const_one {C : ℝ → ℝ} {t : ℝ} (hC0 : C 0 = 0)
    (hCderiv : ∀ s ∈ uIcc 0 t, HasDerivAt C (π / 2 * 1) s) :
    C t = π * t / 2 := by
  rw [channelCapacity_eq_integral hC0 hCderiv intervalIntegrable_const]
  simp
  ring

/-- Infinity scaling rate of the upper-half-plane tripolar Loewner vector field:
as `‖w‖ → ∞`, `tripolarUHPFingerField d aTilde w / w → -(π² / 4) d`. -/
theorem tendsto_tripolarUHPFingerField_div_cobounded (d aTilde : ℝ) :
    Tendsto (fun w : ℂ ↦ tripolarUHPFingerField d aTilde w / w)
      (Bornology.cobounded ℂ) (𝓝 (-((π ^ 2 / 4 * d : ℝ) : ℂ))) := by
  have hinv : Tendsto (fun w : ℂ ↦ (1 : ℂ) / w) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
    simpa [one_div] using hnorm
  have hnum : Tendsto (fun w : ℂ ↦ ((1 : ℂ) / w) ^ 2 - 1) (Bornology.cobounded ℂ) (𝓝 (-1 : ℂ)) := by
    simpa using (hinv.pow 2).sub_const (1 : ℂ)
  have hden : Tendsto (fun w : ℂ ↦ 1 - (aTilde : ℂ) * ((1 : ℂ) / w))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (aTilde : ℂ))
  have hfull := (hnum.div hden one_ne_zero).const_mul ((π ^ 2 / 4 * d : ℝ) : ℂ)
  have hlim_eq : ((π ^ 2 / 4 * d : ℝ) : ℂ) * (-1 / 1) = -((π ^ 2 / 4 * d : ℝ) : ℂ) := by ring
  rw [hlim_eq] at hfull
  refine hfull.congr' ?_
  have hev0 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun w hw ↦ norm_pos_iff.mp hw
  have heva : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ (aTilde : ℂ) :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖(aTilde : ℂ)‖).mono fun w hw hEq ↦ by
      rw [hEq] at hw
      exact lt_irrefl _ hw
  filter_upwards [hev0, heva] with w hw0 hwa
  dsimp only [Pi.div_apply]
  have hsub : w - (aTilde : ℂ) ≠ 0 := sub_ne_zero.mpr hwa
  rw [tripolarUHPFingerField_apply]
  field_simp [hw0, hsub]

/-- Exponential scaling ratio `exp(-π² t / 4)` under `φ(z) = sin((π / 2) z)` induced by a vertical
hydrodynamic shift `z ↦ z - i (π t / 2)` as `Im z → +∞`. -/
theorem tendsto_halfChannelToUpperHalfPlane_shift_div (x t : ℝ) :
    Tendsto (fun y : ℝ ↦
      Complex.halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I - I * ((π * t / 2 : ℝ) : ℂ)) /
        Complex.halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I))
      atTop (𝓝 ((Real.exp (-(π ^ 2 * t / 4)) : ℝ) : ℂ)) := by
  let L : ℂ := (I / 2) * exp (-I * (π / 2 : ℂ) * (x : ℂ))
  have hL_ne : L ≠ 0 :=
    mul_ne_zero (div_ne_zero I_ne_zero two_ne_zero) (exp_ne_zero _)
  have hbase := Complex.tendsto_halfChannelToUpperHalfPlane_mul_exp x
  have hshift_tendsto : Tendsto (fun y : ℝ ↦ y - π * t / 2) atTop atTop :=
    Filter.tendsto_id.atTop_add tendsto_const_nhds
  have hshift := hbase.comp hshift_tendsto
  have hratio := (hshift.div hbase hL_ne).const_mul ((Real.exp (-(π ^ 2 * t / 4)) : ℝ) : ℂ)
  rw [div_self hL_ne, mul_one] at hratio
  refine hratio.congr' ?_
  have hev_base : ∀ᶠ y : ℝ in atTop,
      (Real.exp (-(π / 2 * y)) : ℂ) *
        Complex.halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I) ≠ 0 :=
    hbase.eventually (isOpen_ne.mem_nhds hL_ne)
  filter_upwards [hev_base] with y hy_ne
  have hphi_ne : Complex.halfChannelToUpperHalfPlane ((x : ℂ) + (y : ℂ) * I) ≠ 0 :=
    right_ne_zero_of_mul hy_ne
  have harg : (x : ℂ) + (y : ℂ) * I - I * ((π * t / 2 : ℝ) : ℂ) =
      (x : ℂ) + ((y - π * t / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hexp_rel :
      (Real.exp (-(π ^ 2 * t / 4)) : ℂ) * (Real.exp (-(π / 2 * (y - π * t / 2))) : ℂ) =
        (Real.exp (-(π / 2 * y)) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hexp_ne : ((Real.exp (-(π / 2 * y)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [harg, ← mul_div_assoc, ← mul_assoc, hexp_rel]
  field_simp [hexp_ne, hphi_ne]

private lemma neBot_comap_im_inf_halfChannel :
    (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  rcases Filter.mem_comap.mp hs with ⟨t, ht, hts⟩
  rcases Filter.mem_atTop_sets.mp ht with ⟨R, hR⟩
  refine ⟨((max R 0 + 1 : ℝ) : ℂ) * I, hts (hR _ ?_), ?_⟩
  · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith [le_max_left R 0]
  · rw [Complex.mem_halfChannel_iff]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      mul_im, add_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, by linarith [le_max_right R 0]⟩

private lemma tendsto_exp_I_mul_zero_of_im_atTop {α : Type*} {l : Filter α} {f : α → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : Tendsto (fun a ↦ (f a).im) l atTop) :
    Tendsto (fun a ↦ exp (I * (c : ℂ) * f a)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : ∀ a : α, ‖exp (I * (c : ℂ) * f a)‖ = Real.exp (-(c * (f a).im)) := fun a ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re, mul_im]
  simp_rw [hre]
  exact Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc hf))

private lemma tendsto_sub_hydrodynamic_zero {g : ℂ → ℂ} {C : ℝ}
    (hg : SatisfiesChannelHydrodynamicCondition g C) :
    Tendsto (fun z : ℂ ↦ g z - (z - I * (C : ℂ)))
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0) := by
  rw [satisfiesChannelHydrodynamicCondition_iff] at hg
  have him : Tendsto Complex.im (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) atTop :=
    tendsto_atTop_mono (fun z ↦ (le_abs_self z.im).trans (Complex.abs_im_le_norm z)) him
  have hone_div : Tendsto (fun z : ℂ ↦ 1 / ‖z‖)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hnorm).congr fun z ↦ (one_div ‖z‖).symm
  exact hg.trans_tendsto hone_div

private lemma tendsto_im_of_hydrodynamic {g : ℂ → ℂ} {C : ℝ}
    (hg : SatisfiesChannelHydrodynamicCondition g C) :
    Tendsto (fun z : ℂ ↦ (g z).im)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) atTop := by
  have him : Tendsto Complex.im (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hrem_im : Tendsto (fun z : ℂ ↦ (g z - (z - I * (C : ℂ))).im)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0) := by
    simpa only [Function.comp_def, zero_im] using
      (Complex.continuous_im.tendsto 0).comp (tendsto_sub_hydrodynamic_zero hg)
  have hadd : Tendsto (fun z : ℂ ↦ z.im + ((g z - (z - I * (C : ℂ))).im - C))
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) atTop :=
    him.atTop_add (hrem_im.sub_const C)
  refine hadd.congr fun z ↦ ?_
  simp only [sub_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
  ring

private lemma sin_pi_div_two_mul_eq (z : ℂ) :
    sin ((π / 2 : ℂ) * z) =
      (I / 2) * exp (-I * ((π / 2 : ℝ) : ℂ) * z) * (1 - exp (I * (π : ℂ) * z)) := by
  rw [sin]
  have h1 : -((π / 2 : ℂ) * z) * I = -I * ((π / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have h2 : ((π / 2 : ℂ) * z) * I = -I * ((π / 2 : ℝ) : ℂ) * z + I * (π : ℂ) * z := by
    push_cast; ring
  rw [h1, h2, exp_add]
  ring

/-- Derives the hydrodynamic capacity rate `C'(s) = (π / 2) d(s)` from the Eq. (1) hydrodynamic
condition `SatisfiesChannelHydrodynamicCondition (g s) (C s)`, the channel tripolar Loewner ODE
Eq. (11), and vanishing time-derivative of the `O(1 / ‖z‖)` hydrodynamic remainder as
`Im z → +∞` in `Complex.halfChannel`. -/
theorem hasDerivAt_channelCapacity_of_loewner {g : ℝ → ℂ → ℂ} {C d a : ℝ → ℝ} {s : ℝ}
    (hHydro : SatisfiesChannelHydrodynamicCondition (g s) (C s))
    (hCdiff : DifferentiableAt ℝ C s)
    (hOde : ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel,
      HasDerivAt (fun r : ℝ ↦ g r z) (tripolarChannelFingerField (d s) (a s) (g s z)) s)
    (hRem : Tendsto (fun z : ℂ ↦ deriv (fun r : ℝ ↦ g r z - (z - I * (C r : ℂ))) s)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0)) :
    HasDerivAt C (π / 2 * d s) s := by
  have : (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel).NeBot := neBot_comap_im_inf_halfChannel
  let c' : ℝ := deriv C s
  have hC : HasDerivAt C c' s := hCdiff.hasDerivAt
  have hfield_lim : Tendsto (fun z : ℂ ↦ tripolarChannelFingerField (d s) (a s) (g s z) +
      I * (c' : ℂ))
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel)
      (𝓝 (-I * ((π / 2 * d s : ℝ) : ℂ) + I * (c' : ℂ))) := by
    simpa only [Function.comp_def] using
      ((tendsto_tripolarChannelFingerField_atTop_im_filter (d s) (a s)).comp
        (tendsto_comap_iff.mpr (tendsto_im_of_hydrodynamic hHydro))).add_const (I * (c' : ℂ))
  have hrem_eq : Tendsto (fun z : ℂ ↦ tripolarChannelFingerField (d s) (a s) (g s z) +
      I * (c' : ℂ))
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0) := by
    refine hRem.congr' ?_
    filter_upwards [hOde] with z hz
    have hCr : HasDerivAt (fun r : ℝ ↦ z - I * (C r : ℂ)) (-(I * (c' : ℂ))) s := by
      simpa [zero_sub] using (hasDerivAt_const s z).fun_sub (hC.ofReal_comp.const_mul I)
    have hdiff : HasDerivAt (fun r : ℝ ↦ g r z - (z - I * (C r : ℂ)))
        (tripolarChannelFingerField (d s) (a s) (g s z) + I * (c' : ℂ)) s := by
      simpa [sub_neg_eq_add] using hz.fun_sub hCr
    exact hdiff.deriv
  have huniq : -I * ((π / 2 * d s : ℝ) : ℂ) + I * (c' : ℂ) = 0 :=
    tendsto_nhds_unique hfield_lim hrem_eq
  have hmul : I * ((c' : ℂ) - ((π / 2 * d s : ℝ) : ℂ)) = 0 := by
    linear_combination huniq
  have hEq_c : (c' : ℂ) = ((π / 2 * d s : ℝ) : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left I_ne_zero)
  have hEq : c' = π / 2 * d s := ofReal_injective hEq_c
  rwa [← hEq]

/-- Hydrodynamic capacity integral `C(t) = (π / 2) ∫_0^t d(s) ds` derived from `C(0) = 0`,
`SatisfiesChannelHydrodynamicCondition` (Eq. (1)), the channel tripolar Loewner ODE (Eq. (11)),
and vanishing time-derivative of the `O(1 / ‖z‖)` hydrodynamic remainder. -/
theorem channelCapacity_eq_integral_of_loewner {g : ℝ → ℂ → ℂ} {C d a : ℝ → ℝ} {t : ℝ}
    (hC0 : C 0 = 0)
    (hHydro : ∀ s ∈ uIcc 0 t, SatisfiesChannelHydrodynamicCondition (g s) (C s))
    (hCdiff : ∀ s ∈ uIcc 0 t, DifferentiableAt ℝ C s)
    (hOde : ∀ s ∈ uIcc 0 t, ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel,
      HasDerivAt (fun r : ℝ ↦ g r z) (tripolarChannelFingerField (d s) (a s) (g s z)) s)
    (hRem : ∀ s ∈ uIcc 0 t,
      Tendsto (fun z : ℂ ↦ deriv (fun r : ℝ ↦ g r z - (z - I * (C r : ℂ))) s)
        (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) (𝓝 0))
    (hdInt : IntervalIntegrable d volume 0 t) :
    C t = π / 2 * ∫ s in (0 : ℝ)..t, d s :=
  channelCapacity_eq_integral hC0
    (fun s hs ↦ hasDerivAt_channelCapacity_of_loewner (hHydro s hs) (hCdiff s hs) (hOde s hs)
      (hRem s hs)) hdInt

/-- General high-ordinate scaling ratio `φ(g z) / φ(z) → exp(-(π / 2) C)` as `Im z → +∞` inside
`Complex.halfChannel` for any channel map `g` satisfying the Eq. (1) hydrodynamic condition
`SatisfiesChannelHydrodynamicCondition g C` (allowing an arbitrary `O(1 / ‖z‖)` remainder). -/
theorem tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic {g : ℂ → ℂ} {C : ℝ}
    (hg : SatisfiesChannelHydrodynamicCondition g C) :
    Tendsto (fun z : ℂ ↦
      Complex.halfChannelToUpperHalfPlane (g z) / Complex.halfChannelToUpperHalfPlane z)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel)
      (𝓝 ((Real.exp (-(π / 2 * C)) : ℝ) : ℂ)) := by
  let l := comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel
  let r : ℂ → ℂ := fun z ↦ g z - (z - I * (C : ℂ))
  have hr : Tendsto r l (𝓝 0) := tendsto_sub_hydrodynamic_zero hg
  have him_z : Tendsto Complex.im l atTop := tendsto_comap.mono_left inf_le_left
  have him_g : Tendsto (fun z : ℂ ↦ (g z).im) l atTop := tendsto_im_of_hydrodynamic hg
  have hr_mul : Tendsto (fun z : ℂ ↦ -I * ((π / 2 : ℝ) : ℂ) * r z) l (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul (-I * ((π / 2 : ℝ) : ℂ))
  have hexp_r : Tendsto (fun z : ℂ ↦ exp (-I * ((π / 2 : ℝ) : ℂ) * r z)) l (𝓝 1) := by
    simpa only [Function.comp_def, exp_zero] using (Complex.continuous_exp.tendsto 0).comp hr_mul
  have hexp_z : Tendsto (fun z : ℂ ↦ exp (I * (π : ℂ) * z)) l (𝓝 0) :=
    tendsto_exp_I_mul_zero_of_im_atTop Real.pi_pos him_z
  have hexp_g : Tendsto (fun z : ℂ ↦ exp (I * (π : ℂ) * g z)) l (𝓝 0) :=
    tendsto_exp_I_mul_zero_of_im_atTop Real.pi_pos him_g
  have h1g : Tendsto (fun z : ℂ ↦ 1 - exp (I * (π : ℂ) * g z)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp_g
  have h1z : Tendsto (fun z : ℂ ↦ 1 - exp (I * (π : ℂ) * z)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp_z
  have hprod : Tendsto (fun z : ℂ ↦ ((Real.exp (-(π / 2 * C)) : ℝ) : ℂ) *
      exp (-I * ((π / 2 : ℝ) : ℂ) * r z) *
      ((1 - exp (I * (π : ℂ) * g z)) / (1 - exp (I * (π : ℂ) * z))))
      l (𝓝 ((Real.exp (-(π / 2 * C)) : ℝ) : ℂ)) := by
    simpa using (hexp_r.const_mul ((Real.exp (-(π / 2 * C)) : ℝ) : ℂ)).mul
      (h1g.div h1z one_ne_zero)
  refine hprod.congr' ?_
  have hev_z : ∀ᶠ z : ℂ in l, 1 - exp (I * (π : ℂ) * z) ≠ 0 :=
    h1z.eventually (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [hev_z] with z hz_ne
  rw [Complex.halfChannelToUpperHalfPlane_apply, Complex.halfChannelToUpperHalfPlane_apply,
    sin_pi_div_two_mul_eq (g z), sin_pi_div_two_mul_eq z]
  have hdecomp : -I * ((π / 2 : ℝ) : ℂ) * g z =
      -I * ((π / 2 : ℝ) : ℂ) * z + ((-(π / 2 * C) : ℝ) : ℂ) +
        -I * ((π / 2 : ℝ) : ℂ) * r z := by
    have hgz : g z = z - I * (C : ℂ) + r z := by dsimp [r]; ring
    rw [hgz]
    push_cast
    calc -I * ((π : ℂ) / 2) * (z - I * (C : ℂ) + r z)
        = -I * ((π : ℂ) / 2) * z + (I * I) * ((π : ℂ) / 2 * (C : ℂ)) +
            -I * ((π : ℂ) / 2) * r z := by ring
      _ = -I * ((π : ℂ) / 2) * z + -((π : ℂ) / 2 * (C : ℂ)) +
            -I * ((π : ℂ) / 2) * r z := by simp
  rw [hdecomp, exp_add, exp_add, ← ofReal_exp]
  have hfac_ne : (I / 2) * exp (-I * ((π / 2 : ℝ) : ℂ) * z) ≠ 0 :=
    mul_ne_zero (div_ne_zero I_ne_zero two_ne_zero) (exp_ne_zero _)
  field_simp [hfac_ne, hz_ne]

private lemma norm_halfChannelToUpperHalfPlane_le_exp {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.halfChannelToUpperHalfPlane z‖ ≤ Real.exp (π / 2 * z.im) := by
  rw [Complex.halfChannelToUpperHalfPlane_apply, sin]
  have h1 : ‖exp (-((π / 2 : ℂ) * z) * I)‖ = Real.exp (π / 2 * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re, mul_im]
  have h2 : ‖exp (((π / 2 : ℂ) * z) * I)‖ = Real.exp (-(π / 2 * z.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re, mul_im]
  have hle : Real.exp (-(π / 2 * z.im)) ≤ Real.exp (π / 2 * z.im) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hz])
  calc ‖(exp (-((π / 2 : ℂ) * z) * I) - exp (((π / 2 : ℂ) * z) * I)) * I / 2‖
      = ‖exp (-((π / 2 : ℂ) * z) * I) - exp (((π / 2 : ℂ) * z) * I)‖ / 2 := by
        simp only [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖exp (-((π / 2 : ℂ) * z) * I)‖ + ‖exp (((π / 2 : ℂ) * z) * I)‖) / 2 := by
        gcongr
        exact norm_sub_le _ _
    _ = (Real.exp (π / 2 * z.im) + Real.exp (-(π / 2 * z.im))) / 2 := by rw [h1, h2]
    _ ≤ Real.exp (π / 2 * z.im) := by linarith

private lemma tendsto_upperHalfPlaneToHalfChannel_cobounded :
    Tendsto Complex.upperHalfPlaneToHalfChannel
      (Bornology.cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet)
      (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel) := by
  rw [tendsto_inf]
  refine ⟨tendsto_comap_iff.mpr (Filter.tendsto_atTop.mpr fun R ↦ ?_),
    tendsto_principal.mpr ?_⟩
  · have hnorm : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, Real.exp (π / 2 * max R 0) < ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    filter_upwards [Filter.mem_inf_of_left hnorm,
      Filter.mem_inf_of_right (mem_principal_self UpperHalfPlane.upperHalfPlaneSet)] with w hw hmem
    have hz_mem : Complex.upperHalfPlaneToHalfChannel w ∈ Complex.halfChannel :=
      Complex.upperHalfPlaneToHalfChannel_mem_halfChannel hmem
    have hw_eq : Complex.halfChannelToUpperHalfPlane (Complex.upperHalfPlaneToHalfChannel w) = w :=
      Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hmem
    have hle : ‖w‖ ≤ Real.exp (π / 2 * (Complex.upperHalfPlaneToHalfChannel w).im) := by
      simpa only [hw_eq] using
        norm_halfChannelToUpperHalfPlane_le_exp (Complex.mem_halfChannel_iff.mp hz_mem).2
    have hlt : π / 2 * max R 0 < π / 2 * (Complex.upperHalfPlaneToHalfChannel w).im :=
      Real.exp_lt_exp.mp (lt_of_lt_of_le hw hle)
    have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
    have hmax : max R 0 < (Complex.upperHalfPlaneToHalfChannel w).im :=
      lt_of_mul_lt_mul_left hlt (le_of_lt hpi2)
    exact (le_max_left R 0).trans (le_of_lt hmax)
  · filter_upwards [Filter.mem_inf_of_right
      (mem_principal_self UpperHalfPlane.upperHalfPlaneSet)] with w hw
    exact Complex.upperHalfPlaneToHalfChannel_mem_halfChannel hw

/-- Upper-half-plane infinity scaling `g̃(w) / w → exp(-(π / 2) C)` as `‖w‖ → ∞` in
`UpperHalfPlane.upperHalfPlaneSet` for any channel map `g` satisfying the Eq. (1) hydrodynamic
condition `SatisfiesChannelHydrodynamicCondition g C`. -/
theorem tendsto_transformedChannelMap_div_cobounded {g : ℂ → ℂ} {C : ℝ}
    (hg : SatisfiesChannelHydrodynamicCondition g C) :
    Tendsto (fun w : ℂ ↦ transformedChannelMap g w / w)
      (Bornology.cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet)
      (𝓝 ((Real.exp (-(π / 2 * C)) : ℝ) : ℂ)) := by
  have hcomp := (tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic hg).comp
    tendsto_upperHalfPlaneToHalfChannel_cobounded
  refine hcomp.congr' ?_
  filter_upwards [Filter.mem_inf_of_right
    (mem_principal_self UpperHalfPlane.upperHalfPlaneSet)] with w hw
  dsimp only [Function.comp_def]
  rw [transformedChannelMap_apply,
    Complex.halfChannelToUpperHalfPlane_upperHalfPlaneToHalfChannel hw]

/-- Standard-parametrization (`C(t) = π t / 2`) upper-half-plane infinity scaling
`g̃_t(w) / w → exp(-π² t / 4)` as `‖w‖ → ∞` in `UpperHalfPlane.upperHalfPlaneSet` (Section II.A,
`preprint_pre.tex:154`) for arbitrary channel maps `g` satisfying
`SatisfiesChannelHydrodynamicCondition g (π * t / 2)`. -/
theorem tendsto_transformedChannelMap_div_cobounded_standard {g : ℂ → ℂ} {t : ℝ}
    (hg : SatisfiesChannelHydrodynamicCondition g (π * t / 2)) :
    Tendsto (fun w : ℂ ↦ transformedChannelMap g w / w)
      (Bornology.cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet)
      (𝓝 ((Real.exp (-(π ^ 2 * t / 4)) : ℝ) : ℂ)) := by
  have harg : -(π ^ 2 * t / 4) = -(π / 2 * (π * t / 2)) := by ring
  rw [harg]
  exact tendsto_transformedChannelMap_div_cobounded hg

/-! ### Section 6: Multifinger Tripolar Evolutions and Discrepancy Comparison -/

/-- Channel-plane multifinger tripolar Loewner vector field
`∑ i, tripolarChannelFingerField (d i) (a i) g`. -/
noncomputable def tripolarChannelMultiFingerField {n : ℕ} (d a : Fin n → ℝ) (g : ℂ) : ℂ :=
  ∑ i : Fin n, tripolarChannelFingerField (d i) (a i) g

theorem tripolarChannelMultiFingerField_def {n : ℕ} (d a : Fin n → ℝ) :
    tripolarChannelMultiFingerField d a =
      fun g : ℂ ↦ ∑ i : Fin n, tripolarChannelFingerField (d i) (a i) g := by
  rfl

@[simp]
theorem tripolarChannelMultiFingerField_apply {n : ℕ} (d a : Fin n → ℝ) (g : ℂ) :
    tripolarChannelMultiFingerField d a g =
      ∑ i : Fin n, tripolarChannelFingerField (d i) (a i) g := by
  rfl

/-- Multifinger ODE conjugation: if `g_t(z)` solves the channel multifinger tripolar Loewner
equation, then `g̃_t(z̃) = sin((π / 2) g_t(z))` solves the upper-half-plane multifinger Loewner
equation. -/
theorem hasDerivAt_halfChannelToUpperHalfPlane_comp_multiChannel {n : ℕ} {g : ℝ → ℂ → ℂ}
    {d a : ℝ → Fin n → ℝ} {t : ℝ} {z : ℂ}
    (hg : HasDerivAt (fun s : ℝ ↦ g s z) (tripolarChannelMultiFingerField (d t) (a t) (g t z)) t)
    (hne : ∀ i : Fin n, sin ((π / 2 : ℂ) * g t z) ≠ (Real.sin (π / 2 * a t i) : ℂ)) :
    HasDerivAt (fun s : ℝ ↦ Complex.halfChannelToUpperHalfPlane (g s z))
      (tripolarUHPMultiFingerField (d t) (fun i : Fin n ↦ transformedDrivingPoint (a t i))
        (Complex.halfChannelToUpperHalfPlane (g t z))) t := by
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ Complex.halfChannelToUpperHalfPlane (g s z))
        (((π / 2 : ℂ) * cos ((π / 2 : ℂ) * g t z)) *
          tripolarChannelMultiFingerField (d t) (a t) (g t z)) t :=
    (Complex.hasDerivAt_halfChannelToUpperHalfPlane (g t z)).comp t hg
  convert hcomp using 1
  rw [tripolarUHPMultiFingerField_apply, tripolarChannelMultiFingerField_apply,
    Complex.halfChannelToUpperHalfPlane_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tripolarChannelFingerField_apply, transformedDrivingPoint_apply]
  set ζ : ℂ := (π / 2 : ℂ) * g t z
  have hsub : sin ζ - (Real.sin (π / 2 * a t i) : ℂ) ≠ 0 := sub_ne_zero.mpr (hne i)
  have hcos_sq : cos ζ ^ 2 = 1 - sin ζ ^ 2 := by
    have := sin_sq_add_cos_sq ζ
    linear_combination this
  calc ((π ^ 2 / 4 : ℝ) : ℂ) * (1 - sin ζ ^ 2) *
        ((d t i : ℂ) / (sin ζ - (Real.sin (π / 2 * a t i) : ℂ)))
      = ((π ^ 2 / 4 : ℝ) : ℂ) * cos ζ ^ 2 *
          ((d t i : ℂ) / (sin ζ - (Real.sin (π / 2 * a t i) : ℂ))) := by rw [hcos_sq]
    _ = ((π / 2 : ℂ) * cos ζ) *
          (((π / 2 * d t i : ℝ) : ℂ) *
            (cos ζ / (sin ζ - (Real.sin (π / 2 * a t i) : ℂ)))) := by
          push_cast
          field_simp [hsub]
          ring

/-- Multifinger Laurent-drift derivation: subtracting the `i`-th singular pole `d_i / (g - a_i)` as
`g → a_i` and scaling by `(π / 2) cos(π a_i / 2)` yields the upper-half-plane multifinger driving
velocity with `j`-th interaction weight `d_j`. -/
theorem tendsto_multiChannelFingerField_sub_pole {n : ℕ} {d a : Fin n → ℝ}
    (ha_mem : ∀ j : Fin n, a j ∈ Ioo (-1 : ℝ) 1) (ha_inj : Function.Injective a) (i : Fin n) :
    Tendsto (fun g : ℂ ↦
        ((π / 2 * Real.cos (π / 2 * a i) : ℝ) : ℂ) *
          (tripolarChannelMultiFingerField d a g - (d i : ℂ) / (g - (a i : ℂ))))
      (𝓝[≠] (a i : ℂ))
      (𝓝 (tripolarUHPMultiDrivingField d
        (fun j : Fin n ↦ transformedDrivingPoint (a j)) i : ℂ)) := by
  have hpi := Real.pi_pos
  have hpi2_ne_r : π / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  have hcos_pos : 0 < Real.cos (π / 2 * a i) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [(ha_mem i).1, (ha_mem i).2]
  have hcos_ne : Real.cos (π / 2 * a i) ≠ 0 := ne_of_gt hcos_pos
  have hself := tendsto_tripolarChannelFingerField_sub_pole (ha_mem i) (d i)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      Tendsto (fun g : ℂ ↦ tripolarChannelFingerField (d j) (a j) g)
        (𝓝[≠] (a i : ℂ))
        (𝓝 (tripolarChannelFingerField (d j) (a j) (a i : ℂ))) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have haji : a j ≠ a i := fun hEq ↦ hji (ha_inj hEq)
    have hsin_ne : Real.sin (π / 2 * a i) ≠ Real.sin (π / 2 * a j) := by
      have hinj_sin := Real.strictMonoOn_sin.injOn
      have hmem_i : π / 2 * a i ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨by nlinarith [(ha_mem i).1], by nlinarith [(ha_mem i).2]⟩
      have hmem_j : π / 2 * a j ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨by nlinarith [(ha_mem j).1], by nlinarith [(ha_mem j).2]⟩
      intro hEq
      exact haji (mul_left_cancel₀ hpi2_ne_r (hinj_sin hmem_j hmem_i hEq.symm))
    have hden_ne : sin ((π / 2 : ℂ) * (a i : ℂ)) - (Real.sin (π / 2 * a j) : ℂ) ≠ 0 := by
      have harg : (π / 2 : ℂ) * (a i : ℂ) = ((π / 2 * a i : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← ofReal_sin]
      exact sub_ne_zero.mpr (by exact_mod_cast hsin_ne)
    have hcont : ContinuousAt (tripolarChannelFingerField (d j) (a j)) (a i : ℂ) := by
      rw [tripolarChannelFingerField_def]
      exact continuousAt_const.mul
        ((Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
          ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.sub
            continuousAt_const) hden_ne)
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hother_aux : ∀ s : Finset (Fin n),
      (∀ j ∈ s, Tendsto (fun g : ℂ ↦ tripolarChannelFingerField (d j) (a j) g)
        (𝓝[≠] (a i : ℂ)) (𝓝 (tripolarChannelFingerField (d j) (a j) (a i : ℂ)))) →
      Tendsto (fun g : ℂ ↦ ∑ j ∈ s, tripolarChannelFingerField (d j) (a j) g)
        (𝓝[≠] (a i : ℂ)) (𝓝 (∑ j ∈ s, tripolarChannelFingerField (d j) (a j) (a i : ℂ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert k t hk ih =>
      intro hts
      simp only [Finset.sum_insert hk]
      exact (hts k (Finset.mem_insert_self k t)).add
        (ih fun j hj ↦ hts j (Finset.mem_insert_of_mem hj))
  have hother := hother_aux (Finset.univ.erase i) hterm
  have hsum := (hself.add hother).const_mul ((π / 2 * Real.cos (π / 2 * a i) : ℝ) : ℂ)
  have hlim_eq :
      ((π / 2 * Real.cos (π / 2 * a i) : ℝ) : ℂ) *
        ((tripolarChannelDrivingField (d i) (a i) : ℂ) +
          ∑ j ∈ Finset.univ.erase i, tripolarChannelFingerField (d j) (a j) (a i : ℂ)) =
      (tripolarUHPMultiDrivingField d (fun j : Fin n ↦ transformedDrivingPoint (a j)) i : ℂ) := by
    have harg_i : (π / 2 : ℂ) * (a i : ℂ) = ((π / 2 * a i : ℝ) : ℂ) := by push_cast; ring
    have hcos_c_ne : cos ((π / 2 : ℂ) * (a i : ℂ)) ≠ 0 := by
      rw [harg_i, ← ofReal_cos]
      exact ofReal_ne_zero.mpr hcos_ne
    rw [tripolarUHPMultiDrivingField_apply, tripolarChannelDrivingField_apply,
      transformedDrivingPoint_apply, Real.tan_eq_sin_div_cos, mul_add, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    · have hcos_c_ne' : cos ((π : ℂ) * (a i : ℂ) / 2) ≠ 0 := by
        convert hcos_c_ne using 2
        ring
      field_simp [hcos_c_ne']
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tripolarChannelFingerField_apply, transformedDrivingPoint_apply]
      have harg_j : (π / 2 : ℂ) * (a j : ℂ) = ((π / 2 * a j : ℝ) : ℂ) := by push_cast; ring
      have hcos_sq_c : cos ((π / 2 : ℂ) * (a i : ℂ)) ^ 2 =
          1 - sin ((π / 2 : ℂ) * (a i : ℂ)) ^ 2 := by
        have := sin_sq_add_cos_sq ((π / 2 : ℂ) * (a i : ℂ))
        linear_combination this
      push_cast
      calc ((π : ℂ) / 2 * cos ((π : ℂ) / 2 * (a i : ℂ))) *
            (((π : ℂ) / 2 * (d j : ℂ)) *
              (cos ((π : ℂ) / 2 * (a i : ℂ)) /
                (sin ((π : ℂ) / 2 * (a i : ℂ)) - sin ((π : ℂ) / 2 * (a j : ℂ)))))
          = ((π : ℂ) / 2) ^ 2 * cos ((π : ℂ) / 2 * (a i : ℂ)) ^ 2 *
              ((d j : ℂ) /
                (sin ((π : ℂ) / 2 * (a i : ℂ)) - sin ((π : ℂ) / 2 * (a j : ℂ)))) := by
              ring
        _ = ((π : ℂ) / 2) ^ 2 * (1 - sin ((π : ℂ) / 2 * (a i : ℂ)) ^ 2) *
              ((d j : ℂ) /
                (sin ((π : ℂ) / 2 * (a i : ℂ)) - sin ((π : ℂ) / 2 * (a j : ℂ)))) := by
              rw [hcos_sq_c]
        _ = (π : ℂ) ^ 2 / 4 * (1 - sin ((π : ℂ) / 2 * (a i : ℂ)) ^ 2) *
              ((d j : ℂ) /
                (sin ((π : ℂ) / 2 * (a i : ℂ)) - sin ((π : ℂ) / 2 * (a j : ℂ)))) := by
              ring
  rw [hlim_eq] at hsum
  refine hsum.congr fun g ↦ ?_
  rw [tripolarChannelMultiFingerField_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  ring

/-- For `n = 2`, index `0` of `tripolarUHPMultiDrivingField` specializes to
`twoFingerDrivingField1`. -/
theorem tripolarUHPMultiDrivingField_two_zero (d1 d2 a1 a2 : ℝ) :
    tripolarUHPMultiDrivingField ![d1, d2] ![a1, a2] 0 =
      twoFingerDrivingField1 d1 d2 a1 a2 := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [tripolarUHPMultiDrivingField_apply, twoFingerDrivingField1_apply, herase,
    Finset.sum_singleton]
  simp
  ring

/-- For `n = 2`, index `1` of `tripolarUHPMultiDrivingField` specializes to
`twoFingerDrivingField2`. -/
theorem tripolarUHPMultiDrivingField_two_one (d1 d2 a1 a2 : ℝ) :
    tripolarUHPMultiDrivingField ![d1, d2] ![a1, a2] 1 =
      twoFingerDrivingField2 d1 d2 a1 a2 := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [tripolarUHPMultiDrivingField_apply, twoFingerDrivingField2_apply, herase,
    Finset.sum_singleton]
  simp
  ring

/-- Explicit counterexample demonstrating that the printed formula
`tripolarUHPMultiDrivingFieldPrinted` disagrees with both `twoFingerDrivingField1` and
`tripolarUHPMultiDrivingField` for asymmetric growth factors `d = ![2 / 3, 1 / 3]` and
`ã = ![-(1 / 2), 1 / 2]`. -/
theorem errata_eq121_counterexample :
    let d : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let aTilde : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
    tripolarUHPMultiDrivingFieldPrinted d aTilde 0 ≠
      twoFingerDrivingField1 (d 0) (d 1) (aTilde 0) (aTilde 1) ∧
    tripolarUHPMultiDrivingFieldPrinted d aTilde 0 ≠
      tripolarUHPMultiDrivingField d aTilde 0 := by
  dsimp only
  rw [tripolarUHPMultiDrivingField_two_zero]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨?_, ?_⟩
  all_goals
    rw [tripolarUHPMultiDrivingFieldPrinted_apply, twoFingerDrivingField1_apply, herase,
      Finset.sum_singleton]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    intro hEq
    have hpi2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hpi
    apply hpi2
    linarith

/-! ### Section 7: Exact Single-Finger Centerline Solution -/

/-- The channel driving velocity vanishes at the centerline `a = 0`. -/
theorem tripolarChannelDrivingField_zero (d : ℝ) :
    tripolarChannelDrivingField d 0 = 0 := by
  simp [tripolarChannelDrivingField_apply]

/-- The upper-half-plane driving velocity vanishes at `ã = 0`. -/
theorem tripolarUHPDrivingField_zero (d : ℝ) :
    tripolarUHPDrivingField d 0 = 0 := by
  simp [tripolarUHPDrivingField_apply]

/-- Along the centerline single-finger Loewner evolution (`d = 1`, `ã = 0`), `g̃_t² - 1`
satisfies the linear ODE `(d/dt)(g̃_t² - 1) = -(π² / 2)(g̃_t² - 1)`. -/
theorem hasDerivAt_centerline_invariant {gTilde : ℝ → ℂ} {t : ℝ}
    (hg : HasDerivAt gTilde (tripolarUHPFingerField 1 0 (gTilde t)) t)
    (hne : gTilde t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ gTilde s ^ 2 - 1)
      (-((π ^ 2 / 2 : ℝ) : ℂ) * (gTilde t ^ 2 - 1)) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ gTilde s ^ 2 - 1)
      ((2 : ℂ) * gTilde t ^ (2 - 1) * tripolarUHPFingerField 1 0 (gTilde t)) t :=
    (hg.pow 2).sub_const (1 : ℂ)
  convert hsq using 1
  rw [tripolarUHPFingerField_apply]
  push_cast
  field_simp [hne]
  ring

/-- Integrated centerline invariant `g̃_t² - 1 = exp(-π² t / 2) (g̃_0² - 1)` for `d = 1`,
`ã = 0`. -/
theorem centerline_invariant_eq_exp {gTilde : ℝ → ℂ}
    (hg : ∀ s : ℝ, HasDerivAt gTilde (tripolarUHPFingerField 1 0 (gTilde s)) s)
    (hne : ∀ s : ℝ, gTilde s ≠ 0) (t : ℝ) :
    gTilde t ^ 2 - 1 = exp (-((π ^ 2 / 2 * t : ℝ) : ℂ)) * (gTilde 0 ^ 2 - 1) := by
  let F : ℝ → ℂ := fun s ↦ exp (((π ^ 2 / 2 * s : ℝ) : ℂ)) * (gTilde s ^ 2 - 1)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ ↦ ((π ^ 2 / 2 * r : ℝ) : ℂ)) ((π ^ 2 / 2 : ℝ) : ℂ) s := by
      have hr : HasDerivAt (fun r : ℝ ↦ π ^ 2 / 2 * r) (π ^ 2 / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (π ^ 2 / 2)
      simpa using hr.ofReal_comp
    have hexp : HasDerivAt (fun r : ℝ ↦ exp (((π ^ 2 / 2 * r : ℝ) : ℂ)))
        (exp (((π ^ 2 / 2 * s : ℝ) : ℂ)) * ((π ^ 2 / 2 : ℝ) : ℂ)) s :=
      (Complex.hasDerivAt_exp _).comp s hlin
    have hprod := hexp.mul (hasDerivAt_centerline_invariant (hg s) (hne s))
    convert hprod using 1
    ring
  have hconst : F t = F 0 := is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) t 0
  dsimp [F] at hconst
  simp only [mul_zero, ofReal_zero, exp_zero, one_mul] at hconst
  have hexp_ne : exp (((π ^ 2 / 2 * t : ℝ) : ℂ)) ≠ 0 := exp_ne_zero _
  calc gTilde t ^ 2 - 1
      = exp (-((π ^ 2 / 2 * t : ℝ) : ℂ)) *
          (exp (((π ^ 2 / 2 * t : ℝ) : ℂ)) * (gTilde t ^ 2 - 1)) := by
          rw [← mul_assoc, ← exp_add]
          push_cast
          simp
    _ = exp (-((π ^ 2 / 2 * t : ℝ) : ℂ)) * (gTilde 0 ^ 2 - 1) := by rw [hconst]

/-- Explicit centerline tip trajectory `γ(t) = i (2 / π) arcosh(exp(π² t / 4))` (`t ≥ 0`):
it lies in `Complex.halfChannel` for `t > 0` and maps under `φ(z) = sin((π / 2) z)` to the point
satisfying `exp(-π² t / 2) (φ(γ(t))² - 1) = -1` (so `g̃_t(φ(γ(t))) = 0`). -/
theorem centerline_tip_trajectory_invariant {t : ℝ} (ht : 0 ≤ t) :
    let γ : ℂ := I * ((2 / π * Real.arcosh (Real.exp (π ^ 2 * t / 4)) : ℝ) : ℂ)
    (0 < t → γ ∈ Complex.halfChannel) ∧
      exp (-((π ^ 2 / 2 * t : ℝ) : ℂ)) *
        (Complex.halfChannelToUpperHalfPlane γ ^ 2 - 1) = -1 := by
  dsimp only
  set u : ℝ := Real.exp (π ^ 2 * t / 4)
  have hu1 : 1 ≤ u := Real.one_le_exp (by positivity)
  have hpi := Real.pi_pos
  have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨fun ht_pos ↦ ?_, ?_⟩
  · rw [Complex.mem_halfChannel_iff]
    have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by positivity)
    have harc_pos : 0 < Real.arcosh u := Real.arcosh_pos hu_gt
    simp only [mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, mul_im, one_mul,
      ofReal_re, zero_add]
    exact ⟨⟨by norm_num, by norm_num⟩, mul_pos (div_pos two_pos hpi) harc_pos⟩
  · rw [Complex.halfChannelToUpperHalfPlane_apply]
    have harg :
        (π / 2 : ℂ) * (I * ((2 / π * Real.arcosh u : ℝ) : ℂ)) =
          ((Real.arcosh u : ℝ) : ℂ) * I := by
      push_cast
      field_simp [hpi_ne]
    rw [harg, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    have hcosh : Real.cosh (Real.arcosh u) = u := Real.cosh_arcosh hu1
    have hsinh_sq : Real.sinh (Real.arcosh u) ^ 2 = u ^ 2 - 1 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (Real.arcosh u)
      rw [hcosh] at h1
      linarith
    have hquad : (((Real.sinh (Real.arcosh u) : ℝ) : ℂ) * I) ^ 2 - 1 =
        -((u ^ 2 : ℝ) : ℂ) := by
      calc (((Real.sinh (Real.arcosh u) : ℝ) : ℂ) * I) ^ 2 - 1
          = ((Real.sinh (Real.arcosh u) ^ 2 : ℝ) : ℂ) * (I * I) - 1 := by push_cast; ring
        _ = -((Real.sinh (Real.arcosh u) ^ 2 : ℝ) : ℂ) - 1 := by simp
        _ = -(((u ^ 2 - 1 : ℝ) : ℂ)) - 1 := by rw [hsinh_sq]
        _ = -((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hneg_arg : -((π ^ 2 / 2 * t : ℝ) : ℂ) = ((-(π ^ 2 / 2 * t) : ℝ) : ℂ) := by
      push_cast; ring
    have hu_sq : (u ^ 2 : ℝ) = Real.exp (π ^ 2 * t / 2) := by
      dsimp [u]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hquad, hneg_arg, hu_sq, ← ofReal_exp, mul_neg, ← ofReal_mul, ← Real.exp_add]
    have hzero : -(π ^ 2 / 2 * t) + π ^ 2 * t / 2 = 0 := by ring
    rw [hzero, Real.exp_zero, ofReal_one]

/-! ### Section 8: Tripolar Loewner Chain and Discrete-Measure Reduction -/

/-- The continuous tripolar Loewner chain vector field vanishes at `w = 1`. -/
theorem tripolarLoewnerChainField_one (ρ : ℝ → ℝ) :
    tripolarLoewnerChainField ρ 1 = 0 := by
  simp [tripolarLoewnerChainField_apply]

/-- The continuous tripolar Loewner chain vector field vanishes at `w = -1`. -/
theorem tripolarLoewnerChainField_neg_one (ρ : ℝ → ℝ) :
    tripolarLoewnerChainField ρ (-1) = 0 := by
  simp [tripolarLoewnerChainField_apply]

private lemma setIntegral_finset_sum_smul_dirac {ι : Type*} (s : Finset ι)
    (c : ι → ℝ≥0∞) (hc : ∀ i ∈ s, c i ≠ ∞) (x₀ : ι → ℝ) (f : ℝ → ℂ) (S : Set ℝ)
    [DecidablePred (· ∈ S)] :
    ∫ x in S, f x ∂(∑ i ∈ s, c i • Measure.dirac (x₀ i)) =
      ∑ i ∈ s, (c i).toReal • (if x₀ i ∈ S then f (x₀ i) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.restrict_add, Measure.restrict_smul]
    have hci : c a ≠ ∞ := hc a (Finset.mem_insert_self a s)
    have hint_a : Integrable f (c a • (Measure.dirac (x₀ a)).restrict S) :=
      ((MeasureTheory.integrable_dirac (eNorm_lt_top)).mono_measure
        Measure.restrict_le_self).smul_measure hci
    have hint_s : Integrable f ((∑ i ∈ s, c i • Measure.dirac (x₀ i)).restrict S) := by
      have hcs : ∀ i ∈ s, c i ≠ ∞ := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
      clear ih hci ha hc
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb, Measure.restrict_add, Measure.restrict_smul]
        have hint_b : Integrable f (c b • (Measure.dirac (x₀ b)).restrict S) :=
          ((MeasureTheory.integrable_dirac (eNorm_lt_top)).mono_measure
            Measure.restrict_le_self).smul_measure (hcs b (Finset.mem_insert_self b t))
        exact hint_b.add_measure
          (iht fun i hi ↦ hcs i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add_measure hint_a hint_s, MeasureTheory.integral_smul_measure,
      MeasureTheory.setIntegral_dirac, Finset.sum_insert ha,
      ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))]

/-- Discrete-measure reduction of the tripolar Loewner chain: integrating `(w - x)⁻¹` over
`[-1, 1]` against `μ = ∑ i, ((π² / 4) d_i) δ_{ã_i}` (`d_i ≥ 0`, `ã_i ∈ [-1, 1]`) and multiplying
by `1 - w²` recovers the multifinger tripolar Loewner vector field. -/
theorem tripolarLoewnerChain_diracSum_eq_multiFingerField {n : ℕ} {d aTilde : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 ≤ d i) (ha : ∀ i : Fin n, aTilde i ∈ Icc (-1 : ℝ) 1) (w : ℂ) :
    (1 - w ^ 2) *
      ∫ x in Icc (-1 : ℝ) 1, (w - (x : ℂ))⁻¹
        ∂(∑ i : Fin n, ENNReal.ofReal (π ^ 2 / 4 * d i) • Measure.dirac (aTilde i)) =
      tripolarUHPMultiFingerField d aTilde w := by
  classical
  have hpi := Real.pi_pos
  have hc_ne_top : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ENNReal.ofReal (π ^ 2 / 4 * d i) ≠ ∞ := fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [setIntegral_finset_sum_smul_dirac Finset.univ _ hc_ne_top, tripolarUHPMultiFingerField_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (ha i) hnot,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hd i)),
    Complex.real_smul, div_eq_mul_inv]
  push_cast
  ring

end Papers.arxiv_1107_1915
