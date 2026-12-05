module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1111_1384.Defs
public import Papers.arxiv_1111_1384.SmoothBumpGrid

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended-Sense Improper Integrals and Unit-Cube Iterated Integrals

Formalization under standard Lean axioms of the results on extended-sense improper integrals over
the nonnegative orthant `Q = [0, ∞)^n`, the dyadic logarithmic pullback to the half-open unit cube
`(0, 1]^n`, and Fubini permutation invariance on the compact unit cube `[0, 1]^n` from Grahl and
Nevo, *On Riemann's Theorem About Conditionally Convergent Series* (`arXiv:1111.1384v1`).

## Main declarations

* `iteratedImproperIntegral_eq_of_existsExtendedImproperIntegralOnOrthant`: if `f` is continuous on
  `positiveOrthant n` and its improper integral on `positiveOrthant n` exists in the extended sense
  along arbitrary compact exhaustions, then any two existing permuted iterated improper integrals of
  `f` coincide.
* `existsExtendedImproperIntegralOnOrthant_unitIntegralBump_shift`: canonical non-vacuity witness
  for a shifted smooth unit-integral bump on `positiveOrthant n`.
* `not_existsExtendedImproperIntegralOnOrthant_gridBumpSeries_of_rearrangement`: for any
  `n`-dimensional rearrangement `b` of a conditionally convergable real series `a`, the smooth bump
  grid series `gridBumpSeries b` does not possess an improper integral in the extended sense on
  `positiveOrthant n`.
* `dyadicPullbackToUnitCube`, `contDiffOn_dyadicPullbackToUnitCube_of_contDiffOn`,
  `contDiffOn_dyadicPullbackToUnitCube`,
  `hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube`: smooth dyadic logarithmic pullback
  from `[0, ∞)^n` to `(0, 1]^n` preserving all permuted iterated improper integrals.
* `iteratedIccIntegral`, `iteratedClosedCubeIntegral`,
  `integrableOn_unitClosedCube_of_continuousOn`, `iteratedClosedCubeIntegral_eq_setIntegral`,
  `iteratedClosedCubeIntegral_eq_of_continuousOn`,
  `hasIteratedImproperIntegralUnitCube_of_continuousOn_unitClosedCube`,
  `iteratedImproperIntegralUnitCube_eq_of_continuousOn_unitClosedCube`: Lebesgue integrability and
  order-independence of proper and improper iterated integrals for continuous functions on the
  compact cube `[0, 1]^n`.

## Source correspondence

* Section 1 (`main.tex`, lines 359–368, Footnote 1): non-existence of the extended improper integral
  for smooth bump grid series attached to rearrangements of conditionally convergable series, and
  necessary permutation-invariance condition `s^(σ) = s^(τ)` when the extended improper integral
  exists.
* Section 1 (`main.tex`, lines 372–378): dyadic peak modification transferring iterated improper
  integrals from `Q = [0, ∞)^n` to `(0, 1]^n`.
* Section 1 (`main.tex`, lines 378–382): impossibility of order-dependent iterated integrals for
  continuous functions on the compact cube `[0, 1]^n` by Lebesgue integrability and Fubini's
  theorem.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology Interval

namespace Papers.arxiv_1111_1384

/-! ### 1. Orthant boxes, measure-preserving coordinate equivalences, and negation helpers -/

private def orthantPi (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ici (0 : ℝ)

private theorem mem_orthantPi_iff {m : ℕ} {y : Fin m → ℝ} :
    y ∈ orthantPi m ↔ ∀ i : Fin m, 0 ≤ y i := by
  simp only [orthantPi, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]

private theorem measurableSet_orthantPi (m : ℕ) : MeasurableSet (orthantPi m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

private theorem volume_fin_zero_univ : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
  change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  rw [Measure.pi_univ]; simp

private theorem continuousOn_max_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ max (f x) 0) s :=
  continuous_max.comp_continuousOn (hf.prodMk continuousOn_const)

private theorem continuous_snoc {m : ℕ} (t : ℝ) :
    Continuous (fun y : Fin m → ℝ ↦ (Fin.snoc y t : Fin (m + 1) → ℝ)) :=
  continuous_pi fun r ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simpa using continuous_const
    · simpa using continuous_apply i

private theorem measurableSet_positiveOrthant (n : ℕ) : MeasurableSet (positiveOrthant n) := by
  have heq : positiveOrthant n = ⋂ i : Fin n,
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i) ⁻¹' Set.Ici (0 : ℝ) := by
    ext x; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i).continuous).measurableSet

private def orthantBox (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc 0 R}

private theorem isCompact_pi_Icc {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)} := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)} =
      e.toHomeomorph ⁻¹' (Set.univ.pi fun i : Fin n ↦ Set.Icc (a i) (b i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [heq, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem isCompact_orthantBox (n : ℕ) (R : ℝ) : IsCompact (orthantBox n R) :=
  isCompact_pi_Icc (fun _ ↦ 0) (fun _ ↦ R)

private theorem orthantBox_subset_positiveOrthant (n : ℕ) (R : ℝ) :
    orthantBox n R ⊆ positiveOrthant n := fun _ hx i ↦ (hx i).1

private theorem orthantBox_mono {n : ℕ} {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    orthantBox n R₁ ⊆ orthantBox n R₂ := fun _ hx i ↦ ⟨(hx i).1, (hx i).2.trans h⟩

private theorem exists_subset_orthantBox_of_isCompact {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hsub : C ⊆ positiveOrthant n) :
    ∃ m : ℕ, C ⊆ orthantBox n (m : ℝ) := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨⌈max R 0⌉₊, fun x hx i ↦ ⟨hsub hx i, ?_⟩⟩
  have hnorm : ‖x‖ ≤ R := by simpa using hR hx
  have hRm : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil (max R 0))
  exact (le_abs_self (x i)).trans ((PiLp.norm_apply_le x i).trans (hnorm.trans hRm))

private def permToLpMeasurableEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).trans (MeasurableEquiv.toLp 2 (Fin n → ℝ))

private theorem permToLpMeasurableEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    permToLpMeasurableEquiv σ y = WithLp.toLp 2 (y ∘ σ.symm) := by
  ext i
  simp only [permToLpMeasurableEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
    WithLp.ofLp_toLp, Function.comp_apply]
  simpa using MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : Fin n ↦ ℝ) y (σ.symm i)

private theorem measurePreserving_permToLpMeasurableEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permToLpMeasurableEquiv σ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm

private theorem continuous_permToLpMeasurableEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permToLpMeasurableEquiv σ) := by
  have heq : ⇑(permToLpMeasurableEquiv σ) =
      fun y : Fin n → ℝ ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (y ∘ σ.symm) :=
    funext (permToLpMeasurableEquiv_apply σ)
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_apply (σ.symm i))

private theorem preimage_permToLpMeasurableEquiv_positiveOrthant {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permToLpMeasurableEquiv σ ⁻¹' positiveOrthant n = orthantPi n := by
  ext y
  rw [Set.mem_preimage, permToLpMeasurableEquiv_apply, mem_positiveOrthant_iff, mem_orthantPi_iff]
  exact ⟨fun h r ↦ by simpa using h (σ r), fun h i ↦ h (σ.symm i)⟩

private def snocPiMeasurableEquiv (m : ℕ) : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm

private theorem snocPiMeasurableEquiv_apply {m : ℕ} (p : ℝ × (Fin m → ℝ)) :
    snocPiMeasurableEquiv m p = Fin.snoc p.2 p.1 := by
  simp [snocPiMeasurableEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]

private theorem measurePreserving_snocPiMeasurableEquiv (m : ℕ) :
    MeasurePreserving (snocPiMeasurableEquiv m) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm

private theorem preimage_snocPiMeasurableEquiv_orthantPi (m : ℕ) :
    snocPiMeasurableEquiv m ⁻¹' orthantPi (m + 1) = Set.Ici (0 : ℝ) ×ˢ orthantPi m := by
  ext ⟨t, y⟩
  rw [Set.mem_preimage, snocPiMeasurableEquiv_apply, mem_orthantPi_iff, Set.mem_prod,
    Set.mem_Ici, mem_orthantPi_iff]
  refine ⟨fun h ↦ ⟨by simpa using h (Fin.last m), fun i ↦ by simpa using h i.castSucc⟩, ?_⟩
  rintro ⟨ht, hy⟩ r
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simpa using ht
  · simpa using hy i

private theorem HasImproperIntegralIci.neg {g : ℝ → ℝ} {s : EReal}
    (h : HasImproperIntegralIci g s) : HasImproperIntegralIci (fun t ↦ -g t) (-s) := by
  rw [hasImproperIntegralIci_def] at h ⊢
  refine ⟨fun T hT ↦ (h.1 T hT).neg, ((continuous_neg.tendsto s).comp h.2).congr fun T ↦ ?_⟩
  simp [intervalIntegral.integral_neg]

private theorem HasIteratedImproperIntegralIci.neg :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s : EReal},
      HasIteratedImproperIntegralIci g s → HasIteratedImproperIntegralIci (fun y ↦ -g y) (-s)
  | 0, _, _, h => by rw [hasIteratedImproperIntegralIci_zero_iff] at h ⊢; rw [h, EReal.coe_neg]
  | _ + 1, _, _, ⟨c, hc, hs⟩ =>
    ⟨fun t ↦ -c t, fun t ht ↦ by simpa only [EReal.coe_neg] using (hc t ht).neg, hs.neg⟩

private theorem HasIteratedImproperIntegral.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : Equiv.Perm (Fin n)} {s : EReal} (h : HasIteratedImproperIntegral f σ s) :
    HasIteratedImproperIntegral (fun x ↦ -f x) σ (-s) := by
  rw [hasIteratedImproperIntegral_def] at h ⊢; exact h.neg

/-! ### 2. Necessary condition for existence of the extended improper integral on `[0, ∞)^n` -/

private def posSuperlevelBox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ orthantBox n (k : ℝ) | (1 : ℝ) / ((k : ℝ) + 1) ≤ f x}

private theorem isCompact_posSuperlevelBox {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (positiveOrthant n)) (k : ℕ) : IsCompact (posSuperlevelBox f k) :=
  (isCompact_orthantBox n (k : ℝ)).of_isClosed_subset
    ((hf.mono (orthantBox_subset_positiveOrthant n (k : ℝ))).preimage_isClosed_of_isClosed
      (isCompact_orthantBox n (k : ℝ)).isClosed isClosed_Ici)
    fun _ hx ↦ hx.1

private theorem measurableSet_posSuperlevelBox {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (positiveOrthant n)) (k : ℕ) : MeasurableSet (posSuperlevelBox f k) :=
  (isCompact_posSuperlevelBox hf k).isClosed.measurableSet

private theorem posSuperlevelBox_subset_positiveOrthant {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    posSuperlevelBox f k ⊆ positiveOrthant n :=
  fun _ hx ↦ orthantBox_subset_positiveOrthant n (k : ℝ) hx.1

private theorem monotone_posSuperlevelBox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Monotone (posSuperlevelBox f) := fun k₁ k₂ hk _ hx ↦ by
  have hdiv : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ (1 : ℝ) / ((k₁ : ℝ) + 1) := by gcongr
  exact ⟨orthantBox_mono (Nat.cast_le.mpr hk) hx.1, hdiv.trans hx.2⟩

private theorem iUnion_posSuperlevelBox {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (⋃ k : ℕ, posSuperlevelBox f k) = {x ∈ positiveOrthant n | 0 < f x} := by
  ext x
  simp only [Set.mem_iUnion, posSuperlevelBox, Set.mem_sep_iff]
  refine ⟨fun ⟨k, hxk, hfk⟩ ↦ ⟨orthantBox_subset_positiveOrthant n (k : ℝ) hxk,
    (by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1)).trans_le hfk⟩, fun ⟨hx, hfx⟩ ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_subset_orthantBox_of_isCompact isCompact_singleton
    (Set.singleton_subset_iff.mpr hx)
  obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hfx
  refine ⟨max k₁ k₂, orthantBox_mono (Nat.cast_le.mpr (le_max_left k₁ k₂)) (hk₁ rfl), ?_⟩
  have hdiv : (1 : ℝ) / ((max k₁ k₂ : ℕ) + 1) ≤ (1 : ℝ) / ((k₂ : ℝ) + 1) := by
    gcongr; exact le_max_right k₁ k₂
  exact hdiv.trans hk₂.le

private theorem tendsto_integral_posSuperlevelBox_atTop {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (positiveOrthant n))
    (hnot : ¬ IntegrableOn (fun x ↦ max (f x) 0) (positiveOrthant n) volume) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ x in posSuperlevelBox f k, f x) Filter.atTop Filter.atTop := by
  let fpos : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (f x) 0
  have hfpos_aesm : AEStronglyMeasurable fpos (volume.restrict (positiveOrthant n)) :=
    (continuousOn_max_zero hf).aestronglyMeasurable (measurableSet_positiveOrthant n)
  have hlint_top : ∫⁻ x in positiveOrthant n, ENNReal.ofReal (fpos x) = ⊤ := by
    by_contra hne
    refine hnot ⟨hfpos_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ le_max_right (f x) 0)]
    exact lt_top_iff_ne_top.mpr hne
  let u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun k ↦ (posSuperlevelBox f k).indicator fun x ↦ ENNReal.ofReal (fpos x)
  have hu_mono : ∀ x, Monotone (fun k ↦ u k x) := fun x k₁ k₂ hk ↦ by
    by_cases h1 : x ∈ posSuperlevelBox f k₁
    · simp [u, h1, monotone_posSuperlevelBox f hk h1]
    · simp [u, h1]
  have hu_aem : ∀ k : ℕ, AEMeasurable (u k) (volume.restrict (positiveOrthant n)) := fun k ↦
    (hfpos_aesm.aemeasurable.ennreal_ofReal).indicator (measurableSet_posSuperlevelBox hf k)
  have hsup_eq : ∀ x ∈ positiveOrthant n, (⨆ k : ℕ, u k x) = ENNReal.ofReal (fpos x) := by
    intro x hx
    by_cases hfx : 0 < f x
    · have hmem : x ∈ ⋃ k : ℕ, posSuperlevelBox f k := by
        rw [iUnion_posSuperlevelBox]; exact ⟨hx, hfx⟩
      rcases Set.mem_iUnion.mp hmem with ⟨k₀, hk₀⟩
      exact le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ x)
        (le_trans (by simp [u, hk₀]) (le_iSup (fun k ↦ u k x) k₀))
    · have h0 : ENNReal.ofReal (fpos x) = 0 := by simp [fpos, max_eq_right (not_lt.mp hfx)]
      have hu0 : ∀ k, u k x = 0 := fun k ↦ by simp [u, h0]
      simp [hu0, h0]
  have hiSup_lint : (⨆ k : ℕ, ∫⁻ x in positiveOrthant n, u k x) = ⊤ := by
    rw [← lintegral_iSup' hu_aem (Filter.Eventually.of_forall hu_mono),
      setLIntegral_congr_fun (measurableSet_positiveOrthant n) hsup_eq, hlint_top]
  have hulint : ∀ k : ℕ, ∫⁻ x in positiveOrthant n, u k x =
      ENNReal.ofReal (∫ x in posSuperlevelBox f k, f x) := fun k ↦ by
    have hmp := measurableSet_posSuperlevelBox hf k
    have hsub := posSuperlevelBox_subset_positiveOrthant f k
    rw [lintegral_indicator hmp, Measure.restrict_restrict hmp,
      Set.inter_eq_self_of_subset_left hsub]
    have hint_k : IntegrableOn f (posSuperlevelBox f k) volume :=
      (hf.mono hsub).integrableOn_compact (isCompact_posSuperlevelBox hf k)
    have hnn_k : 0 ≤ᵐ[volume.restrict (posSuperlevelBox f k)] f := by
      filter_upwards [ae_restrict_mem hmp] with x hx
      exact ((by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1)).trans_le hx.2).le
    rw [ofReal_integral_eq_lintegral_ofReal hint_k hnn_k]
    refine setLIntegral_congr_fun hmp fun x hx ↦ ?_
    have hpos : 0 ≤ f x := ((by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1)).trans_le hx.2).le
    simp [fpos, max_eq_left hpos]
  simp_rw [hulint] at hiSup_lint
  have hreal_mono : Monotone (fun k : ℕ ↦ ∫ x in posSuperlevelBox f k, f x) := fun k₁ k₂ hk ↦ by
    have hm₂ := measurableSet_posSuperlevelBox hf k₂
    have hint₂ : IntegrableOn f (posSuperlevelBox f k₂) volume :=
      (hf.mono (posSuperlevelBox_subset_positiveOrthant f k₂)).integrableOn_compact
        (isCompact_posSuperlevelBox hf k₂)
    refine setIntegral_mono_set hint₂ ?_
      (Filter.Eventually.of_forall (monotone_posSuperlevelBox f hk))
    filter_upwards [ae_restrict_mem hm₂] with x hx
    exact ((by positivity : (0 : ℝ) < (1 : ℝ) / ((k₂ : ℝ) + 1)).trans_le hx.2).le
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  have hlt : ENNReal.ofReal (max B 0) <
      ⨆ k : ℕ, ENNReal.ofReal (∫ x in posSuperlevelBox f k, f x) :=
    hiSup_lint ▸ ENNReal.ofReal_lt_top
  obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.mp hlt
  refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
  have hB := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right B 0)).mp hk₀
  exact ((le_max_left B 0).trans hB.le).trans (hreal_mono hk)

private theorem exists_posSuperlevel_adjoin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (positiveOrthant n))
    (hnot : ¬ IntegrableOn (fun x ↦ max (f x) 0) (positiveOrthant n) volume)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_comp : IsCompact C)
    (hC_sub : C ⊆ positiveOrthant n) (M : ℝ) :
    ∃ k : ℕ, M ≤ ∫ x in C ∪ posSuperlevelBox f k, f x := by
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hC_int : IntegrableOn f C volume := (hf.mono hC_sub).integrableOn_compact hC_comp
  have hC_pos_int : IntegrableOn (fun x ↦ max (f x) 0) C volume :=
    ((continuousOn_max_zero hf).mono hC_sub).integrableOn_compact hC_comp
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp (tendsto_integral_posSuperlevelBox_atTop hf hnot)
    (M - (∫ x in C, f x) + ∫ x in C, max (f x) 0)).exists
  refine ⟨k, ?_⟩
  let P := posSuperlevelBox f k
  have hP_meas := measurableSet_posSuperlevelBox hf k
  have hP_int : IntegrableOn f P volume :=
    (hf.mono (posSuperlevelBox_subset_positiveOrthant f k)).integrableOn_compact
      (isCompact_posSuperlevelBox hf k)
  have hint_diff : IntegrableOn f (P \ C) volume := hP_int.mono_set Set.sdiff_subset
  have hsplit₁ : (∫ x in C ∪ P, f x) = (∫ x in C, f x) + ∫ x in P \ C, f x := by
    rw [← Set.union_sdiff_self,
      setIntegral_union disjoint_sdiff_self_right (hP_meas.diff hC_meas) hC_int hint_diff]
  have hint_inter : IntegrableOn f (P ∩ C) volume := hP_int.mono_set Set.inter_subset_left
  have hsplit₂ : (∫ x in P, f x) = (∫ x in P ∩ C, f x) + ∫ x in P \ C, f x := by
    conv_lhs => rw [(Set.inter_union_sdiff P C).symm]
    exact setIntegral_union (Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right)
      (hP_meas.diff hC_meas) hint_inter hint_diff
  have hinter_le : (∫ x in P ∩ C, f x) ≤ ∫ x in C, max (f x) 0 :=
    (setIntegral_mono_on hint_inter (hC_pos_int.mono_set Set.inter_subset_right)
      (hP_meas.inter hC_meas) fun x _ ↦ le_max_left (f x) 0).trans
      (setIntegral_mono_set hC_pos_int
        (Filter.Eventually.of_forall fun x ↦ le_max_right (f x) 0)
        (Filter.Eventually.of_forall Set.inter_subset_right))
  linarith

private noncomputable def posDivergentExhaustionAux {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContinuousOn f (positiveOrthant n))
    (hnot : ¬ IntegrableOn (fun x ↦ max (f x) 0) (positiveOrthant n) volume) :
    ∀ m : ℕ, {S : Set (EuclideanSpace ℝ (Fin n)) //
      IsCompact S ∧ S ⊆ positiveOrthant n ∧ orthantBox n (m : ℝ) ⊆ S ∧ (m : ℝ) ≤ ∫ x in S, f x}
  | 0 =>
    let hex := exists_posSuperlevel_adjoin hf hnot (isCompact_orthantBox n 0)
      (orthantBox_subset_positiveOrthant n 0) (0 : ℝ)
    let k := Classical.choose hex
    ⟨orthantBox n (0 : ℝ) ∪ posSuperlevelBox f k,
      (isCompact_orthantBox n 0).union (isCompact_posSuperlevelBox hf k),
      Set.union_subset (orthantBox_subset_positiveOrthant n 0)
        (posSuperlevelBox_subset_positiveOrthant f k),
      fun _ hx ↦ Or.inl (by simpa using hx), by simpa using Classical.choose_spec hex⟩
  | m + 1 =>
    let prev := posDivergentExhaustionAux f hf hnot m
    let Cm := prev.1 ∪ orthantBox n ((m + 1 : ℕ) : ℝ)
    have hCm_comp : IsCompact Cm := prev.2.1.union (isCompact_orthantBox n ((m + 1 : ℕ) : ℝ))
    have hCm_sub : Cm ⊆ positiveOrthant n :=
      Set.union_subset prev.2.2.1 (orthantBox_subset_positiveOrthant n ((m + 1 : ℕ) : ℝ))
    let hex := exists_posSuperlevel_adjoin hf hnot hCm_comp hCm_sub ((m + 1 : ℕ) : ℝ)
    let k := Classical.choose hex
    ⟨Cm ∪ posSuperlevelBox f k, hCm_comp.union (isCompact_posSuperlevelBox hf k),
      Set.union_subset hCm_sub (posSuperlevelBox_subset_positiveOrthant f k),
      fun _ hx ↦ Or.inl (Or.inr hx), Classical.choose_spec hex⟩

private theorem exists_compactExhaustion_tendsto_top_of_not_integrableOn_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (positiveOrthant n))
    (hnot : ¬ IntegrableOn (fun x ↦ max (f x) 0) (positiveOrthant n) volume) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), IsCompactExhaustion K ∧
      Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K m, f x) : EReal)) Filter.atTop (nhds ⊤) := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ (posDivergentExhaustionAux f hf hnot m).1
  refine ⟨K, ?_, EReal.tendsto_coe_nhds_top_iff.mpr (Filter.tendsto_atTop_mono
    (fun m ↦ (posDivergentExhaustionAux f hf hnot m).2.2.2.2) tendsto_natCast_atTop_atTop)⟩
  rw [isCompactExhaustion_def]
  refine ⟨fun m ↦ (posDivergentExhaustionAux f hf hnot m).2.1,
    fun m ↦ (posDivergentExhaustionAux f hf hnot m).2.1.isClosed.measurableSet,
    fun m ↦ (posDivergentExhaustionAux f hf hnot m).2.2.1,
    monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl (Or.inl hx), fun C hC hC_sub ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_subset_orthantBox_of_isCompact hC hC_sub
  exact ⟨m, hm.trans (posDivergentExhaustionAux f hf hnot m).2.2.2.1⟩

private theorem integrableOn_pos_or_neg_of_existsExtendedImproperIntegralOnOrthant {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (positiveOrthant n))
    (hext : ExistsExtendedImproperIntegralOnOrthant f) :
    IntegrableOn (fun x ↦ max (f x) 0) (positiveOrthant n) volume ∨
      IntegrableOn (fun x ↦ max (-f x) 0) (positiveOrthant n) volume := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hnpos, hnneg⟩
  rw [existsExtendedImproperIntegralOnOrthant_def] at hext
  rcases hext with ⟨L, hL⟩
  obtain ⟨K₁, hK₁_exh, hK₁_top⟩ :=
    exists_compactExhaustion_tendsto_top_of_not_integrableOn_pos hf hnpos
  obtain ⟨K₂, hK₂_exh, hK₂_top⟩ :=
    exists_compactExhaustion_tendsto_top_of_not_integrableOn_pos
      (show ContinuousOn (fun x ↦ -f x) (positiveOrthant n) from hf.neg) hnneg
  have hK₂_bot :
      Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K₂ m, f x) : EReal)) Filter.atTop (nhds ⊥) := by
    have hneg : Filter.Tendsto (fun m : ℕ ↦ -(↑(∫ x in K₂ m, -f x) : EReal))
        Filter.atTop (nhds (-(⊤ : EReal))) := (continuous_neg.tendsto (⊤ : EReal)).comp hK₂_top
    rw [EReal.neg_top] at hneg
    exact hneg.congr fun m ↦ by rw [integral_neg, EReal.coe_neg, neg_neg]
  exact top_ne_bot ((tendsto_nhds_unique (hL K₁ hK₁_exh).2 hK₁_top).symm.trans
    (tendsto_nhds_unique (hL K₂ hK₂_exh).2 hK₂_bot))

private theorem tendsto_setLIntegral_Ioc_atTop {P : ℝ → ℝ≥0∞}
    (hP : AEMeasurable P (volume.restrict (Set.Ici (0 : ℝ)))) :
    Filter.Tendsto (fun T : ℝ ↦ ∫⁻ t in Set.Ioc (0 : ℝ) T, P t)
      Filter.atTop (nhds (∫⁻ t in Set.Ici (0 : ℝ), P t)) := by
  let F : ℝ → ℝ≥0∞ := fun T ↦ ∫⁻ t in Set.Ioc (0 : ℝ) T, P t
  have hF_mono : ∀ {T₁ T₂ : ℝ}, T₁ ≤ T₂ → F T₁ ≤ F T₂ :=
    fun h ↦ lintegral_mono_set (Set.Ioc_subset_Ioc_right h)
  have hP_Ioi : AEMeasurable P (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hP.mono_measure (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl)
  let u : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (Set.Ioc (0 : ℝ) (k : ℝ)).indicator P
  have hu_aem : ∀ k : ℕ, AEMeasurable (u k) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun _ ↦ hP_Ioi.indicator measurableSet_Ioc
  have hu_mono : ∀ t : ℝ, Monotone (fun k ↦ u k t) := fun t k₁ k₂ hk ↦ by
    by_cases h1 : t ∈ Set.Ioc (0 : ℝ) (k₁ : ℝ)
    · simp [u, h1, Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hk) h1]
    · simp [u, h1]
  have hsup_eq : ∀ t ∈ Set.Ioi (0 : ℝ), (⨆ k : ℕ, u k t) = P t := fun t ht ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge t
    have hmem : t ∈ Set.Ioc (0 : ℝ) (k₀ : ℝ) := ⟨ht, hk₀⟩
    exact le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ t)
      (le_trans (by simp [u, hmem]) (le_iSup (fun k ↦ u k t) k₀))
  have hulint : ∀ k : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), u k t = F (k : ℝ) := fun k ↦ by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
  have hIoi_eq_Ici : ∫⁻ t in Set.Ioi (0 : ℝ), P t = ∫⁻ t in Set.Ici (0 : ℝ), P t := by
    have hunion : Set.Ici (0 : ℝ) = {(0 : ℝ)} ∪ Set.Ioi (0 : ℝ) := by ext t; simp [le_iff_eq_or_lt]
    rw [hunion, lintegral_union measurableSet_Ioi (Set.disjoint_singleton_left.mpr (lt_irrefl 0)),
      lintegral_singleton, Real.volume_singleton, mul_zero, zero_add]
  have hiSup_nat : (⨆ k : ℕ, F (k : ℝ)) = ∫⁻ t in Set.Ici (0 : ℝ), P t := by
    rw [← hIoi_eq_Ici, ← setLIntegral_congr_fun measurableSet_Ioi hsup_eq,
      lintegral_iSup' hu_aem (Filter.Eventually.of_forall hu_mono)]
    simp_rw [hulint]
  have hnat_tendsto : Filter.Tendsto (fun k : ℕ ↦ F (k : ℝ)) Filter.atTop
      (nhds (∫⁻ t in Set.Ici (0 : ℝ), P t)) :=
    hiSup_nat ▸ tendsto_atTop_iSup fun _ _ hk ↦ hF_mono (Nat.cast_le.mpr hk)
  have hfloor_top : Filter.Tendsto (fun T : ℝ ↦ ⌊T⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun m ↦ by
      filter_upwards [Filter.Ici_mem_atTop (m : ℝ)] with T hT using Nat.le_floor hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnat_tendsto.comp hfloor_top)
    ((hnat_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).comp hfloor_top) ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T hT using hF_mono (Nat.floor_le hT)
  · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T _
    exact hF_mono (by exact_mod_cast (Nat.lt_floor_add_one T).le)

private theorem hasImproperIntegralIci_eq_lintegral_sub_integral
    {c N : ℝ → ℝ} {P_enn : ℝ → ℝ≥0∞} {s : EReal}
    (hc_imp : HasImproperIntegralIci c s)
    (hN_int : IntegrableOn N (Set.Ici (0 : ℝ)) volume)
    (hP_aem : AEMeasurable P_enn (volume.restrict (Set.Ici (0 : ℝ))))
    (hae_slice : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      P_enn t ≠ ⊤ ∧ (P_enn t).toReal = c t + N t) :
    s = (∫⁻ t in Set.Ici (0 : ℝ), P_enn t).toEReal - ↑(∫ t in Set.Ici (0 : ℝ), N t) := by
  let P_real : ℝ → ℝ := fun t ↦ (P_enn t).toReal
  rw [hasImproperIntegralIci_def] at hc_imp
  rcases hc_imp with ⟨hc_int, hc_tendsto⟩
  have hP_int_Ioc : ∀ T : ℝ, 0 ≤ T →
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, P_real t) = ∫⁻ t in Set.Ioc (0 : ℝ) T, P_enn t ∧
        (∫ t in (0 : ℝ)..T, c t) =
          (∫ t in (0 : ℝ)..T, P_real t) + -(∫ t in (0 : ℝ)..T, N t) := fun T hT ↦ by
    have hsub_Ici : Set.Ioc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
    have hc_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hc_int T hT)
    have hN_Ioc := hN_int.mono_set hsub_Ici
    have hae_Ioc := ae_mono (Measure.restrict_mono hsub_Ici le_rfl) hae_slice
    have hP_ae_eq : (fun t ↦ c t + N t) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] P_real := by
      filter_upwards [hae_Ioc] with t ht using ht.2.symm
    have hP_Ioc := (hc_Ioc.add hN_Ioc).congr hP_ae_eq
    have hN_ivl := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hN_Ioc
    refine ⟨?_, ?_⟩
    · rw [intervalIntegral.integral_of_le hT,
        ofReal_integral_eq_lintegral_ofReal hP_Ioc
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_Ioc] with t ht using ENNReal.ofReal_toReal ht.1
    · have hsum_ivl : (∫ t in (0 : ℝ)..T, P_real t) =
          (∫ t in (0 : ℝ)..T, c t) + ∫ t in (0 : ℝ)..T, N t := by
        rw [← intervalIntegral.integral_add (hc_int T hT) hN_ivl,
          intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        exact integral_congr_ae hP_ae_eq.symm
      linarith
  have hP_ereal_tendsto :
      Filter.Tendsto (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, P_real t) : EReal))
        Filter.atTop (nhds (∫⁻ t in Set.Ici (0 : ℝ), P_enn t).toEReal) := by
    refine ((continuous_coe_ennreal_ereal.tendsto _).comp
      (tendsto_setLIntegral_Ioc_atTop hP_aem)).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T hT
    dsimp only [Function.comp_apply]
    rw [← (hP_int_Ioc T hT).1, EReal.coe_ennreal_ofReal,
      max_eq_left (intervalIntegral.integral_nonneg hT fun _ _ ↦ ENNReal.toReal_nonneg)]
  have hN_ereal_tendsto :
      Filter.Tendsto (fun T : ℝ ↦ (↑(-(∫ t in (0 : ℝ)..T, N t)) : EReal))
        Filter.atTop (nhds (↑(-(∫ t in Set.Ici (0 : ℝ), N t)) : EReal)) := by
    have hlim_real := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hN_int.mono_set Set.Ioi_subset_Ici_self) Filter.tendsto_id
    rw [← integral_Ici_eq_integral_Ioi] at hlim_real
    exact EReal.tendsto_coe.mpr hlim_real.neg
  let a₀ : EReal := (∫⁻ t in Set.Ici (0 : ℝ), P_enn t).toEReal
  let b₀ : ℝ := -(∫ t in Set.Ici (0 : ℝ), N t)
  have hsum_tendsto := (EReal.continuousAt_add (p := (a₀, (b₀ : EReal)))
    (Or.inr (EReal.coe_ne_bot b₀)) (Or.inr (EReal.coe_ne_top b₀))).tendsto.comp
      (hP_ereal_tendsto.prodMk_nhds hN_ereal_tendsto)
  have hev : (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, P_real t) : EReal) +
      (↑(-(∫ t in (0 : ℝ)..T, N t)) : EReal)) =ᶠ[Filter.atTop]
        fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, c t) : EReal) := by
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T hT
    rw [← EReal.coe_add, ← (hP_int_Ioc T hT).2]
  rw [tendsto_nhds_unique hc_tendsto (hsum_tendsto.congr' hev)]
  dsimp only [a₀, b₀]
  rw [EReal.coe_neg, sub_eq_add_neg]

private theorem hasIteratedImproperIntegralIci_eq_lintegral_pos_sub_integral_neg :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s : EReal},
      ContinuousOn g (orthantPi m) →
      IntegrableOn (fun y ↦ max (-g y) 0) (orthantPi m) volume →
      HasIteratedImproperIntegralIci g s →
      s = (∫⁻ y in orthantPi m, ENNReal.ofReal (max (g y) 0)).toEReal -
        ↑(∫ y in orthantPi m, max (-g y) 0)
  | 0, g, s, _, _, hg => by
    rw [hasIteratedImproperIntegralIci_zero_iff] at hg
    have hu : orthantPi 0 = Set.univ := by ext y; simp [orthantPi]
    have hlint : ∫⁻ y in orthantPi 0, ENNReal.ofReal (max (g y) 0) =
        ENNReal.ofReal (max (g Fin.elim0) 0) := by
      have hconst : (fun y : Fin 0 → ℝ ↦ ENNReal.ofReal (max (g y) 0)) =
          fun _ ↦ ENNReal.ofReal (max (g Fin.elim0) 0) :=
        funext fun y ↦ by rw [Subsingleton.elim y Fin.elim0]
      rw [hu, Measure.restrict_univ, hconst, lintegral_const, volume_fin_zero_univ, mul_one]
    have hint : (∫ y in orthantPi 0, max (-g y) 0) = max (-g Fin.elim0) 0 := by
      have hconst : (fun y : Fin 0 → ℝ ↦ max (-g y) 0) = fun _ ↦ max (-g Fin.elim0) 0 :=
        funext fun y ↦ by rw [Subsingleton.elim y Fin.elim0]
      rw [hu, Measure.restrict_univ, hconst, integral_const, measureReal_def,
        volume_fin_zero_univ, ENNReal.toReal_one, one_smul]
    rw [hg, hlint, hint, EReal.coe_ennreal_ofReal, max_eq_left (le_max_right (g Fin.elim0) 0),
      ← EReal.coe_sub]
    congr 1
    rcases le_or_gt 0 (g Fin.elim0) with hge | hlt
    · rw [max_eq_left hge, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hlt.le, max_eq_left (by linarith), zero_sub, neg_neg]
  | m + 1, g, s, hg_cont, hg_neg, hiter => by
    rw [hasIteratedImproperIntegralIci_succ_iff] at hiter
    rcases hiter with ⟨c, hc_slice, hc_imp⟩
    let μt : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
    let μy : Measure (Fin m → ℝ) := volume.restrict (orthantPi m)
    have hprod_meas : volume.restrict (Set.Ici (0 : ℝ) ×ˢ orthantPi m) = μt.prod μy := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have he_mp_rest : MeasurePreserving (snocPiMeasurableEquiv m)
        (volume.restrict (Set.Ici (0 : ℝ) ×ˢ orthantPi m))
        (volume.restrict (orthantPi (m + 1))) := by
      simpa only [preimage_snocPiMeasurableEquiv_orthantPi m] using
        (measurePreserving_snocPiMeasurableEquiv m).restrict_preimage_emb
          (snocPiMeasurableEquiv m).measurableEmbedding (orthantPi (m + 1))
    let gneg_prod : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ max (-g (Fin.snoc p.2 p.1)) 0
    have hgneg_fn : ((fun z ↦ max (-g z) 0) ∘ ⇑(snocPiMeasurableEquiv m)) = gneg_prod :=
      funext fun p ↦ by simp [gneg_prod, snocPiMeasurableEquiv_apply]
    have hgneg_prod_int : Integrable gneg_prod (μt.prod μy) := by
      rw [← hprod_meas, ← hgneg_fn]
      exact (he_mp_rest.integrable_comp_emb
        (snocPiMeasurableEquiv m).measurableEmbedding).mpr hg_neg
    let N : ℝ → ℝ := fun t ↦ ∫ y in orthantPi m, max (-g (Fin.snoc y t)) 0
    have hN_int : IntegrableOn N (Set.Ici (0 : ℝ)) volume := hgneg_prod_int.integral_prod_left
    have hN_eq : (∫ t in Set.Ici (0 : ℝ), N t) = ∫ z in orthantPi (m + 1), max (-g z) 0 := by
      have h1 : (∫ z in orthantPi (m + 1), max (-g z) 0) = ∫ p, gneg_prod p ∂(μt.prod μy) := by
        rw [← hprod_meas,
          ← he_mp_rest.integral_comp (snocPiMeasurableEquiv m).measurableEmbedding]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ congrFun hgneg_fn p)
      rw [h1, integral_prod _ hgneg_prod_int]
    let gpos_prod : ℝ × (Fin m → ℝ) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (max (g (Fin.snoc p.2 p.1)) 0)
    have hgpos_fn :
        ((fun z ↦ ENNReal.ofReal (max (g z) 0)) ∘ ⇑(snocPiMeasurableEquiv m)) = gpos_prod :=
      funext fun p ↦ by simp [gpos_prod, snocPiMeasurableEquiv_apply]
    have hgpos_prod_aem : AEMeasurable gpos_prod (μt.prod μy) := by
      rw [← hprod_meas, ← hgpos_fn]
      exact (((continuousOn_max_zero hg_cont).aemeasurable
        (measurableSet_orthantPi (m + 1))).ennreal_ofReal).comp_quasiMeasurePreserving
          he_mp_rest.quasiMeasurePreserving
    let P_enn : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y in orthantPi m, ENNReal.ofReal (max (g (Fin.snoc y t)) 0)
    have hP_aem : AEMeasurable P_enn μt := hgpos_prod_aem.lintegral_prod_right'
    have hP_eq : ∫⁻ t in Set.Ici (0 : ℝ), P_enn t =
        ∫⁻ z in orthantPi (m + 1), ENNReal.ofReal (max (g z) 0) := by
      have h1 : ∫⁻ z in orthantPi (m + 1), ENNReal.ofReal (max (g z) 0) =
          ∫⁻ p, gpos_prod p ∂(μt.prod μy) := by
        rw [← hprod_meas,
          ← he_mp_rest.lintegral_comp_emb (snocPiMeasurableEquiv m).measurableEmbedding]
        exact lintegral_congr fun p ↦ congrFun hgpos_fn p
      rw [h1, lintegral_prod _ hgpos_prod_aem]
    have hae_slice : ∀ᵐ t ∂μt, P_enn t ≠ ⊤ ∧ (P_enn t).toReal = c t + N t := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, hgneg_prod_int.prod_right_ae]
        with t ht hslice_neg
      have hcont_t : ContinuousOn (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) (orthantPi m) := by
        refine hg_cont.comp (continuous_snoc t).continuousOn fun y hy ↦ ?_
        rw [mem_orthantPi_iff] at hy ⊢
        intro r; refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simpa using ht
        · simpa using hy i
      have hih := hasIteratedImproperIntegralIci_eq_lintegral_pos_sub_integral_neg
        hcont_t hslice_neg (hc_slice t ht)
      change (c t : EReal) = (P_enn t).toEReal - (N t : EReal) at hih
      have hne_top : P_enn t ≠ ⊤ := fun htop ↦ by
        rw [htop, show (⊤ : ℝ≥0∞).toEReal = ⊤ from rfl, EReal.top_sub_coe] at hih
        exact EReal.coe_ne_top (c t) hih
      refine ⟨hne_top, ?_⟩
      have hcoe_p : (P_enn t).toEReal = ((P_enn t).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hcoe_p, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hih
      linarith
    rw [hasImproperIntegralIci_eq_lintegral_sub_integral hc_imp hN_int hP_aem hae_slice,
      hP_eq, hN_eq]

private theorem hasIteratedImproperIntegral_eq_of_integrableOn_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (positiveOrthant n))
    (hneg : IntegrableOn (fun x ↦ max (-f x) 0) (positiveOrthant n) volume)
    {σ : Equiv.Perm (Fin n)} {s : EReal} (hσ : HasIteratedImproperIntegral f σ s) :
    s = (∫⁻ x in positiveOrthant n, ENNReal.ofReal (max (f x) 0)).toEReal -
      ↑(∫ x in positiveOrthant n, max (-f x) 0) := by
  have heσ_pre := preimage_permToLpMeasurableEquiv_positiveOrthant σ
  have heσ_rest : MeasurePreserving (permToLpMeasurableEquiv σ) (volume.restrict (orthantPi n))
      (volume.restrict (positiveOrthant n)) := by
    simpa only [heσ_pre] using (measurePreserving_permToLpMeasurableEquiv σ).restrict_preimage_emb
      (permToLpMeasurableEquiv σ).measurableEmbedding (positiveOrthant n)
  let g : (Fin n → ℝ) → ℝ := fun y ↦ f (WithLp.toLp 2 (y ∘ σ.symm))
  have hg_apply : ∀ y, g y = f (permToLpMeasurableEquiv σ y) :=
    fun y ↦ by simp [g, permToLpMeasurableEquiv_apply]
  have hg_cont : ContinuousOn g (orthantPi n) := by
    rw [show g = f ∘ ⇑(permToLpMeasurableEquiv σ) from funext hg_apply]
    exact hf.comp (continuous_permToLpMeasurableEquiv σ).continuousOn fun y hy ↦ by
      rwa [← Set.mem_preimage, heσ_pre]
  have hg_neg : IntegrableOn (fun y ↦ max (-g y) 0) (orthantPi n) volume := by
    have hcomp : (fun y ↦ max (-g y) 0) =
        (fun x ↦ max (-f x) 0) ∘ ⇑(permToLpMeasurableEquiv σ) :=
      funext fun y ↦ by simp [hg_apply]
    rw [IntegrableOn, hcomp]
    exact (heσ_rest.integrable_comp_emb (permToLpMeasurableEquiv σ).measurableEmbedding).mpr hneg
  rw [hasIteratedImproperIntegral_def] at hσ
  rw [hasIteratedImproperIntegralIci_eq_lintegral_pos_sub_integral_neg hg_cont hg_neg hσ]
  simp_rw [hg_apply]
  rw [heσ_rest.lintegral_comp_emb (permToLpMeasurableEquiv σ).measurableEmbedding
      (fun x ↦ ENNReal.ofReal (max (f x) 0)),
    heσ_rest.integral_comp (permToLpMeasurableEquiv σ).measurableEmbedding
      (fun x ↦ max (-f x) 0)]

/-- Necessary permutation-invariance condition for existence of the extended improper integral on
`positiveOrthant n = [0, ∞)^n`: if `f` is continuous on `positiveOrthant n` and
`ExistsExtendedImproperIntegralOnOrthant f` holds, then any two existing permuted iterated improper
integrals of `f` agree. -/
theorem iteratedImproperIntegral_eq_of_existsExtendedImproperIntegralOnOrthant
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (positiveOrthant n))
    (hext : ExistsExtendedImproperIntegralOnOrthant f)
    {σ τ : Equiv.Perm (Fin n)} {s₁ s₂ : EReal}
    (hσ : HasIteratedImproperIntegral f σ s₁)
    (hτ : HasIteratedImproperIntegral f τ s₂) :
    s₁ = s₂ := by
  rcases integrableOn_pos_or_neg_of_existsExtendedImproperIntegralOnOrthant hf hext with hpos | hneg
  · have hpos' : IntegrableOn (fun x ↦ max (-(-f x)) 0) (positiveOrthant n) volume := by
      simpa only [neg_neg] using hpos
    have h1 := hasIteratedImproperIntegral_eq_of_integrableOn_neg hf.neg hpos' hσ.neg
    have h2 := hasIteratedImproperIntegral_eq_of_integrableOn_neg hf.neg hpos' hτ.neg
    simpa only [neg_neg] using congrArg Neg.neg (h1.trans h2.symm)
  · exact (hasIteratedImproperIntegral_eq_of_integrableOn_neg hf hneg hσ).trans
      (hasIteratedImproperIntegral_eq_of_integrableOn_neg hf hneg hτ).symm

/-! ### 3. Canonical non-vacuity witness for extended improper integrals -/

private theorem integrable_unitIntegralBump (n : ℕ) :
    Integrable (unitIntegralBump n) volume := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  refine (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).mp ?_
  have hprod : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, unitBump1D (y i)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ : Fin n ↦ unitBump1D)
      (μ := fun _ : Fin n ↦ volume) (fun _ ↦ integrable_unitBump1D)
  simpa [Function.comp_def] using hprod

private theorem integral_unitIntegralBump (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin n), unitIntegralBump n x) = 1 := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hfn : (fun y : Fin n → ℝ ↦
      unitIntegralBump n ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.symm y)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, unitBump1D (y i) := by ext y; simp
  rw [hfn, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp [integral_unitBump1D]

private theorem hasIteratedSeriesSum_single_zero :
    ∀ {m : ℕ}, HasIteratedSeriesSum (fun k : Fin m → ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1
  | 0 => by
    rw [hasIteratedSeriesSum_zero_iff]
    simp [Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) 0]
  | m + 1 => by
    rw [hasIteratedSeriesSum_succ_iff]
    refine ⟨fun j₀ ↦ if j₀ = 0 then 1 else 0, fun j₀ ↦ ?_, ?_⟩
    · by_cases hj₀ : j₀ = 0
      · subst hj₀
        have hfn : (fun tail : Fin m → ℕ ↦
            if (Fin.cons 0 tail : Fin (m + 1) → ℕ) = 0 then (1 : ℝ) else 0) =
            fun tail : Fin m → ℕ ↦ if tail = 0 then (1 : ℝ) else 0 := by
          ext tail
          have hiff : (Fin.cons 0 tail : Fin (m + 1) → ℕ) = 0 ↔ tail = 0 := by
            refine ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h i.succ, fun h ↦ ?_⟩
            subst h; ext r; exact Fin.cases rfl (fun _ ↦ rfl) r
          simp [hiff]
        simpa only [ite_true, EReal.coe_one, hfn] using hasIteratedSeriesSum_single_zero
      · have hfn : (fun tail : Fin m → ℕ ↦
            if (Fin.cons j₀ tail : Fin (m + 1) → ℕ) = 0 then (1 : ℝ) else 0) =
            fun _ : Fin m → ℕ ↦ (0 : ℝ) := by
          ext tail
          have hne : (Fin.cons j₀ tail : Fin (m + 1) → ℕ) ≠ 0 :=
            fun h ↦ hj₀ (by simpa using congrFun h 0)
          simp [hne]
        simpa [hj₀, hfn] using (hasIteratedSeriesSum_zero_const (n := m))
    · exact hasExtendedSeqSum_coe_iff.mpr (HasSeqSum.of_hasSum (hasSum_ite_eq (0 : ℕ) (1 : ℝ)))

/-- Concrete non-vacuity witness: the shifted smooth bump `x ↦ unitIntegralBump n (x -
latticeCenter 0)` is continuous on `positiveOrthant n`, possesses an extended improper integral on
`positiveOrthant n`, and has permuted iterated improper integral `1` for every permutation `σ`. -/
theorem existsExtendedImproperIntegralOnOrthant_unitIntegralBump_shift
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ContinuousOn (fun x ↦ unitIntegralBump n (x - latticeCenter 0)) (positiveOrthant n) ∧
      ExistsExtendedImproperIntegralOnOrthant
        (fun x ↦ unitIntegralBump n (x - latticeCenter 0)) ∧
      HasIteratedImproperIntegral
        (fun x ↦ unitIntegralBump n (x - latticeCenter 0)) σ 1 := by
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ unitIntegralBump n (x - latticeCenter 0)
  have hf₀_cont : Continuous f₀ :=
    (contDiff_unitIntegralBump n).continuous.comp (continuous_id.sub continuous_const)
  refine ⟨hf₀_cont.continuousOn, ?_, ?_⟩
  · rw [existsExtendedImproperIntegralOnOrthant_def]
    refine ⟨1, fun K hK ↦ ?_⟩
    rw [isCompactExhaustion_def] at hK
    rcases hK with ⟨_, _, _, hK_mono, hK_abs⟩
    refine ⟨fun _ ↦ ((integrable_unitIntegralBump n).comp_sub_right (latticeCenter 0)).integrableOn,
      ?_⟩
    obtain ⟨m₀, hm₀⟩ := hK_abs (orthantBox n 2)
      (isCompact_orthantBox n 2) (orthantBox_subset_positiveOrthant n 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop m₀] with m hm
    have hbox_sub : orthantBox n 2 ⊆ K m := hm₀.trans (hK_mono hm)
    have hint_eq : (∫ x in K m, f₀ x) = ∫ x, f₀ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hx_not : x ∉ orthantBox n 2 := fun h ↦ hx (hbox_sub h)
      simp only [orthantBox, Set.mem_ofPred_eq, Set.mem_Icc, not_forall, not_and_or] at hx_not
      rcases hx_not with ⟨i, hi⟩
      have habs : 49 / 100 ≤ |(x - latticeCenter (0 : Fin n → ℕ)) i| := by
        rw [show (x - latticeCenter (0 : Fin n → ℕ)) i = x i - 1 by simp]
        rcases hi with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact unitIntegralBump_eq_zero_of_exists_le_abs habs
    have htot : (∫ x, f₀ x) = 1 := by
      dsimp only [f₀]
      rw [integral_sub_right_eq_self (unitIntegralBump n) (latticeCenter 0),
        integral_unitIntegralBump]
    rw [hint_eq, htot, EReal.coe_one]
  · let b₀ : (Fin n → ℕ) → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hgrid : gridBumpSeries b₀ = f₀ := by
      ext x; rw [gridBumpSeries_def, tsum_eq_single 0]
      · simp [b₀, f₀]
      · intro j hj; simp [b₀, hj]
    change HasIteratedImproperIntegral f₀ σ 1
    rw [← hgrid]
    apply hasIteratedImproperIntegral_gridBumpSeries
    have hperm : (fun k : Fin n → ℕ ↦ b₀ (fun i ↦ k (Fin.rev (σ.symm i)))) =
        fun k : Fin n → ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k
      have hiff : (fun i : Fin n ↦ k (Fin.rev (σ.symm i))) = 0 ↔ k = 0 :=
        ⟨fun h ↦ funext fun r ↦ by simpa using congrFun h (σ (Fin.rev r)),
          fun h ↦ by subst h; rfl⟩
      simp [b₀, hiff]
    rw [hperm]; exact hasIteratedSeriesSum_single_zero

/-! ### 4. Non-existence of extended improper integral for rearrangements of `gridBumpSeries` -/

private def bumpCell {n : ℕ} (j : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc ((j i : ℝ) + 51 / 100) ((j i : ℝ) + 149 / 100)}

private theorem mem_bumpCell_iff_abs {n : ℕ} {j : Fin n → ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ bumpCell j ↔ ∀ i : Fin n, |x i - ((j i : ℝ) + 1)| ≤ 49 / 100 := by
  simp only [bumpCell, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private theorem isCompact_bumpCell {n : ℕ} (j : Fin n → ℕ) : IsCompact (bumpCell j) :=
  isCompact_pi_Icc (fun i ↦ (j i : ℝ) + 51 / 100) (fun i ↦ (j i : ℝ) + 149 / 100)

private theorem measurableSet_bumpCell {n : ℕ} (j : Fin n → ℕ) : MeasurableSet (bumpCell j) :=
  (isCompact_bumpCell j).isClosed.measurableSet

private theorem bumpCell_subset_positiveOrthant {n : ℕ} (j : Fin n → ℕ) :
    bumpCell j ⊆ positiveOrthant n :=
  fun _ hx i ↦ by linarith [Nat.cast_nonneg (α := ℝ) (j i), (hx i).1]

private theorem pairwise_disjoint_bumpCell (n : ℕ) :
    Pairwise fun j₁ j₂ : Fin n → ℕ ↦ Disjoint (bumpCell j₁) (bumpCell j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  rw [mem_bumpCell_iff_abs] at hx₁ hx₂
  have h1 := abs_le.mp (hx₁ i)
  have h2 := abs_le.mp (hx₂ i)
  have hc1 : (j₁ i : ℤ) < (j₂ i : ℤ) + 1 := by exact_mod_cast (by linarith : (j₁ i : ℝ) < j₂ i + 1)
  have hc2 : (j₂ i : ℤ) < (j₁ i : ℤ) + 1 := by exact_mod_cast (by linarith : (j₂ i : ℝ) < j₁ i + 1)
  omega

private theorem bump_eq_zero_of_not_mem_bumpCell {n : ℕ} {j : Fin n → ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ bumpCell j) :
    unitIntegralBump n (x - latticeCenter j) = 0 := by
  rw [mem_bumpCell_iff_abs] at hx
  push Not at hx
  rcases hx with ⟨i, hi⟩
  exact unitIntegralBump_eq_zero_of_exists_le_abs (i := i) (by simp [hi.le])

private theorem integral_bumpCell_gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ)
    (j : Fin n → ℕ) : (∫ x in bumpCell j, gridBumpSeries b x) = b j := by
  have hcongr : ∀ x ∈ bumpCell j,
      gridBumpSeries b x = b j * unitIntegralBump n (x - latticeCenter j) := fun x hx ↦ by
    rw [gridBumpSeries_def]
    refine tsum_eq_single j fun j' hj' ↦ ?_
    by_cases hmem : x ∈ bumpCell j'
    · exact False.elim (Set.disjoint_left.mp (pairwise_disjoint_bumpCell n hj') hmem hx)
    · rw [bump_eq_zero_of_not_mem_bumpCell hmem, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_bumpCell j) hcongr,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by rw [bump_eq_zero_of_not_mem_bumpCell hx, mul_zero]),
    integral_const_mul, integral_sub_right_eq_self (unitIntegralBump n) (latticeCenter j),
    integral_unitIntegralBump, mul_one]

private def cubeIndexFinset (n m : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range m

private theorem mem_cubeIndexFinset_iff {n m : ℕ} {j : Fin n → ℕ} :
    j ∈ cubeIndexFinset n m ↔ ∀ i : Fin n, j i < m := by simp [cubeIndexFinset]

private theorem bumpCell_subset_orthantBox_add_half {n m : ℕ} {j : Fin n → ℕ}
    (hj : j ∈ cubeIndexFinset n m) : bumpCell j ⊆ orthantBox n ((m : ℝ) + 1 / 2) := by
  rw [mem_cubeIndexFinset_iff] at hj
  intro x hx i
  have hji : (j i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hj i)
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j i), (hx i).1], by linarith [(hx i).2]⟩

private theorem disjoint_orthantBox_add_half_bumpCell {n m : ℕ} {j : Fin n → ℕ}
    (hj : j ∉ cubeIndexFinset n m) :
    Disjoint (orthantBox n ((m : ℝ) + 1 / 2)) (bumpCell j) := by
  rw [mem_cubeIndexFinset_iff] at hj; push Not at hj; rcases hj with ⟨i, hi⟩
  rw [Set.disjoint_left]
  intro x hx_box hx_cell
  linarith [Nat.cast_le (α := ℝ).mpr hi, (hx_box i).2, (hx_cell i).1]

private def cellUnion {n : ℕ} (m : ℕ) (F : Finset (Fin n → ℕ)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  orthantBox n ((m : ℝ) + 1 / 2) ∪ ⋃ j ∈ F, bumpCell j

private theorem isCompact_cellUnion {n : ℕ} (m : ℕ) (F : Finset (Fin n → ℕ)) :
    IsCompact (cellUnion m F) :=
  (isCompact_orthantBox n ((m : ℝ) + 1 / 2)).union
    (F.finite_toSet.isCompact_biUnion fun j _ ↦ isCompact_bumpCell j)

private theorem cellUnion_subset_positiveOrthant {n : ℕ} (m : ℕ) (F : Finset (Fin n → ℕ)) :
    cellUnion m F ⊆ positiveOrthant n :=
  Set.union_subset (orthantBox_subset_positiveOrthant n ((m : ℝ) + 1 / 2))
    (Set.iUnion₂_subset fun j _ ↦ bumpCell_subset_positiveOrthant j)

private theorem integral_cellUnion_gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ)
    (m : ℕ) (F : Finset (Fin n → ℕ)) :
    (∫ x in cellUnion m F, gridBumpSeries b x) = ∑ j ∈ cubeIndexFinset n m ∪ F, b j := by
  classical
  let G : Finset (Fin n → ℕ) := cubeIndexFinset n m ∪ F
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ G, bumpCell j
  have hU_sub : U ⊆ cellUnion m F := Set.iUnion₂_subset fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hjm | hjF
    · exact (bumpCell_subset_orthantBox_add_half hjm).trans Set.subset_union_left
    · exact (Set.subset_biUnion_of_mem hjF).trans Set.subset_union_right
  have hU_meas : MeasurableSet U := G.measurableSet_biUnion fun j _ ↦ measurableSet_bumpCell j
  have hC_meas : MeasurableSet (cellUnion m F) := (isCompact_cellUnion m F).isClosed.measurableSet
  have hzero_diff : ∀ x ∈ cellUnion m F \ U, gridBumpSeries b x = 0 := by
    rintro x ⟨hx_cell, hx_notU⟩
    rw [gridBumpSeries_def]
    have hz : ∀ j : Fin n → ℕ, b j * unitIntegralBump n (x - latticeCenter j) = 0 := fun j ↦ by
      have hx_not_j : x ∉ bumpCell j := by
        by_cases hjG : j ∈ G
        · exact fun hxj ↦ hx_notU (Set.mem_biUnion hjG hxj)
        · have hj_nc : j ∉ cubeIndexFinset n m := fun h ↦ hjG (Finset.mem_union_left F h)
          have hj_nF : j ∉ F := fun h ↦ hjG (Finset.mem_union_right _ h)
          rcases hx_cell with hx_box | hx_union
          · exact Set.disjoint_left.mp (disjoint_orthantBox_add_half_bumpCell hj_nc) hx_box
          · rcases Set.mem_iUnion₂.mp hx_union with ⟨j', hj'F, hxj'⟩
            have hne : j' ≠ j := fun heq ↦ hj_nF (heq ▸ hj'F)
            exact Set.disjoint_left.mp (pairwise_disjoint_bumpCell n hne) hxj'
      rw [bump_eq_zero_of_not_mem_bumpCell hx_not_j, mul_zero]
    simp_rw [hz, tsum_zero]
  rw [(Set.union_sdiff_cancel hU_sub).symm,
    integral_union_eq_left_of_forall (hC_meas.diff hU_meas) hzero_diff,
    integral_biUnion_finset G (fun j _ ↦ measurableSet_bumpCell j)
      (fun _ _ _ _ hne ↦ pairwise_disjoint_bumpCell n hne)
      (fun j _ ↦ (contDiff_gridBumpSeries b).continuous.continuousOn.integrableOn_compact
        (isCompact_bumpCell j))]
  exact Finset.sum_congr rfl fun j _ ↦ integral_bumpCell_gridBumpSeries b j

private noncomputable def posGridStepN {n : ℕ} (a : ℕ → ℝ) (b : (Fin n → ℕ) → ℝ)
    (ha : IsConditionallyConvergable a) : ℕ → ℕ
  | 0 =>
    Classical.choose ((Filter.tendsto_atTop.mp (hasExtendedSeqSum_top_iff.mp ha.2.1)
      (∑ j ∈ cubeIndexFinset n 0, |b j|)).exists)
  | m + 1 =>
    max (posGridStepN a b ha m) (Classical.choose
      ((Filter.tendsto_atTop.mp (hasExtendedSeqSum_top_iff.mp ha.2.1)
        (((m + 1 : ℕ) : ℝ) + ∑ j ∈ cubeIndexFinset n (m + 1), |b j|)).exists))

private theorem exists_compactExhaustion_gridBumpSeries_tendsto_top {n : ℕ}
    {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    {b : (Fin n → ℕ) → ℝ} (hb : IsRearrangement a b) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), IsCompactExhaustion K ∧
      Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K m, gridBumpSeries b x) : EReal))
        Filter.atTop (nhds ⊤) := by
  classical
  obtain ⟨τ, hτ⟩ := isRearrangement_iff.mp hb
  let N : ℕ → ℕ := posGridStepN a b ha
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hN_spec : ∀ m : ℕ,
      (m : ℝ) + (∑ j ∈ cubeIndexFinset n m, |b j|) ≤ seqPartialSum (posTerms a) (N m) := fun m ↦ by
    cases m with
    | zero =>
      simpa [N, posGridStepN] using Classical.choose_spec
        ((Filter.tendsto_atTop.mp (hasExtendedSeqSum_top_iff.mp ha.2.1)
          (∑ j ∈ cubeIndexFinset n 0, |b j|)).exists)
    | succ m =>
      let hex := (Filter.tendsto_atTop.mp (hasExtendedSeqSum_top_iff.mp ha.2.1)
        (((m + 1 : ℕ) : ℝ) + ∑ j ∈ cubeIndexFinset n (m + 1), |b j|)).exists
      exact (Classical.choose_spec hex).trans (monotone_seqPartialSum_of_nonneg (posTerms_nonneg a)
        (le_max_right (posGridStepN a b ha m) (Classical.choose hex)))
  let F : ℕ → Finset (Fin n → ℕ) := fun m ↦
    ((Finset.range (N m)).filter fun k ↦ 0 < a k).map τ.symm.toEmbedding
  refine ⟨fun m ↦ cellUnion m (F m), ?_, ?_⟩
  · rw [isCompactExhaustion_def]
    refine ⟨fun m ↦ isCompact_cellUnion m (F m),
      fun m ↦ (isCompact_cellUnion m (F m)).isClosed.measurableSet,
      fun m ↦ cellUnion_subset_positiveOrthant m (F m),
      fun _ _ hm ↦ Set.union_subset_union (orthantBox_mono (by gcongr))
        (Set.biUnion_mono (Finset.map_subset_map.mpr
          (Finset.filter_subset_filter _ (Finset.range_mono (hN_mono hm)))) fun _ _ ↦
            Set.Subset.rfl),
      fun C hC hC_sub ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_subset_orthantBox_of_isCompact hC hC_sub
    exact ⟨m, hm.trans ((orthantBox_mono (by linarith)).trans Set.subset_union_left)⟩
  · rw [EReal.tendsto_coe_nhds_top_iff]
    refine Filter.tendsto_atTop_mono (fun m ↦ ?_) tendsto_natCast_atTop_atTop
    rw [integral_cellUnion_gridBumpSeries b m (F m),
      ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
    have hF_sum : ∑ j ∈ F m, b j = seqPartialSum (posTerms a) (N m) := by
      dsimp only [F]; rw [Finset.sum_map, seqPartialSum_def]
      simp_rw [Function.Embedding.coeFn_mk, hτ, Equiv.apply_symm_apply]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ (posTerms_def a k).symm
    have h1 : -(∑ j ∈ cubeIndexFinset n m \ F m, |b j|) ≤ ∑ j ∈ cubeIndexFinset n m \ F m, b j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ neg_abs_le (b j)
    have h2 : ∑ j ∈ cubeIndexFinset n m \ F m, |b j| ≤ ∑ j ∈ cubeIndexFinset n m, |b j| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ abs_nonneg _
    linarith [hN_spec m]

/-- For any `n`-dimensional rearrangement `b` of a conditionally convergable real series `a`, the
smooth bump grid series `gridBumpSeries b` does not possess an improper integral in the extended
sense on `positiveOrthant n = [0, ∞)^n`. -/
theorem not_existsExtendedImproperIntegralOnOrthant_gridBumpSeries_of_rearrangement
    {n : ℕ} {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    {b : (Fin n → ℕ) → ℝ} (hb : IsRearrangement a b) :
    ¬ ExistsExtendedImproperIntegralOnOrthant (gridBumpSeries b) := by
  intro hext
  rw [existsExtendedImproperIntegralOnOrthant_def] at hext
  rcases hext with ⟨L, hL⟩
  obtain ⟨K₁, hK₁_exh, hK₁_top⟩ := exists_compactExhaustion_gridBumpSeries_tendsto_top ha hb
  have hb_neg : IsRearrangement (fun k ↦ -a k) (fun j ↦ -b j) :=
    let ⟨τ, hτ⟩ := isRearrangement_iff.mp hb
    isRearrangement_iff.mpr ⟨τ, fun j ↦ by rw [hτ j]⟩
  obtain ⟨K₂, hK₂_exh, hK₂_top⟩ :=
    exists_compactExhaustion_gridBumpSeries_tendsto_top ha.neg hb_neg
  have hgrid_neg : ∀ x : EuclideanSpace ℝ (Fin n),
      gridBumpSeries (fun j ↦ -b j) x = -gridBumpSeries b x := fun x ↦ by
    rw [gridBumpSeries_def, gridBumpSeries_def, ← tsum_neg]
    exact tsum_congr fun j ↦ neg_mul (b j) _
  have hK₂_bot : Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K₂ m, gridBumpSeries b x) : EReal))
      Filter.atTop (nhds ⊥) := by
    have hneg : Filter.Tendsto
        (fun m : ℕ ↦ -(↑(∫ x in K₂ m, gridBumpSeries (fun j ↦ -b j) x) : EReal))
        Filter.atTop (nhds (-(⊤ : EReal))) :=
      (continuous_neg.tendsto (⊤ : EReal)).comp hK₂_top
    rw [EReal.neg_top] at hneg
    refine hneg.congr fun m ↦ ?_
    simp_rw [hgrid_neg]; rw [integral_neg, EReal.coe_neg, neg_neg]
  exact top_ne_bot ((tendsto_nhds_unique (hL K₁ hK₁_exh).2 hK₁_top).symm.trans
    (tendsto_nhds_unique (hL K₂ hK₂_exh).2 hK₂_bot))

/-! ### 5. Dyadic logarithmic pullback from `[0, ∞)^n` to `(0, 1]^n` -/

/-- Dyadic logarithmic pullback of `f : EuclideanSpace ℝ (Fin n) → ℝ` from `positiveOrthant n =
[0, ∞)^n` to `unitHalfOpenCube n = (0, 1]^n`, mapping each coordinate `x_i > 0` to
`-log(x_i) / log 2` with Jacobian factor `∏ i, (x_i * log 2)⁻¹` (and `0` outside the strictly
positive orthant), so lattice centers `(j_1 + 1, …, j_n + 1)` pull back to dyadic peaks
`(1 / 2^{j_1 + 1}, …, 1 / 2^{j_n + 1}) ∈ (0, 1]^n`. -/
def dyadicPullbackToUnitCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ∀ i : Fin n, 0 < x i then
    (∏ i : Fin n, (x i * Real.log 2)⁻¹) *
      f (WithLp.toLp 2 fun i ↦ -Real.log (x i) / Real.log 2)
  else 0

/-- Unfolding lemma for `dyadicPullbackToUnitCube`. -/
theorem dyadicPullbackToUnitCube_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dyadicPullbackToUnitCube f x =
      if ∀ i : Fin n, 0 < x i then
        (∏ i : Fin n, (x i * Real.log 2)⁻¹) *
          f (WithLp.toLp 2 fun i ↦ -Real.log (x i) / Real.log 2)
      else 0 := by rfl

/-- If `f` is `C^∞` smooth on `positiveOrthant n = [0, ∞)^n`, then `dyadicPullbackToUnitCube f` is
`C^∞` smooth on `unitHalfOpenCube n = (0, 1]^n`. -/
theorem contDiffOn_dyadicPullbackToUnitCube_of_contDiffOn
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dyadicPullbackToUnitCube f) (unitHalfOpenCube n) := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 < x i}
  have hsub : unitHalfOpenCube n ⊆ U := fun _ hx i ↦ (hx i).1
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  let pr := fun i : Fin n ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i
  have hjac_finset : ∀ s : Finset (Fin n), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, (x i * Real.log 2)⁻¹) U := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [contDiffOn_const]
    | @insert i s hi ih =>
      have hi_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i * Real.log 2)⁻¹) U :=
        ((pr i).contDiff.contDiffOn.mul contDiffOn_const).inv
          fun x hx ↦ mul_ne_zero (hx i).ne' hlog2_ne
      simpa only [Finset.prod_insert hi] using hi_cd.mul ih
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ -Real.log (x i) / Real.log 2)
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦
        (((pr i).contDiff.contDiffOn.log fun x hx ↦ (hx i).ne').neg).div_const (Real.log 2))
  have hmaps : Set.MapsTo Φ (unitHalfOpenCube n) (positiveOrthant n) := fun x hx i ↦
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hx i).1.le (hx i).2)) (Real.log_pos one_lt_two).le
  refine (((hjac_finset Finset.univ).mono hsub).mul
      (hf.comp (hΦ.mono hsub) hmaps)).congr fun x hx ↦ ?_
  rw [dyadicPullbackToUnitCube_def]
  split_ifs with hp
  · rfl
  · exact False.elim (hp (hsub hx))

/-- If `f` is `C^∞` smooth on `EuclideanSpace ℝ (Fin n)`, then `dyadicPullbackToUnitCube f` is
`C^∞` smooth on `unitHalfOpenCube n = (0, 1]^n`. -/
theorem contDiffOn_dyadicPullbackToUnitCube
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dyadicPullbackToUnitCube f) (unitHalfOpenCube n) :=
  contDiffOn_dyadicPullbackToUnitCube_of_contDiffOn hf.contDiffOn

private def dyadicPullbackPi {m : ℕ} (g : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : ℝ :=
  (∏ r : Fin m, (z r * Real.log 2)⁻¹) * g (fun r ↦ -Real.log (z r) / Real.log 2)

private theorem HasImproperIntegralIoc.const_mul_real {g : ℝ → ℝ} {r : ℝ} (w : ℝ)
    (hg : HasImproperIntegralIoc g (r : EReal)) :
    HasImproperIntegralIoc (fun t ↦ w * g t) ((w * r : ℝ) : EReal) := by
  rw [hasImproperIntegralIoc_def] at hg ⊢
  exact ⟨fun ε hε ↦ (hg.1 ε hε).const_mul w,
    EReal.tendsto_coe.mpr (((EReal.tendsto_coe.mp hg.2).const_mul w).congr fun _ ↦
      (intervalIntegral.integral_const_mul w g).symm)⟩

private theorem HasIteratedImproperIntegralIoc.const_mul_real :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {r : ℝ} (w : ℝ),
      HasIteratedImproperIntegralIoc g (r : EReal) →
      HasIteratedImproperIntegralIoc (fun z ↦ w * g z) ((w * r : ℝ) : EReal)
  | 0, _, _, _, hg => by
    rw [hasIteratedImproperIntegralIoc_zero_iff, EReal.coe_eq_coe_iff] at hg ⊢; rw [hg]
  | _ + 1, _, _, w, ⟨c, hc, hs⟩ =>
    ⟨fun t ↦ w * c t, fun t ht ↦ (hc t ht).const_mul_real w, hs.const_mul_real w⟩

private theorem HasIteratedImproperIntegralIoc.congr_Ioc :
    ∀ {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ} {s : EReal},
      (∀ z : Fin m → ℝ, (∀ r : Fin m, z r ∈ Set.Ioc 0 1) → g₁ z = g₂ z) →
      HasIteratedImproperIntegralIoc g₁ s → HasIteratedImproperIntegralIoc g₂ s
  | 0, _, _, _, heq, h₁ => by
    rw [hasIteratedImproperIntegralIoc_zero_iff] at h₁ ⊢
    rw [h₁, heq Fin.elim0 fun r ↦ r.elim0]
  | _ + 1, _, _, _, heq, ⟨c, hc, hs⟩ =>
    ⟨c, fun t ht ↦ (hc t ht).congr_Ioc fun y hy ↦ heq (Fin.snoc y t) fun r ↦
      Fin.lastCases (by simpa using ht) (fun i ↦ by simpa using hy i) r, hs⟩

private theorem hasImproperIntegralIoc_dyadicPullback1D {c : ℝ → ℝ} {s : EReal}
    (hc : HasImproperIntegralIci c s) :
    HasImproperIntegralIoc (fun t ↦ (t * Real.log 2)⁻¹ * c (-Real.log t / Real.log 2)) s := by
  rw [hasImproperIntegralIci_def] at hc
  rcases hc with ⟨hc_int, hc_lim⟩
  let φ : ℝ → ℝ := fun t ↦ -Real.log t / Real.log 2
  let φ' : ℝ → ℝ := fun t ↦ -(t * Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t := fun t ht ↦ by
    convert ((Real.hasDerivAt_log ht.ne').neg).div_const (Real.log 2) using 1
    simp only [φ']; field_simp [ht.ne', hlog2_pos.ne']
  have hstep : ∀ ε : ℝ, ε ∈ Set.Ioc 0 1 →
      IntervalIntegrable (fun t ↦ (t * Real.log 2)⁻¹ * c (φ t)) volume ε 1 ∧
        (∫ t in ε..(1 : ℝ), (t * Real.log 2)⁻¹ * c (φ t)) = ∫ u in (0 : ℝ)..(φ ε), c u := by
    intro ε hε
    have hφ_cont : ContinuousOn φ [[ε, (1 : ℝ)]] := by
      rw [Set.uIcc_of_le hε.2]
      exact ((Real.continuousOn_log.mono
        fun _ (ht : _ ∈ Set.Icc ε 1) ↦ (hε.1.trans_le ht.1).ne').neg).div_const _
    have hφ_d : ∀ t ∈ Set.Ioo (min ε 1) (max ε 1), HasDerivAt φ (φ' t) t := by
      rw [min_eq_left hε.2, max_eq_right hε.2]
      intro t (ht : t ∈ Set.Ioo ε 1)
      exact hφ_deriv t (hε.1.trans ht.1)
    have hφ_np : ∀ t ∈ Set.Ioo (min ε 1) (max ε 1), φ' t ≤ 0 := by
      rw [min_eq_left hε.2, max_eq_right hε.2]
      intro t (ht : t ∈ Set.Ioo ε 1)
      exact neg_nonpos.mpr (inv_nonneg.mpr (mul_nonneg (hε.1.trans ht.1).le hlog2_pos.le))
    have hc_φ : IntervalIntegrable c volume (φ ε) (φ 1) :=
      hφ1 ▸ (hc_int (φ ε)
        (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2)) hlog2_pos.le)).symm
    have hint_neg :=
      (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hφ_cont hφ_d hφ_np).mpr hc_φ
    have hfn_eq : (fun t ↦ (t * Real.log 2)⁻¹ * c (φ t)) = fun t ↦ -((c ∘ φ) t * φ' t) := by
      ext t; simp [φ', mul_comm]
    refine ⟨hfn_eq ▸ hint_neg.neg, ?_⟩
    rw [hfn_eq, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hφ_cont hφ_d hφ_np,
      hφ1, intervalIntegral.integral_symm, neg_neg]
  rw [hasImproperIntegralIoc_def]
  refine ⟨fun ε hε ↦ (hstep ε hε).1, ?_⟩
  have hφ_top : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hlog2_pos
  refine (hc_lim.comp hφ_top).congr' ?_
  filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with ε hε
  dsimp only [Function.comp_apply]
  rw [(hstep ε ⟨hε.1, hε.2.le⟩).2]

private theorem hasIteratedImproperIntegralIoc_dyadicPullbackPi :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s : EReal},
      HasIteratedImproperIntegralIci g s → HasIteratedImproperIntegralIoc (dyadicPullbackPi g) s
  | 0, _, _, hg => by
    rw [hasIteratedImproperIntegralIci_zero_iff] at hg
    rw [hasIteratedImproperIntegralIoc_zero_iff, hg]
    simp [dyadicPullbackPi,
      Subsingleton.elim (fun r : Fin 0 ↦ -Real.log (Fin.elim0 r) / Real.log 2) Fin.elim0]
  | m + 1, g, _, ⟨c, hc, hs⟩ => by
    rw [hasIteratedImproperIntegralIoc_succ_iff]
    refine ⟨fun t ↦ (t * Real.log 2)⁻¹ * c (-Real.log t / Real.log 2),
      fun t ht ↦ ?_, hasImproperIntegralIoc_dyadicPullback1D hs⟩
    have hu_nn : 0 ≤ -Real.log t / Real.log 2 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) (Real.log_pos one_lt_two).le
    have hih := hasIteratedImproperIntegralIoc_dyadicPullbackPi
      (hc (-Real.log t / Real.log 2) hu_nn)
    refine (hih.const_mul_real ((t * Real.log 2)⁻¹)).congr_Ioc fun y _ ↦ ?_
    dsimp only [dyadicPullbackPi]
    rw [Fin.prod_univ_castSucc]
    have hsnoc : (fun r : Fin (m + 1) ↦
          -Real.log ((Fin.snoc y t : Fin (m + 1) → ℝ) r) / Real.log 2) =
        Fin.snoc (fun i : Fin m ↦ -Real.log (y i) / Real.log 2) (-Real.log t / Real.log 2) := by
      ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [hsnoc]; ring

/-- The dyadic logarithmic pullback `dyadicPullbackToUnitCube f` preserves every existing permuted
iterated improper integral from `positiveOrthant n = [0, ∞)^n` to `unitHalfOpenCube n =
(0, 1]^n`. -/
theorem hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : Equiv.Perm (Fin n)} {s : EReal}
    (hσ : HasIteratedImproperIntegral f σ s) :
    HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f) σ s := by
  rw [hasIteratedImproperIntegral_def] at hσ
  rw [hasIteratedImproperIntegralUnitCube_def]
  refine (hasIteratedImproperIntegralIoc_dyadicPullbackPi hσ).congr_Ioc fun z hz ↦ ?_
  have hpos : ∀ i : Fin n, 0 < (WithLp.toLp 2 (z ∘ σ.symm)) i := fun i ↦ (hz (σ.symm i)).1
  rw [dyadicPullbackToUnitCube_def]
  split_ifs with hp
  · dsimp only [dyadicPullbackPi]
    congr 1
    exact (Equiv.prod_comp σ.symm fun r : Fin n ↦ (z r * Real.log 2)⁻¹).symm
  · exact False.elim (hp hpos)

/-! ### 6. Compact cube `[0, 1]^n` integrability and Fubini permutation invariance -/

/-- Recursive `m`-fold proper interval integral `∫_{0..1} ⋯ (∫_{0..1} g(y_0, …, y_{m-1}) dy_0) ⋯
dy_{m-1}` on `[0, 1]^m`, integrating from `y_0` (innermost) to `y_{m-1}` (outermost via
`Fin.snoc`). -/
def iteratedIccIntegral : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, g => g Fin.elim0
  | m + 1, g => ∫ t in (0 : ℝ)..1, iteratedIccIntegral (fun y : Fin m → ℝ ↦ g (Fin.snoc y t))

/-- Zero-dimensional base case of `iteratedIccIntegral`. -/
@[simp]
theorem iteratedIccIntegral_zero (g : (Fin 0 → ℝ) → ℝ) :
    iteratedIccIntegral g = g Fin.elim0 := by rfl

/-- Successor unfolding step of `iteratedIccIntegral` peeling off the outermost integral. -/
theorem iteratedIccIntegral_succ {m : ℕ} (g : (Fin (m + 1) → ℝ) → ℝ) :
    iteratedIccIntegral g =
      ∫ t in (0 : ℝ)..1, iteratedIccIntegral (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) := by rfl

/-- Permuted `n`-fold proper interval integral `∫_{0..1} ⋯ ∫_{0..1} f(x_1, …, x_n) dx_{σ(1)} ⋯
dx_{σ(n)}` on `unitClosedCube n = [0, 1]^n` in coordinate order `σ : Equiv.Perm (Fin n)`. -/
def iteratedClosedCubeIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  iteratedIccIntegral (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm)))

/-- Unfolding lemma for `iteratedClosedCubeIntegral`. -/
theorem iteratedClosedCubeIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) : iteratedClosedCubeIntegral f σ =
    iteratedIccIntegral (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) := by rfl

private def closedCubePi (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

private theorem mem_closedCubePi_iff {m : ℕ} {y : Fin m → ℝ} :
    y ∈ closedCubePi m ↔ ∀ i : Fin m, y i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [closedCubePi, Set.mem_pi, Set.mem_univ, forall_true_left]

private theorem isCompact_closedCubePi (m : ℕ) : IsCompact (closedCubePi m) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem isCompact_unitClosedCube (n : ℕ) : IsCompact (unitClosedCube n) := by
  rw [unitClosedCube_def]; exact isCompact_orthantBox n 1

private theorem preimage_permToLpMeasurableEquiv_unitClosedCube {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : permToLpMeasurableEquiv σ ⁻¹' unitClosedCube n = closedCubePi n := by
  ext y
  rw [Set.mem_preimage, permToLpMeasurableEquiv_apply, mem_unitClosedCube_iff, mem_closedCubePi_iff]
  exact ⟨fun h r ↦ by simpa using h (σ r), fun h i ↦ h (σ.symm i)⟩

private theorem closedCubePi_pullback_permToLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n)) (σ : Equiv.Perm (Fin n)) :
    ContinuousOn (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) (closedCubePi n) ∧
      (∫ y in closedCubePi n, f (WithLp.toLp 2 (y ∘ σ.symm))) = ∫ x in unitClosedCube n, f x := by
  have heσ_pre := preimage_permToLpMeasurableEquiv_unitClosedCube σ
  have heσ_rest : MeasurePreserving (permToLpMeasurableEquiv σ) (volume.restrict (closedCubePi n))
      (volume.restrict (unitClosedCube n)) := by
    simpa only [heσ_pre] using (measurePreserving_permToLpMeasurableEquiv σ).restrict_preimage_emb
      (permToLpMeasurableEquiv σ).measurableEmbedding (unitClosedCube n)
  have hg_apply : ∀ y : Fin n → ℝ,
      f (WithLp.toLp 2 (y ∘ σ.symm)) = f (permToLpMeasurableEquiv σ y) :=
    fun y ↦ by simp [permToLpMeasurableEquiv_apply]
  refine ⟨?_, ?_⟩
  · rw [show (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) =
      f ∘ ⇑(permToLpMeasurableEquiv σ) from funext hg_apply]
    exact hf.comp (continuous_permToLpMeasurableEquiv σ).continuousOn fun y hy ↦ by
      rwa [← Set.mem_preimage, heσ_pre]
  · simp_rw [hg_apply]
    exact heσ_rest.integral_comp (permToLpMeasurableEquiv σ).measurableEmbedding f

private theorem closedCubePi_fubini_succ {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (closedCubePi (m + 1))) :
    IntegrableOn (fun t : ℝ ↦ ∫ y in closedCubePi m, g (Fin.snoc y t)) (Set.Icc (0 : ℝ) 1) volume ∧
      (∫ z in closedCubePi (m + 1), g z) =
        ∫ t in Set.Icc (0 : ℝ) 1, ∫ y in closedCubePi m, g (Fin.snoc y t) := by
  have he_pre : snocPiMeasurableEquiv m ⁻¹' closedCubePi (m + 1) =
      Set.Icc (0 : ℝ) 1 ×ˢ closedCubePi m := by
    ext ⟨t, y⟩
    rw [Set.mem_preimage, snocPiMeasurableEquiv_apply, mem_closedCubePi_iff, Set.mem_prod,
      mem_closedCubePi_iff]
    exact ⟨fun h ↦ ⟨by simpa using h (Fin.last m), fun i ↦ by simpa using h i.castSucc⟩,
      fun ⟨ht, hy⟩ r ↦ Fin.lastCases (by simpa using ht) (fun i ↦ by simpa using hy i) r⟩
  have he_rest : MeasurePreserving (snocPiMeasurableEquiv m)
      (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ closedCubePi m))
      (volume.restrict (closedCubePi (m + 1))) := by
    simpa only [he_pre] using (measurePreserving_snocPiMeasurableEquiv m).restrict_preimage_emb
      (snocPiMeasurableEquiv m).measurableEmbedding (closedCubePi (m + 1))
  have hg_int : IntegrableOn g (closedCubePi (m + 1)) volume :=
    hg.integrableOn_compact (isCompact_closedCubePi (m + 1))
  have hfn : (g ∘ ⇑(snocPiMeasurableEquiv m)) =
      fun p : ℝ × (Fin m → ℝ) ↦ g (Fin.snoc p.2 p.1) :=
    funext fun p ↦ by simp [snocPiMeasurableEquiv_apply]
  have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g (Fin.snoc p.2 p.1))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (closedCubePi m))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hfn]
    exact (he_rest.integrable_comp_emb (snocPiMeasurableEquiv m).measurableEmbedding).mpr hg_int
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  rw [← integral_prod _ hprod_int, Measure.prod_restrict, ← Measure.volume_eq_prod,
    ← he_rest.integral_comp (snocPiMeasurableEquiv m).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ congrFun hfn p)

/-- Every continuous function on the compact unit cube `unitClosedCube n = [0, 1]^n` is Lebesgue
integrable on `unitClosedCube n`. -/
theorem integrableOn_unitClosedCube_of_continuousOn
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n)) : IntegrableOn f (unitClosedCube n) volume :=
  hf.integrableOn_compact (isCompact_unitClosedCube n)

private theorem iteratedIccIntegral_eq_setIntegral_closedCubePi :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ},
      ContinuousOn g (closedCubePi m) → iteratedIccIntegral g = ∫ y in closedCubePi m, g y
  | 0, g, _ => by
    rw [iteratedIccIntegral_zero, show closedCubePi 0 = Set.univ by ext y; simp [closedCubePi],
      Measure.restrict_univ,
      show g = fun _ : Fin 0 → ℝ ↦ g Fin.elim0 from
        funext fun y ↦ by rw [Subsingleton.elim y Fin.elim0],
      integral_const, measureReal_def, volume_fin_zero_univ, ENNReal.toReal_one, one_smul]
  | m + 1, g, hg => by
    rw [iteratedIccIntegral_succ, (closedCubePi_fubini_succ hg).2,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦
      iteratedIccIntegral_eq_setIntegral_closedCubePi
        (hg.comp (continuous_snoc t).continuousOn fun y hy ↦ ?_)
    rw [mem_closedCubePi_iff] at hy ⊢
    exact fun r ↦ Fin.lastCases (by simpa using ht) (fun i ↦ by simpa using hy i) r

/-- For a continuous function `f` on `unitClosedCube n = [0, 1]^n`, the permuted `n`-fold proper
interval integral `iteratedClosedCubeIntegral f σ` equals the Lebesgue integral
`∫ x in unitClosedCube n, f x`. -/
theorem iteratedClosedCubeIntegral_eq_setIntegral
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n)) (σ : Equiv.Perm (Fin n)) :
    iteratedClosedCubeIntegral f σ = ∫ x in unitClosedCube n, f x := by
  obtain ⟨hg_cont, hg_int⟩ := closedCubePi_pullback_permToLp hf σ
  rw [iteratedClosedCubeIntegral_def, iteratedIccIntegral_eq_setIntegral_closedCubePi hg_cont,
    hg_int]

/-- Fubini permutation invariance on the compact cube `unitClosedCube n = [0, 1]^n`: for any
continuous function `f` on `[0, 1]^n` and any permutations `σ, τ`, the permuted `n`-fold proper
interval integrals coincide. -/
theorem iteratedClosedCubeIntegral_eq_of_continuousOn
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n)) (σ τ : Equiv.Perm (Fin n)) :
    iteratedClosedCubeIntegral f σ = iteratedClosedCubeIntegral f τ := by
  rw [iteratedClosedCubeIntegral_eq_setIntegral hf σ,
    iteratedClosedCubeIntegral_eq_setIntegral hf τ]

private theorem hasImproperIntegralIoc_of_integrableOn_Icc {c : ℝ → ℝ}
    (hc : IntegrableOn c (Set.Icc (0 : ℝ) 1) volume) :
    HasImproperIntegralIoc c ↑(∫ t in Set.Icc (0 : ℝ) 1, c t) := by
  rw [hasImproperIntegralIoc_def]
  have hc_01 : IntervalIntegrable c volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hc
  refine ⟨fun ε hε ↦ hc_01.mono_set ?_, EReal.tendsto_coe.mpr ?_⟩
  · rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hε.2]
    exact Set.Icc_subset_Icc_left hε.1.le
  · have hprim_cont : ContinuousOn (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, c t) (Set.Icc (0 : ℝ) 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hc_01
          (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
    have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hmem fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hprim_within : Filter.Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, c t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [intervalIntegral.integral_same] using
        (hprim_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hle
    have h01_eq : (∫ t in (0 : ℝ)..1, c t) = ∫ t in Set.Icc (0 : ℝ) 1, c t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    have hsub_lim : Filter.Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..1, c t) - ∫ t in (0 : ℝ)..ε, c t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Icc (0 : ℝ) 1, c t)) := by
      rw [← h01_eq]
      simpa only [sub_zero] using tendsto_const_nhds.sub hprim_within
    refine hsub_lim.congr' ?_
    filter_upwards [hmem] with ε hε
    have hint_0ε : IntervalIntegrable c volume 0 ε := hc_01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hε.1.le]
      exact Set.Icc_subset_Icc_right hε.2.le)
    have hint_ε1 : IntervalIntegrable c volume ε 1 := hc_01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hε.2.le]
      exact Set.Icc_subset_Icc_left hε.1.le)
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_0ε hint_ε1]

private theorem hasIteratedImproperIntegralIoc_of_continuousOn_closedCubePi :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ},
      ContinuousOn g (closedCubePi m) →
      HasIteratedImproperIntegralIoc g ↑(∫ y in closedCubePi m, g y)
  | 0, _, hg => by
    rw [hasIteratedImproperIntegralIoc_zero_iff,
      ← iteratedIccIntegral_eq_setIntegral_closedCubePi hg, iteratedIccIntegral_zero]
  | _ + 1, g, hg => by
    rw [hasIteratedImproperIntegralIoc_succ_iff]
    obtain ⟨hc_int, htot_eq⟩ := closedCubePi_fubini_succ hg
    rw [htot_eq]
    refine ⟨_, fun t ht ↦ hasIteratedImproperIntegralIoc_of_continuousOn_closedCubePi
      (hg.comp (continuous_snoc t).continuousOn fun y hy ↦ ?_),
      hasImproperIntegralIoc_of_integrableOn_Icc hc_int⟩
    rw [mem_closedCubePi_iff] at hy ⊢
    exact fun r ↦ Fin.lastCases (by simpa using Set.Ioc_subset_Icc_self ht)
      (fun i ↦ by simpa using hy i) r

/-- Every continuous function `f` on the compact unit cube `unitClosedCube n = [0, 1]^n` has
permuted iterated improper integral on `unitHalfOpenCube n = (0, 1]^n` equal to the finite Lebesgue
integral `∫ x in unitClosedCube n, f x` for every coordinate order `σ`. -/
theorem hasIteratedImproperIntegralUnitCube_of_continuousOn_unitClosedCube
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n)) (σ : Equiv.Perm (Fin n)) :
    HasIteratedImproperIntegralUnitCube f σ ↑(∫ x in unitClosedCube n, f x) := by
  obtain ⟨hg_cont, hg_int⟩ := closedCubePi_pullback_permToLp hf σ
  rw [hasIteratedImproperIntegralUnitCube_def, ← hg_int]
  exact hasIteratedImproperIntegralIoc_of_continuousOn_closedCubePi hg_cont

/-- On the compact unit cube `unitClosedCube n = [0, 1]^n`, any two permuted iterated improper
integrals of a continuous function `f` on `(0, 1]^n` coincide. -/
theorem iteratedImproperIntegralUnitCube_eq_of_continuousOn_unitClosedCube
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (unitClosedCube n))
    {σ τ : Equiv.Perm (Fin n)} {s₁ s₂ : EReal}
    (hσ : HasIteratedImproperIntegralUnitCube f σ s₁)
    (hτ : HasIteratedImproperIntegralUnitCube f τ s₂) :
    s₁ = s₂ :=
  (hσ.unique (hasIteratedImproperIntegralUnitCube_of_continuousOn_unitClosedCube hf σ)).trans
    ((hasIteratedImproperIntegralUnitCube_of_continuousOn_unitClosedCube hf τ).unique hτ)

end Papers.arxiv_1111_1384

end
