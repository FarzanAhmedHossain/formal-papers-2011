/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v3,
https://arxiv.org/abs/1105.4374v3. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1105_4374.Defs

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Burbea's Sharp $H^2(\mathbf{U}^n)$ Polydisc Inequality

Formalizes Burbea's sharp $m$-fold $H^2(\mathbf{U}^n) \to L^1(\mu_{\mathbf{m-2}})$ isoperimetric
inequality and its complete equality characterization on the unit polydisc (Proposition 1.2) from
Marković's `arXiv:1105.4374v3`:

1. **Multi-index convolution fibers and stars-and-bars cardinality**:
   `multiIndexFiber` and `card_multiIndexFiber`, counting tuples
   $\alpha \in (\mathbb{N}^n)^m$ with $\sum_{j=1}^m \alpha_j = \gamma$ as
   $\prod_{i=1}^n \binom{\gamma_i + m - 1}{\gamma_i}$.
2. **Bergman monomial weight and rotational invariance**:
   `integral_norm_sq_monomial_burbea` identifying the $\mu_{\mathbf{m-2}}$ second
   moment of $z^\gamma$ with $(\# \text{fiber}(\gamma))^{-1}$, and
   `measurePreserving_mul_torusPoint_polydiscBergmanMeasure`.
3. **Sharp inequality and equality characterization**:
   `integrable_prod_norm_sq_burbea`,
   `burbea_polydisc_two_le`,
   `burbea_polydisc_two_le_norm`,
   `burbea_polydisc_two_eq_iff`,
   `burbea_polydisc_two_eq_norm_iff`, and
   `burbea_polydisc_two_eq_iff_pointwise`.

## Main declarations

* `multiIndexFiber`, `card_multiIndexFiber`.
* `integral_norm_sq_monomial_burbea`,
  `measurePreserving_mul_torusPoint_polydiscBergmanMeasure`.
* `integrable_prod_norm_sq_burbea`,
  `burbea_polydisc_two_le_norm`,
  `burbea_polydisc_two_le`.
* `burbea_polydisc_two_eq_norm_iff`,
  `burbea_polydisc_two_eq_iff`,
  `burbea_polydisc_two_eq_iff_pointwise`.

## Source correspondence

* `main.tex` (Proposition 1.2, lines 507–518).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 1: Multi-Index Convolution Fibers and Stars-and-Bars Cardinality -/

section MultiIndexFiber

/-- Finite fiber of multi-index tuples `α : Fin m → Fin n → ℕ` whose sum equals `γ : Fin n → ℕ`. -/
def multiIndexFiber {n : ℕ} (m : ℕ) (γ : Fin n → ℕ) : Finset (Fin m → Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Fintype.piFinset fun i : Fin n ↦ Finset.range (γ i + 1)).filter
    fun α ↦ ∑ j : Fin m, α j = γ

/-- Definitional expansion of `multiIndexFiber`. -/
theorem multiIndexFiber_def {n : ℕ} (m : ℕ) (γ : Fin n → ℕ) :
    multiIndexFiber m γ =
      (Fintype.piFinset fun _ : Fin m ↦
        Fintype.piFinset fun i : Fin n ↦ Finset.range (γ i + 1)).filter
        fun α ↦ ∑ j : Fin m, α j = γ :=
  rfl

@[simp, grind =]
theorem mem_multiIndexFiber {n m : ℕ} {γ : Fin n → ℕ} {α : Fin m → Fin n → ℕ} :
    α ∈ multiIndexFiber m γ ↔ ∑ j : Fin m, α j = γ := by
  rw [multiIndexFiber_def, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]; intro j; rw [Fintype.mem_piFinset]; intro i
  rw [Finset.mem_range, Nat.lt_succ_iff, ← h, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun c : Fin m ↦ α c i) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)

private def sigmaMultiIndexFiberEquiv (n m : ℕ) :
    (Σ γ : Fin n → ℕ, multiIndexFiber m γ) ≃ (Fin m → Fin n → ℕ) where
  toFun x := x.2.1
  invFun α := ⟨∑ j : Fin m, α j, ⟨α, mem_multiIndexFiber.mpr rfl⟩⟩
  left_inv := fun ⟨_, _, h⟩ ↦ Sigma.subtype_ext (mem_multiIndexFiber.mp h) rfl
  right_inv _ := rfl

private lemma card_piAntidiag_fin {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin m)) k).card = (k + (m - 1)).choose k := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map]
  have heq : ((Finset.univ : Finset (Fin m)).sym k).card = Fintype.card (Sym (Fin m) k) := by
    rw [← Finset.card_univ]; congr 1; ext x; simp
  rw [heq, Sym.card_sym_eq_choose, Fintype.card_fin, show m + k - 1 = k + (m - 1) by omega]

/-- Stars-and-bars cardinality of `multiIndexFiber m γ` for `1 ≤ m`:
`#(multiIndexFiber m γ) = ∏ i : Fin n, (γ i + (m - 1)).choose (γ i)`. -/
theorem card_multiIndexFiber {n m : ℕ} (hm : 1 ≤ m) (γ : Fin n → ℕ) :
    (multiIndexFiber m γ).card = ∏ i : Fin n, (γ i + (m - 1)).choose (γ i) := by
  let e : (Fin n → Fin m → ℕ) ≃ (Fin m → Fin n → ℕ) := Equiv.piComm _
  have hmap : multiIndexFiber m γ =
      (Fintype.piFinset fun i : Fin n ↦
        Finset.piAntidiag (Finset.univ : Finset (Fin m)) (γ i)).map e.toEmbedding := by
    ext α
    simp only [mem_multiIndexFiber, Finset.mem_map_equiv, Fintype.mem_piFinset,
      Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff, and_true, funext_iff, Finset.sum_apply]
    rfl
  rw [hmap, Finset.card_map, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ card_piAntidiag_fin hm (γ i)

private lemma card_multiIndexFiber_pos {n m : ℕ} (hm : 1 ≤ m) (γ : Fin n → ℕ) :
    0 < (multiIndexFiber m γ).card := by
  rw [card_multiIndexFiber hm]
  exact Finset.prod_pos fun i _ ↦ Nat.choose_pos (Nat.le_add_right (γ i) (m - 1))

end MultiIndexFiber

/-! ### Section 2: Bergman Monomial Weight and Torus Rotational Invariance -/

section BergmanWeightAndRotation

/-- For `2 ≤ m`, the second moment of the monomial `z ↦ ∏ i, z i ^ γ i` against
`polydiscBergmanMeasure (fun _ ↦ (m : ℝ) - 2)` equals
`(∏ i : Fin n, ((γ i + (m - 1)).choose (γ i) : ℝ))⁻¹`. -/
theorem integral_norm_sq_monomial_burbea {n m : ℕ} (hm : 2 ≤ m) (γ : Fin n → ℕ) :
    ∫ z : Fin n → ℂ, ‖∏ i : Fin n, z i ^ γ i‖ ^ 2
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      (∏ i : Fin n, ((γ i + (m - 1)).choose (γ i) : ℝ))⁻¹ := by
  let q : Fin n → ℝ := fun _ ↦ (m : ℝ) - 2
  have hq : ∀ i : Fin n, -1 < q i := fun _ ↦ by
    dsimp [q]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hnorm := PolydiscWeightedBergman.norm_monomial_rpow zero_lt_two q hq γ
  have hint := PolydiscWeightedBergman.norm_rpow_eq_integral zero_lt_two
    (PolydiscWeightedBergman.monomial 2 q hq γ)
  have hae : ∫ z : Fin n → ℂ, ‖PolydiscWeightedBergman.monomial 2 q hq γ z‖ ^ (2 : ℝ)
      ∂polydiscBergmanMeasure q =
      ∫ z : Fin n → ℂ, ‖∏ i : Fin n, z i ^ γ i‖ ^ 2 ∂polydiscBergmanMeasure q :=
    integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
      dsimp only
      rw [PolydiscWeightedBergman.monomial_apply_of_mem 2 q hq γ hz, Real.rpow_two])
  rw [← hae, ← hint, hnorm, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hg1 : Real.Gamma ((γ i : ℝ) * 2 / 2 + 1) = ((γ i).factorial : ℝ) := by
    rw [mul_div_cancel_right₀ _ two_ne_zero]
    exact_mod_cast Real.Gamma_nat_eq_factorial (γ i)
  have hg2 : Real.Gamma (q i + 2) = ((m - 1).factorial : ℝ) := by
    have hm_eq : q i + 2 = ((m - 1 : ℕ) : ℝ) + 1 := by
      dsimp [q]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hm_eq]
    exact_mod_cast Real.Gamma_nat_eq_factorial (m - 1)
  have hg3 : Real.Gamma ((γ i : ℝ) * 2 / 2 + q i + 2) = ((γ i + (m - 1)).factorial : ℝ) := by
    have hgm_eq : (γ i : ℝ) * 2 / 2 + q i + 2 = ((γ i + (m - 1) : ℕ) : ℝ) + 1 := by
      dsimp [q]
      rw [mul_div_cancel_right₀ _ two_ne_zero, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hgm_eq]
    exact_mod_cast Real.Gamma_nat_eq_factorial (γ i + (m - 1))
  rw [hg1, hg2, hg3]
  have hchoose : ((γ i + (m - 1)).factorial : ℝ) =
      ((γ i + (m - 1)).choose (γ i) : ℝ) * (((γ i).factorial : ℝ) * ((m - 1).factorial : ℝ)) := by
    have hnat := (Nat.add_choose_mul_factorial_mul_factorial (m - 1) (γ i)).symm
    rw [add_comm (m - 1) (γ i)] at hnat
    exact_mod_cast (by linarith [hnat] : (γ i + (m - 1)).factorial =
      (γ i + (m - 1)).choose (γ i) * ((γ i).factorial * (m - 1).factorial))
  have hfac_ne : (((γ i).factorial : ℝ) * ((m - 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hch_ne : (((γ i + (m - 1)).choose (γ i) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [hchoose]; field_simp [hfac_ne, hch_ne]

private def mulUnitComplexLIE {u : ℂ} (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := w * u
  invFun w := w * star u
  left_inv w := by dsimp only; rw [mul_assoc, Complex.star_def, Complex.mul_conj', hu]; simp
  right_inv w := by
    dsimp only; rw [mul_assoc, mul_comm (star u) u, Complex.star_def, Complex.mul_conj', hu]; simp
  map_add' x y := add_mul x y u
  map_smul' r x := by simp [Complex.real_smul, mul_assoc]
  norm_map' w := by change ‖w * u‖ = ‖w‖; rw [norm_mul, hu, mul_one]

private lemma measurePreserving_mul_unit_normWeightedDiskMeasure {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    MeasurePreserving (fun w : ℂ ↦ w * u)
      (normWeightedDiskMeasure r) (normWeightedDiskMeasure r) := by
  let L := mulUnitComplexLIE hu
  have hvol : MeasurePreserving (fun w : ℂ ↦ w * u) volume volume := L.measurePreserving
  have hmeas : Measurable (fun w : ℂ ↦ w * u) := L.continuous.measurable
  have hpre_ball : (fun w : ℂ ↦ w * u) ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w; simp [hu]
  have hdisk : MeasurePreserving (fun w : ℂ ↦ w * u)
      Complex.diskAreaMeasure Complex.diskAreaMeasure := by
    rw [Complex.diskAreaMeasure_def]
    refine MeasurePreserving.smul_measure ⟨hmeas, ?_⟩ _
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
    have hpre_inter : (fun w : ℂ ↦ w * u) ⁻¹' s ∩ Metric.ball (0 : ℂ) 1 =
        (fun w : ℂ ↦ w * u) ⁻¹' (s ∩ Metric.ball (0 : ℂ) 1) := by
      rw [Set.preimage_inter, hpre_ball]
    rw [hpre_inter]
    exact hvol.measure_preimage (hs.inter measurableSet_ball).nullMeasurableSet
  have hw_disk : MeasurePreserving (fun w : ℂ ↦ w * u)
      (Complex.weightedDiskAreaMeasure r) (Complex.weightedDiskAreaMeasure r) := by
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, Complex.weightedDiskAreaMeasure_def,
      withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
      ← lintegral_indicator (hmeas hs), ← lintegral_indicator hs,
      ← hdisk.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
        (s.indicator fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ r))]
    refine lintegral_congr fun w ↦ ?_
    change ((fun z ↦ z * u) ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ r)) w =
      s.indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ r)) (w * u)
    by_cases hw : w * u ∈ s
    · have hw' : w ∈ (fun z ↦ z * u) ⁻¹' s := hw
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw, norm_mul, hu, mul_one]
    · have hw' : w ∉ (fun z ↦ z * u) ⁻¹' s := hw
      rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]
  rw [normWeightedDiskMeasure_def]
  exact hw_disk.smul_measure _

/-- Coordinatewise torus rotation `z ↦ fun i ↦ z i * torusPoint θ i` preserves
`polydiscBergmanMeasure q` when `∀ i, -1 < q i`. -/
theorem measurePreserving_mul_torusPoint_polydiscBergmanMeasure {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i : Fin n, -1 < q i) (θ : Fin n → AddCircle (1 : ℝ)) :
    MeasurePreserving (fun z : Fin n → ℂ ↦ fun i ↦ z i * torusPoint θ i)
      (polydiscBergmanMeasure q) (polydiscBergmanMeasure q) := by
  have : ∀ i : Fin n, SigmaFinite (normWeightedDiskMeasure (q i)) := fun i ↦
    have : IsProbabilityMeasure (normWeightedDiskMeasure (q i)) :=
      ⟨normWeightedDiskMeasure_univ (hq i)⟩
    inferInstance
  rw [polydiscBergmanMeasure_def]
  exact MeasureTheory.measurePreserving_pi
    (fun i ↦ normWeightedDiskMeasure (q i))
    (fun i ↦ normWeightedDiskMeasure (q i))
    fun i ↦ measurePreserving_mul_unit_normWeightedDiskMeasure
      (mem_polydiscTorus_iff.mp (torusPoint_mem_polydiscTorus θ) i) (q i)

private def rotHomeomorph {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) :
    (Fin n → ℂ) ≃ₜ (Fin n → ℂ) where
  toFun z i := z i * torusPoint θ i
  invFun z i := z i * star (torusPoint θ i)
  left_inv z := funext fun i ↦
    (mulUnitComplexLIE (mem_polydiscTorus_iff.mp (torusPoint_mem_polydiscTorus θ) i)).left_inv (z i)
  right_inv z := funext fun i ↦
    (mulUnitComplexLIE (mem_polydiscTorus_iff.mp (torusPoint_mem_polydiscTorus θ) i)).right_inv
      (z i)
  continuous_toFun := continuous_pi fun i ↦ (continuous_apply i).mul continuous_const
  continuous_invFun := continuous_pi fun i ↦ (continuous_apply i).mul continuous_const

end BergmanWeightAndRotation

/-! ### Section 3: Cauchy Product Series and Bergman–Parseval Identity -/

section SeriesAndParseval

private lemma measurable_polydiscHardy {p : ℝ} {n : ℕ} (f : PolydiscHardy p n) :
    Measurable (f : (Fin n → ℂ) → ℂ) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : MeasurableSet (unitPolydisc n ∩ f ⁻¹' V) :=
    (f.continuousOn.isOpen_inter_preimage (isOpen_unitPolydisc n) hV).measurableSet
  by_cases h0 : (0 : ℂ) ∈ V
  · have heq : f ⁻¹' V = (unitPolydisc n)ᶜ ∪ (unitPolydisc n ∩ f ⁻¹' V) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      by_cases hz : z ∈ unitPolydisc n
      · simp [hz]
      · simp [hz, f.eq_zero_of_notMem hz, h0]
    rw [heq]
    exact (isOpen_unitPolydisc n).measurableSet.compl.union h1
  · have heq : f ⁻¹' V = unitPolydisc n ∩ f ⁻¹' V := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun hzV ↦ ⟨by by_contra hz; exact h0 (f.eq_zero_of_notMem hz ▸ hzV), hzV⟩, And.right⟩
    rwa [heq]

private lemma hasSum_fintype_prod_nonneg {ι : Type*} :
    ∀ {m : ℕ} (u : Fin m → ι → ℝ) (S : Fin m → ℝ),
      (∀ j x, 0 ≤ u j x) → (∀ j, HasSum (u j) (S j)) →
      HasSum (fun α : Fin m → ι ↦ ∏ j : Fin m, u j (α j)) (∏ j : Fin m, S j) := by
  intro m; induction m with
  | zero =>
    intro u S _ _
    have hS : (∏ j : Fin 0, S j) = ∑ _ : Fin 0 → ι, (1 : ℝ) := by simp
    have hu0 : (fun α : Fin 0 → ι ↦ ∏ j : Fin 0, u j (α j)) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ Finset.prod_empty
    rw [hS, hu0]; exact hasSum_fintype (fun _ : Fin 0 → ι ↦ (1 : ℝ))
  | succ m ih =>
    intro u S hu_nn hu
    have ih' := ih (fun j : Fin m ↦ u j.succ) (fun j : Fin m ↦ S j.succ)
      (fun j x ↦ hu_nn j.succ x) (fun j ↦ hu j.succ)
    have hprod_sum : Summable (fun p : ι × (Fin m → ι) ↦ u 0 p.1 * ∏ j : Fin m, u j.succ (p.2 j)) :=
      summable_mul_of_summable_norm
        ((hu 0).summable.congr fun x ↦ (Real.norm_of_nonneg (hu_nn 0 x)).symm)
        (ih'.summable.congr fun α ↦
          (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hu_nn j.succ (α j))).symm)
    have hmul := (hu 0).mul ih' hprod_sum
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)
    rw [Fin.prod_univ_succ]
    refine (e.hasSum_iff (f := fun α : Fin (m + 1) → ι ↦ ∏ j : Fin (m + 1), u j (α j))).mp
      (hmul.congr_fun fun p ↦ ?_)
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

private lemma summable_fintype_prod_norm {ι : Type*} {m : ℕ} (u : Fin m → ι → ℂ)
    (hu_abs : ∀ j, Summable fun x ↦ ‖u j x‖) :
    Summable fun α : Fin m → ι ↦ ∏ j : Fin m, ‖u j (α j)‖ :=
  (hasSum_fintype_prod_nonneg (fun j x ↦ ‖u j x‖) (fun j ↦ ∑' x, ‖u j x‖)
    (fun _ _ ↦ norm_nonneg _) fun j ↦ (hu_abs j).hasSum).summable

private lemma hasSum_fintype_prod_complex_aux {ι : Type*} :
    ∀ {m : ℕ} (u : Fin m → ι → ℂ) (S : Fin m → ℂ),
      (∀ j, Summable fun x ↦ ‖u j x‖) → (∀ j, HasSum (u j) (S j)) →
      HasSum (fun α : Fin m → ι ↦ ∏ j : Fin m, u j (α j)) (∏ j : Fin m, S j) := by
  intro m; induction m with
  | zero =>
    intro u S _ _
    have hS : (∏ j : Fin 0, S j) = ∑ _ : Fin 0 → ι, (1 : ℂ) := by simp
    have hu0 : (fun α : Fin 0 → ι ↦ ∏ j : Fin 0, u j (α j)) = fun _ ↦ (1 : ℂ) :=
      funext fun _ ↦ Finset.prod_empty
    rw [hS, hu0]; exact hasSum_fintype (fun _ : Fin 0 → ι ↦ (1 : ℂ))
  | succ m ih =>
    intro u S hu_abs hu
    have ih_sum := ih (fun j : Fin m ↦ u j.succ) (fun j : Fin m ↦ S j.succ)
      (fun j ↦ hu_abs j.succ) (fun j ↦ hu j.succ)
    have ih_abs : Summable fun α : Fin m → ι ↦ ‖∏ j : Fin m, u j.succ (α j)‖ :=
      (summable_fintype_prod_norm (fun j : Fin m ↦ u j.succ) fun j ↦ hu_abs j.succ).congr
        fun α ↦ (norm_prod Finset.univ fun j ↦ u j.succ (α j)).symm
    have hprod_sum : Summable (fun p : ι × (Fin m → ι) ↦
        u 0 p.1 * ∏ j : Fin m, u j.succ (p.2 j)) :=
      summable_mul_of_summable_norm (hu_abs 0) ih_abs
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)
    rw [Fin.prod_univ_succ]
    refine (e.hasSum_iff (f := fun α : Fin (m + 1) → ι ↦ ∏ j : Fin (m + 1), u j (α j))).mp
      (((hu 0).mul ih_sum hprod_sum).congr_fun fun p ↦ ?_)
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

private lemma hasSum_fintype_prod_complex {ι : Type*} {m : ℕ} (u : Fin m → ι → ℂ)
    (S : Fin m → ℂ) (hu_abs : ∀ j, Summable fun x ↦ ‖u j x‖)
    (hu : ∀ j, HasSum (u j) (S j)) :
    (Summable fun α : Fin m → ι ↦ ∏ j : Fin m, ‖u j (α j)‖) ∧
      HasSum (fun α : Fin m → ι ↦ ∏ j : Fin m, u j (α j)) (∏ j : Fin m, S j) :=
  ⟨summable_fintype_prod_norm u hu_abs, hasSum_fintype_prod_complex_aux u S hu_abs hu⟩

private lemma hasSum_fiberwise_multiIndex {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T3Space E] [ContinuousAdd E] {n m : ℕ} {F : (Fin m → Fin n → ℕ) → E} {S : E}
    (hF : HasSum F S) :
    HasSum (fun γ : Fin n → ℕ ↦ ∑ α ∈ multiIndexFiber m γ, F α) S := by
  have hσ : HasSum (fun x : Σ γ : Fin n → ℕ, multiIndexFiber m γ ↦ F x.2.1) S :=
    (sigmaMultiIndexFiberEquiv n m).hasSum_iff.mpr hF
  refine hσ.sigma fun γ ↦ ?_
  simpa only [Finset.sum_coe_sort] using
    hasSum_fintype (fun x : multiIndexFiber m γ ↦ F x.1)

private lemma summable_taylorCoeff_two_mul_rpow {n : ℕ} (f : PolydiscHardy 2 n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun β : Fin n → ℕ ↦
      ‖PolydiscHardy.taylorCoeffCLM 2 n β f‖ * r ^ ∑ i : Fin n, β i := by
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ unitPolydisc n :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun j ↦
      (by simpa [Metric.mem_closedBall] using hz j trivial : ‖z j‖ ≤ ρ).trans_lt hρ1
  set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ n) ^ (2 : ℝ)⁻¹ * ‖f‖
  have hcauchy := fun β : Fin n → ℕ ↦
    Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n)
      f.differentiableOn (c := (0 : Fin n → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hsub
      (fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le f hρ0.le hρ1 fun j ↦ by
        simpa [Metric.mem_sphere] using (hζ j trivial).le) β
  have hgeom : Summable fun β : Fin n → ℕ ↦ M * ∏ j : Fin n, (r / ρ) ^ β j := by
    refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ ?_).summable.mul_left M
    rw [Real.norm_of_nonneg (div_nonneg hr0 hρ0.le), div_lt_one hρ0]; dsimp [ρ]; linarith
  refine hgeom.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) fun β ↦ ?_
  calc ‖PolydiscHardy.taylorCoeffCLM 2 n β f‖ * r ^ ∑ j : Fin n, β j
      ≤ (M * ∏ j : Fin n, ρ⁻¹ ^ β j) * r ^ ∑ j : Fin n, β j :=
        mul_le_mul_of_nonneg_right
          (by simpa [PolydiscHardy.taylorCoeffCLM_apply, one_div] using hcauchy β)
          (pow_nonneg hr0 _)
    _ = M * ∏ j : Fin n, (r / ρ) ^ β j := by
        rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_pow, mul_comm]

private lemma exists_radius_lt_one_of_mem_unitPolydisc {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ i : Fin n, ‖z i‖ ≤ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let R : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
    exact ⟨R, (norm_nonneg (z ⟨0, hn⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hn⟩)),
      (Finset.sup'_lt_iff hne).mpr fun i _ ↦ mem_unitPolydisc_iff.mp hz i,
      fun i ↦ Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i)⟩

private lemma summable_taylorCoeff_two_mul_prod_pow {n : ℕ} (f : PolydiscHardy 2 n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    Summable fun β : Fin n → ℕ ↦
      ‖(∏ i : Fin n, z i ^ β i) * PolydiscHardy.taylorCoeffCLM 2 n β f‖ := by
  obtain ⟨R, hR0, hR1, hzR⟩ := exists_radius_lt_one_of_mem_unitPolydisc hz
  refine (summable_taylorCoeff_two_mul_rpow f hR0 hR1).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun β ↦ ?_
  rw [norm_mul, mul_comm, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_)
    (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hzR i) _

private lemma hasSum_prod_apply_fiberwise {n m : ℕ} (f : Fin m → PolydiscHardy 2 n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    let d : (Fin n → ℕ) → ℂ := fun γ ↦
      ∑ α ∈ multiIndexFiber m γ, ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)
    (Summable fun γ : Fin n → ℕ ↦ ‖(∏ i : Fin n, z i ^ γ i) * d γ‖) ∧
      HasSum (fun γ : Fin n → ℕ ↦ (∏ i : Fin n, z i ^ γ i) * d γ)
        (∏ j : Fin m, f j z) := by
  intro d
  obtain ⟨habs, hprod⟩ := hasSum_fintype_prod_complex
    (fun j (β : Fin n → ℕ) ↦ (∏ i : Fin n, z i ^ β i) * PolydiscHardy.taylorCoeffCLM 2 n β (f j))
    (fun j ↦ f j z)
    (fun j ↦ summable_taylorCoeff_two_mul_prod_pow (f j) hz)
    (fun j ↦ hasSum_taylorCoeffCLM_mul_pow (f j) hz)
  have hterm_eq : ∀ {γ : Fin n → ℕ} {α : Fin m → Fin n → ℕ}, α ∈ multiIndexFiber m γ →
      (∏ j : Fin m, (∏ i : Fin n, z i ^ α j i) * PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)) =
        (∏ i : Fin n, z i ^ γ i) *
          ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j) := by
    intro γ α hα
    rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_apply, mem_multiIndexFiber.mp hα]
  have hfib_sum : HasSum (fun γ : Fin n → ℕ ↦ (∏ i : Fin n, z i ^ γ i) * d γ)
      (∏ j : Fin m, f j z) := by
    refine (hasSum_fiberwise_multiIndex hprod).congr_fun fun γ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α hα ↦ (hterm_eq hα).symm
  have hfib_abs : Summable (fun γ : Fin n → ℕ ↦ ‖(∏ i : Fin n, z i ^ γ i) * d γ‖) := by
    refine (hasSum_fiberwise_multiIndex habs.hasSum).summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun γ ↦ ?_
    calc ‖(∏ i : Fin n, z i ^ γ i) * d γ‖
        = ‖∑ α ∈ multiIndexFiber m γ, (∏ i : Fin n, z i ^ γ i) *
            ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ α ∈ multiIndexFiber m γ, ‖(∏ i : Fin n, z i ^ γ i) *
            ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ := norm_sum_le _ _
      _ = ∑ α ∈ multiIndexFiber m γ,
            ∏ j : Fin m, ‖(∏ i : Fin n, z i ^ α j i) *
              PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ :=
          Finset.sum_congr rfl fun α hα ↦ by rw [← hterm_eq hα, norm_prod]
  exact ⟨hfib_abs, hfib_sum⟩

private lemma hasSum_torusIntegral_prod_norm_sq {n m : ℕ} (f : Fin m → PolydiscHardy 2 n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum
      (fun γ : Fin n → ℕ ↦
        ‖∑ α ∈ multiIndexFiber m γ,
            ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ ^ 2 *
          ‖∏ i : Fin n, z i ^ γ i‖ ^ 2)
      (∫ θ : Fin n → AddCircle (1 : ℝ),
        (∏ j : Fin m, ‖f j (fun i ↦ z i * torusPoint θ i)‖ ^ 2) ∂polydiscTorusMeasure n) := by
  let d : (Fin n → ℕ) → ℂ := fun γ ↦
    ∑ α ∈ multiIndexFiber m γ, ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)
  obtain ⟨habs, _⟩ := hasSum_prod_apply_fiberwise f hz
  have hsumm_K : Summable fun γ : Fin n → ℕ ↦
      ((∏ i : Fin n, z i ^ γ i) * d γ) • PolydiscHardy.monomial 2 n γ :=
    habs.of_norm_bounded fun γ ↦ by rw [norm_smul, PolydiscHardy.norm_monomial, mul_one]
  let K : PolydiscHardy 2 n :=
    ∑' γ : Fin n → ℕ, ((∏ i : Fin n, z i ^ γ i) * d γ) • PolydiscHardy.monomial 2 n γ
  have hK_eval : ∀ w ∈ unitPolydisc n, K w = ∏ j : Fin m, f j (fun i ↦ z i * w i) := by
    intro w hw
    have hev := (hsumm_K.hasSum.map (PolydiscHardy.evalCLM 2 n w)
      (PolydiscHardy.evalCLM 2 n w).continuous).tsum_eq
    simp only [Function.comp_apply, PolydiscHardy.evalCLM_apply] at hev
    change _ = K w at hev; rw [← hev]
    have hzw : (fun i : Fin n ↦ z i * w i) ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [norm_mul]
      nlinarith [norm_nonneg (z i), norm_nonneg (w i),
        mem_unitPolydisc_iff.mp hz i, mem_unitPolydisc_iff.mp hw i]
    refine ((hasSum_prod_apply_fiberwise f hzw).2.congr_fun fun γ ↦ ?_).tsum_eq
    simp only [PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem _ hw]
    change ((∏ i, z i ^ γ i) * d γ) * (∏ i, w i ^ γ i) = (∏ i, (z i * w i) ^ γ i) * d γ
    rw [mul_right_comm, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (mul_pow (z i) (w i) (γ i)).symm
  have hK_coeff : ∀ γ : Fin n → ℕ,
      PolydiscHardy.taylorCoeffCLM 2 n γ K = (∏ i : Fin n, z i ^ γ i) * d γ := fun γ ↦ by
    have hc := (hsumm_K.hasSum.map (PolydiscHardy.taylorCoeffCLM 2 n γ)
      (PolydiscHardy.taylorCoeffCLM 2 n γ).continuous).tsum_eq
    simp only [Function.comp_apply, map_smul, smul_eq_mul, PolydiscHardy.taylorCoeffCLM_monomial,
      mul_ite, mul_one, mul_zero, @eq_comm _ γ] at hc
    change _ = PolydiscHardy.taylorCoeffCLM 2 n γ K at hc; rw [← hc, tsum_ite_eq]
  have hK_bdy : ∀ θ : Fin n → AddCircle (1 : ℝ),
      radialBoundaryValue K θ = ∏ j : Fin m, f j (fun i ↦ z i * torusPoint θ i) := fun θ ↦ by
    refine HasRadialLimit.radialBoundaryValue_eq ?_
    have hzθ : (fun i : Fin n ↦ z i * torusPoint θ i) ∈ unitPolydisc n :=
      mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [norm_mul, mem_polydiscTorus_iff.mp (torusPoint_mem_polydiscTorus θ) i, mul_one]
        exact mem_unitPolydisc_iff.mp hz i
    have hcont : ContinuousAt
        (fun r : ℝ ↦ ∏ j : Fin m, f j (fun i ↦ (r : ℂ) * (z i * torusPoint θ i))) 1 := by
      have hmap : Continuous (fun r : ℝ ↦ fun i : Fin n ↦ (r : ℂ) * (z i * torusPoint θ i)) :=
        continuous_pi fun i ↦ Complex.continuous_ofReal.mul continuous_const
      have hmap1 : (fun i : Fin n ↦ ((1 : ℝ) : ℂ) * (z i * torusPoint θ i)) =
          fun i ↦ z i * torusPoint θ i := by simp
      have hprod_cont : ContinuousOn (fun u : Fin n → ℂ ↦ ∏ j : Fin m, f j u) (unitPolydisc n) :=
        continuousOn_finsetProd Finset.univ fun j _ ↦ (f j).continuousOn
      exact (hprod_cont.continuousAt ((isOpen_unitPolydisc n).mem_nhds hzθ)).comp_of_eq
        hmap.continuousAt hmap1
    have hlim : Tendsto
        (fun r : ℝ ↦ ∏ j : Fin m, f j (fun i ↦ (r : ℂ) * (z i * torusPoint θ i)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∏ j : Fin m, f j (fun i ↦ z i * torusPoint θ i))) := by
      simpa [Complex.ofReal_one, one_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [hK_eval _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
    refine Finset.prod_congr rfl fun j _ ↦ congrArg (f j) (funext fun i ↦ ?_)
    rw [polydiscRadialPoint_apply, torusPoint_apply, PolydiscHardyCore.circleChar_def]; ring
  have hK_norm : ‖K‖ ^ 2 =
      ∫ θ : Fin n → AddCircle (1 : ℝ),
        (∏ j : Fin m, ‖f j (fun i ↦ z i * torusPoint θ i)‖ ^ 2) ∂polydiscTorusMeasure n := by
    have hb := integral_norm_radialBoundaryValue_rpow_eq_norm_rpow K
    rw [Real.rpow_two] at hb; rw [← hb]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [Real.rpow_two, hK_bdy θ, norm_prod, Finset.prod_pow]
  rw [← hK_norm]
  refine (hasSum_norm_sq_taylorCoeffCLM K).congr_fun fun γ ↦ ?_
  rw [hK_coeff γ, norm_mul, mul_pow, mul_comm]

private lemma lintegral_prod_norm_sq_burbea_eq_tsum {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    ∫⁻ z : Fin n → ℂ, ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ 2)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∑' γ : Fin n → ℕ, ENNReal.ofReal
        (‖∑ α ∈ multiIndexFiber m γ,
            ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ ^ 2 *
          ((multiIndexFiber m γ).card : ℝ)⁻¹) := by
  let q : Fin n → ℝ := fun _ ↦ (m : ℝ) - 2
  have hq : ∀ i : Fin n, -1 < q i := fun _ ↦ by
    dsimp [q]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  let μ := polydiscBergmanMeasure q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_polydiscBergmanMeasure hq
  let F : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ 2)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (continuous_norm.measurable.comp (measurable_polydiscHardy (f j))).pow_const 2)
  have hrot_cont : Continuous (fun p : (Fin n → ℂ) × (Fin n → AddCircle (1 : ℝ)) ↦
      fun i : Fin n ↦ p.1 i * torusPoint p.2 i) :=
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp ((continuous_torusPoint n).comp continuous_snd))
  have hjoint_meas : Measurable (Function.uncurry fun (z : Fin n → ℂ)
      (θ : Fin n → AddCircle (1 : ℝ)) ↦ F (fun i ↦ z i * torusPoint θ i)) :=
    hF_meas.comp hrot_cont.measurable
  have hswap : ∫⁻ z, F z ∂μ =
      ∫⁻ z, (∫⁻ θ, F (fun i ↦ z i * torusPoint θ i) ∂polydiscTorusMeasure n) ∂μ := by
    have hconst : ∫⁻ z, F z ∂μ =
        ∫⁻ _ : Fin n → AddCircle (1 : ℝ), (∫⁻ z, F z ∂μ) ∂polydiscTorusMeasure n := by
      rw [lintegral_const, measure_univ, mul_one]
    have hrot_eq : ∀ θ : Fin n → AddCircle (1 : ℝ),
        (∫⁻ z, F z ∂μ) = ∫⁻ z, F (fun i ↦ z i * torusPoint θ i) ∂μ := fun θ ↦
      ((measurePreserving_mul_torusPoint_polydiscBergmanMeasure hq θ).lintegral_comp_emb
        (rotHomeomorph θ).measurableEmbedding F).symm
    rw [hconst]
    have hcongr_θ : (∫⁻ θ : Fin n → AddCircle (1 : ℝ), (∫⁻ z, F z ∂μ) ∂polydiscTorusMeasure n) =
        ∫⁻ θ : Fin n → AddCircle (1 : ℝ),
          (∫⁻ z, F (fun i ↦ z i * torusPoint θ i) ∂μ) ∂polydiscTorusMeasure n :=
      lintegral_congr hrot_eq
    rw [hcongr_θ]
    exact (lintegral_lintegral_swap hjoint_meas.aemeasurable).symm
  rw [hswap]
  let d : (Fin n → ℕ) → ℂ := fun γ ↦
    ∑ α ∈ multiIndexFiber m γ, ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)
  have hae_inner : ∀ᵐ z ∂μ,
      (∫⁻ θ, F (fun i ↦ z i * torusPoint θ i) ∂polydiscTorusMeasure n) =
        ∑' γ : Fin n → ℕ, ENNReal.ofReal (‖d γ‖ ^ 2 * ‖∏ i : Fin n, z i ^ γ i‖ ^ 2) := by
    filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq] with z hz
    have hmap_θ : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        fun i : Fin n ↦ z i * torusPoint θ i) :=
      continuous_pi fun i ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_torusPoint n))
    have hmem_θ : ∀ θ : Fin n → AddCircle (1 : ℝ),
        (fun i : Fin n ↦ z i * torusPoint θ i) ∈ unitPolydisc n := fun θ ↦
      mem_unitPolydisc_iff.mpr fun i ↦ by
        rw [norm_mul, mem_polydiscTorus_iff.mp (torusPoint_mem_polydiscTorus θ) i, mul_one]
        exact mem_unitPolydisc_iff.mp hz i
    have hcont_θ : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ∏ j : Fin m, ‖f j (fun i ↦ z i * torusPoint θ i)‖ ^ 2) :=
      continuous_finsetProd Finset.univ fun j _ ↦
        (((f j).continuousOn.comp_continuous hmap_θ hmem_θ).norm).pow 2
    have hint_θ : (∫⁻ θ, F (fun i ↦ z i * torusPoint θ i) ∂polydiscTorusMeasure n) =
        ENNReal.ofReal (∫ θ, (∏ j : Fin m, ‖f j (fun i ↦ z i * torusPoint θ i)‖ ^ 2)
          ∂polydiscTorusMeasure n) :=
      (ofReal_integral_eq_lintegral_ofReal
        (hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have hts := hasSum_torusIntegral_prod_norm_sq f hz
    rw [hint_θ, ← hts.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun γ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hts.summable]
  rw [lintegral_congr_ae hae_inner]
  have hmeas_term : ∀ γ : Fin n → ℕ,
      AEMeasurable (fun z : Fin n → ℂ ↦
        ENNReal.ofReal (‖d γ‖ ^ 2 * ‖∏ i : Fin n, z i ^ γ i‖ ^ 2)) μ := fun γ ↦
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (((continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).pow (γ i)).norm).pow 2))).measurable.aemeasurable
  rw [lintegral_tsum hmeas_term]
  refine tsum_congr fun γ ↦ ?_
  have hint_mon : Integrable (fun z : Fin n → ℂ ↦ ‖∏ i : Fin n, z i ^ γ i‖ ^ 2) μ := by
    refine Integrable.of_bound
      (((continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).pow (γ i)).norm.pow 2).aestronglyMeasurable) 1 ?_
    filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_prod]
    exact pow_le_one₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (mem_unitPolydisc_iff.mp hz i).le)
  have hterm_lint :
      (∫⁻ z, ENNReal.ofReal (‖d γ‖ ^ 2 * ‖∏ i : Fin n, z i ^ γ i‖ ^ 2) ∂μ) =
        ENNReal.ofReal (‖d γ‖ ^ 2 * ∫ z, ‖∏ i : Fin n, z i ^ γ i‖ ^ 2 ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_mon.const_mul (‖d γ‖ ^ 2))
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      integral_const_mul]
  rw [hterm_lint]
  congr 1
  rw [integral_norm_sq_monomial_burbea hm γ, card_multiIndexFiber (by omega) γ, Nat.cast_prod]

end SeriesAndParseval

/-! ### Section 4: Complex Lagrange Identity and Algebraic Fiber Rigidity -/

section LagrangeAndRigidity

private lemma finset_lagrange_complex {ι : Type*} (F : Finset ι) (v : ι → ℂ) :
    2 * ((F.card : ℝ) * ∑ x ∈ F, ‖v x‖ ^ 2 - ‖∑ x ∈ F, v x‖ ^ 2) =
      ∑ x ∈ F, ∑ y ∈ F, ‖v x - v y‖ ^ 2 := by
  have hnorm_sub : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
    intro a b
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm_sum : ‖∑ x ∈ F, v x‖ ^ 2 = ∑ x ∈ F, ∑ y ∈ F, (v x * star (v y)).re := by
    have hsq : ‖∑ x ∈ F, v x‖ ^ 2 = ((∑ x ∈ F, v x) * (starRingEnd ℂ) (∑ y ∈ F, v y)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsq, map_sum, Finset.sum_mul, ← Complex.reCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    rfl
  simp_rw [hnorm_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : (∑ x ∈ F, ∑ _y ∈ F, ‖v x‖ ^ 2) = (F.card : ℝ) * ∑ x ∈ F, ‖v x‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hs2 : (∑ _x ∈ F, ∑ y ∈ F, ‖v y‖ ^ 2) = (F.card : ℝ) * ∑ y ∈ F, ‖v y‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hs1, hs2, ← hnorm_sum]
  ring

private lemma norm_sum_sq_mul_inv_card_le {ι : Type*} {F : Finset ι} (hF : 0 < F.card)
    (v : ι → ℂ) :
    ‖∑ x ∈ F, v x‖ ^ 2 * ((F.card : ℝ))⁻¹ ≤ ∑ x ∈ F, ‖v x‖ ^ 2 := by
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm _ (F.card : ℝ)]
  have hnn : 0 ≤ ∑ x ∈ F, ∑ y ∈ F, ‖v x - v y‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [finset_lagrange_complex F v]

private lemma norm_sum_sq_mul_inv_card_eq_iff {ι : Type*} {F : Finset ι} (hF : 0 < F.card)
    (v : ι → ℂ) :
    ‖∑ x ∈ F, v x‖ ^ 2 * ((F.card : ℝ))⁻¹ = ∑ x ∈ F, ‖v x‖ ^ 2 ↔
      ∀ x ∈ F, ∀ y ∈ F, v x = v y := by
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF
  have hiff1 : ‖∑ x ∈ F, v x‖ ^ 2 * ((F.card : ℝ))⁻¹ = ∑ x ∈ F, ‖v x‖ ^ 2 ↔
      (F.card : ℝ) * ∑ x ∈ F, ‖v x‖ ^ 2 - ‖∑ x ∈ F, v x‖ ^ 2 = 0 := by
    rw [← div_eq_mul_inv, div_eq_iff hpos.ne', mul_comm _ (F.card : ℝ)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff1]
  have hlag := finset_lagrange_complex F v
  have hiff2 : (F.card : ℝ) * ∑ x ∈ F, ‖v x‖ ^ 2 - ‖∑ x ∈ F, v x‖ ^ 2 = 0 ↔
      ∑ x ∈ F, ∑ y ∈ F, ‖v x - v y‖ ^ 2 = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff2, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

private lemma update_zero_mem_multiIndexFiber {n m : ℕ} (j : Fin m) (δ : Fin n → ℕ) :
    Function.update (0 : Fin m → Fin n → ℕ) j δ ∈ multiIndexFiber m δ := by
  classical
  rw [mem_multiIndexFiber]
  exact (Fintype.sum_eq_single j fun k hk ↦ by simp [Function.update_of_ne hk]).trans (by simp)

private lemma prod_update_zero_eq {m n : ℕ} (c : Fin m → (Fin n → ℕ) → ℂ)
    (j : Fin m) (δ : Fin n → ℕ) :
    (∏ k : Fin m, c k (Function.update (0 : Fin m → Fin n → ℕ) j δ k)) * c j 0 =
      c j δ * ∏ k : Fin m, c k 0 := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ c k 0) (Finset.mem_univ j),
    Function.update_self]
  have hcongr : ∏ k ∈ Finset.univ.erase j, c k (Function.update (0 : Fin m → Fin n → ℕ) j δ k) =
      ∏ k ∈ Finset.univ.erase j, c k 0 :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
  rw [hcongr]
  ring

private lemma exists_szegoKernel_of_fiber_const {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) (hf_ne : ∀ j : Fin m, f j ≠ 0)
    (hconst : ∀ γ : Fin n → ℕ, ∀ α ∈ multiIndexFiber m γ, ∀ α' ∈ multiIndexFiber m γ,
      (∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)) =
        ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α' j) (f j)) :
    ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (C : Fin m → ℂ),
      (∀ j : Fin m, C j ≠ 0) ∧ ∀ j : Fin m, f j = C j • polydiscSzegoKernelVec n hζ := by
  classical
  let c : Fin m → (Fin n → ℕ) → ℂ := fun j δ ↦ PolydiscHardy.taylorCoeffCLM 2 n δ (f j)
  have hex_nz : ∀ j : Fin m, ∃ β : Fin n → ℕ, c j β ≠ 0 := fun j ↦ by
    by_contra! hall
    refine hf_ne j (PolydiscHardy.ext_of_taylorCoeffCLM_eq fun β ↦ ?_)
    rw [map_zero]; exact hall β
  choose β hβ using hex_nz
  have hprod_β : (∏ j : Fin m, c j (β j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hβ j
  let γ₀ : Fin n → ℕ := ∑ j : Fin m, β j
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_two hm
  have hm1 : 1 < m := lt_of_lt_of_le one_lt_two hm
  have hc0_ne : ∀ j₀ : Fin m, c j₀ 0 ≠ 0 := fun j₀ ↦ by
    let j₁ : Fin m := if j₀.1 = 0 then ⟨1, hm1⟩ else ⟨0, hm0⟩
    have hj₁_ne : j₀ ≠ j₁ := by
      dsimp [j₁]; split_ifs with h0
      · intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
      · intro h; exact h0 (congrArg Fin.val h)
    let α' : Fin m → Fin n → ℕ := Function.update 0 j₁ γ₀
    have hpeq := hconst γ₀ β (mem_multiIndexFiber.mpr rfl) α'
      (update_zero_mem_multiIndexFiber j₁ γ₀)
    rw [hpeq] at hprod_β; intro hzero; apply hprod_β
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    change c j₀ (α' j₀) = 0
    have hα'₀ : α' j₀ = 0 := by simp [α', Function.update_of_ne hj₁_ne]
    rw [hα'₀]; exact hzero
  let P₀ : ℂ := ∏ k : Fin m, c k 0
  have hP₀_ne : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc0_ne k
  let b : Fin m → (Fin n → ℕ) → ℂ := fun j δ ↦ c j δ / c j 0
  have hprod_single : ∀ (j : Fin m) (δ : Fin n → ℕ),
      (∏ k : Fin m, c k (Function.update (0 : Fin m → Fin n → ℕ) j δ k)) = b j δ * P₀ := by
    intro j δ; have hp := prod_update_zero_eq c j δ; dsimp [b, P₀]
    exact mul_right_cancel₀ (hc0_ne j) (by rw [hp]; field_simp [hc0_ne j])
  let j₀ : Fin m := ⟨0, hm0⟩
  let j₁ : Fin m := ⟨1, hm1⟩
  have hj₀₁ : j₀ ≠ j₁ := by intro h; have hval := congrArg Fin.val h; dsimp [j₀, j₁] at hval; omega
  let B : (Fin n → ℕ) → ℂ := b j₀
  have hb_eq_B : ∀ (j : Fin m) (δ : Fin n → ℕ), b j δ = B δ := fun j δ ↦ by
    have heq := hconst δ _ (update_zero_mem_multiIndexFiber j δ) _
      (update_zero_mem_multiIndexFiber j₀ δ)
    rw [hprod_single j δ, hprod_single j₀ δ] at heq
    exact mul_right_cancel₀ hP₀_ne heq
  have hB_zero : B 0 = 1 := div_self (hc0_ne j₀)
  have hB_add : ∀ δ₁ δ₂ : Fin n → ℕ, B (δ₁ + δ₂) = B δ₁ * B δ₂ := fun δ₁ δ₂ ↦ by
    let α₂ : Fin m → Fin n → ℕ :=
      Function.update (Function.update (0 : Fin m → Fin n → ℕ) j₀ δ₁) j₁ δ₂
    have hα₂_j₀ : α₂ j₀ = δ₁ := by simp [α₂, Function.update_of_ne hj₀₁]
    have hα₂_j₁ : α₂ j₁ = δ₂ := by simp [α₂]
    have hα₂_other : ∀ k : Fin m, k ≠ j₀ → k ≠ j₁ → α₂ k = 0 := fun k hk0 hk1 ↦ by
      simp [α₂, Function.update_of_ne hk0, Function.update_of_ne hk1]
    have hα₂_mem : α₂ ∈ multiIndexFiber m (δ₁ + δ₂) := by
      rw [mem_multiIndexFiber, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj₀₁.symm, Finset.mem_univ j₁⟩),
        hα₂_j₀, hα₂_j₁]
      have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase j₁, α₂ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hα₂_other k
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
      rw [hrest, add_zero]
    have hprod_α₂ : (∏ k : Fin m, c k (α₂ k)) = B δ₁ * B δ₂ * P₀ := by
      have hp1 : (∏ k : Fin m, c k (α₂ k)) * (c j₀ 0 * c j₁ 0) =
          c j₀ δ₁ * c j₁ δ₂ * P₀ := by
        dsimp [P₀]
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ c k (α₂ k)) (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ.erase j₀) (fun k ↦ c k (α₂ k))
            (Finset.mem_erase.mpr ⟨hj₀₁.symm, Finset.mem_univ j₁⟩),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ c k 0) (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ.erase j₀) (fun k ↦ c k 0)
            (Finset.mem_erase.mpr ⟨hj₀₁.symm, Finset.mem_univ j₁⟩),
          hα₂_j₀, hα₂_j₁]
        have hrest : ∏ k ∈ (Finset.univ.erase j₀).erase j₁, c k (α₂ k) =
            ∏ k ∈ (Finset.univ.erase j₀).erase j₁, c k 0 :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [hα₂_other k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              (Finset.mem_erase.mp hk).1]
        rw [hrest]; ring
      have hc01_ne : c j₀ 0 * c j₁ 0 ≠ 0 := mul_ne_zero (hc0_ne j₀) (hc0_ne j₁)
      have hb0 : c j₀ δ₁ = B δ₁ * c j₀ 0 := by
        dsimp [B, b]; exact (div_mul_cancel₀ _ (hc0_ne j₀)).symm
      have hb1 : c j₁ δ₂ = B δ₂ * c j₁ 0 := by
        rw [← hb_eq_B j₁ δ₂]; dsimp [b]; exact (div_mul_cancel₀ _ (hc0_ne j₁)).symm
      exact mul_right_cancel₀ hc01_ne (by rw [hp1, hb0, hb1]; ring)
    have heq := hconst (δ₁ + δ₂) _ (update_zero_mem_multiIndexFiber j₀ (δ₁ + δ₂)) α₂ hα₂_mem
    rw [hprod_single j₀ (δ₁ + δ₂), hprod_α₂] at heq
    exact mul_right_cancel₀ hP₀_ne heq
  have hB_nsmul : ∀ (k : ℕ) (δ : Fin n → ℕ), B (k • δ) = B δ ^ k := fun k δ ↦ by
    induction k with
    | zero => rw [zero_smul, pow_zero, hB_zero]
    | succ k ih => rw [succ_nsmul, hB_add, ih, pow_succ]
  let w : Fin n → ℂ := fun i ↦ B (Pi.single i 1)
  have hB_prod : ∀ δ : Fin n → ℕ, B δ = ∏ i : Fin n, w i ^ δ i := fun δ ↦ by
    have hsum_fin : ∀ s : Finset (Fin n),
        B (∑ i ∈ s, δ i • Pi.single i 1) = ∏ i ∈ s, w i ^ δ i := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [hB_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hB_add, hB_nsmul, ih]
    have hδ_eq : (∑ i : Fin n, δ i • (Pi.single i 1 : Fin n → ℕ)) = δ := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    simpa only [hδ_eq] using hsum_fin Finset.univ
  have hc_formula : ∀ (j : Fin m) (δ : Fin n → ℕ),
      c j δ = c j 0 * ∏ i : Fin n, w i ^ δ i := fun j δ ↦ by
    have hb : c j δ = b j δ * c j 0 := (div_mul_cancel₀ _ (hc0_ne j)).symm
    rw [hb, hb_eq_B j δ, hB_prod δ, mul_comm]
  have hw_lt : ∀ i : Fin n, ‖w i‖ < 1 := fun i ↦ by
    have hinj : Function.Injective (fun k : ℕ ↦ k • (Pi.single i 1 : Fin n → ℕ)) :=
      fun _ _ hk ↦ by simpa [Pi.single_eq_same] using congrFun hk i
    have hsum_k : Summable (fun k : ℕ ↦ ‖c j₀ (k • Pi.single i 1)‖ ^ 2) :=
      (hasSum_norm_sq_taylorCoeffCLM (f j₀)).summable.comp_injective hinj
    have hterm_k : (fun k : ℕ ↦ ‖c j₀ (k • Pi.single i 1)‖ ^ 2) =
        fun k : ℕ ↦ ‖c j₀ 0‖ ^ 2 * (‖w i‖ ^ 2) ^ k := funext fun k ↦ by
      have hprod_k : (∏ i' : Fin n, w i' ^ (k • (Pi.single i 1 : Fin n → ℕ)) i') = w i ^ k := by
        rw [Fintype.prod_eq_single i]; · simp
        · intro i' hi'; simp [Pi.single_eq_of_ne hi']
      rw [hc_formula j₀ _, hprod_k, norm_mul, norm_pow, mul_pow, pow_right_comm]
    rw [hterm_k] at hsum_k
    have hc0_pos : 0 < ‖c j₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hc0_ne j₀))
    have hgeom : Summable (fun k : ℕ ↦ (‖w i‖ ^ 2) ^ k) :=
      (hsum_k.mul_left ((‖c j₀ 0‖ ^ 2)⁻¹)).congr fun k ↦
        inv_mul_cancel_left₀ hc0_pos.ne' ((‖w i‖ ^ 2) ^ k)
    have hsq_lt : ‖w i‖ ^ 2 < 1 := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_geometric_iff_norm_lt_one.mp hgeom
    nlinarith [norm_nonneg (w i)]
  let ζ : Fin n → ℂ := fun i ↦ starRingEnd ℂ (w i)
  have hζ : ζ ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
    simpa [ζ, Complex.norm_conj] using hw_lt i
  refine ⟨ζ, hζ, fun j ↦ c j 0, hc0_ne, fun j ↦ PolydiscHardy.ext_of_taylorCoeffCLM_eq fun δ ↦ ?_⟩
  rw [map_smul, smul_eq_mul, taylorCoeffCLM_polydiscSzegoKernelVec n hζ δ]
  change c j δ = c j 0 * ∏ i : Fin n, (starRingEnd ℂ (ζ i)) ^ δ i
  simp only [ζ, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact hc_formula j δ

end LagrangeAndRigidity

/-! ### Section 5: Burbea's Polydisc $H^2$ Inequality and Equality Characterization -/

section MainProposition

private def burbeaFiberLHS {n m : ℕ} (f : Fin m → PolydiscHardy 2 n) (γ : Fin n → ℕ) : ℝ :=
  ‖∑ α ∈ multiIndexFiber m γ,
      ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ ^ 2 *
    ((multiIndexFiber m γ).card : ℝ)⁻¹

private def burbeaFiberRHS {n m : ℕ} (f : Fin m → PolydiscHardy 2 n) (γ : Fin n → ℕ) : ℝ :=
  ∑ α ∈ multiIndexFiber m γ,
    ∏ j : Fin m, ‖PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j)‖ ^ 2

private lemma burbeaFiber_bounds_and_summable {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    (∀ γ : Fin n → ℕ, 0 ≤ burbeaFiberLHS f γ) ∧
      (∀ γ : Fin n → ℕ, burbeaFiberLHS f γ ≤ burbeaFiberRHS f γ) ∧
      HasSum (burbeaFiberRHS f) (∏ j : Fin m, ‖f j‖ ^ 2) ∧
      Summable (burbeaFiberLHS f) := by
  have hnn : ∀ γ : Fin n → ℕ, 0 ≤ burbeaFiberLHS f γ :=
    fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity)
  have hle : ∀ γ : Fin n → ℕ, burbeaFiberLHS f γ ≤ burbeaFiberRHS f γ := fun γ ↦ by
    simpa only [burbeaFiberLHS, burbeaFiberRHS, norm_prod, Finset.prod_pow] using
      norm_sum_sq_mul_inv_card_le (card_multiIndexFiber_pos (by omega) γ)
        (fun α ↦ ∏ j : Fin m, PolydiscHardy.taylorCoeffCLM 2 n (α j) (f j))
  have hB : HasSum (burbeaFiberRHS f) (∏ j : Fin m, ‖f j‖ ^ 2) :=
    hasSum_fiberwise_multiIndex
      (hasSum_fintype_prod_nonneg
        (fun j β ↦ ‖PolydiscHardy.taylorCoeffCLM 2 n β (f j)‖ ^ 2)
        (fun j ↦ ‖f j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (fun j ↦ hasSum_norm_sq_taylorCoeffCLM (f j)))
  exact ⟨hnn, hle, hB, hB.summable.of_nonneg_of_le hnn hle⟩

/-- For `2 ≤ m` and `f : Fin m → PolydiscHardy 2 n`, the product `z ↦ ∏ j, ‖f j z‖ ^ 2` is
integrable against `polydiscBergmanMeasure (fun _ ↦ (m : ℝ) - 2)`. -/
theorem integrable_prod_norm_sq_burbea {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ 2)
      (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) := by
  obtain ⟨hA_nn, _, _, hA_summ⟩ := burbeaFiber_bounds_and_summable hm f
  have hmeas : Measurable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ 2) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (continuous_norm.measurable.comp (measurable_polydiscHardy (f j))).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
    lintegral_prod_norm_sq_burbea_eq_tsum hm f]
  change (∑' γ : Fin n → ℕ, ENNReal.ofReal (burbeaFiberLHS f γ)) < ⊤
  rw [← ENNReal.ofReal_tsum_of_nonneg hA_nn hA_summ]
  exact ENNReal.ofReal_lt_top

private lemma integral_prod_norm_sq_burbea_eq_tsum {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∑' γ : Fin n → ℕ, burbeaFiberLHS f γ := by
  obtain ⟨hA_nn, _, _, hA_summ⟩ := burbeaFiber_bounds_and_summable hm f
  have hlint :
      ENNReal.ofReal
          (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
            ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
        ENNReal.ofReal (∑' γ : Fin n → ℕ, burbeaFiberLHS f γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_prod_norm_sq_burbea hm f)
        (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
      lintegral_prod_norm_sq_burbea_eq_tsum hm f,
      ENNReal.ofReal_tsum_of_nonneg hA_nn hA_summ]
    rfl
  have htoReal := congrArg ENNReal.toReal hlint
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg hA_nn)] at htoReal

/-- Burbea's sharp $m$-fold $H^2(\mathbf{U}^n)$ inequality in Hardy-norm form (`2 ≤ m`):
`∫ z, (∏ j, ‖f j z‖ ^ 2) ∂polydiscBergmanMeasure (fun _ ↦ m - 2) ≤ ∏ j, ‖f j‖ ^ 2`. -/
theorem burbea_polydisc_two_le_norm {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m, ‖f j‖ ^ 2 := by
  obtain ⟨_, hAB, hB_sum, hA_summ⟩ := burbeaFiber_bounds_and_summable hm f
  rw [integral_prod_norm_sq_burbea_eq_tsum hm f, ← hB_sum.tsum_eq]
  exact hA_summ.tsum_le_tsum hAB hB_sum.summable

/-- Burbea's sharp $m$-fold $H^2(\mathbf{U}^n)$ isoperimetric inequality in boundary-integral form
(`2 ≤ m`). -/
theorem burbea_polydisc_two_le {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ 2
          ∂polydiscTorusMeasure n := by
  have hbdy : ∀ j : Fin m,
      ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ 2
        ∂polydiscTorusMeasure n = ‖f j‖ ^ 2 := fun j ↦ by
    simpa only [Real.rpow_two] using integral_norm_radialBoundaryValue_rpow_eq_norm_rpow (f j)
  simp_rw [hbdy]
  exact burbea_polydisc_two_le_norm hm f

/-- Complete equality characterization for Burbea's $H^2(\mathbf{U}^n)$ inequality in Hardy-norm
form (`2 ≤ m`): equality holds if and only if some `f j = 0` or all `f j` are nonzero scalar
multiples of a common Szegő kernel `polydiscSzegoKernelVec n hζ` (`ζ ∈ unitPolydisc n`). -/
theorem burbea_polydisc_two_eq_norm_iff {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m, ‖f j‖ ^ 2) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoKernelVec n hζ := by
  obtain ⟨_, hAB, hB_sum, hA_summ⟩ := burbeaFiber_bounds_and_summable hm f
  let c : Fin m → (Fin n → ℕ) → ℂ := fun j β ↦ PolydiscHardy.taylorCoeffCLM 2 n β (f j)
  have htsum_eq_iff :
      (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
          ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
        ∏ j : Fin m, ‖f j‖ ^ 2) ↔
      ∀ γ : Fin n → ℕ, ∀ α ∈ multiIndexFiber m γ, ∀ α' ∈ multiIndexFiber m γ,
        (∏ j : Fin m, c j (α j)) = ∏ j : Fin m, c j (α' j) := by
    rw [integral_prod_norm_sq_burbea_eq_tsum hm f, ← hB_sum.tsum_eq]
    have hdiff_hasSum := hB_sum.sub hA_summ.hasSum
    rw [hA_summ.hasSum.tsum_eq] at hdiff_hasSum
    have hsub_iff :
        (∑' γ, burbeaFiberLHS f γ) = (∑' γ, burbeaFiberRHS f γ) ↔
          HasSum (fun γ : Fin n → ℕ ↦ burbeaFiberRHS f γ - burbeaFiberLHS f γ) 0 := by
      rw [hB_sum.tsum_eq]
      exact ⟨fun h ↦ by simpa [h] using hdiff_hasSum,
        fun h0 ↦ by linarith [hdiff_hasSum.unique h0]⟩
    rw [hsub_iff, hasSum_zero_iff_of_nonneg (fun γ ↦ sub_nonneg.mpr (hAB γ)), funext_iff]
    refine forall_congr' fun γ ↦ ?_
    rw [Pi.zero_apply, sub_eq_zero, eq_comm]
    simpa only [burbeaFiberLHS, burbeaFiberRHS, norm_prod, Finset.prod_pow] using
      norm_sum_sq_mul_inv_card_eq_iff (card_multiIndexFiber_pos (by omega) γ)
        (fun α ↦ ∏ j : Fin m, c j (α j))
  constructor
  · intro heq
    by_cases h0 : ∃ j : Fin m, f j = 0
    · exact Or.inl h0
    · push Not at h0
      exact Or.inr (exists_szegoKernel_of_fiber_const hm f h0 (htsum_eq_iff.mp heq))
  · rintro (⟨j₀, hj₀⟩ | ⟨ζ, hζ, C, _, hfC⟩)
    · have hL : (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ 2) = 0 := funext fun z ↦
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      have hR : ∏ j : Fin m, ‖f j‖ ^ 2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hL, Pi.zero_def, integral_zero, hR]
    · refine htsum_eq_iff.mpr fun γ α hα α' hα' ↦ ?_
      have hcalc : ∀ β : Fin m → Fin n → ℕ, β ∈ multiIndexFiber m γ →
          (∏ j : Fin m, c j (β j)) =
            (∏ j : Fin m, C j) * ∏ i : Fin n, starRingEnd ℂ (ζ i) ^ γ i := by
        intro β hβ
        have hcβ : ∀ j : Fin m, c j (β j) = C j * ∏ i : Fin n, starRingEnd ℂ (ζ i) ^ β j i := by
          intro j
          dsimp [c]
          rw [hfC j, map_smul, smul_eq_mul, taylorCoeffCLM_polydiscSzegoKernelVec n hζ]
        simp_rw [hcβ]
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_apply, mem_multiIndexFiber.mp hβ]
      rw [hcalc α hα, hcalc α' hα']

/-- Complete equality characterization for Burbea's $H^2(\mathbf{U}^n)$ isoperimetric inequality in
boundary-integral form (`2 ≤ m`). -/
theorem burbea_polydisc_two_eq_iff {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ 2
          ∂polydiscTorusMeasure n) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoKernelVec n hζ := by
  have hbdy : ∀ j : Fin m,
      ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ 2
        ∂polydiscTorusMeasure n = ‖f j‖ ^ 2 := fun j ↦ by
    simpa only [Real.rpow_two] using integral_norm_radialBoundaryValue_rpow_eq_norm_rpow (f j)
  simp_rw [hbdy]
  exact burbea_polydisc_two_eq_norm_iff hm f

/-- Pointwise-on-`unitPolydisc n` formulation of the equality characterization for Burbea's
$H^2(\mathbf{U}^n)$ isoperimetric inequality (`2 ≤ m`). -/
theorem burbea_polydisc_two_eq_iff_pointwise {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy 2 n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ 2)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ 2
          ∂polydiscTorusMeasure n) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ ζ ∈ unitPolydisc n, ∃ C : Fin m → ℂ,
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, ∀ z ∈ unitPolydisc n, f j z = C j * polydiscSzegoKernel n z ζ := by
  rw [burbea_polydisc_two_eq_iff hm f]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j z hz ↦ ?_⟩
    rw [hfC j, PolydiscHardy.smul_apply, polydiscSzegoKernelVec_apply_of_mem n hζ hz]
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j ↦ PolydiscHardy.ext fun z hz ↦ ?_⟩
    rw [hfC j z hz, PolydiscHardy.smul_apply, polydiscSzegoKernelVec_apply_of_mem n hζ hz]

end MainProposition

end Papers.arxiv_1105_4374
