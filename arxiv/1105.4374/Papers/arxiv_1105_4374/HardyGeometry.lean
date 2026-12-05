/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v1,
https://arxiv.org/abs/1105.4374v1. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace

import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Polydisc Geometry, Diagonal Hardy Equivalence, and Banach Structure

Formalizes the Section 1.1 polydisc torus geometry, Euclidean inner-product
convention, diagonal radial-dilation norm equivalence, and `1 ≤ p` Banach
instances on `PolydiscHardy p n` from Marković's `arXiv:1105.4374v1`.

## Main declarations

* `torusPoint`, `polydiscTorus`,
  `integral_polydiscTorusMeasure_zero`,
  `integral_polydiscTorusMeasure_one`,
  `measurePreserving_add_polydiscTorusMeasure`,
  `orthogonality_torusPoint_pow`,
  `inner_euclideanSpace_eq`.
* `norm_rpow_eq_iSup_diag`,
  `satisfiesPolydiscHardyBound_iff_diag`,
  `norm_add_le_of_one_le`,
  `instNormedAddCommGroupPolydiscHardy`.

## Source correspondence

* `main.tex` (Section 1.1, `Notations`,
  Eq. (1.1)).

## Implementation notes

* Mathlib's `InnerProductSpace ℂ` convention on `EuclideanSpace ℂ (Fin n)` is
  conjugate-linear in the first slot and linear in the second slot, so
  $\langle z, \zeta \rangle = \sum_j z_j \overline{\zeta_j}$ corresponds to
  `⟪ζ, z⟫_ℂ` (`inner_euclideanSpace_eq`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 1: Polydisc Geometry, Torus Measure, and Euclidean $\mathbb{C}^n$ -/

section GeometryAndTorus

/-- Boundary point $\omega(\theta) = (e^{2\pi i \theta_1}, \dots, e^{2\pi i \theta_n})$ on the
distinguished boundary $\mathbf{T}^n \subseteq \mathbb{C}^n$. -/
def torusPoint {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) : Fin n → ℂ :=
  polydiscRadialPoint (fun _ ↦ 1) θ

/-- Definitional expansion of `torusPoint`. -/
theorem torusPoint_def {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) :
    torusPoint θ = polydiscRadialPoint (fun _ ↦ 1) θ := rfl

@[simp, grind =]
theorem torusPoint_apply {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) (i : Fin n) :
    torusPoint θ i = PolydiscHardyCore.circleChar (θ i) := by
  rw [torusPoint_def, polydiscRadialPoint_apply, Complex.ofReal_one, one_mul,
    PolydiscHardyCore.circleChar_def]

/-- Continuity of `torusPoint`. -/
theorem continuous_torusPoint (n : ℕ) : Continuous (torusPoint (n := n)) :=
  continuous_polydiscRadialPoint (fun _ ↦ 1)

/-- Multiplicativity of `torusPoint` under addition on the torus. -/
theorem torusPoint_add {n : ℕ} (θ φ : Fin n → AddCircle (1 : ℝ)) (i : Fin n) :
    torusPoint (θ + φ) i = torusPoint θ i * torusPoint φ i := by
  simp only [torusPoint_apply, Pi.add_apply, PolydiscHardyCore.circleChar_add]

/-- The distinguished boundary $\mathbf{T}^n = \{z \in \mathbb{C}^n \mid \forall j, |z_j| = 1\}$
of the unit polydisc $\mathbf{U}^n$. -/
def polydiscTorus (n : ℕ) : Set (Fin n → ℂ) :=
  Set.univ.pi fun _ : Fin n ↦ Metric.sphere (0 : ℂ) 1

@[simp, grind =]
theorem mem_polydiscTorus_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ polydiscTorus n ↔ ∀ i : Fin n, ‖z i‖ = 1 := by
  simp [polydiscTorus]

/-- Every parametrized torus point `torusPoint θ` lies in `polydiscTorus n`. -/
theorem torusPoint_mem_polydiscTorus {n : ℕ} (θ : Fin n → AddCircle (1 : ℝ)) :
    torusPoint θ ∈ polydiscTorus n :=
  mem_polydiscTorus_iff.mpr fun i ↦ by rw [torusPoint_apply, PolydiscHardyCore.norm_circleChar]

/-- In dimension `0`, integration against `polydiscTorusMeasure 0` evaluates at `0`. -/
theorem integral_polydiscTorusMeasure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : (Fin 0 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure 0 = g 0 := by
  have hcongr : g = fun _ ↦ g 0 := funext fun θ ↦ by rw [Subsingleton.elim θ 0]
  rw [hcongr, integral_const, probReal_univ, one_smul]

/-- In dimension `1`, `polydiscTorusMeasure 1` identifies with `unitCircleMeasure`. -/
theorem integral_polydiscTorusMeasure_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin 1 → AddCircle (1 : ℝ)) → E) :
    ∫ θ, g θ ∂polydiscTorusMeasure 1 =
      ∫ θ₀, g (fun _ : Fin 1 ↦ θ₀) ∂PolydiscHardyCore.unitCircleMeasure := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  exact (hmp.symm.integral_comp' g).symm

/-- Translation on `Fin n → AddCircle 1` preserves `polydiscTorusMeasure n`. -/
theorem measurePreserving_add_polydiscTorusMeasure {n : ℕ} (φ : Fin n → AddCircle (1 : ℝ)) :
    MeasurePreserving (fun θ : Fin n → AddCircle (1 : ℝ) ↦ θ + φ)
      (polydiscTorusMeasure n) (polydiscTorusMeasure n) := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [polydiscTorusMeasure_def]
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin n ↦ AddCircle.haarAddCircle (T := 1))
    (fun _ : Fin n ↦ AddCircle.haarAddCircle (T := 1))
    (fun i ↦ MeasureTheory.measurePreserving_add_right _ (φ i))

/-- Multi-dimensional character orthogonality on `polydiscTorusMeasure n`. -/
theorem orthogonality_torusPoint_pow (n : ℕ) (α β : Fin n → ℕ) :
    ∫ θ : Fin n → AddCircle (1 : ℝ),
        (∏ i : Fin n, star (torusPoint θ i ^ α i)) * (∏ i : Fin n, torusPoint θ i ^ β i)
      ∂polydiscTorusMeasure n = if α = β then 1 else 0 := by
  induction n with
  | zero =>
    rw [integral_polydiscTorusMeasure_zero]
    simp [Subsingleton.elim α β]
  | succ n ih =>
    have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hcont : Continuous (fun θ : Fin (n + 1) → AddCircle (1 : ℝ) ↦
        (∏ i : Fin (n + 1), star (torusPoint θ i ^ α i)) *
          (∏ i : Fin (n + 1), torusPoint θ i ^ β i)) :=
      (continuous_finsetProd Finset.univ fun i _ ↦
        ((continuous_torusPoint (n + 1) |>
          Continuous.comp (continuous_apply i) |>.pow (α i))).star).mul
        (continuous_finsetProd Finset.univ fun i _ ↦
          ((continuous_torusPoint (n + 1) |>
            Continuous.comp (continuous_apply i) |>.pow (β i))))
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont]
    have hsplit : ∀ θ₀ : AddCircle (1 : ℝ),
        (∫ θ' : Fin n → AddCircle (1 : ℝ),
          (∏ i : Fin (n + 1),
              star (torusPoint (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') i ^ α i)) *
            (∏ i : Fin (n + 1),
              torusPoint (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') i ^ β i)
          ∂polydiscTorusMeasure n) =
        (star (PolydiscHardyCore.circleChar θ₀ ^ α 0) *
          PolydiscHardyCore.circleChar θ₀ ^ β 0) *
        (if Fin.tail α = Fin.tail β then (1 : ℂ) else 0) := fun θ₀ ↦ by
      have hcongr : ∀ θ' : Fin n → AddCircle (1 : ℝ),
          (∏ i : Fin (n + 1),
              star (torusPoint (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') i ^ α i)) *
            (∏ i : Fin (n + 1),
              torusPoint (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) θ₀ θ') i ^ β i) =
          (star (PolydiscHardyCore.circleChar θ₀ ^ α 0) *
            PolydiscHardyCore.circleChar θ₀ ^ β 0) *
          ((∏ j : Fin n, star (torusPoint θ' j ^ Fin.tail α j)) *
            (∏ j : Fin n, torusPoint θ' j ^ Fin.tail β j)) := fun θ' ↦ by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [torusPoint_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
      simp_rw [hcongr, integral_const_mul, ih (Fin.tail α) (Fin.tail β)]
    simp_rw [hsplit, integral_mul_const]
    have h1d : ∫ θ₀ : AddCircle (1 : ℝ),
        star (PolydiscHardyCore.circleChar θ₀ ^ α 0) *
          PolydiscHardyCore.circleChar θ₀ ^ β 0 ∂PolydiscHardyCore.unitCircleMeasure =
        if α 0 = β 0 then (1 : ℂ) else 0 := by
      have hchar : ∀ θ₀ : AddCircle (1 : ℝ),
          star (PolydiscHardyCore.circleChar θ₀ ^ α 0) *
            PolydiscHardyCore.circleChar θ₀ ^ β 0 =
          (fourier (T := 1) ((β 0 : ℤ) - (α 0 : ℤ)) θ₀ : ℂ) := fun θ₀ ↦ by
        rw [PolydiscHardyCore.circleChar_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def,
          ← fourier_neg, sub_eq_add_neg, mul_comm, fourier_add]
      simp_rw [hchar]
      by_cases h0 : α 0 = β 0
      · simp [h0, PolydiscHardyCore.unitCircleMeasure_def]
      · have hne : -((β 0 : ℤ) - (α 0 : ℤ)) ≠ 0 := by omega
        have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((β 0 : ℤ) - (α 0 : ℤ)))
        rw [Pi.single_eq_of_ne hne] at hc
        have hint0 : ∫ θ₀ : AddCircle (1 : ℝ),
            (fourier (T := 1) ((β 0 : ℤ) - (α 0 : ℤ)) θ₀ : ℂ)
            ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
          rw [PolydiscHardyCore.unitCircleMeasure_def]
          simpa [fourierCoeff, fourier_neg, smul_eq_mul] using hc
        rw [hint0]; simp [h0]
    rw [h1d]
    by_cases hEq : α = β
    · subst hEq; simp
    · have hsplit_ne : α 0 ≠ β 0 ∨ Fin.tail α ≠ Fin.tail β := by
        by_contra! hall
        exact hEq (funext (Fin.cases (motive := fun i ↦ α i = β i) hall.1
          (fun j ↦ congrFun hall.2 j)))
      rcases hsplit_ne with h0 | ht
      · simp [hEq, h0]
      · simp [hEq, ht]

/-- Usual inner product $\langle z, \zeta\rangle = \sum_{j=1}^n z_j \overline{\zeta_j}$ on
`EuclideanSpace ℂ (Fin n)`. -/
theorem inner_euclideanSpace_eq {n : ℕ} (z ζ : EuclideanSpace ℂ (Fin n)) :
    ⟪ζ, z⟫_ℂ = ∑ j : Fin n, z j * starRingEnd ℂ (ζ j) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rfl

end GeometryAndTorus

/-! ### Section 2: Diagonal Norm Equivalence and Banach Structure (`1 ≤ p`) on `PolydiscHardy` -/

section HardyDiagonalAndBanach

/-- Every diagonal radial mean is bounded by `‖f‖ ^ p`. -/
theorem polydiscRadialMean_diag_le_norm_rpow {p : ℝ} {n : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    polydiscRadialMean p f (fun _ ↦ t) ≤ ‖f‖ ^ p :=
  f.polydiscRadialMean_le_norm_rpow (fun _ ↦ ⟨ht0, ht1⟩)

/-- The $p$-th power of the `PolydiscHardy p n` norm equals the supremum of diagonal radial means
$\int_{\mathbf{T}^n} |f(t\omega)|^p \, dm_n(\omega)$ over $t \in [0, 1)$, matching
Eq. (1.1). -/
theorem norm_rpow_eq_iSup_diag {p : ℝ} {n : ℕ} [Fact (0 < p)] (f : PolydiscHardy p n) :
    ‖f‖ ^ p =
      ⨆ t : {t : ℝ // t ∈ Set.Ico (0 : ℝ) 1}, polydiscRadialMean p f (fun _ ↦ t.1) := by
  have hne : Nonempty {t : ℝ // t ∈ Set.Ico (0 : ℝ) 1} := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  have hbdd : BddAbove (Set.range fun t : {t : ℝ // t ∈ Set.Ico (0 : ℝ) 1} ↦
      polydiscRadialMean p f (fun _ ↦ t.1)) :=
    ⟨‖f‖ ^ p, by rintro _ ⟨t, rfl⟩; exact polydiscRadialMean_diag_le_norm_rpow f t.2.1 t.2.2⟩
  refine le_antisymm ?_ (ciSup_le fun t ↦ polydiscRadialMean_diag_le_norm_rpow f t.2.1 t.2.2)
  refine le_of_tendsto (PolydiscHardy.tendsto_polydiscRadialMean_diag f) ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact le_ciSup hbdd ⟨t, ht⟩

/-- A `PolydiscHardy p n` function has norm at most `C` (`0 ≤ C`) if all diagonal radial means
are bounded by `C ^ p`. -/
theorem norm_le_of_forall_diag_radialMean_le {p : ℝ} {n : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → polydiscRadialMean p f (fun _ ↦ t) ≤ C ^ p) :
    ‖f‖ ≤ C := by
  have hp : 0 < p := Fact.out
  exact (Real.rpow_le_rpow_iff (PolydiscHardy.norm_nonneg f) hC hp).mp
    (norm_rpow_eq_iSup_diag f ▸ ciSup_le fun t ↦ h t.1 t.2)

/-- Equivalence between poly-radial Hardy boundedness (`SatisfiesPolydiscHardyBound`) and
diagonal Hardy boundedness on `unitPolydisc n`. -/
theorem satisfiesPolydiscHardyBound_iff_diag {p : ℝ} (hp : 0 < p) (n : ℕ)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n)) :
    SatisfiesPolydiscHardyBound p n f ↔
      ∃ M : ℝ, ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → polydiscRadialMean p f (fun _ ↦ t) ≤ M := by
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun t ht ↦ hM (fun _ ↦ t) (fun _ ↦ ht)⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun r hr ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim r (fun _ ↦ (0 : ℝ))]; exact hM 0 ⟨le_rfl, zero_lt_one⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let t : ℝ := Finset.univ.sup' hne r
    exact (PolydiscHardy.polydiscRadialMean_mono hp hf (fun i ↦ (hr i).1)
      (fun i ↦ Finset.le_sup' r (Finset.mem_univ i))
      (fun _ ↦ (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hr i).2)).trans
      (hM t ⟨(hr ⟨0, hn⟩).1.trans (Finset.le_sup' r (Finset.mem_univ ⟨0, hn⟩)),
        (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hr i).2⟩)

private lemma eLpNorm_polydiscRadialSlice_eq {p : ℝ} (hp : 0 < p) {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf : ContinuousOn f (unitPolydisc n))
    {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    (eLpNorm (fun θ : Fin n → AddCircle (1 : ℝ) ↦ f (polydiscRadialPoint r θ))
      (ENNReal.ofReal p) (polydiscTorusMeasure n)).toReal =
      (polydiscRadialMean p f r) ^ (1 / p) := by
  have hcont : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦ f (polydiscRadialPoint r θ)) :=
    hf.comp_continuous (continuous_polydiscRadialPoint r) (polydiscRadialPoint_mem_unitPolydisc hr)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hcont.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp.le, polydiscRadialMean_def]
  have hint_pos :
      (∫⁻ θ, ‖f (polydiscRadialPoint r θ)‖ₑ ^ p ∂polydiscTorusMeasure n) =
      ENNReal.ofReal (∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂polydiscTorusMeasure n) := by
    have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hcont.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact lintegral_congr fun θ ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
  rw [hint_pos, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]

/-- Minkowski triangle inequality on `PolydiscHardy p n` when `1 ≤ p`. -/
theorem norm_add_le_of_one_le {p : ℝ} {n : ℕ} [Fact (0 < p)] (hp1 : 1 ≤ p)
    (f g : PolydiscHardy p n) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hp : 0 < p := Fact.out
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hadd_mean : ∀ r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      (polydiscRadialMean p (f + g) r.1) ^ (1 / p) ≤ ‖f‖ + ‖g‖ := fun r ↦ by
    have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hcont_f : Continuous (fun θ ↦ f (polydiscRadialPoint r.1 θ)) :=
      f.continuousOn.comp_continuous (continuous_polydiscRadialPoint r.1)
        (polydiscRadialPoint_mem_unitPolydisc r.2)
    have hcont_g : Continuous (fun θ ↦ g (polydiscRadialPoint r.1 θ)) :=
      g.continuousOn.comp_continuous (continuous_polydiscRadialPoint r.1)
        (polydiscRadialPoint_mem_unitPolydisc r.2)
    have htop : ∀ {u : (Fin n → AddCircle (1 : ℝ)) → ℂ}, Continuous u →
        eLpNorm u (ENNReal.ofReal p) (polydiscTorusMeasure n) ≠ ⊤ := fun hu ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
      exact (MemLp.of_bound hu.aestronglyMeasurable M
        (Eventually.of_forall fun θ ↦ hM θ (mem_univ θ))).eLpNorm_ne_top
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop hcont_f, htop hcont_g⟩)
      (eLpNorm_add_le (f := fun θ ↦ f (polydiscRadialPoint r.1 θ))
        (g := fun θ ↦ g (polydiscRadialPoint r.1 θ)) (μ := polydiscTorusMeasure n)
        (p := ENNReal.ofReal p) hq1)
    rw [ENNReal.toReal_add (htop hcont_f) (htop hcont_g),
      show (fun θ ↦ f (polydiscRadialPoint r.1 θ)) + (fun θ ↦ g (polydiscRadialPoint r.1 θ)) =
        fun θ ↦ (f + g) (polydiscRadialPoint r.1 θ) from rfl,
      eLpNorm_polydiscRadialSlice_eq hp (f + g).continuousOn r.2,
      eLpNorm_polydiscRadialSlice_eq hp f.continuousOn r.2,
      eLpNorm_polydiscRadialSlice_eq hp g.continuousOn r.2] at htoReal
    have hle : ∀ h : PolydiscHardy p n, (polydiscRadialMean p h r.1) ^ (1 / p) ≤ ‖h‖ := fun h ↦ by
      rw [PolydiscHardy.norm_def]
      refine Real.rpow_le_rpow (polydiscRadialMean_nonneg p h r.1) ?_ (by positivity)
      rw [← PolydiscHardy.norm_rpow_eq_iSup h]; exact h.polydiscRadialMean_le_norm_rpow r.2
    exact htoReal.trans (add_le_add (hle f) (hle g))
  have hne : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  have hsup : ⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean p (f + g) r.1 ≤ (‖f‖ + ‖g‖) ^ p := ciSup_le fun r ↦ by
    have hr_nn := polydiscRadialMean_nonneg p (f + g) r.1
    calc polydiscRadialMean p (f + g) r.1
        = ((polydiscRadialMean p (f + g) r.1) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hr_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ (‖f‖ + ‖g‖) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn _) (hadd_mean r) hp.le
  rw [PolydiscHardy.norm_def]
  have hsup_nn : 0 ≤ ⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean p (f + g) r.1 :=
    (polydiscRadialMean_nonneg p (f + g) 0).trans (le_ciSup
      ⟨‖f + g‖ ^ p, by
        rintro _ ⟨r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}, rfl⟩
        exact (f + g).polydiscRadialMean_le_norm_rpow r.2⟩
      (⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩ : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}))
  calc
    (⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
        polydiscRadialMean p (f + g) r.1) ^ (1 / p)
        ≤ ((‖f‖ + ‖g‖) ^ p) ^ (1 / p) := Real.rpow_le_rpow hsup_nn hsup (by positivity)
    _ = ‖f‖ + ‖g‖ := by
          rw [← Real.rpow_mul (add_nonneg (PolydiscHardy.norm_nonneg f)
            (PolydiscHardy.norm_nonneg g)), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Diamond-free `NormedAddCommGroup` structure on `PolydiscHardy p n` for `1 ≤ p`,
reusing `PolydiscHardy.instAddCommGroup`, `PolydiscHardy.instNorm`,
`PolydiscHardy.instUniformSpace`, and `PolydiscHardy.instBornology` definitionally. -/
instance instNormedAddCommGroupPolydiscHardy (p : ℝ) (n : ℕ) [Fact (0 < p)] [Fact (1 ≤ p)] :
    NormedAddCommGroup (PolydiscHardy p n) :=
  { toNorm := PolydiscHardy.instNorm
    toAddCommGroup := PolydiscHardy.instAddCommGroup
    dist := fun f g ↦ ‖-f + g‖
    dist_self := fun f ↦ by simp [PolydiscHardy.norm_zero]
    dist_comm := fun f g ↦ by
      rw [neg_add_eq_sub, neg_add_eq_sub]; exact PolydiscHardy.norm_sub_rev g f
    dist_triangle := fun f g h ↦ by
      simp only [neg_add_eq_sub]
      rw [show h - f = (h - g) + (g - f) by abel]
      exact (norm_add_le_of_one_le Fact.out (h - g) (g - f)).trans_eq (add_comm _ _)
    edist := fun f g ↦ ENNReal.ofReal ‖-f + g‖
    edist_dist := fun _ _ ↦ rfl
    toUniformSpace := PolydiscHardy.instUniformSpace
    uniformity_dist := by
      rw [(PolydiscHardy.uniformity_hasBasis (p := p) (d := n)).eq_biInf]
      refine le_antisymm
        (le_iInf₂ fun ε hε ↦ iInf_le_of_le ε (iInf_le_of_le hε <| Filter.principal_mono.mpr ?_))
        (le_iInf₂ fun ε hε ↦ iInf_le_of_le ε (iInf_le_of_le hε <| Filter.principal_mono.mpr ?_))
      · rintro ⟨f, g⟩ hfg; change ‖-f + g‖ < ε; rwa [neg_add_eq_sub, PolydiscHardy.norm_sub_rev]
      · rintro ⟨f, g⟩ hfg; change ‖f - g‖ < ε; rwa [PolydiscHardy.norm_sub_rev, ← neg_add_eq_sub]
    toBornology := PolydiscHardy.instBornology
    cobounded_sets := Set.ext fun s ↦ by
      change Bornology.IsCobounded s ↔ _
      rw [← Bornology.isBounded_compl_iff, PolydiscHardy.isBounded_iff]
      simp only [Set.mem_ofPred_eq, neg_add_eq_sub, PolydiscHardy.norm_sub_rev]
    eq_of_dist_eq_zero := fun {f g} h ↦ by
      rw [neg_add_eq_sub, PolydiscHardy.norm_eq_zero, sub_eq_zero] at h; exact h.symm
    dist_eq := fun _ _ ↦ rfl }

/-- Diamond-free `NormedSpace ℂ` structure on `PolydiscHardy p n` for `1 ≤ p`. -/
instance instNormedSpaceComplexPolydiscHardy (p : ℝ) (n : ℕ) [Fact (0 < p)] [Fact (1 ≤ p)] :
    NormedSpace ℂ (PolydiscHardy p n) :=
  { toModule := PolydiscHardy.instModuleComplex
    norm_smul_le := fun c f ↦ (PolydiscHardy.norm_smul c f).le }

/-- Diamond-free `NormedSpace ℝ` structure on `PolydiscHardy p n` for `1 ≤ p`. -/
instance instNormedSpaceRealPolydiscHardy (p : ℝ) (n : ℕ) [Fact (0 < p)] [Fact (1 ≤ p)] :
    NormedSpace ℝ (PolydiscHardy p n) :=
  { toModule := PolydiscHardy.instModuleReal
    norm_smul_le := fun r f ↦ (PolydiscHardy.norm_real_smul r f).le }

end HardyDiagonalAndBanach


end Papers.arxiv_1105_4374

