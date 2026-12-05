module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Yang, "Adams type inequalities and
   related elliptic partial differential equations in dimension four", arXiv:1105.1528 (v1),
   https://arxiv.org/abs/1105.1528. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Sobolev.Rellich
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Euclidean, `H²(ℝ⁴)`, and Weighted Energy Space Carriers in Dimension Four

Defines the four-dimensional Euclidean carrier `R4`, the second-order whole-space Sobolev carrier
`H2R4`, the weak gradient `weakGrad`, the weight hypotheses `(A_1)` and `(A_2)`
(`WeightAssumptions`), the concrete model weights `modelWeightA` (`a(x) = 1`) and `modelWeightB`
(`b(x) = 1 + ‖x‖⁶`), and the weighted Hilbert energy space `EnergySpace a b`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 222–259:
assumptions `(A_1)`–`(A_2)` and eqs. (1.15)–(1.16)).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace NNReal Topology

/-! ### Four-dimensional Euclidean and `H²(ℝ⁴)` carriers -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Whole-space second-order Sobolev Hilbert space `H²(ℝ⁴)` with Laplacian-graph inner product. -/
abbrev H2R4 := TauCeti.LaplacianH2Space R4

/-- Weak first-order gradient `∇u ∈ L²(ℝ⁴; ℝ⁴)` of `u ∈ H²(ℝ⁴)`. -/
def weakGrad (u : H2R4) :
    Lp R4 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4)) :=
  TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp)

/-- Defining formula for `weakGrad`. -/
theorem weakGrad_def (u : H2R4) :
    weakGrad u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) := by rfl

private def weakGradL :
    H2R4 →L[ℝ] Lp R4 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4)) :=
  (TauCeti.Wkp.iteratedGradientL 0).comp
    ((TauCeti.Wkp.lowerOrderL 1).comp TauCeti.LaplacianH2Space.toWkpCLE.toContinuousLinearMap)

private theorem weakGradL_apply (u : H2R4) : weakGradL u = weakGrad u := by
  change TauCeti.Wkp.iteratedGradientL 0
    (TauCeti.Wkp.lowerOrderL 1 (TauCeti.LaplacianH2Space.toWkpCLE u)) = _
  rw [TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradient_zero,
    TauCeti.Wkp.lowerOrderL_apply, TauCeti.LaplacianH2Space.toWkpCLE_apply, weakGrad_def]

/-- `weakGrad` vanishes at `0`. -/
@[simp] theorem weakGrad_zero : weakGrad (0 : H2R4) = 0 := by rw [← weakGradL_apply, map_zero]

/-- `weakGrad` preserves addition. -/
@[simp] theorem weakGrad_add (u v : H2R4) : weakGrad (u + v) = weakGrad u + weakGrad v := by
  simp only [← weakGradL_apply, map_add]

/-- `weakGrad` preserves negation. -/
@[simp] theorem weakGrad_neg (u : H2R4) : weakGrad (-u) = -weakGrad u := by
  simp only [← weakGradL_apply, map_neg]

/-- `weakGrad` preserves subtraction. -/
@[simp] theorem weakGrad_sub (u v : H2R4) : weakGrad (u - v) = weakGrad u - weakGrad v := by
  simp only [← weakGradL_apply, map_sub]

/-- `weakGrad` preserves real scalar multiplication. -/
@[simp] theorem weakGrad_smul (c : ℝ) (u : H2R4) : weakGrad (c • u) = c • weakGrad u := by
  simp only [← weakGradL_apply, map_smul]

/-! ### Standing assumptions `(A_1)` and `(A_2)` on the weights `a, b` -/

/-- Continuity and standing assumptions `(A_1)` and `(A_2)` on `a, b : ℝ⁴ → ℝ`: uniform positive
lower bounds `a(x) ≥ a₀ > 0`, `b(x) ≥ b₀ > 0`, and global integrability `b⁻¹ ∈ L¹(ℝ⁴)`. -/
structure WeightAssumptions (a b : R4 → ℝ) : Prop where
  /-- Continuity of the gradient weight `a`. -/
  continuous_a : Continuous a
  /-- Continuity of the zeroth-order potential `b`. -/
  continuous_b : Continuous b
  /-- Condition `(A_1)`: uniform positive lower bounds `a(x) ≥ a₀ > 0` and `b(x) ≥ b₀ > 0`. -/
  lower_bounds : ∃ a₀ > 0, ∃ b₀ > 0, ∀ x : R4, a₀ ≤ a x ∧ b₀ ≤ b x
  /-- Condition `(A_2)`: global `L¹(ℝ⁴)` integrability of `x ↦ (b x)⁻¹`. -/
  integrable_inv_b : Integrable (fun x : R4 ↦ (b x)⁻¹) volume

/-- Unfolding characterization of `WeightAssumptions`. -/
theorem weightAssumptions_iff (a b : R4 → ℝ) :
    WeightAssumptions a b ↔
      Continuous a ∧ Continuous b ∧ (∃ a₀ > 0, ∃ b₀ > 0, ∀ x : R4, a₀ ≤ a x ∧ b₀ ≤ b x) ∧
        Integrable (fun x : R4 ↦ (b x)⁻¹) volume :=
  ⟨fun h ↦ ⟨h.continuous_a, h.continuous_b, h.lower_bounds, h.integrable_inv_b⟩,
   fun ⟨ha, hb, hl, hi⟩ ↦ ⟨ha, hb, hl, hi⟩⟩

/-- Strict positivity `0 < a x` under `WeightAssumptions a b`. -/
theorem WeightAssumptions.pos_a {a b : R4 → ℝ} (hab : WeightAssumptions a b) (x : R4) :
    0 < a x := by obtain ⟨a₀, ha₀, _, _, h⟩ := hab.lower_bounds; exact ha₀.trans_le (h x).1

/-- Strict positivity `0 < b x` under `WeightAssumptions a b`. -/
theorem WeightAssumptions.pos_b {a b : R4 → ℝ} (hab : WeightAssumptions a b) (x : R4) :
    0 < b x := by obtain ⟨_, _, b₀, hb₀, h⟩ := hab.lower_bounds; exact hb₀.trans_le (h x).2

/-- Nonnegativity `0 ≤ a x` under `WeightAssumptions a b`. -/
theorem WeightAssumptions.nonneg_a {a b : R4 → ℝ} (hab : WeightAssumptions a b) (x : R4) :
    0 ≤ a x := (hab.pos_a x).le

/-- Nonnegativity `0 ≤ b x` under `WeightAssumptions a b`. -/
theorem WeightAssumptions.nonneg_b {a b : R4 → ℝ} (hab : WeightAssumptions a b) (x : R4) :
    0 ≤ b x := (hab.pos_b x).le

/-- Concrete model gradient weight `a(x) = 1` on `ℝ⁴`. -/
def modelWeightA : R4 → ℝ := fun _ ↦ 1

/-- Defining formula for `modelWeightA`. -/
theorem modelWeightA_def : modelWeightA = fun _ : R4 ↦ (1 : ℝ) := by rfl

/-- Evaluation of `modelWeightA`. -/
@[simp] theorem modelWeightA_apply (x : R4) : modelWeightA x = 1 := by rfl

/-- Concrete model potential weight `b(x) = 1 + ‖x‖⁶` on `ℝ⁴`. -/
def modelWeightB : R4 → ℝ := fun x ↦ 1 + ‖x‖ ^ 6

/-- Defining formula for `modelWeightB`. -/
theorem modelWeightB_def : modelWeightB = fun x : R4 ↦ 1 + ‖x‖ ^ 6 := by rfl

/-- Evaluation of `modelWeightB`. -/
@[simp] theorem modelWeightB_apply (x : R4) : modelWeightB x = 1 + ‖x‖ ^ 6 := by rfl

/-- The concrete weights `a(x) = 1` and `b(x) = 1 + ‖x‖⁶` satisfy `WeightAssumptions`. -/
theorem weightAssumptions_modelWeight : WeightAssumptions modelWeightA modelWeightB where
  continuous_a := continuous_const
  continuous_b := continuous_const.add (continuous_norm.pow 6)
  lower_bounds := ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ⟨le_rfl, by simp [modelWeightB_apply]⟩⟩
  integrable_inv_b := by
    refine ((integrable_one_add_norm (μ := (volume : Measure R4))
      (by norm_num : (Module.finrank ℝ R4 : ℝ) < (6 : ℝ))).const_mul 64).mono'
      ((continuous_const.add (continuous_norm.pow 6)).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (pow_nonneg (norm_nonneg x) 6)).ne').aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hpos1 : 0 < 1 + ‖x‖ ^ 6 :=
      add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg x) 6)
    have hbase : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpow6 : (1 + ‖x‖) ^ 6 ≤ 64 * (1 + ‖x‖ ^ 6) := by
      rcases le_total ‖x‖ 1 with h | h
      · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) 6
        have := pow_nonneg (norm_nonneg x) 6; linarith
      · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) 6
        have : (2 * ‖x‖) ^ 6 = 64 * ‖x‖ ^ 6 := by ring
        linarith
    simp only [modelWeightB_apply, Real.norm_of_nonneg (inv_nonneg.2 hpos1.le)]
    change (1 + ‖x‖ ^ 6)⁻¹ ≤ 64 * (1 + ‖x‖) ^ (-((6 : ℕ) : ℝ))
    rw [Real.rpow_neg hbase.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hbase _), Real.rpow_natCast, inv_mul_le_iff₀ hpos1]
    linarith

/-! ### Weighted Hilbert energy space `E` (eqs. (1.15)–(1.16)) -/

private theorem volume_restrict_top_eq :
    (volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [volume_restrict_top_eq] at h

private theorem ae_restrict_top_of_ae {p : R4 → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x := by
  rwa [volume_restrict_top_eq]

private theorem aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F] {f : R4 → F}
    (h : AEStronglyMeasurable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    AEStronglyMeasurable f volume := by rwa [volume_restrict_top_eq] at h

private theorem integrable_of_restrict_top {f : R4 → ℝ}
    (h : Integrable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    Integrable f volume := by rwa [volume_restrict_top_eq] at h

/-- Membership predicate (eq. (1.15)) for `u ∈ H²(ℝ⁴)` in the weighted energy space `E`:
`a(x) |∇u(x)|² + b(x) u(x)²` is Lebesgue-integrable on `ℝ⁴`. -/
def MemEnergySpace (a b : R4 → ℝ) (u : H2R4) : Prop :=
  Integrable (fun x : R4 ↦ a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2 + b x * (u.toL2CLM x) ^ 2) volume

/-- Defining formula for `MemEnergySpace`. -/
theorem memEnergySpace_def (a b : R4 → ℝ) (u : H2R4) :
    MemEnergySpace a b u ↔
      Integrable (fun x : R4 ↦ a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2 + b x * (u.toL2CLM x) ^ 2)
        volume := by rfl

private theorem memEnergySpace_iff_and {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : H2R4) :
    MemEnergySpace a b u ↔
      Integrable (fun x : R4 ↦ a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2) volume ∧
        Integrable (fun x : R4 ↦ b x * (u.toL2CLM x) ^ 2) volume := by
  refine ⟨fun h ↦ ⟨h.mono' (hab.continuous_a.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).norm.pow 2))
      (Eventually.of_forall fun x ↦ ?_),
    h.mono' (hab.continuous_b.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2))
      (Eventually.of_forall fun x ↦ ?_)⟩, fun ⟨h1, h2⟩ ↦ h1.add h2⟩
  · rw [Real.norm_of_nonneg (mul_nonneg (hab.nonneg_a x) (sq_nonneg _))]
    linarith [mul_nonneg (hab.nonneg_b x) (sq_nonneg (u.toL2CLM x))]
  · rw [Real.norm_of_nonneg (mul_nonneg (hab.nonneg_b x) (sq_nonneg _))]
    linarith [mul_nonneg (hab.nonneg_a x) (sq_nonneg ‖(weakGrad u : R4 → R4) x‖)]

private theorem memLp_sqrt_grad {a b : R4 → ℝ} (hab : WeightAssumptions a b) {u : H2R4}
    (hu : MemEnergySpace a b u) :
    MemLp (fun x : R4 ↦ √(a x) • (weakGrad u : R4 → R4) x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((Real.continuous_sqrt.comp hab.continuous_a).aestronglyMeasurable.smul
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)))).2
    (((memEnergySpace_iff_and hab u).1 hu).1.congr (Eventually.of_forall fun x ↦ ?_))
  change a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2 = ‖√(a x) • (weakGrad u : R4 → R4) x‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hab.nonneg_a x)]

private theorem memLp_sqrt_val {a b : R4 → ℝ} (hab : WeightAssumptions a b) {u : H2R4}
    (hu : MemEnergySpace a b u) :
    MemLp (fun x : R4 ↦ √(b x) * u.toL2CLM x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((Real.continuous_sqrt.comp hab.continuous_b).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)))).2
    (((memEnergySpace_iff_and hab u).1 hu).2.congr (Eventually.of_forall fun x ↦ ?_))
  change b x * (u.toL2CLM x) ^ 2 = ‖√(b x) * u.toL2CLM x‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hab.nonneg_b x)]

private theorem weakGrad_zero_ae :
    (weakGrad (0 : H2R4) : R4 → R4) =ᵐ[volume] fun _ ↦ (0 : R4) := by
  rw [weakGrad_zero]
  exact (ae_of_restrict_top (Lp.coeFn_zero R4 2 _)).mono fun _ h ↦ by rw [h]; rfl

private theorem weakGrad_add_ae (u v : H2R4) :
    (weakGrad (u + v) : R4 → R4) =ᵐ[volume]
      fun x ↦ (weakGrad u : R4 → R4) x + (weakGrad v : R4 → R4) x := by
  rw [weakGrad_add]
  exact (ae_of_restrict_top (Lp.coeFn_add (weakGrad u) (weakGrad v))).mono fun _ h ↦ by rw [h]; rfl

private theorem weakGrad_smul_ae (c : ℝ) (u : H2R4) :
    (weakGrad (c • u) : R4 → R4) =ᵐ[volume] fun x ↦ c • (weakGrad u : R4 → R4) x := by
  rw [weakGrad_smul]
  exact (ae_of_restrict_top (Lp.coeFn_smul c (weakGrad u))).mono fun _ h ↦ by rw [h]; rfl

private theorem toL2CLM_zero_ae :
    ((0 : H2R4).toL2CLM : R4 → ℝ) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
  rw [map_zero]; exact (ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)).mono fun _ h ↦ by rw [h]; simp

private theorem toL2CLM_add_ae (u v : H2R4) :
    ((u + v).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ (u.toL2CLM : R4 → ℝ) x + (v.toL2CLM : R4 → ℝ) x := by
  rw [map_add]
  exact (ae_of_restrict_top (Lp.coeFn_add u.toL2CLM v.toL2CLM)).mono fun _ h ↦ by rw [h]; rfl

private theorem toL2CLM_smul_ae (c : ℝ) (u : H2R4) :
    ((c • u).toL2CLM : R4 → ℝ) =ᵐ[volume] fun x ↦ c * (u.toL2CLM : R4 → ℝ) x := by
  rw [map_smul]
  exact (ae_of_restrict_top (Lp.coeFn_smul c u.toL2CLM)).mono fun _ h ↦ by rw [h]; rfl

/-- Ambient `L²` product Hilbert space `L²(ℝ⁴) × L²(ℝ⁴; ℝ⁴) × L²(ℝ⁴)` into which `E` embeds
isometrically via `(Δu, √a ∇u, √b u)`. -/
abbrev EnergyJetSpace :=
  WithLp 2 (Lp ℝ 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4)) ×
    WithLp 2 (Lp R4 2 (volume : Measure R4) × Lp ℝ 2 (volume : Measure R4)))

/-- The closed linear subspace of `EnergyJetSpace` consisting of weighted energy jets
`(Δu, √a ∇u, √b u)` for `u ∈ H²(ℝ⁴)`. -/
def energyJetSubmodule (a b : R4 → ℝ) : Submodule ℝ EnergyJetSpace where
  carrier := {p : EnergyJetSpace | ∃ u : H2R4,
    u.laplacianCLM = WithLp.fst p ∧
    ((WithLp.fst (WithLp.snd p) : Lp R4 2 (volume : Measure R4)) : R4 → R4) =ᵐ[volume]
      (fun x : R4 ↦ √(a x) • (weakGrad u : R4 → R4) x) ∧
    ((WithLp.snd (WithLp.snd p) : Lp ℝ 2 (volume : Measure R4)) : R4 → ℝ) =ᵐ[volume]
      (fun x : R4 ↦ √(b x) * u.toL2CLM x)}
  zero_mem' := ⟨0, by rw [map_zero]; rfl, by
    filter_upwards [Lp.coeFn_zero R4 2 volume, weakGrad_zero_ae] with x h1 h2
    change ((0 : Lp R4 2 volume) : R4 → R4) x = _; rw [h1, h2]; simp, by
    filter_upwards [Lp.coeFn_zero ℝ 2 volume, toL2CLM_zero_ae] with x h1 h2
    change ((0 : Lp ℝ 2 volume) : R4 → ℝ) x = _; rw [h1, h2]; simp⟩
  add_mem' := by
    rintro p q ⟨u, hu1, hu2, hu3⟩ ⟨v, hv1, hv2, hv3⟩
    refine ⟨u + v, by rw [map_add, hu1, hv1]; rfl, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (WithLp.fst (WithLp.snd p)) (WithLp.fst (WithLp.snd q)),
        hu2, hv2, weakGrad_add_ae u v] with x hadd hpu hqv huv
      change (WithLp.fst (WithLp.snd p) + WithLp.fst (WithLp.snd q) : Lp R4 2 volume) x = _
      rw [hadd, Pi.add_apply, hpu, hqv, huv, smul_add]
    · filter_upwards [Lp.coeFn_add (WithLp.snd (WithLp.snd p)) (WithLp.snd (WithLp.snd q)),
        hu3, hv3, toL2CLM_add_ae u v] with x hadd hpu hqv huv
      change (WithLp.snd (WithLp.snd p) + WithLp.snd (WithLp.snd q) : Lp ℝ 2 volume) x = _
      rw [hadd, Pi.add_apply, hpu, hqv, huv, mul_add]
  smul_mem' := by
    rintro c p ⟨u, hu1, hu2, hu3⟩
    refine ⟨c • u, by rw [map_smul, hu1]; rfl, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c (WithLp.fst (WithLp.snd p)), hu2, weakGrad_smul_ae c u]
        with x hsm hpu hcu
      change (c • WithLp.fst (WithLp.snd p) : Lp R4 2 volume) x = _
      rw [hsm, Pi.smul_apply, hpu, hcu, smul_comm]
    · filter_upwards [Lp.coeFn_smul c (WithLp.snd (WithLp.snd p)), hu3, toL2CLM_smul_ae c u]
        with x hsm hpu hcu
      change (c • WithLp.snd (WithLp.snd p) : Lp ℝ 2 volume) x = _
      rw [hsm, Pi.smul_apply, smul_eq_mul, hpu, hcu]; ring

/-- The weighted Sobolev Hilbert space `E` (eqs. (1.15)–(1.16)) equipped with the
inner product `⟪u, v⟫_E = ∫_{ℝ⁴} (Δu Δv + a(x) ⟪∇u, ∇v⟫ + b(x) u v) dx`. -/
structure EnergySpace (a b : R4 → ℝ) where
  /-- Underlying weighted energy jet in `energyJetSubmodule a b`. -/
  toJet : ↥(energyJetSubmodule a b)

namespace EnergySpace

instance {a b : R4 → ℝ} : Zero (EnergySpace a b) := ⟨⟨0⟩⟩
instance {a b : R4 → ℝ} : Add (EnergySpace a b) := ⟨fun u v ↦ ⟨u.toJet + v.toJet⟩⟩
instance {a b : R4 → ℝ} : Neg (EnergySpace a b) := ⟨fun u ↦ ⟨-u.toJet⟩⟩
instance {a b : R4 → ℝ} : Sub (EnergySpace a b) := ⟨fun u v ↦ ⟨u.toJet - v.toJet⟩⟩
instance {a b : R4 → ℝ} : SMul ℕ (EnergySpace a b) := ⟨fun n u ↦ ⟨n • u.toJet⟩⟩
instance {a b : R4 → ℝ} : SMul ℤ (EnergySpace a b) := ⟨fun n u ↦ ⟨n • u.toJet⟩⟩
instance {a b : R4 → ℝ} : SMul ℝ (EnergySpace a b) := ⟨fun r u ↦ ⟨r • u.toJet⟩⟩

instance {a b : R4 → ℝ} : AddCommGroup (EnergySpace a b) :=
  Function.Injective.addCommGroup EnergySpace.toJet
    (fun u v h ↦ by cases u; cases v; exact congrArg EnergySpace.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {a b : R4 → ℝ} : Module ℝ (EnergySpace a b) :=
  Function.Injective.module ℝ
    ({ toFun := EnergySpace.toJet, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      EnergySpace a b →+ ↥(energyJetSubmodule a b))
    (fun u v h ↦ by cases u; cases v; exact congrArg EnergySpace.mk h) (fun _ _ ↦ rfl)

instance {a b : R4 → ℝ} : NormedAddCommGroup (EnergySpace a b) :=
  NormedAddCommGroup.induced (EnergySpace a b) ↥(energyJetSubmodule a b)
    ({ toFun := EnergySpace.toJet, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      EnergySpace a b →+ ↥(energyJetSubmodule a b))
    (fun u v h ↦ by cases u; cases v; exact congrArg EnergySpace.mk h)

instance {a b : R4 → ℝ} : Inner ℝ (EnergySpace a b) := ⟨fun u v ↦ ⟪u.toJet, v.toJet⟫_ℝ⟩

private theorem norm_eq_toJet {a b : R4 → ℝ} (u : EnergySpace a b) : ‖u‖ = ‖u.toJet‖ := rfl

private theorem inner_eq_toJet {a b : R4 → ℝ} (u v : EnergySpace a b) :
    ⟪u, v⟫_ℝ = ⟪u.toJet, v.toJet⟫_ℝ := rfl

instance {a b : R4 → ℝ} : InnerProductSpace ℝ (EnergySpace a b) where
  norm_smul_le r u := by
    rw [norm_eq_toJet, norm_eq_toJet]
    exact norm_smul_le r u.toJet
  norm_sq_eq_re_inner u := by
    rw [norm_eq_toJet, inner_eq_toJet]
    exact norm_sq_eq_re_inner (𝕜 := ℝ) u.toJet
  conj_inner_symm u v := by
    rw [inner_eq_toJet, inner_eq_toJet]
    exact inner_conj_symm u.toJet v.toJet
  add_left u v w := by
    rw [inner_eq_toJet, inner_eq_toJet, inner_eq_toJet]
    exact inner_add_left u.toJet v.toJet w.toJet
  smul_left u v r := by
    rw [inner_eq_toJet, inner_eq_toJet]
    exact inner_smul_left u.toJet v.toJet r

/-- Underlying `H²(ℝ⁴)` element of `u : EnergySpace a b`. -/
def toH2 {a b : R4 → ℝ} (u : EnergySpace a b) : H2R4 := u.toJet.2.choose

private theorem laplacian_toH2 {a b : R4 → ℝ} (u : EnergySpace a b) :
    (toH2 u).laplacianCLM = WithLp.fst u.toJet.1 := u.toJet.2.choose_spec.1

private theorem weightedGrad_ae {a b : R4 → ℝ} (u : EnergySpace a b) :
    ((WithLp.fst (WithLp.snd u.toJet.1) : Lp R4 2 volume) : R4 → R4) =ᵐ[volume]
      fun x : R4 ↦ √(a x) • (weakGrad (toH2 u) : R4 → R4) x := u.toJet.2.choose_spec.2.1

private theorem weightedVal_ae {a b : R4 → ℝ} (u : EnergySpace a b) :
    ((WithLp.snd (WithLp.snd u.toJet.1) : Lp ℝ 2 volume) : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ √(b x) * (toH2 u).toL2CLM x := u.toJet.2.choose_spec.2.2

/-- Construct an element of `EnergySpace a b` from `w : H2R4` satisfying `MemEnergySpace a b w`. -/
def ofH2 {a b : R4 → ℝ} (hab : WeightAssumptions a b) (w : H2R4) (hw : MemEnergySpace a b w) :
    EnergySpace a b :=
  ⟨⟨WithLp.toLp 2 (w.laplacianCLM,
      WithLp.toLp 2 ((memLp_sqrt_grad hab hw).toLp _, (memLp_sqrt_val hab hw).toLp _)),
    ⟨w, rfl, (memLp_sqrt_grad hab hw).coeFn_toLp, (memLp_sqrt_val hab hw).coeFn_toLp⟩⟩⟩

/-- Uniqueness of the `H²(ℝ⁴)` representative under `WeightAssumptions a b`. -/
theorem toH2_eq_of_jet {a b : R4 → ℝ} (hab : WeightAssumptions a b) {u : EnergySpace a b}
    {w : H2R4}
    (hw : ((WithLp.snd (WithLp.snd u.toJet.1) : Lp ℝ 2 volume) : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ √(b x) * w.toL2CLM x) : toH2 u = w := by
  refine TauCeti.LaplacianH2Space.toL2CLM_injective (Lp.ext (ae_restrict_top_of_ae ?_))
  filter_upwards [weightedVal_ae u, hw] with x h1 h2
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (hab.pos_b x)).ne' (h1.symm.trans h2)

/-- Every `u : EnergySpace a b` satisfies `MemEnergySpace a b (toH2 u)`. -/
theorem toH2_mem {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    MemEnergySpace a b (toH2 u) := by
  refine Integrable.add ?_ ?_
  · have hm := (Lp.memLp (WithLp.fst (WithLp.snd u.toJet.1))).ae_eq (weightedGrad_ae u)
    refine ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).congr
      (Eventually.of_forall fun x ↦ ?_)
    change ‖√(a x) • (weakGrad (toH2 u) : R4 → R4) x‖ ^ 2 =
      a x * ‖(weakGrad (toH2 u) : R4 → R4) x‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hab.nonneg_a x)]
  · have hm := (Lp.memLp (WithLp.snd (WithLp.snd u.toJet.1))).ae_eq (weightedVal_ae u)
    refine ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).congr
      (Eventually.of_forall fun x ↦ ?_)
    change ‖√(b x) * (toH2 u).toL2CLM x‖ ^ 2 = b x * ((toH2 u).toL2CLM x) ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hab.nonneg_b x)]

/-- `toH2 (ofH2 hab w hw) = w`. -/
@[simp] theorem toH2_ofH2 {a b : R4 → ℝ} (hab : WeightAssumptions a b) (w : H2R4)
    (hw : MemEnergySpace a b w) : toH2 (ofH2 hab w hw) = w :=
  toH2_eq_of_jet hab (memLp_sqrt_val hab hw).coeFn_toLp

/-- Extensionality on `EnergySpace a b` via `toH2`. -/
theorem ext_toH2 {a b : R4 → ℝ} {u v : EnergySpace a b} (h : toH2 u = toH2 v) : u = v := by
  cases u with
  | mk u' =>
    cases v with
    | mk v' =>
      refine congrArg EnergySpace.mk (Subtype.ext ((WithLp.ext_iff _).2 (Prod.ext ?_
        ((WithLp.ext_iff _).2 (Prod.ext ?_ ?_)))))
      · change WithLp.fst u'.1 = WithLp.fst v'.1
        rw [← laplacian_toH2 ⟨u'⟩, ← laplacian_toH2 ⟨v'⟩, h]
      · refine Lp.ext ?_; filter_upwards [weightedGrad_ae ⟨u'⟩, weightedGrad_ae ⟨v'⟩] with x hu hv
        change ((WithLp.fst (WithLp.snd u'.1) : Lp R4 2 volume) : R4 → R4) x =
          ((WithLp.fst (WithLp.snd v'.1) : Lp R4 2 volume) : R4 → R4) x; rw [hu, hv, h]
      · refine Lp.ext ?_; filter_upwards [weightedVal_ae ⟨u'⟩, weightedVal_ae ⟨v'⟩] with x hu hv
        change ((WithLp.snd (WithLp.snd u'.1) : Lp ℝ 2 volume) : R4 → ℝ) x =
          ((WithLp.snd (WithLp.snd v'.1) : Lp ℝ 2 volume) : R4 → ℝ) x; rw [hu, hv, h]

/-- `ofH2 hab (toH2 u) (toH2_mem hab u) = u`. -/
@[simp] theorem ofH2_toH2 {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    ofH2 hab (toH2 u) (toH2_mem hab u) = u := ext_toH2 (toH2_ofH2 hab _ _)

/-- `toH2` is additive. -/
@[simp] theorem toH2_add {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    toH2 (u + v) = toH2 u + toH2 v :=
  toH2_eq_of_jet hab (by
    filter_upwards [Lp.coeFn_add (WithLp.snd (WithLp.snd u.toJet.1))
        (WithLp.snd (WithLp.snd v.toJet.1)),
      weightedVal_ae u, weightedVal_ae v, toL2CLM_add_ae (toH2 u) (toH2 v)] with x hadd hu hv huv
    change (WithLp.snd (WithLp.snd u.toJet.1) +
        WithLp.snd (WithLp.snd v.toJet.1) : Lp ℝ 2 volume) x = _
    rw [hadd, Pi.add_apply, hu, hv, huv, mul_add])

/-- `toH2` preserves real scalar multiplication. -/
@[simp] theorem toH2_smul {a b : R4 → ℝ} (hab : WeightAssumptions a b) (c : ℝ)
    (u : EnergySpace a b) : toH2 (c • u) = c • toH2 u :=
  toH2_eq_of_jet hab (by
    filter_upwards [Lp.coeFn_smul c (WithLp.snd (WithLp.snd u.toJet.1)), weightedVal_ae u,
      toL2CLM_smul_ae c (toH2 u)] with x hsm hu hcu
    change (c • WithLp.snd (WithLp.snd u.toJet.1) : Lp ℝ 2 volume) x = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hu, hcu]; ring)

private def toH2LM {a b : R4 → ℝ} (hab : WeightAssumptions a b) : EnergySpace a b →ₗ[ℝ] H2R4 where
  toFun := toH2
  map_add' := toH2_add hab
  map_smul' c u := by rw [RingHom.id_apply, toH2_smul hab]

/-- `toH2` maps `0` to `0`. -/
@[simp] theorem toH2_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    toH2 (0 : EnergySpace a b) = 0 := (toH2LM hab).map_zero

/-- `toH2` preserves negation. -/
@[simp] theorem toH2_neg {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    toH2 (-u) = -toH2 u := (toH2LM hab).map_neg u

/-- `toH2` preserves subtraction. -/
@[simp] theorem toH2_sub {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    toH2 (u - v) = toH2 u - toH2 v := (toH2LM hab).map_sub u v

private theorem inner_fst_eq_integral {a b : R4 → ℝ} (u v : EnergySpace a b) :
    ⟪(u.toJet.1).ofLp.1, (v.toJet.1).ofLp.1⟫_ℝ =
      ∫ x : R4, (toH2 u).laplacianCLM x * (toH2 v).laplacianCLM x := by
  rw [L2.inner_def]
  change (∫ x in ((⊤ : Opens R4) : Set R4),
    ⟪(WithLp.fst u.toJet.1 : Lp ℝ 2 _) x, (WithLp.fst v.toJet.1 : Lp ℝ 2 _) x⟫_ℝ) = _
  simp only [Opens.coe_top, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← laplacian_toH2 u, ← laplacian_toH2 v, RCLike.inner_apply, conj_trivial]; ring

private theorem inner_snd_fst_eq_integral {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (u v : EnergySpace a b) :
    ⟪(u.toJet.1).ofLp.2.ofLp.1, (v.toJet.1).ofLp.2.ofLp.1⟫_ℝ =
      ∫ x : R4,
        a x * inner ℝ ((weakGrad (toH2 u) : R4 → R4) x) ((weakGrad (toH2 v) : R4 → R4) x) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [weightedGrad_ae u, weightedGrad_ae v] with x hu hv
  change ⟪((WithLp.fst (WithLp.snd u.toJet.1) : Lp R4 2 volume) : R4 → R4) x,
    ((WithLp.fst (WithLp.snd v.toJet.1) : Lp R4 2 volume) : R4 → R4) x⟫_ℝ = _
  rw [hu, hv, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (hab.nonneg_a x)]

private theorem inner_snd_snd_eq_integral {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (u v : EnergySpace a b) :
    ⟪(u.toJet.1).ofLp.2.ofLp.2, (v.toJet.1).ofLp.2.ofLp.2⟫_ℝ =
      ∫ x : R4, b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [weightedVal_ae u, weightedVal_ae v] with x hu hv
  change ⟪((WithLp.snd (WithLp.snd u.toJet.1) : Lp ℝ 2 volume) : R4 → ℝ) x,
    ((WithLp.snd (WithLp.snd v.toJet.1) : Lp ℝ 2 volume) : R4 → ℝ) x⟫_ℝ = _
  rw [hu, hv, RCLike.inner_apply, conj_trivial]
  calc (√(b x) * (toH2 v).toL2CLM x) * (√(b x) * (toH2 u).toL2CLM x)
      = (√(b x) * √(b x)) * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x := by ring
    _ = b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x := by rw [Real.mul_self_sqrt (hab.nonneg_b x)]

/-- Integral formula (eq. (1.16)) for the inner product on `EnergySpace a b`. -/
theorem inner_eq_integral {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    ⟪u, v⟫_ℝ = ∫ x : R4,
      ((toH2 u).laplacianCLM x * (toH2 v).laplacianCLM x +
        a x * inner ℝ ((weakGrad (toH2 u) : R4 → R4) x) ((weakGrad (toH2 v) : R4 → R4) x) +
        b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x) := by
  have h1 : Integrable (fun x : R4 ↦ (toH2 u).laplacianCLM x * (toH2 v).laplacianCLM x) volume :=
    (integrable_of_restrict_top (L2.integrable_inner (WithLp.fst u.toJet.1)
      (WithLp.fst v.toJet.1))).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [← laplacian_toH2 u, ← laplacian_toH2 v, RCLike.inner_apply, conj_trivial]; ring)
  have h2 : Integrable (fun x : R4 ↦
      a x * inner ℝ ((weakGrad (toH2 u) : R4 → R4) x) ((weakGrad (toH2 v) : R4 → R4) x))
      volume := by
    refine (L2.integrable_inner (WithLp.fst (WithLp.snd u.toJet.1))
      (WithLp.fst (WithLp.snd v.toJet.1))).congr ?_
    filter_upwards [weightedGrad_ae u, weightedGrad_ae v] with x hu hv
    rw [hu, hv, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (hab.nonneg_a x)]
  have h3 : Integrable (fun x : R4 ↦ b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x) volume := by
    refine (L2.integrable_inner (WithLp.snd (WithLp.snd u.toJet.1))
      (WithLp.snd (WithLp.snd v.toJet.1))).congr ?_
    filter_upwards [weightedVal_ae u, weightedVal_ae v] with x hu hv
    rw [hu, hv, RCLike.inner_apply, conj_trivial]
    calc (√(b x) * (toH2 v).toL2CLM x) * (√(b x) * (toH2 u).toL2CLM x)
        = (√(b x) * √(b x)) * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x := by ring
      _ = b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x := by
          rw [Real.mul_self_sqrt (hab.nonneg_b x)]
  have h23 : Integrable (fun x : R4 ↦
      a x * inner ℝ ((weakGrad (toH2 u) : R4 → R4) x) ((weakGrad (toH2 v) : R4 → R4) x) +
        b x * (toH2 u).toL2CLM x * (toH2 v).toL2CLM x) volume := h2.add h3
  change ⟪u.toJet, v.toJet⟫_ℝ = _
  rw [Submodule.coe_inner, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    inner_fst_eq_integral u v, inner_snd_fst_eq_integral hab u v, inner_snd_snd_eq_integral hab u v,
    ← integral_add h2 h3, ← integral_add h1 h23]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- Squared norm formula (eq. (1.16)) on `EnergySpace a b`. -/
theorem norm_sq_eq_integral {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    ‖u‖ ^ 2 = ∫ x : R4,
      (((toH2 u).laplacianCLM x) ^ 2 + a x * ‖(weakGrad (toH2 u) : R4 → R4) x‖ ^ 2 +
        b x * ((toH2 u).toL2CLM x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral hab]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_self_eq_norm_sq]; ring

private theorem norm_toH2_le_of_lower_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (hlow : ∀ x : R4, b₀ ≤ b x) (u : EnergySpace a b) :
    ‖toH2 u‖ ≤ √(max 1 b₀⁻¹) * ‖u‖ := by
  have hL2 : b₀ * ‖(toH2 u).toL2CLM‖ ^ 2 ≤ ‖WithLp.snd (WithLp.snd u.toJet.1)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, ← integral_const_mul]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_mono_ae
      ((integrable_of_restrict_top (L2.integrable_inner (toH2 u).toL2CLM
        (toH2 u).toL2CLM)).const_mul b₀)
      (L2.integrable_inner (WithLp.snd (WithLp.snd u.toJet.1))
        (WithLp.snd (WithLp.snd u.toJet.1))) ?_
    filter_upwards [weightedVal_ae u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial]
    calc b₀ * ((toH2 u).toL2CLM x * (toH2 u).toL2CLM x)
        = (b₀ * ((toH2 u).toL2CLM x) ^ 2) := by ring
      _ ≤ b x * ((toH2 u).toL2CLM x) ^ 2 := mul_le_mul_of_nonneg_right (hlow x) (sq_nonneg _)
      _ = (√(b x) * √(b x)) * ((toH2 u).toL2CLM x) ^ 2 := by
          rw [Real.mul_self_sqrt (hab.nonneg_b x)]
      _ = (√(b x) * (toH2 u).toL2CLM x) * (√(b x) * (toH2 u).toL2CLM x) := by ring
  have hL2' : ‖(toH2 u).toL2CLM‖ ^ 2 ≤ b₀⁻¹ * ‖WithLp.snd (WithLp.snd u.toJet.1)‖ ^ 2 := by
    have h := div_le_div_of_nonneg_right hL2 hb₀.le
    rwa [mul_div_cancel_left₀ _ hb₀.ne', div_eq_inv_mul] at h
  set n1 : ℝ := ‖WithLp.fst u.toJet.1‖ ^ 2
  set n2 : ℝ := ‖WithLp.fst (WithLp.snd u.toJet.1)‖ ^ 2
  set n3 : ℝ := ‖WithLp.snd (WithLp.snd u.toJet.1)‖ ^ 2
  set c : ℝ := max 1 b₀⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : b₀⁻¹ ≤ c := le_max_right _ _
  have hjet : ‖u‖ ^ 2 = n1 + (n2 + n3) := by
    rw [norm_eq_toJet]
    change ‖u.toJet.1‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2 u.toJet.1, WithLp.prod_norm_sq_eq_of_L2 (WithLp.snd u.toJet.1)]
  have h1 : ‖(toH2 u).laplacianCLM‖ ^ 2 ≤ c * n1 := by
    rw [laplacian_toH2]; exact le_mul_of_one_le_left (sq_nonneg _) hc1
  have h2 : 0 ≤ c * n2 := mul_nonneg (zero_le_one.trans hc1) (sq_nonneg _)
  have h3 : ‖(toH2 u).toL2CLM‖ ^ 2 ≤ c * n3 :=
    hL2'.trans (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))
  have hsq : ‖toH2 u‖ ^ 2 ≤ (√c * ‖u‖) ^ 2 := by
    rw [TauCeti.LaplacianH2Space.norm_sq_eq, mul_pow, Real.sq_sqrt (zero_le_one.trans hc1), hjet]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Continuous linear inclusion `EnergySpace a b →L[ℝ] H2R4`. -/
def toH2CLM {a b : R4 → ℝ} (hab : WeightAssumptions a b) : EnergySpace a b →L[ℝ] H2R4 :=
  let hb_ex : ∃ b₀ > 0, ∀ x : R4, b₀ ≤ b x := by
    obtain ⟨_, _, b₀, hb₀, hlow⟩ := hab.lower_bounds; exact ⟨b₀, hb₀, fun x ↦ (hlow x).2⟩
  (toH2LM hab).mkContinuous √(max 1 (Classical.choose hb_ex)⁻¹)
    (norm_toH2_le_of_lower_bound hab (Classical.choose_spec hb_ex).1
      (Classical.choose_spec hb_ex).2)

/-- Evaluating `toH2CLM` yields `toH2`. -/
@[simp] theorem toH2CLM_apply {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    toH2CLM hab u = toH2 u := by rfl

/-- Completeness of the weighted Hilbert space `EnergySpace a b` under `WeightAssumptions a b`. -/
theorem completeSpace {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    CompleteSpace (EnergySpace a b) := by
  have hclosed : IsClosed (energyJetSubmodule a b : Set EnergyJetSpace) := by
    rw [← isSeqClosed_iff_isClosed]; intro pn p hmem hlim
    let un : ℕ → EnergySpace a b := fun n ↦ ⟨⟨pn n, hmem n⟩⟩
    have hun_cauchy : CauchySeq un :=
      Metric.cauchySeq_iff.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
        exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
    have hlap_lim : Tendsto (fun n ↦ (toH2 (un n)).laplacianCLM) atTop (𝓝 (WithLp.fst p)) :=
      (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst.tendsto p).comp hlim).congr
        fun n ↦ (laplacian_toH2 (un n)).symm
    have hgrad_lim : Tendsto (fun n ↦ WithLp.fst (WithLp.snd (pn n))) atTop
        (𝓝 (WithLp.fst (WithLp.snd p))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst.tendsto (WithLp.snd p)).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd.tendsto p).comp hlim)
    have hval_lim : Tendsto (fun n ↦ WithLp.snd (WithLp.snd (pn n))) atTop
        (𝓝 (WithLp.snd (WithLp.snd p))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd.tendsto (WithLp.snd p)).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd.tendsto p).comp hlim)
    obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete
      ((toH2CLM hab).lipschitzWith.cauchySeq_comp hun_cauchy)
    obtain ⟨ns, hns, hns_g⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((weakGradL.continuous.tendsto u).comp hu_lim)).exists_seq_tendsto_ae
    obtain ⟨ms, hms, hms_v⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((TauCeti.LaplacianH2Space.toL2CLM.continuous.tendsto u).comp hu_lim).comp
        hns.tendsto_atTop)).exists_seq_tendsto_ae
    obtain ⟨ks, hks, hks_wg⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((hgrad_lim.comp hns.tendsto_atTop).comp hms.tendsto_atTop)).exists_seq_tendsto_ae
    obtain ⟨ls, hls, hls_wv⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((hval_lim.comp hns.tendsto_atTop).comp hms.tendsto_atTop).comp
        hks.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨u, tendsto_nhds_unique
      ((TauCeti.LaplacianH2Space.laplacianCLM.continuous.tendsto u).comp hu_lim) hlap_lim, ?_, ?_⟩
    · have hns_g' : ∀ᵐ x ∂volume, Tendsto (fun i ↦ (weakGrad (toH2 (un (ns i))) : R4 → R4) x) atTop
          (𝓝 ((weakGrad u : R4 → R4) x)) := by
        filter_upwards [ae_of_restrict_top hns_g] with x hx
        simpa only [Function.comp_apply, weakGradL_apply, toH2CLM_apply] using hx
      filter_upwards [hks_wg,
        ((hns_g'.mono fun x hx ↦ (hx.comp hms.tendsto_atTop).comp hks.tendsto_atTop).mono
          fun x hx ↦ hx.comp hls.tendsto_atTop),
        ae_all_iff.2 fun j ↦ weightedGrad_ae (un (ns (ms (ks (ls j)))))] with x h1 h2 h3
      exact tendsto_nhds_unique ((h1.comp hls.tendsto_atTop).congr fun j ↦ h3 j)
        (tendsto_const_nhds.smul h2)
    · have hms_v' : ∀ᵐ x ∂volume, Tendsto (fun i ↦ ((toH2 (un (ns (ms i)))).toL2CLM : R4 → ℝ) x)
          atTop (𝓝 ((u.toL2CLM : R4 → ℝ) x)) := ae_of_restrict_top hms_v
      filter_upwards [hls_wv,
        ((hms_v'.mono fun x hx ↦ hx.comp hks.tendsto_atTop).mono
          fun x hx ↦ hx.comp hls.tendsto_atTop),
        ae_all_iff.2 fun j ↦ weightedVal_ae (un (ns (ms (ks (ls j)))))] with x h1 h2 h3
      exact tendsto_nhds_unique (h1.congr fun j ↦ h3 j) (tendsto_const_nhds.mul h2)
  have hc : CompleteSpace ↥(energyJetSubmodule a b) := hclosed.completeSpace_coe
  let e : EnergySpace a b ≃ᵢ ↥(energyJetSubmodule a b) :=
    { toFun := EnergySpace.toJet
      invFun := EnergySpace.mk
      left_inv := fun u ↦ by cases u; rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := fun _ _ ↦ rfl }
  exact (e.completeSpace_iff).2 hc

private theorem testFunction_toL2CLM_ae (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    ((⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : H2R4).toL2CLM : R4 → ℝ)
      =ᵐ[volume] (φ : R4 → ℝ) := by
  refine ae_of_restrict_top ?_; rw [TauCeti.LaplacianH2Space.toL2CLM_apply]
  change (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
    R4 → ℝ) =ᵐ[_] (φ : R4 → ℝ)
  rw [TauCeti.Wkp.value_ofTestFunctionₗ]; exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ

private theorem testFunction_weakGrad_ae (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    (weakGrad ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : R4 → R4)
      =ᵐ[volume] gradient (φ : R4 → ℝ) := by
  refine ae_of_restrict_top ?_; rw [weakGrad_def]
  have h1 : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) =
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ :=
    TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ
  have h2 : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) =
      TauCeti.gradientTestFunctionLp 2 φ := by
    rw [h1, TauCeti.Wkp.ofTestFunctionₗ_one]; exact TauCeti.W1p.gradient_ofTestFunctionₗ φ
  exact (Lp.ext_iff.1 h2).trans (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)

/-- Every compactly supported smooth test function `φ ∈ C_c^∞(ℝ⁴)` induces an element of
`EnergySpace a b` whenever `WeightAssumptions a b` holds. -/
def ofTestFunction {a b : R4 → ℝ} (hab : WeightAssumptions a b) (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    EnergySpace a b :=
  let w : H2R4 := ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩
  ofH2 hab w (by
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : R4)
    let R : ℝ := max R₀ 1
    have hphi0 : ∀ x : R4, x ∉ closedBall (0 : R4) R → (φ : R4 → ℝ) x = 0 := fun x hx ↦ by
      by_contra hne
      exact hx (closedBall_subset_closedBall (le_max_left R₀ 1)
        (hR₀ (subset_tsupport _ (Function.mem_support.2 hne))))
    obtain ⟨Ca, hCa⟩ :=
      (isCompact_closedBall (0 : R4) R).bddAbove_image hab.continuous_a.continuousOn
    obtain ⟨Cb, hCb⟩ :=
      (isCompact_closedBall (0 : R4) R).bddAbove_image hab.continuous_b.continuousOn
    have hgrad_zero : ∀ x : R4, x ∉ closedBall (0 : R4) R → gradient (φ : R4 → ℝ) x = 0 := by
      intro x hx
      have hev : (φ : R4 → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hx] with y hy; exact hphi0 y hy
      rw [gradient, hev.fderiv_eq]; simp
    have hmeas : AEStronglyMeasurable
        (fun x : R4 ↦ a x * ‖(weakGrad w : R4 → R4) x‖ ^ 2 + b x * (w.toL2CLM x) ^ 2) volume :=
      (hab.continuous_a.aestronglyMeasurable.mul
        ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).norm.pow 2)).add
        (hab.continuous_b.aestronglyMeasurable.mul
          ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2))
    refine ((integrable_of_restrict_top ((Lp.memLp (weakGrad w)).norm.integrable_sq.const_mul
        (max Ca 0))).add
      (integrable_of_restrict_top ((Lp.memLp w.toL2CLM).norm.integrable_sq.const_mul
        (max Cb 0)))).mono' hmeas ?_
    filter_upwards [testFunction_toL2CLM_ae φ, testFunction_weakGrad_ae φ] with x hvx hgx
    rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (hab.nonneg_a x) (sq_nonneg _))
      (mul_nonneg (hab.nonneg_b x) (sq_nonneg _)))]
    by_cases hx : x ∈ closedBall (0 : R4) R
    · have hv_sq : (w.toL2CLM x) ^ 2 = ‖w.toL2CLM x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hv_sq]
      exact add_le_add
        (mul_le_mul_of_nonneg_right ((hCa ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ((hCb ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _))
    · have hgx0 : (weakGrad w : R4 → R4) x = 0 := hgx.trans (hgrad_zero x hx)
      have hvx0 : w.toL2CLM x = 0 := hvx.trans (hphi0 x hx)
      rw [hgx0, hvx0]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        (mul_nonneg (le_max_right _ _) (sq_nonneg _)))

/-- `EnergySpace a b` is nontrivial under `WeightAssumptions a b`. -/
theorem nontrivial {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    Nontrivial (EnergySpace a b) := by
  let B : ContDiffBump (0 : R4) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens R4), ℝ) := ⟨B, B.contDiff, B.hasCompactSupport, fun _ _ ↦ trivial⟩
  refine ⟨⟨ofTestFunction hab φ, 0, fun h0 ↦ ?_⟩⟩
  have hw0 : (toH2 (ofTestFunction hab φ)).toL2CLM = 0 := by rw [h0, toH2_zero hab, map_zero]
  have hval_ae : ((toH2 (ofTestFunction hab φ)).toL2CLM : R4 → ℝ) =ᵐ[volume] (φ : R4 → ℝ) := by
    rw [ofTestFunction, toH2_ofH2]; exact testFunction_toL2CLM_ae φ
  have hphi_ae : (φ : R4 → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hval_ae, ae_of_restrict_top (Lp.coeFn_zero ℝ 2
      ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4)))] with x hx h0x
    rw [← hx, hw0, h0x]
  have hsub : ball (0 : R4) 1 ⊆ {x : R4 | (φ : R4 → ℝ) x ≠ 0} := fun x hx ↦ by
    have hBx : B x = 1 := B.one_of_mem_closedBall (ball_subset_closedBall hx)
    change B x ≠ 0; rw [hBx]; exact one_ne_zero
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    (measure_mono_null hsub (ae_iff.1 hphi_ae))

end EnergySpace

end Papers.arxiv_1105_1528

end
