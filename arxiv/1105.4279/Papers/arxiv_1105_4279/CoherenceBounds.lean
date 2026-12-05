module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1105_4279.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fundamental Limits on Worst-Case Coherence (`arXiv:1105.4279v1`, Section III)

This module formalizes Section III (*"Fundamental limits on worst-case coherence"*, lines 610–663)
of Dustin G. Mixon, Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and Sparse Signal
Processing"* (ISIT 2011, `arXiv:1105.4279v1`), proving Theorems 6, 7, and 8 and their corollaries
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem 5 (the
Welch bound `welch_bound`) is proved in `Papers.«arxiv-1105.4279».Defs`.

## Main declarations

* `Papers.«arxiv-1105.4279».complex_worstCaseCoherence_bound`: Theorem 6
  (`μ_F ≥ 1 - 2 N^(-1/(M-1))`) for any unit norm frame over an `RCLike` field `𝕜` (in particular
  `ℝ` or `ℂ`).
* `Papers.«arxiv-1105.4279».tendsto_complex_worstCaseCoherence_bound`: asymptotic limit `1 - 2 / a`
  of the Theorem 6 lower bound when `N(M) = Θ(a^M)`.
* `Papers.«arxiv-1105.4279».real_worstCaseCoherence_bound`: Theorem 7 (real worst-case coherence
  bound, Equation (4)).
* `Papers.«arxiv-1105.4279».real_worstCaseCoherence_bound_of_card_eq_two` and
  `Papers.«arxiv-1105.4279».exists_real_two_dim_unitNormFrame_worstCaseCoherence_eq`:
  specialization of Theorem 7 to `M = 2` (`μ_F ≥ cos (π / N)`) and tightness for every `N ≥ 2`.
* `Papers.«arxiv-1105.4279».tendsto_real_worstCaseCoherence_bound`: asymptotic limit `cos (π / a)`
  of the Theorem 7 lower bound when `N(M) = Θ(a^M)`.
* `Papers.«arxiv-1105.4279».cos_pi_div_ge_one_sub_two_div`: comparison `cos (π / a) ≥ 1 - 2 / a`
  for `a ≥ 2` (Section III, line 646).
* `Papers.«arxiv-1105.4279».real_three_dim_worstCaseCoherence_bound`: Theorem 8
  (`μ_F ≥ 1 - 4 / N + 2 / N²` for real `3 × N` unit norm frames).
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder BigOperators
open scoped Topology

/-! ### Part 1: Cone Sectors and Cauchy–Schwarz Disjointness -/

private def coneSector {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (f : EuclideanSpace 𝕜 m) (c : ℝ) : Set (EuclideanSpace 𝕜 m) :=
  {z : EuclideanSpace 𝕜 m | ‖z‖ < 1 ∧ c * ‖z‖ < ‖⟪f, z⟫_𝕜‖}

private lemma coneSector_subset_ball {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (f : EuclideanSpace 𝕜 m) (c : ℝ) :
    coneSector f c ⊆ Metric.ball (0 : EuclideanSpace 𝕜 m) 1 := by
  intro z hz
  simp only [Metric.mem_ball, dist_zero_right]
  exact hz.1

private lemma isOpen_coneSector {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (f : EuclideanSpace 𝕜 m) (c : ℝ) :
    IsOpen (coneSector f c) := by
  have h1 : IsOpen {z : EuclideanSpace 𝕜 m | ‖z‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : EuclideanSpace 𝕜 m | c * ‖z‖ < ‖⟪f, z⟫_𝕜‖} :=
    isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_norm.comp (continuous_const.inner continuous_id))
  exact h1.inter h2

private lemma measurableSet_coneSector {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [MeasurableSpace (EuclideanSpace 𝕜 m)] [BorelSpace (EuclideanSpace 𝕜 m)]
    (f : EuclideanSpace 𝕜 m) (c : ℝ) :
    MeasurableSet (coneSector f c) :=
  (isOpen_coneSector f c).measurableSet

private lemma norm_sub_proj_sq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {f u : EuclideanSpace 𝕜 m} (hf : ‖f‖ = 1) (hu : ‖u‖ = 1) :
    ‖f - ⟪u, f⟫_𝕜 • u‖ ^ 2 = 1 - ‖⟪u, f⟫_𝕜‖ ^ 2 := by
  have hu_inner : ⟪u, u⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  have hf_inner : ⟪f, f⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hf, RCLike.ofReal_one, one_pow]
  set α : 𝕜 := ⟪u, f⟫_𝕜
  have h1 : ⟪f - α • u, f - α • u⟫_𝕜 = ((1 - ‖α‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hu_inner, hf_inner, mul_one]
    have hfu : ⟪f, u⟫_𝕜 = starRingEnd 𝕜 α := by
      dsimp [α]
      rw [← inner_conj_symm]
    have hconj1 : starRingEnd 𝕜 α * α = ((‖α‖ : 𝕜) ^ 2) := by
      rw [mul_comm, RCLike.mul_conj]
    have hconj2 : α * starRingEnd 𝕜 α = ((‖α‖ : 𝕜) ^ 2) := RCLike.mul_conj α
    rw [hfu, show ⟪u, f⟫_𝕜 = α from rfl, hconj1, hconj2]
    push_cast
    ring
  have h2 : ⟪f - α • u, f - α • u⟫_𝕜 = ((‖f - α • u‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  exact RCLike.ofReal_inj.mp (h2.symm.trans h1)

private lemma inner_sub_proj_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {f₁ f₂ u : EuclideanSpace 𝕜 m} (hu : ‖u‖ = 1) :
    ⟪f₁ - ⟪u, f₁⟫_𝕜 • u, f₂ - ⟪u, f₂⟫_𝕜 • u⟫_𝕜 =
      ⟪f₁, f₂⟫_𝕜 - starRingEnd 𝕜 ⟪u, f₁⟫_𝕜 * ⟪u, f₂⟫_𝕜 := by
  have hu_inner : ⟪u, u⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  set α : 𝕜 := ⟪u, f₁⟫_𝕜
  set β : 𝕜 := ⟪u, f₂⟫_𝕜
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, hu_inner, mul_one]
  have hf₁u : ⟪f₁, u⟫_𝕜 = starRingEnd 𝕜 α := by
    dsimp [α]
    rw [← inner_conj_symm]
  rw [hf₁u, show ⟪u, f₂⟫_𝕜 = β from rfl]
  ring

private lemma disjoint_coneSector {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {f₁ f₂ : EuclideanSpace 𝕜 m} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1)
    {μ c : ℝ} (hμ : ‖⟪f₁, f₂⟫_𝕜‖ ≤ μ) (hc : 0 ≤ c) (hμc : 1 + μ ≤ 2 * c ^ 2) :
    Disjoint (coneSector f₁ c) (coneSector f₂ c) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hz_pos : 0 < ‖z‖ := by
    by_contra hle
    have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
    have hlt := hz₁.2
    rw [hz0, mul_zero, norm_eq_zero.mp hz0, inner_zero_right, norm_zero] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  set u : EuclideanSpace 𝕜 m := (‖z‖⁻¹ : 𝕜) • z
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
  set α : 𝕜 := ⟪u, f₁⟫_𝕜
  set β : 𝕜 := ⟪u, f₂⟫_𝕜
  have hα_gt : c < ‖α‖ := by
    have h1 : ‖α‖ = ‖z‖⁻¹ * ‖⟪f₁, z⟫_𝕜‖ := by
      dsimp [α, u]
      rw [norm_inner_symm, inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hz_pos]
    rw [h1]
    exact (lt_inv_mul_iff₀ hz_pos).mpr (by linarith [hz₁.2])
  have hβ_gt : c < ‖β‖ := by
    have h1 : ‖β‖ = ‖z‖⁻¹ * ‖⟪f₂, z⟫_𝕜‖ := by
      dsimp [β, u]
      rw [norm_inner_symm, inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hz_pos]
    rw [h1]
    exact (lt_inv_mul_iff₀ hz_pos).mpr (by linarith [hz₂.2])
  set v₁ : EuclideanSpace 𝕜 m := f₁ - α • u
  set v₂ : EuclideanSpace 𝕜 m := f₂ - β • u
  have hv₁_sq : ‖v₁‖ ^ 2 < 1 - c ^ 2 := by
    rw [norm_sub_proj_sq hf₁ hu]
    nlinarith
  have hv₂_sq : ‖v₂‖ ^ 2 < 1 - c ^ 2 := by
    rw [norm_sub_proj_sq hf₂ hu]
    nlinarith
  have hc1_nonneg : 0 ≤ 1 - c ^ 2 := le_trans (sq_nonneg ‖v₁‖) hv₁_sq.le
  have hv_mul : ‖v₁‖ * ‖v₂‖ ≤ 1 - c ^ 2 := by
    have hsq : (‖v₁‖ * ‖v₂‖) ^ 2 ≤ (1 - c ^ 2) ^ 2 := by
      calc (‖v₁‖ * ‖v₂‖) ^ 2 = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (1 - c ^ 2) * (1 - c ^ 2) :=
          mul_le_mul hv₁_sq.le hv₂_sq.le (sq_nonneg _) hc1_nonneg
        _ = (1 - c ^ 2) ^ 2 := (sq _).symm
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc1_nonneg).mp hsq
  have hprod_gt : c ^ 2 < ‖α‖ * ‖β‖ := by
    calc c ^ 2 = c * c := sq c
      _ < ‖α‖ * ‖β‖ := mul_lt_mul'' hα_gt hβ_gt hc hc
  have hprod_le : ‖α‖ * ‖β‖ ≤ μ + (1 - c ^ 2) := by
    have heq : starRingEnd 𝕜 α * β = ⟪f₁, f₂⟫_𝕜 - ⟪v₁, v₂⟫_𝕜 := by
      have h := inner_sub_proj_eq (f₁ := f₁) (f₂ := f₂) hu
      dsimp [v₁, v₂, α, β] at h ⊢
      rw [h]
      ring
    calc ‖α‖ * ‖β‖ = ‖starRingEnd 𝕜 α * β‖ := by rw [norm_mul, RCLike.norm_conj]
      _ = ‖⟪f₁, f₂⟫_𝕜 - ⟪v₁, v₂⟫_𝕜‖ := by rw [heq]
      _ ≤ ‖⟪f₁, f₂⟫_𝕜‖ + ‖⟪v₁, v₂⟫_𝕜‖ := norm_sub_le _ _
      _ ≤ μ + ‖v₁‖ * ‖v₂‖ := add_le_add hμ (norm_inner_le_norm v₁ v₂)
      _ ≤ μ + (1 - c ^ 2) := add_le_add_right hv_mul μ
  linarith

/-! ### Part 2: Orthogonal Decomposition and Fiber-Ball Volume Formula -/

private noncomputable def euclideanSpaceUnitEquiv (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 Unit ≃ₗᵢ[𝕜] 𝕜 where
  toFun x := x.ofLp ()
  invFun a := WithLp.toLp 2 (fun _ : Unit ↦ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext ⟨⟩
    rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖x.ofLp ()‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp

private noncomputable def fiberRadius {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : ℝ) (u : 𝕜) : ℝ :=
  min (Real.sqrt (1 - ‖u‖ ^ 2)) (Real.sqrt (1 - c ^ 2) / c * ‖u‖)

private def fiberBallSet (𝕜 : Type*) [NormedAddCommGroup 𝕜] (d : ℕ) (c : ℝ) :
    Set (𝕜 × EuclideanSpace 𝕜 (Fin d)) :=
  {p : 𝕜 × EuclideanSpace 𝕜 (Fin d) | ‖p.2‖ < fiberRadius c p.1}

private lemma continuous_fiberRadius {𝕜 : Type*} [NormedAddCommGroup 𝕜] (c : ℝ) :
    Continuous (fiberRadius (𝕜 := 𝕜) c) := by
  unfold fiberRadius
  refine Continuous.min ?_ ?_
  · exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  · exact continuous_const.mul continuous_norm

private lemma measurableSet_fiberBallSet (𝕜 : Type*) [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (d : ℕ) (c : ℝ) :
    MeasurableSet (fiberBallSet 𝕜 d c) := by
  have hopen : IsOpen (fiberBallSet 𝕜 d c) :=
    isOpen_lt (continuous_norm.comp continuous_snd)
      ((continuous_fiberRadius c).comp continuous_fst)
  exact hopen.measurableSet

private lemma mem_fiberBallSet_iff {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1) (u : 𝕜) (v : EuclideanSpace 𝕜 (Fin d)) :
    (u, v) ∈ fiberBallSet 𝕜 d c ↔
      ‖u‖ ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) < ‖u‖ := by
  simp only [fiberBallSet, fiberRadius, Set.mem_ofPred_eq, lt_min_iff]
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h1 : ‖v‖ < Real.sqrt (1 - ‖u‖ ^ 2) ↔ ‖u‖ ^ 2 + ‖v‖ ^ 2 < 1 := by
    rw [Real.lt_sqrt (norm_nonneg v)]
    constructor <;> intro h <;> linarith
  have h2 : ‖v‖ < Real.sqrt (1 - c ^ 2) / c * ‖u‖ ↔
      c * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) < ‖u‖ := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc_pos]
    have hlhs_nonneg : 0 ≤ ‖v‖ * c := mul_nonneg (norm_nonneg v) hc_pos.le
    have hrhs_nonneg : 0 ≤ Real.sqrt (1 - c ^ 2) * ‖u‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
    rw [← sq_lt_sq₀ hlhs_nonneg hrhs_nonneg, mul_pow, mul_pow, Real.sq_sqrt hc1]
    have hclhs_nonneg : 0 ≤ c * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
      mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
    rw [← sq_lt_sq₀ hclhs_nonneg (norm_nonneg u), mul_pow,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

private lemma exists_unit_prod_isometry {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {d : ℕ} (hm : Fintype.card m = d + 1)
    {f : EuclideanSpace 𝕜 m} (hf : ‖f‖ = 1) :
    ∃ Ψ : EuclideanSpace 𝕜 m ≃ₗᵢ[𝕜] WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin d)),
      ∀ z : EuclideanSpace 𝕜 m, (WithLp.ofLp (Ψ z)).1 = ⟪f, z⟫_𝕜 := by
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card (Unit ⊕ Fin d) := by
    rw [finrank_euclideanSpace, hm, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      add_comm]
  set s : Set (Unit ⊕ Fin d) := {Sum.inl ()}
  set v : Unit ⊕ Fin d → EuclideanSpace 𝕜 m := fun _ ↦ f
  have hv : Orthonormal 𝕜 (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = Sum.inl () := Set.mem_singleton_iff.mp hi
    have hj' : j = Sum.inl () := Set.mem_singleton_iff.mp hj
    subst hi' hj'
    simp [v, inner_self_eq_norm_sq_to_K, hf]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  have hb0 : b (Sum.inl ()) = f := hb (Sum.inl ()) (Set.mem_singleton _)
  let e₂ : EuclideanSpace 𝕜 (Unit ⊕ Fin d) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 Unit × EuclideanSpace 𝕜 (Fin d)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Unit ⊕ Fin d ↦ 𝕜)
  let e₃ : WithLp 2 (EuclideanSpace 𝕜 Unit × EuclideanSpace 𝕜 (Fin d)) ≃ₗᵢ[𝕜]
      WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin d)) :=
    LinearIsometryEquiv.withLpProdCongr 2 (euclideanSpaceUnitEquiv 𝕜) (.refl 𝕜 _)
  refine ⟨b.repr.trans (e₂.trans e₃), fun z ↦ ?_⟩
  change (b.repr z).ofLp (Sum.inl ()) = ⟪f, z⟫_𝕜
  rw [OrthonormalBasis.repr_apply_apply, hb0]

private lemma volume_coneSector_eq {𝕜 m : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [FiniteDimensional ℝ 𝕜] [Fintype m]
    {d : ℕ} (hm : Fintype.card m = d + 1)
    {f : EuclideanSpace 𝕜 m} (hf : ‖f‖ = 1) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    volume (coneSector f c) =
      ∫⁻ u : 𝕜, volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume := by
  obtain ⟨Ψ, hΨ⟩ := exists_unit_prod_isometry hm hf
  let Ψℝ : EuclideanSpace 𝕜 m ≃ₗᵢ[ℝ] WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin d)) :=
    { Ψ.toLinearEquiv.restrictScalars ℝ with norm_map' := Ψ.norm_map }
  let Φ : EuclideanSpace 𝕜 m → 𝕜 × EuclideanSpace 𝕜 (Fin d) :=
    fun z ↦ WithLp.ofLp (Ψℝ z)
  have hmp : MeasurePreserving Φ volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp 𝕜 (EuclideanSpace 𝕜 (Fin d))).comp Ψℝ.measurePreserving
  have hpre : Φ ⁻¹' (fiberBallSet 𝕜 d c) = coneSector f c := by
    ext z
    change (WithLp.ofLp (Ψ z)) ∈ fiberBallSet 𝕜 d c ↔ z ∈ coneSector f c
    have hnorm_sq : ‖z‖ ^ 2 = ‖(WithLp.ofLp (Ψ z)).1‖ ^ 2 + ‖(WithLp.ofLp (Ψ z)).2‖ ^ 2 := by
      rw [← Ψ.norm_map z, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hnorm : Real.sqrt (‖(WithLp.ofLp (Ψ z)).1‖ ^ 2 + ‖(WithLp.ofLp (Ψ z)).2‖ ^ 2) = ‖z‖ := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg z)]
    rw [mem_fiberBallSet_iff hc_pos hc_le, hnorm, ← hnorm_sq, hΨ z, coneSector, Set.mem_ofPred_eq]
    refine and_congr ?_ Iff.rfl
    rw [sq_lt_one_iff₀ (norm_nonneg z)]
  rw [← hpre, hmp.measure_preimage (measurableSet_fiberBallSet 𝕜 d c).nullMeasurableSet,
    Measure.prod_apply (measurableSet_fiberBallSet 𝕜 d c)]
  refine lintegral_congr fun u ↦ ?_
  congr 1
  ext v
  simp [fiberBallSet, Metric.mem_ball, dist_zero_right]

private lemma card_mul_setIntegral_le_ball_volume {𝕜 m n : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [FiniteDimensional ℝ 𝕜]
    [Fintype m] [Fintype n]
    {d : ℕ} (hm : Fintype.card m = d + 1) (hd : 0 < d)
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) (hμc : 1 + worstCaseCoherence F ≤ 2 * c ^ 2)
    {A : Set 𝕜} (hA : MeasurableSet A) {g : 𝕜 → ℝ} (hg_int : IntegrableOn g A volume)
    (hg_nonneg : ∀ u ∈ A, 0 ≤ g u)
    (hR_nonneg : ∀ u ∈ A, 0 ≤ fiberRadius c u)
    (hg_le : ∀ u ∈ A,
      g u ≤ fiberRadius c u ^ Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d))) :
    (Fintype.card n : ℝ) * (∫ u in A, g u ∂volume) *
      (Real.sqrt Real.pi ^ Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d)) /
        Real.Gamma ((Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d)) : ℝ) / 2 + 1)) ≤
      Real.sqrt Real.pi ^ Module.finrank ℝ (EuclideanSpace 𝕜 m) /
        Real.Gamma ((Module.finrank ℝ (EuclideanSpace 𝕜 m) : ℝ) / 2 + 1) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (EuclideanSpace 𝕜 (Fin d)) := by infer_instance
  have : Nontrivial (EuclideanSpace 𝕜 m) := by infer_instance
  set Dp : ℕ := Module.finrank ℝ (EuclideanSpace 𝕜 (Fin d))
  set Dm : ℕ := Module.finrank ℝ (EuclideanSpace 𝕜 m)
  set Vp : ℝ := Real.sqrt Real.pi ^ Dp / Real.Gamma ((Dp : ℝ) / 2 + 1)
  set Vm : ℝ := Real.sqrt Real.pi ^ Dm / Real.Gamma ((Dm : ℝ) / 2 + 1)
  have hVp_pos : 0 < Vp := by
    dsimp [Vp]
    positivity
  have hVm_pos : 0 < Vm := by
    dsimp [Vm]
    positivity
  have hint_nonneg : 0 ≤ ∫ u in A, g u ∂volume :=
    setIntegral_nonneg hA hg_nonneg
  have hsingle :
      ENNReal.ofReal ((∫ u in A, g u ∂volume) * Vp) ≤
        ∫⁻ u : 𝕜,
          volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume := by
    rw [ENNReal.ofReal_mul hint_nonneg,
      ofReal_integral_eq_lintegral_ofReal hg_int
        ((ae_restrict_iff' hA).mpr (Eventually.of_forall hg_nonneg))]
    calc (∫⁻ u in A, ENNReal.ofReal (g u) ∂volume) * ENNReal.ofReal Vp
        = ∫⁻ u in A, ENNReal.ofReal (g u) * ENNReal.ofReal Vp ∂volume := by
          rw [lintegral_mul_const']
          exact ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ u in A,
          volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume := by
          refine setLIntegral_mono' hA fun u hu ↦ ?_
          rw [InnerProductSpace.volume_ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u),
            ← ENNReal.ofReal_pow (hR_nonneg u hu)]
          gcongr
          exact hg_le u hu
      _ ≤ ∫⁻ u : 𝕜,
          volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume :=
          setLIntegral_le_lintegral _ _
  have hdisj :
      ((Finset.univ : Finset n) : Set n).PairwiseDisjoint
        (fun j : n ↦ coneSector (frameCol F j) c) := by
    intro i _ j _ hij
    exact disjoint_coneSector (hF.norm_frameCol i) (hF.norm_frameCol j)
      (norm_inner_le_worstCaseCoherence F hij) hc_pos.le hμc
  have hsum :
      (Fintype.card n : ℝ≥0∞) *
        (∫⁻ u : 𝕜,
          volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume) ≤
        volume (Metric.ball (0 : EuclideanSpace 𝕜 m) 1) := by
    calc (Fintype.card n : ℝ≥0∞) *
          (∫⁻ u : 𝕜,
            volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume)
        = ∑ j : n, volume (coneSector (frameCol F j) c) := by
          trans ∑ _j : n,
            ∫⁻ u : 𝕜,
              volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (volume_coneSector_eq hm (hF.norm_frameCol j) hc_pos hc_le).symm
      _ = volume (⋃ j ∈ (Finset.univ : Finset n), coneSector (frameCol F j) c) :=
          (measure_biUnion_finset hdisj fun j _ ↦ measurableSet_coneSector _ _).symm
      _ ≤ volume (Metric.ball (0 : EuclideanSpace 𝕜 m) 1) :=
          measure_mono (Set.iUnion₂_subset fun j _ ↦ coneSector_subset_ball _ _)
  have htot :
      ENNReal.ofReal ((Fintype.card n : ℝ) * (∫ u in A, g u ∂volume) * Vp) ≤
        ENNReal.ofReal Vm := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc (Fintype.card n : ℝ≥0∞) * ENNReal.ofReal ((∫ u in A, g u ∂volume) * Vp)
        ≤ (Fintype.card n : ℝ≥0∞) *
            (∫⁻ u : 𝕜,
              volume (Metric.ball (0 : EuclideanSpace 𝕜 (Fin d)) (fiberRadius c u)) ∂volume) := by
          gcongr
      _ ≤ volume (Metric.ball (0 : EuclideanSpace 𝕜 m) 1) := hsum
      _ = ENNReal.ofReal Vm := by
          rw [InnerProductSpace.volume_ball (0 : EuclideanSpace 𝕜 m) 1,
            ENNReal.ofReal_one, one_pow, one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff hVm_pos.le).mp htot

/-! ### Part 3: Theorem 8 (Three-Dimensional Real Worst-Case Coherence Bound) -/

private lemma integral_three_dim_fiber {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    (∫ u in Set.Ioo (-1 : ℝ) 1,
      min (1 - u ^ 2) ((1 - c ^ 2) / c ^ 2 * u ^ 2) ∂volume) = 4 / 3 * (1 - c) := by
  set g : ℝ → ℝ := fun u ↦ min (1 - u ^ 2) ((1 - c ^ 2) / c ^ 2 * u ^ 2)
  have hg_cont : Continuous g :=
    Continuous.min (continuous_const.sub (continuous_pow 2))
      (continuous_const.mul (continuous_pow 2))
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by simp [g]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h_symm : (∫ u in (-1 : ℝ)..1, g u) = 2 * ∫ u in (0 : ℝ)..1, g u := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 1)).symm
    have h2 : (∫ u in (-1 : ℝ)..0, g u) = ∫ u in (0 : ℝ)..1, g u := by
      simpa [hg_even] using intervalIntegral.integral_comp_neg (f := g) (a := -1) (b := 0)
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 c)
    (hg_cont.intervalIntegrable (μ := volume) c 1)).symm
  have h_inner : (∫ u in (0 : ℝ)..c, g u) = 1 / 3 * (1 - c ^ 2) * c := by
    have hcongr : (∫ u in (0 : ℝ)..c, g u) = ∫ u in (0 : ℝ)..c, ((1 - c ^ 2) / c ^ 2 * u ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hc_pos.le] at hu
      have hu2 : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
      exact min_eq_right (by rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith)
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow 2]
    field_simp [hc_pos.ne']
    ring
  have h_outer : (∫ u in c..1, g u) = 2 / 3 - c + c ^ 3 / 3 := by
    have hcongr : (∫ u in c..1, g u) = ∫ u in c..1, (1 - u ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hc_le] at hu
      have hu2 : c ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2]
      exact min_eq_left (by rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow 2]
    simp only [smul_eq_mul]
    ring
  change (∫ u in (-1 : ℝ)..1, g u) = 4 / 3 * (1 - c)
  rw [h_symm, hsplit, h_inner, h_outer]
  ring

/-- **Theorem 8 (Three-dimensional real coherence bound, lines 650–653)**:
Every real `3 × N` unit norm frame `F` has worst-case coherence
`μ_F ≥ 1 - 4 / N + 2 / N²`. -/
theorem real_three_dim_worstCaseCoherence_bound {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] (hm : Fintype.card m = 3) {F : Matrix m n ℝ} (hF : IsUnitNormFrame F) :
    1 - 4 / (Fintype.card n : ℝ) + 2 / (Fintype.card n : ℝ) ^ 2 ≤
      worstCaseCoherence F := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hμ_nonneg : 0 ≤ worstCaseCoherence F := worstCaseCoherence_nonneg F
  by_cases hμ1 : 1 ≤ worstCaseCoherence F
  · have h4 : 2 / N ^ 2 ≤ 4 / N := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]; nlinarith
    linarith
  · have hμ_lt : worstCaseCoherence F < 1 := not_le.mp hμ1
    set c : ℝ := Real.sqrt ((1 + worstCaseCoherence F) / 2)
    have hc_sq : c ^ 2 = (1 + worstCaseCoherence F) / 2 := Real.sq_sqrt (by linarith)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_le : c ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    set g : ℝ → ℝ := fun u ↦ min (1 - u ^ 2) ((1 - c ^ 2) / c ^ 2 * u ^ 2)
    have hg_int : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume :=
      ((Continuous.min (continuous_const.sub (continuous_pow 2))
        (continuous_const.mul (continuous_pow 2))).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hg_nonneg : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g u := fun u hu ↦
      le_min (by nlinarith [hu.1, hu.2])
        (mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg c)) (sq_nonneg u))
    have hR_nonneg : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ fiberRadius c u := fun u _ ↦ by
      unfold fiberRadius; positivity
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp [finrank_euclideanSpace]
    have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ m) = 3 := by simp [finrank_euclideanSpace, hm]
    have hg_le : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        g u ≤ fiberRadius c u ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      intro u hu
      rw [hfin2]; unfold fiberRadius; simp only [Real.norm_eq_abs, sq_abs]
      rcases le_total (Real.sqrt (1 - u ^ 2)) (Real.sqrt (1 - c ^ 2) / c * |u|) with hle | hle
      · rw [min_eq_left hle, Real.sq_sqrt (by nlinarith [hu.1, hu.2])]; exact min_le_left _ _
      · rw [min_eq_right hle, mul_pow, div_pow, Real.sq_sqrt (by nlinarith), sq_abs]
        exact min_le_right _ _
    have hmain := card_mul_setIntegral_le_ball_volume (d := 2) hm (by decide) hF hc_pos hc_le
      (by linarith) measurableSet_Ioo hg_int hg_nonneg hR_nonneg hg_le
    rw [hfin2, hfin3, integral_three_dim_fiber hc_pos hc_le] at hmain
    have hVp : Real.sqrt Real.pi ^ 2 / Real.Gamma ((2 : ℕ) / 2 + 1) = Real.pi := by
      rw [Real.sq_sqrt Real.pi_pos.le, show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num,
        Real.Gamma_two, div_one]
    have hVm : Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℕ) / 2 + 1) = 4 / 3 * Real.pi := by
      have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
        rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by ring,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      have hP : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
        calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
          _ = Real.pi * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
      rw [hG, hP]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hVp, hVm] at hmain
    have hNc : N * (1 - c) ≤ 1 := by nlinarith [Real.pi_pos]
    have h1_sub_N : 1 - 1 / N ≤ c := by rw [sub_le_comm, le_div_iff₀ hN_pos]; linarith
    have hsq_le : (1 - 1 / N) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hN_pos]; exact hN_ge) h1_sub_N 2
    have hexp : 1 - 4 / N + 2 / N ^ 2 = 2 * (1 - 1 / N) ^ 2 - 1 := by ring
    linarith

/-! ### Part 4: Theorem 7 (General Real Worst-Case Coherence Bound) -/

private lemma gamma_half_ratio_ge {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (2 / (d : ℝ)) ≤
      Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < (d : ℝ) / 2 := div_pos hd_pos two_pos
  have ht_pos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs_pos ht_pos
    one_half_pos one_half_pos (add_halves 1)
  have hmid : 1 / 2 * ((d : ℝ) / 2) + 1 / 2 * ((d : ℝ) / 2 + 1) = ((d : ℝ) + 1) / 2 := by ring
  rw [hmid, Real.Gamma_add_one hs_pos.ne'] at hconv
  have hGs_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hs_pos
  have hGt_pos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hrhs :
      Real.Gamma ((d : ℝ) / 2) ^ (1 / 2 : ℝ) *
        ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) ^ (1 / 2 : ℝ) =
        Real.sqrt ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [Real.mul_rpow hs_pos.le hGs_pos.le, mul_left_comm,
      ← Real.rpow_add hGs_pos, add_halves 1, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrhs] at hconv
  rw [le_div_iff₀ hGt_pos]
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / 2) := Real.sqrt_pos.mpr hs_pos
  have hprod : Real.sqrt (2 / (d : ℝ)) * Real.sqrt ((d : ℝ) / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hd_pos.ne',
      div_self two_ne_zero, Real.sqrt_one]
  calc Real.sqrt (2 / (d : ℝ)) * Real.Gamma (((d : ℝ) + 1) / 2)
      ≤ Real.sqrt (2 / (d : ℝ)) * (Real.sqrt ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hconv (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 / (d : ℝ)) * Real.sqrt ((d : ℝ) / 2)) * Real.Gamma ((d : ℝ) / 2) := by
        ring
    _ = Real.Gamma ((d : ℝ) / 2) := by rw [hprod, one_mul]

private lemma gamma_half_ratio_le_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ≤
      Real.sqrt (2 / ((d : ℝ) - 1)) := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := Nat.one_lt_cast.mpr hd
  have hs_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have ht_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 + 1 := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs_pos ht_pos
    one_half_pos one_half_pos (add_halves 1)
  have hmid : 1 / 2 * (((d : ℝ) - 1) / 2) + 1 / 2 * (((d : ℝ) - 1) / 2 + 1) = (d : ℝ) / 2 := by
    ring
  have ht_eq : ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 := by ring
  have hGt_pos : 0 < Real.Gamma (((d : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hGs_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hs_pos
  have hrec : Real.Gamma (((d : ℝ) + 1) / 2) =
      (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) - 1) / 2) := by
    rw [← ht_eq, Real.Gamma_add_one hs_pos.ne']
  rw [hmid, ht_eq] at hconv
  rw [div_le_iff₀ hGt_pos]
  have hsq :
      (Real.Gamma (((d : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) *
        Real.Gamma (((d : ℝ) + 1) / 2) ^ (1 / 2 : ℝ)) ^ 2 =
        (2 / ((d : ℝ) - 1)) * Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
       ← Real.rpow_mul hGs_pos.le, ← Real.rpow_mul hGt_pos.le]
    norm_num
    rw [hrec]
    field_simp [hs_pos.ne']
  have hrhs_sq :
      (Real.sqrt (2 / ((d : ℝ) - 1)) * Real.Gamma (((d : ℝ) + 1) / 2)) ^ 2 =
        (2 / ((d : ℝ) - 1)) * Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have heq :
      Real.Gamma (((d : ℝ) - 1) / 2) ^ (1 / 2 : ℝ) *
        Real.Gamma (((d : ℝ) + 1) / 2) ^ (1 / 2 : ℝ) =
        Real.sqrt (2 / ((d : ℝ) - 1)) * Real.Gamma (((d : ℝ) + 1) / 2) := by
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq.trans hrhs_sq.symm)
  exact hconv.trans_eq heq

private lemma gamma_factor_le_pow {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / Real.sqrt Real.pi *
      (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤
      (3 / 2 : ℝ) ^ d := by
  have h_ratio :
      Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ≤ Real.sqrt Real.pi := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by ring, Real.Gamma_one, div_one,
        Real.Gamma_one_half_eq]
    · refine (gamma_half_ratio_le_of_two_le hd2).trans ?_
      refine Real.sqrt_le_sqrt ?_
      have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
        linarith
      calc 2 / ((d : ℝ) - 1) ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one hd1
        _ = 2 := div_one 2
        _ ≤ Real.pi := Real.two_le_pi
  have hd_le_pow : (d : ℝ) ≤ (3 / 2 : ℝ) ^ d := by
    clear h_ratio hd
    induction d with
    | zero => simp
    | succ k ih =>
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have hk2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
        have hk_cast : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk2
        calc ((k + 2 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          _ ≤ 3 / 2 * ((k + 2 : ℕ) : ℝ) := by linarith
          _ ≤ 3 / 2 * (3 / 2 : ℝ) ^ (k + 2) := by linarith
          _ = (3 / 2 : ℝ) ^ (k + 2 + 1) := by ring
  calc (d : ℝ) / Real.sqrt Real.pi *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))
      ≤ (d : ℝ) / Real.sqrt Real.pi * Real.sqrt Real.pi :=
        mul_le_mul_of_nonneg_left h_ratio (by positivity)
    _ = (d : ℝ) := div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne'
    _ ≤ (3 / 2 : ℝ) ^ d := hd_le_pow

private lemma integral_sqrt_one_sub_sq_pow (d : ℕ) {ψ : ℝ}
    (hψ_nonneg : 0 ≤ ψ) (hψ_le : ψ ≤ Real.pi / 2) :
    (∫ u in Real.cos ψ..1, Real.sqrt (1 - u ^ 2) ^ d) =
      ∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d + 1) := by
  set g : ℝ → ℝ := fun u ↦ Real.sqrt (1 - u ^ 2) ^ d
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).pow d
  have hcomp := intervalIntegral.integral_comp_mul_deriv (a := ψ) (b := 0)
    (f := Real.cos) (f' := fun ϕ ↦ -Real.sin ϕ) (g := g)
    (fun ϕ _ ↦ Real.hasDerivAt_cos ϕ)
    (Real.continuous_sin.neg.continuousOn) hg_cont
  rw [Real.cos_zero] at hcomp
  rw [← hcomp, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun ϕ hϕ ↦ ?_
  rw [Set.uIcc_of_le hψ_nonneg] at hϕ
  have hsin_nonneg : 0 ≤ Real.sin ϕ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hϕ.1 (by linarith [hϕ.2, hψ_le, Real.pi_pos])
  have hsqrt : Real.sqrt (1 - Real.cos ϕ ^ 2) = Real.sin ϕ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin_nonneg]
  dsimp [g]
  rw [hsqrt, pow_succ (Real.sin ϕ) d]
  ring

private lemma hasDerivAt_cos_mul_sin_pow {d : ℕ} (hd : 1 ≤ d) (ϕ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 / ((d : ℝ) + 1) * Real.cos x * Real.sin x ^ d)
      (2 * (d : ℝ) / ((d : ℝ) + 1) * Real.sin ϕ ^ (d - 1) -
        2 * Real.sin ϕ ^ (d + 1)) ϕ := by
  rcases d with _ | k
  · omega
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 / (((k + 1 : ℕ) : ℝ) + 1) * Real.cos x)
      (2 / (((k + 1 : ℕ) : ℝ) + 1) * (-Real.sin ϕ)) ϕ :=
    (Real.hasDerivAt_cos ϕ).const_mul _
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * Real.sin ϕ ^ k * Real.cos ϕ) ϕ := by
    convert (Real.hasDerivAt_sin ϕ).pow (k + 1) using 1
    push_cast
    ring
  refine (h1.mul h2).congr_deriv ?_
  have hcs : Real.cos ϕ ^ 2 = 1 - Real.sin ϕ ^ 2 := Real.cos_sq' ϕ
  have hpow1 : Real.sin ϕ ^ (k + 1 + 1) = Real.sin ϕ ^ k * Real.sin ϕ ^ 2 := by ring
  have hpow2 : Real.sin ϕ ^ (k + 1) = Real.sin ϕ ^ k * Real.sin ϕ := by ring
  have hk_ne : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  calc 2 / (((k + 1 : ℕ) : ℝ) + 1) * -Real.sin ϕ * Real.sin ϕ ^ (k + 1) +
        2 / (((k + 1 : ℕ) : ℝ) + 1) * Real.cos ϕ *
          (((k + 1 : ℕ) : ℝ) * Real.sin ϕ ^ k * Real.cos ϕ)
      = 2 / (((k + 1 : ℕ) : ℝ) + 1) * Real.sin ϕ ^ k *
          (-Real.sin ϕ ^ 2 + ((k + 1 : ℕ) : ℝ) * Real.cos ϕ ^ 2) := by
        rw [hpow2]
        ring
    _ = 2 / (((k + 1 : ℕ) : ℝ) + 1) * Real.sin ϕ ^ k *
          (-Real.sin ϕ ^ 2 + ((k + 1 : ℕ) : ℝ) * (1 - Real.sin ϕ ^ 2)) := by
        rw [hcs]
    _ = 2 * ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) * Real.sin ϕ ^ k -
          2 * Real.sin ϕ ^ (k + 1 + 1) := by
        rw [hpow1]
        field_simp [hk_ne]
        ring

private lemma two_div_cos_mul_sin_pow_add_integral {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ) :
    2 / ((d : ℝ) + 1) * Real.cos ψ * Real.sin ψ ^ d +
      2 * (∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d + 1)) =
      2 * (d : ℝ) / ((d : ℝ) + 1) * (∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d - 1)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := ψ)
    (f := fun x : ℝ ↦ 2 / ((d : ℝ) + 1) * Real.cos x * Real.sin x ^ d)
    (f' := fun ϕ : ℝ ↦ 2 * (d : ℝ) / ((d : ℝ) + 1) * Real.sin ϕ ^ (d - 1) -
      2 * Real.sin ϕ ^ (d + 1))
    (fun ϕ _ ↦ hasDerivAt_cos_mul_sin_pow hd ϕ)
    (((continuous_const.mul (Real.continuous_sin.pow (d - 1))).sub
      (continuous_const.mul (Real.continuous_sin.pow (d + 1)))).intervalIntegrable _ _)
  have h0 : 2 / ((d : ℝ) + 1) * Real.cos 0 * Real.sin 0 ^ d = 0 := by
    rw [Real.sin_zero, zero_pow (by omega), mul_zero]
  rw [h0, sub_zero] at hftc
  have hsub := intervalIntegral.integral_sub (a := 0) (b := ψ) (μ := volume)
    (f := fun ϕ : ℝ ↦ 2 * (d : ℝ) / ((d : ℝ) + 1) * Real.sin ϕ ^ (d - 1))
    (g := fun ϕ : ℝ ↦ 2 * Real.sin ϕ ^ (d + 1))
    ((continuous_const.mul (Real.continuous_sin.pow (d - 1))).intervalIntegrable _ _)
    ((continuous_const.mul (Real.continuous_sin.pow (d + 1))).intervalIntegrable _ _)
  rw [hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma integral_fiberRadius_pow_ge {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ}
    (hψ_pos : 0 < ψ) (hψ_le : ψ ≤ Real.pi / 4) :
    Real.pi / ((d : ℝ) + 1) * (2 * ψ / Real.pi) ^ d ≤
      ∫ u in Set.Ioo (-1 : ℝ) 1, fiberRadius (Real.cos ψ) u ^ d ∂volume := by
  set c : ℝ := Real.cos ψ
  set s : ℝ := Real.sin ψ
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_le : c ≤ 1 := Real.cos_le_one ψ
  have hs_nonneg : 0 ≤ s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ_pos.le (by linarith [Real.pi_pos])
  have hs_eq : Real.sqrt (1 - c ^ 2) = s := by
    rw [← Real.sin_sq ψ, Real.sqrt_sq hs_nonneg]
  set g : ℝ → ℝ := fun u ↦ fiberRadius c u ^ d
  have hg_cont : Continuous g := (continuous_fiberRadius c).pow d
  have h_ioo : (∫ u in Set.Ioo (-1 : ℝ) 1, g u ∂volume) = ∫ u in (-1 : ℝ)..1, g u := by
    rw [intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hg_even : ∀ u : ℝ, g (-u) = g u := by
    intro u
    simp [g, fiberRadius]
  have h_symm : (∫ u in (-1 : ℝ)..1, g u) = 2 * ∫ u in (0 : ℝ)..1, g u := by
    have hsplit : (∫ u in (-1 : ℝ)..1, g u) =
        (∫ u in (-1 : ℝ)..0, g u) + (∫ u in (0 : ℝ)..1, g u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hneg : (∫ u in (-1 : ℝ)..0, g u) = ∫ u in (0 : ℝ)..1, g u := by
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := -1) (b := 0)
      simpa [hg_even] using hcomp
    linarith
  have hsplit_c : (∫ u in (0 : ℝ)..1, g u) =
      (∫ u in (0 : ℝ)..c, g u) + (∫ u in c..1, g u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have h_inner : (∫ u in (0 : ℝ)..c, g u) = 1 / ((d : ℝ) + 1) * c * s ^ d := by
    have hcongr : (∫ u in (0 : ℝ)..c, g u) = ∫ u in (0 : ℝ)..c, (s / c) ^ d * u ^ d := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hc_pos.le] at hu
      dsimp [g, fiberRadius]
      rw [hs_eq, abs_of_pos hu.1, min_eq_right, mul_pow]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      have h1 : 0 ≤ s * u := mul_nonneg hs_nonneg hu.1.le
      have h2 : 0 ≤ Real.sqrt (1 - u ^ 2) * c := by positivity
      have hu_sq : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
      have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
      rw [← sq_le_sq₀ h1 h2, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
      nlinarith
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow d,
      zero_pow (Nat.succ_ne_zero d), sub_zero, div_pow, pow_succ c d]
    have hcd_ne : c ^ d ≠ 0 := pow_ne_zero d hc_pos.ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hcd_ne, hd1_ne]
  have h_outer : (∫ u in c..1, g u) = ∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d + 1) := by
    have hcongr : (∫ u in c..1, g u) = ∫ u in c..1, Real.sqrt (1 - u ^ 2) ^ d := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hc_le] at hu
      have hu_pos : 0 < u := hc_pos.trans hu.1
      dsimp [g, fiberRadius]
      rw [hs_eq, abs_of_pos hu_pos, min_eq_left]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      have h1 : 0 ≤ Real.sqrt (1 - u ^ 2) * c := by positivity
      have h2 : 0 ≤ s * u := mul_nonneg hs_nonneg hu_pos.le
      have hu_sq : c ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2]
      have hu_le1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, hc_pos]
      have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
      rw [← sq_le_sq₀ h1 h2, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    rw [hcongr]
    exact integral_sqrt_one_sub_sq_pow d hψ_pos.le (by linarith [Real.pi_pos])
  have h_total :
      (∫ u in Set.Ioo (-1 : ℝ) 1, g u ∂volume) =
        2 * (d : ℝ) / ((d : ℝ) + 1) * (∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d - 1)) := by
    rw [h_ioo, h_symm, hsplit_c, h_inner, h_outer]
    have h2 := two_div_cos_mul_sin_pow_add_integral hd ψ
    dsimp [c, s]
    rw [← h2]
    ring
  rw [h_total]
  have hjordan :
      (∫ ϕ in (0 : ℝ)..ψ, (2 / Real.pi) ^ (d - 1) * ϕ ^ (d - 1)) ≤
        ∫ ϕ in (0 : ℝ)..ψ, Real.sin ϕ ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on hψ_pos.le
      ((continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable _ _)
      ((Real.continuous_sin.pow (d - 1)).intervalIntegrable _ _) fun ϕ hϕ ↦ ?_
    rw [← mul_pow]
    have hϕ_nonneg : 0 ≤ ϕ := hϕ.1
    exact pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin hϕ.1 (by linarith [hϕ.2, Real.pi_pos])) (d - 1)
  have h_jordan_eval :
      2 * (d : ℝ) / ((d : ℝ) + 1) *
        (∫ ϕ in (0 : ℝ)..ψ, (2 / Real.pi) ^ (d - 1) * ϕ ^ (d - 1)) =
        Real.pi / ((d : ℝ) + 1) * (2 * ψ / Real.pi) ^ d := by
    rcases d with _ | k
    · omega
    rw [Nat.add_sub_cancel, intervalIntegral.integral_const_mul, integral_pow k,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [div_pow, div_pow, mul_pow, pow_succ (2 : ℝ) k, pow_succ ψ k, pow_succ Real.pi k]
    field_simp [hpi_ne, hk1_ne, hk2_ne]
  rw [← h_jordan_eval]
  exact mul_le_mul_of_nonneg_left hjordan (by positivity)

/-- **Theorem 7 (Real worst-case coherence bound, lines 633–639, Equation (4))**:
Every real `M × N` unit norm frame `F` has worst-case coherence
`μ_F ≥ cos(π * (((M - 1) / (N * √π)) * (Γ((M - 1) / 2) / Γ(M / 2))) ^ (1 / (M - 1)))`. -/
theorem real_worstCaseCoherence_bound {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {F : Matrix m n ℝ} (hF : IsUnitNormFrame F) :
    Real.cos (Real.pi * (((Fintype.card m : ℝ) - 1) /
      ((Fintype.card n : ℝ) * Real.sqrt Real.pi) *
      (Real.Gamma (((Fintype.card m : ℝ) - 1) / 2) /
        Real.Gamma ((Fintype.card m : ℝ) / 2))) ^
      (1 / ((Fintype.card m : ℝ) - 1))) ≤
      worstCaseCoherence F := by
  classical
  have hμ_nonneg : 0 ≤ worstCaseCoherence F := worstCaseCoherence_nonneg F
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hnorm := hF.norm_frameCol j₀
    rw [Subsingleton.elim (frameCol F j₀) 0, norm_zero] at hnorm
    norm_num at hnorm
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm_gt1
    · have hm1' : (Fintype.card m : ℝ) = 1 := by exact_mod_cast hm1.symm
      rw [hm1', sub_self, div_zero, Real.rpow_zero, mul_one, Real.cos_pi]
      linarith
    · set d : ℕ := Fintype.card m - 1
      have hd_pos : 1 ≤ d := by omega
      have hm_eq : Fintype.card m = d + 1 := by omega
      have hm_cast : (Fintype.card m : ℝ) = (d : ℝ) + 1 := by
        rw [hm_eq, Nat.cast_add, Nat.cast_one]
      rw [hm_cast, add_sub_cancel_right]
      set N : ℝ := (Fintype.card n : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      set γ : ℝ := (d : ℝ) / Real.sqrt Real.pi *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))
      have hγ_pos : 0 < γ := by
        have : 0 < (d : ℝ) / 2 := div_pos hd_real_pos two_pos
        have : 0 < ((d : ℝ) + 1) / 2 := by positivity
        dsimp [γ]; positivity
      rw [show (d : ℝ) / (N * Real.sqrt Real.pi) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) = γ / N by dsimp [γ]; ring]
      set θ₀ : ℝ := Real.pi * (γ / N) ^ (1 / (d : ℝ))
      by_cases hθ₀_ge : Real.pi / 2 ≤ θ₀
      · have hθ₀_le : θ₀ ≤ 3 * Real.pi / 2 := by
          have hγN_le : γ / N ≤ (3 / 2 : ℝ) ^ d :=
            (div_le_div_of_nonneg_left hγ_pos.le zero_lt_one hN_ge).trans
              ((div_one γ).le.trans (gamma_factor_le_pow hd_pos))
          have hrpow_le : (γ / N) ^ (1 / (d : ℝ)) ≤ 3 / 2 :=
            (Real.rpow_le_rpow (by positivity) hγN_le (by positivity)).trans_eq (by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel hd_real_pos.ne', Real.rpow_one])
          dsimp [θ₀]; nlinarith [Real.pi_pos]
        exact (Real.cos_nonpos_of_pi_div_two_le_of_le hθ₀_ge (by linarith)).trans hμ_nonneg
      · have hθ₀_lt : θ₀ < Real.pi / 2 := not_le.mp hθ₀_ge
        by_cases hμ1 : 1 ≤ worstCaseCoherence F
        · exact (Real.cos_le_one θ₀).trans hμ1
        · have hμ_lt : worstCaseCoherence F < 1 := not_le.mp hμ1
          set θ : ℝ := Real.arccos (worstCaseCoherence F)
          have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
          have hθ_pos : 0 < θ := Real.arccos_pos.mpr hμ_lt
          have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hμ_nonneg
          have hcos_θ : Real.cos θ = worstCaseCoherence F :=
            Real.cos_arccos (by linarith) hμ_lt.le
          set ψ : ℝ := θ / 2
          have hψ_pos : 0 < ψ := div_pos hθ_pos two_pos
          have hψ_le : ψ ≤ Real.pi / 4 := by dsimp [ψ]; linarith
          set c : ℝ := Real.cos ψ
          have h2c_sq : 2 * c ^ 2 = 1 + worstCaseCoherence F := by
            have hdouble := Real.cos_two_mul ψ
            rw [show 2 * ψ = θ by dsimp [ψ]; ring, hcos_θ] at hdouble
            linarith
          have hc_pos : 0 < c :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hc_le : c ≤ 1 := Real.cos_le_one ψ
          set g : ℝ → ℝ := fun u ↦ fiberRadius c u ^ d
          have hg_int : IntegrableOn g (Set.Ioo (-1 : ℝ) 1) volume :=
            (((continuous_fiberRadius c).pow d).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
          have hR_nonneg : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ fiberRadius c u := fun u _ ↦ by
            unfold fiberRadius; positivity
          have hfin_d : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
            simp [finrank_euclideanSpace]
          have hfin_m : Module.finrank ℝ (EuclideanSpace ℝ m) = d + 1 := by
            simp [finrank_euclideanSpace, hm_eq]
          have hmain := card_mul_setIntegral_le_ball_volume hm_eq hd_pos hF hc_pos hc_le
            h2c_sq.symm.le measurableSet_Ioo hg_int
            (fun u hu ↦ pow_nonneg (hR_nonneg u hu) d) hR_nonneg (fun u _ ↦ by rw [hfin_d])
          rw [hfin_d, hfin_m, Real.Gamma_add_one (div_pos hd_real_pos two_pos).ne',
            show (((d + 1 : ℕ) : ℝ) / 2 + 1) = ((d : ℝ) + 1) / 2 + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity)] at hmain
          have hVp_pos : 0 < Real.sqrt Real.pi ^ d / ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2)) := by
            have : 0 < (d : ℝ) / 2 := div_pos hd_real_pos two_pos; positivity
          have hdiv :
              (Real.sqrt Real.pi ^ (d + 1) /
                ((((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))) /
              (Real.sqrt Real.pi ^ d / ((d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2))) =
              Real.pi / ((d : ℝ) + 1) * γ := by
            dsimp [γ]; rw [pow_succ (Real.sqrt Real.pi) d]
            have h3 : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
              (Real.Gamma_pos_of_pos (div_pos hd_real_pos two_pos)).ne'
            have h4 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 :=
              (Real.Gamma_pos_of_pos (by positivity)).ne'
            have hsq_pi := Real.mul_self_sqrt Real.pi_pos.le
            field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', h3, h4]
            nlinarith [hsq_pi]
          have h_int_ge := integral_fiberRadius_pow_ge hd_pos hψ_pos hψ_le
          rw [show 2 * ψ = θ by dsimp [ψ]; ring] at h_int_ge
          have hle1 : N * (Real.pi / ((d : ℝ) + 1) * (θ / Real.pi) ^ d) ≤
              Real.pi / ((d : ℝ) + 1) * γ :=
            (mul_le_mul_of_nonneg_left h_int_ge hN_pos.le).trans
              (by rw [← hdiv, le_div_iff₀ hVp_pos]; exact hmain)
          have h_theta_pow : (θ / Real.pi) ^ d ≤ γ / N := by
            rw [le_div_iff₀ hN_pos]
            exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < Real.pi / ((d : ℝ) + 1))
          have h_theta_le : θ ≤ θ₀ := by
            have h_div_le : θ / Real.pi ≤ (γ / N) ^ (1 / (d : ℝ)) := by
              calc θ / Real.pi = ((θ / Real.pi) ^ d) ^ (1 / (d : ℝ)) := by
                    rw [← Real.rpow_natCast,
                      ← Real.rpow_mul (div_nonneg hθ_nonneg Real.pi_pos.le),
                      mul_one_div_cancel hd_real_pos.ne', Real.rpow_one]
                _ ≤ (γ / N) ^ (1 / (d : ℝ)) :=
                    Real.rpow_le_rpow (by positivity) h_theta_pow (by positivity)
            dsimp [θ₀]; linarith [(div_le_iff₀ Real.pi_pos).mp h_div_le]
          rw [← hcos_θ]
          exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_nonneg, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ h_theta_le

/-- **Specialization of Theorem 7 to `M = 2` (Section III, line 647)**:
Every real `2 × N` unit norm frame `F` satisfies `cos (π / N) ≤ μ_F`. -/
theorem real_worstCaseCoherence_bound_of_card_eq_two {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] {F : Matrix m n ℝ} (hm : Fintype.card m = 2) (hF : IsUnitNormFrame F) :
    Real.cos (Real.pi / (Fintype.card n : ℝ)) ≤ worstCaseCoherence F := by
  have h := real_worstCaseCoherence_bound hF
  rw [hm] at h
  have harg : Real.pi * (((((2 : ℕ) : ℝ) - 1) / ((Fintype.card n : ℝ) * Real.sqrt Real.pi) *
      (Real.Gamma ((((2 : ℕ) : ℝ) - 1) / 2) / Real.Gamma (((2 : ℕ) : ℝ) / 2))) ^
      (1 / (((2 : ℕ) : ℝ) - 1))) = Real.pi / (Fintype.card n : ℝ) := by
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one, Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card n : ℝ) ≠ 0)]
  rw [harg] at h
  exact h

/-- **Tightness of Theorem 7 for `M = 2` (Section III, line 647)**:
For every `N ≥ 2`, there exists a real `2 × N` unit norm frame achieving `μ_F = cos (π / N)`. -/
theorem exists_real_two_dim_unitNormFrame_worstCaseCoherence_eq {N : ℕ} (hN : 2 ≤ N) :
    ∃ F : Matrix (Fin 2) (Fin N) ℝ,
      IsUnitNormFrame F ∧ worstCaseCoherence F = Real.cos (Real.pi / (N : ℝ)) := by
  let F : Matrix (Fin 2) (Fin N) ℝ := Matrix.of fun i j ↦
    if i = 0 then Real.cos ((j : ℝ) * Real.pi / (N : ℝ))
    else Real.sin ((j : ℝ) * Real.pi / (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF : IsUnitNormFrame F := isUnitNormFrame_iff.mpr fun j ↦ by
    have hsq : ‖frameCol F j‖ ^ 2 = 1 := by
      rw [norm_frameCol_sq, Fin.sum_univ_two]
      simp [F, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (frameCol F j)]
  have hinner : ∀ j₁ j₂ : Fin N,
      ⟪frameCol F j₁, frameCol F j₂⟫_ℝ =
        Real.cos (((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (N : ℝ)) := by
    intro j₁ j₂
    rw [inner_frameCol, Fin.sum_univ_two]
    simp only [F, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      star_trivial]
    rw [show ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (N : ℝ) =
      (j₁ : ℝ) * Real.pi / (N : ℝ) - (j₂ : ℝ) * Real.pi / (N : ℝ) by ring, Real.cos_sub]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (N : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hN_pos],
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast hN)⟩
  have hle : worstCaseCoherence F ≤ Real.cos (Real.pi / (N : ℝ)) := by
    rw [worstCaseCoherence_le_iff hcos_nonneg]
    intro j₁ j₂ hij
    rw [hinner, Real.norm_eq_abs]
    set k : ℕ := if (j₁ : ℕ) ≤ (j₂ : ℕ) then (j₂ : ℕ) - (j₁ : ℕ) else (j₁ : ℕ) - (j₂ : ℕ)
    have hk_ge : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hk_lt : k ≤ N - 1 := by dsimp [k]; split_ifs <;> omega
    have habs : |Real.cos (((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (N : ℝ))| =
        |Real.cos ((k : ℝ) * Real.pi / (N : ℝ))| := by
      dsimp [k]; split_ifs with hle'
      · rw [show ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) by rw [Nat.cast_sub hle'],
          show ((j₁ : ℝ) - (j₂ : ℝ)) * Real.pi / (N : ℝ) =
            -(((j₂ : ℝ) - (j₁ : ℝ)) * Real.pi / (N : ℝ)) by ring, Real.cos_neg]
      · rw [show ((j₁ - j₂ : ℕ) : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) by rw [Nat.cast_sub (by omega)]]
    rw [habs, abs_le]
    have h1 : Real.pi / (N : ℝ) ≤ (k : ℝ) * Real.pi / (N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hN_pos]
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge
      nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) * Real.pi / (N : ℝ) ≤ Real.pi - Real.pi / (N : ℝ) := by
      rw [show Real.pi - Real.pi / (N : ℝ) = ((N : ℝ) - 1) * Real.pi / (N : ℝ) by
        field_simp [hN_pos.ne']]
      rw [div_le_div_iff_of_pos_right hN_pos]
      have : (k : ℝ) ≤ (N : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr hk_lt
        rw [Nat.cast_sub (by omega), Nat.cast_one] at this; exact this
      nlinarith [Real.pi_pos]
    have hlo : Real.cos (Real.pi - Real.pi / (N : ℝ)) ≤ Real.cos ((k : ℝ) * Real.pi / (N : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [div_pos Real.pi_pos hN_pos]⟩
        ⟨by linarith [div_pos Real.pi_pos hN_pos], by linarith [div_pos Real.pi_pos hN_pos]⟩ h2
    have hhi : Real.cos ((k : ℝ) * Real.pi / (N : ℝ)) ≤ Real.cos (Real.pi / (N : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [div_pos Real.pi_pos hN_pos]⟩
        ⟨by positivity, by linarith [div_pos Real.pi_pos hN_pos]⟩ h1
    rw [Real.cos_pi_sub] at hlo
    exact ⟨hlo, hhi⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hge := real_worstCaseCoherence_bound_of_card_eq_two (F := F) (by simp) hF
  simp only [Fintype.card_fin] at hge
  exact ⟨F, hF, le_antisymm hle hge⟩

/-- **Comparison inequality (Section III, line 646)**:
For all `a ≥ 2`, `cos (π / a) ≥ 1 - 2 / a`. -/
theorem cos_pi_div_ge_one_sub_two_div {a : ℝ} (ha : 2 ≤ a) :
    1 - 2 / a ≤ Real.cos (Real.pi / a) := by
  have ha_pos : 0 < a := by linarith
  have h1 : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha_pos.le
  have h2 : Real.pi / a ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos ha
  have h3 := Real.one_sub_mul_le_cos h1 h2
  have h4 : 2 / Real.pi * (Real.pi / a) = 2 / a := by
    field_simp [Real.pi_pos.ne']
  linarith

/-! ### Part 5: Theorem 6 (Complex and General `RCLike` Worst-Case Coherence Bound) -/

private lemma integral_r_mul_one_sub_sq_pow (d : ℕ) {c : ℝ} :
    (∫ r in c..1, r * (1 - r ^ 2) ^ d) = (1 - c ^ 2) ^ (d + 1) / (2 * ((d : ℝ) + 1)) := by
  have hderiv : ∀ r ∈ Set.uIcc c 1,
      HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ (d + 1) / (2 * ((d : ℝ) + 1)))
        (r * (1 - r ^ 2) ^ d) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r) using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ d * (-2 * r)) r := by
      convert h1.pow (d + 1) using 1
      push_cast
      ring
    refine ((h2.neg).div_const _).congr_deriv ?_
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * (1 - r ^ 2) ^ d) volume c 1 :=
    (continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow d)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, show 1 - (1 : ℝ) ^ 2 = 0 by norm_num, zero_pow (Nat.succ_ne_zero d)]
  ring

private lemma integral_complex_fiberRadius_pow {d : ℕ} {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    (∫ u in Metric.ball (0 : ℂ) 1, fiberRadius c u ^ (2 * d) ∂volume) =
      Real.pi / ((d : ℝ) + 1) * (1 - c ^ 2) ^ d := by
  set φ : ℝ → ℝ := fun r ↦
    (Set.Iio (1 : ℝ)).indicator
      (fun t ↦ (min (Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - c ^ 2) / c * t)) ^ (2 * d)) r
  have hball_eq :
      (∫ u in Metric.ball (0 : ℂ) 1, fiberRadius c u ^ (2 * d) ∂volume) =
        ∫ u : ℂ, φ ‖u‖ ∂volume := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
    · have hu_lt : ‖u‖ ∈ Set.Iio (1 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu
      simp [φ, Set.indicator_of_mem hu, Set.indicator_of_mem hu_lt, fiberRadius]
    · have hu_not : ‖u‖ ∉ Set.Iio (1 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hu
      simp [φ, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu_not]
  rw [hball_eq, MeasureTheory.integral_fun_norm_addHaar volume φ]
  have hvol : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [Complex.finrank_real_complex, hvol]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  set g : ℝ → ℝ := fun r ↦
    r * (min (Real.sqrt (1 - r ^ 2)) (Real.sqrt (1 - c ^ 2) / c * r)) ^ (2 * d)
  have hIoi_eq : (∫ r in Set.Ioi (0 : ℝ), r * φ r ∂volume) = ∫ r in (0 : ℝ)..1, g r := by
    have h1 : (∫ r in Set.Ioi (0 : ℝ), r * φ r ∂volume) =
        ∫ r in Set.Ioi (0 : ℝ), (Set.Iio (1 : ℝ)).indicator g r ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      by_cases hr : r ∈ Set.Iio (1 : ℝ)
      · simp [φ, g, Set.indicator_of_mem hr]
      · simp [φ, g, Set.indicator_of_notMem hr]
    rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) = Set.Ioo (0 : ℝ) 1 from rfl,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoi_eq]
  have hg_cont : Continuous g :=
    continuous_id.mul ((Continuous.min (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_pow 2))) (continuous_const.mul continuous_id)).pow (2 * d))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 c)
    (hg_cont.intervalIntegrable (μ := volume) c 1)).symm
  have h_inner : (∫ r in (0 : ℝ)..c, g r) = c ^ 2 * (1 - c ^ 2) ^ d / (2 * ((d : ℝ) + 1)) := by
    have hcongr : (∫ r in (0 : ℝ)..c, g r) =
        ∫ r in (0 : ℝ)..c, ((1 - c ^ 2) / c ^ 2) ^ d * r ^ (2 * d + 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [Set.uIoc_of_le hc_pos.le] at hr
      have hr_sq : r ^ 2 ≤ c ^ 2 := by nlinarith [hr.1, hr.2]
      have hc_sq : c ^ 2 ≤ 1 := by nlinarith
      have hle : Real.sqrt (1 - c ^ 2) / c * r ≤ Real.sqrt (1 - r ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        have h1 : 0 ≤ Real.sqrt (1 - c ^ 2) * r := mul_nonneg (Real.sqrt_nonneg _) hr.1.le
        have h2 : 0 ≤ Real.sqrt (1 - r ^ 2) * c := mul_nonneg (Real.sqrt_nonneg _) hc_pos.le
        rw [← sq_le_sq₀ h1 h2, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
          Real.sq_sqrt (by linarith)]
        nlinarith
      dsimp [g]
      rw [min_eq_right hle, mul_pow, pow_mul, div_pow, Real.sq_sqrt (by linarith),
        pow_succ' r (2 * d)]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow (2 * d + 1),
      zero_pow (Nat.succ_ne_zero _), sub_zero, div_pow]
    have hc_ne : c ^ (2 * d) ≠ 0 := pow_ne_zero _ hc_pos.ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [show c ^ (2 * d + 1 + 1) = c ^ (2 * d) * c ^ 2 by ring, ← pow_mul]
    push_cast
    field_simp [hc_ne, hd1_ne]
    ring
  have h_outer : (∫ r in c..1, g r) = (1 - c ^ 2) ^ (d + 1) / (2 * ((d : ℝ) + 1)) := by
    have hcongr : (∫ r in c..1, g r) = ∫ r in c..1, r * (1 - r ^ 2) ^ d := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [Set.uIoc_of_le hc_le] at hr
      have hr_pos : 0 < r := hc_pos.trans hr.1
      have hr_sq : c ^ 2 ≤ r ^ 2 := by nlinarith [hr.1, hr.2]
      have hr_le1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2, hc_pos]
      have hc_sq : c ^ 2 ≤ 1 := by nlinarith
      have hle : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - c ^ 2) / c * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
        have h1 : 0 ≤ Real.sqrt (1 - r ^ 2) * c := mul_nonneg (Real.sqrt_nonneg _) hc_pos.le
        have h2 : 0 ≤ Real.sqrt (1 - c ^ 2) * r := mul_nonneg (Real.sqrt_nonneg _) hr_pos.le
        rw [← sq_le_sq₀ h1 h2, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
          Real.sq_sqrt (by linarith)]
        nlinarith
      dsimp [g]
      rw [min_eq_left hle, pow_mul, Real.sq_sqrt (by linarith)]
    rw [hcongr]
    exact integral_r_mul_one_sub_sq_pow d
  rw [hsplit, h_inner, h_outer]
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ (1 - c ^ 2) d]
  field_simp [hd1_ne]
  ring

private lemma complex_worstCaseCoherence_bound_complex {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] {F : Matrix m n ℂ} (hF : IsUnitNormFrame F) :
    1 - 2 * (Fintype.card n : ℝ) ^ (-(1 / ((Fintype.card m : ℝ) - 1))) ≤
      worstCaseCoherence F := by
  classical
  have hμ_nonneg : 0 ≤ worstCaseCoherence F := worstCaseCoherence_nonneg F
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hnorm := hF.norm_frameCol j₀
    rw [Subsingleton.elim (frameCol F j₀) 0, norm_zero] at hnorm
    norm_num at hnorm
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm_gt1
    · have hm1' : (Fintype.card m : ℝ) = 1 := by exact_mod_cast hm1.symm
      rw [hm1', sub_self, div_zero, neg_zero, Real.rpow_zero]
      linarith
    · set d : ℕ := Fintype.card m - 1
      have hd_pos : 0 < d := by omega
      have hm_eq : Fintype.card m = d + 1 := by omega
      have hm_sub : (Fintype.card m : ℝ) - 1 = (d : ℝ) := by
        rw [hm_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hm_sub]
      set N : ℝ := (Fintype.card n : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      by_cases hμ1 : 1 ≤ worstCaseCoherence F
      · have : 0 ≤ 2 * N ^ (-(1 / (d : ℝ))) := by positivity
        linarith
      · have hμ_lt : worstCaseCoherence F < 1 := not_le.mp hμ1
        set c : ℝ := Real.sqrt ((1 + worstCaseCoherence F) / 2)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
        have hc_sq : c ^ 2 = (1 + worstCaseCoherence F) / 2 := Real.sq_sqrt (by linarith)
        have hc_le : c ≤ 1 := by nlinarith
        have h2c_sq : 1 + worstCaseCoherence F ≤ 2 * c ^ 2 := by linarith
        have hfin_d : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
          rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)),
            Complex.finrank_real_complex, finrank_euclideanSpace_fin]
        have hfin_m : Module.finrank ℝ (EuclideanSpace ℂ m) = 2 * (d + 1) := by
          rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ m),
            Complex.finrank_real_complex, finrank_euclideanSpace, hm_eq]
        set g : ℂ → ℝ := fun u ↦ fiberRadius c u ^ (2 * d)
        have hg_int : IntegrableOn g (Metric.ball (0 : ℂ) 1) volume :=
          (((continuous_fiberRadius c).pow (2 * d)).continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
        have hR_nonneg : ∀ u ∈ Metric.ball (0 : ℂ) 1, 0 ≤ fiberRadius c u := fun u _ ↦ by
          unfold fiberRadius; positivity
        have hmain := card_mul_setIntegral_le_ball_volume hm_eq hd_pos hF hc_pos hc_le h2c_sq
          measurableSet_ball hg_int (fun u hu ↦ pow_nonneg (hR_nonneg u hu) (2 * d)) hR_nonneg
          (fun u _ ↦ by rw [hfin_d])
        rw [hfin_d, hfin_m, integral_complex_fiberRadius_pow hc_pos hc_le] at hmain
        have hnum_d : Real.sqrt Real.pi ^ (2 * d) = Real.pi ^ d := by
          rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
        have hnum_m : Real.sqrt Real.pi ^ (2 * (d + 1)) = Real.pi ^ (d + 1) := by
          rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
        have hden_d : Real.Gamma (((2 * d : ℕ) : ℝ) / 2 + 1) = Real.Gamma ((d : ℝ) + 1) := by
          push_cast; ring_nf
        have hden_m : Real.Gamma (((2 * (d + 1) : ℕ) : ℝ) / 2 + 1) =
            ((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1) := by
          rw [show (((2 * (d + 1) : ℕ) : ℝ) / 2 + 1) = ((d : ℝ) + 1) + 1 by push_cast; ring,
            Real.Gamma_add_one (by positivity)]
        rw [hnum_d, hnum_m, hden_d, hden_m] at hmain
        have hGamma_pos : 0 < Real.Gamma ((d : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hK_pos : 0 < Real.pi ^ (d + 1) / (((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1)) := by
          positivity
        have hpack : N * (1 - c ^ 2) ^ d ≤ 1 := by
          have hlhs :
              N * (Real.pi / ((d : ℝ) + 1) * (1 - c ^ 2) ^ d) *
                (Real.pi ^ d / Real.Gamma ((d : ℝ) + 1)) =
              (N * (1 - c ^ 2) ^ d) *
                (Real.pi ^ (d + 1) / (((d : ℝ) + 1) * Real.Gamma ((d : ℝ) + 1))) := by
            rw [pow_succ Real.pi d]
            field_simp [hGamma_pos.ne']
          rw [hlhs] at hmain
          exact le_of_mul_le_mul_right (by simpa using hmain) hK_pos
        rw [show 1 - c ^ 2 = (1 - worstCaseCoherence F) / 2 by linarith] at hpack
        have hhalf_pos : 0 < (1 - worstCaseCoherence F) / 2 := by linarith
        have hpow_le : ((1 - worstCaseCoherence F) / 2) ^ d ≤ N⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hN_pos]
          linarith
        have hrpow_le : (1 - worstCaseCoherence F) / 2 ≤ N ^ (-(1 / (d : ℝ))) := by
          calc (1 - worstCaseCoherence F) / 2
              = (((1 - worstCaseCoherence F) / 2) ^ d) ^ (1 / (d : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hhalf_pos.le,
                  mul_one_div_cancel hd_real_pos.ne', Real.rpow_one]
            _ ≤ (N⁻¹) ^ (1 / (d : ℝ)) :=
                Real.rpow_le_rpow (pow_nonneg hhalf_pos.le d) hpow_le (by positivity)
            _ = N ^ (-(1 / (d : ℝ))) := by
                rw [Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
        linarith

private noncomputable def rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) : ℂ :=
  ⟨RCLike.re x, RCLike.im x⟩

private lemma rclikeToComplex_star_mul {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    star (rclikeToComplex x) * rclikeToComplex y = rclikeToComplex (star x * y) := by
  apply Complex.ext
  · simp [rclikeToComplex, Complex.mul_re, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
  · simp [rclikeToComplex, Complex.mul_im, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im]

private lemma rclikeToComplex_sum {𝕜 ι : Type*} [RCLike 𝕜] (s : Finset ι) (f : ι → 𝕜) :
    ∑ i ∈ s, rclikeToComplex (f i) = rclikeToComplex (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Complex.ext <;> simp [rclikeToComplex]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    apply Complex.ext <;> simp [rclikeToComplex]

private lemma norm_rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ‖rclikeToComplex x‖ = ‖x‖ := by
  have h1 : ‖rclikeToComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def_ax]
    simp [rclikeToComplex]
  nlinarith [norm_nonneg (rclikeToComplex x), norm_nonneg x]

/-- **Theorem 6 (Complex and general `RCLike` worst-case coherence bound, lines 624–628)**:
Every `M × N` unit norm frame `F` over an `RCLike` field `𝕜` (in particular `ℝ` or `ℂ`) has
worst-case coherence `μ_F ≥ 1 - 2 * N ^ (-1 / (M - 1))`. -/
theorem complex_worstCaseCoherence_bound {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Nonempty n] {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) :
    1 - 2 * (Fintype.card n : ℝ) ^ (-(1 / ((Fintype.card m : ℝ) - 1))) ≤
      worstCaseCoherence F := by
  let FC : Matrix m n ℂ := Matrix.of fun i j ↦ rclikeToComplex (F i j)
  have hinner : ∀ j₁ j₂ : n,
      ⟪frameCol FC j₁, frameCol FC j₂⟫_ℂ =
        rclikeToComplex ⟪frameCol F j₁, frameCol F j₂⟫_𝕜 := by
    intro j₁ j₂
    simp only [PiLp.inner_apply, frameCol_apply, FC, Matrix.of_apply, RCLike.inner_apply]
    calc ∑ i : m, rclikeToComplex (F i j₂) * (starRingEnd ℂ) (rclikeToComplex (F i j₁))
        = ∑ i : m, star (rclikeToComplex (F i j₁)) * rclikeToComplex (F i j₂) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
      _ = ∑ i : m, rclikeToComplex (star (F i j₁) * F i j₂) :=
          Finset.sum_congr rfl fun i _ ↦ rclikeToComplex_star_mul (F i j₁) (F i j₂)
      _ = rclikeToComplex (∑ i : m, star (F i j₁) * F i j₂) :=
          rclikeToComplex_sum Finset.univ _
      _ = rclikeToComplex (∑ i : m, F i j₂ * (starRingEnd 𝕜) (F i j₁)) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
  have hFC : IsUnitNormFrame FC := isUnitNormFrame_iff.mpr fun j ↦ by
    have hre1 : (⟪frameCol FC j, frameCol FC j⟫_ℂ).re = ‖frameCol FC j‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      exact RCLike.re_ofReal_pow (K := ℂ) ‖frameCol FC j‖ 2
    have hre2 : RCLike.re ⟪frameCol F j, frameCol F j⟫_𝕜 = ‖frameCol F j‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have hnorm : ‖frameCol FC j‖ ^ 2 = ‖frameCol F j‖ ^ 2 := by
      rw [← hre1, hinner j j, rclikeToComplex, hre2]
    nlinarith [hF.norm_frameCol j, norm_nonneg (frameCol FC j)]
  have hcoh : worstCaseCoherence FC = worstCaseCoherence F := by
    rw [worstCaseCoherence_def, worstCaseCoherence_def]
    congr 1
    refine Finset.sup_congr rfl fun p _ ↦ ?_
    ext
    simp [hinner, norm_rclikeToComplex]
  rw [← hcoh]
  exact complex_worstCaseCoherence_bound_complex hFC

/-! ### Part 6: Asymptotic Behavior of Theorems 6 and 7 for `N(M) = Θ(a^M)` -/

private lemma tendsto_one_div_sub_one :
    Tendsto (fun M : ℕ ↦ 1 / ((M : ℝ) - 1)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun M : ℕ ↦ (M : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsub

private lemma tendsto_theta_pow_inv_sub_one {N : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hΘ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ M : ℕ in atTop, c₁ * a ^ M ≤ N M ∧ N M ≤ c₂ * a ^ M) :
    Tendsto (fun M : ℕ ↦ (N M) ^ (1 / ((M : ℝ) - 1))) atTop (𝓝 a) := by
  rcases hΘ with ⟨c₁, c₂, hc₁, hc₂, hN⟩
  have hconst : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun M : ℕ ↦ (c * a ^ M) ^ (1 / ((M : ℝ) - 1))) atTop (𝓝 a) := by
    intro c hc
    have hc_lim : Tendsto (fun M : ℕ ↦ c ^ (1 / ((M : ℝ) - 1))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_one_div_sub_one
    have ha_exp : Tendsto (fun M : ℕ ↦ (M : ℝ) / ((M : ℝ) - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / ((M : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_sub_one
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hM1 : (M : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        linarith
      field_simp [hM1]
      ring
    have ha_lim : Tendsto (fun M : ℕ ↦ a ^ ((M : ℝ) / ((M : ℝ) - 1))) atTop (𝓝 a) := by
      simpa [Function.comp_def] using (Real.continuousAt_const_rpow ha.ne').tendsto.comp ha_exp
    have hmul := hc_lim.mul ha_lim
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    rw [Real.mul_rpow hc.le (pow_nonneg ha.le M), ← Real.rpow_natCast a M,
      ← Real.rpow_mul ha.le, mul_one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst hc₁) (hconst hc₂) ?_ ?_
  · filter_upwards [hN, eventually_ge_atTop 2] with M hM hM2
    have hM1 : 0 ≤ 1 / ((M : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      exact div_nonneg zero_le_one (by linarith)
    exact Real.rpow_le_rpow (by positivity) hM.1 hM1
  · filter_upwards [hN, eventually_ge_atTop 2] with M hM hM2
    have hM1 : 0 ≤ 1 / ((M : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      exact div_nonneg zero_le_one (by linarith)
    exact Real.rpow_le_rpow (le_trans (by positivity) hM.1) hM.2 hM1

/-- **Asymptotic behavior of Theorem 6 (Section III, line 627)**:
If `N(M) = Θ(a ^ M)` with `a > 0`, then the Theorem 6 lower bound
`1 - 2 * N(M) ^ (-1 / (M - 1))` converges to `1 - 2 / a` as `M → ∞`. -/
theorem tendsto_complex_worstCaseCoherence_bound {N : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hΘ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ M : ℕ in atTop, c₁ * a ^ M ≤ N M ∧ N M ≤ c₂ * a ^ M) :
    Tendsto (fun M : ℕ ↦ 1 - 2 * (N M) ^ (-(1 / ((M : ℝ) - 1)))) atTop (𝓝 (1 - 2 / a)) := by
  have hinv := (tendsto_theta_pow_inv_sub_one ha hΘ).inv₀ ha.ne'
  have hlim : Tendsto (fun M : ℕ ↦ 1 - 2 * ((N M) ^ (1 / ((M : ℝ) - 1)))⁻¹) atTop
      (𝓝 (1 - 2 * a⁻¹)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  rw [← div_eq_mul_inv] at hlim
  refine hlim.congr' ?_
  rcases hΘ with ⟨c₁, _, hc₁, _, hN⟩
  filter_upwards [hN] with M hM
  rw [Real.rpow_neg (le_trans (by positivity) hM.1)]

/-- **Asymptotic behavior of Theorem 7 (Section III, line 640)**:
If `N(M) = Θ(a ^ M)` with `a > 0`, then the Theorem 7 lower bound
`cos(π * (((M - 1) / (N(M) * √π)) * (Γ((M - 1) / 2) / Γ(M / 2))) ^ (1 / (M - 1)))`
converges to `cos (π / a)` as `M → ∞`. -/
theorem tendsto_real_worstCaseCoherence_bound {N : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hΘ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ M : ℕ in atTop, c₁ * a ^ M ≤ N M ∧ N M ≤ c₂ * a ^ M) :
    Tendsto (fun M : ℕ ↦
      Real.cos (Real.pi * (((M : ℝ) - 1) / ((N M) * Real.sqrt Real.pi) *
        (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2))) ^
        (1 / ((M : ℝ) - 1)))) atTop (𝓝 (Real.cos (Real.pi / a))) := by
  have h_inv_N := (tendsto_theta_pow_inv_sub_one ha hΘ).inv₀ ha.ne'
  have h_sub_pow : Tendsto (fun M : ℕ ↦ ((M : ℝ) - 1) ^ (1 / ((M : ℝ) - 1))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_gamma_lim :
      Tendsto (fun M : ℕ ↦
        (((M : ℝ) - 1) / Real.sqrt Real.pi *
          (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2))) ^
          (1 / ((M : ℝ) - 1))) atTop (𝓝 1) := by
    have h_lo_lim :
        Tendsto (fun M : ℕ ↦
          ((Real.sqrt 2 / Real.sqrt Real.pi) * ((M : ℝ) - 1) ^ (1 / 2 : ℝ)) ^
            (1 / ((M : ℝ) - 1))) atTop (𝓝 1) := by
      have hc : Tendsto (fun M : ℕ ↦ (Real.sqrt 2 / Real.sqrt Real.pi) ^ (1 / ((M : ℝ) - 1)))
          atTop (𝓝 1) := by
        have hpos : (0 : ℝ) < Real.sqrt 2 / Real.sqrt Real.pi := by positivity
        simpa [Function.comp_def] using
          (Real.continuousAt_const_rpow hpos.ne').tendsto.comp tendsto_one_div_sub_one
      have hsq : Tendsto (fun M : ℕ ↦ (((M : ℝ) - 1) ^ (1 / ((M : ℝ) - 1))) ^ (1 / 2 : ℝ))
          atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_rpow_const (1 : ℝ) (1 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp
            h_sub_pow
      have hmul := hc.mul hsq
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with M hM
      have hM1 : 0 ≤ (M : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM1 _),
        ← Real.rpow_mul hM1, ← Real.rpow_mul hM1, mul_comm (1 / 2 : ℝ)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_sub_pow ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with M hM
      set d : ℕ := M - 1
      have hd_cast : (d : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hM_cast : (M : ℝ) = (d : ℝ) + 1 := by linarith
      rw [← hd_cast, hM_cast]
      have hbd : Real.sqrt 2 / Real.sqrt Real.pi * (d : ℝ) ^ (1 / 2 : ℝ) ≤
          (d : ℝ) / Real.sqrt Real.pi *
            (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : Real.sqrt 2 / Real.sqrt Real.pi * (d : ℝ) ^ (1 / 2 : ℝ) =
            (d : ℝ) / Real.sqrt Real.pi * Real.sqrt (2 / (d : ℝ)) := by
          rw [Real.sqrt_div zero_le_two, ← Real.sqrt_eq_rpow]
          have hsq := Real.mul_self_sqrt hd_pos.le
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
          nlinarith [hsq]
        rw [hstep]
        exact mul_le_mul_of_nonneg_left (gamma_half_ratio_ge (by omega : 1 ≤ d)) (by positivity)
      exact Real.rpow_le_rpow (by positivity) hbd (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with M hM
      set d : ℕ := M - 1
      have hd2 : 2 ≤ d := by omega
      have hd_cast : (d : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hM_cast : (M : ℝ) = (d : ℝ) + 1 := by linarith
      rw [← hd_cast, hM_cast]
      have hratio_le :
          Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ≤ Real.sqrt Real.pi := by
        refine (gamma_half_ratio_le_of_two_le hd2).trans (Real.sqrt_le_sqrt ?_)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2; linarith
        calc 2 / ((d : ℝ) - 1) ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one hd1
          _ = 2 := div_one 2
          _ ≤ Real.pi := Real.two_le_pi
      have hbd : (d : ℝ) / Real.sqrt Real.pi *
            (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤ (d : ℝ) :=
        (mul_le_mul_of_nonneg_left hratio_le (by positivity)).trans_eq
          (div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne')
      have hnonneg : 0 ≤ (d : ℝ) / Real.sqrt Real.pi *
          (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
        have : 0 < (d : ℝ) / 2 := by positivity
        have : 0 < ((d : ℝ) + 1) / 2 := by positivity
        positivity
      exact Real.rpow_le_rpow hnonneg hbd (by positivity)
  have harg :
      Tendsto (fun M : ℕ ↦
        Real.pi * (((M : ℝ) - 1) / ((N M) * Real.sqrt Real.pi) *
          (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2))) ^
          (1 / ((M : ℝ) - 1))) atTop (𝓝 (Real.pi / a)) := by
    have hprod := (tendsto_const_nhds (x := Real.pi)).mul (h_gamma_lim.mul h_inv_N)
    rw [one_mul, ← div_eq_mul_inv] at hprod
    refine hprod.congr' ?_
    rcases hΘ with ⟨c₁, _, hc₁, _, hN⟩
    filter_upwards [hN, eventually_ge_atTop 3] with M hM hM3
    have hN_pos : 0 < N M := lt_of_lt_of_le (by positivity) hM.1
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM3; linarith
    have hγ_nonneg : 0 ≤ ((M : ℝ) - 1) / Real.sqrt Real.pi *
        (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2)) := by
      have : 0 < ((M : ℝ) - 1) / 2 := by positivity
      have : 0 < (M : ℝ) / 2 := by linarith
      positivity
    have hrew : ((M : ℝ) - 1) / ((N M) * Real.sqrt Real.pi) *
        (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2)) =
        (((M : ℝ) - 1) / Real.sqrt Real.pi *
          (Real.Gamma (((M : ℝ) - 1) / 2) / Real.Gamma ((M : ℝ) / 2))) / N M := by ring
    rw [hrew, Real.div_rpow hγ_nonneg hN_pos.le]
    ring
  exact (Real.continuous_cos.tendsto _).comp harg

end Papers.arxiv_1105_4279
