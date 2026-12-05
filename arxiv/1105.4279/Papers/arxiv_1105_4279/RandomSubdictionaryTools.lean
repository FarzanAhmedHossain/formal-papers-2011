module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1105_4279.Defs
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.Concentration.Bennett

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Concentration and Decoupling Tools for Random Subdictionaries (`arXiv:1105.4279v1`)

This module provides the probability and matrix-concentration machinery used by
`Papers.«arxiv-1105.4279».RandomSubdictionary` to prove the random subdictionary conditioning bound
for Theorem 15 (`thm:RSP`, Section V-B) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Realification & complex rank-one Matrix Bernstein**
   (`complex_matrix_bernstein_rankOne_bernoulli`);
2. **Hollow Gram monotonicity & Chebyshev Poissonization** (`poissonization_powersetCard_le`);
3. **Elementary reverse-Markov tail decoupling** (`decoupling_bernoulliProd_le`).
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
  InnerProductSpace

/-! ### Part 1: Realification and Complex Rank-One Bernoulli Matrix Bernstein -/

private lemma toEuclideanLin_ofLp {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma norm_toEuclideanLin_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def realify {d : Type*} (A : Matrix d d ℂ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl r, Sum.inl c => (A r c).re
    | Sum.inl r, Sum.inr c => -(A r c).im
    | Sum.inr r, Sum.inl c => (A r c).im
    | Sum.inr r, Sum.inr c => (A r c).re

private lemma realify_add {d : Type*} (A B : Matrix d d ℂ) :
    realify (A + B) = realify A + realify B := by
  ext i j; cases i <;> cases j <;> simp [realify, neg_add_rev, add_comm]

private lemma realify_smul_real {d : Type*} (c : ℝ) (A : Matrix d d ℂ) :
    realify ((c : ℂ) • A) = c • realify A := by
  ext i j; cases i <;> cases j <;> simp [realify]

private lemma realify_sum {ι d : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ) :
    realify (∑ i ∈ s, f i) = ∑ i ∈ s, realify (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext i j; cases i <;> cases j <;> simp [realify]
  | @insert a s ha ih => simp [Finset.sum_insert ha, realify_add, ih]

private lemma realify_mul {d : Type*} [Fintype d] (A B : Matrix d d ℂ) :
    realify (A * B) = realify A * realify B := by
  ext i j
  cases i <;> cases j <;>
    simp only [realify, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, neg_mul, mul_neg, sub_eq_add_neg] <;>
    ring

private lemma realify_isSymm_of_isHermitian {d : Type*} {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (realify A).IsSymm := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij := congrFun (congrFun hA.eq j) i
      simpa [realify, Matrix.conjTranspose_apply] using (congrArg Complex.re hij).symm
    | inr j =>
      have hij := congrFun (congrFun hA.eq j) i
      simpa [realify, Matrix.conjTranspose_apply] using (congrArg Complex.im hij).symm
  | inr i =>
    cases j with
    | inl j =>
      have hij := congrFun (congrFun hA.eq j) i
      have h := congrArg Complex.im hij
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      simp only [realify, Matrix.transpose_apply, Matrix.of_apply]
      linarith
    | inr j =>
      have hij := congrFun (congrFun hA.eq j) i
      simpa [realify, Matrix.conjTranspose_apply] using (congrArg Complex.re hij).symm

private noncomputable def realifyEquiv {d : Type*} [Fintype d] :
    EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d ⊕ d) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i ↦ (x.ofLp i).re) (fun i ↦ (x.ofLp i).im))
  invFun y := WithLp.toLp 2 (fun i ↦ ⟨y.ofLp (Sum.inl i), y.ofLp (Sum.inr i)⟩)
  map_add' _ _ := by ext k; cases k <;> simp
  map_smul' _ _ := by ext k; cases k <;> simp
  left_inv _ := by ext i; simp
  right_inv _ := by ext k; cases k <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(x.ofLp i).re‖ ^ 2 + ‖(x.ofLp i).im‖ ^ 2 = ‖x.ofLp i‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma realifyEquiv_toEuclideanLin {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (x : EuclideanSpace ℂ d) :
    realifyEquiv (A.toEuclideanLin x) = (realify A).toEuclideanLin (realifyEquiv x) := by
  ext k
  cases k with
  | inl r =>
    change ((A.toEuclideanLin x).ofLp r).re = ((realify A).toEuclideanLin (realifyEquiv x)).ofLp _
    rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Complex.re_sum, Complex.mul_re,
      realify, Matrix.of_apply, realifyEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg, Finset.sum_add_distrib]
  | inr r =>
    change ((A.toEuclideanLin x).ofLp r).im = ((realify A).toEuclideanLin (realifyEquiv x)).ofLp _
    rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Complex.im_sum, Complex.mul_im,
      realify, Matrix.of_apply, realifyEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_realify {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    ‖realify A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
    set x := realifyEquiv.symm y
    have hy : y = realifyEquiv x := (realifyEquiv.apply_symm_apply y).symm
    change ‖(realify A).toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖
    rw [hy, ← realifyEquiv_toEuclideanLin, realifyEquiv.norm_map, realifyEquiv.norm_map]
    exact norm_toEuclideanLin_le A x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (realify A)) fun x ↦ ?_
    change ‖A.toEuclideanLin x‖ ≤ ‖realify A‖ * ‖x‖
    calc ‖A.toEuclideanLin x‖
        = ‖realifyEquiv (A.toEuclideanLin x)‖ := (realifyEquiv.norm_map _).symm
      _ = ‖(realify A).toEuclideanLin (realifyEquiv x)‖ := by rw [realifyEquiv_toEuclideanLin]
      _ ≤ ‖realify A‖ * ‖realifyEquiv x‖ := norm_toEuclideanLin_le (realify A) (realifyEquiv x)
      _ = ‖realify A‖ * ‖x‖ := by rw [realifyEquiv.norm_map]

theorem l2_opNorm_le_of_isHermitian_inner_le {d : Type*} [Fintype d] [DecidableEq d]
    {W : Matrix d d ℂ} (hW : W.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hinner : ∀ u : EuclideanSpace ℂ d, ‖u‖ = 1 → ‖⟪u, W.toEuclideanLin u⟫_ℂ‖ ≤ C) :
    ‖W‖ ≤ C := by
  rw [hW.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
  set u := hW.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
  have heig : W.toEuclideanLin u = (hW.eigenvalues i : ℂ) • u := by
    ext k; rw [toEuclideanLin_ofLp]; simpa [u] using congrFun (hW.mulVec_eigenvectorBasis i) k
  have h1 : ‖⟪u, W.toEuclideanLin u⟫_ℂ‖ = ‖hW.eigenvalues i‖ := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]; simp
  simpa [h1] using hinner u hu

theorem vecMulVec_star_isHermitian {d : Type*} (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_star_sq {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)) ^ 2 =
      ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_star_eq_norm_sq (v k)]; ring

theorem inner_vecMulVec_star {d : Type*} [Fintype d] [DecidableEq d]
    (v : d → ℂ) (x : EuclideanSpace ℂ d) :
    ⟪x, (Matrix.vecMulVec v (star v)).toEuclideanLin x⟫_ℂ =
      ((‖⟪WithLp.toLp 2 v, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪x, (Matrix.vecMulVec v (star v)).toEuclideanLin x⟫_ℂ =
      ⟪WithLp.toLp 2 v, x⟫_ℂ * star ⟪WithLp.toLp 2 v, x⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def, toEuclideanLin_ofLp,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, mul_star_eq_norm_sq]

private lemma norm_vecMulVec_star_le {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    ‖Matrix.vecMulVec v (star v)‖ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  refine l2_opNorm_le_of_isHermitian_inner_le (vecMulVec_star_isHermitian v) (sq_nonneg _)
    fun u hu ↦ ?_
  rw [inner_vecMulVec_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v) u
  rw [hu, mul_one] at hcs
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hcs

/-- Bernoulli(`δ`) probability measure on `Bool` assigning weight `δ` to `true`. -/
noncomputable def bernoulliBool (δ : ℝ) : Measure Bool :=
  ENNReal.ofReal δ • Measure.dirac true + ENNReal.ofReal (1 - δ) • Measure.dirac false

theorem bernoulliBool_def (δ : ℝ) :
    bernoulliBool δ =
      ENNReal.ofReal δ • Measure.dirac true + ENNReal.ofReal (1 - δ) • Measure.dirac false := by
  rfl

theorem isProbabilityMeasure_bernoulliBool {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (bernoulliBool δ) :=
  ⟨by simp [bernoulliBool, ← ENNReal.ofReal_add hδ0 (sub_nonneg.mpr hδ1)]⟩

/-- Product of `N` independent `bernoulliBool δ` measures on `Fin N → Bool`. -/
noncomputable def bernoulliProd (N : ℕ) (δ : ℝ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N ↦ bernoulliBool δ

theorem bernoulliProd_def (N : ℕ) (δ : ℝ) :
    bernoulliProd N δ = Measure.pi fun _ : Fin N ↦ bernoulliBool δ := by rfl

theorem isProbabilityMeasure_bernoulliProd (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (bernoulliProd N δ) := by
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  dsimp only [bernoulliProd]; infer_instance

/-- Point mass weight of `ω : Fin N → Bool` under `bernoulliProd N δ`. -/
def bernProdWeight {N : ℕ} (δ : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if ω i then δ else 1 - δ

theorem bernProdWeight_def {N : ℕ} (δ : ℝ) (ω : Fin N → Bool) :
    bernProdWeight δ ω = ∏ i : Fin N, if ω i then δ else 1 - δ := by rfl

theorem bernProdWeight_nonneg {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ω : Fin N → Bool) : 0 ≤ bernProdWeight δ ω :=
  Finset.prod_nonneg fun i _ ↦ by cases ω i <;> [exact sub_nonneg.mpr hδ1; exact hδ0]

private lemma bernoulliProd_singleton {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ω : Fin N → Bool) :
    bernoulliProd N δ {ω} = ENNReal.ofReal (bernProdWeight δ ω) := by
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have hsing : ({ω} : Set (Fin N → Bool)) = Set.univ.pi fun i ↦ {ω i} := by
    ext f; simp [funext_iff]
  rw [bernoulliProd, hsing, Measure.pi_pi, bernProdWeight,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by
      cases ω i <;> [exact sub_nonneg.mpr hδ1; exact hδ0])]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω i <;> simp [bernoulliBool]

theorem bernoulliProd_real_eq_sum {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (s : Set (Fin N → Bool)) :
    (bernoulliProd N δ).real s =
      by classical exact ∑ ω : Fin N → Bool, if ω ∈ s then bernProdWeight δ ω else 0 := by
  classical
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  have hs : s = ⋃ ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ s), ({ω} : Set (Fin N → Bool)) := by
    ext ω; simp
  conv_lhs => rw [Measure.real, hs]
  rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x), ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top _ _),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs
  · rw [bernoulliProd_singleton hδ0 hδ1,
      ENNReal.toReal_ofReal (bernProdWeight_nonneg hδ0 hδ1 ω)]
  · rfl

theorem sum_bernProdWeight {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ ω : Fin N → Bool, bernProdWeight δ ω = 1 := by
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  simpa using (bernoulliProd_real_eq_sum (N := N) hδ0 hδ1 Set.univ).symm

theorem integral_bernoulliProd_coord {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (i : Fin N) (g : Bool → E) :
    ∫ ω, g (ω i) ∂(bernoulliProd N δ) = δ • g true + (1 - δ) • g false := by
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have hmp : MeasurePreserving (Function.eval i) (bernoulliProd N δ) (bernoulliBool δ) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ bernoulliBool δ) i
  have hcomp : ∫ ω, g (ω i) ∂(bernoulliProd N δ) = ∫ b, g b ∂(bernoulliBool δ) := by
    rw [← hmp.map_eq, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  rw [hcomp, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, Measure.real, bernoulliBool, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
    Set.indicator_of_mem, smul_eq_mul]
  simp [ENNReal.toReal_ofReal hδ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]

theorem complex_matrix_bernstein_rankOne_bernoulli {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (T : Finset (Fin N)) (v : Fin N → (Fin N → ℂ))
    {L S_op : ℝ} (hL : 0 ≤ L) (hS_op : 0 ≤ S_op)
    (hv : ∀ j ∈ T, ‖WithLp.toLp 2 (v j)‖ ^ 2 ≤ L)
    (hsum : ‖∑ j ∈ T, Matrix.vecMulVec (v j) (star (v j))‖ ≤ S_op)
    {u : ℝ} (hu : 0 ≤ u) :
    (bernoulliProd N δ).real
      {ω | δ * S_op + u ≤
        ‖∑ j ∈ T, ((if ω j then (1 : ℝ) else 0) : ℂ) • Matrix.vecMulVec (v j) (star (v j))‖} ≤
      4 * (N : ℝ) * Real.exp (-(u ^ 2 / 2) / (δ * L * S_op + L * u / 3)) := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have _ : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl ⟨0, hN⟩⟩
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  set μ := bernoulliProd N δ
  let M_mat : Fin N → Matrix (Fin N) (Fin N) ℂ := fun j ↦ Matrix.vecMulVec (v j) (star (v j))
  let Z : Fin N → (Fin N → Bool) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    fun j ω ↦ ((if ω j then (1 : ℝ) else 0) - δ) • realify (M_mat j)
  have hZ_ind : iIndepFun Z μ :=
    (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun j (b : Bool) ↦ ((if b then (1 : ℝ) else 0) - δ) • realify (M_mat j))
      (fun _ ↦ measurable_of_finite _)
  have hZ_meas : ∀ j, AEMeasurable (Z j) μ := fun _ ↦ (measurable_of_finite _).aemeasurable
  have hZ_symm : ∀ j ∈ T, ∀ᵐ ω ∂μ, (Z j ω).IsSymm := fun j _ ↦
    Filter.Eventually.of_forall fun _ ↦
      (realify_isSymm_of_isHermitian (vecMulVec_star_isHermitian (v j))).smul _
  have hZ_mean : ∀ j ∈ T, ∫ ω, Z j ω ∂μ = 0 := fun j _ ↦ by
    dsimp only [Z, μ]
    rw [integral_bernoulliProd_coord (N := N) hδ0 hδ1 j
      (fun b ↦ ((if b then (1 : ℝ) else 0) - δ) • realify (M_mat j))]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_smul, ← add_smul]
    convert zero_smul ℝ (realify (M_mat j)); ring
  have hZ_bdd : ∀ j ∈ T, ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ L := fun j hj ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]
      rw [norm_smul, norm_realify, Real.norm_eq_abs]
      have habs : |(if ω j then (1 : ℝ) else 0) - δ| ≤ 1 := by
        cases ω j <;> simp only [ite_true, Bool.false_eq_true, ite_false, abs_le] <;>
          constructor <;> linarith
      calc |(if ω j then (1 : ℝ) else 0) - δ| * ‖M_mat j‖
          ≤ 1 * ‖WithLp.toLp 2 (v j)‖ ^ 2 :=
            mul_le_mul habs (norm_vecMulVec_star_le (v j)) (norm_nonneg _) zero_le_one
        _ ≤ L := by rw [one_mul]; exact hv j hj
  have hmb := Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas hL hZ_symm hZ_mean hZ_bdd hu
  have hV_eq : ∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ =
      realify (∑ j ∈ T,
        ((δ * (1 - δ) * ‖WithLp.toLp 2 (v j)‖ ^ 2 : ℝ) : ℂ) • M_mat j) := by
    rw [realify_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq (ω : Fin N → Bool) : (Z j ω) ^ 2 =
        (((if ω j then (1 : ℝ) else 0) - δ) ^ 2 * ‖WithLp.toLp 2 (v j)‖ ^ 2) •
          realify (M_mat j) := by
      dsimp only [Z]
      rw [sq, smul_mul_smul_comm, ← sq, ← realify_mul, ← sq, vecMulVec_star_sq,
        realify_smul_real, smul_smul]
    simp_rw [hsq]
    rw [integral_bernoulliProd_coord (N := N) hδ0 hδ1 j
      (fun b ↦ (((if b then (1 : ℝ) else 0) - δ) ^ 2 * ‖WithLp.toLp 2 (v j)‖ ^ 2) •
        realify (M_mat j)), realify_smul_real, smul_smul, smul_smul, ← add_smul]
    congr 1; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hV_norm : ‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ δ * L * S_op := by
    rw [hV_eq, norm_realify]
    set W := ∑ j ∈ T, ((δ * (1 - δ) * ‖WithLp.toLp 2 (v j)‖ ^ 2 : ℝ) : ℂ) • M_mat j
    have hW_herm : W.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (vecMulVec_star_isHermitian (v j)).eq]
    refine l2_opNorm_le_of_isHermitian_inner_le hW_herm (by positivity) fun x hx ↦ ?_
    have hinner_eq : ⟪x, W.toEuclideanLin x⟫_ℂ =
        ((∑ j ∈ T, δ * (1 - δ) * ‖WithLp.toLp 2 (v j)‖ ^ 2 *
          ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [W, map_sum, LinearMap.sum_apply, inner_sum, map_smul, LinearMap.smul_apply,
        inner_smul_right, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [inner_vecMulVec_star]
    rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ by
      have : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1; positivity)]
    have hsum_inner : ∑ j ∈ T, ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2 ≤ S_op := by
      have hS_inner : ⟪x, (∑ j ∈ T, M_mat j).toEuclideanLin x⟫_ℂ =
          ((∑ j ∈ T, ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ ↦ inner_vecMulVec_star (v j) x
      have hle : ‖⟪x, (∑ j ∈ T, M_mat j).toEuclideanLin x⟫_ℂ‖ ≤ S_op := by
        calc ‖⟪x, (∑ j ∈ T, M_mat j).toEuclideanLin x⟫_ℂ‖
            ≤ ‖x‖ * ‖(∑ j ∈ T, M_mat j).toEuclideanLin x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖∑ j ∈ T, M_mat j‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ x) (norm_nonneg _)
          _ = ‖∑ j ∈ T, M_mat j‖ := by rw [hx]; ring
          _ ≤ S_op := hsum
      rwa [hS_inner, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle
    calc ∑ j ∈ T, δ * (1 - δ) * ‖WithLp.toLp 2 (v j)‖ ^ 2 * ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2
        ≤ ∑ j ∈ T, (δ * L) * ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1d : 1 - δ ≤ 1 := by linarith
          calc δ * (1 - δ) * ‖WithLp.toLp 2 (v j)‖ ^ 2
              ≤ δ * 1 * L := mul_le_mul (mul_le_mul_of_nonneg_left h1d hδ0) (hv j hj)
                (sq_nonneg _) (by positivity)
            _ = δ * L := by ring
      _ = δ * L * ∑ j ∈ T, ‖⟪WithLp.toLp 2 (v j), x⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ δ * L * S_op := mul_le_mul_of_nonneg_left hsum_inner (by positivity)
  have hsub :
      {ω | δ * S_op + u ≤
        ‖∑ j ∈ T, ((if ω j then (1 : ℝ) else 0) : ℂ) • M_mat j‖} ⊆
      {ω | u ≤ ‖∑ j ∈ T, Z j ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsplit : ∑ j ∈ T, ((if ω j then (1 : ℝ) else 0) : ℂ) • M_mat j =
        ((δ : ℂ) • ∑ j ∈ T, M_mat j) +
          ∑ j ∈ T, ((((if ω j then (1 : ℝ) else 0) - δ : ℝ) : ℂ)) • M_mat j := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]; congr 1; cases ω j <;> simp
    have hZ_norm : ‖∑ j ∈ T, Z j ω‖ =
        ‖∑ j ∈ T, ((((if ω j then (1 : ℝ) else 0) - δ : ℝ) : ℂ)) • M_mat j‖ := by
      have : ∑ j ∈ T, Z j ω =
          realify (∑ j ∈ T, ((((if ω j then (1 : ℝ) else 0) - δ : ℝ) : ℂ)) • M_mat j) := by
        rw [realify_sum]; exact Finset.sum_congr rfl fun j _ ↦ (realify_smul_real _ _).symm
      rw [this, norm_realify]
    have htri : ‖∑ j ∈ T, ((if ω j then (1 : ℝ) else 0) : ℂ) • M_mat j‖ ≤
        δ * S_op + ‖∑ j ∈ T, Z j ω‖ := by
      rw [hsplit, hZ_norm]
      have h1 : ‖(δ : ℂ) • ∑ j ∈ T, M_mat j‖ ≤ δ * S_op := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ0]
        exact mul_le_mul_of_nonneg_left hsum hδ0
      exact (norm_add_le _ _).trans (by linarith)
    linarith
  have hexp_mono :
      Real.exp (-(u ^ 2 / 2) / (‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ + L * u / 3)) ≤
      Real.exp (-(u ^ 2 / 2) / (δ * L * S_op + L * u / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      by_cases hden : ‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ + L * u / 3 = 0
      · have h0 : ‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ = 0 := by
          have : 0 ≤ L * u / 3 := by positivity
          linarith [norm_nonneg (∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ)]
        have hL0 : L = 0 := by nlinarith
        simp [h0, hL0]
      · have hden_pos : 0 < ‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ + L * u / 3 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hden)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
  calc μ.real {ω | δ * S_op + u ≤
        ‖∑ j ∈ T, ((if ω j then (1 : ℝ) else 0) : ℂ) • M_mat j‖}
      ≤ μ.real {ω | u ≤ ‖∑ j ∈ T, Z j ω‖} := measureReal_mono hsub
    _ ≤ 2 * (Fintype.card (Fin N ⊕ Fin N) : ℝ) *
        Real.exp (-(u ^ 2 / 2) / (‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ + L * u / 3)) := hmb
    _ = 4 * (N : ℝ) *
        Real.exp (-(u ^ 2 / 2) / (‖∑ j ∈ T, ∫ ω, (Z j ω) ^ 2 ∂μ‖ + L * u / 3)) := by
        simp [Fintype.card_sum]; ring
    _ ≤ 4 * (N : ℝ) * Real.exp (-(u ^ 2 / 2) / (δ * L * S_op + L * u / 3)) :=
        mul_le_mul_of_nonneg_left hexp_mono (by positivity)

/-! ### Part 2: Hollow Gram Monotonicity and Chebyshev Poissonization -/

/-- Diagonal indicator matrix on `Fin N` for a subset `S : Finset (Fin N)`. -/
def diagInd {N : ℕ} (S : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ if j ∈ S then (1 : ℂ) else 0

theorem diagInd_def {N : ℕ} (S : Finset (Fin N)) :
    diagInd S = Matrix.diagonal fun j ↦ if j ∈ S then (1 : ℂ) else 0 := by rfl

/-- Diagonal indicator matrix on `Fin N` for a Boolean selector `b : Fin N → Bool`. -/
def diagBool {N : ℕ} (b : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ if b j then (1 : ℂ) else 0

theorem diagBool_def {N : ℕ} (b : Fin N → Bool) :
    diagBool b = Matrix.diagonal fun j ↦ if b j then (1 : ℂ) else 0 := by rfl

theorem diagBool_eq_diagInd {N : ℕ} (b : Fin N → Bool) :
    diagBool b = diagInd (Finset.univ.filter fun j ↦ b j = true) := by
  ext i j; by_cases hij : i = j <;> simp [diagBool, diagInd, hij]

private lemma norm_diagInd_le_one {N : ℕ} (S : Finset (Fin N)) : ‖diagInd S‖ ≤ 1 := by
  rw [diagInd, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by split_ifs <;> simp

theorem norm_subframe_gram_sub_one_eq_diagInd {M N : ℕ} (F : Matrix (Fin M) (Fin N) ℂ)
    (S : Finset (Fin N)) :
    ‖(subframeMatrix F S)ᴴ * subframeMatrix F S - (1 : Matrix S S ℂ)‖ =
      ‖diagInd S * (Fᴴ * F - 1) * diagInd S‖ := by
  set H : Matrix (Fin N) (Fin N) ℂ := Fᴴ * F - 1
  have hsub : (subframeMatrix F S)ᴴ * subframeMatrix F S - (1 : Matrix S S ℂ) =
      H.submatrix Subtype.val Subtype.val := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [H, subframeMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [hsub]
  let ext0 : EuclideanSpace ℂ S → EuclideanSpace ℂ (Fin N) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if h : i ∈ S then x.ofLp ⟨i, h⟩ else 0)
  have hext0_norm (x : EuclideanSpace ℂ S) : ‖ext0 x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin N, ‖if h : i ∈ S then x.ofLp ⟨i, h⟩ else 0‖ ^ 2 = ∑ i : S, ‖x.ofLp i‖ ^ 2
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi]),
      ← Finset.sum_attach S (fun i ↦ ‖if h : i ∈ S then x.ofLp ⟨i, h⟩ else 0‖ ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  have hext0_lin (x : EuclideanSpace ℂ S) :
      (diagInd S * H * diagInd S).toEuclideanLin (ext0 x) =
        ext0 ((H.submatrix Subtype.val Subtype.val).toEuclideanLin x) := by
    ext i
    rw [toEuclideanLin_ofLp]
    change ((diagInd S * H * diagInd S) *ᵥ (ext0 x).ofLp) i =
      if h : i ∈ S then ((H.submatrix Subtype.val Subtype.val) *ᵥ x.ofLp) ⟨i, h⟩ else 0
    simp only [diagInd, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.submatrix_apply]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj]),
        ← Finset.sum_attach S (fun j ↦ (if j ∈ S then H i j else 0) * (ext0 x).ofLp j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ext0, j.2]
    · simp [hi]
  let res : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ S :=
    fun y ↦ WithLp.toLp 2 (fun i ↦ y.ofLp i.1)
  have hres_norm (y : EuclideanSpace ℂ (Fin N)) : ‖res y‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change ∑ i : S, ‖y.ofLp i.1‖ ^ 2 ≤ ∑ i : Fin N, ‖y.ofLp i‖ ^ 2
    calc ∑ i : S, ‖y.ofLp i.1‖ ^ 2 = ∑ i ∈ S, ‖y.ofLp i‖ ^ 2 :=
          Finset.sum_attach S fun i ↦ ‖y.ofLp i‖ ^ 2
      _ ≤ ∑ i : Fin N, ‖y.ofLp i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hres_lin (y : EuclideanSpace ℂ (Fin N)) :
      (diagInd S * H * diagInd S).toEuclideanLin y =
        ext0 ((H.submatrix Subtype.val Subtype.val).toEuclideanLin (res y)) := by
    rw [← hext0_lin (res y)]
    ext i
    rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp]
    simp only [Matrix.mulVec, dotProduct, diagInd, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [ext0, res, hj]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖(H.submatrix Subtype.val Subtype.val).toEuclideanLin x‖ ≤
      ‖diagInd S * H * diagInd S‖ * ‖x‖
    calc ‖(H.submatrix Subtype.val Subtype.val).toEuclideanLin x‖
        = ‖ext0 ((H.submatrix Subtype.val Subtype.val).toEuclideanLin x)‖ := (hext0_norm _).symm
      _ = ‖(diagInd S * H * diagInd S).toEuclideanLin (ext0 x)‖ := by rw [hext0_lin]
      _ ≤ ‖diagInd S * H * diagInd S‖ * ‖ext0 x‖ := norm_toEuclideanLin_le _ _
      _ = ‖diagInd S * H * diagInd S‖ * ‖x‖ := by rw [hext0_norm]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖(diagInd S * H * diagInd S).toEuclideanLin y‖ ≤
      ‖H.submatrix Subtype.val Subtype.val‖ * ‖y‖
    calc ‖(diagInd S * H * diagInd S).toEuclideanLin y‖
        = ‖ext0 ((H.submatrix Subtype.val Subtype.val).toEuclideanLin (res y))‖ := by rw [hres_lin]
      _ = ‖(H.submatrix Subtype.val Subtype.val).toEuclideanLin (res y)‖ := hext0_norm _
      _ ≤ ‖H.submatrix Subtype.val Subtype.val‖ * ‖res y‖ := norm_toEuclideanLin_le _ _
      _ ≤ ‖H.submatrix Subtype.val Subtype.val‖ * ‖y‖ :=
          mul_le_mul_of_nonneg_left (hres_norm y) (norm_nonneg _)

theorem norm_diagInd_mono {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    ‖diagInd A * H * diagInd A‖ ≤ ‖diagInd B * H * diagInd B‖ := by
  have hL : diagInd A * diagInd B = diagInd A := by
    rw [diagInd, diagInd, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; by_cases hj : j ∈ A
    · simp [hj, hAB hj]
    · simp [hj]
  have hR : diagInd B * diagInd A = diagInd A := by
    rw [diagInd, diagInd, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; by_cases hj : j ∈ A
    · simp [hj, hAB hj]
    · simp [hj]
  have hmul : diagInd A * (diagInd B * H * diagInd B) * diagInd A = diagInd A * H * diagInd A := by
    simp only [Matrix.mul_assoc]; rw [hR, ← Matrix.mul_assoc, hL]
  rw [← hmul]
  calc ‖diagInd A * (diagInd B * H * diagInd B) * diagInd A‖
      ≤ ‖diagInd A * (diagInd B * H * diagInd B)‖ * ‖diagInd A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖diagInd A‖ * ‖diagInd B * H * diagInd B‖) * ‖diagInd A‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖diagInd B * H * diagInd B‖) * 1 := by
        gcongr <;> exact norm_diagInd_le_one A
    _ = ‖diagInd B * H * diagInd B‖ := by ring

private lemma powersetCard_frac_mono {N K s : ℕ} (hKs : K ≤ s) (hsN : s ≤ N)
    (P : Finset (Fin N) → Prop) [DecidablePred P]
    (hP : ∀ A B : Finset (Fin N), A ⊆ B → P A → P B) :
    (((Finset.univ.powersetCard K).filter P).card : ℝ) /
      ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ) ≤
    (((Finset.univ.powersetCard s).filter P).card : ℝ) /
      ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).card : ℝ) := by
  have hcardK : (Finset.univ.powersetCard K : Finset (Finset (Fin N))).card = N.choose K := by simp
  have hcards : (Finset.univ.powersetCard s : Finset (Finset (Fin N))).card = N.choose s := by simp
  rw [hcardK, hcards, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (hKs.trans hsN)))
    (Nat.cast_pos.mpr (Nat.choose_pos hsN))]
  let pairs := ((Finset.univ.powersetCard K).filter P ×ˢ
    (Finset.univ.powersetCard s).filter P).filter fun p ↦ p.1 ⊆ p.2
  have hleft : pairs.card =
      ((Finset.univ.powersetCard K).filter P).card * (N - K).choose (s - K) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := pairs)
      (t := (Finset.univ.powersetCard K).filter P)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    have hconst (A : Finset (Fin N)) (hA : A ∈ (Finset.univ.powersetCard K).filter P) :
        (pairs.filter fun p ↦ p.1 = A).card = (N - K).choose (s - K) := by
      have hA_card : A.card = K := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hPA : P A := (Finset.mem_filter.mp hA).2
      have hbij : (pairs.filter fun p ↦ p.1 = A).card =
          ((Finset.univ \ A).powersetCard (s - K)).card := by
        refine Finset.card_bij (fun p _ ↦ p.2 \ A) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun C hC ↦ ?_)
        · rcases Finset.mem_filter.mp hp with ⟨hp_pairs, rfl⟩
          rcases Finset.mem_filter.mp hp_pairs with ⟨hp_prod, hsub⟩
          have hB_card : p.2.card = s :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
              (Finset.mem_product.mp hp_prod).2).1).2
          exact Finset.mem_powersetCard.mpr
            ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩,
              by rw [Finset.card_sdiff_of_subset hsub, hB_card, hA_card]⟩
        · rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_pairs, h1⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_pairs, h2⟩
          refine Prod.ext (h1.trans h2.symm) ?_
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hp₁_pairs).2,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hp₂_pairs).2, h1, h2, heq]
        · rcases Finset.mem_powersetCard.mp hC with ⟨hC_sub, hC_card⟩
          have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun x hxA hxC ↦
            (Finset.mem_sdiff.mp (hC_sub hxC)).2 hxA
          refine ⟨(A, A ∪ C), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hA, Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                by rw [Finset.card_union_of_disjoint hdisj, hA_card, hC_card]; omega⟩,
                hP A (A ∪ C) Finset.subset_union_left hPA⟩⟩, Finset.subset_union_left⟩, rfl⟩,
            Finset.union_sdiff_cancel_left hdisj⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, hA_card]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hright : pairs.card ≤ ((Finset.univ.powersetCard s).filter P).card * s.choose K := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := pairs)
      (t := (Finset.univ.powersetCard s).filter P)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    calc ∑ B ∈ (Finset.univ.powersetCard s).filter P, (pairs.filter fun p ↦ p.2 = B).card
        ≤ ∑ _B ∈ (Finset.univ.powersetCard s).filter P, s.choose K := by
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hB_card : B.card = s :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
          have hle : (pairs.filter fun p ↦ p.2 = B).card ≤ (B.powersetCard K).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_)
              (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm))
            rcases Finset.mem_filter.mp hp with ⟨hp_pairs, hB'⟩
            rcases Finset.mem_filter.mp hp_pairs with ⟨hp_prod, hsub⟩
            exact Finset.mem_powersetCard.mpr ⟨hB' ▸ hsub,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
                (Finset.mem_product.mp hp_prod).1).1).2⟩
          simpa [Finset.card_powersetCard, hB_card] using hle
      _ = ((Finset.univ.powersetCard s).filter P).card * s.choose K := by
          rw [Finset.sum_const, smul_eq_mul]
  have hid : N.choose s * s.choose K = N.choose K * (N - K).choose (s - K) := Nat.choose_mul hKs
  have hnat : ((Finset.univ.powersetCard K).filter P).card * N.choose s *
      (N - K).choose (s - K) ≤
      ((Finset.univ.powersetCard s).filter P).card * N.choose K * (N - K).choose (s - K) := by
    calc ((Finset.univ.powersetCard K).filter P).card * N.choose s * (N - K).choose (s - K)
        = pairs.card * N.choose s := by rw [hleft]; ring
      _ ≤ (((Finset.univ.powersetCard s).filter P).card * s.choose K) * N.choose s :=
            Nat.mul_le_mul_right _ hright
      _ = ((Finset.univ.powersetCard s).filter P).card * (N.choose s * s.choose K) := by ring
      _ = ((Finset.univ.powersetCard s).filter P).card * N.choose K * (N - K).choose (s - K) := by
            rw [hid]; ring
  exact_mod_cast Nat.le_of_mul_le_mul_right hnat (Nat.choose_pos (by omega))

private lemma chebyshev_bernoulliProd_card_ge {N K : ℕ} (hK1 : 1 ≤ K)
    {δ : ℝ} (hδ_eq : δ = 4 * (K : ℝ) / (N : ℝ)) (hN : 0 < N) (hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) ≤
      (bernoulliProd N δ).real {ω | K ≤ (Finset.univ.filter fun j ↦ ω j = true).card} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; positivity
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  set μ := bernoulliProd N δ
  let Z : Fin N → (Fin N → Bool) → ℝ := fun j ω ↦ (if ω j then (1 : ℝ) else 0) - δ
  have hZ_ind : iIndepFun Z μ :=
    (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ (b : Bool) ↦ (if b then (1 : ℝ) else 0) - δ) (fun _ ↦ measurable_of_finite _)
  have hZ_mean (j : Fin N) : ∫ ω, Z j ω ∂μ = 0 := by
    have h := integral_bernoulliProd_coord (N := N) hδ0 hδ1 j
      (fun b ↦ (if b then (1 : ℝ) else 0) - δ)
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul] at h
    change ∫ ω, ((if ω j then (1 : ℝ) else 0) - δ) ∂(bernoulliProd N δ) = 0
    linarith
  have hZ_sq (j : Fin N) : ∫ ω, (Z j ω) ^ 2 ∂μ = δ * (1 - δ) := by
    have h := integral_bernoulliProd_coord (N := N) hδ0 hδ1 j
      (fun b ↦ ((if b then (1 : ℝ) else 0) - δ) ^ 2)
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul] at h
    change ∫ ω, ((if ω j then (1 : ℝ) else 0) - δ) ^ 2 ∂(bernoulliProd N δ) = δ * (1 - δ)
    linarith
  have hNd : (N : ℝ) * δ = 4 * (K : ℝ) := by rw [hδ_eq]; field_simp [hN_pos.ne']
  have hvar_le : ∫ ω, (∑ j : Fin N, Z j ω) ^ 2 ∂μ ≤ 4 * (K : ℝ) := by
    have hexp (ω : Fin N → Bool) :
        (∑ j : Fin N, Z j ω) ^ 2 =
          ∑ j : Fin N, (Z j ω) ^ 2 + ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, Z j ω * Z k ω := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq]
    simp_rw [hexp]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hcross : ∑ j : Fin N, ∫ ω, (∑ k ∈ Finset.univ.erase j, Z j ω * Z k ω) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
        (hZ_ind.indepFun (Finset.ne_of_mem_erase hk).symm)
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable, hZ_mean j, zero_mul]
    rw [hcross, add_zero]
    simp only [hZ_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1d : 1 - δ ≤ 1 := by linarith
    calc (N : ℝ) * (δ * (1 - δ)) = ((N : ℝ) * δ) * (1 - δ) := by ring
      _ ≤ (4 * (K : ℝ)) * 1 := by rw [hNd]; gcongr
      _ = 4 * (K : ℝ) := mul_one _
  set bad : Set (Fin N → Bool) := {ω | (Finset.univ.filter fun j ↦ ω j = true).card < K}
  have hbad_le : 9 * (K : ℝ) ^ 2 * μ.real bad ≤ ∫ ω, (∑ j : Fin N, Z j ω) ^ 2 ∂μ := by
    have hpoint (ω : Fin N → Bool) :
        (if ω ∈ bad then 9 * (K : ℝ) ^ 2 else 0) ≤ (∑ j : Fin N, Z j ω) ^ 2 := by
      split_ifs with hω
      · have hlt : ((Finset.univ.filter fun j ↦ ω j = true).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast le_of_lt hω
        have hsum_eq : ∑ j : Fin N, Z j ω =
            ((Finset.univ.filter fun j ↦ ω j = true).card : ℝ) - 4 * (K : ℝ) := by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, hNd]
        rw [hsum_eq]; nlinarith
      · exact sq_nonneg _
    have hint := integral_mono (Integrable.of_finite (μ := μ))
      (Integrable.of_finite (μ := μ)) hpoint
    have hleft : ∫ ω, (if ω ∈ bad then 9 * (K : ℝ) ^ 2 else 0) ∂μ =
        9 * (K : ℝ) ^ 2 * μ.real bad := by
      have hint_left : Integrable (fun ω ↦ if ω ∈ bad then 9 * (K : ℝ) ^ 2 else 0) μ :=
        Integrable.of_finite
      rw [integral_fintype hint_left, bernoulliProd_real_eq_sum hδ0 hδ1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Measure.real, bernoulliProd_singleton hδ0 hδ1,
        ENNReal.toReal_ofReal (bernProdWeight_nonneg hδ0 hδ1 ω)]
      split_ifs <;> simp [smul_eq_mul, mul_comm]
    linarith
  have hbad_prob : μ.real bad ≤ 4 / 9 := by
    have hK1_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    have h1 : 9 * (K : ℝ) ^ 2 * μ.real bad ≤ 4 * (K : ℝ) := hbad_le.trans hvar_le
    have h3 : 9 * (K : ℝ) * μ.real bad ≤ 4 :=
      (mul_le_mul_iff_right₀ hK_pos).mp (by linarith : (K : ℝ) * (9 * (K : ℝ) * μ.real bad) ≤ _)
    have hp : 0 ≤ μ.real bad := measureReal_nonneg
    nlinarith
  have hcompl : {ω : Fin N → Bool | K ≤ (Finset.univ.filter fun j ↦ ω j = true).card} = badᶜ := by
    ext ω; simp [bad]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

private lemma bernoulliProd_real_supp_eq {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset (Fin N) → Prop) [DecidablePred Q] :
    (bernoulliProd N δ).real {ω | Q (Finset.univ.filter fun j ↦ ω j = true)} =
      ∑ s ∈ Finset.range (N + 1),
        δ ^ s * (1 - δ) ^ (N - s) * (((Finset.univ.powersetCard s).filter Q).card : ℝ) := by
  let supp : (Fin N → Bool) → Finset (Fin N) := fun ω ↦ Finset.univ.filter fun j ↦ ω j = true
  have hbij_weight (S : Finset (Fin N)) :
      bernProdWeight δ (fun j ↦ decide (j ∈ S)) = δ ^ S.card * (1 - δ) ^ (N - S.card) := by
    rw [bernProdWeight, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ S)]
    have h1 : (Finset.univ.filter fun j : Fin N ↦ j ∈ S) = S := by ext j; simp
    have h2 : (Finset.univ.filter fun j : Fin N ↦ j ∉ S) = Finset.univ \ S := by ext j; simp
    rw [h1, h2]
    have hp1 : ∏ j ∈ S, (if decide (j ∈ S) then δ else 1 - δ) = ∏ _j ∈ S, δ :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    have hp2 : ∏ j ∈ Finset.univ \ S, (if decide (j ∈ S) then δ else 1 - δ) =
        ∏ _j ∈ Finset.univ \ S, (1 - δ) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
    rw [hp1, hp2, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hrew : (bernoulliProd N δ).real {ω | Q (Finset.univ.filter fun j ↦ ω j = true)} =
      ∑ ω : Fin N → Bool, if Q (supp ω) then bernProdWeight δ ω else 0 := by
    rw [bernoulliProd_real_eq_sum hδ0 hδ1]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hQ : Q (supp ω)
    · have hmem : ω ∈ {ω | Q (Finset.univ.filter fun j ↦ ω j = true)} := hQ
      simp [hQ, hmem]
    · have hmem : ω ∉ {ω | Q (Finset.univ.filter fun j ↦ ω j = true)} := hQ
      simp [hQ, hmem]
  rw [hrew]
  have hbij : ∑ ω : Fin N → Bool, (if Q (supp ω) then bernProdWeight δ ω else 0) =
      ∑ S : Finset (Fin N), if Q S then δ ^ S.card * (1 - δ) ^ (N - S.card) else 0 := by
    refine Finset.sum_bij (fun ω _ ↦ supp ω) (fun _ _ ↦ Finset.mem_univ _)
      (fun ω₁ _ ω₂ _ h ↦ funext fun j ↦ ?_) (fun S _ ↦ ⟨fun j ↦ decide (j ∈ S),
        Finset.mem_univ _, by ext j; simp [supp]⟩) (fun ω _ ↦ ?_)
    · have hj := Finset.ext_iff.mp h j
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
    · have hω : ω = fun j ↦ decide (j ∈ supp ω) := by
        funext j; cases h : ω j <;> simp [supp, h]
      split_ifs
      · conv_lhs => rw [hω]; rw [hbij_weight]
      · rfl
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin N))))
    (t := Finset.range (N + 1)) (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfilt : (Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = s) =
      Finset.univ.powersetCard s := by ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_congr rfl fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem poissonization_powersetCard_le {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    {δ : ℝ} (hδ_eq : δ = 4 * (K : ℝ) / (N : ℝ)) (hδ1 : δ ≤ 1)
    (P : Finset (Fin N) → Prop) [DecidablePred P]
    (hP : ∀ A B : Finset (Fin N), A ⊆ B → P A → P B) :
    (((Finset.univ.powersetCard K).filter P).card : ℝ) /
      ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ) ≤
      2 * (bernoulliProd N δ).real {ω | P (Finset.univ.filter fun j ↦ ω j = true)} := by
  have hN : 0 < N := lt_of_lt_of_le hK1 hKN
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; positivity
  set f : ℝ := (((Finset.univ.powersetCard K).filter P).card : ℝ) /
    ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ)
  have hmain : f * (bernoulliProd N δ).real
      {ω | K ≤ (Finset.univ.filter fun j ↦ ω j = true).card} ≤
      (bernoulliProd N δ).real {ω | P (Finset.univ.filter fun j ↦ ω j = true)} := by
    rw [bernoulliProd_real_supp_eq hδ0 hδ1 (fun S ↦ K ≤ S.card),
      bernoulliProd_real_supp_eq hδ0 hδ1 P, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hw : 0 ≤ δ ^ s * (1 - δ) ^ (N - s) := by
      have : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1; positivity
    by_cases hKs : K ≤ s
    · have hfilt : ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).filter
          fun S ↦ K ≤ S.card) = Finset.univ.powersetCard s :=
        Finset.filter_true_of_mem fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]; exact hKs
      rw [hfilt]
      have hcs_pos : (0 : ℝ) <
          ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).card : ℝ) := by
        simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.cast_pos.mpr (Nat.choose_pos hsN)
      have hmul := (le_div_iff₀ hcs_pos).mp (powersetCard_frac_mono hKs hsN P hP)
      calc f * (δ ^ s * (1 - δ) ^ (N - s) *
            ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).card : ℝ))
          = (δ ^ s * (1 - δ) ^ (N - s)) *
              (f * ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).card : ℝ)) := by ring
        _ ≤ (δ ^ s * (1 - δ) ^ (N - s)) *
              (((Finset.univ.powersetCard s).filter P).card : ℝ) :=
            mul_le_mul_of_nonneg_left hmul hw
    · have hfilt : ((Finset.univ.powersetCard s : Finset (Finset (Fin N))).filter
          fun S ↦ K ≤ S.card) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun S hS ↦ by
          rw [(Finset.mem_powersetCard.mp hS).2]; exact hKs
      rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero]
      exact mul_nonneg hw (Nat.cast_nonneg _)
  have hcheb := chebyshev_bernoulliProd_card_ge hK1 hδ_eq hN hδ1
  have hf0 : 0 ≤ f := by positivity
  nlinarith

/-! ### Part 3: Elementary Reverse-Markov Tail Decoupling -/

private lemma card_bool_pair_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    4 * (Finset.univ.filter fun η : Fin N → Bool ↦ η i = true ∧ η j = false).card = 2 ^ N := by
  let S (a b : Bool) : Finset (Fin N → Bool) :=
    Finset.univ.filter fun η : Fin N → Bool ↦ η i = a ∧ η j = b
  have hflip (k : Fin N) (a b a' b' : Bool)
      (hmap : ∀ η : Fin N → Bool, (η i = a ∧ η j = b) ↔
        ((if i = k then !(η i) else η i) = a' ∧ (if j = k then !(η j) else η j) = b')) :
      (S a b).card = (S a' b').card := by
    refine Finset.card_bij (fun η _ r ↦ if r = k then !(η r) else η r)
      (fun η hη ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmap η).mp (Finset.mem_filter.mp hη).2⟩)
      (fun _ _ _ _ heq ↦ funext fun r ↦ by
        have hr := congrFun heq r; by_cases hrk : r = k <;> simp_all)
      (fun η hη ↦ ⟨fun r ↦ if r = k then !(η r) else η r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmap (fun r ↦ if r = k then !(η r) else η r)).mpr (by
            have h := (Finset.mem_filter.mp hη).2
            constructor <;> split_ifs <;> simp_all)⟩,
        funext fun r ↦ by by_cases hrk : r = k <;> simp [hrk]⟩)
  have hc1 : (S true true).card = (S true false).card :=
    hflip j true true true false fun η ↦ by simp [hij]
  have hc2 : (S false false).card = (S true false).card :=
    hflip i false false true false fun η ↦ by simp [hij.symm]
  have hc3 : (S false true).card = (S true false).card :=
    (hflip j false true false false fun η ↦ by simp [hij]).trans hc2
  have hdisj (a₁ b₁ a₂ b₂ : Bool) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) : Disjoint (S a₁ b₁) (S a₂ b₂) :=
    Finset.disjoint_left.mpr fun η h₁ h₂ ↦ by
      have ⟨ha₁, hb₁⟩ := (Finset.mem_filter.mp h₁).2
      have ⟨ha₂, hb₂⟩ := (Finset.mem_filter.mp h₂).2
      rcases hne with h | h
      · exact h (ha₁.symm.trans ha₂)
      · exact h (hb₁.symm.trans hb₂)
  have huniv : (Finset.univ : Finset (Fin N → Bool)) =
      (S true true ∪ S true false) ∪ (S false true ∪ S false false) := by
    ext η; cases h1 : η i <;> cases h2 : η j <;> simp [S, h1, h2]
  have htot : 2 ^ N = (S true true).card + (S true false).card +
      (S false true).card + (S false false).card := by
    have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
    rw [← hcard, huniv, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · ring
    · exact hdisj _ _ _ _ (Or.inr (by decide))
    · exact hdisj _ _ _ _ (Or.inr (by decide))
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj _ _ _ _ (Or.inl (by decide)),
            hdisj _ _ _ _ (Or.inl (by decide))⟩,
          Finset.disjoint_union_right.mpr ⟨hdisj _ _ _ _ (Or.inl (by decide)),
            hdisj _ _ _ _ (Or.inl (by decide))⟩⟩
  change 4 * (S true false).card = 2 ^ N
  omega

private lemma hollow_hermitian_decoupling_count {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) {t : ℝ} (ht : 0 < t) (htA : t < ‖A‖) :
    (1 / 50 : ℝ) * (2 ^ N : ℝ) ≤
      (((Finset.univ : Finset (Fin N → Bool)).filter fun η ↦
        (48 / 100 : ℝ) * t < ‖diagBool η * A * diagBool (fun i ↦ !(η i))‖).card : ℝ) := by
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    rw [Subsingleton.elim A 0, norm_zero] at htA; linarith
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hA_pos : 0 < ‖A‖ := ht.trans htA
  have ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin N)))
    Finset.univ_nonempty (fun i ↦ ‖hA.eigenvalues i‖₊)
  have hnorm_eq : ‖A‖ = ‖hA.eigenvalues i₀‖ := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    change ((Finset.univ.sup fun i : Fin N ↦ ‖hA.eigenvalues i‖₊ : ℝ≥0) : ℝ) = _
    rw [hi₀]; rfl
  set u := hA.eigenvectorBasis i₀
  have hu : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  have huA : ‖⟪u, A.toEuclideanLin u⟫_ℂ‖ = ‖A‖ := by
    have heig : A.toEuclideanLin u = (hA.eigenvalues i₀ : ℂ) • u := by
      ext k; rw [toEuclideanLin_ofLp]; simpa [u] using congrFun (hA.mulVec_eigenvectorBasis i₀) k
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hnorm_eq]; simp
  let P (η : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ := diagBool η
  let Q (η : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ := diagBool (fun i ↦ !(η i))
  let W (η : Fin N → Bool) : ℂ := ⟪u, (P η * A * Q η).toEuclideanLin u⟫_ℂ
  have hW_expand (η : Fin N → Bool) :
      W η = ∑ i : Fin N, ∑ j : Fin N,
        if η i = true ∧ η j = false then star (u.ofLp i) * A i j * u.ofLp j else 0 := by
    simp only [W, P, Q, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def,
      toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, diagBool, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Bool.eq_false_or_eq_true (η i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (η j) with h2 | h2 <;>
      simp [h1, h2, mul_comm, mul_left_comm, mul_assoc]
  have hsum_W : (4 : ℂ) * ∑ η : Fin N → Bool, W η = (2 ^ N : ℂ) * ⟪u, A.toEuclideanLin u⟫_ℂ := by
    have hinner_exp : ⟪u, A.toEuclideanLin u⟫_ℂ =
        ∑ i : Fin N, ∑ j : Fin N, star (u.ofLp i) * A i j * u.ofLp j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def, toEuclideanLin_ofLp,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hW_expand]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Bool)))]
    rw [hinner_exp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]
      congr 1; exact_mod_cast card_bool_pair_eq hij
  have hsum_norm : (2 ^ N : ℝ) * ‖A‖ ≤ 4 * ∑ η : Fin N → Bool, ‖W η‖ := by
    have h1 : ‖(4 : ℂ) * ∑ η : Fin N → Bool, W η‖ = (2 ^ N : ℝ) * ‖A‖ := by
      rw [hsum_W, norm_mul, huA]; simp
    have h2 : ‖(4 : ℂ) * ∑ η : Fin N → Bool, W η‖ ≤ 4 * ∑ η : Fin N → Bool, ‖W η‖ := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    linarith
  have hprod_half (η : Fin N → Bool) :
      ‖(P η).toEuclideanLin u‖ * ‖(Q η).toEuclideanLin u‖ ≤ 1 / 2 := by
    have hsq_sum : ‖(P η).toEuclideanLin u‖ ^ 2 + ‖(Q η).toEuclideanLin u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      have hu_sq : ∑ i : Fin N, ‖u.ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
      rw [← hu_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp]
      simp only [P, Q, diagBool, Matrix.mulVec_diagonal]
      rcases Bool.eq_false_or_eq_true (η i) with h1 | h1 <;> simp [h1]
    nlinarith [sq_nonneg (‖(P η).toEuclideanLin u‖ - ‖(Q η).toEuclideanLin u‖)]
  have hW_inner_eq (η : Fin N → Bool) (M : Matrix (Fin N) (Fin N) ℂ) :
      ⟪u, (P η * M * Q η).toEuclideanLin u⟫_ℂ =
        ⟪(P η).toEuclideanLin u, M.toEuclideanLin ((Q η).toEuclideanLin u)⟫_ℂ := by
    simp only [P, Q, PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def, toEuclideanLin_ofLp,
      diagBool, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Bool.eq_false_or_eq_true (η i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (η j) with h2 | h2 <;>
      simp [Matrix.mulVec_diagonal, h1, h2, mul_comm, mul_left_comm, mul_assoc]
  have hW_le_A (η : Fin N → Bool) : ‖W η‖ ≤ (1 / 2) * ‖A‖ := by
    calc ‖W η‖ = ‖⟪(P η).toEuclideanLin u, A.toEuclideanLin ((Q η).toEuclideanLin u)⟫_ℂ‖ := by
          rw [← hW_inner_eq η A]
      _ ≤ ‖(P η).toEuclideanLin u‖ * (‖A‖ * ‖(Q η).toEuclideanLin u‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A _) (norm_nonneg _))
      _ = (‖(P η).toEuclideanLin u‖ * ‖(Q η).toEuclideanLin u‖) * ‖A‖ := by ring
      _ ≤ (1 / 2) * ‖A‖ := mul_le_mul_of_nonneg_right (hprod_half η) (norm_nonneg A)
  have hW_le_PAQ (η : Fin N → Bool) : ‖W η‖ ≤ (1 / 2) * ‖P η * A * Q η‖ := by
    have hPP : P η * P η = P η := by
      dsimp only [P]; rw [diagBool, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; cases η j <;> simp
    have hQQ : Q η * Q η = Q η := by
      dsimp only [Q]; rw [diagBool, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; cases η j <;> simp
    have h1 : W η = ⟪(P η).toEuclideanLin u,
        (P η * A * Q η).toEuclideanLin ((Q η).toEuclideanLin u)⟫_ℂ := by
      rw [← hW_inner_eq η (P η * A * Q η)]
      have hmul : P η * (P η * A * Q η) * Q η = P η * A * Q η := by
        simp only [Matrix.mul_assoc]; rw [hQQ, ← Matrix.mul_assoc, hPP]
      rw [hmul]
    calc ‖W η‖
        = ‖⟪(P η).toEuclideanLin u,
            (P η * A * Q η).toEuclideanLin ((Q η).toEuclideanLin u)⟫_ℂ‖ := by rw [h1]
      _ ≤ ‖(P η).toEuclideanLin u‖ * (‖P η * A * Q η‖ * ‖(Q η).toEuclideanLin u‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ _) (norm_nonneg _))
      _ = (‖(P η).toEuclideanLin u‖ * ‖(Q η).toEuclideanLin u‖) * ‖P η * A * Q η‖ := by ring
      _ ≤ (1 / 2) * ‖P η * A * Q η‖ := mul_le_mul_of_nonneg_right (hprod_half η) (norm_nonneg _)
  set good : Finset (Fin N → Bool) := Finset.univ.filter fun η ↦ (24 / 100 : ℝ) * ‖A‖ < ‖W η‖
  have hsplit : ∑ η : Fin N → Bool, ‖W η‖ ≤
      (good.card : ℝ) * ((1 / 2) * ‖A‖) + (2 ^ N : ℝ) * ((24 / 100 : ℝ) * ‖A‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun η : Fin N → Bool ↦ (24 / 100 : ℝ) * ‖A‖ < ‖W η‖)]
    refine add_le_add ?_ ?_
    · calc ∑ η ∈ good, ‖W η‖ ≤ ∑ _η ∈ good, (1 / 2) * ‖A‖ :=
            Finset.sum_le_sum fun η _ ↦ hW_le_A η
        _ = (good.card : ℝ) * ((1 / 2) * ‖A‖) := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ η ∈ Finset.univ.filter (fun η ↦ ¬(24 / 100 : ℝ) * ‖A‖ < ‖W η‖), ‖W η‖
          ≤ ∑ _η ∈ Finset.univ.filter (fun η ↦ ¬(24 / 100 : ℝ) * ‖A‖ < ‖W η‖),
              (24 / 100 : ℝ) * ‖A‖ :=
            Finset.sum_le_sum fun η hη ↦ not_lt.mp (Finset.mem_filter.mp hη).2
        _ ≤ ∑ _η : Fin N → Bool, (24 / 100 : ℝ) * ‖A‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = (2 ^ N : ℝ) * ((24 / 100 : ℝ) * ‖A‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hgood_card : (1 / 50 : ℝ) * (2 ^ N : ℝ) ≤ (good.card : ℝ) := by
    have h1 := hsum_norm.trans (mul_le_mul_of_nonneg_left hsplit (by norm_num))
    nlinarith
  have hsub : good ⊆ Finset.univ.filter fun η ↦ (48 / 100 : ℝ) * t < ‖P η * A * Q η‖ := by
    intro η hη
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by linarith [(Finset.mem_filter.mp hη).2, hW_le_PAQ η]⟩
  exact hgood_card.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

theorem decoupling_bernoulliProd_le {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hdiag : ∀ i, H i i = 0)
    {t B : ℝ} (ht : 0 < t)
    (hB : ∀ η : Fin N → Bool,
      (bernoulliProd N δ).real
        {ω | (48 / 100 : ℝ) * t <
          ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖} ≤ B) :
    (bernoulliProd N δ).real {ω | t < ‖diagBool ω * H * diagBool ω‖} ≤ 50 * B := by
  have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hstep1 :
      (1 / 50 : ℝ) * (2 ^ N : ℝ) *
        (bernoulliProd N δ).real {ω | t < ‖diagBool ω * H * diagBool ω‖} ≤
      ∑ ω : Fin N → Bool, bernProdWeight δ ω *
        (((Finset.univ : Finset (Fin N → Bool)).filter fun η ↦
          (48 / 100 : ℝ) * t <
            ‖diagBool η * (diagBool ω * H * diagBool ω) *
              diagBool (fun i ↦ !(η i))‖).card : ℝ) := by
    rw [bernoulliProd_real_eq_sum hδ0 hδ1, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    have hw := bernProdWeight_nonneg hδ0 hδ1 ω
    split_ifs with hω
    · have hA_herm : (diagBool ω * H * diagBool ω).IsHermitian := by
        have hd_herm : (diagBool ω).IsHermitian := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp only [diagBool, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
            cases ω i <;> simp
          · simp [diagBool, Matrix.conjTranspose_apply, hij, Ne.symm hij]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hd_herm.eq, hH.eq, Matrix.mul_assoc]
      have hA_diag (i : Fin N) : (diagBool ω * H * diagBool ω) i i = 0 := by
        simp [diagBool, Matrix.diagonal_mul, Matrix.mul_diagonal, hdiag i]
      have hcnt := hollow_hermitian_decoupling_count hA_herm hA_diag ht hω
      calc (1 / 50 : ℝ) * (2 ^ N : ℝ) * bernProdWeight δ ω
          = bernProdWeight δ ω * ((1 / 50 : ℝ) * (2 ^ N : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcnt hw
    · rw [mul_zero]; positivity
  have hswap :
      ∑ ω : Fin N → Bool, bernProdWeight δ ω *
        (((Finset.univ : Finset (Fin N → Bool)).filter fun η ↦
          (48 / 100 : ℝ) * t <
            ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖).card : ℝ) =
      ∑ η : Fin N → Bool,
        (bernoulliProd N δ).real
          {ω | (48 / 100 : ℝ) * t <
            ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖} := by
    simp_rw [bernoulliProd_real_eq_sum hδ0 hδ1, Set.mem_ofPred_eq]
    calc _ = ∑ ω : Fin N → Bool, ∑ η : Fin N → Bool,
            if (48 / 100 : ℝ) * t <
              ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖
            then bernProdWeight δ ω else 0 :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
      _ = _ := Finset.sum_comm
  have hstep2 :
      ∑ η : Fin N → Bool,
        (bernoulliProd N δ).real
          {ω | (48 / 100 : ℝ) * t <
            ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖} ≤
      (2 ^ N : ℝ) * B := by
    calc _ ≤ ∑ _η : Fin N → Bool, B := Finset.sum_le_sum fun η _ ↦ hB η
      _ = (2 ^ N : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hcomb := hstep1.trans (hswap.le.trans hstep2)
  have hle := (mul_le_mul_iff_right₀ h2N_pos).mp (by linarith :
    (2 ^ N : ℝ) * ((1 / 50 : ℝ) *
      (bernoulliProd N δ).real {ω | t < ‖diagBool ω * H * diagBool ω‖}) ≤ (2 ^ N : ℝ) * B)
  linarith


end Papers.arxiv_1105_4279
