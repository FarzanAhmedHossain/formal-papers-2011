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
public import Papers.arxiv_1105_4279.RandomSubdictionaryTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm

/-!
# Random Subdictionary Conditioning for Theorem 15 (`arXiv:1105.4279v1`)

This module establishes the random subdictionary conditioning bound needed for **Theorem 15**
(`thm:RSP`, Section V-B) of Dustin G. Mixon, Waheed U. Bajwa, and Robert Calderbank,
*"Frame Coherence and Sparse Signal Processing"* (`arXiv:1105.4279v1`): under `(SCP-1)` (in fact,
under `μ_F ≤ 1 / (10 log N)`) and `1 ≤ K ≤ N / (c₁² ‖F‖₂² log N)` with `c₁ = 37 e`, a uniform
random `K`-column subdictionary `F_S` of a unit norm frame `F ∈ ℂ^{M × N}` satisfies
`‖F_S^* F_S - I_K‖₂ ≤ e^{-1/2}` with probability at least `1 - N⁻¹`.

## Main declarations

* `Papers.«arxiv-1105.4279».powersetCard_subframe_gram_sub_one_gt_le`:
  uniform `K`-subset conditioning bound `P(‖F_S^* F_S - I_K‖₂ > e^{-1/2}) ≤ N⁻¹`.
* `Papers.«arxiv-1105.4279».perm_subframe_gram_sub_one_gt_le`:
  uniform permutation corollary `P(‖F_{π(S₀)}^* F_{π(S₀)} - I_K‖₂ > e^{-1/2}) ≤ N⁻¹`.
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
  InnerProductSpace

/-! ### Part 4: Parameter Bounds and Two-Step Concentration for Fixed `η` -/

private lemma toEuclideanLin_ofLp {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma norm_toEuclideanLin_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

private lemma frame_params_of_scp {M N K : ℕ} {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F) (hK1 : 1 ≤ K)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ))) :
    0 < N ∧ 1 ≤ spectralNorm F ∧ 11 < Real.log (N : ℝ) ∧ (10 ^ 5 : ℝ) ≤ (N : ℝ) ∧ K ≤ N ∧
      (4 * (K : ℝ) / (N : ℝ)) * spectralNorm F ^ 2 * Real.log (N : ℝ) ≤ 4 / 10100 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK1_r : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0; simp only [Nat.cast_zero, zero_div] at hK; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnorm_ge_one : 1 ≤ spectralNorm F := by
    let j₀ : Fin N := ⟨0, hN⟩
    let e : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single j₀ (1 : ℂ))
    have he : ‖e‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      change ∑ j : Fin N, ‖(Pi.single j₀ (1 : ℂ) : Fin N → ℂ) j‖ ^ 2 = 1 ^ 2
      simp [Pi.single_apply, apply_ite norm]
    have hFe : F.toEuclideanLin e = frameCol F j₀ := by
      ext i; rw [toEuclideanLin_ofLp, frameCol_apply]
      change (F *ᵥ (Pi.single j₀ (1 : ℂ) : Fin N → ℂ)) i = F i j₀
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hle := norm_toEuclideanLin_le F e
    rw [he, mul_one, ← spectralNorm_eq_l2_opNorm, hFe, hF.norm_frameCol j₀] at hle
    exact hle
  have hc1_sq : (10100 : ℝ) < c1_ost ^ 2 := by
    have : (1005 / 10 : ℝ) < c1_ost := by rw [c1_ost_def]; linarith [Real.exp_one_gt_d9]
    nlinarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    by_contra hle
    have hden_le : c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    linarith [div_nonpos_of_nonneg_of_nonpos hN_pos.le hden_le]
  have hden_pos : 0 < c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ) := by positivity
  have hK_mul : (K : ℝ) * (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)) ≤ (N : ℝ) :=
    (le_div_iff₀ hden_pos).mp hK
  have hcsq_F : 10100 ≤ c1_ost ^ 2 * spectralNorm F ^ 2 := by
    have hsq : (1 : ℝ) ≤ spectralNorm F ^ 2 := by nlinarith
    nlinarith
  have h10100_log : 10100 * Real.log (N : ℝ) ≤ (N : ℝ) := by
    have h1 : 10100 * Real.log (N : ℝ) ≤ c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcsq_F hlog_pos.le
    nlinarith
  have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by
    have h1lt : (1 : ℝ) < (N : ℝ) := by
      by_contra hle; linarith [Real.log_nonpos hN_pos.le (not_lt.mp hle)]
    have h1ltN : 1 < N := by exact_mod_cast h1lt
    exact_mod_cast (show 2 ≤ N by omega)
  have hexp1_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hN_pos]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_gt_8 : (8 : ℝ) < Real.log (N : ℝ) := by
    by_contra hle
    have hN_le : (N : ℝ) ≤ Real.exp 8 := by
      rw [← Real.exp_log hN_pos]; exact Real.exp_le_exp.mpr (not_lt.mp hle)
    have hexp8 : Real.exp 8 < 5050 := by
      rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    linarith
  have hlog_gt_11 : (11 : ℝ) < Real.log (N : ℝ) := by
    by_contra hle
    have hN_le : (N : ℝ) ≤ Real.exp 11 := by
      rw [← Real.exp_log hN_pos]; exact Real.exp_le_exp.mpr (not_lt.mp hle)
    have hexp11 : Real.exp 11 < 80800 := by
      rw [show (11 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    linarith
  have hKN : K ≤ N := by
    have h1 : (1 : ℝ) ≤ c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ) := by nlinarith
    exact_mod_cast (show (K : ℝ) ≤ (N : ℝ) by nlinarith)
  have hbeta : (4 * (K : ℝ) / (N : ℝ)) * spectralNorm F ^ 2 * Real.log (N : ℝ) ≤ 4 / 10100 := by
    have h1 : (K : ℝ) * spectralNorm F ^ 2 * Real.log (N : ℝ) ≤ (N : ℝ) / 10100 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10100)]
      have h2 : 10100 * ((K : ℝ) * spectralNorm F ^ 2 * Real.log (N : ℝ)) ≤
          (K : ℝ) * (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)) := by
        have hpos : 0 ≤ (K : ℝ) * spectralNorm F ^ 2 * Real.log (N : ℝ) := by positivity
        nlinarith
      linarith
    calc (4 * (K : ℝ) / (N : ℝ)) * spectralNorm F ^ 2 * Real.log (N : ℝ)
        = (4 / (N : ℝ)) * ((K : ℝ) * spectralNorm F ^ 2 * Real.log (N : ℝ)) := by ring
      _ ≤ (4 / (N : ℝ)) * ((N : ℝ) / 10100) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 / 10100 := by field_simp [hN_pos.ne']
  exact ⟨hN, hnorm_ge_one, hlog_gt_11, by linarith, hKN, hbeta⟩

private lemma hollowGram_bounds {M N : ℕ} {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F) (hnorm1 : 1 ≤ spectralNorm F) :
    (Fᴴ * F - (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian ∧
      (∀ i, (Fᴴ * F - (1 : Matrix (Fin N) (Fin N) ℂ)) i i = 0) ∧
      ‖Fᴴ * F - (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ spectralNorm F ^ 2 ∧
      ∀ i, ‖WithLp.toLp 2 (fun k ↦ (Fᴴ * F - (1 : Matrix (Fin N) (Fin N) ℂ)) k i)‖ ^ 2 ≤
        spectralNorm F ^ 2 := by
  set H : Matrix (Fin N) (Fin N) ℂ := Fᴴ * F - 1
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
  have hH_diag (i : Fin N) : H i i = 0 := by simp [H, hF.conjTranspose_mul_self_apply_self i]
  have hH_norm : ‖H‖ ≤ spectralNorm F ^ 2 := by
    refine l2_opNorm_le_of_isHermitian_inner_le hH_herm (sq_nonneg _) fun u hu ↦ ?_
    have hinner : ⟪u, H.toEuclideanLin u⟫_ℂ = ((‖F.toEuclideanLin u‖ ^ 2 - 1 : ℝ) : ℂ) := by
      have hFF : ⟪u, (Fᴴ * F).toEuclideanLin u⟫_ℂ = ((‖F.toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) := by
        have h0 := (Matrix.inner_toEuclideanLin_toEuclideanLin F
          (1 : Matrix (Fin M) (Fin M) ℂ) u).symm
        simp only [Matrix.mul_one] at h0
        simpa [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] using h0
      have h1 : H.toEuclideanLin u = (Fᴴ * F).toEuclideanLin u - u := by
        ext k; rw [toEuclideanLin_ofLp, PiLp.sub_apply, toEuclideanLin_ofLp]
        simp [H, Matrix.sub_mulVec]
      rw [h1, inner_sub_right, hFF, inner_self_eq_norm_sq_to_K, hu]; push_cast; ring
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hFu : ‖F.toEuclideanLin u‖ ≤ spectralNorm F := by
      simpa [hu, spectralNorm_eq_l2_opNorm] using norm_toEuclideanLin_le F u
    have hFu_sq : ‖F.toEuclideanLin u‖ ^ 2 ≤ spectralNorm F ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (spectralNorm_nonneg F) |>.mpr hFu
    constructor <;> nlinarith
  have hcol_norm (i : Fin N) : ‖WithLp.toLp 2 (fun k ↦ H k i)‖ ^ 2 ≤ spectralNorm F ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ k : Fin N, ‖H k i‖ ^ 2 ≤ ∑ k : Fin N, ‖(Fᴴ * F) k i‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; rw [hH_diag k, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · simp [H, hki]
    have hFF_col : ∑ k : Fin N, ‖(Fᴴ * F) k i‖ ^ 2 = ‖Fᴴ.toEuclideanLin (frameCol F i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; rw [toEuclideanLin_ofLp]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, frameCol_apply]
    have hFh_norm : ‖Fᴴ.toEuclideanLin (frameCol F i)‖ ≤ spectralNorm F := by
      have h := norm_toEuclideanLin_le Fᴴ (frameCol F i)
      rw [hF.norm_frameCol i, mul_one, Matrix.l2_opNorm_conjTranspose,
        ← spectralNorm_eq_l2_opNorm] at h
      exact h
    exact hle.trans (hFF_col.le.trans
      (sq_le_sq₀ (norm_nonneg _) (spectralNorm_nonneg F) |>.mpr hFh_norm))
  exact ⟨hH_herm, hH_diag, hH_norm, hcol_norm⟩

private lemma norm_sum_vecMulVec_cols_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (T : Finset (Fin N)) :
    ‖∑ j ∈ T, Matrix.vecMulVec (fun k ↦ M k j) (star fun k ↦ M k j)‖ ≤ ‖M‖ ^ 2 := by
  set S := ∑ j ∈ T, Matrix.vecMulVec (fun k ↦ M k j) (star fun k ↦ M k j)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (vecMulVec_star_isHermitian _).eq
  refine l2_opNorm_le_of_isHermitian_inner_le hS_herm (sq_nonneg _) fun x hx ↦ ?_
  have hinner : ⟪x, S.toEuclideanLin x⟫_ℂ =
      ((∑ j ∈ T, ‖⟪WithLp.toLp 2 (fun k ↦ M k j), x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [S, map_sum, LinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_vecMulVec_star _ x
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∑ j ∈ T, ‖⟪WithLp.toLp 2 (fun k ↦ M k j), x⟫_ℂ‖ ^ 2
      ≤ ∑ j : Fin N, ‖⟪WithLp.toLp 2 (fun k ↦ M k j), x⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ‖Mᴴ.toEuclideanLin x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; rw [toEuclideanLin_ofLp]
        simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, mul_comm]
    _ ≤ (‖Mᴴ‖ * ‖x‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (norm_toEuclideanLin_le Mᴴ x)
    _ = ‖M‖ ^ 2 := by rw [hx, mul_one, Matrix.l2_opNorm_conjTranspose]

private def combineBool {N : ℕ} (T : Finset (Fin N)) (ω₁ ω₂ : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ if i ∈ T then ω₁ i else ω₂ i

private lemma sum_bernProdWeight_combineBool {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (T : Finset (Fin N)) (f : (Fin N → Bool) → ℝ) :
    ∑ ω : Fin N → Bool, bernProdWeight δ ω * f ω =
      ∑ ω₁ : Fin N → Bool, bernProdWeight δ ω₁ *
        ∑ ω₂ : Fin N → Bool, bernProdWeight δ ω₂ * f (combineBool T ω₁ ω₂) := by
  have hw_mul (ω₁ ω₂ : Fin N → Bool) :
      bernProdWeight δ ω₁ * bernProdWeight δ ω₂ =
        bernProdWeight δ (combineBool T ω₁ ω₂) * bernProdWeight δ (combineBool Tᶜ ω₁ ω₂) := by
    simp only [bernProdWeight_def]
    rw [← Finset.prod_mul_prod_compl T (fun i ↦ if ω₁ i then δ else 1 - δ),
      ← Finset.prod_mul_prod_compl T (fun i ↦ if ω₂ i then δ else 1 - δ),
      ← Finset.prod_mul_prod_compl T (fun i ↦ if combineBool T ω₁ ω₂ i then δ else 1 - δ),
      ← Finset.prod_mul_prod_compl T (fun i ↦ if combineBool Tᶜ ω₁ ω₂ i then δ else 1 - δ)]
    have h1 : ∏ i ∈ T, (if combineBool T ω₁ ω₂ i then δ else 1 - δ) =
        ∏ i ∈ T, (if ω₁ i then δ else 1 - δ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [combineBool, hi]
    have h2 : ∏ i ∈ Tᶜ, (if combineBool T ω₁ ω₂ i then δ else 1 - δ) =
        ∏ i ∈ Tᶜ, (if ω₂ i then δ else 1 - δ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [combineBool, Finset.mem_compl.mp hi]
    have h3 : ∏ i ∈ T, (if combineBool Tᶜ ω₁ ω₂ i then δ else 1 - δ) =
        ∏ i ∈ T, (if ω₂ i then δ else 1 - δ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [combineBool, hi]
    have h4 : ∏ i ∈ Tᶜ, (if combineBool Tᶜ ω₁ ω₂ i then δ else 1 - δ) =
        ∏ i ∈ Tᶜ, (if ω₁ i then δ else 1 - δ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [combineBool, hi]
    rw [h1, h2, h3, h4]; ring
  let e : (Fin N → Bool) × (Fin N → Bool) ≃ (Fin N → Bool) × (Fin N → Bool) :=
    { toFun := fun p ↦ (combineBool T p.1 p.2, combineBool Tᶜ p.1 p.2)
      invFun := fun p ↦ (combineBool T p.1 p.2, combineBool Tᶜ p.1 p.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [combineBool, hi])
        (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [combineBool, hi])
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [combineBool, hi])
        (funext fun i ↦ by by_cases hi : i ∈ T <;> simp [combineBool, hi]) }
  symm
  calc ∑ ω₁ : Fin N → Bool, bernProdWeight δ ω₁ *
        ∑ ω₂ : Fin N → Bool, bernProdWeight δ ω₂ * f (combineBool T ω₁ ω₂)
      = ∑ p : (Fin N → Bool) × (Fin N → Bool),
          bernProdWeight δ (e p).1 * bernProdWeight δ (e p).2 * f (e p).1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₂ _ ↦ by
          change bernProdWeight δ ω₁ * (bernProdWeight δ ω₂ * f (combineBool T ω₁ ω₂)) = _
          rw [← mul_assoc, hw_mul]; rfl
    _ = ∑ ω₁ : Fin N → Bool, ∑ ω₂ : Fin N → Bool,
          bernProdWeight δ ω₁ * bernProdWeight δ ω₂ * f ω₁ := by
        rw [Equiv.sum_comp e (fun p ↦ bernProdWeight δ p.1 * bernProdWeight δ p.2 * f p.1),
          Fintype.sum_prod_type]
    _ = ∑ ω₁ : Fin N → Bool, (bernProdWeight δ ω₁ * f ω₁) *
          ∑ ω₂ : Fin N → Bool, bernProdWeight δ ω₂ :=
        Finset.sum_congr rfl fun ω₁ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ ω : Fin N → Bool, bernProdWeight δ ω * f ω := by
        simp [sum_bernProdWeight hδ0 hδ1]

private lemma fixed_eta_E2_col_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {δ sF : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (_hsF_pos : 0 < sF)
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hbeta_log : δ * sF ^ 2 * Real.log (N : ℝ) ≤ 4 / 10100)
    (T : Finset (Fin N)) (j : Fin N)
    (hH_off : ∀ i ∈ T, ‖H i j‖ ≤ 1 / (10 * Real.log (N : ℝ)))
    (hH_col : ‖WithLp.toLp 2 (fun k ↦ H k j)‖ ^ 2 ≤ sF ^ 2) :
    (bernoulliProd N δ).real
      {ω | 3 / 100 < (∑ i ∈ T, if ω i then ‖H i j‖ ^ 2 else 0) * Real.log (N : ℝ)} ≤
      Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  set μ := bernoulliProd N δ
  set β : ℝ := δ * sF ^ 2
  let a : Fin N → ℝ := fun i ↦ ‖H i j‖ ^ 2
  let X : Fin N → (Fin N → Bool) → ℝ := fun i ω ↦ ((if ω i then (1 : ℝ) else 0) - δ) * a i
  have hX_ind : iIndepFun X μ := by
    change iIndepFun X (bernoulliProd N δ)
    rw [bernoulliProd_def]
    exact (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun i (b : Bool) ↦ ((if b then (1 : ℝ) else 0) - δ) * a i)
      (fun _ ↦ measurable_of_finite _)
  have hX_mean (i : Fin N) : μ[X i] = 0 := by
    have h := integral_bernoulliProd_coord (N := N) hδ0 hδ1 i
      (fun b ↦ ((if b then (1 : ℝ) else 0) - δ) * a i)
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul] at h
    change ∫ ω, ((if ω i then (1 : ℝ) else 0) - δ) * a i ∂(bernoulliProd N δ) = 0
    linarith
  have hX_sq (i : Fin N) : ∫ ω, (X i ω) ^ 2 ∂μ = δ * (1 - δ) * a i ^ 2 := by
    have h := integral_bernoulliProd_coord (N := N) hδ0 hδ1 i
      (fun b ↦ (((if b then (1 : ℝ) else 0) - δ) * a i) ^ 2)
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul] at h
    change ∫ ω, (((if ω i then (1 : ℝ) else 0) - δ) * a i) ^ 2 ∂(bernoulliProd N δ) =
      δ * (1 - δ) * a i ^ 2
    linarith
  set b : ℝ := 1 / (100 * Real.log (N : ℝ) ^ 2)
  have hb_pos : 0 < b := by positivity
  have ha_le (i : Fin N) (hi : i ∈ T) : a i ≤ b := by
    calc a i = ‖H i j‖ ^ 2 := rfl
      _ ≤ (1 / (10 * Real.log (N : ℝ))) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (hH_off i hi)
      _ = b := by simp only [b]; ring
  have ha_sum : ∑ i ∈ T, a i ≤ sF ^ 2 := by
    calc ∑ i ∈ T, a i ≤ ∑ i : Fin N, ‖H i j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖WithLp.toLp 2 (fun k ↦ H k j)‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun k ↦ H k j))).symm
      _ ≤ sF ^ 2 := hH_col
  have hX_le (i : Fin N) (hi : i ∈ T) : ∀ᵐ ω ∂μ, X i ω ≤ b :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X]
      have h1 : (if ω i then (1 : ℝ) else 0) - δ ≤ 1 := by cases ω i <;> simp <;> linarith
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
        (by rw [one_mul]; exact ha_le i hi)
  have hX_memLp (i : Fin N) (_ : i ∈ T) : MemLp (X i) 2 μ :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (|a i| + 1)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X]; rw [Real.norm_eq_abs, abs_mul]
        have h1 : |(if ω i then (1 : ℝ) else 0) - δ| ≤ 1 := by
          cases ω i <;> simp only [ite_true, Bool.false_eq_true, ite_false, abs_le] <;>
            constructor <;> linarith
        nlinarith [abs_nonneg (a i)])
  set ε : ℝ := 29 / (1000 * Real.log (N : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hsub2 :
      {ω | 3 / 100 < (∑ i ∈ T, if ω i then ‖H i j‖ ^ 2 else 0) * Real.log (N : ℝ)} ⊆
      {ω | ε ≤ ∑ i ∈ T, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum_X : ∑ i ∈ T, X i ω =
        (∑ i ∈ T, if ω i then a i else 0) - δ * ∑ i ∈ T, a i := by
      simp only [X, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by cases ω i <;> simp
    rw [hsum_X]
    have hmean_le : δ * ∑ i ∈ T, a i ≤ 4 / (10100 * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left ha_sum hδ0
      rw [le_div_iff₀ (by positivity : 0 < 10100 * Real.log (N : ℝ))]; nlinarith
    have hgt : 3 / (100 * Real.log (N : ℝ)) < ∑ i ∈ T, if ω i then a i else 0 := by
      rw [div_lt_iff₀ (by positivity : 0 < 100 * Real.log (N : ℝ))]; linarith
    have hgap : ε + 4 / (10100 * Real.log (N : ℝ)) ≤ 3 / (100 * Real.log (N : ℝ)) := by
      calc ε + 4 / (10100 * Real.log (N : ℝ))
          = (29 / 1000 + 4 / 10100) / Real.log (N : ℝ) := by simp only [ε]; ring
        _ ≤ (3 / 100) / Real.log (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
        _ = 3 / (100 * Real.log (N : ℝ)) := by ring
    linarith
  refine (measureReal_mono hsub2).trans ?_
  set v : ℝ := ∑ i ∈ T, ∫ ω, (X i ω) ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · rw [hX_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_memLp hv0.symm hε_pos]
    exact (Real.exp_pos _).le
  · refine ((hX_ind.measureReal_sum_ge_le_exp_bennettRate hX_memLp (fun i _ ↦ hX_mean i)
        hX_le hb_pos hv_pos hε_pos.le).trans
      (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε_pos.le)).trans
      (Real.exp_le_exp.mpr ?_)
    have hv_le : v ≤ β * b := by
      calc v = ∑ i ∈ T, δ * (1 - δ) * a i ^ 2 := Finset.sum_congr rfl fun i _ ↦ hX_sq i
        _ ≤ ∑ i ∈ T, (δ * b) * a i := Finset.sum_le_sum fun i hi ↦ by
            have h1d : 1 - δ ≤ 1 := by linarith
            have h1 : δ * (1 - δ) * a i ≤ δ * b :=
              mul_le_mul ((mul_le_mul_of_nonneg_left h1d hδ0).trans_eq (mul_one δ))
                (ha_le i hi) (sq_nonneg _) (by positivity)
            calc δ * (1 - δ) * a i ^ 2 = (δ * (1 - δ) * a i) * a i := by ring
              _ ≤ (δ * b) * a i := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = δ * b * ∑ i ∈ T, a i := by rw [← Finset.mul_sum]
        _ ≤ δ * b * sF ^ 2 := mul_le_mul_of_nonneg_left ha_sum (by positivity)
        _ = β * b := by simp only [β]; ring
    have hden_pos : 0 < 2 * (v + b * ε / 3) := by positivity
    rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden_pos]
    have hv3 : Real.log (N : ℝ) ^ 3 * v ≤ (4 / 10100) * (1 / 100) := by
      have hvb : Real.log (N : ℝ) ^ 3 * (β * b) = (β * Real.log (N : ℝ)) * (1 / 100) := by
        simp only [b]; field_simp [hlog_pos.ne']
      exact (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans (by rw [hvb]; linarith)
    have hbe3 : Real.log (N : ℝ) ^ 3 * (b * ε / 3) = (1 / 100) * (29 / 1000) / 3 := by
      simp only [b, ε]; field_simp [hlog_pos.ne']
    have hrew : (27 / 10 : ℝ) * Real.log (N : ℝ) * (2 * (v + b * ε / 3)) =
        ((27 / 5 : ℝ) * (Real.log (N : ℝ) ^ 3 * (v + b * ε / 3))) / Real.log (N : ℝ) ^ 2 := by
      field_simp [hlog_pos.ne']; ring
    have hε2 : ε ^ 2 = (29 / 1000 : ℝ) ^ 2 / Real.log (N : ℝ) ^ 2 := by simp only [ε]; ring
    rw [hrew, hε2]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hsum3 : Real.log (N : ℝ) ^ 3 * (v + b * ε / 3) ≤
        (4 / 10100) * (1 / 100) + (1 / 100) * (29 / 1000) / 3 := by linarith
    linarith

private lemma fixed_eta_tail_le {M N K : ℕ} {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F)
    (hcoh : worstCaseCoherence F ≤ 1 / (10 * Real.log (N : ℝ)))
    (hK1 : 1 ≤ K)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    (η : Fin N → Bool) :
    let δ : ℝ := 4 * (K : ℝ) / (N : ℝ)
    let H : Matrix (Fin N) (Fin N) ℂ := Fᴴ * F - 1
    (bernoulliProd N δ).real
      {ω | (48 / 100 : ℝ) * Real.exp (-(1 / 2 : ℝ)) <
        ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖} ≤
      9 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
  intro δ H
  classical
  obtain ⟨hN, hnorm1, hlog11, _, _, hbeta_log⟩ := frame_params_of_scp hF hK1 hK
  obtain ⟨hH_herm, _, hH_norm, hH_col⟩ := hollowGram_bounds hF hnorm1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ0 : 0 ≤ δ := hδ_pos.le
  set β : ℝ := δ * spectralNorm F ^ 2
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 / 25000 := by
    have : β * 11 ≤ 4 / 10100 := by nlinarith
    linarith
  have hδ1 : δ ≤ 1 := by
    have : 1 ≤ spectralNorm F ^ 2 := by nlinarith
    nlinarith
  have _ : IsProbabilityMeasure (bernoulliBool δ) := isProbabilityMeasure_bernoulliBool hδ0 hδ1
  have _ : IsProbabilityMeasure (bernoulliProd N δ) :=
    isProbabilityMeasure_bernoulliProd N hδ0 hδ1
  set μ := bernoulliProd N δ
  set T : Finset (Fin N) := Finset.univ.filter fun i ↦ η i = true
  let B (ω : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ := diagBool (fun i ↦ η i && ω i) * H
  let A (ω : Fin N → Bool) : Matrix (Fin N) (Fin N) ℂ := B ω * diagBool (fun j ↦ !(η j) && ω j)
  have hA_eq (ω : Fin N → Bool) :
      diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i)) = A ω := by
    have hL : diagBool η * diagBool ω = diagBool (fun i ↦ η i && ω i) := by
      rw [diagBool_def, diagBool_def, diagBool_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; cases η i <;> cases ω i <;> simp
    have hR : diagBool ω * diagBool (fun i ↦ !(η i)) = diagBool (fun i ↦ !(η i) && ω i) := by
      rw [diagBool_def, diagBool_def, diagBool_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; cases η i <;> cases ω i <;> simp
    calc diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))
        = (diagBool η * diagBool ω) * H * (diagBool ω * diagBool (fun i ↦ !(η i))) := by
          simp only [Matrix.mul_assoc]
      _ = A ω := by rw [hL, hR]
  have hB_sq (ω : Fin N → Bool) :
      ‖B ω‖ ^ 2 =
        ‖∑ i ∈ T, ((if ω i then (1 : ℝ) else 0) : ℂ) •
          Matrix.vecMulVec (fun k ↦ H k i) (star fun k ↦ H k i)‖ := by
    have hBB : (B ω)ᴴ * B ω =
        ∑ i ∈ T, ((if ω i then (1 : ℝ) else 0) : ℂ) •
          Matrix.vecMulVec (fun k ↦ H k i) (star fun k ↦ H k i) := by
      ext r c
      have hB_entry (i j : Fin N) :
          B ω i j = (if η i && ω i then (1 : ℂ) else 0) * H i j := by
        simp [B, diagBool_def, Matrix.diagonal_mul]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hB_entry,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        T, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hHr : star (H i r) = H r i := by
        simpa [H, Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq r) i
      have hHc : H i c = star (H c i) := by
        simpa [H, Matrix.conjTranspose_apply] using (congrFun (congrFun hH_herm.eq i) c).symm
      rcases Bool.eq_false_or_eq_true (η i) with hηi | hηi <;>
        rcases Bool.eq_false_or_eq_true (ω i) with hωi | hωi <;>
        simp [hηi, hωi, hHr, hHc]
    rw [← hBB, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  set E1 : Set (Fin N → Bool) := {ω | 1 / 1000 < δ * ‖B ω‖ ^ 2}
  have hE1 : μ.real E1 ≤ 4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
    set u1 : ℝ := (9 / 10000 : ℝ) / δ
    have hS1 : ‖∑ i ∈ T, Matrix.vecMulVec (fun k ↦ H k i) (star fun k ↦ H k i)‖ ≤
        spectralNorm F ^ 4 := by
      calc _ ≤ ‖H‖ ^ 2 := norm_sum_vecMulVec_cols_le H T
        _ ≤ (spectralNorm F ^ 2) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (sq_nonneg _) |>.mpr hH_norm
        _ = spectralNorm F ^ 4 := by ring
    have hmb1 := complex_matrix_bernstein_rankOne_bernoulli hN hδ0 hδ1 T
      (fun i k ↦ H k i) (sq_nonneg _) (by positivity) (fun i _ ↦ hH_col i) hS1
      (u := u1) (by positivity)
    have hsub1 : E1 ⊆ {ω | δ * spectralNorm F ^ 4 + u1 ≤
        ‖∑ i ∈ T, ((if ω i then (1 : ℝ) else 0) : ℂ) •
          Matrix.vecMulVec (fun k ↦ H k i) (star fun k ↦ H k i)‖} := by
      intro ω hω
      simp only [E1, Set.mem_ofPred_eq] at hω ⊢
      rw [← hB_sq ω]
      have h1 : δ * (δ * spectralNorm F ^ 4 + u1) = β ^ 2 + 9 / 10000 := by
        simp only [β, u1]; field_simp [hδ_pos.ne']
      exact ((mul_lt_mul_iff_right₀ hδ_pos).mp (by nlinarith)).le
    have hexp1 :
        Real.exp (-(u1 ^ 2 / 2) / (δ * spectralNorm F ^ 2 * spectralNorm F ^ 4 +
          spectralNorm F ^ 2 * u1 / 3)) ≤
        Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden_pos : 0 < δ * spectralNorm F ^ 2 * spectralNorm F ^ 4 +
          spectralNorm F ^ 2 * u1 / 3 := by positivity
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden_pos]
      have hrew : (27 / 10 : ℝ) * Real.log (N : ℝ) *
          (δ * spectralNorm F ^ 2 * spectralNorm F ^ 4 + spectralNorm F ^ 2 * u1 / 3) =
          ((27 / 10 : ℝ) * (β * Real.log (N : ℝ)) * (β ^ 2 + 3 / 10000)) / δ ^ 2 := by
        simp only [β, u1]; field_simp [hδ_pos.ne']; ring
      have hrhs : u1 ^ 2 / 2 = ((9 / 10000 : ℝ) ^ 2 / 2) / δ ^ 2 := by
        simp only [u1]; field_simp [hδ_pos.ne']
      rw [hrew, hrhs]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg δ)
      have hβ2 : β ^ 2 ≤ (1 / 25000 : ℝ) ^ 2 := by nlinarith
      have hblog : 0 ≤ β * Real.log (N : ℝ) := by positivity
      nlinarith
    exact (measureReal_mono hsub1).trans
      (hmb1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
  set E2 : Set (Fin N → Bool) :=
    ⋃ j ∈ Tᶜ, {ω | 3 / 100 < (∑ i ∈ T, if ω i then ‖H i j‖ ^ 2 else 0) * Real.log (N : ℝ)}
  have hE2 : μ.real E2 ≤ (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
    have hj_bound (j : Fin N) (hj : j ∈ Tᶜ) :
        μ.real {ω | 3 / 100 < (∑ i ∈ T, if ω i then ‖H i j‖ ^ 2 else 0) * Real.log (N : ℝ)} ≤
          Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
      refine fixed_eta_E2_col_le hδ0 hδ1 (by linarith) hlog_pos hbeta_log T j
        (fun i hi ↦ ?_) (hH_col j)
      have hij : i ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
      have hHij : H i j = (Fᴴ * F) i j := by simp [H, hij]
      rw [hHij]; exact (le_worstCaseCoherence_of_ne F hij).trans hcoh
    calc μ.real E2 ≤ ∑ j ∈ Tᶜ, _ := measureReal_biUnion_finset_le Tᶜ _
      _ ≤ ∑ _j ∈ Tᶜ, Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := Finset.sum_le_sum hj_bound
      _ = (Tᶜ.card : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show Tᶜ.card ≤ N by simpa using Finset.card_le_univ Tᶜ))
            (Real.exp_pos _).le
  set thresh : ℝ := (48 / 100 : ℝ) * Real.exp (-(1 / 2 : ℝ))
  have hthresh_sq : 81 / 1000 < thresh ^ 2 := by
    have hexp_sq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul]; norm_num; rw [Real.exp_neg]
    rw [show thresh ^ 2 = (48 / 100 : ℝ) ^ 2 / Real.exp 1 by
        simp only [thresh, mul_pow]; rw [hexp_sq]; ring,
      lt_div_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hE3 (ω₁ : Fin N → Bool) (h1 : ω₁ ∉ E1) (h2 : ω₁ ∉ E2) :
      μ.real {ω₂ | thresh < ‖A (combineBool T ω₁ ω₂)‖} ≤
        4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
    have hB_eq (ω₂ : Fin N → Bool) : B (combineBool T ω₁ ω₂) = B ω₁ := by
      simp only [B]; congr 2; funext i
      by_cases hi : i ∈ T
      · simp [combineBool, hi]
      · cases h : η i
        · simp
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
    have hA_sq (ω₂ : Fin N → Bool) :
        ‖A (combineBool T ω₁ ω₂)‖ ^ 2 =
          ‖∑ j ∈ Tᶜ, ((if ω₂ j then (1 : ℝ) else 0) : ℂ) •
            Matrix.vecMulVec (fun k ↦ B ω₁ k j) (star fun k ↦ B ω₁ k j)‖ := by
      have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self (A (combineBool T ω₁ ω₂))ᴴ
      rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hnorm
      have hAA : A (combineBool T ω₁ ω₂) * (A (combineBool T ω₁ ω₂))ᴴ =
          ∑ j ∈ Tᶜ, ((if ω₂ j then (1 : ℝ) else 0) : ℂ) •
            Matrix.vecMulVec (fun k ↦ B ω₁ k j) (star fun k ↦ B ω₁ k j) := by
        ext r c
        have hTc : Tᶜ = Finset.univ.filter fun j ↦ η j = false := by
          ext j; simp [T]
        have hA_entry (k j : Fin N) :
            A (combineBool T ω₁ ω₂) k j =
              B ω₁ k j * (if !(η j) && combineBool T ω₁ ω₂ j then (1 : ℂ) else 0) := by
          simp [A, hB_eq ω₂, diagBool_def, Matrix.mul_diagonal]
        rw [hTc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA_entry,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases Bool.eq_false_or_eq_true (η j) with hηj | hηj <;>
          rcases Bool.eq_false_or_eq_true (ω₂ j) with hωj | hωj <;>
          simp [combineBool, T, hηj, hωj, mul_comm]
      rw [← hAA, hnorm, sq]
    set L3 : ℝ := 3 / (100 * Real.log (N : ℝ))
    have hB_le : δ * ‖B ω₁‖ ^ 2 ≤ 1 / 1000 := not_lt.mp h1
    have hcol_B (j : Fin N) (hj : j ∈ Tᶜ) : ‖WithLp.toLp 2 (fun k ↦ B ω₁ k j)‖ ^ 2 ≤ L3 := by
      have hsum_le : (∑ i ∈ T, if ω₁ i then ‖H i j‖ ^ 2 else 0) * Real.log (N : ℝ) ≤ 3 / 100 :=
        not_lt.mp fun hc ↦ h2 (Set.mem_biUnion hj hc)
      have hcol_eq : ‖WithLp.toLp 2 (fun k ↦ B ω₁ k j)‖ ^ 2 =
          ∑ i ∈ T, if ω₁ i then ‖H i j‖ ^ 2 else 0 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [B, diagBool_def, Matrix.diagonal_mul]
        rcases Bool.eq_false_or_eq_true (η i) with hηi | hηi <;>
          rcases Bool.eq_false_or_eq_true (ω₁ i) with hωi | hωi <;> simp [hηi, hωi]
      rw [hcol_eq, show L3 = (3 / 100) / Real.log (N : ℝ) by simp only [L3]; ring,
        le_div_iff₀ hlog_pos]
      exact hsum_le
    have hmb3 := complex_matrix_bernstein_rankOne_bernoulli hN hδ0 hδ1 Tᶜ
      (fun j k ↦ B ω₁ k j) (by positivity) (sq_nonneg _) hcol_B
      (norm_sum_vecMulVec_cols_le (B ω₁) Tᶜ) (by norm_num : (0 : ℝ) ≤ 8 / 100)
    have hsub3 : {ω₂ | thresh < ‖A (combineBool T ω₁ ω₂)‖} ⊆
        {ω₂ | δ * ‖B ω₁‖ ^ 2 + 8 / 100 ≤
          ‖∑ j ∈ Tᶜ, ((if ω₂ j then (1 : ℝ) else 0) : ℂ) •
            Matrix.vecMulVec (fun k ↦ B ω₁ k j) (star fun k ↦ B ω₁ k j)‖} := by
      intro ω₂ hω₂
      simp only [Set.mem_ofPred_eq] at hω₂ ⊢
      rw [← hA_sq ω₂]
      have hsq := sq_lt_sq₀ (by positivity : 0 ≤ thresh) (norm_nonneg _) |>.mpr hω₂
      linarith
    have hexp3 :
        Real.exp (-((8 / 100 : ℝ) ^ 2 / 2) / (δ * L3 * ‖B ω₁‖ ^ 2 + L3 * (8 / 100) / 3)) ≤
        Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden_pos : 0 < δ * L3 * ‖B ω₁‖ ^ 2 + L3 * (8 / 100) / 3 := by positivity
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hden_pos]
      have hL3_log : L3 * Real.log (N : ℝ) = 3 / 100 := by
        simp only [L3]; field_simp [hlog_pos.ne']
      have hrew : (27 / 10 : ℝ) * Real.log (N : ℝ) *
          (δ * L3 * ‖B ω₁‖ ^ 2 + L3 * (8 / 100) / 3) =
          (27 / 10 : ℝ) * ((L3 * Real.log (N : ℝ)) * (δ * ‖B ω₁‖ ^ 2) +
            (L3 * Real.log (N : ℝ)) * (8 / 100) / 3) := by ring
      rw [hrew, hL3_log]; nlinarith
    exact (measureReal_mono hsub3).trans
      (hmb3.trans (mul_le_mul_of_nonneg_left hexp3 (by positivity)))
  have hrew_set :
      {ω | thresh < ‖diagBool η * (diagBool ω * H * diagBool ω) * diagBool (fun i ↦ !(η i))‖} =
      {ω | thresh < ‖A ω‖} := by ext ω; simp only [Set.mem_ofPred_eq, hA_eq ω]
  rw [hrew_set, bernoulliProd_real_eq_sum hδ0 hδ1]
  have hsum_f :
      (∑ ω : Fin N → Bool, if ω ∈ {ω | thresh < ‖A ω‖} then bernProdWeight δ ω else 0) =
      ∑ ω : Fin N → Bool, bernProdWeight δ ω * (if thresh < ‖A ω‖ then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun ω _ ↦ by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [hsum_f, sum_bernProdWeight_combineBool hδ0 hδ1 T]
  have hinner_le (ω₁ : Fin N → Bool) :
      ∑ ω₂ : Fin N → Bool, bernProdWeight δ ω₂ *
        (if thresh < ‖A (combineBool T ω₁ ω₂)‖ then (1 : ℝ) else 0) ≤
      (if ω₁ ∈ E1 then (1 : ℝ) else 0) + (if ω₁ ∈ E2 then (1 : ℝ) else 0) +
        4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
    have hprob_eq :
        ∑ ω₂ : Fin N → Bool, bernProdWeight δ ω₂ *
          (if thresh < ‖A (combineBool T ω₁ ω₂)‖ then (1 : ℝ) else 0) =
        μ.real {ω₂ | thresh < ‖A (combineBool T ω₁ ω₂)‖} := by
      rw [bernoulliProd_real_eq_sum hδ0 hδ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
    rw [hprob_eq]
    have hle1 := measureReal_le_one (μ := μ) (s := {ω₂ | thresh < ‖A (combineBool T ω₁ ω₂)‖})
    have h4N : 0 ≤ 4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by positivity
    by_cases h1 : ω₁ ∈ E1
    · simp only [h1, ↓reduceIte]
      have : 0 ≤ if ω₁ ∈ E2 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases h2 : ω₁ ∈ E2
      · simp only [h1, h2, ↓reduceIte]; linarith
      · simp only [h1, h2, ↓reduceIte, zero_add]; exact hE3 ω₁ h1 h2
  calc _ ≤ ∑ ω₁ : Fin N → Bool, bernProdWeight δ ω₁ *
          ((if ω₁ ∈ E1 then (1 : ℝ) else 0) + (if ω₁ ∈ E2 then (1 : ℝ) else 0) +
            4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ))) :=
        Finset.sum_le_sum fun ω₁ _ ↦
          mul_le_mul_of_nonneg_left (hinner_le ω₁) (bernProdWeight_nonneg hδ0 hδ1 ω₁)
    _ = μ.real E1 + μ.real E2 +
          4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have he1 : ∑ ω₁, bernProdWeight δ ω₁ * (if ω₁ ∈ E1 then (1 : ℝ) else 0) = μ.real E1 := by
          rw [bernoulliProd_real_eq_sum hδ0 hδ1]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have he2 : ∑ ω₁, bernProdWeight δ ω₁ * (if ω₁ ∈ E2 then (1 : ℝ) else 0) = μ.real E2 := by
          rw [bernoulliProd_real_eq_sum hδ0 hδ1]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have he3 : ∑ ω₁ : Fin N → Bool, bernProdWeight δ ω₁ *
            (4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ))) =
            4 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by
          rw [← Finset.sum_mul, sum_bernProdWeight hδ0 hδ1, one_mul]
        rw [he1, he2, he3]
    _ ≤ 9 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by linarith

/-! ### Part 5: Main Exported Conditioning Bounds -/

/-- **Random subdictionary conditioning bound (uniform `K`-subsets)** for Theorem 15 (`thm:RSP`,
Section V-B): if `F ∈ ℂ^{M × N}` is a unit norm frame with `μ_F ≤ 1 / (10 log N)` and
`1 ≤ K ≤ N / (c₁² ‖F‖₂² log N)` (`c₁ = 37 e`), then a uniform random `K`-column subdictionary
`F_S` fails `‖F_S^* F_S - I_K‖₂ ≤ e^{-1/2}` with probability at most `N⁻¹`. -/
theorem powersetCard_subframe_gram_sub_one_gt_le {M N K : ℕ}
    {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F)
    (hcoh : worstCaseCoherence F ≤ 1 / (10 * Real.log (N : ℝ)))
    (hK1 : 1 ≤ K)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ))) :
    (((Finset.univ.powersetCard K).filter fun S : Finset (Fin N) ↦
      Real.exp (-(1 / 2 : ℝ)) <
        ‖(subframeMatrix F S)ᴴ * subframeMatrix F S - (1 : Matrix S S ℂ)‖).card : ℝ) /
      ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ) ≤
      (N : ℝ)⁻¹ := by
  classical
  obtain ⟨hN, hnorm1, hlog11, hN_ge, hKN, hbeta_log⟩ := frame_params_of_scp hF hK1 hK
  obtain ⟨hH_herm, hH_diag, _, _⟩ := hollowGram_bounds hF hnorm1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set δ : ℝ := 4 * (K : ℝ) / (N : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have h1 : 1 ≤ spectralNorm F ^ 2 := by nlinarith
    have h2 : δ * 11 ≤ δ * spectralNorm F ^ 2 * Real.log (N : ℝ) := by
      calc δ * 11 = δ * 1 * 11 := by ring
        _ ≤ δ * spectralNorm F ^ 2 * Real.log (N : ℝ) := by gcongr
    linarith
  set H : Matrix (Fin N) (Fin N) ℂ := Fᴴ * F - 1
  let P : Finset (Fin N) → Prop := fun S ↦
    Real.exp (-(1 / 2 : ℝ)) <
      ‖(subframeMatrix F S)ᴴ * subframeMatrix F S - (1 : Matrix S S ℂ)‖
  have hP_mono : ∀ A B : Finset (Fin N), A ⊆ B → P A → P B := fun A B hAB hPA ↦ by
    dsimp only [P] at hPA ⊢
    rw [norm_subframe_gram_sub_one_eq_diagInd] at hPA ⊢
    exact hPA.trans_le (norm_diagInd_mono H hAB)
  have hpois := poissonization_powersetCard_le hK1 hKN rfl hδ1 P hP_mono
  have hset_eq :
      {ω : Fin N → Bool | P (Finset.univ.filter fun j ↦ ω j = true)} =
      {ω : Fin N → Bool | Real.exp (-(1 / 2 : ℝ)) < ‖diagBool ω * H * diagBool ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    dsimp only [P]
    rw [norm_subframe_gram_sub_one_eq_diagInd, diagBool_eq_diagInd]
  rw [hset_eq] at hpois
  have hdec := decoupling_bernoulliProd_le hδ0 hδ1 hH_herm hH_diag (Real.exp_pos _)
    (fun η ↦ fixed_eta_tail_le hF hcoh hK1 hK η)
  have hfinal : 900 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      mul_comm ((N : ℝ)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hN_pos]
    have hpow : (900 * (N : ℝ) * (N : ℝ)) ^ 10 ≤
        (Real.exp ((27 / 10 : ℝ) * Real.log (N : ℝ))) ^ 10 := by
      rw [← Real.exp_nat_mul]
      have h27 : ((10 : ℕ) : ℝ) * ((27 / 10 : ℝ) * Real.log (N : ℝ)) =
          ((27 : ℕ) : ℝ) * Real.log (N : ℝ) := by norm_num; ring
      rw [h27, Real.exp_nat_mul, Real.exp_log hN_pos]
      have hN7 : (900 : ℝ) ^ 10 ≤ (N : ℝ) ^ 7 :=
        (by norm_num : (900 : ℝ) ^ 10 ≤ (10 ^ 5 : ℝ) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) hN_ge 7)
      calc (900 * (N : ℝ) * (N : ℝ)) ^ 10 = (900 : ℝ) ^ 10 * (N : ℝ) ^ 20 := by ring
        _ ≤ (N : ℝ) ^ 7 * (N : ℝ) ^ 20 := mul_le_mul_of_nonneg_right hN7 (by positivity)
        _ = (N : ℝ) ^ 27 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num : 10 ≠ 0)).mp hpow
  calc (((Finset.univ.powersetCard K).filter P).card : ℝ) /
        ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ)
      ≤ 2 * (bernoulliProd N δ).real
          {ω | Real.exp (-(1 / 2 : ℝ)) < ‖diagBool ω * H * diagBool ω‖} := hpois
    _ ≤ 2 * (50 * (9 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdec (by norm_num)
    _ = 900 * (N : ℝ) * Real.exp (-(27 / 10 : ℝ) * Real.log (N : ℝ)) := by ring
    _ ≤ (N : ℝ)⁻¹ := hfinal

private lemma perm_image_frac_eq_powersetCard_frac {N K : ℕ}
    {S₀ : Finset (Fin N)} (hS₀ : S₀.card = K)
    (P : Finset (Fin N) → Prop) [DecidablePred P] :
    (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
        fun π : Equiv.Perm (Fin N) ↦ P (S₀.image π)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
    (((Finset.univ.powersetCard K).filter P).card : ℝ) /
      ((Finset.univ.powersetCard K : Finset (Finset (Fin N))).card : ℝ) := by
  let φ : Equiv.Perm (Fin N) → Finset (Fin N) := fun π ↦ S₀.image π
  have hφ_mem (π : Equiv.Perm (Fin N)) : φ π ∈ Finset.univ.powersetCard K :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective S₀ π.injective).trans hS₀⟩
  have hφ_mul (σ π : Equiv.Perm (Fin N)) : φ (σ * π) = (φ π).image σ := by
    simp only [φ, Finset.image_image]; rfl
  let fiber (S : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun π ↦ φ π = S
  have hfiber_card {S₁ S₂ : Finset (Fin N)}
      (hS₁ : S₁ ∈ Finset.univ.powersetCard K) (hS₂ : S₂ ∈ Finset.univ.powersetCard K) :
      (fiber S₁).card = (fiber S₂).card := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S₁ S₂
      ((Finset.mem_powersetCard.mp hS₁).2.trans (Finset.mem_powersetCard.mp hS₂).2.symm)
    have hσ_img : S₁.image σ = S₂ := by
      rw [← hσ]; ext x
      simp only [Finset.mem_image, Finset.mem_map_equiv]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha,
        fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩
    refine Finset.card_bij (fun π _ ↦ σ * π) (fun π hπ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun ρ hρ ↦ ?_)
    · rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by rw [hφ_mul, hπ.2, hσ_img]⟩
    · rw [Finset.mem_filter] at hρ
      refine ⟨σ⁻¹ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left σ ρ⟩
      rw [hφ_mul, hρ.2, ← hσ_img, Finset.image_image]; simp
  have hS₀_mem : S₀ ∈ Finset.univ.powersetCard K :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩
  have hfib_pos : 0 < (fiber S₀).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ]⟩⟩
  have htot : Fintype.card (Equiv.Perm (Fin N)) =
      (Finset.univ.powersetCard K : Finset (Finset (Fin N))).card * (fiber S₀).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := φ)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
      (t := Finset.univ.powersetCard K) (fun π _ ↦ hφ_mem π)
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl fun S hS ↦ hfiber_card hS hS₀_mem, Finset.sum_const, smul_eq_mul]
  have hnum : ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ P (φ π)).card =
      ((Finset.univ.powersetCard K).filter P).card * (fiber S₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ P (φ π))
      (t := (Finset.univ.powersetCard K).filter P)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨hφ_mem π, (Finset.mem_filter.mp hπ).2⟩)]
    have hconst (S : Finset (Fin N)) (hS : S ∈ (Finset.univ.powersetCard K).filter P) :
        (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ P (φ π)).filter
          fun π ↦ φ π = S).card = (fiber S₀).card := by
      have heq : (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ P (φ π)).filter
          fun π ↦ φ π = S) = fiber S := by
        ext π; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hS).2, h⟩⟩
      rw [heq]; exact hfiber_card (Finset.mem_filter.mp hS).1 hS₀_mem
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [hnum, htot, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hfib_pos.ne')

/-- **Random subdictionary conditioning bound (uniform permutations)** for Theorem 15 (`thm:RSP`,
Section V-B): for any `K`-element index set `S₀ ⊆ Fin N` (`1 ≤ K ≤ N / (c₁² ‖F‖₂² log N)`),
a uniform random permutation `π` satisfies `‖F_{π(S₀)}^* F_{π(S₀)} - I_K‖₂ > e^{-1/2}` with
probability at most `N⁻¹`. -/
theorem perm_subframe_gram_sub_one_gt_le {M N K : ℕ}
    {F : Matrix (Fin M) (Fin N) ℂ}
    (hF : IsUnitNormFrame F)
    (hcoh : worstCaseCoherence F ≤ 1 / (10 * Real.log (N : ℝ)))
    (hK1 : 1 ≤ K)
    (hK : (K : ℝ) ≤ (N : ℝ) / (c1_ost ^ 2 * spectralNorm F ^ 2 * Real.log (N : ℝ)))
    {S₀ : Finset (Fin N)} (hS₀ : S₀.card = K) :
    (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π : Equiv.Perm (Fin N) ↦
      Real.exp (-(1 / 2 : ℝ)) <
        ‖(subframeMatrix F (S₀.image π))ᴴ * subframeMatrix F (S₀.image π) - 1‖).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤ (N : ℝ)⁻¹ := by
  classical
  rw [perm_image_frac_eq_powersetCard_frac hS₀
    (fun S ↦ Real.exp (-(1 / 2 : ℝ)) <
      ‖(subframeMatrix F S)ᴴ * subframeMatrix F S - (1 : Matrix S S ℂ)‖)]
  exact powersetCard_subframe_gram_sub_one_gt_le hF hcoh hK1 hK

end Papers.arxiv_1105_4279
