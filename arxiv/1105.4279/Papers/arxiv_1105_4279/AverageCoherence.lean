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
public import PaperLib.Probability.Concentration.UniformSubset
import all Papers.arxiv_1105_4279.Defs

/-!
# Section IV: Reducing Average Coherence (`arXiv:1105.4279v1`)

This module formalizes Section IV ("Reducing average coherence", lines 665–732) of Dustin G. Mixon,
Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and Sparse Signal Processing"*, Proc. IEEE
Int. Symp. Information Theory (ISIT), 2011, pp. 663–667 (`arXiv:1105.4279v1`):

1. **Definition 9 equivalences**: reflexivity, symmetry, and transitivity of `IsWigglingEquivalent`
   and `IsFlippingEquivalent`, and column/Gram transformations under right multiplication by a
   diagonal matrix.
2. **Lemma 10 (`lem:geom_eqframes`, lines 681–683)**: wiggling equivalence preserves frame element
   norms (`IsWigglingEquivalent.norm_frameCol_eq`), the worst-case coherence
   (`IsWigglingEquivalent.worstCaseCoherence_eq`), and the spectral norm
   (`IsWigglingEquivalent.spectralNorm_eq`), bundled in `wigglingEquivalent_invariants`.
3. **Theorem 11 (`thm:avc_rand`, lines 690–693)**: Rademacher Hoeffding concentration bound
   (`card_flipFrame_averageCoherence_le_ge`) and existence of a flipping equivalent frame `G` with
   `ν_G ≤ μ_G / √M` whenever `M < (N - 1) / (4 log(4N))`
   (`exists_flippingEquivalent_averageCoherence_le`).
4. **Theorem 12 (`thm.alg`, lines 717–721)**: Algorithm 1 (`linearTimeFlipping`) produces a frame
   `G` flipping equivalent to `F` with `‖∑_j g_j‖ ≤ √N`, `ν_G ≤ 1 / (√N - 1)`, and, whenever
   `N ≥ M² + 3M + 3`, `ν_G ≤ μ_G / √M` (`linearTimeFlipping_averageCoherence_le`).
5. **Concrete `5 × 10` example (lines 724–731)**: `exampleFrame5x10` has `μ_F = 3/5`,
   `ν_F = 17/45 > μ_F / √5`, linear-time flipping signs `diag(+ - + - - + + - + +)`, and reduced
   average coherence `ν_{FD} = 7/45 < μ_{FD} / √5`.
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Basic Properties of Wiggling and Flipping Equivalence (Definition 9) -/

theorem frameCol_mul_diagonal {𝕜 m n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (d : n → 𝕜) (j : n) :
    frameCol (F * Matrix.diagonal d) j = d j • frameCol F j := by
  ext i; simp [Matrix.mul_diagonal, mul_comm]

theorem inner_frameCol_mul_diagonal {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (d : n → 𝕜) (i j : n) :
    ⟪frameCol (F * Matrix.diagonal d) i, frameCol (F * Matrix.diagonal d) j⟫_𝕜 =
      star (d i) * (d j * ⟪frameCol F i, frameCol F j⟫_𝕜) := by
  rw [frameCol_mul_diagonal, frameCol_mul_diagonal, inner_smul_left, inner_smul_right,
    starRingEnd_apply]

theorem IsWigglingEquivalent.refl {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) : IsWigglingEquivalent F F := by
  rw [isWigglingEquivalent_iff]; exact ⟨fun _ ↦ 1, fun _ ↦ norm_one, by simp⟩

theorem IsWigglingEquivalent.symm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G : Matrix m n 𝕜} (h : IsWigglingEquivalent F G) : IsWigglingEquivalent G F := by
  rw [isWigglingEquivalent_iff] at h ⊢; rcases h with ⟨d, hd, rfl⟩
  refine ⟨fun j ↦ (d j)⁻¹, fun j ↦ by rw [norm_inv, hd j, inv_one], ?_⟩
  rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hinv : (fun j : n ↦ d j * (d j)⁻¹) = fun _ ↦ 1 := by
    ext j; exact mul_inv_cancel₀ fun h0 ↦ by simpa [h0] using hd j
  rw [hinv, Matrix.diagonal_one, Matrix.mul_one]

theorem IsWigglingEquivalent.trans {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G H : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) (hGH : IsWigglingEquivalent G H) :
    IsWigglingEquivalent F H := by
  rw [isWigglingEquivalent_iff] at hFG hGH ⊢
  rcases hFG with ⟨d₁, hd₁, rfl⟩; rcases hGH with ⟨d₂, hd₂, rfl⟩
  refine ⟨fun j ↦ d₁ j * d₂ j, fun j ↦ by rw [norm_mul, hd₁ j, hd₂ j, mul_one], ?_⟩
  rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

theorem IsFlippingEquivalent.refl {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) : IsFlippingEquivalent F F := by
  rw [isFlippingEquivalent_iff]; exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩

theorem IsFlippingEquivalent.symm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G : Matrix m n 𝕜} (h : IsFlippingEquivalent F G) : IsFlippingEquivalent G F := by
  rw [isFlippingEquivalent_iff] at h ⊢; rcases h with ⟨d, hd, rfl⟩
  refine ⟨d, hd, ?_⟩; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hsq : (fun j : n ↦ d j * d j) = fun _ ↦ 1 := by
    ext j; rcases hd j with h1 | h1 <;> simp [h1]
  rw [hsq, Matrix.diagonal_one, Matrix.mul_one]

theorem IsFlippingEquivalent.trans {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G H : Matrix m n 𝕜} (hFG : IsFlippingEquivalent F G) (hGH : IsFlippingEquivalent G H) :
    IsFlippingEquivalent F H := by
  rw [isFlippingEquivalent_iff] at hFG hGH ⊢
  rcases hFG with ⟨d₁, hd₁, rfl⟩; rcases hGH with ⟨d₂, hd₂, rfl⟩
  refine ⟨fun j ↦ d₁ j * d₂ j, fun j ↦ ?_, by rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]⟩
  rcases hd₁ j with h1 | h1 <;> rcases hd₂ j with h2 | h2 <;> simp [h1, h2]

/-! ### 2. Lemma 10: Geometry of Wiggling Equivalent Frames (lines 681–683) -/

theorem IsWigglingEquivalent.norm_frameCol_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) (j : n) :
    ‖frameCol G j‖ = ‖frameCol F j‖ := by
  rcases isWigglingEquivalent_iff.mp hFG with ⟨d, hd, rfl⟩
  rw [frameCol_mul_diagonal, norm_smul, hd j, one_mul]

theorem IsWigglingEquivalent.isUnitNormFrame_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) :
    IsUnitNormFrame F ↔ IsUnitNormFrame G := by
  rw [Papers.arxiv_1105_4279.isUnitNormFrame_iff, Papers.arxiv_1105_4279.isUnitNormFrame_iff]
  simp_rw [hFG.norm_frameCol_eq]

theorem IsWigglingEquivalent.norm_inner_frameCol_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) (i j : n) :
    ‖⟪frameCol G i, frameCol G j⟫_𝕜‖ = ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ := by
  rcases isWigglingEquivalent_iff.mp hFG with ⟨d, hd, rfl⟩
  rw [inner_frameCol_mul_diagonal, norm_mul, norm_mul, norm_star, hd i, hd j, one_mul, one_mul]

theorem IsWigglingEquivalent.worstCaseCoherence_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) :
    worstCaseCoherence G = worstCaseCoherence F := by
  rw [worstCaseCoherence_def, worstCaseCoherence_def]
  congr 2; ext p; exact hFG.norm_inner_frameCol_eq p.1 p.2

theorem IsWigglingEquivalent.mul_conjTranspose_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) :
    G * Gᴴ = F * Fᴴ := by
  rcases isWigglingEquivalent_iff.mp hFG with ⟨d, hd, rfl⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hdiag : Matrix.diagonal d * (Matrix.diagonal (star d) * Fᴴ) = Fᴴ := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hunit : (fun j : n ↦ d j * (star d) j) = fun _ ↦ 1 := by
      ext j; change d j * star (d j) = 1
      rw [← starRingEnd_apply, RCLike.mul_conj, hd j, RCLike.ofReal_one, one_pow]
    rw [hunit, Matrix.diagonal_one, Matrix.one_mul]
  rw [hdiag]

theorem IsWigglingEquivalent.spectralNorm_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) :
    spectralNorm G = spectralNorm F := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
  have hG := Matrix.l2_opNorm_conjTranspose_mul_self (Gᴴ)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hG
  have hF := Matrix.l2_opNorm_conjTranspose_mul_self (Fᴴ)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hF
  have hsq : ‖G‖ ^ 2 = ‖F‖ ^ 2 := by nlinarith [hG, hF, congrArg norm hFG.mul_conjTranspose_eq]
  exact (sq_eq_sq₀ (norm_nonneg G) (norm_nonneg F)).mp hsq

/-- **Lemma 10 (`lem:geom_eqframes`, lines 681–683)**:
Wiggling equivalence preserves the norms of frame elements, the worst-case coherence, and the
spectral norm. -/
theorem wigglingEquivalent_invariants {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F G : Matrix m n 𝕜} (hFG : IsWigglingEquivalent F G) :
    (∀ j : n, ‖frameCol G j‖ = ‖frameCol F j‖) ∧
      worstCaseCoherence G = worstCaseCoherence F ∧ spectralNorm G = spectralNorm F :=
  ⟨hFG.norm_frameCol_eq, hFG.worstCaseCoherence_eq, hFG.spectralNorm_eq⟩

/-! ### 3. Theorem 12: Linear-Time Flipping (Algorithm 1, lines 700–721) -/

theorem linearTimeFlippingState_zero {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (hk : 0 ≤ N) :
    linearTimeFlippingState F 0 hk = (0, Fin.elim0) := by rfl

theorem linearTimeFlippingState_succ_fst {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (k : ℕ) (hk : k + 1 ≤ N) :
    (linearTimeFlippingState F (k + 1) hk).1 =
      (linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 +
        (if ‖(linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 + frameCol F ⟨k, hk⟩‖ ≤
            ‖(linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 - frameCol F ⟨k, hk⟩‖
          then (1 : 𝕜) else -1) • frameCol F ⟨k, hk⟩ := by rfl

theorem linearTimeFlippingState_succ_snd {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (k : ℕ) (hk : k + 1 ≤ N) :
    (linearTimeFlippingState F (k + 1) hk).2 =
      Fin.snoc (linearTimeFlippingState F k (Nat.le_of_succ_le hk)).2
        (if ‖(linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 + frameCol F ⟨k, hk⟩‖ ≤
            ‖(linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 - frameCol F ⟨k, hk⟩‖
          then (1 : 𝕜) else -1) := by rfl

theorem linearTimeFlippingSigns_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    linearTimeFlippingSigns F = (linearTimeFlippingState F N le_rfl).2 := by rfl

private lemma norm_add_greedy_sign_sq_le {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (S fk : EuclideanSpace 𝕜 (Fin M)) :
    ‖S + (if ‖S + fk‖ ≤ ‖S - fk‖ then (1 : 𝕜) else -1) • fk‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖fk‖ ^ 2 := by
  have hpara := parallelogram_law_with_norm (𝕜 := 𝕜) S fk
  split_ifs with hle
  · rw [one_smul]; nlinarith [mul_self_le_mul_self (norm_nonneg _) hle]
  · rw [neg_one_smul, ← sub_eq_add_neg]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) (le_of_lt (not_le.mp hle))]

theorem linearTimeFlippingState_signs_eq_one_or_neg_one {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (k : ℕ) (hk : k ≤ N) (i : Fin k) :
    (linearTimeFlippingState F k hk).2 i = 1 ∨ (linearTimeFlippingState F k hk).2 i = -1 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [linearTimeFlippingState_succ_snd]
    refine i.lastCases (by rw [Fin.snoc_last]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
      fun j ↦ by rw [Fin.snoc_castSucc]; exact ih (Nat.le_of_succ_le hk) j

theorem linearTimeFlippingSigns_eq_one_or_neg_one {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (j : Fin N) :
    linearTimeFlippingSigns F j = 1 ∨ linearTimeFlippingSigns F j = -1 := by
  rw [linearTimeFlippingSigns_def]
  exact linearTimeFlippingState_signs_eq_one_or_neg_one F N le_rfl j

theorem linearTimeFlipping_isFlippingEquivalent {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) : IsFlippingEquivalent F (linearTimeFlipping F) := by
  rw [isFlippingEquivalent_iff]
  exact ⟨linearTimeFlippingSigns F, linearTimeFlippingSigns_eq_one_or_neg_one F,
    linearTimeFlipping_def F⟩

theorem linearTimeFlipping_isWigglingEquivalent {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) : IsWigglingEquivalent F (linearTimeFlipping F) :=
  (linearTimeFlipping_isFlippingEquivalent F).isWigglingEquivalent

theorem linearTimeFlippingState_fst_eq_sum {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) (k : ℕ) (hk : k ≤ N) :
    (linearTimeFlippingState F k hk).1 =
      ∑ i : Fin k, (linearTimeFlippingState F k hk).2 i •
        frameCol F ⟨i.1, i.2.trans_le hk⟩ := by
  induction k with
  | zero => simp [linearTimeFlippingState_zero]
  | succ k ih =>
    rw [linearTimeFlippingState_succ_fst, linearTimeFlippingState_succ_snd,
      Fin.sum_univ_castSucc, Fin.snoc_last, ih (Nat.le_of_succ_le hk)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]; rfl

theorem sum_frameCol_linearTimeFlipping_eq_state {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    (∑ j : Fin N, frameCol (linearTimeFlipping F) j) =
      (linearTimeFlippingState F N le_rfl).1 := by
  rw [linearTimeFlippingState_fst_eq_sum F N le_rfl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [linearTimeFlipping_def, frameCol_mul_diagonal, linearTimeFlippingSigns_def]

theorem norm_linearTimeFlippingState_sq_le {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {F : Matrix (Fin M) (Fin N) 𝕜} (hF : IsUnitNormFrame F) (k : ℕ) (hk : k ≤ N) :
    ‖(linearTimeFlippingState F k hk).1‖ ^ 2 ≤ (k : ℝ) := by
  induction k with
  | zero => simp [linearTimeFlippingState_zero]
  | succ k ih =>
    rw [linearTimeFlippingState_succ_fst]
    have hstep := norm_add_greedy_sign_sq_le
      (linearTimeFlippingState F k (Nat.le_of_succ_le hk)).1 (frameCol F ⟨k, hk⟩)
    have hfk : ‖frameCol F ⟨k, hk⟩‖ = 1 := hF.norm_frameCol ⟨k, hk⟩
    have hih := ih (Nat.le_of_succ_le hk)
    push_cast; nlinarith [hstep, hfk, hih]

theorem norm_sum_frameCol_linearTimeFlipping_le {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {F : Matrix (Fin M) (Fin N) 𝕜} (hF : IsUnitNormFrame F) :
    ‖∑ j : Fin N, frameCol (linearTimeFlipping F) j‖ ≤ Real.sqrt N := by
  rw [sum_frameCol_linearTimeFlipping_eq_state]
  exact Real.le_sqrt_of_sq_le (norm_linearTimeFlippingState_sq_le hF N le_rfl)

theorem averageCoherence_linearTimeFlipping_le_inv_sqrt_sub_one {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {F : Matrix (Fin M) (Fin N) 𝕜} (hF : IsUnitNormFrame F) (hN : 1 < N) :
    averageCoherence (linearTimeFlipping F) ≤ 1 / (Real.sqrt N - 1) := by
  have hG : IsUnitNormFrame (linearTimeFlipping F) :=
    (linearTimeFlipping_isWigglingEquivalent F).isUnitNormFrame_iff.mp hF
  have hsqrtN : 1 < Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (Nat.one_lt_cast.mpr hN)
  have hpos : 0 ≤ 1 / (Real.sqrt N - 1) := div_nonneg zero_le_one (sub_pos.mpr hsqrtN).le
  have hN_card : 1 < Fintype.card (Fin N) := by simpa [Fintype.card_fin] using hN
  rw [averageCoherence_le_iff hN_card hpos, Fintype.card_fin]
  have hprod : ((N : ℝ) - 1) * (1 / (Real.sqrt N - 1)) = Real.sqrt N + 1 := by
    have hsq : (N : ℝ) - 1 = (Real.sqrt N - 1) * (Real.sqrt N + 1) := by
      calc (N : ℝ) - 1 = (Real.sqrt N) ^ 2 - 1 := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        _ = (Real.sqrt N - 1) * (Real.sqrt N + 1) := by ring
    rw [hsq, mul_one_div, mul_div_cancel_left₀ _ (sub_pos.mpr hsqrtN).ne']
  rw [hprod]; intro i
  set G := linearTimeFlipping F
  rw [← inner_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  calc ‖⟪frameCol G i, (∑ j : Fin N, frameCol G j) - frameCol G i⟫_𝕜‖
      ≤ ‖frameCol G i‖ * ‖(∑ j : Fin N, frameCol G j) - frameCol G i‖ := norm_inner_le_norm _ _
    _ = ‖(∑ j : Fin N, frameCol G j) - frameCol G i‖ := by rw [hG.norm_frameCol i, one_mul]
    _ ≤ ‖∑ j : Fin N, frameCol G j‖ + ‖frameCol G i‖ := norm_sub_le _ _
    _ ≤ Real.sqrt N + 1 := by
        rw [hG.norm_frameCol i]
        exact add_le_add_left (norm_sum_frameCol_linearTimeFlipping_le hF) 1

private lemma inv_sqrt_sub_one_le_welch_div_sqrt {M N : ℕ}
    (hM : 1 ≤ M) (hN : M ^ 2 + 3 * M + 3 ≤ N) :
    1 / (Real.sqrt N - 1) ≤
      Real.sqrt (((N : ℝ) - (M : ℝ)) / ((M : ℝ) * ((N : ℝ) - 1))) / Real.sqrt M := by
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_real
  have hN_real : (M : ℝ) ^ 2 + 3 * (M : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by nlinarith
  have hNM_nonneg : 0 ≤ (N : ℝ) - (M : ℝ) := by nlinarith
  have hsqrtN_ge : (M : ℝ) + 3 / 2 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (M : ℝ) + 3 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set t : ℝ := Real.sqrt N - 1
  have ht_pos : 0 < t := by dsimp [t]; linarith
  set u : ℝ := t - (M : ℝ) - 1 / 2
  have hu_nonneg : 0 ≤ u := by dsimp [u, t]; linarith
  have hN_eq : (N : ℝ) = (t + 1) ^ 2 := by dsimp [t]; rw [sub_add_cancel, Real.sq_sqrt hN_pos.le]
  have hpoly : (M : ℝ) ^ 2 * ((N : ℝ) - 1) ≤ ((N : ℝ) - (M : ℝ)) * t ^ 2 := by
    have hdiff : ((N : ℝ) - (M : ℝ)) * t ^ 2 - (M : ℝ) ^ 2 * ((N : ℝ) - 1) =
        2 * u * (M : ℝ) ^ 3 + (5 * u ^ 2 + 7 * u + 13 / 4) * (M : ℝ) ^ 2 +
          ((2 * u + 2) * (u + 1 / 2) ^ 2 + (2 * u + 1) * (u + 3 / 2) ^ 2) * (M : ℝ) +
          (u + 3 / 2) ^ 2 * (u + 1 / 2) ^ 2 := by rw [hN_eq]; dsimp [u]; ring
    have hnonneg : 0 ≤ 2 * u * (M : ℝ) ^ 3 + (5 * u ^ 2 + 7 * u + 13 / 4) * (M : ℝ) ^ 2 +
        ((2 * u + 2) * (u + 1 / 2) ^ 2 + (2 * u + 1) * (u + 3 / 2) ^ 2) * (M : ℝ) +
        (u + 3 / 2) ^ 2 * (u + 1 / 2) ^ 2 := by positivity
    linarith
  have hdiv : (1 / t) ^ 2 ≤ ((N : ℝ) - (M : ℝ)) / ((M : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
    rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos ht_pos 2) (mul_pos (pow_pos hM_pos 2) hN1_pos)]
    linarith
  have hdiv_nonneg : 0 ≤ ((N : ℝ) - (M : ℝ)) / ((M : ℝ) * ((N : ℝ) - 1)) :=
    div_nonneg hNM_nonneg (mul_pos hM_pos hN1_pos).le
  rw [← Real.sqrt_div hdiv_nonneg, div_div,
    show ((M : ℝ) * ((N : ℝ) - 1) * (M : ℝ)) = (M : ℝ) ^ 2 * ((N : ℝ) - 1) by ring]
  exact Real.le_sqrt_of_sq_le hdiv

/-- **Theorem 12 (`thm.alg`, lines 717–721)**:
Suppose `F` is an `M × N` unit norm frame and `N ≥ M² + 3M + 3`. Then Algorithm 1
(`linearTimeFlipping F`) outputs an `M × N` frame `G` that is flipping equivalent to `F` and
satisfies `ν_G ≤ μ_G / √M`. -/
theorem linearTimeFlipping_averageCoherence_le {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    {F : Matrix (Fin M) (Fin N) 𝕜} (hF : IsUnitNormFrame F) (hN : M ^ 2 + 3 * M + 3 ≤ N) :
    IsFlippingEquivalent F (linearTimeFlipping F) ∧
      averageCoherence (linearTimeFlipping F) ≤
        worstCaseCoherence (linearTimeFlipping F) / Real.sqrt (Fintype.card (Fin M)) := by
  refine ⟨linearTimeFlipping_isFlippingEquivalent F, ?_⟩
  have hN_gt : 1 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hM : 1 ≤ M := by
    by_contra hM0; have h0 : M = 0 := by omega
    subst h0; have hnorm := hF.norm_frameCol ⟨0, by omega⟩
    rw [Subsingleton.elim (frameCol F ⟨0, by omega⟩) 0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hwelch := welch_bound ((linearTimeFlipping_isWigglingEquivalent F).isUnitNormFrame_iff.mp hF)
  simp only [Fintype.card_fin] at hwelch ⊢
  exact (averageCoherence_linearTimeFlipping_le_inv_sqrt_sub_one hF hN_gt).trans <|
    (inv_sqrt_sub_one_le_welch_div_sqrt hM hN).trans <|
      div_le_div_of_nonneg_right hwelch (Real.sqrt_nonneg M)

/-! ### 4. Theorem 11: Probabilistic Existence of Low-Average-Coherence Flipping (lines 690–693) -/

/-- Rademacher sign `+1` or `-1` associated to a Boolean `b : Bool`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

@[simp] theorem rademacherSign_true : rademacherSign true = 1 := by rfl
@[simp] theorem rademacherSign_false : rademacherSign false = -1 := by rfl
@[simp] theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by cases b <;> norm_num

/-- The frame `G_ε = F D_ε` obtained by flipping the columns of `F` according to `ε : n → Bool`. -/
noncomputable def flipFrame {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (ε : n → Bool) : Matrix m n 𝕜 :=
  F * Matrix.diagonal (fun j ↦ (rademacherSign (ε j) : 𝕜))

theorem flipFrame_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (ε : n → Bool) :
    flipFrame F ε = F * Matrix.diagonal (fun j ↦ (rademacherSign (ε j) : 𝕜)) := by rfl

theorem flipFrame_isFlippingEquivalent {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (ε : n → Bool) : IsFlippingEquivalent F (flipFrame F ε) := by
  rw [isFlippingEquivalent_iff]
  refine ⟨fun j ↦ (rademacherSign (ε j) : 𝕜), fun j ↦ ?_, rfl⟩; cases h : ε j <;> simp [h]

theorem flipFrame_isWigglingEquivalent {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (ε : n → Bool) : IsWigglingEquivalent F (flipFrame F ε) :=
  (flipFrame_isFlippingEquivalent F ε).isWigglingEquivalent

theorem norm_sum_inner_flipFrame_erase {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (ε : n → Bool) (i : n) :
    ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖ =
      ‖∑ j ∈ Finset.univ.erase i, (rademacherSign (ε j) : 𝕜) * ⟪frameCol F i, frameCol F j⟫_𝕜‖ := by
  have hfactor : (∑ j ∈ Finset.univ.erase i,
      ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜) =
      star (rademacherSign (ε i) : 𝕜) * ∑ j ∈ Finset.univ.erase i,
        (rademacherSign (ε j) : 𝕜) * ⟪frameCol F i, frameCol F j⟫_𝕜 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [flipFrame_def, inner_frameCol_mul_diagonal]
  rw [hfactor, norm_mul, norm_star, RCLike.norm_ofReal, abs_rademacherSign, one_mul]

private lemma rademacher_exp_sum_le (a t : ℝ) :
    (∑ b : Bool, Real.exp (t * (rademacherSign b * a))) ≤ 2 * Real.exp (t ^ 2 * a ^ 2 / 2) := by
  have hc : 0 ≤ 2 * |a| := by positivity
  have hosc : ∀ x ∈ (Finset.univ : Finset Bool), ∀ y ∈ (Finset.univ : Finset Bool),
      |rademacherSign x * a - rademacherSign y * a| ≤ 2 * |a| := by
    intro x _ y _
    cases x <;> cases y <;> simp only [rademacherSign_true, rademacherSign_false, one_mul,
      neg_one_mul, sub_self, abs_zero, hc, sub_neg_eq_add]
    · rw [show -a - a = (-2) * a by ring, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    · rw [show a + a = 2 * a by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hhoeff := ProbabilityTheory.finset_exp_mul_sub_mean_le Finset.univ_nonempty hc hosc t
  have hmean : (∑ y : Bool, rademacherSign y * a) = 0 := by simp
  have hcard : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by norm_num
  rw [hmean, hcard, zero_div] at hhoeff; simp only [sub_zero] at hhoeff
  have hexp : t ^ 2 * (2 * |a|) ^ 2 / 8 = t ^ 2 * a ^ 2 / 2 := by rw [mul_pow, sq_abs]; ring
  rw [hexp, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hhoeff; linarith

private lemma rademacher_mgf_le {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (t : ℝ) :
    (∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j)) ≤
      (Fintype.card (n → Bool) : ℝ) * Real.exp ((t ^ 2 / 2) * ∑ j : n, a j ^ 2) := by
  have lhs_eq : (∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j)) =
      ∏ j : n, ∑ b : Bool, Real.exp (t * (rademacherSign b * a j)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ by rw [Finset.mul_sum, Real.exp_sum]
  have rhs_eq : (Fintype.card (n → Bool) : ℝ) * Real.exp ((t ^ 2 / 2) * ∑ j : n, a j ^ 2) =
      ∏ j : n, (2 * Real.exp (t ^ 2 * a j ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [lhs_eq, rhs_eq]; gcongr with j _
  · intro i _; exact Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le
  · exact rademacher_exp_sum_le (a j) t

private lemma rademacher_tail_scaled {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ)
    {B c s : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s) (hsum : (∑ j : n, a j ^ 2) ≤ s * B ^ 2) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < ∑ j : n, rademacherSign (ε j) * a j)).card : ℝ) ≤
      (Fintype.card (n → Bool) : ℝ) * Real.exp (- (c ^ 2 / (2 * s))) := by
  by_cases hB0 : B = 0
  · subst hB0
    have ha0 (j : n) : a j = 0 := by
      have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (a k)) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans (by simpa using hsum)) (sq_nonneg _))
    have hemp : Finset.univ.filter (fun ε : n → Bool ↦
        c * 0 < ∑ j : n, rademacherSign (ε j) * a j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ε _; simp [ha0]
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set t : ℝ := c / (s * B)
    have ht : 0 ≤ t := div_nonneg hc (mul_pos hs hB_pos).le
    set S := Finset.univ.filter (fun ε : n → Bool ↦ c * B < ∑ j : n, rademacherSign (ε j) * a j)
    have hmarkov : (S.card : ℝ) * Real.exp (c ^ 2 / s) ≤
        ∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) := by
      calc (S.card : ℝ) * Real.exp (c ^ 2 / s)
          = ∑ _ε ∈ S, Real.exp (c ^ 2 / s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ε ∈ S, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) := by
            refine Finset.sum_le_sum fun ε hε ↦ Real.exp_le_exp.mpr ?_
            have htc : c ^ 2 / s = t * (c * B) := by dsimp [t]; field_simp [hs.ne', hB_pos.ne']
            rw [htc]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hε).2.le ht
        _ ≤ ∑ ε : n → Bool, Real.exp (t * ∑ j : n, rademacherSign (ε j) * a j) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hmgf := (hmarkov.trans (rademacher_mgf_le a t)).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))) (Nat.cast_nonneg _)
    have hexp_eq : (t ^ 2 / 2) * (s * B ^ 2) = c ^ 2 / (2 * s) := by
      dsimp [t]; field_simp [hs.ne', hB_pos.ne']
    rw [hexp_eq, ← le_div_iff₀ (Real.exp_pos (c ^ 2 / s)), mul_div_assoc, ← Real.exp_sub,
      show c ^ 2 / (2 * s) - c ^ 2 / s = - (c ^ 2 / (2 * s)) by ring] at hmgf
    exact hmgf

private lemma rademacher_abs_tail_scaled {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ)
    {B c s : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s) (hsum : (∑ j : n, a j ^ 2) ≤ s * B ^ 2) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|)).card : ℝ) ≤
      2 * (Fintype.card (n → Bool) : ℝ) * Real.exp (- (c ^ 2 / (2 * s))) := by
  classical
  set S_pos := Finset.univ.filter (fun ε : n → Bool ↦ c * B < ∑ j : n, rademacherSign (ε j) * a j)
  set S_neg := Finset.univ.filter (fun ε : n → Bool ↦
    c * B < ∑ j : n, rademacherSign (ε j) * (-a j))
  have hsub : Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|) ⊆ S_pos ∪ S_neg := by
    intro ε hε; rw [Finset.mem_filter] at hε
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_abs.mp hε.2 with h1 | h2
    · exact Or.inl ⟨Finset.mem_univ ε, h1⟩
    · refine Or.inr ⟨Finset.mem_univ ε, h2.trans_eq ?_⟩
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcard : ((Finset.univ.filter (fun ε : n → Bool ↦
      c * B < |∑ j : n, rademacherSign (ε j) * a j|)).card : ℝ) ≤
      (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_pos S_neg)
  have hpos := rademacher_tail_scaled a hB hc hs hsum
  have hneg := rademacher_tail_scaled (fun j ↦ -a j) hB hc hs (by simpa using hsum)
  linarith

private lemma sum_coord_sq_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (hN : 1 < Fintype.card n) (i : n) (proj : 𝕜 → ℝ)
    (hproj : ∀ z : 𝕜, (proj z) ^ 2 ≤ ‖z‖ ^ 2) :
    (∑ j : n, (if j = i then 0 else proj ⟪frameCol F i, frameCol F j⟫_𝕜) ^ 2) ≤
      ((Fintype.card n : ℝ) - 1) * worstCaseCoherence F ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  calc ∑ j ∈ Finset.univ.erase i, (if j = i then 0 else proj ⟪frameCol F i, frameCol F j⟫_𝕜) ^ 2
      ≤ ∑ _j ∈ Finset.univ.erase i, worstCaseCoherence F ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj; simp only [hne, ↓reduceIte]
        exact (hproj _).trans (sq_le_sq₀ (norm_nonneg _) (worstCaseCoherence_nonneg F) |>.mpr
          (norm_inner_le_worstCaseCoherence F hne.symm))
    _ = ((Fintype.card n : ℝ) - 1) * worstCaseCoherence F ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

private lemma card_flipFrame_col_bad_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (hM : 1 ≤ Fintype.card m) (hN : 1 < Fintype.card n)
    (i : n) :
    ((Finset.univ.filter (fun ε : n → Bool ↦
      ((Fintype.card n : ℝ) - 1) * (worstCaseCoherence F / Real.sqrt (Fintype.card m)) <
        ‖∑ j ∈ Finset.univ.erase i,
          ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖)).card : ℝ) ≤
      4 * (Fintype.card (n → Bool) : ℝ) *
        Real.exp (- (((Fintype.card n : ℝ) - 1) / (4 * (Fintype.card m : ℝ)))) := by
  classical
  set M : ℝ := (Fintype.card m : ℝ); set N : ℝ := (Fintype.card n : ℝ)
  set B : ℝ := worstCaseCoherence F
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hN1_pos : 0 < N - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hN)
  have hB : 0 ≤ B := worstCaseCoherence_nonneg F
  set c : ℝ := (N - 1) / Real.sqrt (2 * M)
  have hc : 0 ≤ c := div_nonneg hN1_pos.le (Real.sqrt_nonneg _)
  set a : n → ℝ := fun j ↦ if j = i then 0 else RCLike.re ⟪frameCol F i, frameCol F j⟫_𝕜
  set b : n → ℝ := fun j ↦ if j = i then 0 else RCLike.im ⟪frameCol F i, frameCol F j⟫_𝕜
  have hsum_a : (∑ j : n, a j ^ 2) ≤ (N - 1) * B ^ 2 := sum_coord_sq_le F hN i RCLike.re fun z ↦ by
    rw [RCLike.norm_sq_eq_def]; nlinarith [sq_nonneg (RCLike.im z)]
  have hsum_b : (∑ j : n, b j ^ 2) ≤ (N - 1) * B ^ 2 := sum_coord_sq_le F hN i RCLike.im fun z ↦ by
    rw [RCLike.norm_sq_eq_def]; nlinarith [sq_nonneg (RCLike.re z)]
  set Sa := Finset.univ.filter (fun ε : n → Bool ↦ c * B < |∑ j : n, rademacherSign (ε j) * a j|)
  set Sb := Finset.univ.filter (fun ε : n → Bool ↦ c * B < |∑ j : n, rademacherSign (ε j) * b j|)
  have hsub : Finset.univ.filter (fun ε : n → Bool ↦
      (N - 1) * (B / Real.sqrt M) < ‖∑ j ∈ Finset.univ.erase i,
        ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖) ⊆ Sa ∪ Sb := by
    intro ε hε; have hlt := (Finset.mem_filter.mp hε).2
    rw [norm_sum_inner_flipFrame_erase] at hlt
    set Z : 𝕜 := ∑ j ∈ Finset.univ.erase i,
      (rademacherSign (ε j) : 𝕜) * ⟪frameCol F i, frameCol F j⟫_𝕜
    have hre_eq : RCLike.re Z = ∑ j : n, rademacherSign (ε j) * a j := by
      dsimp [Z, a]; rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_zero, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    have him_eq : RCLike.im Z = ∑ j : n, rademacherSign (ε j) * b j := by
      dsimp [Z, b]; rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_zero, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
    have hsq_lt : 2 * (c * B) ^ 2 < (RCLike.re Z) ^ 2 + (RCLike.im Z) ^ 2 := by
      have hnorm_sq : (RCLike.re Z) ^ 2 + (RCLike.im Z) ^ 2 = ‖Z‖ ^ 2 := by
        rw [RCLike.norm_sq_eq_def]; ring
      have hthresh : ((N - 1) * (B / Real.sqrt M)) ^ 2 = 2 * (c * B) ^ 2 := by
        dsimp [c]; rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt hM_pos.le,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * M)]; ring
      rw [hnorm_sq, ← hthresh]; exact (sq_lt_sq₀ (by positivity) (norm_nonneg Z)).mpr hlt
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot; push Not at hnot
    have ha_le : (RCLike.re Z) ^ 2 ≤ (c * B) ^ 2 := by
      rw [← sq_abs (RCLike.re Z), hre_eq]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hnot.1 (Finset.mem_univ ε))
    have hb_le : (RCLike.im Z) ^ 2 ≤ (c * B) ^ 2 := by
      rw [← sq_abs (RCLike.im Z), him_eq]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hnot.2 (Finset.mem_univ ε))
    linarith
  have hcard : ((Finset.univ.filter (fun ε : n → Bool ↦
      (N - 1) * (B / Real.sqrt M) < ‖∑ j ∈ Finset.univ.erase i,
        ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖)).card : ℝ) ≤
      (Sa.card : ℝ) + (Sb.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Sa Sb)
  have hSa := rademacher_abs_tail_scaled a hB hc hN1_pos hsum_a
  have hSb := rademacher_abs_tail_scaled b hB hc hN1_pos hsum_b
  have hexp_eq : c ^ 2 / (2 * (N - 1)) = (N - 1) / (4 * M) := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * M)]
    field_simp [hN1_pos.ne', hM_pos.ne']; ring
  rw [hexp_eq] at hSa hSb; linarith

/-- **High-probability Rademacher concentration for Theorem 11 (lines 690–693)**:
For any `M × N` frame `F` (`M ≥ 1`, `N > 1`), the number of sign vectors `ε : n → Bool` whose
flipped frame `G_ε = flipFrame F ε` satisfies `ν_{G_ε} ≤ μ_{G_ε} / √M` is at least
`(1 - 4 N exp(-(N - 1) / (4 M))) 2^N`. -/
theorem card_flipFrame_averageCoherence_le_ge {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (hM : 1 ≤ Fintype.card m) (hN : 1 < Fintype.card n) :
    (1 - 4 * (Fintype.card n : ℝ) *
        Real.exp (- (((Fintype.card n : ℝ) - 1) / (4 * (Fintype.card m : ℝ))))) *
      (Fintype.card (n → Bool) : ℝ) ≤
      ((Finset.univ.filter (fun ε : n → Bool ↦
        averageCoherence (flipFrame F ε) ≤
          worstCaseCoherence (flipFrame F ε) / Real.sqrt (Fintype.card m))).card : ℝ) := by
  classical
  set good := Finset.univ.filter (fun ε : n → Bool ↦
    averageCoherence (flipFrame F ε) ≤
      worstCaseCoherence (flipFrame F ε) / Real.sqrt (Fintype.card m))
  set badCol : n → Finset (n → Bool) := fun i ↦
    Finset.univ.filter (fun ε : n → Bool ↦
      ((Fintype.card n : ℝ) - 1) * (worstCaseCoherence F / Real.sqrt (Fintype.card m)) <
        ‖∑ j ∈ Finset.univ.erase i,
          ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖)
  have hcover : (Finset.univ : Finset (n → Bool)) ⊆ good ∪ Finset.univ.biUnion badCol := by
    intro ε _; by_cases hgood : ε ∈ good
    · exact Finset.mem_union_left _ hgood
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_filter] at hgood; push Not at hgood
      have hlt := hgood (Finset.mem_univ ε)
      rw [(flipFrame_isWigglingEquivalent F ε).worstCaseCoherence_eq] at hlt
      have hB : 0 ≤ worstCaseCoherence F / Real.sqrt (Fintype.card m) :=
        div_nonneg (worstCaseCoherence_nonneg F) (Real.sqrt_nonneg _)
      have hnot_all : ¬ (∀ i : n, ‖∑ j ∈ Finset.univ.erase i,
          ⟪frameCol (flipFrame F ε) i, frameCol (flipFrame F ε) j⟫_𝕜‖ ≤
          ((Fintype.card n : ℝ) - 1) * (worstCaseCoherence F / Real.sqrt (Fintype.card m))) :=
        fun hall ↦ hlt.not_ge ((averageCoherence_le_iff hN hB).mpr hall)
      push Not at hnot_all; rcases hnot_all with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hi⟩⟩
  have hcard_univ : (Fintype.card (n → Bool) : ℝ) ≤
      (good.card : ℝ) + ∑ i : n, ((badCol i).card : ℝ) := by
    have hnat : Fintype.card (n → Bool) ≤ good.card + ∑ i : n, (badCol i).card :=
      calc Fintype.card (n → Bool) = (Finset.univ : Finset (n → Bool)).card := Finset.card_univ.symm
        _ ≤ (good ∪ Finset.univ.biUnion badCol).card := Finset.card_le_card hcover
        _ ≤ good.card + (Finset.univ.biUnion badCol).card := Finset.card_union_le _ _
        _ ≤ good.card + ∑ i : n, (badCol i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    exact_mod_cast hnat
  have hsum_bad : (∑ i : n, ((badCol i).card : ℝ)) ≤
      4 * (Fintype.card n : ℝ) * (Fintype.card (n → Bool) : ℝ) *
        Real.exp (- (((Fintype.card n : ℝ) - 1) / (4 * (Fintype.card m : ℝ)))) := by
    calc ∑ i : n, ((badCol i).card : ℝ)
        ≤ ∑ _i : n, (4 * (Fintype.card (n → Bool) : ℝ) *
            Real.exp (- (((Fintype.card n : ℝ) - 1) / (4 * (Fintype.card m : ℝ))))) :=
          Finset.sum_le_sum fun i _ ↦ card_flipFrame_col_bad_le F hM hN i
      _ = 4 * (Fintype.card n : ℝ) * (Fintype.card (n → Bool) : ℝ) *
            Real.exp (- (((Fintype.card n : ℝ) - 1) / (4 * (Fintype.card m : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

/-- **Theorem 11 (`thm:avc_rand`, lines 690–693)**:
Let `F` be an `M × N` unit norm frame with `M < (N - 1) / (4 log(4N))`. Then there exists a frame
`G` that is flipping equivalent to `F` and satisfies `ν_G ≤ μ_G / √M`. -/
theorem exists_flippingEquivalent_averageCoherence_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F)
    (hMN : (Fintype.card m : ℝ) <
      ((Fintype.card n : ℝ) - 1) / (4 * Real.log (4 * (Fintype.card n : ℝ)))) :
    ∃ G : Matrix m n 𝕜, IsFlippingEquivalent F G ∧
      averageCoherence G ≤ worstCaseCoherence G / Real.sqrt (Fintype.card m) := by
  classical
  have hM_nonneg : (0 : ℝ) ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  have hN : 1 < Fintype.card n := by
    by_contra hle
    rcases (by omega : Fintype.card n = 0 ∨ Fintype.card n = 1) with h0 | h1 <;>
      [simp [h0] at hMN; simp [h1] at hMN] <;> linarith
  have hM : 1 ≤ Fintype.card m := by
    by_contra hM0; have : IsEmpty m := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨j₀⟩ : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have hnorm := hF.norm_frameCol j₀
    rw [Subsingleton.elim (frameCol F j₀) 0, norm_zero] at hnorm; exact zero_ne_one hnorm
  set M : ℝ := (Fintype.card m : ℝ); set N : ℝ := (Fintype.card n : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN
  have h4N_pos : (0 : ℝ) < 4 * N := by linarith
  have hlog_pos : 0 < Real.log (4 * N) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (4 * N) < (N - 1) / (4 * M) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.log (4 * N))).mp hMN
    rw [lt_div_iff₀ (by positivity : 0 < 4 * M)]; linarith
  have hexp_lt : 4 * N * Real.exp (- ((N - 1) / (4 * M))) < 1 := by
    have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hlog_lt)
    rw [Real.exp_neg (Real.log (4 * N)), Real.exp_log h4N_pos] at hexp
    exact (mul_lt_mul_of_pos_left hexp h4N_pos).trans_eq (mul_inv_cancel₀ h4N_pos.ne')
  have hcard_bool_pos : (0 : ℝ) < (Fintype.card (n → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]; positivity
  have hgood_pos : 0 < ((Finset.univ.filter (fun ε : n → Bool ↦
      averageCoherence (flipFrame F ε) ≤
        worstCaseCoherence (flipFrame F ε) / Real.sqrt (Fintype.card m))).card : ℝ) :=
    (mul_pos (sub_pos.mpr hexp_lt) hcard_bool_pos).trans_le
      (card_flipFrame_averageCoherence_le_ge F hM hN)
  obtain ⟨ε, hε⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hgood_pos)
  exact ⟨flipFrame F ε, flipFrame_isFlippingEquivalent F ε, (Finset.mem_filter.mp hε).2⟩

/-! ### 5. Concrete `5 × 10` Example Matrix (lines 724–731) -/

/-- Unscaled `5 × 10` `{+1, -1}` integer sign matrix underlying the example frame `F` in Section IV
(line 726). -/
def exampleSignInt5x10 : Matrix (Fin 5) (Fin 10) ℤ :=
  !![ 1,  1,  1,  1, -1,  1,  1,  1,  1, -1;
      1, -1,  1,  1,  1, -1, -1, -1,  1, -1;
      1,  1,  1,  1,  1,  1,  1,  1, -1,  1;
     -1, -1, -1,  1, -1,  1,  1, -1, -1, -1;
     -1,  1,  1, -1, -1,  1, -1, -1, -1, -1]

/-- The `5 × 10` example unit norm frame `F = (1 / √5) [...]` from Section IV (line 726). -/
noncomputable def exampleFrame5x10 : Matrix (Fin 5) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ (exampleSignInt5x10 i j : ℝ) / Real.sqrt 5

theorem exampleFrame5x10_apply (i : Fin 5) (j : Fin 10) :
    exampleFrame5x10 i j = (exampleSignInt5x10 i j : ℝ) / Real.sqrt 5 := by rfl

/-- The flipping sign pattern `D = diag(+ - + - - + + - + +)` produced by Algorithm 1 on
`exampleFrame5x10` (line 729). -/
def exampleFlipSignsInt : Fin 10 → ℤ := ![1, -1, 1, -1, -1, 1, 1, -1, 1, 1]

private lemma inner_frameCol_exampleFrame5x10 (i j : Fin 10) :
    ⟪frameCol exampleFrame5x10 i, frameCol exampleFrame5x10 j⟫_ℝ =
      ((∑ k : Fin 5, exampleSignInt5x10 k i * exampleSignInt5x10 k j : ℤ) : ℝ) / 5 := by
  rw [inner_frameCol, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exampleFrame5x10_apply, exampleFrame5x10_apply, star_trivial, Int.cast_mul,
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem exampleFrame5x10_isUnitNormFrame : IsUnitNormFrame exampleFrame5x10 := by
  rw [isUnitNormFrame_iff]; intro j
  have hcol : ∀ c : Fin 10, (∑ i : Fin 5, exampleSignInt5x10 i c * exampleSignInt5x10 i c) = 5 :=
    by decide
  have hsq : ‖frameCol exampleFrame5x10 j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_frameCol_exampleFrame5x10, hcol j]; norm_num
  nlinarith [norm_nonneg (frameCol exampleFrame5x10 j)]

theorem worstCaseCoherence_exampleFrame5x10 : worstCaseCoherence exampleFrame5x10 = 3 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [worstCaseCoherence_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 5)]; intro i j hij
    rw [inner_frameCol_exampleFrame5x10, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 5), ← Int.cast_abs]
    have hbd : ∀ a b : Fin 10, a ≠ b →
        |∑ k : Fin 5, exampleSignInt5x10 k a * exampleSignInt5x10 k b| ≤ 3 := by decide
    have hle : ((|∑ k : Fin 5, exampleSignInt5x10 k i * exampleSignInt5x10 k j| : ℤ) : ℝ) ≤ 3 := by
      exact_mod_cast hbd i j hij
    linarith
  · have hle := norm_inner_le_worstCaseCoherence exampleFrame5x10 (by decide : (0 : Fin 10) ≠ 2)
    have h02 : (∑ k : Fin 5, exampleSignInt5x10 k 0 * exampleSignInt5x10 k 2) = 3 := by decide
    rw [inner_frameCol_exampleFrame5x10, h02] at hle; norm_num at hle; exact hle

theorem averageCoherence_exampleFrame5x10 : averageCoherence exampleFrame5x10 = 17 / 45 := by
  have hN : 1 < Fintype.card (Fin 10) := by decide
  refine le_antisymm ?_ ?_
  · rw [averageCoherence_le_iff hN (by norm_num : (0 : ℝ) ≤ 17 / 45), Fintype.card_fin]; intro i
    simp_rw [inner_frameCol_exampleFrame5x10, ← Finset.sum_div, ← Int.cast_sum,
      Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), ← Int.cast_abs]
    have hbd : ∀ a : Fin 10, |∑ j ∈ Finset.univ.erase a,
        ∑ k : Fin 5, exampleSignInt5x10 k a * exampleSignInt5x10 k j| ≤ 17 := by decide
    have hle : ((|∑ j ∈ Finset.univ.erase i,
        ∑ k : Fin 5, exampleSignInt5x10 k i * exampleSignInt5x10 k j| : ℤ) : ℝ) ≤ 17 := by
      exact_mod_cast hbd i
    linarith
  · have hle := norm_sum_inner_erase_le_averageCoherence exampleFrame5x10 hN (0 : Fin 10)
    have h0 : (∑ j ∈ Finset.univ.erase (0 : Fin 10),
        ∑ k : Fin 5, exampleSignInt5x10 k 0 * exampleSignInt5x10 k j) = 17 := by decide
    rw [Fintype.card_fin] at hle
    simp_rw [inner_frameCol_exampleFrame5x10, ← Finset.sum_div, ← Int.cast_sum, h0] at hle
    norm_num at hle; linarith

/-- Before flipping, `exampleFrame5x10` violates `(SCP-2)`:
`ν_F = 17/45 ≈ 0.3778 > 0.2683 ≈ μ_F / √5` (line 728). -/
theorem exampleFrame5x10_averageCoherence_gt :
    worstCaseCoherence exampleFrame5x10 / Real.sqrt 5 <
      averageCoherence exampleFrame5x10 := by
  rw [worstCaseCoherence_exampleFrame5x10, averageCoherence_exampleFrame5x10]
  have hsq : ((3 / 5 : ℝ) / Real.sqrt 5) ^ 2 < (17 / 45 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq

private def examplePartialSumInt (k : ℕ) (hk : k ≤ 10) (i : Fin 5) : ℤ :=
  ∑ j : Fin k, exampleFlipSignsInt ⟨j.1, j.2.trans_le hk⟩ *
    exampleSignInt5x10 i ⟨j.1, j.2.trans_le hk⟩

private lemma exampleFlipSignsInt_greedy :
    ∀ k : Fin 10,
      (if (∑ i : Fin 5, (examplePartialSumInt k.1 k.2.le i + exampleSignInt5x10 i k) ^ 2) ≤
          (∑ i : Fin 5, (examplePartialSumInt k.1 k.2.le i - exampleSignInt5x10 i k) ^ 2)
        then (1 : ℤ) else -1) = exampleFlipSignsInt k := by decide

private lemma ofLp_sum_apply {m ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ m) (r : m) :
    (∑ x ∈ s, f x).ofLp r = ∑ x ∈ s, (f x).ofLp r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma linearTimeFlippingState_exampleFrame5x10_snd (k : ℕ) (hk : k ≤ 10) (j : Fin k) :
    (linearTimeFlippingState exampleFrame5x10 k hk).2 j =
      (exampleFlipSignsInt ⟨j.1, j.2.trans_le hk⟩ : ℝ) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [linearTimeFlippingState_succ_snd]
    refine j.lastCases ?_ fun i ↦ by rw [Fin.snoc_castSucc]; exact ih (Nat.le_of_succ_le hk) i
    rw [Fin.snoc_last]; set hk' := Nat.le_of_succ_le hk
    have hS_apply (r : Fin 5) :
        ((linearTimeFlippingState exampleFrame5x10 k hk').1).ofLp r =
          (examplePartialSumInt k hk' r : ℝ) / Real.sqrt 5 := by
      rw [linearTimeFlippingState_fst_eq_sum, ofLp_sum_apply]
      simp only [examplePartialSumInt, Int.cast_sum, Finset.sum_div, PiLp.smul_apply,
        frameCol_apply, exampleFrame5x10_apply, smul_eq_mul, Int.cast_mul, mul_div_assoc]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [ih hk' m]
    have hnorm_pm (s : ℤ) :
        ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 +
            (s : ℝ) • frameCol exampleFrame5x10 ⟨k, hk⟩‖ ^ 2 =
          ((∑ r : Fin 5,
            (examplePartialSumInt k hk' r + s * exampleSignInt5x10 r ⟨k, hk⟩) ^ 2 : ℤ) : ℝ) /
            5 := by
      rw [EuclideanSpace.norm_sq_eq, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PiLp.add_apply, PiLp.smul_apply, hS_apply r, frameCol_apply, exampleFrame5x10_apply,
        smul_eq_mul, ← mul_div_assoc, ← add_div, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      push_cast; rfl
    have hnorm_add : ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 +
        frameCol exampleFrame5x10 ⟨k, hk⟩‖ ^ 2 =
        ((∑ r : Fin 5,
          (examplePartialSumInt k hk' r + exampleSignInt5x10 r ⟨k, hk⟩) ^ 2 : ℤ) : ℝ) / 5 := by
      simpa using hnorm_pm 1
    have hnorm_sub : ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 -
        frameCol exampleFrame5x10 ⟨k, hk⟩‖ ^ 2 =
        ((∑ r : Fin 5,
          (examplePartialSumInt k hk' r - exampleSignInt5x10 r ⟨k, hk⟩) ^ 2 : ℤ) : ℝ) / 5 := by
      simpa [sub_eq_add_neg] using hnorm_pm (-1)
    have hiff : ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 +
          frameCol exampleFrame5x10 ⟨k, hk⟩‖ ≤
        ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 -
          frameCol exampleFrame5x10 ⟨k, hk⟩‖ ↔
        (∑ r : Fin 5, (examplePartialSumInt k hk' r + exampleSignInt5x10 r ⟨k, hk⟩) ^ 2) ≤
          (∑ r : Fin 5, (examplePartialSumInt k hk' r - exampleSignInt5x10 r ⟨k, hk⟩) ^ 2) := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_add, hnorm_sub,
        div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5), Int.cast_le]
    have hgreedy := congrArg (Int.cast (R := ℝ)) (exampleFlipSignsInt_greedy ⟨k, hk⟩)
    change _ = (exampleFlipSignsInt ⟨k, hk⟩ : ℝ); rw [← hgreedy]
    by_cases hcond :
        (∑ r : Fin 5, (examplePartialSumInt k hk' r + exampleSignInt5x10 r ⟨k, hk⟩) ^ 2) ≤
          (∑ r : Fin 5, (examplePartialSumInt k hk' r - exampleSignInt5x10 r ⟨k, hk⟩) ^ 2)
    · have hcond' := hiff.mpr hcond; simp only [hcond, hcond', ↓reduceIte, Int.cast_one]
    · have hcond' : ¬ ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 +
          frameCol exampleFrame5x10 ⟨k, hk⟩‖ ≤
        ‖(linearTimeFlippingState exampleFrame5x10 k hk').1 -
          frameCol exampleFrame5x10 ⟨k, hk⟩‖ := fun h ↦ hcond (hiff.mp h)
      simp only [hcond, hcond', ↓reduceIte, Int.cast_neg, Int.cast_one]

/-- Running Algorithm 1 on `exampleFrame5x10` yields the flipping sign pattern
`D = diag(+ - + - - + + - + +)` (line 729). -/
theorem linearTimeFlippingSigns_exampleFrame5x10 :
    linearTimeFlippingSigns exampleFrame5x10 = ![1, -1, 1, -1, -1, 1, 1, -1, 1, 1] := by
  ext j; rw [linearTimeFlippingSigns_def, linearTimeFlippingState_exampleFrame5x10_snd 10 le_rfl j]
  fin_cases j <;> norm_num [exampleFlipSignsInt]

private lemma inner_frameCol_linearTimeFlipping_exampleFrame5x10 (i j : Fin 10) :
    ⟪frameCol (linearTimeFlipping exampleFrame5x10) i,
        frameCol (linearTimeFlipping exampleFrame5x10) j⟫_ℝ =
      ((exampleFlipSignsInt i * exampleFlipSignsInt j *
        ∑ k : Fin 5, exampleSignInt5x10 k i * exampleSignInt5x10 k j : ℤ) : ℝ) / 5 := by
  rw [linearTimeFlipping_def, inner_frameCol_mul_diagonal, star_trivial,
    linearTimeFlippingSigns_def, linearTimeFlippingState_exampleFrame5x10_snd 10 le_rfl i,
    linearTimeFlippingState_exampleFrame5x10_snd 10 le_rfl j, inner_frameCol_exampleFrame5x10]
  push_cast; ring

theorem averageCoherence_linearTimeFlipping_exampleFrame5x10 :
    averageCoherence (linearTimeFlipping exampleFrame5x10) = 7 / 45 := by
  have hN : 1 < Fintype.card (Fin 10) := by decide
  refine le_antisymm ?_ ?_
  · rw [averageCoherence_le_iff hN (by norm_num : (0 : ℝ) ≤ 7 / 45), Fintype.card_fin]; intro i
    simp_rw [inner_frameCol_linearTimeFlipping_exampleFrame5x10, ← Finset.sum_div, ← Int.cast_sum,
      Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), ← Int.cast_abs]
    have hbd : ∀ a : Fin 10, |∑ j ∈ Finset.univ.erase a,
        exampleFlipSignsInt a * exampleFlipSignsInt j *
          ∑ k : Fin 5, exampleSignInt5x10 k a * exampleSignInt5x10 k j| ≤ 7 := by decide
    have hle : ((|∑ j ∈ Finset.univ.erase i,
        exampleFlipSignsInt i * exampleFlipSignsInt j *
          ∑ k : Fin 5, exampleSignInt5x10 k i * exampleSignInt5x10 k j| : ℤ) : ℝ) ≤ 7 := by
      exact_mod_cast hbd i
    linarith
  · have hle := norm_sum_inner_erase_le_averageCoherence
      (linearTimeFlipping exampleFrame5x10) hN (1 : Fin 10)
    have h1 : (∑ j ∈ Finset.univ.erase (1 : Fin 10),
        exampleFlipSignsInt 1 * exampleFlipSignsInt j *
          ∑ k : Fin 5, exampleSignInt5x10 k 1 * exampleSignInt5x10 k j) = -7 := by decide
    rw [Fintype.card_fin] at hle
    simp_rw [inner_frameCol_linearTimeFlipping_exampleFrame5x10, ← Finset.sum_div, ← Int.cast_sum,
      h1] at hle
    norm_num at hle; linarith

/-- After linear-time flipping, `FD = linearTimeFlipping exampleFrame5x10` satisfies `(SCP-2)`:
`ν_{FD} = 7/45 ≈ 0.1556 < 0.2683 ≈ μ_{FD} / √5` (line 730). -/
theorem linearTimeFlipping_exampleFrame5x10_averageCoherence_lt :
    averageCoherence (linearTimeFlipping exampleFrame5x10) <
      worstCaseCoherence (linearTimeFlipping exampleFrame5x10) / Real.sqrt 5 := by
  rw [averageCoherence_linearTimeFlipping_exampleFrame5x10,
    (linearTimeFlipping_isWigglingEquivalent exampleFrame5x10).worstCaseCoherence_eq,
    worstCaseCoherence_exampleFrame5x10]
  have hsq : (7 / 45 : ℝ) ^ 2 < ((3 / 5 : ℝ) / Real.sqrt 5) ^ 2 := by
    rw [div_pow (3 / 5 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq

end Papers.arxiv_1105_4279
