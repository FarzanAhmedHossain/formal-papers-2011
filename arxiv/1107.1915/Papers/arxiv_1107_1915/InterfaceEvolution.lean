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

public import Papers.arxiv_1107_1915.Defs
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Boundary

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Tripolar Loewner Evolution for Interfaces in the Channel Geometry

Formalization of the polygonal interface discretization, Schwarz-Christoffel tripolar
normalization, infinitesimal small-angle expansion, generalized interface Loewner vector field
and driving ODEs, and transformed polygonal growth factors in the upper half-plane and semi-infinite
channel, following Section III.A of M. A. Durán and G. L. Vasconcelos, *Interface growth in the
channel geometry and tripolar Loewner evolutions*, `arXiv:1107.1915v1`
(Phys. Rev. E **84**, 051602, 2011), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».segmentLinearSlope`,
  `Papers.«arxiv-1107.1915».exactVertexAngle`,
  `Papers.«arxiv-1107.1915».linearizedVertexAngle`,
  `Papers.«arxiv-1107.1915».reconstructPolygonalHeight`:
  polygonal segment slopes, exact and linearized exterior vertex angle parameters, and height
  reconstruction from vertex angles.
* `Papers.«arxiv-1107.1915».sum_exactVertexAngle_eq_zero`,
  `Papers.«arxiv-1107.1915».satisfiesLinearMomentSumRules_linearizedVertexAngle`,
  `Papers.«arxiv-1107.1915».linearizedVertexAngle_reconstructPolygonalHeight`:
  exact zero-sum angle identity, linearized first-moment sum rule via Abel summation by parts,
  and exact inversion of vertex-angle reconstruction.
* `Papers.«arxiv-1107.1915».hasDerivAt_im_halfChannelToUpperHalfPlane_vertical`,
  `Papers.«arxiv-1107.1915».hasDerivAt_re_halfChannelToUpperHalfPlane_vertical`:
  first-order vertical height transformation `Im φ(a + i h) = (π / 2) cos((π / 2) a) h + o(h)`
  and vanishing horizontal drift at `h = 0`.
* `Papers.«arxiv-1107.1915».tripolarNormalizedMap_one`,
  `Papers.«arxiv-1107.1915».tripolarNormalizedMap_neg_one`,
  `Papers.«arxiv-1107.1915».tripolarNormalizedMap_affine_unique`,
  `Papers.«arxiv-1107.1915».tripolarNormalizedMap_add_const`,
  `Papers.«arxiv-1107.1915».extendedSCPrimitive`,
  `Papers.«arxiv-1107.1915».tripolarNormalizedMap_extendedSCPrimitive_change_base`:
  affine uniqueness and basepoint invariance of the tripolar Schwarz-Christoffel normalization
  fixing `±1`.
* `Papers.«arxiv-1107.1915».hasDerivAt_firstOrderSCPrimitive`,
  `Papers.«arxiv-1107.1915».hasDerivAt_schwarzChristoffelIntegrand_scale`:
  spatial derivative of the first-order logarithmic Schwarz-Christoffel primitive and first-order
  small-angle derivative of the exact Schwarz-Christoffel integrand.
* `Papers.«arxiv-1107.1915».tendsto_tripolarNormalized_firstOrderSCPrimitive`,
  `Papers.«arxiv-1107.1915».interfaceLoewnerField_one`,
  `Papers.«arxiv-1107.1915».interfaceLoewnerField_neg_one`,
  `Papers.«arxiv-1107.1915».re_interfaceLoewnerField_at_drivingPoint`,
  `Papers.«arxiv-1107.1915».tendsto_re_interfaceLoewnerField_vertical`:
  small-time limit deriving the generalized interface Loewner equation, fixed-point conditions at
  `±1`, and real driving velocities along `ã_i`.
* `Papers.«arxiv-1107.1915».satisfiesLinearMomentSumRules_of_tendsto_div`,
  `Papers.«arxiv-1107.1915».channelVertexHeightCoeff_last`,
  `Papers.«arxiv-1107.1915».channelVertexHeightCoeff_eq_paper_sum`,
  `Papers.«arxiv-1107.1915».tendsto_transformedVertexHeight_div`,
  `Papers.«arxiv-1107.1915».tendsto_linearizedVertexAngle_transformed`,
  `Papers.«arxiv-1107.1915».satisfiesLinearMomentSumRules_transformedGrowthFactorVec`:
  growth-factor sum rules, transformed vertex height coefficients, and trigonometric derivation
  of the upper-half-plane growth factors `d̃_i`.

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`, Section III.A):

* `\label{eq:suma}` (`preprint_pre.tex:311-314`): `exactVertexAngle`,
  `sum_exactVertexAngle_eq_zero`, `sum_linearizedVertexAngle_eq_zero`.
* `\label{eq:suma2}` (`preprint_pre.tex:317-320`): `sum_mul_exactVertexAngle`,
  `satisfiesLinearMomentSumRules_linearizedVertexAngle`, `reconstructPolygonalHeight`,
  `linearizedVertexAngle_reconstructPolygonalHeight`.
* `\label{eq:hit2}` (`preprint_pre.tex:328-331`):
  `hasDerivAt_im_halfChannelToUpperHalfPlane_vertical`,
  `hasDerivAt_re_halfChannelToUpperHalfPlane_vertical`.
* `\label{eq:gtB}`, `\label{eq:varphi}`, `\label{eq:1d}` (`preprint_pre.tex:336-350`):
  `tripolarNormalizedMap_one`, `tripolarNormalizedMap_neg_one`,
  `tripolarNormalizedMap_affine_unique`, `tripolarNormalizedMap_add_const`,
  `extendedSCPrimitive`, `tripolarNormalizedMap_extendedSCPrimitive_change_base`.
* `\label{eq:1c2}` (`preprint_pre.tex:355-358`): `hasDerivAt_firstOrderSCPrimitive`,
  `hasDerivAt_schwarzChristoffelIntegrand_scale`.
* `\label{eq:L}`, `\label{eq:A}`, `\label{eq:B}`, `\label{eq:dit}` (`preprint_pre.tex:361-379`):
  `sub_tripolarNormalized_firstOrderSCPrimitive`,
  `tendsto_tripolarNormalized_firstOrderSCPrimitive`, `interfaceLoewnerField_one`,
  `interfaceLoewnerField_neg_one`.
* `\label{eq:atC}`, `\label{eq:dotai}` (`preprint_pre.tex:383-392`):
  `re_interfaceLoewnerField_at_drivingPoint`, `tendsto_re_interfaceLoewnerField_vertical`.
* `\label{eq:dit2}`, `\label{eq:Ci}`, `\label{eq:sumd}`, `\label{eq:sumd2}`
  (`preprint_pre.tex:408-425`): `satisfiesLinearMomentSumRules_of_tendsto_div`,
  `channelVertexHeightCoeff_zero`, `channelVertexHeightCoeff_last`,
  `channelVertexHeightCoeff_eq_paper_sum`, `tendsto_transformedVertexHeight_div`,
  `transformedGrowthFactorVec_interior`, `tendsto_linearizedVertexAngle_transformed`,
  `satisfiesLinearMomentSumRules_transformedGrowthFactorVec`.

## Formalization notes

No source discrepancies in Section III.A (`preprint_pre.tex:286-427`); see
`Papers/arxiv-1107.1915/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter Set Topology
open scoped Real

/-! ### Section 1: Polygonal Interface Sum Rules and Height Transformation -/

/-- Linearized slope `(h_{m+1} - h_m) / (a_{m+1} - a_m)` of the `m`-th polygonal segment. -/
noncomputable def segmentLinearSlope {M : ℕ} (a h : Fin (M + 2) → ℝ) (m : Fin (M + 1)) : ℝ :=
  (h m.succ - h m.castSucc) / (a m.succ - a m.castSucc)

theorem segmentLinearSlope_def {M : ℕ} (a h : Fin (M + 2) → ℝ) :
    segmentLinearSlope a h = fun m : Fin (M + 1) ↦
      (h m.succ - h m.castSucc) / (a m.succ - a m.castSucc) := by
  rfl

@[simp]
theorem segmentLinearSlope_apply {M : ℕ} (a h : Fin (M + 2) → ℝ) (m : Fin (M + 1)) :
    segmentLinearSlope a h m = (h m.succ - h m.castSucc) / (a m.succ - a m.castSucc) := by
  rfl

/-- Exterior turn parameter `α_i = (θ_i - θ_{i-1}) / π` at vertex `i` for segment angles
`θ : Fin (M + 1) → ℝ`, with `θ_{-1} = θ_{M+1} = 0` outside the interface. -/
noncomputable def exactVertexAngle {M : ℕ} (θ : Fin (M + 1) → ℝ) (i : Fin (M + 2)) : ℝ :=
  (1 / π) *
    ((if hR : i.val + 1 < M + 2 then θ ⟨i.val, by omega⟩ else 0) -
      (if hL : 0 < i.val then θ ⟨i.val - 1, by omega⟩ else 0))

theorem exactVertexAngle_def {M : ℕ} (θ : Fin (M + 1) → ℝ) :
    exactVertexAngle θ = fun i : Fin (M + 2) ↦
      (1 / π) *
        ((if hR : i.val + 1 < M + 2 then θ ⟨i.val, by omega⟩ else 0) -
          (if hL : 0 < i.val then θ ⟨i.val - 1, by omega⟩ else 0)) := by
  rfl

@[simp]
theorem exactVertexAngle_apply {M : ℕ} (θ : Fin (M + 1) → ℝ) (i : Fin (M + 2)) :
    exactVertexAngle θ i =
      (1 / π) *
        ((if hR : i.val + 1 < M + 2 then θ ⟨i.val, by omega⟩ else 0) -
          (if hL : 0 < i.val then θ ⟨i.val - 1, by omega⟩ else 0)) := by
  rfl

/-- Linearized exterior vertex angle parameter `(1 / π) (slope_right - slope_left)` of a
polygonal interface `(a, h)` anchored on the real axis. -/
noncomputable def linearizedVertexAngle {M : ℕ} (a h : Fin (M + 2) → ℝ) (i : Fin (M + 2)) : ℝ :=
  exactVertexAngle (segmentLinearSlope a h) i

theorem linearizedVertexAngle_def {M : ℕ} (a h : Fin (M + 2) → ℝ) :
    linearizedVertexAngle a h = exactVertexAngle (segmentLinearSlope a h) := by
  rfl

@[simp]
theorem linearizedVertexAngle_apply {M : ℕ} (a h : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    linearizedVertexAngle a h i = exactVertexAngle (segmentLinearSlope a h) i := by
  rfl

/-- Left-endpoint evaluation `α_0 = θ_0 / π`. -/
theorem exactVertexAngle_zero {M : ℕ} (θ : Fin (M + 1) → ℝ) :
    exactVertexAngle θ 0 = (1 / π) * θ 0 := by
  simp [exactVertexAngle_apply]

/-- Right-endpoint evaluation `α_{M+1} = -θ_M / π`. -/
theorem exactVertexAngle_last {M : ℕ} (θ : Fin (M + 1) → ℝ) :
    exactVertexAngle θ (Fin.last (M + 1)) = -(1 / π) * θ (Fin.last M) := by
  simp [exactVertexAngle_apply, Fin.last]

/-- Interior-vertex evaluation `α_{k+1} = (θ_{k+1} - θ_k) / π` for `k : Fin M`. -/
theorem exactVertexAngle_interior {M : ℕ} (θ : Fin (M + 1) → ℝ) (k : Fin M) :
    exactVertexAngle θ k.castSucc.succ = (1 / π) * (θ k.succ - θ k.castSucc) := by
  simp only [exactVertexAngle_apply, Fin.val_succ, Fin.val_castSucc]
  have hR : (k.val + 1) + 1 < M + 2 := by omega
  have hL : 0 < k.val + 1 := by omega
  simp only [hR, hL, ↓reduceDIte]
  rfl

/-- Exact polygonal exterior angle sum rule `∑ i, α_i = 0` for arbitrary segment angles `θ`. -/
theorem sum_exactVertexAngle_eq_zero {M : ℕ} (θ : Fin (M + 1) → ℝ) :
    ∑ i : Fin (M + 2), exactVertexAngle θ i = 0 := by
  simp only [exactVertexAngle_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hR : (∑ i : Fin (M + 2), if h : i.val + 1 < M + 2 then θ ⟨i.val, by omega⟩ else 0) =
      ∑ m : Fin (M + 1), θ m := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.castSucc.val + 1 < M + 2 := by simp only [Fin.val_castSucc]; omega
    simp only [hm, ↓reduceDIte]
    rfl
  have hL : (∑ i : Fin (M + 2), if h : 0 < i.val then θ ⟨i.val - 1, by omega⟩ else 0) =
      ∑ m : Fin (M + 1), θ m := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hR, hL, sub_self, mul_zero]

/-- Linearized exterior vertex angles satisfy `∑ i, α_i = 0`. -/
theorem sum_linearizedVertexAngle_eq_zero {M : ℕ} (a h : Fin (M + 2) → ℝ) :
    ∑ i : Fin (M + 2), linearizedVertexAngle a h i = 0 :=
  sum_exactVertexAngle_eq_zero (segmentLinearSlope a h)

/-- Abel summation by parts identity for the first moment `∑ i, a_i α_i`. -/
theorem sum_mul_exactVertexAngle {M : ℕ} (a : Fin (M + 2) → ℝ) (θ : Fin (M + 1) → ℝ) :
    ∑ i : Fin (M + 2), a i * exactVertexAngle θ i =
      -(1 / π) * ∑ m : Fin (M + 1), θ m * (a m.succ - a m.castSucc) := by
  have hterm : ∀ i : Fin (M + 2), a i * exactVertexAngle θ i =
      (1 / π) * ((if hR : i.val + 1 < M + 2 then a i * θ ⟨i.val, by omega⟩ else 0) -
        (if hL : 0 < i.val then a i * θ ⟨i.val - 1, by omega⟩ else 0)) := by
    intro i
    rw [exactVertexAngle_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hR : (∑ i : Fin (M + 2), if h : i.val + 1 < M + 2 then a i * θ ⟨i.val, by omega⟩ else 0) =
      ∑ m : Fin (M + 1), a m.castSucc * θ m := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.castSucc.val + 1 < M + 2 := by simp only [Fin.val_castSucc]; omega
    simp only [hm, ↓reduceDIte]
    rfl
  have hL : (∑ i : Fin (M + 2), if h : 0 < i.val then a i * θ ⟨i.val - 1, by omega⟩ else 0) =
      ∑ m : Fin (M + 1), a m.succ * θ m := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hR, hL, ← Finset.sum_sub_distrib]
  have hdiff : (∑ m : Fin (M + 1), (a m.castSucc * θ m - a m.succ * θ m)) =
      -∑ m : Fin (M + 1), θ m * (a m.succ - a m.castSucc) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hdiff]
  ring

/-- Linearized polygonal vertex angles of an endpoint-anchored profile (`h_0 = h_{M+1} = 0`)
satisfy both `∑ i, α_i = 0` and `∑ i, a_i α_i = 0`. -/
theorem satisfiesLinearMomentSumRules_linearizedVertexAngle {M : ℕ} (a h : Fin (M + 2) → ℝ)
    (ha : ∀ m : Fin (M + 1), a m.castSucc ≠ a m.succ)
    (h0 : h 0 = 0) (hlast : h (Fin.last (M + 1)) = 0) :
    SatisfiesLinearMomentSumRules a (linearizedVertexAngle a h) := by
  rw [satisfiesLinearMomentSumRules_iff]
  refine ⟨sum_linearizedVertexAngle_eq_zero a h, ?_⟩
  rw [linearizedVertexAngle_def, sum_mul_exactVertexAngle]
  have hseg : ∀ m : Fin (M + 1),
      segmentLinearSlope a h m * (a m.succ - a m.castSucc) = h m.succ - h m.castSucc := by
    intro m
    rw [segmentLinearSlope_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr (ha m).symm)]
  simp_rw [hseg]
  rw [Finset.sum_sub_distrib]
  have hsucc : ∑ m : Fin (M + 1), h m.succ = ∑ i : Fin (M + 2), h i - h 0 := by
    (conv_rhs => rw [Fin.sum_univ_succ])
    ring
  have hcast : ∑ m : Fin (M + 1), h m.castSucc =
      ∑ i : Fin (M + 2), h i - h (Fin.last (M + 1)) := by
    (conv_rhs => rw [Fin.sum_univ_castSucc])
    ring
  rw [hsucc, hcast, h0, hlast]
  ring

/-- Reconstruct polygonal vertex heights `h_i = π ∑_{k < i} α_k (a_i - a_k)` from vertex angle
parameters `α : Fin N → ℝ`. -/
noncomputable def reconstructPolygonalHeight {N : ℕ} (a α : Fin N → ℝ) (i : Fin N) : ℝ :=
  π * ∑ k ∈ Finset.univ.filter (· < i), α k * (a i - a k)

theorem reconstructPolygonalHeight_def {N : ℕ} (a α : Fin N → ℝ) :
    reconstructPolygonalHeight a α = fun i : Fin N ↦
      π * ∑ k ∈ Finset.univ.filter (· < i), α k * (a i - a k) := by
  rfl

@[simp]
theorem reconstructPolygonalHeight_apply {N : ℕ} (a α : Fin N → ℝ) (i : Fin N) :
    reconstructPolygonalHeight a α i =
      π * ∑ k ∈ Finset.univ.filter (· < i), α k * (a i - a k) := by
  rfl

/-- The reconstructed height vanishes at the left endpoint `i = 0`. -/
theorem reconstructPolygonalHeight_zero {M : ℕ} (a α : Fin (M + 2) → ℝ) :
    reconstructPolygonalHeight a α 0 = 0 := by
  have hempty : Finset.univ.filter (· < (0 : Fin (M + 2))) = ∅ := by
    ext k
    simp
  rw [reconstructPolygonalHeight_apply, hempty, Finset.sum_empty, mul_zero]

/-- Under `SatisfiesLinearMomentSumRules a α`, the reconstructed height vanishes at the right
endpoint `i = M + 1`. -/
theorem reconstructPolygonalHeight_last {M : ℕ} {a α : Fin (M + 2) → ℝ}
    (hsum : SatisfiesLinearMomentSumRules a α) :
    reconstructPolygonalHeight a α (Fin.last (M + 1)) = 0 := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  rw [reconstructPolygonalHeight_apply]
  have hall : (∑ k ∈ Finset.univ.filter (· < Fin.last (M + 1)),
      α k * (a (Fin.last (M + 1)) - a k)) =
      ∑ k : Fin (M + 2), α k * (a (Fin.last (M + 1)) - a k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkeq : k = Fin.last (M + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
    subst hkeq
    ring
  rw [hall]
  have hexp : (∑ k : Fin (M + 2), α k * (a (Fin.last (M + 1)) - a k)) =
      a (Fin.last (M + 1)) * (∑ k : Fin (M + 2), α k) - ∑ k : Fin (M + 2), a k * α k := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    refine congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hexp, hsum.1, hsum.2]
  ring

private lemma filter_lt_succ_eq_insert {M : ℕ} (m : Fin (M + 1)) :
    Finset.univ.filter (· < m.succ) =
      insert m.castSucc (Finset.univ.filter (· < m.castSucc)) := by
  ext k
  have hk := k.isLt
  have hm := m.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Segment height increment `h_{m+1} - h_m = π (∑_{k ≤ m} α_k) (a_{m+1} - a_m)` for
`reconstructPolygonalHeight`. -/
theorem reconstructPolygonalHeight_succ_sub {M : ℕ} (a α : Fin (M + 2) → ℝ) (m : Fin (M + 1)) :
    reconstructPolygonalHeight a α m.succ - reconstructPolygonalHeight a α m.castSucc =
      π * (∑ k ∈ Finset.univ.filter (· ≤ m.castSucc), α k) * (a m.succ - a m.castSucc) := by
  simp only [reconstructPolygonalHeight_apply]
  rw [filter_lt_succ_eq_insert, Finset.sum_insert (by simp)]
  have hle : Finset.univ.filter (· ≤ m.castSucc) =
      insert m.castSucc (Finset.univ.filter (· < m.castSucc)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hle, Finset.sum_insert (by simp)]
  have hsub : (∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.succ - a k)) -
      (∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.castSucc - a k)) =
      (∑ k ∈ Finset.univ.filter (· < m.castSucc), α k) * (a m.succ - a m.castSucc) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc π * (α m.castSucc * (a m.succ - a m.castSucc) +
        ∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.succ - a k)) -
      π * ∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.castSucc - a k)
      = π * (α m.castSucc * (a m.succ - a m.castSucc) +
          ((∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.succ - a k)) -
            ∑ k ∈ Finset.univ.filter (· < m.castSucc), α k * (a m.castSucc - a k))) := by ring
    _ = π * (α m.castSucc + ∑ k ∈ Finset.univ.filter (· < m.castSucc), α k) *
          (a m.succ - a m.castSucc) := by rw [hsub]; ring

/-- Height reconstruction inverts `linearizedVertexAngle` whenever
`SatisfiesLinearMomentSumRules a α` holds and consecutive nodes are distinct. -/
theorem linearizedVertexAngle_reconstructPolygonalHeight {M : ℕ} {a α : Fin (M + 2) → ℝ}
    (ha : ∀ m : Fin (M + 1), a m.castSucc ≠ a m.succ)
    (hsum : SatisfiesLinearMomentSumRules a α) :
    linearizedVertexAngle a (reconstructPolygonalHeight a α) = α := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  have hslope : ∀ m : Fin (M + 1),
      segmentLinearSlope a (reconstructPolygonalHeight a α) m =
        π * ∑ k ∈ Finset.univ.filter (· ≤ m.castSucc), α k := by
    intro m
    rw [segmentLinearSlope_apply, reconstructPolygonalHeight_succ_sub,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ha m).symm)]
  ext i
  rw [linearizedVertexAngle_apply]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [exactVertexAngle_zero, hslope 0]
    have hle0 : Finset.univ.filter (· ≤ (0 : Fin (M + 1)).castSucc) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.castSucc_zero, Fin.le_zero_iff]
    rw [hle0, Finset.sum_singleton]
    field_simp [hpi]
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · rw [exactVertexAngle_interior, hslope k.succ, hslope k.castSucc]
      have hle_succ : Finset.univ.filter (· ≤ k.succ.castSucc) =
          insert k.castSucc.succ (Finset.univ.filter (· ≤ k.castSucc.castSucc)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [hle_succ, Finset.sum_insert (by simp)]
      have hdiff : π * (α k.castSucc.succ +
          ∑ r ∈ Finset.univ.filter (· ≤ k.castSucc.castSucc), α r) -
          π * ∑ r ∈ Finset.univ.filter (· ≤ k.castSucc.castSucc), α r =
          π * α k.castSucc.succ := by ring
      rw [hdiff]
      field_simp [hpi]
    · have hlast_eq : (Fin.last M).succ = Fin.last (M + 1) := rfl
      rw [hlast_eq, exactVertexAngle_last, hslope (Fin.last M)]
      have hcompl : (∑ k ∈ Finset.univ.filter (· ≤ (Fin.last M).castSucc), α k) +
          α (Fin.last (M + 1)) = ∑ k : Fin (M + 2), α k := by
        have huniv : (Finset.univ : Finset (Fin (M + 2))) =
            insert (Fin.last (M + 1)) (Finset.univ.filter (· ≤ (Fin.last M).castSucc)) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.le_def,
            Fin.val_castSucc, Fin.val_last, Fin.ext_iff, true_iff]
          omega
        conv_rhs => rw [huniv, Finset.sum_insert (by simp), add_comm]
      have hsum_lt : ∑ k ∈ Finset.univ.filter (· ≤ (Fin.last M).castSucc), α k =
          -α (Fin.last (M + 1)) := by
        linarith [hsum.1]
      rw [hsum_lt]
      field_simp [hpi]

/-- First-order vertical height derivative
`d/dh|_{h=0} Im φ(a + i h) = (π / 2) cos((π / 2) a)` under `φ(z) = sin((π / 2) z)`. -/
theorem hasDerivAt_im_halfChannelToUpperHalfPlane_vertical (a : ℝ) :
    HasDerivAt (fun h : ℝ ↦ (Complex.halfChannelToUpperHalfPlane ((a : ℂ) + (h : ℂ) * I)).im)
      (π / 2 * Real.cos (π / 2 * a)) 0 := by
  have heq : (fun h : ℝ ↦ (Complex.halfChannelToUpperHalfPlane ((a : ℂ) + (h : ℂ) * I)).im) =
      fun h : ℝ ↦ Real.cos (π / 2 * a) * Real.sinh (π / 2 * h) := by
    ext h
    rw [Complex.im_halfChannelToUpperHalfPlane]
    simp
  rw [heq]
  have hlin : HasDerivAt (fun h : ℝ ↦ π / 2 * h) (π / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (π / 2)
  have hsinh : HasDerivAt (fun h : ℝ ↦ Real.sinh (π / 2 * h)) (Real.cosh (π / 2 * 0) * (π / 2)) 0 :=
    (Real.hasDerivAt_sinh (π / 2 * 0)).comp 0 hlin
  have hmul := hsinh.const_mul (Real.cos (π / 2 * a))
  convert hmul using 1
  simp [mul_comm]

/-- Vanishing first-order horizontal drift `d/dh|_{h=0} Re φ(a + i h) = 0`. -/
theorem hasDerivAt_re_halfChannelToUpperHalfPlane_vertical (a : ℝ) :
    HasDerivAt (fun h : ℝ ↦ (Complex.halfChannelToUpperHalfPlane ((a : ℂ) + (h : ℂ) * I)).re)
      0 0 := by
  have heq : (fun h : ℝ ↦ (Complex.halfChannelToUpperHalfPlane ((a : ℂ) + (h : ℂ) * I)).re) =
      fun h : ℝ ↦ Real.sin (π / 2 * a) * Real.cosh (π / 2 * h) := by
    ext h
    rw [Complex.re_halfChannelToUpperHalfPlane]
    simp
  rw [heq]
  have hlin : HasDerivAt (fun h : ℝ ↦ π / 2 * h) (π / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (π / 2)
  have hcosh : HasDerivAt (fun h : ℝ ↦ Real.cosh (π / 2 * h)) (Real.sinh (π / 2 * 0) * (π / 2)) 0 :=
    (Real.hasDerivAt_cosh (π / 2 * 0)).comp 0 hlin
  have hmul := hcosh.const_mul (Real.sin (π / 2 * a))
  convert hmul using 1
  simp

/-! ### Section 2: Schwarz-Christoffel Tripolar Normalization and Small-Angle Expansion -/

/-- `tripolarNormalizedMap φ` fixes `1` whenever `φ 1 ≠ φ (-1)`. -/
theorem tripolarNormalizedMap_one {φ : ℂ → ℂ} (h : φ 1 ≠ φ (-1)) :
    tripolarNormalizedMap φ 1 = 1 := by
  rw [tripolarNormalizedMap_apply]
  have hsub : φ 1 - φ (-1) ≠ 0 := sub_ne_zero.mpr h
  field_simp [hsub]
  ring

/-- `tripolarNormalizedMap φ` fixes `-1` whenever `φ 1 ≠ φ (-1)`. -/
theorem tripolarNormalizedMap_neg_one {φ : ℂ → ℂ} (h : φ 1 ≠ φ (-1)) :
    tripolarNormalizedMap φ (-1) = -1 := by
  rw [tripolarNormalizedMap_apply]
  have hsub : φ 1 - φ (-1) ≠ 0 := sub_ne_zero.mpr h
  field_simp [hsub]
  ring

/-- Unique determination of the affine constants `(K, C)` in `K * φ(ζ) + C` fixing `±1`. -/
theorem tripolarNormalizedMap_affine_unique {φ : ℂ → ℂ} (h : φ 1 ≠ φ (-1)) (K C : ℂ) :
    (K * φ 1 + C = 1 ∧ K * φ (-1) + C = -1) ↔
      (K = 2 / (φ 1 - φ (-1)) ∧ C = -(φ 1 + φ (-1)) / (φ 1 - φ (-1))) := by
  have hsub : φ 1 - φ (-1) ≠ 0 := sub_ne_zero.mpr h
  constructor
  · rintro ⟨h1, hm1⟩
    have hK : K * (φ 1 - φ (-1)) = 2 := by linear_combination h1 - hm1
    have hKeq : K = 2 / (φ 1 - φ (-1)) := eq_div_of_mul_eq hsub hK
    have hCeq : C = -(φ 1 + φ (-1)) / (φ 1 - φ (-1)) := by
      rw [hKeq] at h1
      have h1' : 2 * φ 1 + C * (φ 1 - φ (-1)) = φ 1 - φ (-1) := by
        have := congrArg (· * (φ 1 - φ (-1))) h1
        field_simp [hsub] at this
        linear_combination this
      have hCmul : C * (φ 1 - φ (-1)) = -(φ 1 + φ (-1)) := by linear_combination h1'
      exact eq_div_of_mul_eq hsub hCmul
    exact ⟨hKeq, hCeq⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> { field_simp [hsub]; ring }

/-- Any affine normalization `K * φ(ζ) + C` fixing `±1` coincides identically with
`tripolarNormalizedMap φ ζ`. -/
theorem tripolarNormalizedMap_eq_affine {φ : ℂ → ℂ} {K C : ℂ} (h : φ 1 ≠ φ (-1))
    (h1 : K * φ 1 + C = 1) (hm1 : K * φ (-1) + C = -1) (ζ : ℂ) :
    K * φ ζ + C = tripolarNormalizedMap φ ζ := by
  obtain ⟨rfl, rfl⟩ := (tripolarNormalizedMap_affine_unique h K C).mp ⟨h1, hm1⟩
  rw [tripolarNormalizedMap_apply]
  have hsub : φ 1 - φ (-1) ≠ 0 := sub_ne_zero.mpr h
  field_simp [hsub]
  ring

/-- Additive basepoint invariance
`tripolarNormalizedMap (fun ζ ↦ φ ζ + c) = tripolarNormalizedMap φ`. -/
theorem tripolarNormalizedMap_add_const (φ : ℂ → ℂ) (c : ℂ) :
    tripolarNormalizedMap (fun ζ ↦ φ ζ + c) = tripolarNormalizedMap φ := by
  ext ζ
  simp only [tripolarNormalizedMap_apply]
  ring_nf

/-- Boundary-extended Schwarz-Christoffel primitive agreeing with
`TauCeti.schwarzChristoffelPrimitive` on the upper half-plane and
`TauCeti.schwarzChristoffelBoundary` on the real axis. -/
noncomputable def extendedSCPrimitive {N : ℕ} (aTilde alphaTilde : Fin N → ℝ)
    (z₀ : UpperHalfPlane) (ζ : ℂ) : ℂ :=
  if ζ.im = 0 then
    TauCeti.schwarzChristoffelBoundary aTilde (fun i ↦ -alphaTilde i) z₀ ζ.re
  else
    TauCeti.schwarzChristoffelPrimitive aTilde (fun i ↦ -alphaTilde i) z₀ ζ

@[simp]
theorem extendedSCPrimitive_apply {N : ℕ} (aTilde alphaTilde : Fin N → ℝ)
    (z₀ : UpperHalfPlane) (ζ : ℂ) :
    extendedSCPrimitive aTilde alphaTilde z₀ ζ =
      if ζ.im = 0 then
        TauCeti.schwarzChristoffelBoundary aTilde (fun i ↦ -alphaTilde i) z₀ ζ.re
      else
        TauCeti.schwarzChristoffelPrimitive aTilde (fun i ↦ -alphaTilde i) z₀ ζ := by
  rfl

/-- Changing the upper-half-plane basepoint `b ↦ c` leaves the tripolar normalization of the
Schwarz-Christoffel primitive invariant at every `ζ ∈ UpperHalfPlane.upperHalfPlaneSet`. -/
theorem tripolarNormalizedMap_extendedSCPrimitive_change_base {N : ℕ}
    {aTilde : Fin N → ℝ} (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1)
    (alphaTilde : Fin N → ℝ) (b c : UpperHalfPlane)
    {ζ : ℂ} (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    tripolarNormalizedMap (extendedSCPrimitive aTilde alphaTilde b) ζ =
      tripolarNormalizedMap (extendedSCPrimitive aTilde alphaTilde c) ζ := by
  set shift := TauCeti.schwarzChristoffelPrimitive aTilde (fun i ↦ -alphaTilde i) c b
  have h1_sum : (-1 : ℝ) < ∑ i with aTilde i = (1 : ℝ), -alphaTilde i := by
    have hemp : Finset.univ.filter (fun i : Fin N ↦ aTilde i = 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact ne_of_lt (ha i).2
    rw [hemp, Finset.sum_empty]
    norm_num
  have hm1_sum : (-1 : ℝ) < ∑ i with aTilde i = (-1 : ℝ), -alphaTilde i := by
    have hemp : Finset.univ.filter (fun i : Fin N ↦ aTilde i = -1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact ne_of_gt (ha i).1
    rw [hemp, Finset.sum_empty]
    norm_num
  have h1 : extendedSCPrimitive aTilde alphaTilde b 1 =
      extendedSCPrimitive aTilde alphaTilde c 1 - shift := by
    simp only [extendedSCPrimitive_apply, one_im, ↓reduceIte, one_re]
    exact TauCeti.schwarzChristoffelBoundary_change_base aTilde (fun i ↦ -alphaTilde i) b c 1 h1_sum
  have hm1 : extendedSCPrimitive aTilde alphaTilde b (-1) =
      extendedSCPrimitive aTilde alphaTilde c (-1) - shift := by
    simp only [extendedSCPrimitive_apply, neg_im, one_im, neg_zero, ↓reduceIte, neg_re, one_re]
    exact TauCeti.schwarzChristoffelBoundary_change_base aTilde (fun i ↦ -alphaTilde i) b c (-1)
      hm1_sum
  have hζ_ne : ζ.im ≠ 0 := ne_of_gt hζ
  have hζ_eq : extendedSCPrimitive aTilde alphaTilde b ζ =
      extendedSCPrimitive aTilde alphaTilde c ζ - shift := by
    simp only [extendedSCPrimitive_apply, hζ_ne, ↓reduceIte]
    exact TauCeti.schwarzChristoffelPrimitive_change_base aTilde (fun i ↦ -alphaTilde i) b c hζ
  simp only [tripolarNormalizedMap_apply, h1, hm1, hζ_eq]
  ring_nf

/-- Spatial derivative of `firstOrderSCPrimitive aTilde alphaTilde` on the upper half-plane when
`∑ i, alphaTilde i = 0`: the constant `+ 1` terms from differentiating `(ζ - ã_i) log(ζ - ã_i)`
cancel identically. -/
theorem hasDerivAt_firstOrderSCPrimitive {N : ℕ} (aTilde alphaTilde : Fin N → ℝ)
    (hsum : ∑ i : Fin N, alphaTilde i = 0)
    {ζ : ℂ} (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (firstOrderSCPrimitive aTilde alphaTilde)
      (1 - ∑ i : Fin N, (alphaTilde i : ℂ) * log (ζ - (aTilde i : ℂ))) ζ := by
  change 0 < ζ.im at hζ
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun w : ℂ ↦ (alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)))
        ((alphaTilde i : ℂ) * log (ζ - (aTilde i : ℂ)) + (alphaTilde i : ℂ)) ζ := by
    intro i _
    have hslit : ζ - (aTilde i : ℂ) ∈ slitPlane :=
      TauCeti.sub_ofReal_mem_slitPlane_of_im_pos hζ (aTilde i)
    have hne : ζ - (aTilde i : ℂ) ≠ 0 := slitPlane_ne_zero hslit
    have hsub : HasDerivAt (fun w : ℂ ↦ w - (aTilde i : ℂ)) 1 ζ :=
      (hasDerivAt_id ζ).sub_const (aTilde i : ℂ)
    have hlog : HasDerivAt (fun w : ℂ ↦ log (w - (aTilde i : ℂ))) (1 / (ζ - (aTilde i : ℂ))) ζ :=
      hsub.clog hslit
    have hmul : HasDerivAt (fun w : ℂ ↦ (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)))
        (1 * log (ζ - (aTilde i : ℂ)) + (ζ - (aTilde i : ℂ)) * (1 / (ζ - (aTilde i : ℂ)))) ζ :=
      hsub.mul hlog
    have hmul' : HasDerivAt (fun w : ℂ ↦ (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)))
        (log (ζ - (aTilde i : ℂ)) + 1) ζ := by
      convert hmul using 1
      field_simp [hne]
    have hconst := hmul'.const_mul (alphaTilde i : ℂ)
    convert hconst using 1
    · ext w; ring
    · ring
  have hsum_deriv : HasDerivAt
      (fun w : ℂ ↦ ∑ i : Fin N,
        (alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)))
      (∑ i : Fin N, ((alphaTilde i : ℂ) * log (ζ - (aTilde i : ℂ)) + (alphaTilde i : ℂ))) ζ := by
    have hfun : (fun w : ℂ ↦ ∑ i : Fin N,
        (alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ))) =
        ∑ i : Fin N, fun w : ℂ ↦
          (alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) := by
      ext w
      simp
    rw [hfun]
    exact HasDerivAt.sum hterm
  have htotal := (hasDerivAt_id ζ).sub hsum_deriv
  rw [firstOrderSCPrimitive_def]
  convert htotal using 1
  · rfl
  · rw [Finset.sum_add_distrib]
    have hzero : ∑ i : Fin N, (alphaTilde i : ℂ) = 0 := by
      exact_mod_cast hsum
    rw [hzero, add_zero]

/-- First-order small-angle derivative of `TauCeti.schwarzChristoffelIntegrand` with respect to a
scale parameter `s` at `s = 0`, matching the integrand `1 - ∑ i, α̃_i log(ζ - ã_i)` of
`firstOrderSCPrimitive`. -/
theorem hasDerivAt_schwarzChristoffelIntegrand_scale {N : ℕ} (aTilde dTilde : Fin N → ℝ)
    {ζ : ℂ} (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.schwarzChristoffelIntegrand aTilde (fun i ↦ -(s * dTilde i)) ζ)
      (-∑ i : Fin N, (dTilde i : ℂ) * log (ζ - (aTilde i : ℂ))) 0 := by
  change 0 < ζ.im at hζ
  set L : ℂ := -∑ i : Fin N, (dTilde i : ℂ) * log (ζ - (aTilde i : ℂ))
  have hne : ∀ i : Fin N, ζ ≠ (aTilde i : ℂ) := fun i ↦
    sub_ne_zero.mp (slitPlane_ne_zero (TauCeti.sub_ofReal_mem_slitPlane_of_im_pos hζ (aTilde i)))
  have heq : (fun s : ℝ ↦ TauCeti.schwarzChristoffelIntegrand aTilde (fun i ↦ -(s * dTilde i)) ζ) =
      fun s : ℝ ↦ exp ((s : ℂ) * L) := by
    ext s
    rw [TauCeti.schwarzChristoffelIntegrand_eq_exp_sum_log aTilde (fun i ↦ -(s * dTilde i)) hne]
    congr 1
    dsimp [L]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * L) (1 * L) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const L
  have hexp := (Complex.hasDerivAt_exp ((0 : ℝ) * L)).comp (0 : ℝ) hlin
  convert hexp using 1
  · rfl
  · simp

/-! ### Section 3: Generalized Interface Loewner Equation and Driving Velocities -/

private lemma complex_log_neg_ofReal {r : ℝ} (hr : 0 < r) :
    log (-((r : ℝ) : ℂ)) = (Real.log r : ℂ) + (π : ℂ) * I := by
  have hneg : (-((r : ℝ) : ℂ)) = ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [hneg]
  apply Complex.ext
  · simp [log_re, abs_of_pos hr]
  · rw [log_im, arg_ofReal_of_neg (neg_lt_zero.mpr hr)]
    simp

private lemma firstOrderSCPrimitive_one_of_mem_Ioo {N : ℕ} {aTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1) (alphaTilde : Fin N → ℝ) :
    firstOrderSCPrimitive aTilde alphaTilde 1 =
      1 - ((∑ i : Fin N, alphaTilde i * (1 - aTilde i) * Real.log (1 - aTilde i) : ℝ) : ℂ) := by
  rw [firstOrderSCPrimitive_apply]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < 1 - aTilde i := sub_pos.mpr (ha i).2
  have hsub : (1 : ℂ) - (aTilde i : ℂ) = ((1 - aTilde i : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← ofReal_log (le_of_lt hpos)]

private lemma firstOrderSCPrimitive_neg_one_of_sum_rules {N : ℕ} {aTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1) {alphaTilde : Fin N → ℝ}
    (hsum : SatisfiesLinearMomentSumRules aTilde alphaTilde) :
    firstOrderSCPrimitive aTilde alphaTilde (-1) =
      -1 + ((∑ i : Fin N, alphaTilde i * (1 + aTilde i) * Real.log (1 + aTilde i) : ℝ) : ℂ) := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  rw [firstOrderSCPrimitive_apply]
  have hterm : ∀ i : Fin N,
      (alphaTilde i : ℂ) * ((-1 : ℂ) - (aTilde i : ℂ)) * log ((-1 : ℂ) - (aTilde i : ℂ)) =
        -((alphaTilde i * (1 + aTilde i) * Real.log (1 + aTilde i) : ℝ) : ℂ) -
          (π : ℂ) * I * ((alphaTilde i : ℂ) + (aTilde i : ℂ) * (alphaTilde i : ℂ)) := by
    intro i
    have hpos : 0 < 1 + aTilde i := by linarith [(ha i).1]
    have hsub : (-1 : ℂ) - (aTilde i : ℂ) = -((1 + aTilde i : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, complex_log_neg_ofReal hpos]
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin N, (alphaTilde i : ℂ) = 0 := by exact_mod_cast hsum.1
  have hs2 : ∑ i : Fin N, (aTilde i : ℂ) * (alphaTilde i : ℂ) = 0 := by exact_mod_cast hsum.2
  rw [hs1, hs2, add_zero, mul_zero, sub_zero, Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact algebraic representation of the normalized displacement
`w - tripolarNormalizedMap (firstOrderSCPrimitive aTilde alphaTilde) w` in terms of
`interfaceLoewnerField`. -/
theorem sub_tripolarNormalized_firstOrderSCPrimitive {N : ℕ} {aTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1) {alphaTilde : Fin N → ℝ}
    (hsum : SatisfiesLinearMomentSumRules aTilde alphaTilde)
    (hdenom : 1 - ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ) ≠ 0)
    (w : ℂ) :
    w - tripolarNormalizedMap (firstOrderSCPrimitive aTilde alphaTilde) w =
      interfaceLoewnerField aTilde alphaTilde w /
        (1 - ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)) := by
  set φ := firstOrderSCPrimitive aTilde alphaTilde
  have h1 := firstOrderSCPrimitive_one_of_mem_Ioo ha alphaTilde
  have hm1 := firstOrderSCPrimitive_neg_one_of_sum_rules ha hsum
  have hsum_AB : φ 1 + φ (-1) =
      2 * ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffB (aTilde i) : ℂ) := by
    dsimp [φ]
    rw [h1, hm1]
    simp only [interfaceCoeffB_apply]
    push_cast
    simp only [Finset.mul_sum]
    have h1m1 : (1 : ℂ) -
        (∑ x : Fin N, (alphaTilde x : ℂ) * (1 - (aTilde x : ℂ)) * (Real.log (1 - aTilde x) : ℂ)) +
        (-1 +
          ∑ x : Fin N, (alphaTilde x : ℂ) * (1 + (aTilde x : ℂ)) * (Real.log (1 + aTilde x) : ℂ)) =
        ∑ x : Fin N, ((alphaTilde x : ℂ) * (1 + (aTilde x : ℂ)) * (Real.log (1 + aTilde x) : ℂ) -
          (alphaTilde x : ℂ) * (1 - (aTilde x : ℂ)) * (Real.log (1 - aTilde x) : ℂ)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [h1m1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  have hdiff_AB : φ 1 - φ (-1) =
      2 * (1 - ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)) := by
    dsimp [φ]
    rw [h1, hm1]
    simp only [interfaceCoeffA_apply]
    push_cast
    have hcomb : (∑ i : Fin N, (alphaTilde i : ℂ) * (1 - (aTilde i : ℂ)) *
          (Real.log (1 - aTilde i) : ℂ)) +
        (∑ i : Fin N, (alphaTilde i : ℂ) * (1 + (aTilde i : ℂ)) *
          (Real.log (1 + aTilde i) : ℂ)) =
        2 * ∑ i : Fin N, (alphaTilde i : ℂ) *
          (((1 + (aTilde i : ℂ)) * (Real.log (1 + aTilde i) : ℂ) +
            (1 - (aTilde i : ℂ)) * (Real.log (1 - aTilde i) : ℂ)) / 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linear_combination -hcomb
  have hdiff_ne : φ 1 - φ (-1) ≠ 0 := by
    rw [hdiff_AB]
    exact mul_ne_zero two_ne_zero hdenom
  rw [tripolarNormalizedMap_apply]
  have hnum : w * (φ 1 - φ (-1)) - (2 * φ w - (φ 1 + φ (-1))) =
      2 * interfaceLoewnerField aTilde alphaTilde w := by
    have hsum_AB' : φ 1 + φ (-1) =
        ∑ i : Fin N, 2 * ((alphaTilde i : ℂ) * (interfaceCoeffB (aTilde i) : ℂ)) := by
      rw [hsum_AB, Finset.mul_sum]
    have hdiff_AB' : φ 1 - φ (-1) =
        2 - ∑ i : Fin N, 2 * ((alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)) := by
      rw [hdiff_AB, mul_sub, mul_one, Finset.mul_sum]
    rw [hdiff_AB', hsum_AB']
    dsimp [φ]
    rw [firstOrderSCPrimitive_apply, interfaceLoewnerField_apply]
    have hmulA :
        w * (2 - ∑ i : Fin N, 2 * ((alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))) =
        w * 2 - ∑ i : Fin N, w * (2 * ((alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))) := by
      rw [mul_sub, Finset.mul_sum]
    have hmulLog : 2 * (w - ∑ i : Fin N,
        (alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ))) =
        2 * w - ∑ i : Fin N,
          2 * ((alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ))) := by
      rw [mul_sub, Finset.mul_sum]
    rw [hmulA, hmulLog]
    have hcomb : (w * 2 - ∑ i : Fin N,
          w * (2 * ((alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)))) -
        (2 * w - (∑ i : Fin N,
          2 * ((alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)))) -
          ∑ i : Fin N, 2 * ((alphaTilde i : ℂ) * (interfaceCoeffB (aTilde i) : ℂ))) =
        ∑ i : Fin N,
          (2 * ((alphaTilde i : ℂ) * (w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ))) +
            2 * ((alphaTilde i : ℂ) * (interfaceCoeffB (aTilde i) : ℂ)) -
            w * (2 * ((alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc w - (2 * φ w - (φ 1 + φ (-1))) / (φ 1 - φ (-1))
      = (w * (φ 1 - φ (-1)) - (2 * φ w - (φ 1 + φ (-1)))) / (φ 1 - φ (-1)) := by
        field_simp [hdiff_ne]
    _ = (2 * interfaceLoewnerField aTilde alphaTilde w) /
          (2 * (1 - ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))) := by
        rw [hnum, hdiff_AB]
    _ = interfaceLoewnerField aTilde alphaTilde w /
          (1 - ∑ i : Fin N, (alphaTilde i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)) := by
        field_simp [hdenom]

private lemma tendsto_sum_finset {α : Type*} {s : Finset α} {f : α → ℝ → ℂ} {g : α → ℂ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_real {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {g : α → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Small-time Loewner limit deriving `interfaceLoewnerField` as `τ → 0⁺` from the tripolar
normalization of `firstOrderSCPrimitive aTilde (alphaTilde τ)`. -/
theorem tendsto_tripolarNormalized_firstOrderSCPrimitive {N : ℕ} {aTilde dTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1)
    {alphaTilde : ℝ → Fin N → ℝ}
    (hsum : ∀ᶠ τ in 𝓝[>] 0, SatisfiesLinearMomentSumRules aTilde (alphaTilde τ))
    (hd : ∀ i : Fin N, Tendsto (fun τ : ℝ ↦ alphaTilde τ i / τ) (𝓝[>] 0) (𝓝 (dTilde i)))
    (w : ℂ) :
    Tendsto
      (fun τ : ℝ ↦
        (w - tripolarNormalizedMap (firstOrderSCPrimitive aTilde (alphaTilde τ)) w) / (τ : ℂ))
      (𝓝[>] 0) (𝓝 (interfaceLoewnerField aTilde dTilde w)) := by
  have hα_zero : ∀ i : Fin N, Tendsto (fun τ : ℝ ↦ (alphaTilde τ i : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hmul : Tendsto (fun τ : ℝ ↦ (alphaTilde τ i / τ) * τ) (𝓝[>] 0) (𝓝 (dTilde i * 0)) :=
      (hd i).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at hmul
    have hev : (fun τ : ℝ ↦ (alphaTilde τ i / τ) * τ) =ᶠ[𝓝[>] 0] fun τ ↦ alphaTilde τ i := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact div_mul_cancel₀ _ (ne_of_gt hτ)
    have hreal : Tendsto (fun τ : ℝ ↦ alphaTilde τ i) (𝓝[>] 0) (𝓝 0) := hmul.congr' hev
    exact (continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hdenom_lim : Tendsto
      (fun τ : ℝ ↦ 1 - ∑ i : Fin N, (alphaTilde τ i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))
      (𝓝[>] 0) (𝓝 1) := by
    have hsum_lim : Tendsto
        (fun τ : ℝ ↦ ∑ i : Fin N, (alphaTilde τ i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))
        (𝓝[>] 0) (𝓝 (∑ i : Fin N, (0 : ℂ) * (interfaceCoeffA (aTilde i) : ℂ))) :=
      tendsto_sum_finset fun i _ ↦ (hα_zero i).mul_const _
    simp only [zero_mul, Finset.sum_const_zero] at hsum_lim
    simpa using tendsto_const_nhds.sub hsum_lim
  have hnum_lim : Tendsto
      (fun τ : ℝ ↦ interfaceLoewnerField aTilde (alphaTilde τ) w / (τ : ℂ))
      (𝓝[>] 0) (𝓝 (interfaceLoewnerField aTilde dTilde w)) := by
    have heq : (fun τ : ℝ ↦ interfaceLoewnerField aTilde (alphaTilde τ) w / (τ : ℂ)) =ᶠ[𝓝[>] 0]
        fun τ : ℝ ↦ ∑ i : Fin N, ((alphaTilde τ i / τ : ℝ) : ℂ) *
          ((w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) -
            (interfaceCoeffA (aTilde i) : ℂ) * w + (interfaceCoeffB (aTilde i) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hτ)
      rw [interfaceLoewnerField_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      field_simp [hτc]
    have hlim : Tendsto
        (fun τ : ℝ ↦ ∑ i : Fin N, ((alphaTilde τ i / τ : ℝ) : ℂ) *
          ((w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) -
            (interfaceCoeffA (aTilde i) : ℂ) * w + (interfaceCoeffB (aTilde i) : ℂ)))
        (𝓝[>] 0) (𝓝 (interfaceLoewnerField aTilde dTilde w)) := by
      rw [interfaceLoewnerField_apply]
      refine tendsto_sum_finset fun i _ ↦ ?_
      exact ((continuous_ofReal.tendsto (dTilde i)).comp (hd i)).mul_const _
    exact hlim.congr' heq.symm
  have hquot : Tendsto
      (fun τ : ℝ ↦ (interfaceLoewnerField aTilde (alphaTilde τ) w / (τ : ℂ)) /
        (1 - ∑ i : Fin N, (alphaTilde τ i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ)))
      (𝓝[>] 0) (𝓝 (interfaceLoewnerField aTilde dTilde w / 1)) :=
    hnum_lim.div hdenom_lim one_ne_zero
  rw [div_one] at hquot
  have hev_denom : ∀ᶠ τ in 𝓝[>] 0,
      1 - ∑ i : Fin N, (alphaTilde τ i : ℂ) * (interfaceCoeffA (aTilde i) : ℂ) ≠ 0 :=
    hdenom_lim.eventually_ne one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [hsum, hev_denom] with τ hsumτ hdenomτ
  rw [sub_tripolarNormalized_firstOrderSCPrimitive ha hsumτ hdenomτ w]
  ring

/-- The generalized interface Loewner vector field vanishes at `w = 1`. -/
theorem interfaceLoewnerField_one {N : ℕ} {aTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1) (dTilde : Fin N → ℝ) :
    interfaceLoewnerField aTilde dTilde 1 = 0 := by
  rw [interfaceLoewnerField_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpos : 0 < 1 - aTilde i := sub_pos.mpr (ha i).2
  have hsub : (1 : ℂ) - (aTilde i : ℂ) = ((1 - aTilde i : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← ofReal_log (le_of_lt hpos), interfaceCoeffA_apply, interfaceCoeffB_apply]
  push_cast
  have hzero : ((1 - (aTilde i : ℂ)) * (Real.log (1 - aTilde i) : ℂ) -
      ((1 + (aTilde i : ℂ)) * (Real.log (1 + aTilde i) : ℂ) +
        (1 - (aTilde i : ℂ)) * (Real.log (1 - aTilde i) : ℂ)) / 2 * 1 +
      ((1 + (aTilde i : ℂ)) * (Real.log (1 + aTilde i) : ℂ) -
        (1 - (aTilde i : ℂ)) * (Real.log (1 - aTilde i) : ℂ)) / 2) = 0 := by
    ring
  rw [hzero, mul_zero]

/-- The generalized interface Loewner vector field vanishes at `w = -1` under
`SatisfiesLinearMomentSumRules aTilde dTilde`. -/
theorem interfaceLoewnerField_neg_one {N : ℕ} {aTilde : Fin N → ℝ}
    (ha : ∀ i : Fin N, aTilde i ∈ Ioo (-1 : ℝ) 1) {dTilde : Fin N → ℝ}
    (hsum : SatisfiesLinearMomentSumRules aTilde dTilde) :
    interfaceLoewnerField aTilde dTilde (-1) = 0 := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  rw [interfaceLoewnerField_apply]
  have hterm : ∀ i : Fin N,
      (dTilde i : ℂ) *
        (((-1 : ℂ) - (aTilde i : ℂ)) * log ((-1 : ℂ) - (aTilde i : ℂ)) -
          (interfaceCoeffA (aTilde i) : ℂ) * (-1) + (interfaceCoeffB (aTilde i) : ℂ)) =
        -(π : ℂ) * I * ((dTilde i : ℂ) + (aTilde i : ℂ) * (dTilde i : ℂ)) := by
    intro i
    have hpos : 0 < 1 + aTilde i := by linarith [(ha i).1]
    have hsub : (-1 : ℂ) - (aTilde i : ℂ) = -((1 + aTilde i : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, complex_log_neg_ofReal hpos, interfaceCoeffA_apply, interfaceCoeffB_apply]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin N, (dTilde i : ℂ) = 0 := by exact_mod_cast hsum.1
  have hs2 : ∑ i : Fin N, (aTilde i : ℂ) * (dTilde i : ℂ) = 0 := by exact_mod_cast hsum.2
  rw [hs1, hs2, add_zero, mul_zero]

private lemma re_ofReal_mul_log_ofReal (u : ℝ) :
    ((u : ℂ) * log (u : ℂ)).re = u * Real.log |u| := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hmul : ((u : ℂ) * log (u : ℂ)).re = u * (log (u : ℂ)).re := by
      simp [mul_re]
    rw [hmul, log_re, Complex.norm_real, Real.norm_eq_abs]

/-- Real part of `interfaceLoewnerField aTilde dTilde` evaluated at a real driving point
`w = ã_i` equals `interfaceDrivingField aTilde dTilde i`. -/
theorem re_interfaceLoewnerField_at_drivingPoint {N : ℕ} (aTilde dTilde : Fin N → ℝ) (i : Fin N) :
    (interfaceLoewnerField aTilde dTilde (aTilde i : ℂ)).re =
      interfaceDrivingField aTilde dTilde i := by
  rw [interfaceLoewnerField_apply, interfaceDrivingField_apply, re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (aTilde i : ℂ) - (aTilde j : ℂ) = ((aTilde i - aTilde j : ℝ) : ℂ) := by
    push_cast; ring
  have hre_mul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
    simp [mul_re]
  rw [hsub, hre_mul, add_re, sub_re, re_ofReal_mul_log_ofReal, hre_mul, ofReal_re, ofReal_re]

private lemma continuous_sum_finset_real {α β : Type*} [TopologicalSpace β]
    {s : Finset α} {f : α → β → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : β ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_re_mul_log_complex : Continuous (fun z : ℂ ↦ (z * log z).re) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, zero_mul, zero_re]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hreal : Tendsto (fun r : ℝ ↦ r * (|Real.log r| + π)) (𝓝[>] 0) (𝓝 0) := by
      have habs : Tendsto (fun r : ℝ ↦ |r * Real.log r|) (𝓝 0) (𝓝 |0 * Real.log 0|) :=
        (continuous_abs.comp Real.continuous_mul_log).continuousAt
      simp only [zero_mul, abs_zero] at habs
      have habs_nhds : Tendsto (fun r : ℝ ↦ r * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
        refine (habs.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [abs_mul, abs_of_pos hr]
      have hpi : Tendsto (fun r : ℝ ↦ r * π) (𝓝[>] 0) (𝓝 (0 * π)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const π
      rw [zero_mul] at hpi
      convert habs_nhds.add hpi using 1
      · ext r; ring
      · simp
    have hev_real : ∀ᶠ r in 𝓝[>] 0, r * (|Real.log r| + π) < ε :=
      (tendsto_order.mp hreal).2 ε hε
    have hev_norm : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ ∈ Ioi (0 : ℝ) → ‖w‖ * (|Real.log ‖w‖| + π) < ε := by
      have hnorm0 : Tendsto (fun w : ℂ ↦ ‖w‖) (𝓝 0) (𝓝 0) := by
        simpa using continuous_norm.tendsto (0 : ℂ)
      exact hnorm0.eventually (eventually_nhdsWithin_iff.mp hev_real)
    filter_upwards [hev_norm] with w hw
    rw [dist_zero_right]
    by_cases hw0 : w = 0
    · subst hw0; simpa using hε
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hlog_bound : ‖log w‖ ≤ |Real.log ‖w‖| + π := by
        have hre_im : ‖log w‖ ≤ |(log w).re| + |(log w).im| := norm_le_abs_re_add_abs_im (log w)
        rw [log_re, log_im] at hre_im
        have harg : |w.arg| ≤ π := abs_le.mpr ⟨le_of_lt (neg_pi_lt_arg w), arg_le_pi w⟩
        linarith
      calc ‖(w * log w).re‖ ≤ ‖w * log w‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ * ‖log w‖ := norm_mul w (log w)
        _ ≤ ‖w‖ * (|Real.log ‖w‖| + π) :=
          mul_le_mul_of_nonneg_left hlog_bound (norm_nonneg w)
        _ < ε := hw hnorm_pos
  · by_cases hslit : z ∈ slitPlane
    · exact continuous_re.continuousAt.comp (continuousAt_id.mul (continuousAt_clog hslit))
    · have him_zero : z.im = 0 := by
        rw [mem_slitPlane_iff] at hslit
        push Not at hslit
        exact hslit.2
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have him_nhds : ∀ᶠ w in 𝓝 z, |w.im| * π < ε / 2 := by
        have hc : ContinuousAt (fun w : ℂ ↦ |w.im| * π) z :=
          (continuous_abs.comp continuous_im).continuousAt.mul continuousAt_const
        have hv : |z.im| * π = 0 := by simp [him_zero]
        exact (tendsto_order.mp hc.tendsto).2 (ε / 2) (by linarith [hv])
      have hre_nhds : ∀ᶠ w in 𝓝 z, |w.re * Real.log ‖w‖ - z.re * Real.log ‖z‖| < ε / 2 := by
        have hc : ContinuousAt (fun w : ℂ ↦ w.re * Real.log ‖w‖) z :=
          continuous_re.continuousAt.mul
            ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt)
        exact (Metric.tendsto_nhds.mp hc.tendsto) (ε / 2) (by linarith)
      filter_upwards [him_nhds, hre_nhds] with w hw_im hw_re
      rw [Real.dist_eq]
      have hre_exp : (w * log w).re = w.re * Real.log ‖w‖ - w.im * w.arg := by
        simp [mul_re, log_re, log_im]
      have hz_exp : (z * log z).re = z.re * Real.log ‖z‖ := by
        simp [mul_re, log_re, him_zero]
      have harg_le : |w.im * w.arg| ≤ |w.im| * π := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨le_of_lt (neg_pi_lt_arg w), arg_le_pi w⟩) (abs_nonneg w.im)
      rw [hre_exp, hz_exp]
      have htri : |w.re * Real.log ‖w‖ - w.im * w.arg - z.re * Real.log ‖z‖| ≤
          |w.re * Real.log ‖w‖ - z.re * Real.log ‖z‖| + |w.im * w.arg| := by
        have hsplit : w.re * Real.log ‖w‖ - w.im * w.arg - z.re * Real.log ‖z‖ =
            (w.re * Real.log ‖w‖ - z.re * Real.log ‖z‖) - w.im * w.arg := by ring
        rw [hsplit]
        exact abs_sub _ _
      linarith

/-- Boundary limit `lim_{ε → 0⁺} Re interfaceLoewnerField(ã_i + i ε) = interfaceDrivingField i`. -/
theorem tendsto_re_interfaceLoewnerField_vertical {N : ℕ} (aTilde dTilde : Fin N → ℝ) (i : Fin N) :
    Tendsto
      (fun ε : ℝ ↦
        (interfaceLoewnerField aTilde dTilde ((aTilde i : ℂ) + (ε : ℂ) * I)).re)
      (𝓝[>] 0) (𝓝 (interfaceDrivingField aTilde dTilde i)) := by
  have hcont : Continuous (fun w : ℂ ↦ (interfaceLoewnerField aTilde dTilde w).re) := by
    rw [interfaceLoewnerField_def]
    have hsum_re : (fun w : ℂ ↦ (∑ j : Fin N, (dTilde j : ℂ) *
        ((w - (aTilde j : ℂ)) * log (w - (aTilde j : ℂ)) -
          (interfaceCoeffA (aTilde j) : ℂ) * w + (interfaceCoeffB (aTilde j) : ℂ))).re) =
        fun w : ℂ ↦ ∑ j : Fin N, dTilde j *
          (((w - (aTilde j : ℂ)) * log (w - (aTilde j : ℂ))).re -
            interfaceCoeffA (aTilde j) * w.re + interfaceCoeffB (aTilde j)) := by
      ext w
      rw [re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_re]
    rw [hsum_re]
    refine continuous_sum_finset_real fun j _ ↦ continuous_const.mul ?_
    refine ((continuous_re_mul_log_complex.comp (continuous_id.sub continuous_const)).sub
      (continuous_const.mul continuous_re)).add continuous_const
  have hpath : Tendsto (fun ε : ℝ ↦ (aTilde i : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (aTilde i : ℂ)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (aTilde i : ℂ) + (ε : ℂ) * I) (𝓝 0)
        (𝓝 ((aTilde i : ℂ) + (0 : ℂ) * I)) :=
      tendsto_const_nhds.add ((continuous_ofReal.tendsto (0 : ℝ)).mul_const I)
    simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [← re_interfaceLoewnerField_at_drivingPoint]
  exact (hcont.tendsto (aTilde i : ℂ)).comp hpath

/-! ### Section 4: Transformed Polygonal Growth Factors -/

/-- Growth factors `d_i = lim_{τ → 0⁺} α_i(τ) / τ` inherit `SatisfiesLinearMomentSumRules a d`. -/
theorem satisfiesLinearMomentSumRules_of_tendsto_div {N : ℕ} {a d : Fin N → ℝ}
    {α : ℝ → Fin N → ℝ}
    (hsum : ∀ᶠ τ in 𝓝[>] 0, SatisfiesLinearMomentSumRules a (α τ))
    (hd : ∀ i : Fin N, Tendsto (fun τ : ℝ ↦ α τ i / τ) (𝓝[>] 0) (𝓝 (d i))) :
    SatisfiesLinearMomentSumRules a d := by
  rw [satisfiesLinearMomentSumRules_iff]
  have h1_lim : Tendsto (fun τ : ℝ ↦ ∑ i : Fin N, α τ i / τ) (𝓝[>] 0) (𝓝 (∑ i : Fin N, d i)) :=
    tendsto_sum_finset_real fun i _ ↦ hd i
  have h1_zero : ∀ᶠ τ in 𝓝[>] 0, ∑ i : Fin N, α τ i / τ = 0 := by
    filter_upwards [hsum] with τ hτ
    rw [satisfiesLinearMomentSumRules_iff] at hτ
    rw [← Finset.sum_div, hτ.1, zero_div]
  have h2_lim : Tendsto (fun τ : ℝ ↦ ∑ i : Fin N, a i * (α τ i / τ)) (𝓝[>] 0)
      (𝓝 (∑ i : Fin N, a i * d i)) :=
    tendsto_sum_finset_real fun i _ ↦ (hd i).const_mul (a i)
  have h2_zero : ∀ᶠ τ in 𝓝[>] 0, ∑ i : Fin N, a i * (α τ i / τ) = 0 := by
    filter_upwards [hsum] with τ hτ
    rw [satisfiesLinearMomentSumRules_iff] at hτ
    have hmul : ∀ i : Fin N, a i * (α τ i / τ) = (a i * α τ i) / τ := fun i ↦ by ring
    simp_rw [hmul]
    rw [← Finset.sum_div, hτ.2, zero_div]
  exact ⟨tendsto_nhds_unique h1_lim (tendsto_const_nhds.congr' (h1_zero.mono fun _ h ↦ h.symm)),
    tendsto_nhds_unique h2_lim (tendsto_const_nhds.congr' (h2_zero.mono fun _ h ↦ h.symm))⟩

/-- Left-endpoint vanishing `C_0 = 0` of the scaled transformed vertex height coefficient. -/
theorem channelVertexHeightCoeff_zero {M : ℕ} (a d : Fin (M + 2) → ℝ) :
    channelVertexHeightCoeff a d 0 = 0 := by
  have hempty : Finset.univ.filter (· < (0 : Fin (M + 2))) = ∅ := by
    ext k; simp
  rw [channelVertexHeightCoeff_apply, hempty, Finset.sum_empty, mul_zero]

/-- Right-endpoint vanishing `C_{M+1} = 0` under `SatisfiesLinearMomentSumRules a d`. -/
theorem channelVertexHeightCoeff_last {M : ℕ} {a d : Fin (M + 2) → ℝ}
    (hsum : SatisfiesLinearMomentSumRules a d) :
    channelVertexHeightCoeff a d (Fin.last (M + 1)) = 0 := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  rw [channelVertexHeightCoeff_apply]
  have hall : (∑ k ∈ Finset.univ.filter (· < Fin.last (M + 1)),
      d k * (a (Fin.last (M + 1)) - a k)) =
      ∑ k : Fin (M + 2), d k * (a (Fin.last (M + 1)) - a k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkeq : k = Fin.last (M + 1) := le_antisymm (Fin.le_last k) (not_lt.mp hk)
    subst hkeq
    ring
  rw [hall]
  have hexp : (∑ k : Fin (M + 2), d k * (a (Fin.last (M + 1)) - a k)) =
      a (Fin.last (M + 1)) * (∑ k : Fin (M + 2), d k) - ∑ k : Fin (M + 2), a k * d k := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    refine congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hexp, hsum.1, hsum.2]
  ring

/-- Index-reversal equivalence between `∑_{k < i} d_k (a_i - a_k)` and the backward-difference sum
`∑_{j = 1}^{i} d_{i - j} (a_i - a_{i - j})`. -/
theorem channelVertexHeightCoeff_eq_paper_sum {N : ℕ} (a d : Fin N → ℝ) (i : Fin N) :
    channelVertexHeightCoeff a d i =
      π / 2 * Real.cos (π / 2 * a i) *
        ∑ j ∈ Finset.Ico 1 (i.val + 1),
          d ⟨i.val - j, by omega⟩ * (a i - a ⟨i.val - j, by omega⟩) := by
  rw [channelVertexHeightCoeff_apply]
  congr 1
  refine Finset.sum_bij (fun (k : Fin N) (hk : k ∈ Finset.univ.filter (· < i)) ↦ i.val - k.val)
    ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk₁ hk₂
    ext
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    refine ⟨⟨i.val - j, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
    have hidx : (⟨i.val - (i.val - k.val), by omega⟩ : Fin N) = k := by
      ext; simp; omega
    rw [hidx]

/-- Small-time quotient limit `lim_{τ → 0⁺} h̃_i(τ) / (π τ) = C_i` for reconstructed polygonal
heights. -/
theorem tendsto_transformedVertexHeight_div {N : ℕ} (a d : Fin N → ℝ)
    {α : ℝ → Fin N → ℝ}
    (hd : ∀ k : Fin N, Tendsto (fun τ : ℝ ↦ α τ k / τ) (𝓝[>] 0) (𝓝 (d k)))
    (i : Fin N) :
    Tendsto
      (fun τ : ℝ ↦ transformedVertexHeight (a i) (reconstructPolygonalHeight a (α τ) i) / (π * τ))
      (𝓝[>] 0) (𝓝 (channelVertexHeightCoeff a d i)) := by
  have heq : (fun τ : ℝ ↦
      transformedVertexHeight (a i) (reconstructPolygonalHeight a (α τ) i) / (π * τ)) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ π / 2 * Real.cos (π / 2 * a i) *
        ∑ k ∈ Finset.univ.filter (· < i), (α τ k / τ) * (a i - a k) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    rw [transformedVertexHeight_apply, reconstructPolygonalHeight_apply]
    have hsum_eq : (∑ k ∈ Finset.univ.filter (· < i), α τ k * (a i - a k)) / τ =
        ∑ k ∈ Finset.univ.filter (· < i), (α τ k / τ) * (a i - a k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    calc (π / 2 * Real.cos (π / 2 * a i) *
          (π * ∑ k ∈ Finset.univ.filter (· < i), α τ k * (a i - a k))) / (π * τ)
        = π / 2 * Real.cos (π / 2 * a i) *
            ((∑ k ∈ Finset.univ.filter (· < i), α τ k * (a i - a k)) / τ) := by
          field_simp [hpi, hτ_ne]
      _ = π / 2 * Real.cos (π / 2 * a i) *
            ∑ k ∈ Finset.univ.filter (· < i), (α τ k / τ) * (a i - a k) := by
          rw [hsum_eq]
  have hlim : Tendsto
      (fun τ : ℝ ↦ π / 2 * Real.cos (π / 2 * a i) *
        ∑ k ∈ Finset.univ.filter (· < i), (α τ k / τ) * (a i - a k))
      (𝓝[>] 0) (𝓝 (channelVertexHeightCoeff a d i)) := by
    rw [channelVertexHeightCoeff_apply]
    refine tendsto_const_nhds.mul (tendsto_sum_finset_real fun k _ ↦ ?_)
    exact (hd k).mul_const (a i - a k)
  exact hlim.congr' heq.symm

/-- At every interior vertex `k.castSucc.succ`, `transformedGrowthFactorVec` agrees with
`transformedInteriorGrowthFactor`. -/
theorem transformedGrowthFactorVec_interior {M : ℕ} (a d : Fin (M + 2) → ℝ) (k : Fin M) :
    transformedGrowthFactorVec a d k.castSucc.succ = transformedInteriorGrowthFactor a d k := by
  rw [transformedGrowthFactorVec_apply, transformedInteriorGrowthFactor_apply]
  have hR : k.castSucc.succ.val + 1 < M + 2 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  have hL : 0 < k.castSucc.succ.val := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [hR, hL, ↓reduceDIte]
  have hnext : (⟨k.castSucc.succ.val + 1, hR⟩ : Fin (M + 2)) = k.succ.succ := by
    ext; simp
  have hprev : (⟨k.castSucc.succ.val - 1, by omega⟩ : Fin (M + 2)) = k.castSucc.castSucc := by
    ext; simp
  rw [hnext, hprev]

/-- Exact relation
`transformedGrowthFactorVec a d i =`
`π * linearizedVertexAngle (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d) i`. -/
theorem transformedGrowthFactorVec_eq_pi_mul_linearizedVertexAngle {M : ℕ}
    (a d : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    transformedGrowthFactorVec a d i =
      π * linearizedVertexAngle (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d) i := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [transformedGrowthFactorVec_apply, linearizedVertexAngle_apply, exactVertexAngle_apply]
  have hR_eq :
      (if hR : i.val + 1 < M + 2 then
          (channelVertexHeightCoeff a d ⟨i.val + 1, hR⟩ - channelVertexHeightCoeff a d i) /
            (transformedDrivingPoint (a ⟨i.val + 1, hR⟩) - transformedDrivingPoint (a i))
        else 0) =
      (if hR : i.val + 1 < M + 2 then
          segmentLinearSlope (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d)
            ⟨i.val, by omega⟩
        else 0) := by
    split_ifs with hR
    · rw [segmentLinearSlope_apply]
      rfl
    · rfl
  have hL_eq :
      (if hL : 0 < i.val then
          (channelVertexHeightCoeff a d ⟨i.val - 1, by omega⟩ - channelVertexHeightCoeff a d i) /
            (transformedDrivingPoint (a i) -
              transformedDrivingPoint (a ⟨i.val - 1, by omega⟩))
        else 0) =
      -(if hL : 0 < i.val then
          segmentLinearSlope (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d)
            ⟨i.val - 1, by omega⟩
        else 0) := by
    split_ifs with hL
    · rw [segmentLinearSlope_apply]
      have hsucc : (⟨i.val - 1, by omega⟩ : Fin (M + 1)).succ = i := by
        ext; simp; omega
      have hcast : (⟨i.val - 1, by omega⟩ : Fin (M + 1)).castSucc = ⟨i.val - 1, by omega⟩ := by
        ext; simp
      rw [hsucc, hcast]
      simp only [Function.comp_apply]
      ring
    · ring
  rw [hR_eq, hL_eq]
  field_simp [hpi]
  ring

/-- Small-time trigonometric derivation of the interior transformed growth factor `d̃_i` as
`lim_{τ → 0⁺} α̃_i(τ) / τ`. -/
theorem tendsto_linearizedVertexAngle_transformed {M : ℕ} {a d : Fin (M + 2) → ℝ}
    {α : ℝ → Fin (M + 2) → ℝ}
    (hd : ∀ k : Fin (M + 2), Tendsto (fun τ : ℝ ↦ α τ k / τ) (𝓝[>] 0) (𝓝 (d k)))
    (k : Fin M) :
    Tendsto
      (fun τ : ℝ ↦
        linearizedVertexAngle (transformedDrivingPoint ∘ a)
          (fun j : Fin (M + 2) ↦
            transformedVertexHeight (a j) (reconstructPolygonalHeight a (α τ) j))
          k.castSucc.succ / τ)
      (𝓝[>] 0) (𝓝 (transformedInteriorGrowthFactor a d k)) := by
  set aT := transformedDrivingPoint ∘ a
  set iPrev := k.castSucc.castSucc
  set iCur := k.castSucc.succ
  set iNext := k.succ.succ
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have heq : (fun τ : ℝ ↦
      linearizedVertexAngle aT
        (fun j : Fin (M + 2) ↦
          transformedVertexHeight (a j) (reconstructPolygonalHeight a (α τ) j))
        iCur / τ) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦
        ((transformedVertexHeight (a iNext) (reconstructPolygonalHeight a (α τ) iNext) / (π * τ) -
            transformedVertexHeight (a iCur) (reconstructPolygonalHeight a (α τ) iCur) / (π * τ)) /
          (aT iNext - aT iCur)) +
        ((transformedVertexHeight (a iPrev) (reconstructPolygonalHeight a (α τ) iPrev) / (π * τ) -
            transformedVertexHeight (a iCur) (reconstructPolygonalHeight a (α τ) iCur) / (π * τ)) /
          (aT iCur - aT iPrev)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    rw [linearizedVertexAngle_apply, exactVertexAngle_interior, segmentLinearSlope_apply,
      segmentLinearSlope_apply]
    dsimp [iPrev, iCur, iNext]
    field_simp [hpi, hτ_ne]
    ring
  have hlim_next := tendsto_transformedVertexHeight_div a d hd iNext
  have hlim_cur := tendsto_transformedVertexHeight_div a d hd iCur
  have hlim_prev := tendsto_transformedVertexHeight_div a d hd iPrev
  have hlim : Tendsto
      (fun τ : ℝ ↦
        ((transformedVertexHeight (a iNext) (reconstructPolygonalHeight a (α τ) iNext) / (π * τ) -
            transformedVertexHeight (a iCur) (reconstructPolygonalHeight a (α τ) iCur) / (π * τ)) /
          (aT iNext - aT iCur)) +
        ((transformedVertexHeight (a iPrev) (reconstructPolygonalHeight a (α τ) iPrev) / (π * τ) -
            transformedVertexHeight (a iCur) (reconstructPolygonalHeight a (α τ) iCur) / (π * τ)) /
          (aT iCur - aT iPrev)))
      (𝓝[>] 0) (𝓝 (transformedInteriorGrowthFactor a d k)) := by
    rw [transformedInteriorGrowthFactor_apply]
    refine (((hlim_next.sub hlim_cur).div_const _).add ((hlim_prev.sub hlim_cur).div_const _))
  exact hlim.congr' heq.symm

/-- Strictly increasing nodes in `(-1, 1)` transform under `ã = sin((π / 2) a)` to strictly
increasing nodes in `(-1, 1)`. -/
theorem strictMono_transformedDrivingPoint_comp {N : ℕ} {a : Fin N → ℝ}
    (ha_mono : StrictMono a) (ha_mem : ∀ i : Fin N, a i ∈ Ioo (-1 : ℝ) 1) :
    StrictMono (transformedDrivingPoint ∘ a) := by
  intro i j hij
  have hpi : 0 < π := Real.pi_pos
  have hi : π / 2 * a i ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [(ha_mem i).1, (ha_mem i).2]
  have hj : π / 2 * a j ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [(ha_mem j).1, (ha_mem j).2]
  have hlt : π / 2 * a i < π / 2 * a j := mul_lt_mul_of_pos_left (ha_mono hij) (by linarith)
  simp only [Function.comp_apply, transformedDrivingPoint_apply]
  exact Real.strictMonoOn_sin hi hj hlt

/-- The transformed polygonal growth factors `d̃ : Fin (M + 2) → ℝ` satisfy both linear moment sum
rules `∑ i, d̃_i = 0` and `∑ i, ã_i d̃_i = 0`. -/
theorem satisfiesLinearMomentSumRules_transformedGrowthFactorVec {M : ℕ} {a d : Fin (M + 2) → ℝ}
    (ha_mono : StrictMono a) (ha_mem : ∀ i : Fin (M + 2), a i ∈ Ioo (-1 : ℝ) 1)
    (hsum : SatisfiesLinearMomentSumRules a d) :
    SatisfiesLinearMomentSumRules (transformedDrivingPoint ∘ a)
      (transformedGrowthFactorVec a d) := by
  rw [satisfiesLinearMomentSumRules_iff]
  have haT_mono := strictMono_transformedDrivingPoint_comp ha_mono ha_mem
  have haT_ne : ∀ m : Fin (M + 1),
      (transformedDrivingPoint ∘ a) m.castSucc ≠ (transformedDrivingPoint ∘ a) m.succ :=
    fun m ↦ ne_of_lt (haT_mono Fin.castSucc_lt_succ)
  have hbase := satisfiesLinearMomentSumRules_linearizedVertexAngle
    (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d) haT_ne
    (channelVertexHeightCoeff_zero a d) (channelVertexHeightCoeff_last hsum)
  rw [satisfiesLinearMomentSumRules_iff] at hbase
  have heq : transformedGrowthFactorVec a d =
      fun i : Fin (M + 2) ↦
        π * linearizedVertexAngle
          (transformedDrivingPoint ∘ a) (channelVertexHeightCoeff a d) i := by
    ext i
    exact transformedGrowthFactorVec_eq_pi_mul_linearizedVertexAngle a d i
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum, hbase.1, mul_zero]
  · have hmul : ∀ i : Fin (M + 2),
        (transformedDrivingPoint ∘ a) i *
          (π * linearizedVertexAngle (transformedDrivingPoint ∘ a)
            (channelVertexHeightCoeff a d) i) =
        π * ((transformedDrivingPoint ∘ a) i *
          linearizedVertexAngle (transformedDrivingPoint ∘ a)
            (channelVertexHeightCoeff a d) i) := fun i ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, hbase.2, mul_zero]

end Papers.arxiv_1107_1915
