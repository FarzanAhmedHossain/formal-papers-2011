module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Krebbers, Bas Spitters, "Type
   classes for efficient exact real arithmetic in Coq", arXiv:1106.3448 (v3),
   https://arxiv.org/abs/1106.3448, DOI: https://doi.org/10.2168/LMCS-9(1:1)2013. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.PseudoOrder
public import PaperLib.NumericalAnalysis.FloatingPoint.DyadicRationals
public import PaperLib.Topology.MetricSpace.BallCompletion
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Topology.Continuous

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Papers.arxiv_1106_3448.Basic

/-!
# Completion Reals over Approximate Rationals, Order, Apartness, and Reciprocal

Formalization of Section 5 of Krebbers and Spitters (*Type classes for efficient exact real
arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS 9(1:1), 2013):

1. **Ball-relation and prelength space structure on `AppRationals AQ` (Section 5)**:
   realizes any type `AQ` of approximate rationals as a `PaperLib.Metric.BallMetricSpace` and
   `PaperLib.Metric.PrelengthSpace` via the dense embedding `AppRationals.toQ : AQ →+* ℚ`.
2. **Completion reals `CReal AQ` and `compress` (Section 5)**:
   defines `CReal AQ := PaperLib.Metric.BallCompletion AQ`, canonical embeddings
   `ofAQ : AQ → CReal AQ` and `ofRat : ℚ → CReal AQ`, dyadic logarithm `qdlog2`, and the
   bit-length compression operation `compress : CReal AQ → CReal AQ` satisfying
   `compress_eq : compress x = x`.
3. **Constructive completion arithmetic and ring isomorphism `toReal : CReal AQ → ℝ` (Section 5)**:
   constructs the limit evaluation `toReal`, proves `abs_toReal_sub_toQ_le`,
   `abs_toReal_sub_le_of_ball`, `ball_of_abs_toReal_sub_le`, and universal lift lemmas
   `toReal_bind_of_continuousAt`, `toReal_map_of_continuousAt`, and
   `toReal_map₂_of_continuousAt`, defines negation (`BallCompletion.map`), addition
   (`BallCompletion.map₂`), subtraction (`x + (-y)`), and multiplication
   (`BallCompletion.bind`/`BallCompletion.map` with modulus from `(BallCompletion.out y).approx 1`)
   constructively on `CReal AQ`, endows `CReal AQ` with `CommRing (CReal AQ)`, and constructs
   `toRealRingEquiv : CReal AQ ≃+* ℝ`.
4. **Order, apartness, equivalence of `<ₚ` and `<ₜ`, and reciprocal (Section 5.1)**:
   defines `NonNeg`, `LE`, `Pos`, `ltType`, `apartType`, `ltProp`, `LT`, and
   `PaperLib.ConstructiveOrder.Apartness`, proves `le_iff_toReal_le`, `lt_iff_toReal_lt`,
   `lt_iff_nonempty_ltType` via `constructiveIndefiniteDescriptionNat`,
   `apart_iff_nonempty_apartType`, `PaperLib.ConstructiveOrder.PseudoOrder (CReal AQ)`,
   `PaperLib.ConstructiveOrder.PseudoRingOrder (CReal AQ)`, and constructs the reciprocal
   `recip (x : CReal AQ) (hx : apartType 0 x) : CReal AQ` using `AppDiv.appDiv` with
   `mul_recip : x * recip x hx = 1`.
5. **Concrete instantiations (Sections 5.2–5.3)**:
   specializes `CReal` to `PaperLib.FloatingPoint.DyadicRat` (Section 5.2) and `ℚ` (Section 5.3).

## Main declarations

- `Papers.«arxiv-1106.3448».instBallMetricSpaceOfAppRationals` (`ball_appRationals_iff`),
  `Papers.«arxiv-1106.3448».instPrelengthSpaceOfAppRationals`.
- `Papers.«arxiv-1106.3448».CReal`, `Papers.«arxiv-1106.3448».ofAQ`,
  `Papers.«arxiv-1106.3448».ofRat`, `Papers.«arxiv-1106.3448».qdlog2`,
  `Papers.«arxiv-1106.3448».two_zpow_qdlog2_le`, `Papers.«arxiv-1106.3448».compress`,
  `Papers.«arxiv-1106.3448».compress_eq`.
- `Papers.«arxiv-1106.3448».toReal`, `Papers.«arxiv-1106.3448».abs_toReal_sub_toQ_le`,
  `Papers.«arxiv-1106.3448».toReal_mk_eq_of_approx_le`,
  `Papers.«arxiv-1106.3448».abs_toReal_sub_le_of_ball`,
  `Papers.«arxiv-1106.3448».ball_of_abs_toReal_sub_le`,
  `Papers.«arxiv-1106.3448».toReal_bind_of_continuousAt`,
  `Papers.«arxiv-1106.3448».toReal_map_of_continuousAt`,
  `Papers.«arxiv-1106.3448».toReal_map₂_of_continuousAt`,
  `Papers.«arxiv-1106.3448».toReal_ofAQ`, `Papers.«arxiv-1106.3448».toReal_ofRat`,
  `Papers.«arxiv-1106.3448».toReal_injective`, `Papers.«arxiv-1106.3448».toReal_surjective`,
  `Papers.«arxiv-1106.3448».toRealRingEquiv`.
- `Papers.«arxiv-1106.3448».NonNeg`, `Papers.«arxiv-1106.3448».le_iff_toReal_le`,
  `Papers.«arxiv-1106.3448».Pos`, `Papers.«arxiv-1106.3448».ltType`,
  `Papers.«arxiv-1106.3448».apartType`, `Papers.«arxiv-1106.3448».ltProp`,
  `Papers.«arxiv-1106.3448».lt_iff_toReal_lt`, `Papers.«arxiv-1106.3448».ltTypeOfLt`,
  `Papers.«arxiv-1106.3448».lt_iff_nonempty_ltType`,
  `Papers.«arxiv-1106.3448».apart_iff_nonempty_apartType`,
  `Papers.«arxiv-1106.3448».instPseudoOrderCReal`,
  `Papers.«arxiv-1106.3448».instPseudoRingOrderCReal`,
  `Papers.«arxiv-1106.3448».recip`, `Papers.«arxiv-1106.3448».mul_recip`,
  `Papers.«arxiv-1106.3448».toReal_recip`.
- `Papers.«arxiv-1106.3448».toReal_rat_ofRat`,
  `Papers.«arxiv-1106.3448».toReal_dyadicRat_ofAQ`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`):
- Section 5 (introduction):
  `CReal`, `ofAQ`, `ofRat`, `qdlog2`, `compress`, `compress_eq`, `toReal`, `toRealRingEquiv`.
- Section 5.1 (*Order and apartness*):
  `NonNeg`, `Pos`, `ltType`, `apartType`, `ltProp`, `lt_iff_nonempty_ltType`,
  `apart_iff_nonempty_apartType`, `instPseudoOrderCReal`, `instPseudoRingOrderCReal`, `recip`.
- Section 5.2 (*Implementation using the dyadics*):
  `toReal_dyadicRat_ofAQ`, `toReal_dyadicRat_ofMk`.
- Section 5.3 (*Implementation using the rationals*):
  `toReal_rat_ofRat`, `toReal_rat_ofAQ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder FloatingPoint Metric
open scoped Papers.arxiv_1106_3448

universe u

/-! ### Section 5: Ball Metric Space and Prelength Space on `AppRationals AQ` -/

section AppRationalsMetric

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- Any approximate rationals type `AQ` forms a `BallMetricSpace` with closed-ball relation
`|toQ x - toQ y| ≤ ε`. -/
scoped instance (priority := 100) instBallMetricSpaceOfAppRationals : BallMetricSpace AQ where
  ball ε x y := |AppRationals.toQ x - AppRationals.toQ y| ≤ ε
  ball_refl x _ hε := by
    rw [sub_self, abs_zero]
    exact le_of_lt hε
  ball_symm _ h := by rwa [abs_sub_comm]
  ball_triangle _ _ h₁ h₂ := by
    calc |AppRationals.toQ _ - AppRationals.toQ _|
        ≤ |AppRationals.toQ _ - AppRationals.toQ _| +
            |AppRationals.toQ _ - AppRationals.toQ _| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h₁ h₂
  ball_closed _ h := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    linarith [h δ hδ]
  ball_eq {x y} h := by
    apply AppRationals.toQ_injective AQ
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    linarith [h ε hε]

/-- Characterization of the ball relation on `AppRationals AQ`. -/
theorem ball_appRationals_iff {ε : ℚ} {x y : AQ} :
    BallMetricSpace.ball ε x y ↔ |AppRationals.toQ x - AppRationals.toQ y| ≤ ε :=
  Iff.rfl

/-- Any approximate rationals type `AQ` forms a `PrelengthSpace` by approximating the weighted
convex combination `(δ₂ * toQ a + δ₁ * toQ b) / (δ₁ + δ₂)` via `AppRationals.aq_dense`. -/
scoped instance (priority := 100) instPrelengthSpaceOfAppRationals : PrelengthSpace AQ where
  prelength {a b ε δ₁ δ₂} _ hδ₁ hδ₂ hlt hab := by
    rw [ball_appRationals_iff] at hab
    have hden : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
    have hslack : 0 < δ₁ + δ₂ - ε := sub_pos.mpr hlt
    set η : ℚ := min (δ₁ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂)) (δ₂ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂))
    have hη : 0 < η := lt_min
      ((div_pos_iff_of_pos_right hden).mpr (mul_pos hδ₁ hslack))
      ((div_pos_iff_of_pos_right hden).mpr (mul_pos hδ₂ hslack))
    set q : ℚ := (δ₂ * AppRationals.toQ a + δ₁ * AppRationals.toQ b) / (δ₁ + δ₂)
    obtain ⟨c, hc⟩ := AppRationals.aq_dense (AQ := AQ) q η hη
    refine ⟨c, ?_, ?_⟩
    · rw [ball_appRationals_iff]
      have hdiff : AppRationals.toQ a - q =
          δ₁ * (AppRationals.toQ a - AppRationals.toQ b) / (δ₁ + δ₂) := by
        dsimp [q]
        field_simp [ne_of_gt hden]
        ring
      have hqa : |AppRationals.toQ a - q| ≤ δ₁ * ε / (δ₁ + δ₂) := by
        rw [hdiff, abs_div, abs_mul, abs_of_pos hδ₁, abs_of_pos hden,
          div_le_div_iff_of_pos_right hden]
        exact mul_le_mul_of_nonneg_left hab (le_of_lt hδ₁)
      have hcq : |q - AppRationals.toQ c| ≤ δ₁ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) := by
        rw [abs_sub_comm]
        exact le_trans hc (min_le_left _ _)
      have hsum : δ₁ * ε / (δ₁ + δ₂) + δ₁ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) = δ₁ := by
        field_simp [ne_of_gt hden]
        ring
      calc |AppRationals.toQ a - AppRationals.toQ c|
          ≤ |AppRationals.toQ a - q| + |q - AppRationals.toQ c| := abs_sub_le _ _ _
        _ ≤ δ₁ * ε / (δ₁ + δ₂) + δ₁ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) := add_le_add hqa hcq
        _ = δ₁ := hsum
    · rw [ball_appRationals_iff]
      have hdiff : q - AppRationals.toQ b =
          δ₂ * (AppRationals.toQ a - AppRationals.toQ b) / (δ₁ + δ₂) := by
        dsimp [q]
        field_simp [ne_of_gt hden]
        ring
      have hqb : |q - AppRationals.toQ b| ≤ δ₂ * ε / (δ₁ + δ₂) := by
        rw [hdiff, abs_div, abs_mul, abs_of_pos hδ₂, abs_of_pos hden,
          div_le_div_iff_of_pos_right hden]
        exact mul_le_mul_of_nonneg_left hab (le_of_lt hδ₂)
      have hcq : |AppRationals.toQ c - q| ≤ δ₂ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) :=
        le_trans hc (min_le_right _ _)
      have hsum : δ₂ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) + δ₂ * ε / (δ₁ + δ₂) = δ₂ := by
        field_simp [ne_of_gt hden]
        ring
      calc |AppRationals.toQ c - AppRationals.toQ b|
          ≤ |AppRationals.toQ c - q| + |q - AppRationals.toQ b| := abs_sub_le _ _ _
        _ ≤ δ₂ * (δ₁ + δ₂ - ε) / (δ₁ + δ₂) + δ₂ * ε / (δ₁ + δ₂) := add_le_add hcq hqb
        _ = δ₂ := hsum

end AppRationalsMetric

/-! ### Section 5: Completion Reals `CReal AQ`, Embeddings, and `compress` -/

section CRealDefinitions

/-- Constructive real numbers `CReal AQ` defined as the metric completion `BallCompletion AQ`
over an approximate rationals type `AQ`. -/
abbrev CReal (AQ : Type u) [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
    [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] : Type u :=
  BallCompletion AQ

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- Canonical embedding of an approximate rational `a : AQ` into `CReal AQ`. -/
@[expose] def ofAQ (a : AQ) : CReal AQ :=
  BallCompletion.pure a

/-- Unfolding definition of `ofAQ`. -/
theorem ofAQ_def (a : AQ) : ofAQ a = BallCompletion.pure a := rfl

/-- Characterization of the ball relation on `ofAQ`. -/
@[simp]
theorem ball_ofAQ_iff {ε : ℚ} (hε : 0 < ε) (a b : AQ) :
    BallMetricSpace.ball ε (ofAQ a) (ofAQ b) ↔
      |AppRationals.toQ a - AppRationals.toQ b| ≤ ε :=
  BallCompletion.ball_pure_iff hε a b

/-- `ofAQ` is injective. -/
theorem ofAQ_injective : Function.Injective (ofAQ (AQ := AQ)) :=
  BallCompletion.pure_injective

private noncomputable def ofRatApprox (q : ℚ) (ε : ℚ) : AQ :=
  if hε : 0 < ε then Classical.choose (AppRationals.aq_dense (AQ := AQ) q ε hε) else (0 : AQ)

private theorem abs_toQ_ofRatApprox_sub_le (q : ℚ) {ε : ℚ} (hε : 0 < ε) :
    |AppRationals.toQ (ofRatApprox (AQ := AQ) q ε) - q| ≤ ε := by
  dsimp [ofRatApprox]
  split_ifs
  exact Classical.choose_spec (AppRationals.aq_dense (AQ := AQ) q ε hε)

/-- Raw Cauchy approximation representing a rational number `q : ℚ` in `AQ` via
`AppRationals.aq_dense`. -/
noncomputable def ofRatRaw (q : ℚ) : BallCompletionRaw AQ where
  approx := ofRatApprox q
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have ha₁ := abs_toQ_ofRatApprox_sub_le (AQ := AQ) q h₁
    have ha₂ := abs_toQ_ofRatApprox_sub_le (AQ := AQ) q h₂
    calc |AppRationals.toQ (ofRatApprox q ε₁) - AppRationals.toQ (ofRatApprox q ε₂)|
        ≤ |AppRationals.toQ (ofRatApprox q ε₁) - q| +
            |q - AppRationals.toQ (ofRatApprox q ε₂)| := abs_sub_le _ _ _
      _ = |AppRationals.toQ (ofRatApprox q ε₁) - q| +
            |AppRationals.toQ (ofRatApprox q ε₂) - q| := by rw [abs_sub_comm q]
      _ ≤ ε₁ + ε₂ := add_le_add ha₁ ha₂

/-- Canonical embedding of a rational number `q : ℚ` into `CReal AQ`. -/
@[expose] noncomputable def ofRat (q : ℚ) : CReal AQ :=
  BallCompletion.mk (ofRatRaw q)

/-- Unfolding definition of `ofRat`. -/
theorem ofRat_def (q : ℚ) : ofRat (AQ := AQ) q = BallCompletion.mk (ofRatRaw q) := rfl

/-- Embedding `AppRationals.toQ a` via `ofRat` agrees with `ofAQ a`. -/
@[simp]
theorem ofRat_toQ (a : AQ) : ofRat (AppRationals.toQ a) = ofAQ a := by
  rw [ofRat_def, ofAQ_def, BallCompletion.pure_def]
  refine BallCompletion.sound fun {ε₁ ε₂} h₁ _ ↦ ?_
  rw [ball_appRationals_iff, BallCompletionRaw.pure_approx]
  have h1 := abs_toQ_ofRatApprox_sub_le (AQ := AQ) (AppRationals.toQ a) h₁
  dsimp [ofRatRaw]
  linarith

/-- Base-2 integer logarithm `⌊log₂ ε⌋` used to choose dyadic compression exponents. -/
@[expose] def qdlog2 (ε : ℚ) : ℤ :=
  Int.log 2 ε

/-- Unfolding definition of `qdlog2`. -/
theorem qdlog2_def (ε : ℚ) : qdlog2 ε = Int.log 2 ε := rfl

/-- For every positive rational `ε > 0`, `2 ^ qdlog2 ε ≤ ε`. -/
theorem two_zpow_qdlog2_le {ε : ℚ} (hε : 0 < ε) : (2 : ℚ) ^ qdlog2 ε ≤ ε := by
  rw [qdlog2_def]
  simpa using Int.zpow_log_le_self (by norm_num : 1 < (2 : ℕ)) hε

private def compressRaw (a : AQ) : BallCompletionRaw AQ where
  approx ε := AppApprox.appApprox a (qdlog2 ε)
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have ha₁ : |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₁)) - AppRationals.toQ a| ≤ ε₁ :=
      le_trans (AppRationals.aq_compress a (qdlog2 ε₁)) (two_zpow_qdlog2_le h₁)
    have ha₂ : |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₂)) - AppRationals.toQ a| ≤ ε₂ :=
      le_trans (AppRationals.aq_compress a (qdlog2 ε₂)) (two_zpow_qdlog2_le h₂)
    calc |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₁)) -
            AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₂))|
        ≤ |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₁)) - AppRationals.toQ a| +
            |AppRationals.toQ a - AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₂))| :=
          abs_sub_le _ _ _
      _ = |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₁)) - AppRationals.toQ a| +
            |AppRationals.toQ (AppApprox.appApprox a (qdlog2 ε₂)) - AppRationals.toQ a| := by
          rw [abs_sub_comm (AppRationals.toQ a)]
      _ ≤ ε₁ + ε₂ := add_le_add ha₁ ha₂

private def compressPoint (a : AQ) : CReal AQ :=
  BallCompletion.mk (compressRaw a)

private theorem compressPoint_eq_ofAQ (a : AQ) : compressPoint a = ofAQ a := by
  rw [compressPoint, ofAQ_def, BallCompletion.pure_def]
  refine BallCompletion.sound fun {ε₁ ε₂} h₁ _ ↦ ?_
  rw [ball_appRationals_iff, BallCompletionRaw.pure_approx]
  have ha₁ : |AppRationals.toQ ((compressRaw a).approx ε₁) - AppRationals.toQ a| ≤ ε₁ :=
    le_trans (AppRationals.aq_compress a (qdlog2 ε₁)) (two_zpow_qdlog2_le h₁)
  linarith

private theorem uniformContinuousWith_compressPoint :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (compressPoint (AQ := AQ)) where
  μ_pos _ hε := hε
  modulus {ε x₁ x₂} hε h := by
    rw [compressPoint_eq_ofAQ, compressPoint_eq_ofAQ]
    exact (ball_ofAQ_iff hε x₁ x₂).mpr h

/-- Bit-length compression on `CReal AQ`, defined as the Kleisli lifting of
`a ↦ (ε ↦ appApprox a (qdlog2 ε))`. -/
noncomputable def compress (x : CReal AQ) : CReal AQ :=
  BallCompletion.bind compressPoint uniformContinuousWith_compressPoint x

/-- Compression preserves the value of every completion real: `compress x = x`. -/
theorem compress_eq (x : CReal AQ) : compress x = x := by
  rw [compress,
    BallCompletion.bind_congr uniformContinuousWith_compressPoint
      BallCompletion.uniformContinuousWith_pure compressPoint_eq_ofAQ x,
    BallCompletion.bind_pure_right]

end CRealDefinitions

/-! ### Section 5: Canonical Isomorphism `toReal : CReal AQ → ℝ` and Ring Structure -/

section RealIsomorphism

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private def approxSeqReal (f : BallCompletionRaw AQ) (n : ℕ) : ℝ :=
  (AppRationals.toQ (f.approx (1 / ((n : ℚ) + 1))) : ℝ)

private theorem isCauSeq_approxSeqReal (f : BallCompletionRaw AQ) :
    IsCauSeq abs (approxSeqReal f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1q : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  have h2q : (0 : ℚ) < 1 / ((N : ℚ) + 1) := by positivity
  have hc := f.cauchy h1q h2q
  rw [ball_appRationals_iff] at hc
  have hcr : |approxSeqReal f n - approxSeqReal f N| ≤
      ((1 / ((n : ℚ) + 1) + 1 / ((N : ℚ) + 1) : ℚ) : ℝ) := by
    dsimp [approxSeqReal]
    exact_mod_cast hc
  push_cast at hcr
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hle_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le hN_pos (by linarith)
  have hlt_ε : 2 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h2 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    linarith
  have hsum_eq : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
  linarith

private def cauSeqOfRaw (f : BallCompletionRaw AQ) : CauSeq ℝ abs :=
  ⟨approxSeqReal f, isCauSeq_approxSeqReal f⟩

private noncomputable def toRealRaw (f : BallCompletionRaw AQ) : ℝ :=
  (cauSeqOfRaw f).lim

private theorem abs_toRealRaw_sub_toQ_le (f : BallCompletionRaw AQ) {ε : ℚ} (hε : 0 < ε) :
    |toRealRaw f - (AppRationals.toQ (f.approx ε) : ℝ)| ≤ (ε : ℝ) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := (CauSeq.equiv_lim (cauSeqOfRaw f)) (δ / 2) hδ2
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
  let n : ℕ := max N₁ N₂
  have hn₁ : N₁ ≤ n := le_max_left _ _
  have hn₂ : N₂ ≤ n := le_max_right _ _
  have hlim : |approxSeqReal f n - toRealRaw f| < δ / 2 := hN₁ n hn₁
  have hnq : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  have hc := f.cauchy hnq hε
  rw [ball_appRationals_iff] at hc
  have hcr : |approxSeqReal f n - (AppRationals.toQ (f.approx ε) : ℝ)| ≤
      ((1 / ((n : ℚ) + 1) + ε : ℚ) : ℝ) := by
    dsimp [approxSeqReal]
    exact_mod_cast hc
  push_cast at hcr
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1n : 1 / ((n : ℝ) + 1) < δ / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 < (N₂ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₂
    have hN₂n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₂
    nlinarith
  calc |toRealRaw f - (AppRationals.toQ (f.approx ε) : ℝ)|
      ≤ |toRealRaw f - approxSeqReal f n| +
          |approxSeqReal f n - (AppRationals.toQ (f.approx ε) : ℝ)| := abs_sub_le _ _ _
    _ = |approxSeqReal f n - toRealRaw f| +
          |approxSeqReal f n - (AppRationals.toQ (f.approx ε) : ℝ)| := by rw [abs_sub_comm]
    _ ≤ (ε : ℝ) + δ := by linarith

private theorem toRealRaw_eq_of_equiv {f g : BallCompletionRaw AQ}
    (h : BallCompletionRaw.Equiv f g) : toRealRaw f = toRealRaw g := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < r / 4 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have hf := abs_toRealRaw_sub_toQ_le f hεq
  have hg := abs_toRealRaw_sub_toQ_le g hεq
  have hfg := h hεq hεq
  rw [ball_appRationals_iff] at hfg
  have hfgr : |(AppRationals.toQ (f.approx ε) : ℝ) - (AppRationals.toQ (g.approx ε) : ℝ)| ≤
      (ε : ℝ) + (ε : ℝ) := by
    exact_mod_cast hfg
  calc |toRealRaw f - toRealRaw g|
      ≤ |toRealRaw f - (AppRationals.toQ (f.approx ε) : ℝ)| +
          |(AppRationals.toQ (f.approx ε) : ℝ) - toRealRaw g| := abs_sub_le _ _ _
    _ ≤ |toRealRaw f - (AppRationals.toQ (f.approx ε) : ℝ)| +
          (|(AppRationals.toQ (f.approx ε) : ℝ) - (AppRationals.toQ (g.approx ε) : ℝ)| +
            |(AppRationals.toQ (g.approx ε) : ℝ) - toRealRaw g|) := by
          gcongr
          exact abs_sub_le _ _ _
    _ = |toRealRaw f - (AppRationals.toQ (f.approx ε) : ℝ)| +
          |(AppRationals.toQ (f.approx ε) : ℝ) - (AppRationals.toQ (g.approx ε) : ℝ)| +
          |toRealRaw g - (AppRationals.toQ (g.approx ε) : ℝ)| := by
          rw [abs_sub_comm (AppRationals.toQ (g.approx ε) : ℝ) (toRealRaw g), add_assoc]
    _ ≤ (ε : ℝ) + ((ε : ℝ) + (ε : ℝ)) + (ε : ℝ) := add_le_add (add_le_add hf hfgr) hg
    _ ≤ 0 + r := by linarith

/-- Canonical map `toReal : CReal AQ → ℝ` sending a completion real to its real limit. -/
noncomputable def toReal : CReal AQ → ℝ :=
  Quotient.lift toRealRaw fun _ _ h ↦ toRealRaw_eq_of_equiv h

/-- For every representative `f` of `x : CReal AQ` and every `ε > 0`,
`|toReal x - toQ (f.approx ε)| ≤ ε`. -/
theorem abs_toReal_sub_toQ_le {x : CReal AQ} {f : BallCompletionRaw AQ}
    (hf : Quotient.mk _ f = x) {ε : ℚ} (hε : 0 < ε) :
    |toReal x - (AppRationals.toQ (f.approx ε) : ℝ)| ≤ (ε : ℝ) := by
  subst hf
  exact abs_toRealRaw_sub_toQ_le f hε

/-- `toReal (ofAQ a)` equals `(AppRationals.toQ a : ℝ)`. -/
@[simp]
theorem toReal_ofAQ (a : AQ) : toReal (ofAQ a) = (AppRationals.toQ a : ℝ) := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn hr
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have h := abs_toReal_sub_toQ_le (x := ofAQ a) (f := BallCompletionRaw.pure a) rfl hεq
  simp only [BallCompletionRaw.pure_approx] at h
  linarith

/-- `toReal (ofRat q)` equals `(q : ℝ)`. -/
@[simp]
theorem toReal_ofRat (q : ℚ) : toReal (ofRat (AQ := AQ) q) = (q : ℝ) := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have h1 := abs_toReal_sub_toQ_le (x := ofRat (AQ := AQ) q) (f := ofRatRaw (AQ := AQ) q) rfl hεq
  have h2q := abs_toQ_ofRatApprox_sub_le (AQ := AQ) q hεq
  have h2 : |(AppRationals.toQ ((ofRatRaw (AQ := AQ) q).approx ε) : ℝ) - (q : ℝ)| ≤ (ε : ℝ) := by
    dsimp [ofRatRaw]
    exact_mod_cast h2q
  have htri : |toReal (ofRat (AQ := AQ) q) - (q : ℝ)| ≤
      |toReal (ofRat (AQ := AQ) q) -
          (AppRationals.toQ ((ofRatRaw (AQ := AQ) q).approx ε) : ℝ)| +
        |(AppRationals.toQ ((ofRatRaw (AQ := AQ) q).approx ε) : ℝ) - (q : ℝ)| := abs_sub_le _ _ _
  linarith

/-- `toReal : CReal AQ → ℝ` is injective. -/
theorem toReal_injective : Function.Injective (toReal (AQ := AQ)) := by
  intro x y hxy
  induction x using BallCompletion.ind with
  | mk_case f =>
    induction y using BallCompletion.ind with
    | mk_case g =>
      refine BallCompletion.sound fun {ε₁ ε₂} h₁ h₂ ↦ ?_
      rw [ball_appRationals_iff]
      have hf := abs_toReal_sub_toQ_le (x := BallCompletion.mk f) (f := f) rfl h₁
      have hg := abs_toReal_sub_toQ_le (x := BallCompletion.mk g) (f := g) rfl h₂
      have hdiff : |(AppRationals.toQ (f.approx ε₁) : ℝ) - (AppRationals.toQ (g.approx ε₂) : ℝ)| ≤
          (ε₁ : ℝ) + (ε₂ : ℝ) := by
        calc |(AppRationals.toQ (f.approx ε₁) : ℝ) - (AppRationals.toQ (g.approx ε₂) : ℝ)|
            ≤ |(AppRationals.toQ (f.approx ε₁) : ℝ) - toReal (BallCompletion.mk f)| +
                |toReal (BallCompletion.mk f) - (AppRationals.toQ (g.approx ε₂) : ℝ)| :=
              abs_sub_le _ _ _
          _ = |toReal (BallCompletion.mk f) - (AppRationals.toQ (f.approx ε₁) : ℝ)| +
                |toReal (BallCompletion.mk g) - (AppRationals.toQ (g.approx ε₂) : ℝ)| := by
              rw [abs_sub_comm, hxy]
          _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add hf hg
      exact_mod_cast hdiff

private noncomputable def fromRealApprox (r : ℝ) (ε : ℚ) : AQ :=
  if hε : 0 < ε then
    let q : ℚ := Classical.choose (exists_rat_btwn
      (show r - (ε : ℝ) / 2 < r + (ε : ℝ) / 2 by
        have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        linarith))
    Classical.choose (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))
  else (0 : AQ)

private theorem abs_toQ_fromRealApprox_sub_le (r : ℝ) {ε : ℚ} (hε : 0 < ε) :
    |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε) : ℝ) - r| ≤ (ε : ℝ) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  dsimp [fromRealApprox]
  split_ifs
  set hbtwn := exists_rat_btwn (show r - (ε : ℝ) / 2 < r + (ε : ℝ) / 2 by linarith)
  set q : ℚ := Classical.choose hbtwn
  have hq : r - (ε : ℝ) / 2 < (q : ℝ) ∧ (q : ℝ) < r + (ε : ℝ) / 2 := Classical.choose_spec hbtwn
  have haq : |AppRationals.toQ
      (Classical.choose (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))) - q| ≤
      ε / 2 :=
    Classical.choose_spec (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))
  have haqr : |(AppRationals.toQ
      (Classical.choose (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))) : ℝ) -
      (q : ℝ)| ≤ (ε : ℝ) / 2 := by
    exact_mod_cast haq
  have hqr : |(q : ℝ) - r| ≤ (ε : ℝ) / 2 := by
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2]
  calc |(AppRationals.toQ
          (Classical.choose (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))) : ℝ) -
          r|
      ≤ |(AppRationals.toQ
            (Classical.choose (AppRationals.aq_dense (AQ := AQ) q (ε / 2) (half_pos hε))) : ℝ) -
            (q : ℝ)| +
          |(q : ℝ) - r| := abs_sub_le _ _ _
    _ ≤ (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_le_add haqr hqr
    _ = (ε : ℝ) := add_halves _

private noncomputable def fromRealRaw (r : ℝ) : BallCompletionRaw AQ where
  approx := fromRealApprox r
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have ha₁ := abs_toQ_fromRealApprox_sub_le (AQ := AQ) r h₁
    have ha₂ := abs_toQ_fromRealApprox_sub_le (AQ := AQ) r h₂
    have hdiff : |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₁) : ℝ) -
        (AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₂) : ℝ)| ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
      calc |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₁) : ℝ) -
              (AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₂) : ℝ)|
          ≤ |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₁) : ℝ) - r| +
              |r - (AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₂) : ℝ)| := abs_sub_le _ _ _
        _ = |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₁) : ℝ) - r| +
              |(AppRationals.toQ (fromRealApprox (AQ := AQ) r ε₂) : ℝ) - r| := by
            rw [abs_sub_comm r]
        _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add ha₁ ha₂
    exact_mod_cast hdiff

/-- `toReal : CReal AQ → ℝ` is surjective. -/
theorem toReal_surjective : Function.Surjective (toReal (AQ := AQ)) := by
  intro r
  refine ⟨BallCompletion.mk (fromRealRaw (AQ := AQ) r), ?_⟩
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have h1 := abs_toReal_sub_toQ_le (x := BallCompletion.mk (fromRealRaw (AQ := AQ) r))
    (f := fromRealRaw (AQ := AQ) r) rfl hεq
  have h2 := abs_toQ_fromRealApprox_sub_le (AQ := AQ) r hεq
  calc |toReal (BallCompletion.mk (fromRealRaw (AQ := AQ) r)) - r|
      ≤ |toReal (BallCompletion.mk (fromRealRaw (AQ := AQ) r)) -
          (AppRationals.toQ ((fromRealRaw (AQ := AQ) r).approx ε) : ℝ)| +
        |(AppRationals.toQ ((fromRealRaw (AQ := AQ) r).approx ε) : ℝ) - r| :=
        abs_sub_le _ _ _
    _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add h1 h2
    _ ≤ 0 + δ := by linarith [hεlt]

/-- Bijection between `CReal AQ` and `ℝ`. -/
@[expose] noncomputable def toRealEquiv : CReal AQ ≃ ℝ :=
  Equiv.ofBijective toReal ⟨toReal_injective, toReal_surjective⟩

theorem toRealEquiv_apply (x : CReal AQ) : toRealEquiv x = toReal x := rfl

/-- Real limit identification when a raw representative approximates `y : ℝ` within `ε`. -/
theorem toReal_mk_eq_of_approx_le (f : BallCompletionRaw AQ) (y : ℝ)
    (h : ∀ {ε : ℚ}, 0 < ε → |(AppRationals.toQ (f.approx ε) : ℝ) - y| ≤ (ε : ℝ)) :
    toReal (BallCompletion.mk f) = y := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have h1 := abs_toReal_sub_toQ_le (x := BallCompletion.mk f) (f := f) rfl hεq
  have h2 := h hεq
  calc |toReal (BallCompletion.mk f) - y|
      ≤ |toReal (BallCompletion.mk f) - (AppRationals.toQ (f.approx ε) : ℝ)| +
          |(AppRationals.toQ (f.approx ε) : ℝ) - y| := abs_sub_le _ _ _
    _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add h1 h2
    _ ≤ 0 + δ := by linarith [hεlt]

/-- Two completion reals within rational ball radius `ε` satisfy `|toReal x - toReal y| ≤ ε`. -/
theorem abs_toReal_sub_le_of_ball {x y : CReal AQ} {ε : ℚ} (hε : 0 < ε)
    (hb : BallMetricSpace.ball ε x y) : |toReal x - toReal y| ≤ (ε : ℝ) := by
  rw [← BallCompletion.mk_out x, ← BallCompletion.mk_out y, BallCompletion.ball_mk_iff hε] at hb
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨θ, hθpos, hθlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by linarith)
  have hθq : (0 : ℚ) < θ := by exact_mod_cast hθpos
  have hbq := hb hθq hθq
  rw [ball_appRationals_iff] at hbq
  have hbr : |(AppRationals.toQ ((BallCompletion.out x).approx θ) : ℝ) -
      (AppRationals.toQ ((BallCompletion.out y).approx θ) : ℝ)| ≤
      (ε : ℝ) + (θ : ℝ) + (θ : ℝ) := by exact_mod_cast hbq
  have h1 := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) hθq
  have h2 := abs_toReal_sub_toQ_le (BallCompletion.mk_out y) hθq
  rw [abs_sub_comm] at h2
  calc |toReal x - toReal y|
      ≤ |toReal x - (AppRationals.toQ ((BallCompletion.out x).approx θ) : ℝ)| +
          |(AppRationals.toQ ((BallCompletion.out x).approx θ) : ℝ) - toReal y| :=
        abs_sub_le _ _ _
    _ ≤ (θ : ℝ) + (|(AppRationals.toQ ((BallCompletion.out x).approx θ) : ℝ) -
            (AppRationals.toQ ((BallCompletion.out y).approx θ) : ℝ)| +
          |(AppRationals.toQ ((BallCompletion.out y).approx θ) : ℝ) - toReal y|) := by
        gcongr
        exact abs_sub_le _ _ _
    _ ≤ (θ : ℝ) + ((ε : ℝ) + (θ : ℝ) + (θ : ℝ) + (θ : ℝ)) := by linarith [hbr, h2]
    _ ≤ (ε : ℝ) + δ := by linarith

/-- Two completion reals satisfying `|toReal x - toReal y| ≤ ε` lie in rational ball `ε`. -/
theorem ball_of_abs_toReal_sub_le {x y : CReal AQ} {ε : ℚ} (hε : 0 < ε)
    (h : |toReal x - toReal y| ≤ (ε : ℝ)) : BallMetricSpace.ball ε x y := by
  rw [← BallCompletion.mk_out x, ← BallCompletion.mk_out y, BallCompletion.ball_mk_iff hε]
  intro δ₁ δ₂ h₁ h₂
  rw [ball_appRationals_iff]
  have h1 := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) h₁
  have h2 := abs_toReal_sub_toQ_le (BallCompletion.mk_out y) h₂
  have htri : |(AppRationals.toQ ((BallCompletion.out x).approx δ₁) : ℝ) -
      (AppRationals.toQ ((BallCompletion.out y).approx δ₂) : ℝ)| ≤
      (ε : ℝ) + (δ₁ : ℝ) + (δ₂ : ℝ) := by
    calc |(AppRationals.toQ ((BallCompletion.out x).approx δ₁) : ℝ) -
            (AppRationals.toQ ((BallCompletion.out y).approx δ₂) : ℝ)|
        ≤ |(AppRationals.toQ ((BallCompletion.out x).approx δ₁) : ℝ) - toReal x| +
            |toReal x - (AppRationals.toQ ((BallCompletion.out y).approx δ₂) : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ (δ₁ : ℝ) + (|toReal x - toReal y| +
            |toReal y - (AppRationals.toQ ((BallCompletion.out y).approx δ₂) : ℝ)|) := by
          rw [abs_sub_comm (AppRationals.toQ ((BallCompletion.out x).approx δ₁) : ℝ)]
          gcongr
          exact abs_sub_le _ _ _
      _ ≤ (δ₁ : ℝ) + ((ε : ℝ) + (δ₂ : ℝ)) := by linarith
      _ = (ε : ℝ) + (δ₁ : ℝ) + (δ₂ : ℝ) := by ring
  exact_mod_cast htri

/-- Real realization of a Kleisli extension `BallCompletion.bind g hg x`: if `g_real : ℝ → ℝ` is
continuous at `toReal x` and `toReal (g a) = g_real (toQ a)` for all `a : AQ`, then
`toReal (BallCompletion.bind g hg x) = g_real (toReal x)`. -/
theorem toReal_bind_of_continuousAt {μ : ℚ → ℚ} {g : AQ → CReal AQ}
    (hg : UniformContinuousWith μ g) (g_real : ℝ → ℝ) (x : CReal AQ)
    (hg_cont : ContinuousAt g_real (toReal x))
    (hg_pure : ∀ a : AQ, toReal (g a) = g_real (AppRationals.toQ a)) :
    toReal (BallCompletion.bind g hg x) = g_real (toReal x) := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hg_cont (δ / 2) (half_pos hδ)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have hμ : 0 < μ (ε / 2) := hg.μ_pos (ε / 2) (half_pos hεq)
  have hmin : (0 : ℝ) < min ((μ (ε / 2) : ℚ) : ℝ) η := lt_min (by exact_mod_cast hμ) hη
  obtain ⟨θ, hθpos, hθlt⟩ := exists_rat_btwn hmin
  have hθq : (0 : ℚ) < θ := by exact_mod_cast hθpos
  set a : AQ := (BallCompletion.out x).approx θ
  have hxa : |toReal x - (AppRationals.toQ a : ℝ)| ≤ (θ : ℝ) :=
    abs_toReal_sub_toQ_le (BallCompletion.mk_out x) hθq
  have hxa_le : |toReal x - toReal (ofAQ a)| ≤ ((μ (ε / 2) : ℚ) : ℝ) := by
    rw [toReal_ofAQ]
    exact le_trans hxa (le_of_lt (lt_of_lt_of_le hθlt (min_le_left _ _)))
  have hbind_ball : BallMetricSpace.ball ε (BallCompletion.bind g hg x) (g a) := by
    have hball := (BallCompletion.uniformContinuousWith_bind hg).modulus hεq
      (ball_of_abs_toReal_sub_le hμ hxa_le)
    rwa [ofAQ_def, BallCompletion.bind_pure] at hball
  have h1 : |toReal (BallCompletion.bind g hg x) - g_real (AppRationals.toQ a)| ≤ (ε : ℝ) := by
    rw [← hg_pure a]
    exact abs_toReal_sub_le_of_ball hεq hbind_ball
  have h2 : |g_real (AppRationals.toQ a) - g_real (toReal x)| < δ / 2 := by
    have hdist : dist (AppRationals.toQ a : ℝ) (toReal x) < η := by
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt hxa (lt_of_lt_of_le hθlt (min_le_right _ _))
    simpa [Real.dist_eq] using hcont hdist
  have htri : |toReal (BallCompletion.bind g hg x) - g_real (toReal x)| ≤
      |toReal (BallCompletion.bind g hg x) - g_real (AppRationals.toQ a)| +
        |g_real (AppRationals.toQ a) - g_real (toReal x)| := abs_sub_le _ _ _
  linarith

/-- Real realization of a functorial map `BallCompletion.map f hf x`. -/
theorem toReal_map_of_continuousAt {μ : ℚ → ℚ} {f : AQ → AQ}
    (hf : UniformContinuousWith μ f) (f_real : ℝ → ℝ) (x : CReal AQ)
    (hf_cont : ContinuousAt f_real (toReal x))
    (hf_pure : ∀ a : AQ, (AppRationals.toQ (f a) : ℝ) = f_real (AppRationals.toQ a)) :
    toReal (BallCompletion.map f hf x) = f_real (toReal x) := by
  rw [BallCompletion.map_def]
  exact toReal_bind_of_continuousAt (BallCompletion.uniformContinuousWith_pure.comp hf)
    f_real x hf_cont fun a ↦ by simpa [Function.comp_apply, ← ofAQ_def] using hf_pure a

/-- Real realization of a binary lifting `BallCompletion.map₂ f hf x y`. -/
theorem toReal_map₂_of_continuousAt {μ₁ μ₂ : ℚ → ℚ} {f : AQ → AQ → AQ}
    (hf : UniformContinuousWith₂ μ₁ μ₂ f) (f_real : ℝ → ℝ → ℝ) (x y : CReal AQ)
    (hf_cont_left : ContinuousAt (fun r : ℝ ↦ f_real r (toReal y)) (toReal x))
    (hf_cont_right : ∀ a : AQ, ContinuousAt (f_real (AppRationals.toQ a)) (toReal y))
    (hf_pure : ∀ a b : AQ,
      (AppRationals.toQ (f a b) : ℝ) = f_real (AppRationals.toQ a) (AppRationals.toQ b)) :
    toReal (BallCompletion.map₂ f hf x y) = f_real (toReal x) (toReal y) := by
  rw [BallCompletion.map₂_def]
  exact toReal_bind_of_continuousAt (BallCompletion.uniformContinuousWith_map_left hf y)
    (fun r ↦ f_real r (toReal y)) x hf_cont_left fun a ↦
      toReal_map_of_continuousAt (hf.right a) (f_real (AppRationals.toQ a)) y
        (hf_cont_right a) (hf_pure a)

/-- Rational negation on `AQ` is uniformly continuous with modulus `id`. -/
theorem uniformContinuousWith_negAQ :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (fun a : AQ ↦ -a) where
  μ_pos _ hε := hε
  modulus {_ a₁ a₂} _ h := by
    rw [ball_appRationals_iff] at h ⊢
    rw [map_neg, map_neg, neg_sub_neg, abs_sub_comm]
    exact h

/-- Rational addition on `AQ` is binary uniformly continuous with moduli `ε / 2` and `ε / 2`. -/
theorem uniformContinuousWith₂_addAQ :
    UniformContinuousWith₂ (fun ε : ℚ ↦ ε / 2) (fun ε : ℚ ↦ ε / 2)
      (fun a b : AQ ↦ a + b) where
  μ₁_pos _ hε := half_pos hε
  μ₂_pos _ hε := half_pos hε
  modulus {ε a₁ a₂ b₁ b₂} _hε ha hb := by
    rw [ball_appRationals_iff] at ha hb ⊢
    simp only [map_add]
    calc |(AppRationals.toQ a₁ + AppRationals.toQ b₁) -
            (AppRationals.toQ a₂ + AppRationals.toQ b₂)|
        = |(AppRationals.toQ a₁ - AppRationals.toQ a₂) +
            (AppRationals.toQ b₁ - AppRationals.toQ b₂)| := by ring_nf
      _ ≤ |AppRationals.toQ a₁ - AppRationals.toQ a₂| +
            |AppRationals.toQ b₁ - AppRationals.toQ b₂| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add ha hb
      _ = ε := add_halves ε

/-- Left multiplication by `a : AQ` is uniformly continuous on `AQ`. -/
theorem uniformContinuousWith_mulLeftAQ (a : AQ) :
    UniformContinuousWith (fun ε : ℚ ↦ ε / (|AppRationals.toQ a| + 1))
      (fun b : AQ ↦ a * b) where
  μ_pos _ hε := div_pos hε (by positivity)
  modulus {ε b₁ b₂} _hε hb := by
    rw [ball_appRationals_iff] at hb ⊢
    have hden : (0 : ℚ) < |AppRationals.toQ a| + 1 := by positivity
    have hmul : |AppRationals.toQ a| * |AppRationals.toQ b₁ - AppRationals.toQ b₂| ≤
        (|AppRationals.toQ a| + 1) * (ε / (|AppRationals.toQ a| + 1)) :=
      mul_le_mul (by linarith) hb (abs_nonneg _) (le_of_lt hden)
    calc |AppRationals.toQ (a * b₁) - AppRationals.toQ (a * b₂)|
        = |AppRationals.toQ a| * |AppRationals.toQ b₁ - AppRationals.toQ b₂| := by
            rw [map_mul, map_mul, ← mul_sub, abs_mul]
      _ ≤ (|AppRationals.toQ a| + 1) * (ε / (|AppRationals.toQ a| + 1)) := hmul
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)

/-- Multiplication of `y : CReal AQ` on the left by `a : AQ` via `BallCompletion.map`. -/
noncomputable def mulRightByAQ (a : AQ) (y : CReal AQ) : CReal AQ :=
  BallCompletion.map (fun b : AQ ↦ a * b) (uniformContinuousWith_mulLeftAQ a) y

/-- Real realization of `mulRightByAQ a y`. -/
theorem toReal_mulRightByAQ (a : AQ) (y : CReal AQ) :
    toReal (mulRightByAQ a y) = (AppRationals.toQ a : ℝ) * toReal y :=
  toReal_map_of_continuousAt (uniformContinuousWith_mulLeftAQ a)
    (fun r ↦ (AppRationals.toQ a : ℝ) * r) y
    (continuousAt_const.mul continuousAt_id)
    fun b ↦ by simp only [map_mul]; push_cast; rfl

/-- Explicit rational modulus for multiplying `y : CReal AQ` by a varying rational `a : AQ`. -/
noncomputable def mulLeftModulus (y : CReal AQ) (ε : ℚ) : ℚ :=
  ε / (|AppRationals.toQ ((BallCompletion.out y).approx 1)| + 1)

/-- `a ↦ mulRightByAQ a y` is uniformly continuous with modulus `mulLeftModulus y`. -/
theorem uniformContinuousWith_mulRightByAQ (y : CReal AQ) :
    UniformContinuousWith (mulLeftModulus y) (fun a : AQ ↦ mulRightByAQ a y) where
  μ_pos _ hε := div_pos hε (by positivity)
  modulus {ε a₁ a₂} hε ha := by
    rw [ball_appRationals_iff] at ha
    set M : ℚ := |AppRationals.toQ ((BallCompletion.out y).approx 1)| + 1
    have hM : 0 < M := by positivity
    have hy1 := abs_toReal_sub_toQ_le (BallCompletion.mk_out y) (by norm_num : (0 : ℚ) < 1)
    have hy_le : |toReal y| ≤ (M : ℝ) := by
      have htri : |toReal y| ≤
          |toReal y - (AppRationals.toQ ((BallCompletion.out y).approx 1) : ℝ)| +
            |(AppRationals.toQ ((BallCompletion.out y).approx 1) : ℝ)| := by
        calc |toReal y| = |(toReal y - (AppRationals.toQ ((BallCompletion.out y).approx 1) : ℝ)) +
              (AppRationals.toQ ((BallCompletion.out y).approx 1) : ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hMr : (M : ℝ) = |(AppRationals.toQ ((BallCompletion.out y).approx 1) : ℝ)| + 1 := by
        dsimp [M]; push_cast; rfl
      have h1r : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
      linarith
    have har : |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| ≤ (ε : ℝ) / (M : ℝ) := by
      exact_mod_cast ha
    refine ball_of_abs_toReal_sub_le hε ?_
    rw [toReal_mulRightByAQ, toReal_mulRightByAQ, ← sub_mul, abs_mul]
    calc |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| * |toReal y|
        ≤ ((ε : ℝ) / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul har hy_le (abs_nonneg _) (by positivity)
      _ = (ε : ℝ) := div_mul_cancel₀ _ (ne_of_gt (by exact_mod_cast hM))

/-- Zero element `ofAQ 0` of `CReal AQ`. -/
scoped instance : Zero (CReal AQ) where
  zero := ofAQ 0

/-- Multiplicative unit `ofAQ 1` of `CReal AQ`. -/
scoped instance : One (CReal AQ) where
  one := ofAQ 1

/-- Natural-number cast into `CReal AQ`. -/
scoped instance : NatCast (CReal AQ) where
  natCast n := ofAQ ((n : ℕ) : AQ)

/-- Integer cast into `CReal AQ`. -/
scoped instance : IntCast (CReal AQ) where
  intCast z := ofAQ ((z : ℤ) : AQ)

/-- Constructive negation on `CReal AQ` via `BallCompletion.map`. -/
noncomputable scoped instance : Neg (CReal AQ) where
  neg := BallCompletion.map (fun a : AQ ↦ -a) uniformContinuousWith_negAQ

/-- Constructive addition on `CReal AQ` via `BallCompletion.map₂`. -/
noncomputable scoped instance : Add (CReal AQ) where
  add := BallCompletion.map₂ (fun a b : AQ ↦ a + b) uniformContinuousWith₂_addAQ

/-- Constructive subtraction `x + (-y)` on `CReal AQ`. -/
noncomputable scoped instance : Sub (CReal AQ) where
  sub x y := x + (-y)

/-- Constructive multiplication on `CReal AQ` via `BallCompletion.bind`. -/
noncomputable scoped instance : Mul (CReal AQ) where
  mul x y := BallCompletion.bind (fun a : AQ ↦ mulRightByAQ a y)
    (uniformContinuousWith_mulRightByAQ y) x

/-- Natural scalar multiplication on `CReal AQ` via `nsmulRec`. -/
noncomputable scoped instance : SMul ℕ (CReal AQ) where
  smul := nsmulRec

/-- Integer scalar multiplication on `CReal AQ` via `zsmulRec`. -/
noncomputable scoped instance : SMul ℤ (CReal AQ) where
  smul := zsmulRec

/-- Natural power on `CReal AQ` via `npowRec`. -/
noncomputable scoped instance : Pow (CReal AQ) ℕ where
  pow x n := npowRec n x

/-- `toReal` maps `0 : CReal AQ` to `0 : ℝ`. -/
@[simp]
theorem toReal_zero : toReal (0 : CReal AQ) = 0 := by
  change toReal (ofAQ 0) = 0
  simp

/-- `toReal` maps `1 : CReal AQ` to `1 : ℝ`. -/
@[simp]
theorem toReal_one : toReal (1 : CReal AQ) = 1 := by
  change toReal (ofAQ 1) = 1
  simp

/-- `toReal` maps `(n : CReal AQ)` to `(n : ℝ)`. -/
@[simp]
theorem toReal_natCast (n : ℕ) : toReal (n : CReal AQ) = (n : ℝ) := by
  change toReal (ofAQ ((n : ℕ) : AQ)) = (n : ℝ)
  simp

/-- `toReal` maps `(z : CReal AQ)` to `(z : ℝ)`. -/
@[simp]
theorem toReal_intCast (z : ℤ) : toReal (z : CReal AQ) = (z : ℝ) := by
  change toReal (ofAQ ((z : ℤ) : AQ)) = (z : ℝ)
  simp

/-- `toReal` preserves negation. -/
@[simp]
theorem toReal_neg (x : CReal AQ) : toReal (-x) = -toReal x := by
  change toReal (BallCompletion.map (fun a : AQ ↦ -a) uniformContinuousWith_negAQ x) = -toReal x
  exact toReal_map_of_continuousAt uniformContinuousWith_negAQ Neg.neg x
    continuousAt_id.neg fun a ↦ by simp only [map_neg]; push_cast; rfl

/-- `toReal` preserves addition. -/
@[simp]
theorem toReal_add (x y : CReal AQ) : toReal (x + y) = toReal x + toReal y := by
  change toReal (BallCompletion.map₂ (fun a b : AQ ↦ a + b) uniformContinuousWith₂_addAQ x y) =
    toReal x + toReal y
  exact toReal_map₂_of_continuousAt uniformContinuousWith₂_addAQ HAdd.hAdd x y
    (continuousAt_id.add continuousAt_const)
    (fun a ↦ continuousAt_const.add continuousAt_id)
    fun a b ↦ by simp only [map_add]; push_cast; rfl

/-- `toReal` preserves subtraction. -/
@[simp]
theorem toReal_sub (x y : CReal AQ) : toReal (x - y) = toReal x - toReal y := by
  change toReal (x + -y) = toReal x - toReal y
  rw [toReal_add, toReal_neg, sub_eq_add_neg]

/-- `toReal` preserves multiplication. -/
@[simp]
theorem toReal_mul (x y : CReal AQ) : toReal (x * y) = toReal x * toReal y := by
  change toReal (BallCompletion.bind (fun a : AQ ↦ mulRightByAQ a y)
    (uniformContinuousWith_mulRightByAQ y) x) = toReal x * toReal y
  exact toReal_bind_of_continuousAt (uniformContinuousWith_mulRightByAQ y)
    (fun r ↦ r * toReal y) x (continuousAt_id.mul continuousAt_const)
    fun a ↦ toReal_mulRightByAQ a y

/-- `toReal` preserves scalar multiplication by `ℕ`. -/
theorem toReal_nsmul_rec (n : ℕ) (x : CReal AQ) : toReal (n • x) = n • toReal x := by
  change toReal (nsmulRec n x) = n • toReal x
  induction n with
  | zero => simp [nsmulRec]
  | succ k ih =>
    rw [nsmulRec, toReal_add, ih, add_nsmul, one_nsmul]

/-- `toReal` preserves scalar multiplication by `ℤ`. -/
theorem toReal_zsmul_rec (z : ℤ) (x : CReal AQ) : toReal (z • x) = z • toReal x := by
  change toReal (zsmulRec (fun n y ↦ n • y) z x) = z • toReal x
  cases z with
  | ofNat n =>
    simp [zsmulRec, toReal_nsmul_rec]
  | negSucc n =>
    simp only [zsmulRec, toReal_neg, toReal_nsmul_rec, negSucc_zsmul]

/-- `toReal` preserves natural powers. -/
theorem toReal_npow_rec (x : CReal AQ) (n : ℕ) : toReal (x ^ n) = toReal x ^ n := by
  change toReal (npowRec n x) = toReal x ^ n
  induction n with
  | zero => simp [npowRec]
  | succ k ih =>
    rw [npowRec, toReal_mul, ih, pow_succ]

/-- `CReal AQ` forms a commutative ring isomorphic to `ℝ`. -/
noncomputable scoped instance : CommRing (CReal AQ) :=
  toReal_injective.commRing toReal
    toReal_zero toReal_one toReal_add toReal_mul toReal_neg toReal_sub
    toReal_nsmul_rec toReal_zsmul_rec toReal_npow_rec
    toReal_natCast toReal_intCast

/-- `ofAQ` preserves `0`. -/
@[simp]
theorem ofAQ_zero : ofAQ (0 : AQ) = 0 := rfl

/-- `ofAQ` preserves `1`. -/
@[simp]
theorem ofAQ_one : ofAQ (1 : AQ) = 1 := rfl

/-- `ofAQ` preserves negation. -/
@[simp]
theorem ofAQ_neg (a : AQ) : ofAQ (-a) = -ofAQ a := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofAQ` preserves addition. -/
@[simp]
theorem ofAQ_add (a b : AQ) : ofAQ (a + b) = ofAQ a + ofAQ b := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofAQ` preserves subtraction. -/
@[simp]
theorem ofAQ_sub (a b : AQ) : ofAQ (a - b) = ofAQ a - ofAQ b := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofAQ` preserves multiplication. -/
@[simp]
theorem ofAQ_mul (a b : AQ) : ofAQ (a * b) = ofAQ a * ofAQ b := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves `0`. -/
@[simp]
theorem ofRat_zero : ofRat (AQ := AQ) 0 = 0 := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves `1`. -/
@[simp]
theorem ofRat_one : ofRat (AQ := AQ) 1 = 1 := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves negation. -/
@[simp]
theorem ofRat_neg (q : ℚ) : ofRat (AQ := AQ) (-q) = -ofRat q := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves addition. -/
@[simp]
theorem ofRat_add (p q : ℚ) : ofRat (AQ := AQ) (p + q) = ofRat p + ofRat q := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves subtraction. -/
@[simp]
theorem ofRat_sub (p q : ℚ) : ofRat (AQ := AQ) (p - q) = ofRat p - ofRat q := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- `ofRat` preserves multiplication. -/
@[simp]
theorem ofRat_mul (p q : ℚ) : ofRat (AQ := AQ) (p * q) = ofRat p * ofRat q := by
  refine toReal_injective (AQ := AQ) ?_
  simp

/-- Canonical ring isomorphism `CReal AQ ≃+* ℝ` induced by `toReal`. -/
@[expose] noncomputable def toRealRingEquiv : CReal AQ ≃+* ℝ where
  toEquiv := toRealEquiv
  map_mul' x y := toReal_mul x y
  map_add' x y := toReal_add x y

/-- Evaluation of `toRealRingEquiv` agrees with `toReal`. -/
@[simp]
theorem toRealRingEquiv_apply (x : CReal AQ) : toRealRingEquiv x = toReal x := rfl

/-- Applying `toReal` after `toRealRingEquiv.symm` yields the identity on `ℝ`. -/
@[simp]
theorem toReal_toRealRingEquiv_symm (r : ℝ) :
    toReal ((toRealRingEquiv (AQ := AQ)).symm r) = r :=
  (toRealEquiv_apply ((toRealRingEquiv (AQ := AQ)).symm r)).symm.trans
    (toRealEquiv.apply_symm_apply r)

end RealIsomorphism

/-! ### Section 5.1: Order, Apartness, Equivalence of `<ₚ` and `<ₜ`, and Reciprocal -/

section OrderAndReciprocal

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- Non-negativity on `CReal AQ`: `NonNeg x` holds iff `-ε ≤ toQ (f.approx ε)` for every
representative `f` of `x` and every positive rational `ε > 0`. -/
def NonNeg (x : CReal AQ) : Prop :=
  ∀ (f : BallCompletionRaw AQ), Quotient.mk _ f = x →
    ∀ ε : ℚ, 0 < ε → -ε ≤ AppRationals.toQ (f.approx ε)

/-- `NonNeg x` is equivalent to `0 ≤ toReal x`. -/
theorem nonNeg_iff_zero_le_toReal (x : CReal AQ) : NonNeg x ↔ 0 ≤ toReal x := by
  constructor
  · intro hx
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
    have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
    have h1 := hx (BallCompletion.out x) (BallCompletion.mk_out x) ε hεq
    have h1r : -(ε : ℝ) ≤ (AppRationals.toQ ((BallCompletion.out x).approx ε) : ℝ) := by
      exact_mod_cast h1
    have h2 := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) hεq
    rw [abs_le] at h2
    linarith [h2.2]
  · intro hx f hf ε hε
    have h := abs_toReal_sub_toQ_le hf hε
    rw [abs_le] at h
    have hr : -(ε : ℝ) ≤ (AppRationals.toQ (f.approx ε) : ℝ) := by linarith [h.1]
    exact_mod_cast hr

/-- Non-strict inequality on `CReal AQ` defined by `x ≤ y ↔ NonNeg (y - x)`. -/
scoped instance : LE (CReal AQ) where
  le x y := NonNeg (y - x)

/-- Non-strict inequality on `CReal AQ` agrees with `≤` on `ℝ`. -/
theorem le_iff_toReal_le (x y : CReal AQ) : x ≤ y ↔ toReal x ≤ toReal y := by
  change NonNeg (y - x) ↔ toReal x ≤ toReal y
  rw [nonNeg_iff_zero_le_toReal, toReal_sub, sub_nonneg]

/-- Type-valued positivity `Pos x := {ε : ℚ // 0 < ε ∧ ofRat ε ≤ x}` witnessing a rational
lower bound `ε ∈ (0, x]`. -/
def Pos (x : CReal AQ) : Type :=
  {ε : ℚ // 0 < ε ∧ ofRat ε ≤ x}

/-- Type-valued strict inequality `x <ₜ y := Pos (y - x)`. -/
def ltType (x y : CReal AQ) : Type :=
  Pos (y - x)

/-- Type-valued apartness `x ≶ₜ y := Sum (x <ₜ y) (y <ₜ x)`. -/
def apartType (x y : CReal AQ) : Type :=
  Sum (ltType x y) (ltType y x)

/-- Proposition-valued strict inequality `x <ₚ y` defined via dyadic shifts:
`∃ n : ℕ, ∃ f, Quotient.mk _ f = y - x ∧ 2 ^ (-n) < toQ (f.approx (2 ^ (-n - 1)))`. -/
def ltProp (x y : CReal AQ) : Prop :=
  ∃ n : ℕ, ∃ (f : BallCompletionRaw AQ),
    Quotient.mk _ f = y - x ∧
      (2 : ℚ) ^ (-(n : ℤ)) < AppRationals.toQ (f.approx ((2 : ℚ) ^ (-(n : ℤ) - 1)))

/-- Strict inequality `<` on `CReal AQ` given by `ltProp`. -/
scoped instance : LT (CReal AQ) where
  lt := ltProp

/-- Constructive apartness relation `x ≶ y := x < y ∨ y < x` on `CReal AQ`. -/
scoped instance : Apartness (CReal AQ) where
  apart x y := x < y ∨ y < x

/-- Strict inequality on `CReal AQ` agrees with `<` on `ℝ`. -/
theorem lt_iff_toReal_lt (x y : CReal AQ) : x < y ↔ toReal x < toReal y := by
  change ltProp x y ↔ toReal x < toReal y
  constructor
  · rintro ⟨n, f, hf, hlt⟩
    set ε : ℚ := (2 : ℚ) ^ (-(n : ℤ) - 1)
    have hε : 0 < ε := zpow_pos (by norm_num) _
    have h2 : (2 : ℚ) ^ (-(n : ℤ)) = 2 * ε := by
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      dsimp [ε]
      rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg_one]
      ring
    rw [h2] at hlt
    have hltr : 2 * (ε : ℝ) < (AppRationals.toQ (f.approx ε) : ℝ) := by exact_mod_cast hlt
    have hbound := abs_toReal_sub_toQ_le hf hε
    rw [abs_le] at hbound
    have hpos : 0 < (ε : ℝ) := by exact_mod_cast hε
    have hsub : 0 < toReal (y - x) := by linarith [hbound.2]
    rw [toReal_sub, sub_pos] at hsub
    exact hsub
  · intro hlt
    set d : ℝ := toReal y - toReal x
    have hd : 0 < d := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (3 / d)
    refine ⟨n, BallCompletion.out (y - x), BallCompletion.mk_out (y - x), ?_⟩
    set ε : ℚ := (2 : ℚ) ^ (-(n : ℤ) - 1)
    have hε : 0 < ε := zpow_pos (by norm_num) _
    have hbound := abs_toReal_sub_toQ_le (BallCompletion.mk_out (y - x)) hε
    rw [abs_le, toReal_sub] at hbound
    have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ (n : ℤ) := by
      rw [zpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
    have h3_lt : 3 / ((2 : ℝ) ^ (n : ℤ)) < d := by
      rw [div_lt_iff₀ hpow_pos]
      have h3 : 3 < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
      nlinarith
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hexp : (2 : ℝ) ^ (-(n : ℤ)) + (ε : ℝ) ≤ 3 / ((2 : ℝ) ^ (n : ℤ)) := by
      have hεr : (ε : ℝ) = (2 : ℝ) ^ (-(n : ℤ) - 1) := by
        dsimp [ε]
        norm_num
      have hsum : (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (-(n : ℤ) - 1) =
          (3 / 2) / ((2 : ℝ) ^ (n : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg_one, zpow_neg, div_eq_mul_inv]
        ring
      rw [hεr, hsum]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpow_pos)
    have hltr : ((2 : ℚ) ^ (-(n : ℤ)) : ℝ) <
        (AppRationals.toQ ((BallCompletion.out (y - x)).approx ε) : ℝ) := by
      have h2q : ((2 : ℚ) ^ (-(n : ℤ)) : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) := by norm_num
      rw [h2q]
      linarith [hbound.1]
    exact_mod_cast hltr

@[reducible]
private def ltSearchPred (x y : CReal AQ) (n : ℕ) : Prop :=
  (2 : ℚ) ^ (-(n : ℤ)) <
    AppRationals.toQ ((BallCompletion.out (y - x)).approx ((2 : ℚ) ^ (-(n : ℤ) - 1)))

private theorem exists_ltSearchPred_of_lt {x y : CReal AQ} (h : x < y) :
    ∃ n : ℕ, ltSearchPred x y n := by
  rcases h with ⟨m, f, hf, hlt⟩
  have heq : BallCompletionRaw.Equiv f (BallCompletion.out (y - x)) :=
    BallCompletion.exact (hf.trans (BallCompletion.mk_out (y - x)).symm)
  refine ⟨m + 2, ?_⟩
  set ε₁ : ℚ := (2 : ℚ) ^ (-(m : ℤ) - 1)
  set ε₂ : ℚ := (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ) - 1)
  have hε₁ : 0 < ε₁ := zpow_pos (by norm_num) _
  have hε₂ : 0 < ε₂ := zpow_pos (by norm_num) _
  have hball := heq hε₁ hε₂
  rw [ball_appRationals_iff, abs_le] at hball
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h2m : (2 : ℚ) ^ (-(m : ℤ)) = 2 * ε₁ := by
    dsimp [ε₁]
    rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg_one]
    ring
  have hε₂_eq : ε₂ = ε₁ / 4 := by
    have hstep : (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ) - 1) =
        (2 : ℚ) ^ (-(m : ℤ) - 1) * (2 : ℚ) ^ (-2 : ℤ) := by
      rw [← zpow_add₀ h2ne]
      congr 1
      push_cast
      ring
    calc ε₂ = (2 : ℚ) ^ (-(m : ℤ) - 1) * (2 : ℚ) ^ (-2 : ℤ) := hstep
      _ = ε₁ / 4 := by dsimp [ε₁]; norm_num; ring
  have h2n : (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ)) = ε₁ / 2 := by
    have hstep : (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ)) =
        (2 : ℚ) ^ (-(m : ℤ) - 1) * (2 : ℚ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ h2ne]
      congr 1
      push_cast
      ring
    calc (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ))
        = (2 : ℚ) ^ (-(m : ℤ) - 1) * (2 : ℚ) ^ (-1 : ℤ) := hstep
      _ = ε₁ / 2 := by dsimp [ε₁]; norm_num; ring
  dsimp [ltSearchPred]
  change (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ)) <
    AppRationals.toQ ((BallCompletion.out (y - x)).approx ε₂)
  rw [h2m] at hlt
  linarith [hball.2, hε₂_eq, h2n]

/-- Constructively extracts a positive rational witness `ε ∈ (0, y - x]` from `x < y` using
bounded linear search (`constructiveIndefiniteDescriptionNat`). -/
noncomputable def ltTypeOfLt {x y : CReal AQ} (h : x < y) : ltType x y := by
  let w := constructiveIndefiniteDescriptionNat (ltSearchPred x y) (exists_ltSearchPred_of_lt h)
  set n : ℕ := w.1
  have hn : ltSearchPred x y n := w.2
  set ε : ℚ := (2 : ℚ) ^ (-(n : ℤ) - 1)
  have hε : 0 < ε := zpow_pos (by norm_num) _
  refine ⟨ε, hε, ?_⟩
  rw [le_iff_toReal_le, toReal_ofRat]
  have hbound := abs_toReal_sub_toQ_le (BallCompletion.mk_out (y - x)) hε
  rw [abs_le] at hbound
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h2 : (2 : ℚ) ^ (-(n : ℤ)) = 2 * ε := by
    dsimp [ε]
    rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg_one]
    ring
  have hltr : 2 * (ε : ℝ) <
      (AppRationals.toQ ((BallCompletion.out (y - x)).approx ε) : ℝ) := by
    have hq : 2 * ε < AppRationals.toQ ((BallCompletion.out (y - x)).approx ε) := by
      simpa [ltSearchPred, h2] using hn
    exact_mod_cast hq
  linarith [hbound.1]

/-- Proposition-valued strict inequality `x < y` is equivalent to inhabitation of `ltType x y`. -/
theorem lt_iff_nonempty_ltType (x y : CReal AQ) : x < y ↔ Nonempty (ltType x y) := by
  refine ⟨fun h ↦ ⟨ltTypeOfLt h⟩, fun ⟨⟨ε, hε, hle⟩⟩ ↦ ?_⟩
  rw [lt_iff_toReal_lt]
  rw [le_iff_toReal_le, toReal_ofRat, toReal_sub] at hle
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  linarith

/-- Constructively extracts a type-valued apartness witness `apartType x y` from
`Apartness.apart x y` via `constructiveIndefiniteDescriptionNat`. -/
noncomputable def apartTypeOfApart {x y : CReal AQ} (h : Apartness.apart x y) : apartType x y := by
  have hex : ∃ n : ℕ, ltSearchPred x y n ∨ ltSearchPred y x n := by
    rcases h with hxy | hyx
    · obtain ⟨n, hn⟩ := exists_ltSearchPred_of_lt hxy
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := exists_ltSearchPred_of_lt hyx
      exact ⟨n, Or.inr hn⟩
  let w := constructiveIndefiniteDescriptionNat
    (fun n : ℕ ↦ ltSearchPred x y n ∨ ltSearchPred y x n) hex
  by_cases h1 : ltSearchPred x y w.1
  · exact Sum.inl (ltTypeOfLt ⟨w.1, BallCompletion.out (y - x), BallCompletion.mk_out (y - x), h1⟩)
  · have h2 : ltSearchPred y x w.1 := w.2.elim (fun h' ↦ absurd h' h1) id
    exact Sum.inr (ltTypeOfLt ⟨w.1, BallCompletion.out (x - y), BallCompletion.mk_out (x - y), h2⟩)

/-- Proposition-valued apartness on `CReal AQ` is equivalent to inhabitation of `apartType x y`. -/
theorem apart_iff_nonempty_apartType (x y : CReal AQ) :
    Apartness.apart x y ↔ Nonempty (apartType x y) := by
  refine ⟨fun h ↦ ⟨apartTypeOfApart h⟩, fun ⟨h⟩ ↦ ?_⟩
  rcases h with hxy | hyx
  · exact Or.inl ((lt_iff_nonempty_ltType x y).mpr ⟨hxy⟩)
  · exact Or.inr ((lt_iff_nonempty_ltType y x).mpr ⟨hyx⟩)

/-- `CReal AQ` forms a constructive `PseudoOrder`. -/
scoped instance instPseudoOrderCReal : PseudoOrder (CReal AQ) where
  apart_irrefl x h := by
    rcases h with hlt | hlt <;> exact lt_irrefl (toReal x) ((lt_iff_toReal_lt x x).mp hlt)
  apart_symm h := h.symm
  apart_cotrans {x y} hxy z := by
    rcases hxy with hlt | hgt
    · rw [lt_iff_toReal_lt] at hlt
      rcases lt_trichotomy (toReal x) (toReal z) with hxz | heq | hzx
      · exact Or.inl (Or.inl ((lt_iff_toReal_lt x z).mpr hxz))
      · exact Or.inr (Or.inl ((lt_iff_toReal_lt z y).mpr (heq ▸ hlt)))
      · exact Or.inl (Or.inr ((lt_iff_toReal_lt z x).mpr hzx))
    · rw [lt_iff_toReal_lt] at hgt
      rcases lt_trichotomy (toReal y) (toReal z) with hyz | heq | hzy
      · exact Or.inr (Or.inr ((lt_iff_toReal_lt y z).mpr hyz))
      · exact Or.inl (Or.inr ((lt_iff_toReal_lt z x).mpr (heq ▸ hgt)))
      · exact Or.inr (Or.inl ((lt_iff_toReal_lt z y).mpr hzy))
  tight_apart x y := by
    simp only [Apartness.apart, lt_iff_toReal_lt, not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ toReal_injective (AQ := AQ) (le_antisymm h2 h1),
      fun hxy ↦ ⟨hxy ▸ le_rfl, hxy ▸ le_rfl⟩⟩
  lt_asymm {x y} hxy hyx :=
    _root_.lt_asymm ((lt_iff_toReal_lt x y).mp hxy) ((lt_iff_toReal_lt y x).mp hyx)
  lt_cotrans {x y} hxy z := by
    rw [lt_iff_toReal_lt] at hxy
    rcases lt_trichotomy (toReal x) (toReal z) with hxz | heq | hzx
    · exact Or.inl ((lt_iff_toReal_lt x z).mpr hxz)
    · exact Or.inr ((lt_iff_toReal_lt z y).mpr (heq ▸ hxy))
    · exact Or.inr ((lt_iff_toReal_lt z y).mpr (hzx.trans hxy))
  apart_iff_lt_or_gt _ _ := Iff.rfl

/-- `CReal AQ` forms a constructive `PseudoRingOrder`. -/
scoped instance instPseudoRingOrderCReal : PseudoRingOrder (CReal AQ) where
  toPseudoOrder := instPseudoOrderCReal
  add_lt_add_left {x y} hxy z := by
    rw [lt_iff_toReal_lt] at hxy
    rw [lt_iff_toReal_lt, toReal_add, toReal_add]
    exact add_lt_add_right hxy (toReal z)
  mul_pos {x y} hx hy := by
    rw [lt_iff_toReal_lt, toReal_zero] at hx hy
    rw [lt_iff_toReal_lt, toReal_zero, toReal_mul]
    exact _root_.mul_pos hx hy
  mul_strongExtensional := by
    rw [strongExtensional₂_def]
    intro x₁ y₁ x₂ y₂ h
    by_contra hnot
    rw [not_or] at hnot
    have hx : x₁ = x₂ := (StrongSetoid.tight_apart x₁ x₂).mp hnot.1
    have hy : y₁ = y₂ := (StrongSetoid.tight_apart y₁ y₂).mp hnot.2
    rw [hx, hy] at h
    exact StrongSetoid.apart_irrefl (x₂ * y₂) h

private noncomputable def posRecipApprox (x : CReal AQ) (c ε : ℚ) : AQ :=
  let δ : ℚ := min (c / 2) (ε * c ^ 2 / 4)
  AppDiv.appDiv 1 ((BallCompletion.out x).approx δ) (qdlog2 (ε / 2))

private theorem abs_toQ_posRecipApprox_sub_inv_le {x : CReal AQ} {c : ℚ}
    (hc : 0 < c) (hle : ofRat c ≤ x) {ε : ℚ} (hε : 0 < ε) :
    |(AppRationals.toQ (posRecipApprox x c ε) : ℝ) - (toReal x)⁻¹| ≤ (ε : ℝ) := by
  have hcr : (c : ℝ) ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_ofRat] using hle
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hε_pos_r : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set δ : ℚ := min (c / 2) (ε * c ^ 2 / 4)
  have hδ : 0 < δ := lt_min (half_pos hc) (div_pos (mul_pos hε (pow_pos hc 2)) (by norm_num))
  set u : AQ := (BallCompletion.out x).approx δ
  have hu := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) hδ
  rw [abs_le] at hu
  have hδ1 : (δ : ℝ) ≤ (c : ℝ) / 2 := by
    have hq : δ ≤ c / 2 := min_le_left _ _
    exact_mod_cast hq
  have hδ2 : (δ : ℝ) ≤ (ε : ℝ) * (c : ℝ) ^ 2 / 4 := by
    have hq : δ ≤ ε * c ^ 2 / 4 := min_le_right _ _
    exact_mod_cast hq
  have hu_pos : (0 : ℝ) < (AppRationals.toQ u : ℝ) := by linarith [hu.2]
  have hdivq := AppRationals.aq_div (1 : AQ) u (qdlog2 (ε / 2))
  have hpowq := two_zpow_qdlog2_le (half_pos hε)
  have hdiv1 : |(AppRationals.toQ (posRecipApprox x c ε) : ℝ) -
      1 / (AppRationals.toQ u : ℝ)| ≤ (ε : ℝ) / 2 := by
    have hq : |AppRationals.toQ (posRecipApprox x c ε) - 1 / AppRationals.toQ u| ≤ ε / 2 := by
      have h1 : AppRationals.toQ (1 : AQ) = 1 := map_one _
      simpa [posRecipApprox, δ, u, h1] using le_trans hdivq hpowq
    exact_mod_cast hq
  have hprod_ge : (c : ℝ) ^ 2 / 2 ≤ (AppRationals.toQ u : ℝ) * toReal x := by
    nlinarith
  have hprod_pos : (0 : ℝ) < (AppRationals.toQ u : ℝ) * toReal x :=
    mul_pos hu_pos (lt_of_lt_of_le hc_pos_r hcr)
  have hdiv2 : |1 / (AppRationals.toQ u : ℝ) - (toReal x)⁻¹| ≤ (ε : ℝ) / 2 := by
    have hdiff : 1 / (AppRationals.toQ u : ℝ) - (toReal x)⁻¹ =
        (toReal x - (AppRationals.toQ u : ℝ)) / ((AppRationals.toQ u : ℝ) * toReal x) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt (lt_of_lt_of_le hc_pos_r hcr)]
    rw [hdiff, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have habs_u : |toReal x - (AppRationals.toQ u : ℝ)| ≤ (δ : ℝ) :=
      abs_le.mpr ⟨hu.1, hu.2⟩
    nlinarith
  calc |(AppRationals.toQ (posRecipApprox x c ε) : ℝ) - (toReal x)⁻¹|
      ≤ |(AppRationals.toQ (posRecipApprox x c ε) : ℝ) - 1 / (AppRationals.toQ u : ℝ)| +
          |1 / (AppRationals.toQ u : ℝ) - (toReal x)⁻¹| := abs_sub_le _ _ _
    _ ≤ (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_le_add hdiv1 hdiv2
    _ = (ε : ℝ) := add_halves _

private noncomputable def posRecipRaw (x : CReal AQ) (c : ℚ)
    (hc : 0 < c) (hle : ofRat c ≤ x) : BallCompletionRaw AQ where
  approx := posRecipApprox x c
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have ha₁ := abs_toQ_posRecipApprox_sub_inv_le hc hle h₁
    have ha₂ := abs_toQ_posRecipApprox_sub_inv_le hc hle h₂
    have hdiff : |(AppRationals.toQ (posRecipApprox x c ε₁) : ℝ) -
        (AppRationals.toQ (posRecipApprox x c ε₂) : ℝ)| ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
      calc |(AppRationals.toQ (posRecipApprox x c ε₁) : ℝ) -
              (AppRationals.toQ (posRecipApprox x c ε₂) : ℝ)|
          ≤ |(AppRationals.toQ (posRecipApprox x c ε₁) : ℝ) - (toReal x)⁻¹| +
              |(toReal x)⁻¹ - (AppRationals.toQ (posRecipApprox x c ε₂) : ℝ)| := abs_sub_le _ _ _
        _ = |(AppRationals.toQ (posRecipApprox x c ε₁) : ℝ) - (toReal x)⁻¹| +
              |(AppRationals.toQ (posRecipApprox x c ε₂) : ℝ) - (toReal x)⁻¹| := by
            rw [abs_sub_comm (toReal x)⁻¹]
        _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add ha₁ ha₂
    exact_mod_cast hdiff

private theorem toReal_posRecipRaw (x : CReal AQ) (c : ℚ) (hc : 0 < c) (hle : ofRat c ≤ x) :
    toReal (BallCompletion.mk (posRecipRaw x c hc hle)) = (toReal x)⁻¹ := by
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  have h1 := abs_toReal_sub_toQ_le (x := BallCompletion.mk (posRecipRaw x c hc hle))
    (f := posRecipRaw x c hc hle) rfl hεq
  have h2 := abs_toQ_posRecipApprox_sub_inv_le hc hle hεq
  calc |toReal (BallCompletion.mk (posRecipRaw x c hc hle)) - (toReal x)⁻¹|
      ≤ |toReal (BallCompletion.mk (posRecipRaw x c hc hle)) -
          (AppRationals.toQ ((posRecipRaw x c hc hle).approx ε) : ℝ)| +
        |(AppRationals.toQ ((posRecipRaw x c hc hle).approx ε) : ℝ) - (toReal x)⁻¹| :=
        abs_sub_le _ _ _
    _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add h1 h2
    _ ≤ 0 + δ := by linarith [hεlt]

/-- Constructive reciprocal `recip x hx : CReal AQ` for any `x` with type-valued apartness
witness `hx : apartType 0 x`, defined via directed-precision division `AppDiv.appDiv`. -/
noncomputable def recip (x : CReal AQ) (hx : apartType 0 x) : CReal AQ :=
  match hx with
  | Sum.inl ⟨c, hc, hle⟩ =>
      BallCompletion.mk (posRecipRaw x c hc (by simpa [sub_zero] using hle))
  | Sum.inr ⟨c, hc, hle⟩ =>
      -BallCompletion.mk (posRecipRaw (-x) c hc (by simpa [zero_sub] using hle))

/-- `toReal` commutes with the constructive reciprocal `recip`. -/
theorem toReal_recip (x : CReal AQ) (hx : apartType 0 x) :
    toReal (recip x hx) = (toReal x)⁻¹ := by
  rcases hx with ⟨c, hc, hle⟩ | ⟨c, hc, hle⟩
  · exact toReal_posRecipRaw x c hc (by simpa [sub_zero] using hle)
  · simp only [recip, toReal_posRecipRaw (-x) c hc (by simpa [zero_sub] using hle),
      toReal_neg, inv_neg, neg_neg]

/-- Multiplying `x` by its constructive reciprocal `recip x hx` yields `1`. -/
theorem mul_recip (x : CReal AQ) (hx : apartType 0 x) :
    x * recip x hx = 1 := by
  apply toReal_injective
  rw [toReal_mul, toReal_recip, toReal_one]
  refine mul_inv_cancel₀ ?_
  rcases hx with ⟨c, hc, hle⟩ | ⟨c, hc, hle⟩
  · have hcr : (c : ℝ) ≤ toReal x := by
      simpa [le_iff_toReal_le, toReal_ofRat, sub_zero] using hle
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  · have hcr : (c : ℝ) ≤ -toReal x := by
      simpa [le_iff_toReal_le, toReal_ofRat, zero_sub, toReal_neg] using hle
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith

end OrderAndReciprocal

/-! ### Sections 5.2–5.3: Specializations to `ℚ` and `PaperLib.FloatingPoint.DyadicRat` -/

section Specializations

/-- On `CReal ℚ`, embedding a rational `q : ℚ` via `ofRat` and mapping to `ℝ` recovers `(q : ℝ)`. -/
theorem toReal_rat_ofRat (q : ℚ) : toReal (ofRat (AQ := ℚ) q) = (q : ℝ) :=
  toReal_ofRat q

/-- On `CReal ℚ`, embedding `q : ℚ` via `ofAQ` and mapping to `ℝ` recovers `(q : ℝ)`. -/
theorem toReal_rat_ofAQ (q : ℚ) : toReal (ofAQ (AQ := ℚ) q) = (q : ℝ) := by
  simp [Rat.toQ_eq]

/-- On `CReal PaperLib.FloatingPoint.DyadicRat`, embedding a dyadic rational `d` via `ofAQ` and
mapping to `ℝ` recovers `(d.toRat : ℝ)`. -/
theorem toReal_dyadicRat_ofAQ (d : DyadicRat) : toReal (ofAQ d) = (d.toRat : ℝ) := by
  simp [DyadicRat.toQ_eq]

/-- On `CReal FloatingPoint.DyadicRat`, embedding a dyadic pair
`d : FloatingPoint.Dyadic` via `ofAQ ∘ DyadicRat.mk` and mapping to `ℝ` recovers
`(d.toRat : ℝ)`. -/
theorem toReal_dyadicRat_ofMk (d : FloatingPoint.Dyadic) :
    toReal (ofAQ (DyadicRat.mk d)) = (d.toRat : ℝ) := by
  simp

end Specializations

end Papers.arxiv_1106_3448
