module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, Hosho Katsura, "Notes on
   Inhomogeneous Quantum Walks", arXiv:1104.2010 (v1), https://arxiv.org/abs/1104.2010, DOI:
   https://doi.org/10.1063/1.3630169. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1104_2010.Defs

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Ballistic Transport for Periodic Rational Inhomogeneous Quantum Walks

Proves ballistic spreading (`posProb` tail ≥ `1 / 2` beyond linear speed `v * t`) for the
periodic inhomogeneous discrete-time quantum walk `inhomWalkWC (p / q) 0` whenever `p : ℕ`
and `q ≥ 3` is odd, via Bloch-Floquet reduction to a `2q × 2q` unitary operator `blochOp`,
`SU(1,1)` transfer matrix simplicity and non-zero group velocities, first-order eigenvalue
perturbation, and Fejér-kernel Fourier inversion.

## Main declarations

- `Papers.arxiv_1104_2010.cos_rational_ne_zero_of_odd`: non-vanishing of `cos (2π (p / q) r)`
  for odd `q`.
- `Papers.arxiv_1104_2010.periodic_inhomWalkWC_ballistic_tail`: linear ballistic lower bound
  for the spatial probability tail of `inhomWalkWC (p / q) 0`.

## Source correspondence

- Counterexample construction to Theorem 1 of `arXiv:1104.2010v1` on
  `η ∈ (0, 1)`, using the periodic rational Bloch spectrum for odd `q ≥ 3`.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ComplexConjugate Matrix
open MeasureTheory Filter Topology

private abbrev BS (q : ℕ) := EuclideanSpace ℂ (Fin q × Chirality)
private abbrev boxZ (B : ℕ) : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
private noncomputable abbrev bAng (p q : ℕ) (r : Fin q) : ℝ := inhomAngle ((p : ℝ) / q) 0 r.1

private lemma sum_chirality {M : Type*} [AddCommMonoid M] (f : Chirality → M) :
    ∑ ξ : Chirality, f ξ = f .L + f .R := by
  rw [show (Finset.univ : Finset Chirality) = {.L, .R} by ext x; cases x <;> simp,
    Finset.sum_pair (by decide)]

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma two_pi_C_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma cont_int {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-! ### 1. Non-vanishing cosines for odd denominators -/

/-- For any integer `r`, natural `p`, and odd `q`, the coin angle `2π (p / q) r` never has
vanishing cosine. -/
theorem cos_rational_ne_zero_of_odd (p q : ℕ) (hq : Odd q) (r : ℤ) :
    Real.cos (inhomAngle ((p : ℝ) / q) 0 r) ≠ 0 := by
  intro hcos; rw [inhomAngle_def, mul_zero, add_zero, Real.cos_eq_zero_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Odd.pos hq).ne'
  have hm := congrArg (fun x : ℝ ↦ 2 * (q : ℝ) * x / Real.pi) hk
  field_simp [hq0, Real.pi_ne_zero] at hm
  have heqZ : (4 : ℤ) * p * r = (q : ℤ) * (2 * k + 1) := by
    exact_mod_cast (by linarith : (4 : ℝ) * p * r = (q : ℝ) * (2 * k + 1))
  exact (Int.not_even_iff_odd.mpr (((Int.odd_natCast q).mpr hq).mul (odd_two_mul_add_one k)))
    ⟨2 * p * r, by linarith [heqZ]⟩

/-! ### 2. Bloch unitary matrices and finite-sum Zak transform -/

private def finNext {q : ℕ} (hq : 0 < q) (r : Fin q) : Fin q :=
  if h : r.1 + 1 < q then ⟨r.1 + 1, h⟩ else ⟨0, hq⟩

private def finPrev {q : ℕ} (hq : 0 < q) (r : Fin q) : Fin q :=
  if h : 0 < r.1 then ⟨r.1 - 1, by omega⟩ else ⟨q - 1, by omega⟩

private lemma finPrev_finNext {q : ℕ} (hq : 0 < q) (r : Fin q) :
    finPrev hq (finNext hq r) = r := by
  ext; have := r.2; by_cases h : r.1 + 1 < q
  · simp [finNext, finPrev, h]
  · simp only [finNext, finPrev, h, ↓reduceDIte, lt_self_iff_false]; omega

private lemma finNext_finPrev {q : ℕ} (hq : 0 < q) (r : Fin q) :
    finNext hq (finPrev hq r) = r := by
  ext; have := r.2; by_cases h : 0 < r.1 <;> simp only [finNext, finPrev, h, ↓reduceDIte]
  · simp only [show r.1 - 1 + 1 < q by omega, ↓reduceDIte]; omega
  · simp only [show ¬ (q - 1 + 1 < q) by omega, ↓reduceDIte]; omega

private def bEquiv {q : ℕ} (hq : 0 < q) : Fin q × Chirality ≃ Fin q × Chirality where
  toFun p := match p.2 with | .L => (finNext hq p.1, .L) | .R => (finPrev hq p.1, .R)
  invFun p := match p.2 with | .L => (finPrev hq p.1, .L) | .R => (finNext hq p.1, .R)
  left_inv p := by rcases p with ⟨_, ξ⟩; cases ξ <;> simp [finPrev_finNext, finNext_finPrev]
  right_inv p := by rcases p with ⟨_, ξ⟩; cases ξ <;> simp [finPrev_finNext, finNext_finPrev]

@[simp] private lemma bEquiv_L {q : ℕ} (hq : 0 < q) (r : Fin q) :
    bEquiv hq (r, .L) = (finNext hq r, .L) := rfl
@[simp] private lemma bEquiv_R {q : ℕ} (hq : 0 < q) (r : Fin q) :
    bEquiv hq (r, .R) = (finPrev hq r, .R) := rfl

private noncomputable def bW (q : ℕ) (κ : ℝ) (i : Fin q × Chirality) : ℂ :=
  match i.2 with
  | .L => if i.1.1 + 1 = q then Complex.exp (Complex.I * κ) else 1
  | .R => if i.1.1 = 0 then Complex.exp (-Complex.I * κ) else 1

private lemma norm_bW (q : ℕ) (κ : ℝ) (i : Fin q × Chirality) : ‖bW q κ i‖ = 1 := by
  rcases i with ⟨r, ξ⟩; cases ξ <;> dsimp only [bW] <;> split_ifs
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · exact norm_one
  · rw [show -Complex.I * (κ : ℂ) = ((-κ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · exact norm_one

private noncomputable def bShiftM (q : ℕ) (hq : 0 < q) (W : Fin q × Chirality → ℂ) :
    Matrix (Fin q × Chirality) (Fin q × Chirality) ℂ :=
  fun i j ↦ if j = bEquiv hq i then W i else 0

private lemma bShiftM_mul_apply {q : ℕ} (hq : 0 < q) (W : Fin q × Chirality → ℂ)
    (M : Matrix (Fin q × Chirality) (Fin q × Chirality) ℂ) (x : BS q)
    (i : Fin q × Chirality) :
    ((bShiftM q hq W * M).toEuclideanLin x).ofLp i =
      W i * (M.toEuclideanLin x).ofLp (bEquiv hq i) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, bShiftM]
  rw [Finset.sum_eq_single (bEquiv hq i) (fun _ _ hj ↦ by simp [hj]) (by simp)]
  simp only [↓reduceIte]

private noncomputable def blochShift (q : ℕ) (hq : 0 < q) (κ : ℝ) :
    Matrix.unitaryGroup (Fin q × Chirality) ℂ :=
  ⟨bShiftM q hq (bW q κ), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      bShiftM, Matrix.one_apply]
    rw [Finset.sum_eq_single (bEquiv hq i) (fun _ _ hj ↦ by simp [hj]) (by simp)]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; rw [mul_comm, star_mul_self_eq, norm_bW]; norm_num
    · simp [h, (bEquiv hq).injective.ne h]⟩

private noncomputable def blochCoin (p q : ℕ) : Matrix.unitaryGroup (Fin q × Chirality) ℂ :=
  ⟨Matrix.of fun i j ↦ if i.1 = j.1 then
      (inhomLocalUnitary ((p : ℝ) / q) 0 (i.1.1 : ℤ)).1 i.2 j.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]; ext ⟨r, ξ⟩ ⟨s, ζ⟩
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp)]
    by_cases hrs : r = s
    · subst hrs; simpa [Prod.ext_iff, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun
        (Matrix.mem_unitaryGroup_iff.mp (inhomLocalUnitary ((p : ℝ) / q) 0 (r.1 : ℤ)).2) ξ) ζ
    · simp [hrs, Ne.symm hrs]⟩

private noncomputable def unitaryToLIE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix.unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun := M.1.toEuclideanLin; map_add' := map_add _; map_smul' := map_smul _
  invFun := M⁻¹.1.toEuclideanLin
  left_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      show M⁻¹.1 * M.1 = 1 from congrArg Subtype.val (inv_mul_cancel M), Matrix.toLpLin_one]; rfl
  right_inv x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      show M.1 * M⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel M), Matrix.toLpLin_one]; rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (by
    have hM : M.1.conjTranspose * M.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp M.2
    have hi : inner ℂ (M.1.toEuclideanLin x) (M.1.toEuclideanLin x) = inner ℂ x x := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one]; rfl
    simpa [inner_self_eq_norm_sq_to_K] using hi))

private noncomputable def blochOp (p q : ℕ) (hq : 0 < q) (κ : ℝ) : BS q ≃ₗᵢ[ℂ] BS q :=
  unitaryToLIE (blochShift q hq κ * blochCoin p q)

private lemma inhomLocalUnitary_periodic (p q : ℕ) (hq : 0 < q) (m : ℤ) (r : Fin q) :
    inhomLocalUnitary ((p : ℝ) / q) 0 (m * q + r.1) = inhomLocalUnitary ((p : ℝ) / q) 0 r.1 := by
  have hang : inhomAngle ((p : ℝ) / q) 0 (m * q + r.1) =
      inhomAngle ((p : ℝ) / q) 0 r.1 + ((p : ℤ) * m : ℤ) * (2 * Real.pi) := by
    simp only [inhomAngle_def, mul_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hq.ne']; ring
  apply Subtype.ext; ext ξ ζ; cases ξ <;> cases ζ <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private noncomputable def zakEval (q B : ℕ) (κ : ℝ) (ψ : WalkHilbert) : BS q :=
  WithLp.toLp 2 fun i : Fin q × Chirality ↦
    ∑ m ∈ boxZ B, Complex.exp (-Complex.I * κ * m) * ψ (m * q + i.1.1, i.2)

private noncomputable def zakOrigin (q : ℕ) (φ : CoinHilbert) : BS q :=
  WithLp.toLp 2 fun i : Fin q × Chirality ↦ if i.1.1 = 0 then φ.ofLp i.2 else 0

private lemma norm_zakOrigin (q : ℕ) (hq : 0 < q) (φ : CoinHilbert) : ‖zakOrigin q φ‖ = ‖φ‖ := by
  have hsq : ‖zakOrigin q φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨0, hq⟩ : Fin q)
        (fun r _ hr ↦ by simp [zakOrigin, show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]) (by simp)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [zakOrigin]
  nlinarith [norm_nonneg (zakOrigin q φ), norm_nonneg φ]

private lemma lt_natAbs_mul_add_fin {q B : ℕ} (hq : 0 < q) {m : ℤ} (r : Fin q)
    (hm : m ∉ boxZ B) : B < (m * q + r.1).natAbs := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm; zify; rw [lt_abs]
  have hr : (0 : ℤ) ≤ r.1 ∧ (r.1 : ℤ) < q := ⟨Int.natCast_nonneg _, by exact_mod_cast r.2⟩
  rcases hm with hm | hm <;> [right; left] <;> nlinarith

private lemma zakEval_inhomCoin (p q B : ℕ) (hq : 0 < q) (κ : ℝ) (ψ : WalkHilbert) :
    zakEval q B κ (inhomCoin ((p : ℝ) / q) 0 ψ) =
      (blochCoin p q).1.toEuclideanLin (zakEval q B κ ψ) := by
  ext ⟨r, ξ⟩
  simp only [zakEval, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r
    (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [blochCoin, Ne.symm h]) (by simp)]
  simp only [blochCoin, Matrix.of_apply, ↓reduceIte, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inhomCoin_def, coinOperator_apply, inhomLocalUnitary_periodic p q hq m r, sum_chirality]
  ring

private lemma zakEval_shift_aux (q B : ℕ) (hq : 0 < q) (κ : ℝ) (φ' : WalkHilbert)
    (hsupp : ∀ (n : ℤ) (ξ : Chirality), B < n.natAbs → φ' (n, ξ) = 0)
    (r r' : Fin q) (ξ : Chirality) (s δ : ℤ) (hδ : δ.natAbs ≤ 1)
    (hidx : ∀ m : ℤ, m * q + r.1 + s = (m + δ) * q + r'.1) :
    (∑ m ∈ boxZ (B + 1), Complex.exp (-Complex.I * κ * m) * φ' (m * q + r.1 + s, ξ)) =
      Complex.exp (Complex.I * κ * δ) *
        ∑ m ∈ boxZ B, Complex.exp (-Complex.I * κ * m) * φ' (m * q + r'.1, ξ) := by
  let g (m : ℤ) : ℂ := Complex.exp (-Complex.I * κ * m) * φ' (m * q + r'.1, ξ)
  have h1 : (∑ m ∈ boxZ (B + 1), Complex.exp (-Complex.I * κ * m) * φ' (m * q + r.1 + s, ξ)) =
      Complex.exp (Complex.I * κ * δ) * ∑ m ∈ boxZ (B + 1), g (m + δ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [g]; rw [hidx m, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, Finset.sum_bij (s := boxZ (B + 1))
      (t := Finset.Icc (-((B + 1 : ℕ) : ℤ) + δ) (((B + 1 : ℕ) : ℤ) + δ)) (fun m _ ↦ m + δ)
      (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun m' hm' ↦ ⟨m' - δ, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm'; omega), by omega⟩)
      (fun _ _ ↦ rfl)]
  congr 1; exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm ↦ by
    simp [g, hsupp _ ξ (lt_natAbs_mul_add_fin hq r' hm)]).symm

private lemma zakEval_shift (q B : ℕ) (hq : 0 < q) (κ : ℝ) (φ' : WalkHilbert)
    (hsupp : ∀ (n : ℤ) (ξ : Chirality), B < n.natAbs → φ' (n, ξ) = 0) :
    zakEval q (B + 1) κ (shiftOperator φ') =
      (blochShift q hq κ).1.toEuclideanLin (zakEval q B κ φ') := by
  ext ⟨r, ξ⟩; have hrlt := r.2
  simp only [zakEval, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (bEquiv hq (r, ξ))
    (fun _ _ hj ↦ by simp [blochShift, bShiftM, hj]) (by simp)]
  simp only [blochShift, bShiftM, ↓reduceIte]
  cases ξ
  · let δ : ℤ := if r.1 + 1 < q then 0 else 1
    have hbw : bW q κ (r, .L) = Complex.exp (Complex.I * κ * δ) := by
      by_cases h : r.1 + 1 < q <;>
        simp [bW, δ, h, show r.1 + 1 = q ↔ ¬ r.1 + 1 < q from by omega]
    simp only [shiftOperator_apply_L, bEquiv_L, hbw]
    refine zakEval_shift_aux q B hq κ φ' hsupp r (finNext hq r) .L 1 δ
      (by dsimp [δ]; split_ifs <;> decide) fun m ↦ ?_
    by_cases h : r.1 + 1 < q
    · simp [δ, finNext, h]; ring
    · have hrq : (r.1 : ℤ) + 1 = q := by exact_mod_cast (by omega : r.1 + 1 = q)
      simp only [δ, finNext, h, ↓reduceDIte, ↓reduceIte, Fin.val_mk, CharP.cast_eq_zero,
        add_zero]
      linarith
  · let δ : ℤ := if 0 < r.1 then 0 else -1
    have hbw : bW q κ (r, .R) = Complex.exp (Complex.I * κ * δ) := by
      by_cases h : 0 < r.1 <;> simp [bW, δ, h, show r.1 = 0 ↔ ¬ 0 < r.1 from by omega]
    simp only [shiftOperator_apply_R, bEquiv_R, hbw, sub_eq_add_neg]
    refine zakEval_shift_aux q B hq κ φ' hsupp r (finPrev hq r) .R (-1) δ
      (by dsimp [δ]; split_ifs <;> decide) fun m ↦ ?_
    by_cases h : 0 < r.1
    · simp only [δ, finPrev, h, ↓reduceDIte, ↓reduceIte, add_zero, Fin.val_mk,
        show ((r.1 - 1 : ℕ) : ℤ) = r.1 - 1 by omega]
      ring
    · have hr0 : r.1 = 0 := by omega
      simp only [δ, finPrev, hr0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, CharP.cast_eq_zero,
        add_zero, Fin.val_mk, show ((q - 1 : ℕ) : ℤ) = q - 1 by omega]
      ring

private lemma zakEval_iter_inhomWalkWC (p q : ℕ) (hq : 0 < q) (κ : ℝ) (φ : CoinHilbert) :
    ∀ t : ℕ, zakEval q t κ ((inhomWalkWC ((p : ℝ) / q) 0 ^ t) (originKet φ)) =
      ((blochOp p q hq κ) ^ t) (zakOrigin q φ)
  | 0 => by ext ⟨r, ξ⟩; simp [zakEval, show boxZ 0 = {0} by decide, zakOrigin, originKet_apply]
  | t + 1 => by
    let W := inhomWalkWC ((p : ℝ) / q) 0; have ih := zakEval_iter_inhomWalkWC p q hq κ φ t
    rw [pow_succ', show (W * W ^ t) (originKet φ) = W ((W ^ t) (originKet φ)) from rfl,
      inhomWalkWC_apply]
    have hsupp : ∀ (n : ℤ) (ξ : Chirality), t < n.natAbs →
        (inhomCoin ((p : ℝ) / q) 0 ((W ^ t) (originKet φ))) (n, ξ) = 0 := fun n ξ hn ↦ by
      dsimp only [W]; rw [inhomCoin_def, coinOperator_apply, inhomWalkWC_def,
        iter_evolutionWC_originKet_eq_zero_of_lt_natAbs _ φ t n .L hn,
        iter_evolutionWC_originKet_eq_zero_of_lt_natAbs _ φ t n .R hn]; ring
    rw [zakEval_shift q t hq κ _ hsupp, zakEval_inhomCoin p q t hq κ _, ih, pow_succ']
    change ((blochShift q hq κ).1.toEuclideanLin ∘ₗ (blochCoin p q).1.toEuclideanLin)
      (((blochOp p q hq κ) ^ t) (zakOrigin q φ)) = blochOp p q hq κ _
    rw [← Matrix.toLpLin_mul_same]; rfl

private noncomputable def cellProb (p q : ℕ) (φ : CoinHilbert) (m : ℤ) (t : ℕ) : ℝ :=
  ∑ r : Fin q, posProb (inhomWalkWC ((p : ℝ) / q) 0) φ (m * q + r.1) t

private def cellSiteEquiv (q : ℕ) (hq : 0 < q) : ℤ × Fin q ≃ ℤ where
  toFun mr := mr.1 * q + mr.2.1
  invFun n := (n / (q : ℤ), ⟨(n % (q : ℤ)).toNat, by
    have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
    have := Int.emod_nonneg n hq0.ne'; have := Int.emod_lt_of_pos n hq0; omega⟩)
  left_inv := fun ⟨m, r⟩ ↦ by
    have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq; have hrlt : r.1 < q := r.2; ext <;> dsimp
    · rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hq0.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega), add_zero]
    · rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; simp
  right_inv n := by
    have h1 := Int.emod_nonneg n (Int.natCast_pos.mpr hq).ne'
    have hed := Int.mul_ediv_add_emod n (q : ℤ); simp only [Int.toNat_of_nonneg h1]; linarith

private lemma sum_cellProb_eq_one (p q : ℕ) (hq : 0 < q) (φ : CoinHilbert) (hφ : ‖φ‖ = 1)
    (t : ℕ) : ∑ m ∈ boxZ t, cellProb p q φ m t = 1 := by
  let e := cellSiteEquiv q hq; let s := boxZ t ×ˢ (Finset.univ : Finset (Fin q))
  have h1 := hasSum_posProb (inhomWalkWC ((p : ℝ) / q) 0) φ t; rw [hφ, one_pow] at h1
  have hz : ∀ mr ∉ s, posProb (inhomWalkWC ((p : ℝ) / q) 0) φ (e mr) t = 0 := fun ⟨m, r⟩ hmr ↦ by
    rw [inhomWalkWC_def]; exact posProb_evolutionWC_eq_zero_of_lt_natAbs _ φ t _
      (lt_natAbs_mul_add_fin hq r (by simpa [s] using hmr))
  simpa [s, Finset.sum_product, cellProb, e, cellSiteEquiv] using
    (tsum_eq_sum hz).symm.trans ((e.hasSum_iff).mpr h1).tsum_eq

private lemma integral_exp_I_mul_int (k : ℤ) :
    ∫ κ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * κ * k) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [intervalIntegral.integral_const]
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [show (fun κ : ℝ ↦ Complex.exp (Complex.I * κ * k)) =
        fun κ : ℝ ↦ Complex.exp ((Complex.I * k) * κ) from funext fun _ ↦ by congr 1; ring,
      integral_exp_mul_complex hc, show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma fourier_cellProb_identity (p q : ℕ) (hq : 0 < q) (φ : CoinHilbert) (t : ℕ)
    (u : ℝ) :
    ∑ m ∈ boxZ t, Complex.exp (Complex.I * m * u / t) * (cellProb p q φ m t : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ κ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ ((blochOp p q hq κ ^ t) (zakOrigin q φ))
          ((blochOp p q hq (κ - u / t) ^ t) (zakOrigin q φ)) := by
  set ψ := (inhomWalkWC ((p : ℝ) / q) 0 ^ t) (originKet φ)
  let A (m₁ m₂ : ℤ) : ℂ := Complex.exp (Complex.I * m₂ * u / t) *
    ∑ i : Fin q × Chirality, star (ψ (m₁ * q + i.1.1, i.2)) * ψ (m₂ * q + i.1.1, i.2)
  have hinner_eq (κ : ℝ) : inner ℂ ((blochOp p q hq κ ^ t) (zakOrigin q φ))
        ((blochOp p q hq (κ - u / t) ^ t) (zakOrigin q φ)) =
      ∑ m₁ ∈ boxZ t, ∑ m₂ ∈ boxZ t, Complex.exp (Complex.I * κ * (m₁ - m₂ : ℤ)) * A m₁ m₂ := by
    rw [← zakEval_iter_inhomWalkWC p q hq κ φ t,
      ← zakEval_iter_inhomWalkWC p q hq (κ - u / t) φ t, PiLp.inner_apply]; dsimp only [zakEval]
    simp_rw [RCLike.inner_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext m₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (starRingEnd ℂ) (Complex.exp (-Complex.I * κ * m₁)) *
          Complex.exp (-Complex.I * (κ - u / t : ℝ) * m₂) =
        Complex.exp (Complex.I * κ * (m₁ - m₂ : ℤ)) * Complex.exp (Complex.I * m₂ * u / t) := by
      rw [← Complex.exp_conj]; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_intCast, neg_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.star_def]
    linear_combination
      (starRingEnd ℂ) (ψ (m₁ * q + i.1.1, i.2)) * ψ (m₂ * q + i.1.1, i.2) * hexp
  simp_rw [hinner_eq]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦ cont_int (by fun_prop) _ _]
  have hdiag : (∑ m₁ ∈ boxZ t, ∫ κ in (0 : ℝ)..(2 * Real.pi),
        ∑ m₂ ∈ boxZ t, Complex.exp (Complex.I * κ * (m₁ - m₂ : ℤ)) * A m₁ m₂) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ m ∈ boxZ t, Complex.exp (Complex.I * m * u / t) * (cellProb p q φ m t : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦ cont_int (by fun_prop) _ _]
    simp_rw [intervalIntegral.integral_mul_const, integral_exp_I_mul_int]
    rw [Finset.sum_eq_single m₁ (fun m₂ _ hm₂ ↦ by simp [sub_ne_zero.mpr hm₂.symm])
      (fun h ↦ (h hm₁).elim)]
    simp only [sub_self, ↓reduceIte, A, mul_assoc, cellProb, Fintype.sum_prod_type,
      Complex.ofReal_sum]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_chirality, posProb_def, Complex.ofReal_add, star_mul_self_eq, star_mul_self_eq]
  rw [hdiag, inv_mul_cancel_left₀ two_pi_C_ne_zero]

/-! ### 3. Unitary spectral decomposition and `SU(1,1)` transfer matrix -/

private lemma cos_angle_C_ne_zero (p q : ℕ) (hqodd : Odd q) (r : Fin q) :
    (Real.cos (bAng p q r) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (cos_rational_ne_zero_of_odd p q hqodd r.1)

private lemma cos_sq_add_sin_sq_angle (p q : ℕ) (r : Fin q) :
    (Real.cos (bAng p q r) : ℂ) ^ 2 + (Real.sin (bAng p q r) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (bAng p q r)

private noncomputable def transferStep (p q : ℕ) (r : Fin q) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam / Real.cos (bAng p q r), lam * Real.sin (bAng p q r) / Real.cos (bAng p q r);
     lam⁻¹ * Real.sin (bAng p q r) / Real.cos (bAng p q r), lam⁻¹ / Real.cos (bAng p q r)]

private def IsSU11 (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 0 = star (M 0 1) ∧ M 1 1 = star (M 0 0) ∧ M.det = 1

private lemma isSU11_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsSU11 A) (hB : IsSU11 B) :
    IsSU11 (A * B) := by
  rcases hA with ⟨hA10, hA11, hAdet⟩; rcases hB with ⟨hB10, hB11, hBdet⟩
  refine ⟨?_, ?_, by rw [Matrix.det_mul, hAdet, hBdet, one_mul]⟩ <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA11, hB10, hB11, star_add, star_mul,
        star_star]; ring

private lemma transferStep_isSU11 (p q : ℕ) (hqodd : Odd q) (r : Fin q) {lam : ℂ}
    (hlam : ‖lam‖ = 1) : IsSU11 (transferStep p q r lam) := by
  have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (by simp [hlam])
  have hinv : lam⁻¹ = star lam :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm, star_mul_self_eq, hlam]; norm_num)
  refine ⟨by simp [transferStep, hinv, -Complex.ofReal_cos, -Complex.ofReal_sin],
    by simp [transferStep, hinv, -Complex.ofReal_cos], ?_⟩
  rw [Matrix.det_fin_two]; simp only [transferStep, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsin2 : (lam * Real.sin (bAng p q r)) * (lam⁻¹ * Real.sin (bAng p q r)) =
      (Real.sin (bAng p q r) : ℂ) ^ 2 := by
    calc _ = (lam * lam⁻¹) * (Real.sin (bAng p q r) : ℂ) ^ 2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hlam0, one_mul]
  rw [div_mul_div_comm, div_mul_div_comm, mul_inv_cancel₀ hlam0, hsin2, ← sub_div,
    show (1 - (Real.sin (bAng p q r) : ℂ) ^ 2) = (Real.cos (bAng p q r) : ℂ) ^ 2 from by
      linear_combination -(cos_sq_add_sin_sq_angle p q r),
    ← sq, div_self (pow_ne_zero 2 (cos_angle_C_ne_zero p q hqodd r))]

private noncomputable def transferPrefix (p q : ℕ) (hq : 0 < q) (lam : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => transferStep p q ⟨k % q, Nat.mod_lt k hq⟩ lam * transferPrefix p q hq lam k

private lemma transferPrefix_isSU11 (p q : ℕ) (hq : 0 < q) (hqodd : Odd q) {lam : ℂ}
    (hlam : ‖lam‖ = 1) : ∀ k : ℕ, IsSU11 (transferPrefix p q hq lam k)
  | 0 => by simp [transferPrefix, IsSU11]
  | k + 1 => isSU11_mul (transferStep_isSU11 p q hqodd _ hlam)
      (transferPrefix_isSU11 p q hq hqodd hlam k)

private noncomputable def bondVec (p q : ℕ) (v : BS q) (r : Fin q) : Fin 2 → ℂ :=
  ![Real.cos (bAng p q r) * v.ofLp (r, .L) - Real.sin (bAng p q r) * v.ofLp (r, .R),
    v.ofLp (r, .R)]

private lemma blochOp_apply_coord (p q : ℕ) (hq : 0 < q) (κ : ℝ) (v : BS q) (r : Fin q)
    (ξ : Chirality) : (blochOp p q hq κ v).ofLp (r, ξ) = bW q κ (r, ξ) *
      ((inhomLocalUnitary ((p : ℝ) / q) 0 ((bEquiv hq (r, ξ)).1.1 : ℤ)).1
          (bEquiv hq (r, ξ)).2 .L * v.ofLp ((bEquiv hq (r, ξ)).1, .L) +
       (inhomLocalUnitary ((p : ℝ) / q) 0 ((bEquiv hq (r, ξ)).1.1 : ℤ)).1
          (bEquiv hq (r, ξ)).2 .R * v.ofLp ((bEquiv hq (r, ξ)).1, .R)) := by
  change ((bShiftM q hq (bW q κ) * (blochCoin p q).1).toEuclideanLin v).ofLp (r, ξ) = _
  rw [bShiftM_mul_apply]; congr 1; rcases bEquiv hq (r, ξ) with ⟨s, ζ⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s
    (fun _ _ hs' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [blochCoin, Ne.symm hs']) (by simp),
    sum_chirality]; simp [blochCoin]

private lemma blochStep_eig_coords (p q : ℕ) (hq : 0 < q) (κ : ℝ) {v : BS q} {lam : ℂ}
    (hv : blochOp p q hq κ v = lam • v) (r : Fin q) :
    (bW q κ (r, .L) * (Real.cos (bAng p q (finNext hq r)) * v.ofLp (finNext hq r, .L) -
      Real.sin (bAng p q (finNext hq r)) * v.ofLp (finNext hq r, .R)) = lam * v.ofLp (r, .L)) ∧
    (bW q κ (r, .R) * (Real.sin (bAng p q (finPrev hq r)) * v.ofLp (finPrev hq r, .L) +
      Real.cos (bAng p q (finPrev hq r)) * v.ofLp (finPrev hq r, .R)) =
        lam * v.ofLp (r, .R)) := by
  have hL := congrArg (fun x : BS q ↦ x.ofLp (r, .L)) hv
  have hR := congrArg (fun x : BS q ↦ x.ofLp (r, .R)) hv
  rw [blochOp_apply_coord] at hL hR
  simp only [bEquiv_L, bEquiv_R, inhomLocalUnitary_LL, inhomLocalUnitary_LR,
    inhomLocalUnitary_RL, inhomLocalUnitary_RR, PiLp.smul_apply, smul_eq_mul] at hL hR
  exact ⟨by linear_combination hL, by linear_combination hR⟩

private lemma transferStep_mulVec_bondVec (p q : ℕ) (hq : 0 < q) (hqodd : Odd q) (κ : ℝ)
    {v : BS q} {lam : ℂ} (hlam : ‖lam‖ = 1) (hv : blochOp p q hq κ v = lam • v) (r : Fin q) :
    transferStep p q r lam *ᵥ bondVec p q v r = if h : r.1 + 1 < q then
      bondVec p q v ⟨r.1 + 1, h⟩ else Complex.exp (Complex.I * κ) • bondVec p q v ⟨0, hq⟩ := by
  have hcosC := cos_angle_C_ne_zero p q hqodd r
  have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (by simp [hlam])
  let w : ℂ := if r.1 + 1 < q then 1 else Complex.exp (Complex.I * κ); let r' := finNext hq r
  have hw0 : w ≠ 0 := by by_cases hlt : r.1 + 1 < q <;> simp [w, hlt, Complex.exp_ne_zero]
  have hwL : bW q κ (r, .L) = w := by
    have := r.2; by_cases hlt : r.1 + 1 < q <;>
      simp [bW, w, hlt, show r.1 + 1 = q ↔ ¬ r.1 + 1 < q from by omega]
  have hwR : bW q κ (r', .R) = w⁻¹ := by
    by_cases hlt : r.1 + 1 < q
    · simp [bW, w, hlt, show r'.1 ≠ 0 by simp [r', finNext, hlt]]
    · simp [bW, w, hlt, show r'.1 = 0 by simp [r', finNext, hlt], ← Complex.exp_neg]
  have hL := (blochStep_eig_coords p q hq κ hv r).1; rw [hwL] at hL
  have hR := (blochStep_eig_coords p q hq κ hv r').2; rw [finPrev_finNext, hwR] at hR
  rw [show (if h : r.1 + 1 < q then bondVec p q v ⟨r.1 + 1, h⟩ else
      Complex.exp (Complex.I * κ) • bondVec p q v ⟨0, hq⟩) = w • bondVec p q v r' by
    by_cases hlt : r.1 + 1 < q <;> simp [hlt, w, r', finNext]]
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transferStep, bondVec,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul]
  · rw [show lam / Real.cos (bAng p q r) * (Real.cos (bAng p q r) * v.ofLp (r, .L) -
        Real.sin (bAng p q r) * v.ofLp (r, .R)) +
        lam * Real.sin (bAng p q r) / Real.cos (bAng p q r) * v.ofLp (r, .R) =
        lam * v.ofLp (r, .L) by field_simp [hcosC]; ring]
    simpa [r'] using hL.symm
  · have hR' : w * v.ofLp (r', .R) = lam⁻¹ * (Real.sin (bAng p q r) * v.ofLp (r, .L) +
        Real.cos (bAng p q r) * v.ofLp (r, .R)) := by
      calc w * v.ofLp (r', .R) = lam⁻¹ * (w * (lam * v.ofLp (r', .R))) := by field_simp [hlam0]
        _ = _ := by rw [← hR, mul_inv_cancel_left₀ hw0]
    rw [hR']; field_simp [hcosC, hlam0]
    linear_combination -(v.ofLp (r, .R) * cos_sq_add_sin_sq_angle p q r)

private lemma transferPrefix_mulVec_bondVec (p q : ℕ) (hq : 0 < q) (hqodd : Odd q) (κ : ℝ)
    {v : BS q} {lam : ℂ} (hlam : ‖lam‖ = 1) (hv : blochOp p q hq κ v = lam • v) :
    ∀ (k : ℕ) (_ : k ≤ q), transferPrefix p q hq lam k *ᵥ bondVec p q v ⟨0, hq⟩ =
      if h : k < q then bondVec p q v ⟨k, h⟩
      else Complex.exp (Complex.I * κ) • bondVec p q v ⟨0, hq⟩
  | 0, _ => by simp [hq, transferPrefix]
  | k + 1, hk => by
    have hklt : k < q := by omega
    have ih := transferPrefix_mulVec_bondVec p q hq hqodd κ hlam hv k (by omega)
    simp only [hklt, ↓reduceDIte] at ih; rw [transferPrefix, ← Matrix.mulVec_mulVec, ih]
    simpa [Nat.mod_eq_of_lt hklt] using
      transferStep_mulVec_bondVec p q hq hqodd κ hlam hv ⟨k, hklt⟩

private lemma eq_zero_of_bondVec_zero (p q : ℕ) (hq : 0 < q) (hqodd : Odd q) (κ : ℝ)
    {v : BS q} {lam : ℂ} (hlam : ‖lam‖ = 1) (hv : blochOp p q hq κ v = lam • v)
    (h0 : bondVec p q v ⟨0, hq⟩ = 0) : v = 0 := by
  have hall (r : Fin q) : bondVec p q v r = 0 := by
    have hp := transferPrefix_mulVec_bondVec p q hq hqodd κ hlam hv r.1 (by omega)
    simp only [r.2, ↓reduceDIte, Fin.eta] at hp; rw [h0, Matrix.mulVec_zero] at hp; exact hp.symm
  ext ⟨r, ξ⟩; have hr0 := hall r
  have hR : v.ofLp (r, .R) = 0 := by simpa [bondVec] using congrFun hr0 1
  have hL : v.ofLp (r, .L) = 0 := by
    have h := congrFun hr0 0
    simp only [bondVec, Matrix.cons_val_zero, Pi.zero_apply, hR, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (cos_angle_C_ne_zero p q hqodd r)
  cases ξ <;> [exact hL; exact hR]

private lemma z_sq_ne_one_of_mem_Ioo (κ : ℝ)
    (hκ : κ ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    (Complex.exp (Complex.I * κ)).im ≠ 0 ∧ (Complex.exp (Complex.I * κ)) ^ 2 ≠ 1 := by
  have hsin : Real.sin κ ≠ 0 := by
    rcases hκ with ⟨h0, hpi⟩ | ⟨hpi, h2pi⟩
    · exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    · rw [show Real.sin κ = -Real.sin (κ - Real.pi) by simp, neg_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have him0 : (Complex.exp (Complex.I * κ)).im ≠ 0 := by
    rwa [mul_comm, Complex.exp_ofReal_mul_I_im]
  exact ⟨him0, fun hsq ↦ by rcases sq_eq_one_iff.mp hsq with h | h <;> exact him0 (by simp [h])⟩

private lemma linearDependent_of_det_one_eig {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det = 1) {z : ℂ} (hz2 : z ^ 2 ≠ 1) {X₁ X₂ : Fin 2 → ℂ}
    (h₁ : M *ᵥ X₁ = z • X₁) (h₂ : M *ᵥ X₂ = z • X₂) :
    ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • X₁ + c₂ • X₂ = 0 := by
  by_cases hd : X₁ 0 * X₂ 1 - X₂ 0 * X₁ 1 = 0
  · by_cases hx0 : X₁ 0 ≠ 0
    · exact ⟨X₂ 0, -X₁ 0, Or.inr (neg_ne_zero.mpr hx0),
        funext (Fin.forall_fin_two.mpr ⟨by dsimp; ring, by dsimp; linear_combination -hd⟩)⟩
    · by_cases hx1 : X₁ 1 ≠ 0
      · exact ⟨X₂ 1, -X₁ 1, Or.inr (neg_ne_zero.mpr hx1),
          funext (Fin.forall_fin_two.mpr ⟨by dsimp; linear_combination hd, by dsimp; ring⟩)⟩
      · exact ⟨1, 0, Or.inl one_ne_zero, funext (Fin.forall_fin_two.mpr
          ⟨by simp [not_not.mp hx0], by simp [not_not.mp hx1]⟩)⟩
  · exfalso; apply hz2; let A := M - z • 1
    have hA i : A i 0 = 0 ∧ A i 1 = 0 := by
      have hk (X) (hX : M *ᵥ X = z • X) : A i 0 * X 0 + A i 1 * X 1 = 0 := by
        have hAX : A *ᵥ X = 0 := by simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec, hX]
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAX i
      exact ⟨(mul_eq_zero.mp (show (X₁ 0 * X₂ 1 - X₂ 0 * X₁ 1) * A i 0 = 0 by
          linear_combination X₂ 1 * hk X₁ h₁ - X₁ 1 * hk X₂ h₂)).resolve_left hd,
        (mul_eq_zero.mp (show (X₁ 0 * X₂ 1 - X₂ 0 * X₁ 1) * A i 1 = 0 by
          linear_combination -X₂ 0 * hk X₁ h₁ + X₁ 0 * hk X₂ h₂)).resolve_left hd⟩
    have hM : M = z • 1 := sub_eq_zero.mp (Matrix.ext fun i j ↦ by
      fin_cases j <;> [exact (hA i).1; exact (hA i).2])
    rw [← hdet, hM]; simp [pow_two]

private lemma su11_eigenvector_norm_sq_ne {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : ‖z‖ = 1) (hzim : z.im ≠ 0) {X : Fin 2 → ℂ} (hX0 : X ≠ 0)
    (hMX : M *ᵥ X = z • X) : ‖X 0‖ ^ 2 ≠ ‖X 1‖ ^ 2 := by
  intro heq
  have hx0_ne : X 0 ≠ 0 := fun h0 ↦ hX0 (funext (Fin.forall_fin_two.mpr ⟨h0,
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← heq, h0]; simp))⟩))
  have hx1_ne : X 1 ≠ 0 := fun h1 ↦ hX0 (funext (Fin.forall_fin_two.mpr
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq, h1]; simp)), h1⟩))
  rcases hM with ⟨hM10, hM11, hMdet⟩; set a := M 0 0; set b := M 0 1
  have hab : star a * a - star b * b = 1 := by
    rw [Matrix.det_fin_two] at hMdet; simpa [a, b, hM10, hM11, mul_comm] using hMdet
  have hrow0 : (z - a) * X 0 = b * X 1 := by
    have h0 := congrFun hMX 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
    linear_combination -h0
  have hrow1 : (z - star a) * X 1 = star b * X 0 := by
    have h1 := congrFun hMX 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, hM11, Pi.smul_apply,
      smul_eq_mul] at h1; linear_combination -h1
  have hnorm_za : ‖z - a‖ ^ 2 = ‖b‖ ^ 2 := by
    have hns : ‖(z - a) * X 0‖ ^ 2 = ‖b * X 1‖ ^ 2 := by rw [hrow0]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, heq] at hns
    exact mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hx1_ne)).ne' hns
  have hchar : (z - a) * (z - star a) = b * star b :=
    mul_right_cancel₀ (mul_ne_zero hx0_ne hx1_ne)
      (by linear_combination congrArg₂ (· * ·) hrow0 hrow1)
  have hz_star : z * star z = 1 := by rw [mul_comm, star_mul_self_eq, hz]; norm_num
  have hre_eq : a.re = z.re := by
    have hm := congrArg (· * star z) (show z ^ 2 - (a + star a) * z + 1 = 0 by
      linear_combination hchar - hab)
    simp only [zero_mul] at hm
    have hre := congrArg Complex.re (show z + star z = a + star a by
      linear_combination hm - (z - a - star a) * hz_star)
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at hre; linarith
  have hnsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hab_norm : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := by
    rw [star_mul_self_eq, star_mul_self_eq] at hab; exact_mod_cast hab
  have him_eq : a.im = z.im := by
    have hza : ‖z - a‖ ^ 2 = (z.im - a.im) ^ 2 := by
      simpa [Complex.sub_re, Complex.sub_im, hre_eq] using hnsq (z - a)
    have ha2 := hnsq a; rw [hre_eq] at ha2
    have h2 : 2 * z.im * (z.im - a.im) = 0 := by
      linarith [hnorm_za, hab_norm, ha2, hnsq z, hza, show ‖z‖ ^ 2 = 1 by rw [hz, one_pow]]
    linarith [(mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hzim)]
  have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [← hnorm_za, Complex.ext hre_eq him_eq, sub_self, norm_zero, sq, mul_zero]))
  rw [hb0, star_zero, zero_mul, ← Complex.ext hre_eq him_eq] at hrow1
  have hzz : z - star z = 0 := by
    rw [← Complex.ext hre_eq him_eq]; exact (mul_eq_zero.mp hrow1).resolve_right hx1_ne
  exact hzim (by have := congrArg Complex.im hzz; simp at this; linarith)

private lemma blochOp_simple_and_vel_ne_zero (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (κ : ℝ)
    (hκ : κ ∈ Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    ∃ (b : OrthonormalBasis (Fin (2 * q)) ℂ (BS q)) (lam : Fin (2 * q) → ℂ),
      (∀ j, blochOp p q (by omega) κ (b j) = lam j • b j) ∧ (∀ j, ‖lam j‖ = 1) ∧
      (∀ j l, j ≠ l → lam j ≠ lam l) ∧
      (∀ j, ‖(b j).ofLp (⟨q - 1, by omega⟩, .L)‖ ^ 2 -
        ‖(b j).ofLp (⟨0, by omega⟩, .R)‖ ^ 2 ≠ 0) := by
  have hq : 0 < q := by omega
  let U := blochOp p q hq κ
  have : IsStarNormal (U : BS q →ₗ[ℂ] BS q) := ⟨by
    change star (U : BS q →ₗ[ℂ] BS q) * _ = _ * star _
    rw [LinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_coe_eq_symm]; ext x; simp⟩
  have hcard : Fintype.card (Fin (2 * q)) = Module.finrank ℂ (BS q) := by
    have hch : Fintype.card Chirality = 2 := by
      change (Finset.univ : Finset Chirality).card = 2
      rw [show (Finset.univ : Finset Chirality) = {.L, .R} by ext x; cases x <;> simp,
        Finset.card_pair (by decide)]
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hch]; ring
  obtain ⟨b, lam, heig'⟩ :=
    LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal (U : BS q →ₗ[ℂ] BS q) hcard
  have heig (j : Fin (2 * q)) : U (b j) = lam j • b j := heig' j
  have hnorm (j : Fin (2 * q)) : ‖lam j‖ = 1 := by
    have h1 := U.norm_map (b j); rwa [heig j, norm_smul, b.orthonormal.1 j, mul_one] at h1
  obtain ⟨hzim, hz2⟩ := z_sq_ne_one_of_mem_Ioo κ hκ
  have hz_norm : ‖Complex.exp (Complex.I * κ)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine ⟨b, lam, heig, hnorm, ?_, ?_⟩
  · intro j l hjl hlam
    have hM := transferPrefix_isSU11 p q hq hqodd (hnorm j) q
    have hX₁ := transferPrefix_mulVec_bondVec p q hq hqodd κ (hnorm j) (heig j) q le_rfl
    have hX₂ := transferPrefix_mulVec_bondVec p q hq hqodd κ (hnorm j)
      (by rw [hlam]; exact heig l) q le_rfl
    simp only [lt_self_iff_false, ↓reduceDIte] at hX₁ hX₂
    obtain ⟨c₁, c₂, hne, hlin⟩ := linearDependent_of_det_one_eig hM.2.2 hz2 hX₁ hX₂
    have hlin' : bondVec p q (c₁ • b j + c₂ • b l) ⟨0, hq⟩ = 0 := by
      rw [show bondVec p q (c₁ • b j + c₂ • b l) ⟨0, hq⟩ =
          c₁ • bondVec p q (b j) ⟨0, hq⟩ + c₂ • bondVec p q (b l) ⟨0, hq⟩ from
        funext (Fin.forall_fin_two.mpr ⟨by simp [bondVec]; ring, by simp [bondVec]⟩)]
      exact hlin
    have hcomb0 := eq_zero_of_bondVec_zero p q hq hqodd κ (hnorm j) (by
      rw [map_add, map_smul, map_smul, heig j, heig l, ← hlam, smul_add, smul_comm c₁,
        smul_comm c₂]) hlin'
    have hrel := Fintype.linearIndependent_iff.mp b.orthonormal.linearIndependent
      (fun i ↦ if i = j then c₁ else if i = l then c₂ else 0) (by
        rw [Finset.sum_eq_add j l hjl (fun _ _ hi ↦ by simp [hi.1, hi.2]) (by simp) (by simp)]
        simp [hjl.symm, hcomb0])
    rcases hne with hc1 | hc2 <;>
      [exact hc1 (by simpa using hrel j); exact hc2 (by simpa [hjl.symm] using hrel l)]
  · intro j
    have hM := transferPrefix_isSU11 p q hq hqodd (hnorm j) q
    have hX := transferPrefix_mulVec_bondVec p q hq hqodd κ (hnorm j) (heig j) q le_rfl
    simp only [lt_self_iff_false, ↓reduceDIte] at hX
    have hX0 : bondVec p q (b j) ⟨0, hq⟩ ≠ 0 := fun h0 ↦ by
      have hbn : ‖b j‖ = 1 := b.orthonormal.1 j
      simp [eq_zero_of_bondVec_zero p q hq hqodd κ (hnorm j) (heig j) h0] at hbn
    have hsu := su11_eigenvector_norm_sq_ne hM hz_norm hzim hX0 hX
    have hlast : Complex.exp (Complex.I * κ) * (bondVec p q (b j) ⟨0, hq⟩) 0 =
        lam j * (b j).ofLp (⟨q - 1, by omega⟩, .L) := by
      have hL := (blochStep_eig_coords p q hq κ (heig j) ⟨q - 1, by omega⟩).1
      simpa [bW, show q - 1 + 1 = q by omega, show finNext hq ⟨q - 1, by omega⟩ = ⟨0, hq⟩ by
        ext; simp [finNext, show ¬ (q - 1 + 1 < q) by omega], bondVec] using hL
    have hnormL : ‖(bondVec p q (b j) ⟨0, hq⟩) 0‖ = ‖(b j).ofLp (⟨q - 1, by omega⟩, .L)‖ := by
      simpa [norm_mul, hz_norm, hnorm j] using congrArg norm hlast
    rw [hnormL, show (bondVec p q (b j) ⟨0, hq⟩) 1 = (b j).ofLp (⟨0, hq⟩, .R) by simp [bondVec]]
      at hsu
    exact sub_ne_zero.mpr hsu

/-! ### 4. First-order eigenvalue perturbation -/

private noncomputable def vecVel {q : ℕ} (hq : 0 < q) (v : BS q) : ℝ :=
  ‖v.ofLp (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩, .L)‖ ^ 2 - ‖v.ofLp (⟨0, hq⟩, .R)‖ ^ 2

private lemma norm_cexp_I_mul_sub_one_sub_I_mul_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 3 * x ^ 2 := by
  have hxn : ‖Complex.I * (x : ℂ)‖ = |x| := by simp [Complex.norm_real]
  by_cases hx : |x| ≤ 1
  · have hb := Complex.exp_bound (by simpa [hxn] : ‖Complex.I * (x : ℂ)‖ ≤ 1) (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, div_one, hxn] at hb
    norm_num at hb
    exact (le_of_eq (by congr 1; ring)).trans (hb.trans (by nlinarith [sq_nonneg x, sq_abs x]))
  · push Not at hx; have h1 := norm_sub_le (Complex.exp (Complex.I * x) - 1) (Complex.I * x)
    have h2 := norm_sub_le (Complex.exp (Complex.I * x)) 1
    have he : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    nlinarith [hx.le, sq_abs x, norm_one (α := ℂ), hxn]

private noncomputable def bWD (q : ℕ) (κ : ℝ) (i : Fin q × Chirality) : ℂ :=
  match i.2 with
  | .L => if i.1.1 + 1 = q then Complex.I * Complex.exp (Complex.I * κ) else 0
  | .R => if i.1.1 = 0 then -Complex.I * Complex.exp (-Complex.I * κ) else 0

private noncomputable def blochOpDeriv (p q : ℕ) (hq : 0 < q) (κ : ℝ) : BS q →ₗ[ℂ] BS q :=
  (bShiftM q hq (bWD q κ) * (blochCoin p q).1).toEuclideanLin

private lemma norm_shiftMat_mul_coin_le (p q : ℕ) (hq : 0 < q) (W : Fin q × Chirality → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ i, ‖W i‖ ≤ C) (x : BS q) :
    ‖(bShiftM q hq W * (blochCoin p q).1).toEuclideanLin x‖ ≤ C * ‖x‖ := by
  set y := (blochCoin p q).1.toEuclideanLin x
  have hsq : ‖(bShiftM q hq W * (blochCoin p q).1).toEuclideanLin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [bShiftM_mul_apply, norm_mul, mul_pow]
    calc ∑ i, ‖W i‖ ^ 2 * ‖y.ofLp (bEquiv hq i)‖ ^ 2
        ≤ ∑ i, C ^ 2 * ‖y.ofLp (bEquiv hq i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by gcongr; exact hW i
      _ = C ^ 2 * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum, Equiv.sum_comp (bEquiv hq) fun j ↦ ‖y.ofLp j‖ ^ 2,
            ← EuclideanSpace.norm_sq_eq,
            show ‖y‖ = ‖x‖ from (unitaryToLIE (blochCoin p q)).norm_map x]
  nlinarith [norm_nonneg ((bShiftM q hq W * (blochCoin p q).1).toEuclideanLin x),
    mul_nonneg hC (norm_nonneg x)]

private lemma norm_blochOp_sub_taylor_le (p q : ℕ) (hq : 0 < q) (κ h : ℝ) (x : BS q) :
    ‖blochOp p q hq (κ + h) x - blochOp p q hq κ x -
      (h : ℂ) • blochOpDeriv p q hq κ x‖ ≤ 3 * h ^ 2 * ‖x‖ := by
  let W i := bW q (κ + h) i - bW q κ i - (h : ℂ) * bWD q κ i
  have heq : blochOp p q hq (κ + h) x - blochOp p q hq κ x - (h : ℂ) • blochOpDeriv p q hq κ x =
      (bShiftM q hq W * (blochCoin p q).1).toEuclideanLin x := by
    have hmat : bShiftM q hq (bW q (κ + h)) - bShiftM q hq (bW q κ) -
        (h : ℂ) • bShiftM q hq (bWD q κ) = bShiftM q hq W := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, bShiftM, W]
      split_ifs <;> ring
    change (bShiftM q hq (bW q (κ + h)) * (blochCoin p q).1).toEuclideanLin x -
      (bShiftM q hq (bW q κ) * (blochCoin p q).1).toEuclideanLin x -
      (h : ℂ) • (bShiftM q hq (bWD q κ) * (blochCoin p q).1).toEuclideanLin x = _
    simp only [← hmat, Matrix.sub_mul, Matrix.smul_mul, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply]
  rw [heq]
  refine norm_shiftMat_mul_coin_le p q hq W (3 * h ^ 2) (by positivity) (fun ⟨_, ξ⟩ ↦ ?_) x
  have hexp (c : ℝ) : ‖Complex.exp (Complex.I * c * (κ + h : ℝ)) -
      Complex.exp (Complex.I * c * κ) -
      h * (Complex.I * c * Complex.exp (Complex.I * c * κ))‖ ≤ 3 * (c * h) ^ 2 := by
    rw [show Complex.exp (Complex.I * c * (κ + h : ℝ)) - Complex.exp (Complex.I * c * κ) -
        h * (Complex.I * c * Complex.exp (Complex.I * c * κ)) =
          Complex.exp (Complex.I * c * κ) *
            (Complex.exp (Complex.I * (c * h : ℝ)) - 1 - Complex.I * (c * h : ℝ)) by
      rw [show Complex.I * c * (κ + h : ℝ) = Complex.I * c * κ + Complex.I * (c * h : ℝ) by
        push_cast; ring, Complex.exp_add]; push_cast; ring,
      norm_mul, show Complex.I * c * κ = ((c * κ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_cexp_I_mul_sub_one_sub_I_mul_le (c * h)
  cases ξ <;> simp only [W, bW, bWD] <;> split_ifs
  · simpa using hexp 1
  · simpa using (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)
  · simpa [show Complex.I * ((-1 : ℝ) : ℂ) = -Complex.I by simp] using hexp (-1)
  · simpa using (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)

private lemma inner_eigenvector_blochOpDeriv (p q : ℕ) (hq : 0 < q) (κ : ℝ) {v : BS q}
    {lam : ℂ} (hv : blochOp p q hq κ v = lam • v) :
    inner ℂ v (blochOpDeriv p q hq κ v) = Complex.I * lam * (vecVel hq v : ℂ) := by
  set w := (blochCoin p q).1.toEuclideanLin v
  have hshift i : bW q κ i * w.ofLp (bEquiv hq i) = lam * v.ofLp i := by
    have hi := congrArg (fun x : BS q ↦ x.ofLp i) hv
    change ((bShiftM q hq (bW q κ) * (blochCoin p q).1).toEuclideanLin v).ofLp i =
      lam * v.ofLp i at hi
    rwa [bShiftM_mul_apply] at hi
  have hderiv i : (blochOpDeriv p q hq κ v).ofLp i = bWD q κ i * w.ofLp (bEquiv hq i) :=
    bShiftM_mul_apply hq (bWD q κ) (blochCoin p q).1 v i
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [sum_chirality, RCLike.inner_apply, hderiv]
  have hL : (∑ r : Fin q, bWD q κ (r, .L) * w.ofLp (bEquiv hq (r, .L)) *
        (starRingEnd ℂ) (v.ofLp (r, .L))) =
      Complex.I * lam * ((‖v.ofLp (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩, .L)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
      (fun r _ hr ↦ by simp [bWD, show r.1 + 1 ≠ q from fun h ↦ hr (Fin.ext (by dsimp; omega))])
      (by simp)]
    have hs := hshift (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩, .L)
    simp only [bW, bWD, show q - 1 + 1 = q by omega, ↓reduceIte] at hs ⊢
    rw [mul_assoc Complex.I, hs, mul_assoc Complex.I, mul_assoc lam, ← Complex.star_def,
      mul_comm (v.ofLp _), star_mul_self_eq, ← mul_assoc]
  have hR : (∑ r : Fin q, bWD q κ (r, .R) * w.ofLp (bEquiv hq (r, .R)) *
        (starRingEnd ℂ) (v.ofLp (r, .R))) =
      -Complex.I * lam * ((‖v.ofLp (⟨0, hq⟩, .R)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single ⟨0, hq⟩
      (fun r _ hr ↦ by simp [bWD, show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]) (by simp)]
    have hs := hshift (⟨0, hq⟩, .R)
    simp only [bW, bWD, ↓reduceIte] at hs ⊢
    rw [mul_assoc (-Complex.I), hs, mul_assoc (-Complex.I), mul_assoc lam, ← Complex.star_def,
      mul_comm (v.ofLp _), star_mul_self_eq, ← mul_assoc]
  rw [Finset.sum_add_distrib, hL, hR]; dsimp only [vecVel]; push_cast; ring

private lemma norm_isometry_pow_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (μ : ℂ) (hμ : 1 ≤ ‖μ‖) (w : E) :
    ∀ t : ℕ, ‖(U ^ t) w - (μ ^ t) • w‖ ≤ (t : ℝ) * ‖μ‖ ^ t * ‖U w - μ • w‖
  | 0 => by simp
  | t + 1 => by
    have ih := norm_isometry_pow_sub_smul_le U μ hμ w t
    have hdec : (U ^ (t + 1)) w - (μ ^ (t + 1)) • w =
        U ((U ^ t) w - (μ ^ t) • w) + (μ ^ t) • (U w - μ • w) := by
      rw [pow_succ', pow_succ']; change U ((U ^ t) w) - (μ * μ ^ t) • w = _
      simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm μ (μ ^ t)]; abel
    have hle : ‖μ‖ ^ t ≤ ‖μ‖ ^ (t + 1) :=
      pow_succ ‖μ‖ t ▸ le_mul_of_one_le_right (pow_nonneg (norm_nonneg μ) t) hμ
    calc ‖(U ^ (t + 1)) w - (μ ^ (t + 1)) • w‖
        ≤ ‖U ((U ^ t) w - (μ ^ t) • w)‖ + ‖(μ ^ t) • (U w - μ • w)‖ := hdec ▸ norm_add_le _ _
      _ ≤ (t : ℝ) * ‖μ‖ ^ t * ‖U w - μ • w‖ + ‖μ‖ ^ t * ‖U w - μ • w‖ := by
          rw [U.norm_map, norm_smul, norm_pow]; gcongr
      _ = ((t + 1 : ℕ) : ℝ) * ‖μ‖ ^ t * ‖U w - μ • w‖ := by push_cast; ring
      _ ≤ ((t + 1 : ℕ) : ℝ) * ‖μ‖ ^ (t + 1) * ‖U w - μ • w‖ := by gcongr

private lemma tendsto_blochOp_eigvec_pert (p q : ℕ) (hq : 0 < q) (κ u : ℝ)
    (b : OrthonormalBasis (Fin (2 * q)) ℂ (BS q)) (lam : Fin (2 * q) → ℂ)
    (heig : ∀ j, blochOp p q hq κ (b j) = lam j • b j) (hnorm : ∀ j, ‖lam j‖ = 1)
    (hdistinct : ∀ j l, j ≠ l → lam j ≠ lam l) (j : Fin (2 * q)) :
    Tendsto (fun t : ℕ ↦ (blochOp p q hq (κ - u / t) ^ t) (b j) -
        ((lam j * (1 + Complex.I * (-u / t : ℝ) * vecVel hq (b j))) ^ t) • b j) atTop (𝓝 0) := by
  let U := blochOp p q hq; let D := blochOpDeriv p q hq κ; let s := vecVel hq (b j)
  let δ := ∑ l ∈ Finset.univ.erase j, (inner ℂ (b l) (D (b j)) / (lam j - lam l)) • b l
  let μ (h : ℝ) : ℂ := lam j * (1 + Complex.I * h * s)
  let C := 3 * (1 + ‖δ‖) + ‖D δ - (Complex.I * lam j * (s : ℂ)) • δ‖
  let B := Real.exp ((u * s) ^ 2) * (C * u ^ 2 + |u| * ‖δ‖) + |u| * ‖δ‖
  have hU' : D (b j) = (Complex.I * lam j * (s : ℂ)) • b j +
      ∑ l ∈ Finset.univ.erase j, inner ℂ (b l) (D (b j)) • b l := by
    conv_lhs => rw [← b.sum_repr' (D (b j))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      inner_eigenvector_blochOpDeriv _ _ _ _ (heig j)]
  have hδeig : U κ δ = lam j • δ - ∑ l ∈ Finset.univ.erase j, inner ℂ (b l) (D (b j)) • b l := by
    refine eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ?_)
    simp only [δ, U, map_sum, map_smul, heig, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hjl := sub_ne_zero.mpr (hdistinct j l (Finset.ne_of_mem_erase hl).symm)
    simp only [smul_smul, ← add_smul, ← sub_smul]
    rw [show inner ℂ (b l) (D (b j)) / (lam j - lam l) * lam l + inner ℂ (b l) (D (b j)) -
        lam j * (inner ℂ (b l) (D (b j)) / (lam j - lam l)) =
        inner ℂ (b l) (D (b j)) * (1 - (lam j - lam l) / (lam j - lam l)) by ring,
      div_self hjl, sub_self, mul_zero, zero_smul]
  have h1step (h : ℝ) (hh : |h| ≤ 1) :
      ‖U (κ + h) (b j + (h : ℂ) • δ) - μ h • (b j + (h : ℂ) • δ)‖ ≤ C * h ^ 2 := by
    let w := b j + (h : ℂ) • δ
    have hw_norm : ‖w‖ ≤ 1 + ‖δ‖ := (norm_add_le _ _).trans (by
      rw [b.orthonormal.1 j, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg δ])
    have htot : U (κ + h) w - μ h • w = (U (κ + h) w - U κ w - (h : ℂ) • D w) +
        (h : ℂ) ^ 2 • (D δ - (Complex.I * lam j * (s : ℂ)) • δ) := by
      have hcancel : U κ w + (h : ℂ) • D (b j) - μ h • w =
          -((h : ℂ) ^ 2 • ((Complex.I * lam j * (s : ℂ)) • δ)) := by
        have hUw : U κ w = lam j • b j + (h : ℂ) • U κ δ := by
          simp only [w, U, map_add, map_smul, heig j]
        have hμs : μ h = lam j + (h : ℂ) * (Complex.I * lam j * (s : ℂ)) := by simp only [μ]; ring
        rw [hUw, hμs, hU', hδeig]; ext i; dsimp only [w]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [show (h : ℂ) • D w = (h : ℂ) • D (b j) + (h : ℂ) ^ 2 • D δ by
        simp only [w, map_add, map_smul, smul_add, smul_smul, ← pow_two],
        smul_sub, sub_eq_add_neg _ ((h : ℂ) ^ 2 • _), ← hcancel]; abel
    calc ‖U (κ + h) w - μ h • w‖
        ≤ ‖U (κ + h) w - U κ w - (h : ℂ) • D w‖ +
            ‖(h : ℂ) ^ 2 • (D δ - (Complex.I * lam j * (s : ℂ)) • δ)‖ := htot ▸ norm_add_le _ _
      _ ≤ 3 * h ^ 2 * (1 + ‖δ‖) + h ^ 2 * ‖D δ - (Complex.I * lam j * (s : ℂ)) • δ‖ := by
          gcongr
          · exact (norm_blochOp_sub_taylor_le p q hq κ h w).trans (by gcongr)
          · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = C * h ^ 2 := by simp only [C]; ring
  have hbound : ∀ᶠ t : ℕ in atTop,
      ‖(U (κ - u / t) ^ t) (b j) - (μ (-u / t) ^ t) • b j‖ ≤ B / t := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |u| + 1)] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast le_trans (by omega) ht
    have htpos : (0 : ℝ) < t := by linarith
    have hht : |-u / (t : ℝ)| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos htpos, div_le_one htpos]
      exact (Nat.le_ceil |u|).trans (by exact_mod_cast le_trans (Nat.le_succ _) ht)
    have hμ_sq : ‖μ (-u / t)‖ ^ 2 = 1 + (u * s / t) ^ 2 := by
      dsimp only [μ]
      rw [norm_mul, hnorm j, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [show ((-u / (t : ℝ) : ℝ) : ℂ) = -((u / t : ℝ) : ℂ) by push_cast; ring]; ring
    have hμ_ge : 1 ≤ ‖μ (-u / t)‖ := by
      nlinarith [hμ_sq, sq_nonneg (u * s / t), norm_nonneg (μ (-u / t))]
    have hμ_pow : ‖μ (-u / t)‖ ^ t ≤ Real.exp ((u * s) ^ 2) := by
      have h4 : (t : ℝ) * (u * s / t) ^ 2 ≤ (u * s) ^ 2 := by
        rw [div_pow, ← mul_div_assoc, mul_comm (t : ℝ), sq (t : ℝ), ← div_div,
          mul_div_cancel_right₀ _ htpos.ne']; exact div_le_self (sq_nonneg _) ht1
      calc ‖μ (-u / t)‖ ^ t ≤ (‖μ (-u / t)‖ ^ 2) ^ t :=
            pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [hμ_ge]) t
        _ ≤ Real.exp ((u * s / t) ^ 2) ^ t := pow_le_pow_left₀ (by positivity)
            (by rw [hμ_sq]; linarith [Real.add_one_le_exp ((u * s / t) ^ 2)]) t
        _ ≤ Real.exp ((u * s) ^ 2) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr h4
    let w := b j + ((-u / (t : ℝ) : ℝ) : ℂ) • δ
    have hw_diff : ‖b j - w‖ = |u| * ‖δ‖ / t := by
      simp only [w, sub_add_cancel_left, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos htpos, abs_neg]; ring
    have hstep1 : ‖U (κ - u / t) w - μ (-u / t) • w‖ ≤ C * (-u / (t : ℝ)) ^ 2 := by
      rw [show κ - u / (t : ℝ) = κ + (-u / t) by ring]; exact h1step (-u / t) hht
    have hpow : ‖(U (κ - u / t) ^ t) w - (μ (-u / t) ^ t) • w‖ ≤
        (t : ℝ) * Real.exp ((u * s) ^ 2) * (C * (-u / (t : ℝ)) ^ 2) := by
      have hC0 : 0 ≤ C := by positivity
      exact (norm_isometry_pow_sub_smul_le (U (κ - u / t)) (μ (-u / t)) hμ_ge w t).trans
        (by gcongr)
    have hsum : (U (κ - u / t) ^ t) (b j) - (μ (-u / t) ^ t) • b j =
        (U (κ - u / t) ^ t) (b j - w) + ((U (κ - u / t) ^ t) w - (μ (-u / t) ^ t) • w) +
          (μ (-u / t) ^ t) • (w - b j) := by simp only [map_sub, smul_sub]; abel
    calc ‖(U (κ - u / t) ^ t) (b j) - (μ (-u / t) ^ t) • b j‖
        ≤ ‖(U (κ - u / t) ^ t) (b j - w)‖ + ‖(U (κ - u / t) ^ t) w - (μ (-u / t) ^ t) • w‖ +
            ‖(μ (-u / t) ^ t) • (w - b j)‖ :=
          hsum ▸ (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ |u| * ‖δ‖ / t + (t : ℝ) * Real.exp ((u * s) ^ 2) * (C * (-u / (t : ℝ)) ^ 2) +
            Real.exp ((u * s) ^ 2) * (|u| * ‖δ‖ / t) := by
          rw [(U (κ - u / t) ^ t).norm_map, norm_smul, norm_pow, norm_sub_rev w, hw_diff]; gcongr
      _ = B / t := by simp only [B]; field_simp [htpos.ne']; ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))

private lemma tendsto_inner_blochOp_pow (p q : ℕ) (hq : 0 < q) (φ : CoinHilbert) (κ u : ℝ)
    (b : OrthonormalBasis (Fin (2 * q)) ℂ (BS q)) (lam : Fin (2 * q) → ℂ)
    (heig : ∀ j, blochOp p q hq κ (b j) = lam j • b j) (hnorm : ∀ j, ‖lam j‖ = 1)
    (hdistinct : ∀ j l, j ≠ l → lam j ≠ lam l) :
    Tendsto (fun t : ℕ ↦ inner ℂ ((blochOp p q hq κ ^ t) (zakOrigin q φ))
        ((blochOp p q hq (κ - u / t) ^ t) (zakOrigin q φ))) atTop
      (𝓝 (∑ j : Fin (2 * q), ((‖inner ℂ (b j) (zakOrigin q φ)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * u * (vecVel hq (b j) : ℂ)))) := by
  let U := blochOp p q hq; let Φ₀ := zakOrigin q φ
  let μ (j : Fin (2 * q)) (h : ℝ) : ℂ := lam j * (1 + Complex.I * h * vecVel hq (b j))
  let Ψ (t : ℕ) := ∑ j : Fin (2 * q), (inner ℂ (b j) Φ₀ * μ j (-u / t) ^ t) • b j
  have hΨ_diff : Tendsto (fun t : ℕ ↦ (U (κ - u / t) ^ t) Φ₀ - Ψ t) atTop (𝓝 0) := by
    have hsum_diff (t : ℕ) : (U (κ - u / t) ^ t) Φ₀ - Ψ t = ∑ j : Fin (2 * q),
        inner ℂ (b j) Φ₀ • ((U (κ - u / t) ^ t) (b j) - (μ j (-u / t) ^ t) • b j) := by
      conv_lhs => lhs; rw [← b.sum_repr' Φ₀, map_sum]
      simp only [Ψ, map_smul, ← Finset.sum_sub_distrib, smul_sub, smul_smul]
    simp_rw [hsum_diff]; rw [show (0 : BS q) = ∑ _j : Fin (2 * q), 0 by simp]
    exact tendsto_finsetSum _ fun j _ ↦ by
      simpa [μ, smul_zero] using Tendsto.const_smul
        (tendsto_blochOp_eigvec_pert p q hq κ u b lam heig hnorm hdistinct j) (inner ℂ (b j) Φ₀)
  have hinner_diff : Tendsto (fun t : ℕ ↦ inner ℂ ((U κ ^ t) Φ₀) ((U (κ - u / t) ^ t) Φ₀) -
      inner ℂ ((U κ ^ t) Φ₀) (Ψ t)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun t : ℕ ↦ ‖Φ₀‖ * ‖(U (κ - u / t) ^ t) Φ₀ - Ψ t‖)
        (fun _ ↦ norm_nonneg _)
        (fun t ↦ by
          rw [← inner_sub_right]
          simpa [(U κ ^ t).norm_map] using
            norm_inner_le_norm ((U κ ^ t) Φ₀) ((U (κ - u / t) ^ t) Φ₀ - Ψ t))
        (by
          simpa [mul_zero] using
            Tendsto.const_mul ‖Φ₀‖ (tendsto_zero_iff_norm_tendsto_zero.mp hΨ_diff)))
  have hpow_eig (n : ℕ) (j : Fin (2 * q)) : (U κ ^ n) (b j) = (lam j ^ n) • b j := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ']; change U κ ((U κ ^ k) (b j)) = _; rw [ih, map_smul]
                   dsimp [U]; rw [heig j, smul_smul, ← pow_succ]
  have hinner_Ψ (t : ℕ) : inner ℂ ((U κ ^ t) Φ₀) (Ψ t) = ∑ j : Fin (2 * q),
      ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) * (1 + (-Complex.I * u * vecVel hq (b j)) / t) ^ t := by
    have hleft : (U κ ^ t) Φ₀ = ∑ j : Fin (2 * q), (inner ℂ (b j) Φ₀ * lam j ^ t) • b j := by
      conv_lhs => rw [← b.sum_repr' Φ₀, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hpow_eig t j, smul_smul]
    rw [hleft, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Ψ, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [orthonormal_iff_ite.mp b.orthonormal j l, hlj.symm]) (by simp)]
    simp only [orthonormal_iff_ite.mp b.orthonormal j j, ↓reduceIte, mul_one]
    have hlam_sq : (starRingEnd ℂ) (lam j ^ t) * lam j ^ t = 1 := by
      rw [← Complex.star_def, star_mul_self_eq, norm_pow, hnorm j, one_pow]; norm_num
    have hc_sq : (starRingEnd ℂ) (inner ℂ (b j) Φ₀) * inner ℂ (b j) Φ₀ =
        ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.star_def, star_mul_self_eq]
    rw [show μ j (-u / t) ^ t = lam j ^ t * (1 + (-Complex.I * u * vecVel hq (b j)) / t) ^ t by
      simp only [μ, ← mul_pow]; congr 1
      rw [show ((-u / (t : ℝ) : ℝ) : ℂ) = -(u : ℂ) / t by push_cast; rfl]; ring, map_mul]
    calc _ = ((starRingEnd ℂ) (inner ℂ (b j) Φ₀) * inner ℂ (b j) Φ₀) *
            ((starRingEnd ℂ) (lam j ^ t) * lam j ^ t) *
            (1 + (-Complex.I * u * vecVel hq (b j)) / t) ^ t := by ring
      _ = _ := by rw [hc_sq, hlam_sq, mul_one]
  have hlim_Ψ : Tendsto (fun t : ℕ ↦ inner ℂ ((U κ ^ t) Φ₀) (Ψ t)) atTop
      (𝓝 (∑ j : Fin (2 * q), ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * u * (vecVel hq (b j) : ℂ)))) := by
    simp_rw [hinner_Ψ]
    exact tendsto_finsetSum _ fun j _ ↦
      Tendsto.const_mul _ (Complex.tendsto_one_add_div_pow_exp _)
  simpa [U, Φ₀] using hinner_diff.add hlim_Ψ

/-! ### 5. Fejér-kernel Fourier inversion and ballistic lower bound -/

private lemma continuous_blochOp_pow_comp {α : Type*} [TopologicalSpace α] (p q : ℕ) (hq : 0 < q)
    (t : ℕ) {f : α → ℝ} (hf : Continuous f) (Φ₀ : BS q) :
    Continuous (fun x : α ↦ (blochOp p q hq (f x) ^ t) Φ₀) := by
  have hstep {g : α → BS q} (hg : Continuous g) :
      Continuous (fun x : α ↦ blochOp p q hq (f x) (g x)) := by
    refine (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin q × Chirality ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun ⟨r, ξ⟩ ↦ ?_)
    change Continuous fun x ↦ (blochOp p q hq (f x) (g x)).ofLp (r, ξ)
    simp_rw [blochOp_apply_coord]
    have hw : Continuous (fun κ : ℝ ↦ bW q κ (r, ξ)) := by
      cases ξ <;> simp only [bW] <;> split_ifs <;> fun_prop
    exact (hw.comp hf).mul ((continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp hg)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp hg)))
  induction t with
  | zero => simpa using (continuous_const : Continuous (fun _ : α ↦ Φ₀))
  | succ _ ih => simpa [pow_succ'] using hstep ih

private noncomputable def fejerTent (S u : ℝ) : ℝ := max 0 (1 - |u| / S)

private lemma abs_fejerTent_le_one {S : ℝ} (hS : 0 < S) (u : ℝ) : |fejerTent S u| ≤ 1 :=
  (abs_of_nonneg (le_max_left (0 : ℝ) (1 - |u| / S))).symm ▸
    max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg u) hS.le))

private lemma intervalIntegrable_fejer (S a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    IntervalIntegrable (fun u : ℝ ↦ (fejerTent S u : ℂ) * f u) volume a b :=
  ((Complex.ofRealCLM.continuous.comp
    (continuous_const.max (continuous_const.sub (continuous_abs.div_const S)))).mul
    hf).intervalIntegrable a b

private lemma fejerTent_integral {S : ℝ} (hS : 0 < S) (a : ℝ) :
    ((S : ℂ)⁻¹) * ∫ u in (-S)..S, (fejerTent S u : ℂ) * Complex.exp (Complex.I * (a : ℂ) * u) =
      ((Real.sinc (S * a / 2) ^ 2 : ℝ) : ℂ) := by
  have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hi x y := intervalIntegrable_fejer S x y (f := fun u ↦ Complex.exp (Complex.I * a * u))
    (by fun_prop)
  have hsplit : (∫ u in (-S)..S, (fejerTent S u : ℂ) * Complex.exp (Complex.I * a * u)) =
      (∫ u in (-S)..0, (1 + (1 : ℂ) * u / S) * Complex.exp (Complex.I * a * u)) +
      (∫ u in (0 : ℝ)..S, (1 + (-1 : ℂ) * u / S) * Complex.exp (Complex.I * a * u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-S) 0) (hi 0 S)]
    congr 1 <;> refine intervalIntegral.integral_congr fun u hu ↦ ?_
    · rw [Set.uIcc_of_le (by linarith)] at hu
      have h1 : 0 ≤ 1 + u / S := by
        linarith [(le_div_iff₀ hS).mpr (by linarith [hu.1] : -1 * S ≤ u)]
      simp only [fejerTent, abs_of_nonpos hu.2, neg_div, sub_neg_eq_add, max_eq_right h1]
      push_cast; ring
    · rw [Set.uIcc_of_le hS.le] at hu
      have h1 : 0 ≤ 1 - u / S := by linarith [(div_le_one hS).mpr hu.2]
      simp only [fejerTent, abs_of_nonneg hu.1, max_eq_right h1]; push_cast; ring
  rw [hsplit]
  have hu (u : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  by_cases ha : a = 0
  · subst ha
    have hD (sg : ℂ) (u : ℝ) : HasDerivAt
        (fun x : ℝ ↦ (x : ℂ) + sg * (x : ℂ) ^ 2 / (2 * S)) (1 + sg * u / S) u := by
      convert (hu u).add ((((hu u).pow 2).const_mul sg).div_const (2 * (S : ℂ))) using 1
      field_simp [hS0]; ring
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
      Real.sinc_zero, one_pow, Complex.ofReal_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD 1 u)
        (cont_int (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD (-1) u)
        (cont_int (by fun_prop) _ _)]
    push_cast; field_simp [hS0]; ring
  · set c : ℂ := Complex.I * a; have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    let G (sg : ℂ) (u : ℝ) : ℂ := ((1 + sg * u / S) / c - sg / (S * c ^ 2)) * Complex.exp (c * u)
    have hD (sg : ℂ) (u : ℝ) :
        HasDerivAt (G sg) ((1 + sg * u / S) * Complex.exp (Complex.I * a * u)) u := by
      convert ((((((hu u).const_mul sg).div_const (S : ℂ)).const_add 1).div_const c).sub_const
        (sg / ((S : ℂ) * c ^ 2))).mul ((hu u).const_mul c).cexp using 1
      simp only [mul_one, c]; field_simp [hS0, haC]; ring
    have hcos : Real.cos (S * a) = 1 - 2 * Real.sin (S * a / 2) ^ 2 := by
      have h := Real.cos_two_mul (S * a / 2); rw [show 2 * (S * a / 2) = S * a by ring] at h
      linarith [Real.cos_sq_add_sin_sq (S * a / 2)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD 1 u)
        (cont_int (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hD (-1) u)
        (cont_int (by fun_prop) _ _),
      show (G 1 0 - G 1 (-S)) + (G (-1) S - G (-1) 0) =
        (Complex.exp (c * S) + Complex.exp (c * (-S : ℝ)) - 2) / (S * c ^ 2) by
        simp only [G, Complex.ofReal_zero, mul_zero, zero_div, add_zero, Complex.exp_zero,
          mul_one, Complex.ofReal_neg]; field_simp [hS0, mul_ne_zero Complex.I_ne_zero haC]; ring,
      show c * S = ((S * a : ℝ) : ℂ) * Complex.I by simp [c]; ring,
      show c * (-S : ℝ) = ((-(S * a) : ℝ) : ℂ) * Complex.I by simp [c]; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos,
      Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hS.ne' ha) two_ne_zero),
      show c ^ 2 = -((a : ℂ) ^ 2) by simp [c, mul_pow, Complex.I_sq]]
    push_cast; field_simp [hS0, haC]; ring

private lemma fejerTent_integral_mul {S : ℝ} (hS : 0 < S) (a : ℝ) (c : ℂ) :
    ((S : ℂ)⁻¹) * ∫ u in (-S)..S,
        (fejerTent S u : ℂ) * (c * Complex.exp (Complex.I * (a : ℂ) * u)) =
      c * ((Real.sinc (S * a / 2) ^ 2 : ℝ) : ℂ) := by
  rw [show (fun u : ℝ ↦ (fejerTent S u : ℂ) * (c * Complex.exp (Complex.I * (a : ℂ) * u))) =
      fun u ↦ c * ((fejerTent S u : ℂ) * Complex.exp (Complex.I * (a : ℂ) * u)) from
    funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, mul_left_comm,
    fejerTent_integral hS a]

private lemma sinc_sq_ge_two_fifths {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (2 / 5 : ℝ) ≤ Real.sinc x ^ 2 := by
  have hnn (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : 2 / Real.pi ≤ Real.sinc y := by
    rcases eq_or_lt_of_le hy0 with rfl | hpos
    · rw [Real.sinc_zero, div_le_one (by linarith [Real.pi_gt_three])]
      linarith [Real.pi_gt_three]
    · rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
      exact Real.mul_le_sin hy0 (hy.trans (by linarith [Real.pi_gt_three]))
  have hs : 2 / Real.pi ≤ Real.sinc x := by
    rcases abs_cases x with ⟨heq, h0⟩ | ⟨heq, h0⟩
    · exact hnn x h0 (heq ▸ hx)
    · rw [← Real.sinc_neg]; exact hnn (-x) (by linarith) (heq ▸ hx)
  exact (show (2 / 5 : ℝ) ≤ (2 / Real.pi) ^ 2 by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]).trans (pow_le_pow_left₀ (by positivity) hs 2)

private noncomputable abbrev blochK : Set ℝ := Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)
private noncomputable def blochMu : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))

private lemma blochMu_isFinite : IsFiniteMeasure blochMu :=
  ⟨by rw [blochMu, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

private lemma ae_mem_blochK : ∀ᵐ κ ∂blochMu, κ ∈ blochK := by
  have hns : ∀ᵐ κ ∂blochMu, κ ∉ ({Real.pi, 2 * Real.pi} : Set ℝ) := by
    simp only [ae_iff, not_not]
    exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq
      ((Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hns] with κ hIoc h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
  rcases lt_trichotomy κ Real.pi with hlt | heq | hgt
  · exact Or.inl ⟨hIoc.1, hlt⟩
  · exact (h2.1 heq).elim
  · exact Or.inr ⟨hgt, lt_of_le_of_ne hIoc.2 h2.2⟩

private noncomputable def specCorr (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (Φ₀ : BS q)
    (κ u : ℝ) : ℂ := by
  classical
  exact if hκ : κ ∈ blochK then
    let b := Classical.choose (blochOp_simple_and_vel_ne_zero p q hq3 hqodd κ hκ)
    ∑ j : Fin (2 * q), ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * u * (vecVel (by omega) (b j) : ℂ))
  else 0

private lemma specCorr_of_mem {p q : ℕ} {hq3 : 3 ≤ q} {hqodd : Odd q} {Φ₀ : BS q}
    {κ : ℝ} (hκ : κ ∈ blochK) (u : ℝ) : specCorr p q hq3 hqodd Φ₀ κ u =
      let b := Classical.choose (blochOp_simple_and_vel_ne_zero p q hq3 hqodd κ hκ)
      ∑ j : Fin (2 * q), ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * u * (vecVel (by omega) (b j) : ℂ)) := by
  dsimp only [specCorr]; split_ifs; rfl

private lemma norm_inner_blochOp_le (p q : ℕ) (hq : 0 < q) (φ : CoinHilbert) (hφ : ‖φ‖ = 1)
    (κ u : ℝ) (t : ℕ) : ‖inner ℂ ((blochOp p q hq κ ^ t) (zakOrigin q φ))
      ((blochOp p q hq (κ - u / t) ^ t) (zakOrigin q φ))‖ ≤ 1 := by
  have hΦ₀ : ‖zakOrigin q φ‖ = 1 := by rw [norm_zakOrigin q hq φ, hφ]
  simpa [hΦ₀, (blochOp p q hq _ ^ t).norm_map] using norm_inner_le_norm
    ((blochOp p q hq κ ^ t) (zakOrigin q φ)) ((blochOp p q hq (κ - u / t) ^ t) (zakOrigin q φ))

private lemma tendsto_specCorr (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (φ : CoinHilbert)
    {κ : ℝ} (hκ : κ ∈ blochK) (u : ℝ) :
    Tendsto (fun t : ℕ ↦ inner ℂ ((blochOp p q (by omega) κ ^ t) (zakOrigin q φ))
        ((blochOp p q (by omega) (κ - u / t) ^ t) (zakOrigin q φ)))
      atTop (𝓝 (specCorr p q hq3 hqodd (zakOrigin q φ) κ u)) := by
  rw [specCorr_of_mem hκ]
  have hs := Classical.choose_spec (blochOp_simple_and_vel_ne_zero p q hq3 hqodd κ hκ)
  exact tendsto_inner_blochOp_pow p q (by omega) φ κ u _ hs.choose hs.choose_spec.1
    hs.choose_spec.2.1 hs.choose_spec.2.2.1

private lemma norm_specCorr_le (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (φ : CoinHilbert)
    (hφ : ‖φ‖ = 1) (κ u : ℝ) : ‖specCorr p q hq3 hqodd (zakOrigin q φ) κ u‖ ≤ 1 := by
  by_cases hκ : κ ∈ blochK
  · exact le_of_tendsto (tendsto_specCorr p q hq3 hqodd φ hκ u).norm
      (Eventually.of_forall fun t ↦ norm_inner_blochOp_le p q (by omega) φ hφ κ u t)
  · simp [specCorr, hκ]

private noncomputable def fejerMean (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (Φ₀ : BS q)
    (S κ : ℝ) : ℂ :=
  ((S : ℂ)⁻¹) * ∫ u in (-S)..S, (fejerTent S u : ℂ) * specCorr p q hq3 hqodd Φ₀ κ u

private lemma fejer_prod_DCT (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (φ : CoinHilbert)
    (hφ : ‖φ‖ = 1) {S : ℝ} (hS : 0 < S) :
    AEStronglyMeasurable (fejerMean p q hq3 hqodd (zakOrigin q φ) S) blochMu ∧
    Tendsto (fun t : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ) * ∑ m ∈ boxZ t,
        ((Real.sinc (S * (m : ℝ) / (2 * (t : ℝ))) ^ 2 : ℝ) : ℂ) * (cellProb p q φ m t : ℂ))
      atTop (𝓝 (∫ κ, fejerMean p q hq3 hqodd (zakOrigin q φ) S κ ∂blochMu)) := by
  have hq : 0 < q := by omega
  have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have := blochMu_isFinite
  let νS : Measure ℝ := volume.restrict (Set.Ioc (-S) S)
  have : IsFiniteMeasure νS := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let Φ₀ := zakOrigin q φ
  let F₀ (z : ℝ × ℝ) : ℂ :=
    ((S : ℂ)⁻¹) * ((fejerTent S z.2 : ℂ) * specCorr p q hq3 hqodd Φ₀ z.1 z.2)
  let F (t : ℕ) (z : ℝ × ℝ) : ℂ := ((S : ℂ)⁻¹) * ((fejerTent S z.2 : ℂ) *
    inner ℂ ((blochOp p q hq z.1 ^ t) Φ₀) ((blochOp p q hq (z.1 - z.2 / t) ^ t) Φ₀))
  have hcont (t : ℕ) : Continuous (F t) := continuous_const.mul
    ((Complex.ofRealCLM.continuous.comp
      ((continuous_const.max (continuous_const.sub (continuous_abs.div_const S))).comp
        continuous_snd)).mul
      ((continuous_blochOp_pow_comp p q hq t continuous_fst Φ₀).inner
        (continuous_blochOp_pow_comp p q hq t
          (continuous_fst.sub (continuous_snd.div_const (t : ℝ))) Φ₀)))
  have hF_lim : ∀ᵐ z ∂(blochMu.prod νS), Tendsto (fun t : ℕ ↦ F t z) atTop (𝓝 (F₀ z)) := by
    have hK : ∀ᵐ z ∂(blochMu.prod νS), z.1 ∈ blochK := by
      rw [Measure.ae_prod_iff_ae_ae
        ((isOpen_Ioo.union isOpen_Ioo).measurableSet.preimage measurable_fst)]
      filter_upwards [ae_mem_blochK] with _ hκ; exact Eventually.of_forall fun _ ↦ hκ
    filter_upwards [hK] with ⟨κ, u⟩ hκ
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_specCorr p q hq3 hqodd φ hκ u))
  have hbnd {w : ℂ} (hw : ‖w‖ ≤ 1) (u : ℝ) : ‖((S : ℂ)⁻¹) * ((fejerTent S u : ℂ) * w)‖ ≤ S⁻¹ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le,
      Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul (abs_fejerTent_le_one hS u) hw (norm_nonneg _) zero_le_one) (by positivity)
  have hint₀ : Integrable F₀ (blochMu.prod νS) := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop (fun t ↦ (hcont t).aestronglyMeasurable) hF_lim)
    S⁻¹ (Eventually.of_forall fun z ↦ hbnd (norm_specCorr_le p q hq3 hqodd φ hφ z.1 z.2) z.2)
  have hmean : (fun κ ↦ ∫ u, F₀ (κ, u) ∂νS) = fejerMean p q hq3 hqodd Φ₀ S := funext fun κ ↦ by
    simp only [F₀, fejerMean, νS]
    rw [MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith : -S ≤ S)]
  refine ⟨hmean ▸ hint₀.integral_prod_left.aestronglyMeasurable, ?_⟩
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ ↦ S⁻¹)
    (fun t ↦ (hcont t).aestronglyMeasurable) (integrable_const _)
    (fun t ↦ Eventually.of_forall fun z ↦ hbnd (norm_inner_blochOp_le p q hq φ hφ z.1 z.2 t) z.2)
    hF_lim
  have hLHS (t : ℕ) : ∫ z, F t z ∂(blochMu.prod νS) = ((2 * Real.pi : ℝ) : ℂ) *
      ∑ m ∈ boxZ t,
        ((Real.sinc (S * (m : ℝ) / (2 * (t : ℝ))) ^ 2 : ℝ) : ℂ) * (cellProb p q φ m t : ℂ) := by
    rw [integral_prod_symm _ (Integrable.of_bound (hcont t).aestronglyMeasurable S⁻¹
      (Eventually.of_forall fun z ↦ hbnd (norm_inner_blochOp_le p q hq φ hφ z.1 z.2 t) z.2))]
    have hinner (u : ℝ) : (∫ κ, F t (κ, u) ∂blochMu) = ((2 * Real.pi : ℝ) : ℂ) *
        ((S : ℂ)⁻¹ * ((fejerTent S u : ℂ) * ∑ m ∈ boxZ t,
          Complex.exp (Complex.I * m * u / t) * (cellProb p q φ m t : ℂ))) := by
      simp only [F, MeasureTheory.integral_const_mul]
      rw [blochMu, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        fourier_cellProb_identity p q hq φ t u]
      dsimp only [Φ₀]; field_simp [two_pi_C_ne_zero, hS0]
    simp_rw [hinner]; rw [MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith : -S ≤ S),
      intervalIntegral.integral_const_mul]; simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun _ _ ↦ intervalIntegrable_fejer S (-S) S
      (by fun_prop)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun u : ℝ ↦ (fejerTent S u : ℂ) * (Complex.exp (Complex.I * m * u / t) *
        (cellProb p q φ m t : ℂ))) = fun u ↦ (fejerTent S u : ℂ) * ((cellProb p q φ m t : ℂ) *
        Complex.exp (Complex.I * ((m / (t : ℝ) : ℝ) : ℂ) * u)) from
      funext fun _ ↦ by rw [mul_comm (Complex.exp _)]; congr 3; push_cast; ring,
      fejerTent_integral_mul hS (m / (t : ℝ)), mul_comm (cellProb p q φ m t : ℂ),
      show S * ((m : ℝ) / (t : ℝ)) / 2 = S * (m : ℝ) / (2 * (t : ℝ)) by ring]
  have hRHS : ∫ z, F₀ z ∂(blochMu.prod νS) =
      ∫ κ, fejerMean p q hq3 hqodd Φ₀ S κ ∂blochMu := by
    rw [integral_prod _ hint₀, hmean]
  rw [hRHS] at hDCT; exact hDCT.congr' (Eventually.of_forall hLHS)

private lemma tendsto_sinc_sq_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun k : ℕ ↦ Real.sinc (((k + 1 : ℕ) : ℝ) * c / 2) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * |c / 2|) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      (abs_pos.mpr (div_ne_zero hc two_ne_zero))
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (by simpa only [zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp h1).pow 2)
  rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have harg : ((k + 1 : ℕ) : ℝ) * c / 2 ≠ 0 := by
    rw [mul_div_assoc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (div_ne_zero hc two_ne_zero)
  calc |Real.sinc (((k + 1 : ℕ) : ℝ) * c / 2)|
      = |Real.sin (((k + 1 : ℕ) : ℝ) * c / 2)| / (((k + 1 : ℕ) : ℝ) * |c / 2|) := by
        rw [Real.sinc_of_ne_zero harg, abs_div, mul_div_assoc, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
    _ ≤ 1 / (((k + 1 : ℕ) : ℝ) * |c / 2|) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by simp [one_div]

private lemma exists_fejer_small_expectation (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q)
    (φ : CoinHilbert) (hφ : ‖φ‖ = 1) : ∃ (k₀ N₀ : ℕ), ∀ t : ℕ, N₀ ≤ t →
      ∑ m ∈ boxZ t, Real.sinc (((k₀ + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (t : ℝ))) ^ 2 *
        cellProb p q φ m t < 1 / 5 := by
  classical
  have := blochMu_isFinite; let Φ₀ := zakOrigin q φ
  let G (k : ℕ) := fejerMean p q hq3 hqodd Φ₀ ((k + 1 : ℕ) : ℝ)
  have hG_meas (k : ℕ) : AEStronglyMeasurable (G k) blochMu :=
    (fejer_prod_DCT p q hq3 hqodd φ hφ (S := ((k + 1 : ℕ) : ℝ)) (by positivity)).1
  have hG_bnd (k : ℕ) (κ : ℝ) : ‖G k κ‖ ≤ 2 := by
    let S : ℝ := ((k + 1 : ℕ) : ℝ); have hS : 0 < S := by positivity
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S)
      (f := fun u : ℝ ↦ (fejerTent S u : ℂ) * specCorr p q hq3 hqodd Φ₀ κ u) (C := 1) fun u _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa using mul_le_mul (abs_fejerTent_le_one hS u)
          (norm_specCorr_le p q hq3 hqodd φ hφ κ u) (norm_nonneg _) zero_le_one
    calc ‖G k κ‖ = S⁻¹ * ‖∫ u in (-S)..S,
          (fejerTent S u : ℂ) * specCorr p q hq3 hqodd Φ₀ κ u‖ := by
          change ‖((S : ℂ)⁻¹) * ∫ u in (-S)..S,
            (fejerTent S u : ℂ) * specCorr p q hq3 hqodd Φ₀ κ u‖ = _
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
      _ ≤ S⁻¹ * (1 * |S - -S|) := by gcongr
      _ = 2 := by rw [abs_of_pos (by linarith)]; field_simp [hS.ne']; ring
  have hG_lim : ∀ᵐ κ ∂blochMu, Tendsto (fun k : ℕ ↦ G k κ) atTop (𝓝 0) := by
    filter_upwards [ae_mem_blochK] with κ hκ
    have hspec := Classical.choose_spec (blochOp_simple_and_vel_ne_zero p q hq3 hqodd κ hκ)
    let b := Classical.choose (blochOp_simple_and_vel_ne_zero p q hq3 hqodd κ hκ)
    have hG_eq (k : ℕ) : G k κ = ∑ j : Fin (2 * q), ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
        ((Real.sinc (((k + 1 : ℕ) : ℝ) * (-vecVel (by omega) (b j)) / 2) ^ 2 : ℝ) : ℂ) := by
      let S : ℝ := ((k + 1 : ℕ) : ℝ)
      change ((S : ℂ)⁻¹) * ∫ u in (-S)..S,
        (fejerTent S u : ℂ) * specCorr p q hq3 hqodd Φ₀ κ u = _
      simp_rw [specCorr_of_mem hκ, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (fun _ _ ↦ intervalIntegrable_fejer S (-S) S
        (by fun_prop)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (fun u : ℝ ↦ (fejerTent S u : ℂ) * (((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * u * (vecVel (by omega) (b j) : ℂ)))) =
        fun u ↦ (fejerTent S u : ℂ) * (((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-vecVel (by omega) (b j) : ℝ) : ℂ) * u)) from
        funext fun _ ↦ by congr 3; push_cast; ring,
        fejerTent_integral_mul (by positivity : 0 < S) (-vecVel (by omega) (b j))]
    simp_rw [hG_eq]; rw [show (0 : ℂ) = ∑ _j : Fin (2 * q), 0 by simp]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    rw [show (0 : ℂ) = ((‖inner ℂ (b j) Φ₀‖ ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) by simp]
    exact Tendsto.const_mul _ (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sinc_sq_zero (neg_ne_zero.mpr (hspec.choose_spec.2.2.2 j))))
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hG_meas
      (integrable_const _) (fun k ↦ Eventually.of_forall (hG_bnd k)) hG_lim)
    (2 * Real.pi / 10) (by positivity)
  have hk₀_norm : ‖∫ κ, G k₀ κ ∂blochMu‖ < 2 * Real.pi / 10 := by
    simpa [dist_zero_right] using hk₀ k₀ le_rfl
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (fejer_prod_DCT p q hq3 hqodd φ hφ (S := ((k₀ + 1 : ℕ) : ℝ)) (by positivity)).2
    (2 * Real.pi / 10) (by positivity)
  refine ⟨k₀, N₀, fun t ht ↦ ?_⟩
  let Ssum := ∑ m ∈ boxZ t,
    Real.sinc (((k₀ + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (t : ℝ))) ^ 2 * cellProb p q φ m t
  have hdist : ‖((2 * Real.pi * Ssum : ℝ) : ℂ) - ∫ κ, G k₀ κ ∂blochMu‖ < 2 * Real.pi / 10 := by
    have h := hN₀ t ht; rw [dist_eq_norm] at h
    simpa [Ssum, G, Complex.ofReal_sum] using h
  have hnonneg : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ posProb_nonneg _ _ _ _)
  have hlt : ‖((2 * Real.pi * Ssum : ℝ) : ℂ)‖ < 2 * Real.pi / 5 := by
    have htri := norm_add_le (((2 * Real.pi * Ssum : ℝ) : ℂ) - ∫ κ, G k₀ κ ∂blochMu)
      (∫ κ, G k₀ κ ∂blochMu)
    rw [sub_add_cancel] at htri; linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hnonneg)] at hlt
  nlinarith [Real.pi_pos]

/-- For any rational slope `p / q` with odd `q ≥ 3` and any normalized initial coin state `φ`,
the periodic inhomogeneous walk `inhomWalkWC (p / q) 0` exhibits ballistic transport: there
exists a speed `v > 0` such that at all sufficiently large times `t`, at least `1 / 2` of the
spatial probability weight lies at `|n| ≥ v * t`. -/
theorem periodic_inhomWalkWC_ballistic_tail
    (p q : ℕ) (hq3 : 3 ≤ q) (hqodd : Odd q) (φ : CoinHilbert) (hφ : ‖φ‖ = 1) :
    ∃ v : ℝ, 0 < v ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (1 / 2 : ℝ) ≤ ∑' n : ℤ,
        if v * (t : ℝ) ≤ |(n : ℝ)| then posProb (inhomWalkWC ((p : ℝ) / q) 0) φ n t else 0 := by
  have hq : 0 < q := by omega
  obtain ⟨k₀, N₀, hN₀⟩ := exists_fejer_small_expectation p q hq3 hqodd φ hφ
  let S₀ : ℝ := ((k₀ + 1 : ℕ) : ℝ); have hS₀ : 0 < S₀ := by positivity
  refine ⟨1 / (2 * S₀), by positivity, max N₀ (max 1 (2 * (k₀ + 1))), fun t ht ↦ ?_⟩
  have htpos : (0 : ℝ) < t := by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have ht2S : 2 * S₀ ≤ t := by
    dsimp [S₀]; exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  let I := boxZ t; let A := I.filter (fun m : ℤ ↦ |(m : ℝ)| ≤ (t : ℝ) / S₀)
  let B := I.filter (fun m : ℤ ↦ ¬ (|(m : ℝ)| ≤ (t : ℝ) / S₀))
  have hA_lt : ∑ m ∈ A, cellProb p q φ m t < 1 / 2 := by
    have h1 : (2 / 5 : ℝ) * ∑ m ∈ A, cellProb p q φ m t ≤
        ∑ m ∈ A, Real.sinc (S₀ * m / (2 * t)) ^ 2 * cellProb p q φ m t := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
        (sinc_sq_ge_two_fifths ?_) (Finset.sum_nonneg fun _ _ ↦ posProb_nonneg _ _ _ _)
      have hmA : |(m : ℝ)| ≤ t / S₀ := (Finset.mem_filter.mp hm).2
      rw [abs_div, abs_mul, abs_of_pos hS₀, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
        div_le_iff₀ (by positivity)]
      calc S₀ * |(m : ℝ)| ≤ S₀ * (t / S₀) := by gcongr
        _ = 1 / 2 * (2 * t) := by rw [mul_div_cancel₀ _ hS₀.ne']; ring
    have h2 : ∑ m ∈ A, Real.sinc (S₀ * m / (2 * t)) ^ 2 * cellProb p q φ m t ≤
        ∑ m ∈ I, Real.sinc (S₀ * m / (2 * t)) ^ 2 * cellProb p q φ m t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ posProb_nonneg _ _ _ _)
    linarith [hN₀ t (le_trans (le_max_left _ _) ht)]
  have hB_ge : (1 / 2 : ℝ) ≤ ∑ m ∈ B, cellProb p q φ m t := by
    have hAB := sum_cellProb_eq_one p q hq φ hφ t
    rw [← Finset.sum_filter_add_sum_filter_not I (fun m : ℤ ↦ |(m : ℝ)| ≤ (t : ℝ) / S₀)] at hAB
    linarith
  have hB_far (m : ℤ) (hm : m ∈ B) (r : Fin q) :
      1 / (2 * S₀) * t ≤ |((m * q + r.1 : ℤ) : ℝ)| := by
    have hm_gt : (t : ℝ) / S₀ < |(m : ℝ)| := lt_of_not_ge (Finset.mem_filter.mp hm).2
    have hr0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
    have hrq : (r.1 : ℝ) + 1 ≤ q := by exact_mod_cast r.2
    have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have hvt : 1 / (2 * S₀) * t ≤ (t : ℝ) / S₀ - 1 := by
      have h1 : 1 ≤ (t : ℝ) / (2 * S₀) := (one_le_div (by positivity)).mpr ht2S
      have h2 : (t : ℝ) / S₀ - 1 / (2 * S₀) * t = t / (2 * S₀) := by field_simp [hS₀.ne']; ring
      linarith
    have hvt0 : (0 : ℝ) ≤ (t : ℝ) / S₀ - 1 := le_trans (by positivity) hvt
    rcases le_or_gt 0 m with hm0 | hm0
    · have hp : (t : ℝ) / S₀ < m := by rwa [abs_of_nonneg (by exact_mod_cast hm0)] at hm_gt
      refine le_trans ?_ (le_abs_self _); push_cast; nlinarith
    · have hn : (t : ℝ) / S₀ < -(m : ℝ) := by rwa [abs_of_neg (by exact_mod_cast hm0)] at hm_gt
      refine le_trans ?_ (neg_le_abs _); push_cast; nlinarith
  let f : ℤ → ℝ := fun n ↦
    if 1 / (2 * S₀) * t ≤ |(n : ℝ)| then posProb (inhomWalkWC ((p : ℝ) / q) 0) φ n t else 0
  have hf_nn (n : ℤ) : 0 ≤ f n := by
    dsimp only [f]; split_ifs <;> [exact posProb_nonneg _ _ _ _; exact le_rfl]
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn
    (fun n ↦ by dsimp only [f]; split_ifs <;> [exact le_rfl; exact posProb_nonneg _ _ _ _])
    (by simpa [hφ] using (hasSum_posProb (inhomWalkWC ((p : ℝ) / q) 0) φ t).summable)
  let e := cellSiteEquiv q hq
  have hB_sum :
      ∑ mr ∈ B ×ˢ (Finset.univ : Finset (Fin q)), f (e mr) = ∑ m ∈ B, cellProb p q φ m t := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [e, cellSiteEquiv, Equiv.coe_fn_mk, f,
      ite_eq_left_iff.mpr fun h ↦ absurd (hB_far m hm r) h]
  rw [← e.tsum_eq f]
  exact hB_ge.trans (hB_sum.symm.trans_le (((e.summable_iff).mpr hf_sum).sum_le_tsum _
    fun _ _ ↦ hf_nn _))

end Papers.arxiv_1104_2010
