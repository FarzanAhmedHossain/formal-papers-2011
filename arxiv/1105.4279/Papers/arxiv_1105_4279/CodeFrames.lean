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

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_1105_4279.Defs

/-!
# Section II-C: Code-Based Frames (`arXiv:1105.4279v1`, lines 592–608)

This module formalizes Section II-C ("Code-based frames") of Dustin G. Mixon, Waheed U. Bajwa,
and Robert Calderbank, *"Frame Coherence and Sparse Signal Processing"*, Proc. IEEE Int. Symp.
Information Theory (ISIT), 2011, pp. 663–667 (`arXiv:1105.4279v1`).

## Main declarations

* `Papers.«arxiv-1105.4279».fieldTrace`: the trace map `Tr : F_{2^m} → F_2` given by
  `Tr(z) = ∑_{i=0}^{m-1} z^{2^i}` (line 602).
* `Papers.«arxiv-1105.4279».traceSign`: the additive sign character `z ↦ (-1)^{Tr(z)} : F_{2^m} → ℝ`
  taking value `+1` when `Tr(z) = 0` and `-1` when `Tr(z) ≠ 0` (Equation (3), line 600).
* `Papers.«arxiv-1105.4279».codePoly`: the polynomial `Q_α(x) = α_0 x + ∑_{i=1}^t α_i x^{2^i + 1}`
  over `F_{2^m}` indexed by `(t + 1)`-tuples `α : Fin (t + 1) → F_{2^m}` (Equation (3), line 600).
* `Papers.«arxiv-1105.4279».codeBasedFrame`: the `2^m × 2^{(t+1)m}` code-based frame matrix `F`
  with entries `F_{x, α} = (1 / √(2^m)) (-1)^{Tr(Q_α(x))}` (Equation (3), lines 598–602).
* `Papers.«arxiv-1105.4279».geometry_of_code_based_frames`: **Theorem 4 (Geometry of code-based
  frames, lines 605–607)** establishing that `codeBasedFrame` is a unit norm tight frame with
  `‖F‖₂² = 2^{tm}`, worst-case coherence `μ_F ≤ 1 / √(2^{m - 2t - 1})`, and average coherence
  `ν_F ≤ μ_F / √(2^m)`.
* `Papers.«arxiv-1105.4279».geometry_of_code_based_frames_galoisField`: concrete instantiation of
  Theorem 4 on `GaloisField 2 m`.
-/

public section

namespace Papers.arxiv_1105_4279

open Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Trace Map `Tr : F_{2^m} → F_2` and Additive Sign Character `(-1)^{Tr(·)}` -/

/-- The trace map `Tr : F_{2^m} → F_2` defined by `Tr(z) = ∑_{i=0}^{m-1} z^{2^i}`
(Section II-C, line 602). -/
def fieldTrace (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) : Fq :=
  ∑ i ∈ Finset.range m, z ^ (2 ^ i)

theorem fieldTrace_def (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) :
    fieldTrace m z = ∑ i ∈ Finset.range m, z ^ (2 ^ i) := by rfl

@[simp]
theorem fieldTrace_zero (m : ℕ) {Fq : Type*} [CommSemiring Fq] :
    fieldTrace m (0 : Fq) = 0 := by
  rw [fieldTrace_def]
  exact Finset.sum_eq_zero fun i _ ↦ zero_pow (pow_ne_zero i two_ne_zero)

private lemma add_pow_two_pow {Fq : Type*} [CommRing Fq] [CharP Fq 2] (x y : Fq) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq', pow_mul, pow_mul]
    have htwo : (2 : Fq) = 0 := by simpa using (CharP.cast_eq_zero Fq 2)
    simp [htwo]

private lemma sum_pow_two_pow {ι Fq : Type*} [CommRing Fq] [CharP Fq 2]
    (s : Finset ι) (f : ι → Fq) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, f i ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k two_ne_zero)]
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

theorem fieldTrace_add (m : ℕ) {Fq : Type*} [CommRing Fq] [CharP Fq 2] (x y : Fq) :
    fieldTrace m (x + y) = fieldTrace m x + fieldTrace m y := by
  rw [fieldTrace_def, fieldTrace_def, fieldTrace_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ add_pow_two_pow x y i

theorem fieldTrace_sum (m : ℕ) {ι Fq : Type*} [CommRing Fq] [CharP Fq 2]
    (s : Finset ι) (f : ι → Fq) :
    fieldTrace m (∑ i ∈ s, f i) = ∑ i ∈ s, fieldTrace m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, fieldTrace_add, ih, Finset.sum_insert ha]

theorem fieldTrace_sq_add_self (m : ℕ) {Fq : Type*} [CommRing Fq] [CharP Fq 2] (z : Fq) :
    fieldTrace m z ^ 2 + fieldTrace m z = z ^ (2 ^ m) + z := by
  have hsq : fieldTrace m z ^ 2 = ∑ i ∈ Finset.range m, z ^ (2 ^ (i + 1)) := by
    have h1 := sum_pow_two_pow (Finset.range m) (fun i ↦ z ^ (2 ^ i)) 1
    rw [pow_one] at h1
    rw [fieldTrace_def, h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ]
  rw [hsq, fieldTrace_def, ← Finset.sum_add_distrib]
  have hsub := Finset.sum_range_sub (fun i ↦ z ^ (2 ^ i)) m
  simpa only [CharTwo.sub_eq_add, pow_zero, pow_one] using hsub

theorem fieldTrace_sq {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (z : Fq) :
    fieldTrace m z ^ 2 = fieldTrace m z := by
  have h1 := fieldTrace_sq_add_self m z
  have hpow : z ^ (2 ^ m) = z := by rw [← hcard]; exact FiniteField.pow_card z
  rw [hpow, CharTwo.add_self_eq_zero] at h1
  exact CharTwo.add_eq_zero.mp h1

theorem fieldTrace_eq_zero_or_one {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (z : Fq) :
    fieldTrace m z = 0 ∨ fieldTrace m z = 1 := by
  have h : fieldTrace m z * (fieldTrace m z - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, fieldTrace_sq hcard, sub_self]
  exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp

theorem fieldTrace_pow_two {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (z : Fq) :
    fieldTrace m (z ^ 2) = fieldTrace m z := by
  have h1 := sum_pow_two_pow (Finset.range m) (fun i ↦ z ^ (2 ^ i)) 1
  rw [pow_one] at h1
  have h : fieldTrace m (z ^ 2) = fieldTrace m z ^ 2 := by
    rw [fieldTrace_def, fieldTrace_def, h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ i)]
  rw [h, fieldTrace_sq hcard]

theorem fieldTrace_pow_two_pow {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (z : Fq) (k : ℕ) :
    fieldTrace m (z ^ (2 ^ k)) = fieldTrace m z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, fieldTrace_pow_two hcard, ih]

private lemma coeff_finset_sum {ι Fq : Type*} [Semiring Fq] (s : Finset ι)
    (f : ι → Polynomial Fq) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma card_filter_eval_eq_zero_le {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {P : Polynomial Fq} (hP : P ≠ 0) :
    (Finset.univ.filter (fun z : Fq ↦ P.eval z = 0)).card ≤ P.natDegree := by
  have hsub : (Finset.univ.filter (fun z : Fq ↦ P.eval z = 0)).val ⊆ P.roots := fun z hz ↦
    (Polynomial.mem_roots hP).mpr (Finset.mem_filter.mp (Finset.mem_val.mp hz)).2
  exact (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)).trans
    (Polynomial.card_roots' P)

theorem exists_fieldTrace_ne_zero {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    ∃ z : Fq, fieldTrace m z ≠ 0 := by
  classical
  let P : Polynomial Fq := ∑ i ∈ Finset.range m, (X : Polynomial Fq) ^ (2 ^ i)
  have heval (z : Fq) : P.eval z = fieldTrace m z := by
    change (Polynomial.evalRingHom z) P = fieldTrace m z
    simp [P, fieldTrace_def, map_sum]
  have hdeg : P.natDegree ≤ 2 ^ (m - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    dsimp [Function.comp]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hi; omega)
  have hcoeff : P.coeff (2 ^ (m - 1)) = 1 := by
    dsimp [P]
    rw [coeff_finset_sum, Finset.sum_eq_single (m - 1)]
    · simp [Polynomial.coeff_X_pow]
    · intro i _ hne
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff]
      exact fun hpow ↦ False.elim (hne (Nat.pow_right_injective (by omega) hpow).symm)
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hP : P ≠ 0 := by
    intro h0
    have : P.coeff (2 ^ (m - 1)) = 0 := by simp [h0]
    rw [hcoeff] at this
    exact one_ne_zero this
  have hcard_lt : (Finset.univ.filter (fun z : Fq ↦ P.eval z = 0)).card < Fintype.card Fq :=
    calc (Finset.univ.filter (fun z : Fq ↦ P.eval z = 0)).card
        ≤ P.natDegree := card_filter_eval_eq_zero_le hP
      _ ≤ 2 ^ (m - 1) := hdeg
      _ < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = Fintype.card Fq := hcard.symm
  have hnotall : ¬ ∀ z : Fq, P.eval z = 0 := fun hall ↦ by
    rw [Finset.filter_true_of_mem fun z _ ↦ hall z, Finset.card_univ] at hcard_lt
    exact lt_irrefl _ hcard_lt
  push Not at hnotall
  rcases hnotall with ⟨z, hz⟩
  exact ⟨z, by rwa [← heval]⟩

/-- The additive sign character `z ↦ (-1)^{Tr(z)} : F_{2^m} → ℝ`, taking value `+1` when
`fieldTrace m z = 0` and `-1` when `fieldTrace m z ≠ 0` (Section II-C, lines 600–602). -/
noncomputable def traceSign (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) : ℝ :=
  by classical exact if fieldTrace m z = 0 then 1 else -1

theorem traceSign_def (m : ℕ) {Fq : Type*} [CommSemiring Fq] [DecidableEq Fq] (z : Fq) :
    traceSign m z = if fieldTrace m z = 0 then 1 else -1 := by
  unfold traceSign; congr

@[simp]
theorem traceSign_zero (m : ℕ) {Fq : Type*} [CommSemiring Fq] :
    traceSign m (0 : Fq) = 1 := by
  classical simp [traceSign]

theorem traceSign_eq_one_of_eq_zero {m : ℕ} {Fq : Type*} [CommSemiring Fq] {z : Fq}
    (hz : fieldTrace m z = 0) : traceSign m z = 1 := by
  classical simp [traceSign, hz]

theorem traceSign_eq_neg_one_of_ne_zero {m : ℕ} {Fq : Type*} [CommSemiring Fq] {z : Fq}
    (hz : fieldTrace m z ≠ 0) : traceSign m z = -1 := by
  classical simp [traceSign, hz]

theorem traceSign_mul_self (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) :
    traceSign m z * traceSign m z = 1 := by
  classical unfold traceSign; split_ifs <;> ring

@[simp]
theorem traceSign_sq (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) :
    traceSign m z ^ 2 = 1 := by
  rw [sq, traceSign_mul_self]

@[simp]
theorem abs_traceSign (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) :
    |traceSign m z| = 1 := by
  classical unfold traceSign; split_ifs <;> norm_num

theorem norm_traceSign (m : ℕ) {Fq : Type*} [CommSemiring Fq] (z : Fq) :
    ‖traceSign m z‖ = 1 := abs_traceSign m z

theorem traceSign_add {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (x y : Fq) :
    traceSign m (x + y) = traceSign m x * traceSign m y := by
  classical
  unfold traceSign
  rw [fieldTrace_add]
  rcases fieldTrace_eq_zero_or_one hcard x with hx | hx <;>
    rcases fieldTrace_eq_zero_or_one hcard y with hy | hy <;>
    simp [hx, hy, CharTwo.add_self_eq_zero]

theorem traceSign_pow_two_pow {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (z : Fq) (k : ℕ) :
    traceSign m (z ^ (2 ^ k)) = traceSign m z := by
  classical simp [traceSign, fieldTrace_pow_two_pow hcard]

private lemma sum_traceSign_eq_zero_of_add {G Fq : Type*} [AddGroup G] [Fintype G]
    [Field Fq] [Fintype Fq] [CharP Fq 2] {m : ℕ} (hcard : Fintype.card Fq = 2 ^ m)
    (Φ : G → Fq) (hadd : ∀ g δ : G, Φ (g + δ) = Φ g + Φ δ)
    {δ : G} (hδ : fieldTrace m (Φ δ) ≠ 0) :
    ∑ g : G, traceSign m (Φ g) = 0 := by
  have hshift : (∑ g : G, traceSign m (Φ g)) = ∑ g : G, traceSign m (Φ (g + δ)) :=
    (Equiv.sum_comp (Equiv.addRight δ) (fun g ↦ traceSign m (Φ g))).symm
  have hneg : (∑ g : G, traceSign m (Φ (g + δ))) = -(∑ g : G, traceSign m (Φ g)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hadd, traceSign_add hcard, traceSign_eq_neg_one_of_ne_zero hδ, mul_neg_one]
  linarith

theorem sum_traceSign_mul_eq_zero {m : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) {c : Fq} (hc : c ≠ 0) :
    ∑ w : Fq, traceSign m (c * w) = 0 := by
  rcases exists_fieldTrace_ne_zero hm hcard with ⟨z₀, hz₀⟩
  refine sum_traceSign_eq_zero_of_add hcard (fun w ↦ c * w) (fun w δ ↦ mul_add c w δ)
    (δ := c⁻¹ * z₀) ?_
  rwa [mul_inv_cancel_left₀ hc]

/-! ### Code Polynomials and Code-Based Frame Matrix (Equation (3)) -/

/-- The code polynomial `Q_α(x) = α_0 x + ∑_{i=1}^t α_i x^{2^i + 1}` inside the trace map of
Equation (3) (Section II-C, line 600). -/
def codePoly {t : ℕ} {Fq : Type*} [CommSemiring Fq] (α : Fin (t + 1) → Fq) (x : Fq) : Fq :=
  α 0 * x + ∑ i : Fin t, α i.succ * x ^ (2 ^ (i.1 + 1) + 1)

theorem codePoly_def {t : ℕ} {Fq : Type*} [CommSemiring Fq] (α : Fin (t + 1) → Fq) (x : Fq) :
    codePoly α x = α 0 * x + ∑ i : Fin t, α i.succ * x ^ (2 ^ (i.1 + 1) + 1) := by rfl

@[simp]
theorem codePoly_zero_right {t : ℕ} {Fq : Type*} [CommSemiring Fq] (α : Fin (t + 1) → Fq) :
    codePoly α 0 = 0 := by simp [codePoly_def]

@[simp]
theorem codePoly_zero_left {t : ℕ} {Fq : Type*} [CommSemiring Fq] (x : Fq) :
    codePoly (0 : Fin (t + 1) → Fq) x = 0 := by simp [codePoly_def]

theorem codePoly_add_left {t : ℕ} {Fq : Type*} [CommSemiring Fq]
    (α β : Fin (t + 1) → Fq) (x : Fq) :
    codePoly (α + β) x = codePoly α x + codePoly β x := by
  simp only [codePoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- The `2^m × 2^{(t+1)m}` code-based frame matrix `F` from Equation (3) (Section II-C,
lines 598–602), with rows indexed by `x : Fq` and columns indexed by `(t + 1)`-tuples
`α : Fin (t + 1) → Fq`, and entries
`F_{x, α} = (1 / √(2^m)) (-1)^{Tr(α_0 x + ∑_{i=1}^t α_i x^{2^i + 1})}`. -/
noncomputable def codeBasedFrame (m t : ℕ) (Fq : Type*) [CommSemiring Fq] :
    Matrix Fq (Fin (t + 1) → Fq) ℝ :=
  fun x α ↦ (1 / Real.sqrt ((2 : ℝ) ^ m)) * traceSign m (codePoly α x)

theorem codeBasedFrame_def (m t : ℕ) (Fq : Type*) [CommSemiring Fq] :
    codeBasedFrame m t Fq =
      fun x α ↦ (1 / Real.sqrt ((2 : ℝ) ^ m)) * traceSign m (codePoly α x) := by rfl

@[simp]
theorem codeBasedFrame_apply (m t : ℕ) {Fq : Type*} [CommSemiring Fq]
    (x : Fq) (α : Fin (t + 1) → Fq) :
    codeBasedFrame m t Fq x α =
      (1 / Real.sqrt ((2 : ℝ) ^ m)) * traceSign m (codePoly α x) := by rfl

private lemma card_codeBasedFrame_cols {m t : ℕ} {Fq : Type*} [Fintype Fq]
    (hcard : Fintype.card Fq = 2 ^ m) :
    Fintype.card (Fin (t + 1) → Fq) = 2 ^ ((t + 1) * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul, mul_comm]

theorem inner_frameCol_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (α β : Fin (t + 1) → Fq) :
    ⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ =
      ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fq, traceSign m (codePoly (α + β) x) := by
  rw [inner_frameCol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_trivial, codeBasedFrame_apply, codeBasedFrame_apply, codePoly_add_left,
    traceSign_add hcard]
  have hsqrt : (1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m)) =
      ((2 : ℝ) ^ m)⁻¹ := by
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity), one_div]
  linear_combination traceSign m (codePoly α x) * traceSign m (codePoly β x) * hsqrt

/-! ### Unit-Norm Columns, Tightness, and Spectral Norm (Theorem 4, Part 1) -/

theorem isUnitNormFrame_codeBasedFrame {m t : ℕ} {Fq : Type*} [CommSemiring Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 2 ^ m) :
    IsUnitNormFrame (codeBasedFrame m t Fq) := by
  rw [isUnitNormFrame_iff]
  intro α
  have hsq : ‖frameCol (codeBasedFrame m t Fq) α‖ ^ 2 = 1 := by
    rw [norm_frameCol_sq]
    have hterm (x : Fq) : ‖codeBasedFrame m t Fq x α‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
      rw [codeBasedFrame_apply, norm_mul, norm_traceSign, mul_one, Real.norm_eq_abs,
        sq_abs, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (frameCol (codeBasedFrame m t Fq) α)]

private lemma sum_traceSign_codePoly_add_eq_zero {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) {x y : Fq} (hxy : x ≠ y) :
    ∑ α : Fin (t + 1) → Fq, traceSign m (codePoly α x + codePoly α y) = 0 := by
  classical
  rcases exists_fieldTrace_ne_zero hm hcard with ⟨z₀, hz₀⟩
  have hxy_add : x + y ≠ 0 := fun h ↦ hxy (CharTwo.add_eq_zero.mp h)
  let δ : Fin (t + 1) → Fq := fun j ↦ if j = 0 then z₀ * (x + y)⁻¹ else 0
  have hδ : codePoly δ x + codePoly δ y = z₀ := by
    have hsum (w : Fq) : ∑ i : Fin t, δ i.succ * w ^ (2 ^ (i.1 + 1) + 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [δ, Fin.succ_ne_zero]
    rw [codePoly_def, codePoly_def, hsum x, hsum y, add_zero, add_zero, ← mul_add]
    have hδ0 : δ 0 = z₀ * (x + y)⁻¹ := by simp [δ]
    rw [hδ0, mul_assoc, inv_mul_cancel₀ hxy_add, mul_one]
  refine sum_traceSign_eq_zero_of_add hcard (fun α ↦ codePoly α x + codePoly α y)
    (fun α β ↦ by rw [codePoly_add_left, codePoly_add_left]; ring) (δ := δ) (by rwa [hδ])

theorem codeBasedFrame_mul_conjTranspose {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    codeBasedFrame m t Fq * (codeBasedFrame m t Fq)ᴴ =
      ((2 : ℝ) ^ (t * m)) • (1 : Matrix Fq Fq ℝ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (α : Fin (t + 1) → Fq) :
      codeBasedFrame m t Fq x α * (codeBasedFrame m t Fq)ᴴ α y =
        ((2 : ℝ) ^ m)⁻¹ * traceSign m (codePoly α x + codePoly α y) := by
    rw [Matrix.conjTranspose_apply, star_trivial, codeBasedFrame_apply, codeBasedFrame_apply,
      traceSign_add hcard]
    have hsqrt : (1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m)) =
        ((2 : ℝ) ^ m)⁻¹ := by
      rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity), one_div]
    linear_combination traceSign m (codePoly α x) * traceSign m (codePoly α y) * hsqrt
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp only [CharTwo.add_self_eq_zero, traceSign_zero, Finset.sum_const, Finset.card_univ,
      card_codeBasedFrame_cols hcard, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast
    rw [add_mul, one_mul, pow_add, mul_comm ((2 : ℝ) ^ (t * m)) ((2 : ℝ) ^ m),
      inv_mul_cancel_left₀ (by positivity)]
  · simp [hxy, sum_traceSign_codePoly_add_eq_zero hm hcard hxy]

theorem isTightFrameWith_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    IsTightFrameWith (codeBasedFrame m t Fq) ((2 : ℝ) ^ (t * m)) := by
  classical
  exact isTightFrameWith_of_mul_conjTranspose_eq_smul_one (by positivity)
    (codeBasedFrame_mul_conjTranspose hm hcard)

theorem isTightFrame_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    IsTightFrame (codeBasedFrame m t Fq) :=
  isTightFrame_iff.mpr ⟨(2 : ℝ) ^ (t * m), isTightFrameWith_codeBasedFrame hm hcard⟩

theorem spectralNorm_sq_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    spectralNorm (codeBasedFrame m t Fq) ^ 2 = (2 : ℝ) ^ (t * m) :=
  spectralNorm_sq_of_mul_conjTranspose_eq_smul_one (by positivity)
    (codeBasedFrame_mul_conjTranspose hm hcard)

/-! ### Worst-Case Coherence Bound (Theorem 4, Part 2) -/

private lemma add_pow_two_pow_add_one {Fq : Type*} [CommRing Fq] [CharP Fq 2]
    (z y : Fq) (k : ℕ) :
    (z + y) ^ (2 ^ k + 1) + y ^ (2 ^ k + 1) =
      z ^ (2 ^ k + 1) + (z ^ (2 ^ k) * y + z * y ^ (2 ^ k)) := by
  rw [pow_succ, pow_succ, pow_succ, add_pow_two_pow]
  have hexp : (z ^ (2 ^ k) + y ^ (2 ^ k)) * (z + y) + y ^ (2 ^ k) * y =
      z ^ (2 ^ k) * z + (z ^ (2 ^ k) * y + z * y ^ (2 ^ k)) +
        (y ^ (2 ^ k) * y + y ^ (2 ^ k) * y) := by ring
  rw [hexp, CharTwo.add_self_eq_zero, add_zero]

private lemma codePoly_add_self_right {t : ℕ} {Fq : Type*} [CommRing Fq] [CharP Fq 2]
    (γ : Fin (t + 1) → Fq) (z y : Fq) :
    codePoly γ (z + y) + codePoly γ y =
      codePoly γ z +
        ∑ i : Fin t, γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1))) := by
  rw [codePoly_def, codePoly_def, codePoly_def]
  have hlin : γ 0 * (z + y) + γ 0 * y = γ 0 * z := by
    rw [mul_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsum :
      (∑ i : Fin t, γ i.succ * (z + y) ^ (2 ^ (i.1 + 1) + 1)) +
          (∑ i : Fin t, γ i.succ * y ^ (2 ^ (i.1 + 1) + 1)) =
        (∑ i : Fin t, γ i.succ * z ^ (2 ^ (i.1 + 1) + 1)) +
          ∑ i : Fin t, γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, add_pow_two_pow_add_one, mul_add]
  linear_combination hlin + hsum

/-- The linearized radical polynomial
`P_γ(X) = ∑_{i=1}^t (γ_i^{2^t} X^{2^{t+i}} + γ_i^{2^{t-i}} X^{2^{t-i}})`
associated to the symplectic bilinear form of `codePoly γ` (Section II-C). -/
noncomputable def codeBilinearPoly (t : ℕ) {Fq : Type*} [CommSemiring Fq]
    (γ : Fin (t + 1) → Fq) : Polynomial Fq :=
  ∑ i : Fin t,
    (C (γ i.succ ^ (2 ^ t)) * X ^ (2 ^ (t + i.1 + 1)) +
      C (γ i.succ ^ (2 ^ (t - (i.1 + 1)))) * X ^ (2 ^ (t - (i.1 + 1))))

private lemma eval_codeBilinearPoly (t : ℕ) {Fq : Type*} [CommSemiring Fq]
    (γ : Fin (t + 1) → Fq) (z : Fq) :
    (codeBilinearPoly t γ).eval z =
      ∑ i : Fin t,
        (γ i.succ ^ (2 ^ t) * z ^ (2 ^ (t + i.1 + 1)) +
          γ i.succ ^ (2 ^ (t - (i.1 + 1))) * z ^ (2 ^ (t - (i.1 + 1)))) := by
  change (Polynomial.evalRingHom z) (codeBilinearPoly t γ) = _
  simp [codeBilinearPoly, map_sum]

private lemma fieldTrace_codeBilinear_eq {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hcard : Fintype.card Fq = 2 ^ m) (γ : Fin (t + 1) → Fq) (z y : Fq) :
    fieldTrace m (∑ i : Fin t, γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1)))) =
      fieldTrace m ((codeBilinearPoly t γ).eval z * y ^ (2 ^ t)) := by
  rw [eval_codeBilinearPoly, Finset.sum_mul, fieldTrace_sum, fieldTrace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, fieldTrace_add, add_mul, fieldTrace_add]
  congr 1
  · rw [← fieldTrace_pow_two_pow hcard (γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y)) t]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, mul_assoc,
      show i.1 + 1 + t = t + i.1 + 1 by omega]
  · rw [← fieldTrace_pow_two_pow hcard (γ i.succ * (z * y ^ (2 ^ (i.1 + 1)))) (t - (i.1 + 1))]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, mul_assoc,
      show i.1 + 1 + (t - (i.1 + 1)) = t by omega]

private lemma bijective_pow_two_pow {Fq : Type*} [Field Fq] [Finite Fq] [CharP Fq 2] (t : ℕ) :
    Function.Bijective (fun y : Fq ↦ y ^ (2 ^ t)) := by
  refine Finite.injective_iff_bijective.mp fun y₁ y₂ h ↦ ?_
  have hadd : (y₁ + y₂) ^ (2 ^ t) = 0 := by
    rw [add_pow_two_pow, h, CharTwo.add_self_eq_zero]
  by_contra hne
  exact pow_ne_zero (2 ^ t) (fun h0 ↦ hne (CharTwo.add_eq_zero.mp h0)) hadd

private lemma sum_traceSign_codeBilinear {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) (γ : Fin (t + 1) → Fq) (z : Fq) :
    (∑ y : Fq,
        traceSign m (∑ i : Fin t, γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1))))) =
      if (codeBilinearPoly t γ).eval z = 0 then (2 : ℝ) ^ m else 0 := by
  have h1 :
      (∑ y : Fq,
        traceSign m (∑ i : Fin t, γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1))))) =
      ∑ y : Fq, traceSign m ((codeBilinearPoly t γ).eval z * y ^ (2 ^ t)) :=
    Finset.sum_congr rfl fun y _ ↦ by simp [traceSign, fieldTrace_codeBilinear_eq hcard]
  rw [h1, Fintype.sum_bijective (fun y : Fq ↦ y ^ (2 ^ t)) (bijective_pow_two_pow t)
    (fun y ↦ traceSign m ((codeBilinearPoly t γ).eval z * y ^ (2 ^ t)))
    (fun w ↦ traceSign m ((codeBilinearPoly t γ).eval z * w)) (fun _ ↦ rfl)]
  by_cases hz : (codeBilinearPoly t γ).eval z = 0
  · simp [hz, hcard]
  · simp [hz, sum_traceSign_mul_eq_zero hm hcard hz]

private lemma natDegree_codeBilinearPoly_le (t : ℕ) {Fq : Type*} [CommSemiring Fq]
    (γ : Fin (t + 1) → Fq) :
    (codeBilinearPoly t γ).natDegree ≤ 2 ^ (2 * t) := by
  dsimp [codeBilinearPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
  dsimp [Function.comp]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

private lemma coeff_codeBilinearPoly (t : ℕ) {Fq : Type*} [CommSemiring Fq]
    (γ : Fin (t + 1) → Fq) (i₀ : Fin t) :
    (codeBilinearPoly t γ).coeff (2 ^ (t + i₀.1 + 1)) = γ i₀.succ ^ (2 ^ t) := by
  dsimp [codeBilinearPoly]
  rw [coeff_finset_sum, Finset.sum_eq_single i₀]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    have hne : 2 ^ (t + i₀.1 + 1) ≠ 2 ^ (t - (i₀.1 + 1)) := fun hpow ↦ by
      have := Nat.pow_right_injective (by omega) hpow; omega
    simp [hne]
  · intro i _ hne
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    have hne1 : 2 ^ (t + i₀.1 + 1) ≠ 2 ^ (t + i.1 + 1) := fun hpow ↦
      hne (Fin.ext (by have := Nat.pow_right_injective (by omega) hpow; omega))
    have hne2 : 2 ^ (t + i₀.1 + 1) ≠ 2 ^ (t - (i.1 + 1)) := fun hpow ↦ by
      have := Nat.pow_right_injective (by omega) hpow; omega
    simp [hne1, hne2]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))

private lemma sum_traceSign_codePoly_sq_le {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m)
    {γ : Fin (t + 1) → Fq} (hγ : γ ≠ 0) :
    (∑ x : Fq, traceSign m (codePoly γ x)) ^ 2 ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * t) := by
  classical
  by_cases htail : ∀ i : Fin t, γ i.succ = 0
  · have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (funext (Fin.cases h0 htail))
    have hpoly (x : Fq) : codePoly γ x = γ 0 * x := by
      rw [codePoly_def, Finset.sum_eq_zero fun i _ ↦ by simp [htail i], add_zero]
    simp_rw [hpoly, sum_traceSign_mul_eq_zero hm hcard hγ0, zero_pow two_ne_zero]
    positivity
  · push Not at htail
    rcases htail with ⟨i₀, hi₀⟩
    have hP_ne : codeBilinearPoly t γ ≠ 0 := fun h0 ↦
      pow_ne_zero (2 ^ t) hi₀ (by simpa [h0] using (coeff_codeBilinearPoly t γ i₀).symm)
    have hsq_eq :
        (∑ x : Fq, traceSign m (codePoly γ x)) ^ 2 =
          (2 : ℝ) ^ m *
            ∑ z ∈ Finset.univ.filter (fun z : Fq ↦ (codeBilinearPoly t γ).eval z = 0),
              traceSign m (codePoly γ z) := by
      rw [sq, Finset.mul_sum]
      have hshift (y : Fq) :
          (∑ x : Fq, traceSign m (codePoly γ x)) * traceSign m (codePoly γ y) =
            ∑ z : Fq,
              traceSign m (codePoly γ z) *
                traceSign m
                  (∑ i : Fin t,
                    γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1)))) := by
        rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight y)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp
        rw [← traceSign_add hcard, codePoly_add_self_right, traceSign_add hcard]
      simp_rw [hshift]
      rw [Finset.sum_comm]
      have hinner_sum (z : Fq) :
          (∑ y : Fq,
              traceSign m (codePoly γ z) *
                traceSign m
                  (∑ i : Fin t,
                    γ i.succ * (z ^ (2 ^ (i.1 + 1)) * y + z * y ^ (2 ^ (i.1 + 1))))) =
            if (codeBilinearPoly t γ).eval z = 0 then
              traceSign m (codePoly γ z) * (2 : ℝ) ^ m
            else 0 := by
        rw [← Finset.mul_sum, sum_traceSign_codeBilinear hm hcard γ, mul_ite, mul_zero]
      simp_rw [hinner_sum]
      rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
    have hle :
        (∑ z ∈ Finset.univ.filter (fun z : Fq ↦ (codeBilinearPoly t γ).eval z = 0),
            traceSign m (codePoly γ z)) ≤ (2 : ℝ) ^ (2 * t) :=
      calc (∑ z ∈ Finset.univ.filter (fun z : Fq ↦ (codeBilinearPoly t γ).eval z = 0),
              traceSign m (codePoly γ z))
          ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fq ↦ (codeBilinearPoly t γ).eval z = 0), (1 : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ by
              linarith [abs_traceSign m (codePoly γ z), le_abs_self (traceSign m (codePoly γ z))]
        _ = ((Finset.univ.filter (fun z : Fq ↦ (codeBilinearPoly t γ).eval z = 0)).card : ℝ) := by
            simp
        _ ≤ ((codeBilinearPoly t γ).natDegree : ℝ) :=
            Nat.cast_le.mpr (card_filter_eval_eq_zero_le hP_ne)
        _ ≤ (2 : ℝ) ^ (2 * t) := by exact_mod_cast (natDegree_codeBilinearPoly_le t γ)
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem norm_inner_frameCol_codeBasedFrame_le {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m)
    {α β : Fin (t + 1) → Fq} (hαβ : α ≠ β) :
    ‖⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ‖ ≤
      1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t)) := by
  have hγ : α + β ≠ 0 := fun h0 ↦ hαβ (funext fun j ↦ CharTwo.add_eq_zero.mp (congr_fun h0 j))
  by_cases hmt : 2 * t ≤ m
  · have hsq :
        ‖⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ‖ ^ 2 ≤
          (1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t))) ^ 2 := by
      rw [inner_frameCol_codeBasedFrame hcard, Real.norm_eq_abs, sq_abs, mul_pow,
        div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hbound := sum_traceSign_codePoly_sq_le hm hcard hγ
      have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * t) =
          ((2 : ℝ) ^ m) ^ 2 * (1 / (2 : ℝ) ^ (m - 2 * t)) := by
        have hm_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2 * t) * (2 : ℝ) ^ (2 * t) := by
          rw [← pow_add, Nat.sub_add_cancel hmt]
        rw [sq, hm_split]; field_simp
      calc (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ x : Fq, traceSign m (codePoly (α + β) x)) ^ 2
          ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * ((2 : ℝ) ^ m * (2 : ℝ) ^ (2 * t)) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 1 / (2 : ℝ) ^ (m - 2 * t) := by
            rw [hpow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, Real.sqrt_one, div_one,
      inner_frameCol_codeBasedFrame hcard, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hsum_le : ‖∑ x : Fq, traceSign m (codePoly (α + β) x)‖ ≤ (2 : ℝ) ^ m :=
      (norm_sum_le _ _).trans_eq (by simp [hcard])
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))

theorem worstCaseCoherence_codeBasedFrame_le_inv_sqrt_two_pow_sub {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    worstCaseCoherence (codeBasedFrame m t Fq) ≤ 1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t)) :=
  (worstCaseCoherence_le_iff (by positivity)).mpr fun _ _ hαβ ↦
    norm_inner_frameCol_codeBasedFrame_le hm hcard hαβ

theorem worstCaseCoherence_codeBasedFrame_le {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    worstCaseCoherence (codeBasedFrame m t Fq) ≤
      1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t - 1)) :=
  (worstCaseCoherence_codeBasedFrame_le_inv_sqrt_two_pow_sub hm hcard).trans
    (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1))))

/-! ### Average Coherence Formula and Bound (Theorem 4, Part 3) -/

private lemma sum_traceSign_codePoly_col_eq_zero {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) {x : Fq} (hx : x ≠ 0) :
    ∑ β : Fin (t + 1) → Fq, traceSign m (codePoly β x) = 0 := by
  classical
  rcases exists_fieldTrace_ne_zero hm hcard with ⟨z₀, hz₀⟩
  let δ : Fin (t + 1) → Fq := fun j ↦ if j = 0 then z₀ * x⁻¹ else 0
  have hδ : codePoly δ x = z₀ := by
    rw [codePoly_def, Finset.sum_eq_zero fun i _ ↦ by simp [δ, Fin.succ_ne_zero], add_zero]
    have hδ0 : δ 0 = z₀ * x⁻¹ := by simp [δ]
    rw [hδ0, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  exact sum_traceSign_eq_zero_of_add hcard (fun β ↦ codePoly β x)
    (fun α β ↦ codePoly_add_left α β x) (δ := δ) (by rwa [hδ])

theorem sum_inner_frameCol_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) (α : Fin (t + 1) → Fq) :
    ∑ β : Fin (t + 1) → Fq,
        ⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ =
      (2 : ℝ) ^ (t * m) := by
  classical
  simp_rw [inner_frameCol_codeBasedFrame hcard, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (x : Fq) :
      (∑ β : Fin (t + 1) → Fq, traceSign m (codePoly (α + β) x)) =
        if x = 0 then (2 : ℝ) ^ ((t + 1) * m) else 0 := by
    have hshift :
        (∑ β : Fin (t + 1) → Fq, traceSign m (codePoly (α + β) x)) =
          ∑ β : Fin (t + 1) → Fq, traceSign m (codePoly β x) :=
      Equiv.sum_comp (Equiv.addLeft α) (fun β ↦ traceSign m (codePoly β x))
    rw [hshift]
    by_cases hx : x = 0
    · simp [hx, card_codeBasedFrame_cols hcard]
    · simp [hx, sum_traceSign_codePoly_col_eq_zero hm hcard hx]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fq)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [add_mul, one_mul, pow_add, mul_comm ((2 : ℝ) ^ (t * m)) ((2 : ℝ) ^ m),
    inv_mul_cancel_left₀ (by positivity)]

theorem sum_inner_frameCol_erase_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) (α : Fin (t + 1) → Fq) :
    ∑ β ∈ Finset.univ.erase α,
        ⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ =
      (2 : ℝ) ^ (t * m) - 1 := by
  have htotal := sum_inner_frameCol_codeBasedFrame hm hcard α
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    (isUnitNormFrame_codeBasedFrame hcard).inner_self α] at htotal
  linarith

theorem averageCoherence_codeBasedFrame {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    averageCoherence (codeBasedFrame m t Fq) =
      ((2 : ℝ) ^ (t * m) - 1) / ((2 : ℝ) ^ ((t + 1) * m) - 1) := by
  rw [averageCoherence_def, card_codeBasedFrame_cols hcard]
  push_cast
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t * m) := one_le_pow₀ (by norm_num)
  have hnorm (α : Fin (t + 1) → Fq) :
      ‖∑ β ∈ Finset.univ.erase α,
          ⟪frameCol (codeBasedFrame m t Fq) α, frameCol (codeBasedFrame m t Fq) β⟫_ℝ‖₊ =
        Real.toNNReal ((2 : ℝ) ^ (t * m) - 1) := by
    ext
    rw [coe_nnNorm, sum_inner_frameCol_erase_codeBasedFrame hm hcard α, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h1), Real.coe_toNNReal _ (sub_nonneg.mpr h1)]
  simp_rw [hnorm, Finset.sup_const Finset.univ_nonempty,
    Real.coe_toNNReal _ (sub_nonneg.mpr h1), inv_mul_eq_div]

theorem averageCoherence_codeBasedFrame_le {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    averageCoherence (codeBasedFrame m t Fq) ≤
      worstCaseCoherence (codeBasedFrame m t Fq) / Real.sqrt ((2 : ℝ) ^ m) := by
  have hwelch := welch_bound (isUnitNormFrame_codeBasedFrame (t := t) hcard)
  rw [hcard, card_codeBasedFrame_cols hcard] at hwelch
  push_cast at hwelch
  rw [averageCoherence_codeBasedFrame hm hcard]
  set M : ℝ := (2 : ℝ) ^ m
  set K : ℝ := (2 : ℝ) ^ (t * m)
  have hN : (2 : ℝ) ^ ((t + 1) * m) = M * K := by
    dsimp [M, K]; rw [add_mul, one_mul, pow_add, mul_comm]
  rw [hN] at hwelch ⊢
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hM2 : 2 ≤ M := le_self_pow₀ (by norm_num) (by omega)
  have hMK1_pos : 0 < M * K - 1 := by nlinarith
  have hM_pos : 0 < M := by linarith
  have hsq : ((K - 1) / (M * K - 1)) ^ 2 ≤ ((M * K - M) / (M * (M * K - 1))) / M := by
    rw [div_pow, div_div, div_le_div_iff₀ (pow_pos hMK1_pos 2) (by positivity)]
    have hdiff : (M * K - M) * (M * K - 1) ^ 2 - (K - 1) ^ 2 * (M * (M * K - 1) * M) =
        M * (K - 1) * (M * K - 1) * (M - 1) := by ring
    have hnonneg : 0 ≤ M * (K - 1) * (M * K - 1) * (M - 1) := by positivity
    linarith
  have hMKM : 0 ≤ M * K - M := by nlinarith
  have hle_welch :
      (K - 1) / (M * K - 1) ≤ Real.sqrt ((M * K - M) / (M * (M * K - 1))) / Real.sqrt M := by
    rw [← Real.sqrt_div (div_nonneg hMKM (by positivity))]
    exact Real.le_sqrt_of_sq_le hsq
  exact hle_welch.trans (div_le_div_of_nonneg_right hwelch (by positivity))

/-! ### Theorem 4: Geometry of Code-Based Frames (Lines 605–607) -/

/-- **Theorem 4 (Geometry of code-based frames, lines 605–607)**:
The `2^m × 2^{(t+1)m}` code-based frame `F` defined by Equation (3) is unit norm and tight
with `‖F‖₂² = 2^{tm}`, worst-case coherence `μ_F ≤ 1 / √(2^{m - 2t - 1})`, and average coherence
`ν_F ≤ μ_F / √(2^m)`. -/
theorem geometry_of_code_based_frames {m t : ℕ} {Fq : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 2]
    (hm : 0 < m) (hcard : Fintype.card Fq = 2 ^ m) :
    IsUnitNormFrame (codeBasedFrame m t Fq) ∧
      IsTightFrame (codeBasedFrame m t Fq) ∧
      spectralNorm (codeBasedFrame m t Fq) ^ 2 = (2 : ℝ) ^ (t * m) ∧
      worstCaseCoherence (codeBasedFrame m t Fq) ≤
        1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t - 1)) ∧
      averageCoherence (codeBasedFrame m t Fq) ≤
        worstCaseCoherence (codeBasedFrame m t Fq) / Real.sqrt ((2 : ℝ) ^ m) :=
  ⟨isUnitNormFrame_codeBasedFrame hcard,
    isTightFrame_codeBasedFrame hm hcard,
    spectralNorm_sq_codeBasedFrame hm hcard,
    worstCaseCoherence_codeBasedFrame_le hm hcard,
    averageCoherence_codeBasedFrame_le hm hcard⟩

/-- Concrete instantiation of **Theorem 4 (Geometry of code-based frames, lines 605–607)** on the
canonical finite field `GaloisField 2 m` (`𝔽_{2^m}`). -/
theorem geometry_of_code_based_frames_galoisField (m t : ℕ)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] (hm : 0 < m) :
    IsUnitNormFrame (codeBasedFrame m t (GaloisField 2 m)) ∧
      IsTightFrame (codeBasedFrame m t (GaloisField 2 m)) ∧
      spectralNorm (codeBasedFrame m t (GaloisField 2 m)) ^ 2 = (2 : ℝ) ^ (t * m) ∧
      worstCaseCoherence (codeBasedFrame m t (GaloisField 2 m)) ≤
        1 / Real.sqrt ((2 : ℝ) ^ (m - 2 * t - 1)) ∧
      averageCoherence (codeBasedFrame m t (GaloisField 2 m)) ≤
        worstCaseCoherence (codeBasedFrame m t (GaloisField 2 m)) / Real.sqrt ((2 : ℝ) ^ m) := by
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
  exact geometry_of_code_based_frames hm hcard

end Papers.arxiv_1105_4279

end
