module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Sobolev Inequalities on Non-Uniform Meshes

Weighted discrete `ℓ¹`, `ℓ²`, and `ℓ^∞` seminorms, first and second discrete derivatives, and
non-uniform mesh discrete Poincaré, Friedrichs, and affine interpolation error bounds of Hao Wang,
*A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 2.2 and Appendix C).

* Section 2.2 (lines 429–461): `discreteWeightedL1`, `discreteWeightedL2`, `discreteWeightedLinf`,
  `discreteLpNorm1`, `discreteLpNorm2`, `discreteLinfNorm`, `periodicLpNorm1`, `periodicLpNorm2`,
  `periodicLinfNorm`, `discreteFirstDeriv`, `dualMeshStep`, `discreteSecondDeriv`,
  `periodicFirstDeriv`, `periodicDualStep`, `periodicSecondDeriv`.
* Lemma 13 (lines 2462–2493): `prePoincareWeight`, `prePoincare_pointwise`.
* Lemma 14 (lines 2495–2546, line 1298): `discretePoincare_l1`,
  `discretePoincare_linf`, `discretePoincare_l2`, `discretePoincare_l2_linear`, and `*_sharp`.
* Lemma 15 (lines 2549–2585, line 1161): `discreteFriedrichs_l1`,
  `discreteFriedrichs_linf`, `discreteFriedrichs_l2`, `discreteFriedrichs_l2_uniform_bound`,
  `*_sharp`, and `discreteFriedrichs_linf_counterexample` (refuting omitted `j = L`).
* Theorem 16 (lines 2596–2635, line 1244): `discreteAffineInterp`,
  `boundOnIntErr_l1`, `boundOnIntErr_linf`, `boundOnIntErr_trapezoidal_l1`, `*_sharp`, and
  `boundOnIntErr_counterexample` (refuting `ε⁰` in `F_i` and missing square on `max(ε¹, ε²)`).
-/

public section
noncomputable section
namespace Papers.arxiv_1112_5480

/-! ### 1. Weighted Discrete `ℓ^p` Seminorms & Mesh-Step Maxima -/

/-- Weighted discrete `ℓ¹` seminorm `∑ i ∈ D, w i * |v i|` over a finite index set `D`. -/
def discreteWeightedL1 {ι : Type*} (D : Finset ι) (w v : ι → ℝ) : ℝ := ∑ i ∈ D, w i * |v i|
theorem discreteWeightedL1_def {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL1 D w v = ∑ i ∈ D, w i * |v i| := by rfl
@[simp] theorem discreteWeightedL1_apply {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL1 D w v = ∑ i ∈ D, w i * |v i| := by rfl

/-- Squared weighted discrete `ℓ²` seminorm `∑ i ∈ D, w i * (v i)^2` over `D`. -/
def discreteWeightedL2Sq {ι : Type*} (D : Finset ι) (w v : ι → ℝ) : ℝ := ∑ i ∈ D, w i * v i ^ 2
theorem discreteWeightedL2Sq_def {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL2Sq D w v = ∑ i ∈ D, w i * v i ^ 2 := by rfl
@[simp] theorem discreteWeightedL2Sq_apply {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL2Sq D w v = ∑ i ∈ D, w i * v i ^ 2 := by rfl

/-- Weighted discrete `ℓ²` seminorm `(∑ i ∈ D, w i * (v i)^2)^{1/2}` over `D`. -/
def discreteWeightedL2 {ι : Type*} (D : Finset ι) (w v : ι → ℝ) : ℝ :=
  Real.sqrt (discreteWeightedL2Sq D w v)
theorem discreteWeightedL2_def {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL2 D w v = Real.sqrt (∑ i ∈ D, w i * v i ^ 2) := by rfl
@[simp] theorem discreteWeightedL2_apply {ι : Type*} (D : Finset ι) (w v : ι → ℝ) :
    discreteWeightedL2 D w v = Real.sqrt (∑ i ∈ D, w i * v i ^ 2) := by rfl

/-- Nonnegative maximum `max (0, max_{i ∈ D} w i)` over a finite index set `D`. -/
def finsetMax {ι : Type*} (D : Finset ι) (w : ι → ℝ) : ℝ := D.fold max 0 w
theorem finsetMax_def {ι : Type*} (D : Finset ι) (w : ι → ℝ) :
    finsetMax D w = D.fold max 0 w := by rfl
@[simp] theorem finsetMax_empty {ι : Type*} (w : ι → ℝ) : finsetMax (∅ : Finset ι) w = 0 := by
  simp [finsetMax]
theorem finsetMax_le_iff {ι : Type*} {D : Finset ι} {w : ι → ℝ} {C : ℝ} :
    finsetMax D w ≤ C ↔ 0 ≤ C ∧ ∀ i ∈ D, w i ≤ C := Finset.fold_max_le C
theorem finsetMax_nonneg {ι : Type*} (D : Finset ι) (w : ι → ℝ) : 0 ≤ finsetMax D w :=
  (finsetMax_le_iff.mp le_rfl).1
theorem le_finsetMax {ι : Type*} {D : Finset ι} (w : ι → ℝ) {i : ι} (hi : i ∈ D) :
    w i ≤ finsetMax D w := (finsetMax_le_iff.mp le_rfl).2 i hi
theorem finsetMax_eq_sup' {ι : Type*} {D : Finset ι} (hD : D.Nonempty) {w : ι → ℝ}
    (hw : ∀ i ∈ D, 0 ≤ w i) : finsetMax D w = D.sup' hD w := by
  refine le_antisymm (finsetMax_le_iff.mpr ⟨?_, fun i hi ↦ Finset.le_sup' w hi⟩)
    (Finset.sup'_le hD w fun i hi ↦ le_finsetMax w hi)
  rcases hD with ⟨i₀, hi₀⟩; exact (hw i₀ hi₀).trans (Finset.le_sup' w hi₀)

/-- Discrete `ℓ^∞` seminorm `max_{i ∈ D} |v i|` over `D` (`0` if `D = ∅`). -/
def discreteWeightedLinf {ι : Type*} (D : Finset ι) (v : ι → ℝ) : ℝ := finsetMax D (fun i ↦ |v i|)
theorem discreteWeightedLinf_def {ι : Type*} (D : Finset ι) (v : ι → ℝ) :
    discreteWeightedLinf D v = finsetMax D (fun i ↦ |v i|) := by rfl
theorem discreteWeightedLinf_nonneg {ι : Type*} (D : Finset ι) (v : ι → ℝ) :
    0 ≤ discreteWeightedLinf D v := finsetMax_nonneg D _
theorem abs_le_discreteWeightedLinf {ι : Type*} {D : Finset ι} (v : ι → ℝ) {i : ι} (hi : i ∈ D) :
    |v i| ≤ discreteWeightedLinf D v := le_finsetMax (fun j ↦ |v j|) hi
theorem discreteWeightedLinf_le_iff {ι : Type*} {D : Finset ι} {v : ι → ℝ} {C : ℝ} :
    discreteWeightedLinf D v ≤ C ↔ 0 ≤ C ∧ ∀ i ∈ D, |v i| ≤ C := finsetMax_le_iff
theorem discreteWeightedLinf_eq_sup' {ι : Type*} {D : Finset ι} (hD : D.Nonempty) (v : ι → ℝ) :
    discreteWeightedLinf D v = D.sup' hD (fun i ↦ |v i|) :=
  finsetMax_eq_sup' hD fun i _ ↦ abs_nonneg (v i)

/-- Weighted discrete `ℓ¹` seminorm `∑ i : Fin n, w i * |v i|` on `Fin n`. -/
def discreteLpNorm1 {n : ℕ} (w v : Fin n → ℝ) : ℝ := discreteWeightedL1 Finset.univ w v
theorem discreteLpNorm1_def {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm1 w v = ∑ i : Fin n, w i * |v i| := by rfl
@[simp] theorem discreteLpNorm1_apply {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm1 w v = ∑ i : Fin n, w i * |v i| := by rfl

/-- Squared weighted discrete `ℓ²` seminorm `∑ i : Fin n, w i * (v i)^2` on `Fin n`. -/
def discreteLpNorm2Sq {n : ℕ} (w v : Fin n → ℝ) : ℝ := discreteWeightedL2Sq Finset.univ w v
theorem discreteLpNorm2Sq_def {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm2Sq w v = ∑ i : Fin n, w i * v i ^ 2 := by rfl
@[simp] theorem discreteLpNorm2Sq_apply {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm2Sq w v = ∑ i : Fin n, w i * v i ^ 2 := by rfl

/-- Weighted discrete `ℓ²` seminorm `(∑ i : Fin n, w i * (v i)^2)^{1/2}` on `Fin n`. -/
def discreteLpNorm2 {n : ℕ} (w v : Fin n → ℝ) : ℝ := discreteWeightedL2 Finset.univ w v
theorem discreteLpNorm2_def {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm2 w v = Real.sqrt (∑ i : Fin n, w i * v i ^ 2) := by rfl
@[simp] theorem discreteLpNorm2_apply {n : ℕ} (w v : Fin n → ℝ) :
    discreteLpNorm2 w v = Real.sqrt (∑ i : Fin n, w i * v i ^ 2) := by rfl

/-- Discrete `ℓ^∞` norm `max_{i : Fin n} |v i|` on `Fin n` (`0` when `n = 0`). -/
def discreteLinfNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := discreteWeightedLinf Finset.univ v
theorem discreteLinfNorm_def {n : ℕ} (v : Fin n → ℝ) :
    discreteLinfNorm v = discreteWeightedLinf Finset.univ v := by rfl
theorem discreteLinfNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ discreteLinfNorm v :=
  discreteWeightedLinf_nonneg Finset.univ v
theorem abs_le_discreteLinfNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ discreteLinfNorm v := abs_le_discreteWeightedLinf v (Finset.mem_univ i)
theorem discreteLinfNorm_le_iff {n : ℕ} {v : Fin n → ℝ} {C : ℝ} :
    discreteLinfNorm v ≤ C ↔ 0 ≤ C ∧ ∀ i : Fin n, |v i| ≤ C := by
  simp [discreteLinfNorm, discreteWeightedLinf_le_iff]

/-- Nonnegative maximum `max_{i : Fin n} w i` (`0` when `n = 0`). -/
def finMax {n : ℕ} (w : Fin n → ℝ) : ℝ := finsetMax Finset.univ w
theorem finMax_def {n : ℕ} (w : Fin n → ℝ) : finMax w = finsetMax Finset.univ w := by rfl
theorem finMax_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ finMax w := finsetMax_nonneg Finset.univ w
theorem le_finMax {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : w i ≤ finMax w :=
  le_finsetMax w (Finset.mem_univ i)
theorem finMax_le_iff {n : ℕ} {w : Fin n → ℝ} {C : ℝ} :
    finMax w ≤ C ↔ 0 ≤ C ∧ ∀ i : Fin n, w i ≤ C := by simp [finMax, finsetMax_le_iff]

/-- Interior node index set `{i : Fin (M + 1) | 0 < i.val ∧ i.val < M}` (`2 ≤ i ≤ L - 1`). -/
def interiorNodes (M : ℕ) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun i : Fin (M + 1) ↦ 0 < i.val ∧ i.val < M
@[simp] theorem mem_interiorNodes_iff {M : ℕ} {i : Fin (M + 1)} :
    i ∈ interiorNodes M ↔ 0 < i.val ∧ i.val < M := by simp [interiorNodes]

/-- Maximum `max_{2 ≤ i ≤ L - 1} w i` over interior nodes `interiorNodes M` (`0` if `M ≤ 1`). -/
def interiorMax {M : ℕ} (w : Fin (M + 1) → ℝ) : ℝ := finsetMax (interiorNodes M) w
theorem interiorMax_def {M : ℕ} (w : Fin (M + 1) → ℝ) :
    interiorMax w = finsetMax (interiorNodes M) w := by rfl
theorem interiorMax_nonneg {M : ℕ} (w : Fin (M + 1) → ℝ) : 0 ≤ interiorMax w :=
  finsetMax_nonneg (interiorNodes M) w
theorem le_interiorMax {M : ℕ} (w : Fin (M + 1) → ℝ) {i : Fin (M + 1)}
    (h0 : 0 < i.val) (hM : i.val < M) : w i ≤ interiorMax w :=
  le_finsetMax w (mem_interiorNodes_iff.mpr ⟨h0, hM⟩)
theorem interiorMax_le_finMax {M : ℕ} (w : Fin (M + 1) → ℝ) : interiorMax w ≤ finMax w :=
  finsetMax_le_iff.mpr ⟨finMax_nonneg w, fun i _ ↦ le_finMax w i⟩

/-- Weighted discrete `ℓ¹` seminorm over `{1, ..., n} ⊂ ℤ`. -/
def periodicLpNorm1 (n : ℕ) (w v : ℤ → ℝ) : ℝ := discreteWeightedL1 (Finset.Icc (1 : ℤ) n) w v
theorem periodicLpNorm1_def (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm1 n w v = ∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * |v ℓ| := by rfl
@[simp] theorem periodicLpNorm1_apply (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm1 n w v = ∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * |v ℓ| := by rfl

/-- Squared weighted discrete `ℓ²` seminorm over `{1, ..., n} ⊂ ℤ`. -/
def periodicLpNorm2Sq (n : ℕ) (w v : ℤ → ℝ) : ℝ := discreteWeightedL2Sq (Finset.Icc (1 : ℤ) n) w v
theorem periodicLpNorm2Sq_def (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm2Sq n w v = ∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * v ℓ ^ 2 := by rfl
@[simp] theorem periodicLpNorm2Sq_apply (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm2Sq n w v = ∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * v ℓ ^ 2 := by rfl

/-- Weighted discrete `ℓ²` seminorm over `{1, ..., n} ⊂ ℤ`. -/
def periodicLpNorm2 (n : ℕ) (w v : ℤ → ℝ) : ℝ := discreteWeightedL2 (Finset.Icc (1 : ℤ) n) w v
theorem periodicLpNorm2_def (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm2 n w v = Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * v ℓ ^ 2) := by rfl
@[simp] theorem periodicLpNorm2_apply (n : ℕ) (w v : ℤ → ℝ) :
    periodicLpNorm2 n w v = Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) n, w ℓ * v ℓ ^ 2) := by rfl

/-- Discrete `ℓ^∞` seminorm over `{1, ..., n} ⊂ ℤ`. -/
def periodicLinfNorm (n : ℕ) (v : ℤ → ℝ) : ℝ := discreteWeightedLinf (Finset.Icc (1 : ℤ) n) v
theorem periodicLinfNorm_def (n : ℕ) (v : ℤ → ℝ) :
    periodicLinfNorm n v = discreteWeightedLinf (Finset.Icc (1 : ℤ) n) v := by rfl

/-! ### 2. First and Second Discrete Derivatives & Dual Mesh Steps -/

/-- First discrete derivative `g'_k = (g_{k+1} - g_k) / ε¹_k` on `M` mesh intervals. -/
def discreteFirstDeriv {M : ℕ} (ε₁ : Fin M → ℝ) (g : Fin (M + 1) → ℝ) (k : Fin M) : ℝ :=
  (g k.succ - g k.castSucc) / ε₁ k
theorem discreteFirstDeriv_def {M : ℕ} (ε₁ : Fin M → ℝ) (g : Fin (M + 1) → ℝ) (k : Fin M) :
    discreteFirstDeriv ε₁ g k = (g k.succ - g k.castSucc) / ε₁ k := by rfl
@[simp] theorem discreteFirstDeriv_apply {M : ℕ} (ε₁ : Fin M → ℝ) (g : Fin (M + 1) → ℝ)
    (k : Fin M) : discreteFirstDeriv ε₁ g k = (g k.succ - g k.castSucc) / ε₁ k := by rfl
theorem discreteFirstDeriv_sub {M : ℕ} (ε₁ : Fin M → ℝ) (f g : Fin (M + 1) → ℝ) (k : Fin M) :
    discreteFirstDeriv ε₁ (f - g) k = discreteFirstDeriv ε₁ f k - discreteFirstDeriv ε₁ g k := by
  simp only [discreteFirstDeriv_apply, Pi.sub_apply]; ring

/-- Dual (trapezoidal) interior mesh step `ε̄_j = (ε_j + ε_{j+1}) / 2` on `M + 1` edges. -/
def dualMeshStep {M : ℕ} (ε₁ : Fin (M + 1) → ℝ) (j : Fin M) : ℝ := (ε₁ j.castSucc + ε₁ j.succ) / 2
theorem dualMeshStep_def {M : ℕ} (ε₁ : Fin (M + 1) → ℝ) (j : Fin M) :
    dualMeshStep ε₁ j = (ε₁ j.castSucc + ε₁ j.succ) / 2 := by rfl
@[simp] theorem dualMeshStep_apply {M : ℕ} (ε₁ : Fin (M + 1) → ℝ) (j : Fin M) :
    dualMeshStep ε₁ j = (ε₁ j.castSucc + ε₁ j.succ) / 2 := by rfl

/-- Second discrete derivative `f''_j = (f'_{j+1} - f'_j) / ε²_j` at interior nodes `j : Fin m`. -/
def discreteSecondDeriv {m : ℕ} (ε₁ : Fin (m + 1) → ℝ) (ε₂ : Fin m → ℝ)
    (f : Fin (m + 2) → ℝ) (j : Fin m) : ℝ := discreteFirstDeriv ε₂ (discreteFirstDeriv ε₁ f) j
theorem discreteSecondDeriv_def {m : ℕ} (ε₁ : Fin (m + 1) → ℝ) (ε₂ : Fin m → ℝ)
    (f : Fin (m + 2) → ℝ) (j : Fin m) :
    discreteSecondDeriv ε₁ ε₂ f j = discreteFirstDeriv ε₂ (discreteFirstDeriv ε₁ f) j := by rfl
@[simp] theorem discreteSecondDeriv_apply {m : ℕ} (ε₁ : Fin (m + 1) → ℝ) (ε₂ : Fin m → ℝ)
    (f : Fin (m + 2) → ℝ) (j : Fin m) : discreteSecondDeriv ε₁ ε₂ f j =
      (discreteFirstDeriv ε₁ f j.succ - discreteFirstDeriv ε₁ f j.castSucc) / ε₂ j := by rfl
theorem discreteSecondDeriv_sub {m : ℕ} (ε₁ : Fin (m + 1) → ℝ) (ε₂ : Fin m → ℝ)
    (f g : Fin (m + 2) → ℝ) (j : Fin m) : discreteSecondDeriv ε₁ ε₂ (f - g) j =
      discreteSecondDeriv ε₁ ε₂ f j - discreteSecondDeriv ε₁ ε₂ g j := by
  simp only [discreteSecondDeriv_apply, discreteFirstDeriv_sub]; ring

/-- First discrete derivative `(v j - v (j - 1)) / ε j` for `ℤ`-indexed mesh vectors. -/
def periodicFirstDeriv (ε v : ℤ → ℝ) (j : ℤ) : ℝ := (v j - v (j - 1)) / ε j
theorem periodicFirstDeriv_def (ε v : ℤ → ℝ) (j : ℤ) :
    periodicFirstDeriv ε v j = (v j - v (j - 1)) / ε j := by rfl
@[simp] theorem periodicFirstDeriv_apply (ε v : ℤ → ℝ) (j : ℤ) :
    periodicFirstDeriv ε v j = (v j - v (j - 1)) / ε j := by rfl

/-- Dual trapezoidal mesh step `(ε j + ε (j + 1)) / 2` for `ℤ`-indexed mesh vectors. -/
def periodicDualStep (ε : ℤ → ℝ) (j : ℤ) : ℝ := (ε j + ε (j + 1)) / 2
theorem periodicDualStep_def (ε : ℤ → ℝ) (j : ℤ) :
    periodicDualStep ε j = (ε j + ε (j + 1)) / 2 := by rfl
@[simp] theorem periodicDualStep_apply (ε : ℤ → ℝ) (j : ℤ) :
    periodicDualStep ε j = (ε j + ε (j + 1)) / 2 := by rfl

/-- Second discrete derivative `(v' (j + 1) - v' j) / ε̄ j` for `ℤ`-indexed mesh vectors. -/
def periodicSecondDeriv (ε v : ℤ → ℝ) (j : ℤ) : ℝ :=
  (periodicFirstDeriv ε v (j + 1) - periodicFirstDeriv ε v j) / periodicDualStep ε j
theorem periodicSecondDeriv_def (ε v : ℤ → ℝ) (j : ℤ) : periodicSecondDeriv ε v j =
    (periodicFirstDeriv ε v (j + 1) - periodicFirstDeriv ε v j) / periodicDualStep ε j := by rfl
@[simp] theorem periodicSecondDeriv_apply (ε v : ℤ → ℝ) (j : ℤ) : periodicSecondDeriv ε v j =
    (periodicFirstDeriv ε v (j + 1) - periodicFirstDeriv ε v j) / periodicDualStep ε j := by rfl

/-- Telescoping identity `g b - g a = ∑_{a ≤ k < b} ε₁ k * g' k` when `a ≤ b` and `ε₁ k ≠ 0`. -/
theorem sub_eq_sum_discreteFirstDeriv {M : ℕ} {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, ε₁ k ≠ 0) (g : Fin (M + 1) → ℝ) {a b : Fin (M + 1)} (hab : a ≤ b) :
    g b - g a = ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ a.val ≤ k.val ∧ k.val < b.val),
      ε₁ k * discreteFirstDeriv ε₁ g k := by
  have hstep : ∀ k : Fin M, ε₁ k * discreteFirstDeriv ε₁ g k = g k.succ - g k.castSucc := fun k ↦ by
    simp [discreteFirstDeriv_apply, mul_div_cancel₀ _ (hε₁ k)]
  simp_rw [hstep]; rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  let G : ℕ → ℝ := fun n ↦ if hn : n < M + 1 then g ⟨n, hn⟩ else 0
  have hG : ∀ (n : ℕ) (hn : n < M + 1), G n = g ⟨n, hn⟩ := fun n hn ↦ dite_eq_left hn
  have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ av ≤ k.val ∧ k.val < bv),
      (g k.succ - g k.castSucc)) = ∑ n ∈ Finset.Ico av bv, (G (n + 1) - G n) := by
    refine Finset.sum_bij (fun k _ ↦ k.val) (fun _ hk ↦ by simpa using hk)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_) fun k _ ↦ ?_
    · rw [Finset.mem_Ico] at hn; exact ⟨⟨n, by omega⟩, by simp [hn.1, hn.2], rfl⟩
    · rw [hG (k.val + 1) (by omega), hG k.val (by omega)]; rfl
  rw [hbij, Finset.sum_Ico_sub G hab, hG bv hb, hG av ha]

/-! ### 3. Pre-Poincaré Pointwise Estimate (`\label{Lemma:PrePoincare}`) -/

/-- Pre-Poincaré kernel weight `φ_{i,k}` (`\label{Lemma:PrePoincare}`). -/
def prePoincareWeight {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) (k : Fin M) : ℝ :=
  if k.succ ≤ i then ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ ℓ ≤ k.castSucc), ε₀ ℓ
  else ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ k.succ ≤ ℓ), ε₀ ℓ
theorem prePoincareWeight_def {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) (i : Fin (M + 1)) (k : Fin M) :
    prePoincareWeight ε₀ i k =
      if k.succ ≤ i then ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ ℓ ≤ k.castSucc), ε₀ ℓ
      else ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ k.succ ≤ ℓ), ε₀ ℓ := by rfl
theorem prePoincareWeight_nonneg {M : ℕ} {ε₀ : Fin (M + 1) → ℝ}
    (hε₀ : ∀ ℓ : Fin (M + 1), 0 ≤ ε₀ ℓ) (i : Fin (M + 1)) (k : Fin M) :
    0 ≤ prePoincareWeight ε₀ i k := by
  rw [prePoincareWeight_def]; split_ifs <;> exact Finset.sum_nonneg fun ℓ _ ↦ hε₀ ℓ

private lemma abs_sub_le_sum_between {M : ℕ} {ε₁ : Fin M → ℝ} (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    (g : Fin (M + 1) → ℝ) {a b : Fin (M + 1)} (hab : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ a.val ≤ k.val ∧ k.val < b.val),
      ε₁ k * |discreteFirstDeriv ε₁ g k| := by
  rw [sub_eq_sum_discreteFirstDeriv (fun k ↦ (hε₁ k).ne') g hab]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hε₁ k)]

/-- Pointwise discrete pre-Poincaré bound (`\label{Lemma:PrePoincare}`): if `∑ j, ε₀ j * g j = 0`
with `ε₀ > 0` and `ε₁ > 0`, then `|g i| ≤ (1 / ∑ j, ε₀ j) * ∑ k, ε₁ k * |g' k| * φ_{i,k}`. -/
theorem prePoincare_pointwise {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) (i : Fin (M + 1)) :
    |g i| ≤ (1 / ∑ j : Fin (M + 1), ε₀ j) *
      ∑ k : Fin M, ε₁ k * |discreteFirstDeriv ε₁ g k| * prePoincareWeight ε₀ i k := by
  have hh : 0 < ∑ j : Fin (M + 1), ε₀ j := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  rw [one_div_mul_eq_div, le_div_iff₀ hh, mul_comm, ← abs_of_pos hh, ← abs_mul,
    show (∑ j, ε₀ j) * g i = ∑ j, ε₀ j * (g i - g j) by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, sub_zero]]
  let between (j : Fin (M + 1)) (k : Fin M) : Prop :=
    (j ≤ k.castSucc ∧ k.succ ≤ i) ∨ (i ≤ k.castSucc ∧ k.succ ≤ j)
  have hstep1 : |∑ j : Fin (M + 1), ε₀ j * (g i - g j)| ≤ ∑ j : Fin (M + 1), ε₀ j *
      ∑ k : Fin M, if between j k then ε₁ k * |discreteFirstDeriv ε₁ g k| else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hε₀ j)]; refine mul_le_mul_of_nonneg_left ?_ (hε₀ j).le
    rw [← Finset.sum_filter]
    rcases le_total j i with hji | hij
    · refine (abs_sub_le_sum_between hε₁ g hji).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
      ext k; simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]; omega
    · rw [abs_sub_comm]
      refine (abs_sub_le_sum_between hε₁ g hij).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
      ext k; simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]; omega
  refine hstep1.trans (le_of_eq ?_)
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_ite, mul_zero]; rw [prePoincareWeight_def]; split_ifs with hki
  · have hc : ∀ j, between j k ↔ j ≤ k.castSucc := fun j ↦ by
      simp only [between, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hki ⊢; omega
    simp_rw [hc, ← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · have hc : ∀ j, between j k ↔ k.succ ≤ j := fun j ↦ by
      simp only [between, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hki ⊢; omega
    simp_rw [hc, ← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### 4. Discrete Poincaré Inequality (`\label{Lemma:DiscPoincareNonUniMesh}`) -/

private lemma card_filter_lt_le {M : ℕ} (n : ℕ) :
    (Finset.univ.filter (fun k : Fin M ↦ k.val < n)).card ≤ n := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine (Finset.card_le_card fun m hm ↦ ?_).trans (Finset.card_range n).le
  rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2

private lemma card_filter_ge_le {M : ℕ} (n : ℕ) :
    (Finset.univ.filter (fun k : Fin M ↦ n ≤ k.val)).card ≤ M - n := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, ← Nat.card_Ico n M]
  refine Finset.card_le_card fun m hm ↦ ?_
  rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
  exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩

private lemma weighted_cs_sq {ι : Type*} (S : Finset ι) {w : ι → ℝ} (hw : ∀ k ∈ S, 0 ≤ w k)
    (v : ι → ℝ) : (∑ k ∈ S, w k * |v k|) ^ 2 ≤ (∑ k ∈ S, w k) * ∑ k ∈ S, w k * v k ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ Real.sqrt (w k))
    (fun k ↦ Real.sqrt (w k) * |v k|)
  have hl : (∑ k ∈ S, Real.sqrt (w k) * (Real.sqrt (w k) * |v k|)) = ∑ k ∈ S, w k * |v k| :=
    Finset.sum_congr rfl fun k hk ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw k hk)]
  have hr1 : (∑ k ∈ S, Real.sqrt (w k) ^ 2) = ∑ k ∈ S, w k :=
    Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hw k hk)
  have hr2 : (∑ k ∈ S, (Real.sqrt (w k) * |v k|) ^ 2) = ∑ k ∈ S, w k * v k ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [mul_pow, Real.sq_sqrt (hw k hk), sq_abs]
  rwa [hl, hr1, hr2] at h1

private lemma mul_le_max_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ max a b ^ 2 := by
  rw [sq]; exact mul_le_mul (le_max_left a b) (le_max_right a b) hb (ha.trans (le_max_left a b))

private lemma sqrt_mul_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ max a b :=
  (Real.sqrt_le_sqrt (mul_le_max_sq ha hb)).trans (Real.sqrt_sq (ha.trans (le_max_left a b))).le

private lemma sum_mul_prePoincareWeight_le {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) (k : Fin M) :
    (∑ i : Fin (M + 1), ε₀ i * prePoincareWeight ε₀ i k) ≤
      (1 / 2) * (∑ i : Fin (M + 1), ε₀ i) ^ 2 := by
  let p : Fin (M + 1) → Prop := fun ℓ ↦ ℓ ≤ k.castSucc
  let A := ∑ ℓ ∈ Finset.univ.filter p, ε₀ ℓ
  let B := ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ ¬ p ℓ), ε₀ ℓ
  have hnot : ∀ ℓ : Fin (M + 1), k.succ ≤ ℓ ↔ ¬ p ℓ := fun ℓ ↦ by
    simp only [p, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  have hB : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ k.succ ≤ ℓ), ε₀ ℓ) = B :=
    Finset.sum_congr (by ext ℓ; simp [hnot ℓ]) fun _ _ ↦ rfl
  have hAB : A + B = ∑ i : Fin (M + 1), ε₀ i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ p ε₀
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p
    (fun i ↦ ε₀ i * prePoincareWeight ε₀ i k)]
  have h1 : (∑ i ∈ Finset.univ.filter p, ε₀ i * prePoincareWeight ε₀ i k) = A * B := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [prePoincareWeight_def,
      ite_eq_right ((hnot i).not.mpr (not_not.mpr (Finset.mem_filter.mp hi).2)), hB]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ ¬ p i),
      ε₀ i * prePoincareWeight ε₀ i k) = B * A := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [prePoincareWeight_def, ite_eq_left ((hnot i).mpr (Finset.mem_filter.mp hi).2)]
  rw [h1, h2, ← hAB]; nlinarith [sq_nonneg (A - B)]

private lemma sum_eps0_le_mul_finMax {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) :
    (∑ i : Fin (M + 1), ε₀ i) ≤ (M + 1 : ℝ) * finMax ε₀ :=
  (Finset.sum_le_sum fun i _ ↦ le_finMax ε₀ i).trans (by simp [Nat.cast_add])

private lemma sum_mul_const_sum {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) (c : ℝ) (a : Fin M → ℝ) :
    (∑ i : Fin (M + 1), ε₀ i * (c * ∑ k : Fin M, a k * prePoincareWeight ε₀ i k)) =
      c * ∑ k : Fin M, (∑ i : Fin (M + 1), ε₀ i * prePoincareWeight ε₀ i k) * a k := by
  simp_rw [← mul_assoc, mul_comm (ε₀ _) c, mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma two_mul_sum_range_ite_le :
    ∀ (M i : ℕ), i ≤ M →
      2 * (∑ k ∈ Finset.range M, if k < i then k + 1 else M - k) ≤ M * (M + 1)
  | 0, _, _ => by simp
  | M + 1, i, hi => by
      rw [Finset.sum_range_succ]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have hc : (∑ k ∈ Finset.range M, if k < M + 1 then k + 1 else M + 1 - k) =
            ∑ k ∈ Finset.range M, if k < M then k + 1 else M - k :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk; simp [hk, Nat.lt_succ_of_lt hk]
        rw [hc, ite_eq_left (Nat.lt_succ_self M)]; linarith [two_mul_sum_range_ite_le M M le_rfl]
      · have hle : (∑ k ∈ Finset.range M, if k < i then k + 1 else M + 1 - k) ≤
            (∑ k ∈ Finset.range M, if k < i then k + 1 else M - k) + M := by
          simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.range M)
            (g := fun k ↦ (if k < i then k + 1 else M - k) + 1) fun k hk ↦ by
              rw [Finset.mem_range] at hk; split_ifs <;> omega
        rw [ite_eq_right (by omega : ¬ M < i), Nat.add_sub_cancel_left]
        linarith [two_mul_sum_range_ite_le M i (Nat.lt_succ_iff.mp hlt)]

private lemma sum_prePoincareWeight_le {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} (i : Fin (M + 1)) :
    (∑ k : Fin M, prePoincareWeight ε₀ i k) ≤ (1 / 2) * (M + 1 : ℝ) ^ 2 * finMax ε₀ := by
  have hterm : ∀ k : Fin M, prePoincareWeight ε₀ i k ≤
      ((if k.val < i.val then k.val + 1 else M - k.val : ℕ) : ℝ) * finMax ε₀ := fun k ↦ by
    have hiff : k.succ ≤ i ↔ k.val < i.val := by simp [Fin.le_def, Fin.val_succ]
    rw [prePoincareWeight_def]; simp_rw [hiff]; split_ifs with h1
    · have hf : Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ ℓ ≤ k.castSucc) =
          Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ ℓ.val < k.val + 1) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
          Fin.val_castSucc]; omega
      rw [hf]; refine (Finset.sum_le_sum fun ℓ _ ↦ le_finMax ε₀ ℓ).trans ?_
      simpa using mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_filter_lt_le (k.val + 1))) (finMax_nonneg ε₀)
    · have hf : Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ k.succ ≤ ℓ) =
          Finset.univ.filter (fun ℓ : Fin (M + 1) ↦ k.val + 1 ≤ ℓ.val) := by
        ext ℓ; simp [Fin.le_def]
      rw [hf]; refine (Finset.sum_le_sum fun ℓ _ ↦ le_finMax ε₀ ℓ).trans ?_
      have hc := card_filter_ge_le (M := M + 1) (k.val + 1); rw [Nat.add_sub_add_right] at hc
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (finMax_nonneg ε₀)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun k ↦ ((if k < i.val then k + 1 else M - k : ℕ) : ℝ)), ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_right ?_ (finMax_nonneg ε₀)
  have hle2 : 2 * (∑ k ∈ Finset.range M, if k < i.val then k + 1 else M - k) ≤ (M + 1) ^ 2 :=
    (two_mul_sum_range_ite_le M i.val (Nat.le_of_lt_succ i.isLt)).trans (by nlinarith)
  have hcast : (2 : ℝ) * ((∑ k ∈ Finset.range M, if k < i.val then k + 1 else M - k : ℕ) : ℝ) ≤
      (M + 1 : ℝ) ^ 2 := by exact_mod_cast hle2
  linarith

private lemma discreteLpNorm1_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k)
    (v : Fin n → ℝ) : 0 ≤ discreteLpNorm1 w v := by
  rw [discreteLpNorm1_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le (abs_nonneg _)

/-- Sharp `ℓ¹` discrete Poincaré inequality (`\label{Lemma:DiscPoincareNonUniMesh}`). -/
theorem discretePoincare_l1_sharp {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLpNorm1 ε₀ g ≤
      (1 / 2) * (((M + 1 : ℝ) ^ 2 * finMax ε₀ ^ 2) / ∑ j : Fin (M + 1), ε₀ j) *
        discreteLpNorm1 ε₁ (discreteFirstDeriv ε₁ g) := by
  set h := ∑ j : Fin (M + 1), ε₀ j
  have hh : 0 < h := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  have hsq : h ^ 2 ≤ (M + 1 : ℝ) ^ 2 * finMax ε₀ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hh.le (sum_eps0_le_mul_finMax ε₀) 2
  simp only [discreteLpNorm1_apply]
  refine ((Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (prePoincare_pointwise hε₀ hε₁ hmean i) (hε₀ i).le).trans
    (le_of_eq (sum_mul_const_sum ε₀ (1 / h)
      (fun k ↦ ε₁ k * |discreteFirstDeriv ε₁ g k|)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun k ↦ ((1 / 2) * (M + 1 : ℝ) ^ 2 * finMax ε₀ ^ 2) *
      (ε₁ k * |discreteFirstDeriv ε₁ g k|)) fun k _ ↦ ?_) (by positivity)).trans
    (le_of_eq (by rw [← Finset.mul_sum]; ring))
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hε₁ k).le (abs_nonneg _))
  linarith [sum_mul_prePoincareWeight_le ε₀ k, hsq]

/-- `ℓ¹` discrete Poincaré inequality (`\label{Lemma:DiscPoincareNonUniMesh}`, `p = 1`). -/
theorem discretePoincare_l1 {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLpNorm1 ε₀ g ≤
      (1 / 2) * (((M + 1 : ℝ) ^ 2 * max (finMax ε₀) (finMax ε₁) ^ 2) / ∑ j : Fin (M + 1), ε₀ j) *
        discreteLpNorm1 ε₁ (discreteFirstDeriv ε₁ g) := by
  have hh : 0 < ∑ j : Fin (M + 1), ε₀ j := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  exact (discretePoincare_l1_sharp hε₀ hε₁ hmean).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (finMax_nonneg ε₀) (le_max_left _ _) 2) (by positivity)) hh.le)
      (by norm_num)) (discreteLpNorm1_nonneg hε₁ _))

/-- Sharp `ℓ^∞` discrete Poincaré inequality (`\label{Lemma:DiscPoincareNonUniMesh}`). -/
theorem discretePoincare_linf_sharp {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLinfNorm g ≤
      (1 / 2) * (((M + 1 : ℝ) ^ 2 * finMax ε₀ * finMax ε₁) / ∑ j : Fin (M + 1), ε₀ j) *
        discreteLinfNorm (discreteFirstDeriv ε₁ g) := by
  have hh : 0 < ∑ j : Fin (M + 1), ε₀ j := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  rw [discreteLinfNorm_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) (div_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (finMax_nonneg ε₀)) (finMax_nonneg ε₁)) hh.le))
    (discreteLinfNorm_nonneg _), fun i ↦ (prePoincare_pointwise hε₀ hε₁ hmean i).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul (le_finMax ε₁ k) (abs_le_discreteLinfNorm _ k) (abs_nonneg _) (finMax_nonneg ε₁))
    (prePoincareWeight_nonneg (fun j ↦ (hε₀ j).le) i k)) (by positivity)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_prePoincareWeight_le i)
    (mul_nonneg (finMax_nonneg ε₁) (discreteLinfNorm_nonneg _))) (by positivity)).trans
    (le_of_eq (by ring))

/-- `ℓ^∞` discrete Poincaré inequality (`\label{Lemma:DiscPoincareNonUniMesh}`, `p = ∞`). -/
theorem discretePoincare_linf {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLinfNorm g ≤
      (1 / 2) * (((M + 1 : ℝ) ^ 2 * max (finMax ε₀) (finMax ε₁) ^ 2) / ∑ j : Fin (M + 1), ε₀ j) *
        discreteLinfNorm (discreteFirstDeriv ε₁ g) := by
  have hh : 0 < ∑ j : Fin (M + 1), ε₀ j := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  have hp := mul_le_max_sq (finMax_nonneg ε₀) (finMax_nonneg ε₁)
  exact (discretePoincare_linf_sharp hε₀ hε₁ hmean).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (M + 1 : ℝ)])
      hh.le) (by norm_num)) (discreteLinfNorm_nonneg _))

/-- Sharp `ℓ²` discrete Poincaré inequality via Schur / Cauchy–Schwarz. -/
theorem discretePoincare_l2_sharp {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLpNorm2 ε₀ g ≤
      (1 / 2) * (M + 1 : ℝ) * Real.sqrt (finMax ε₀ * finMax ε₁) *
        discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ g) := by
  set h := ∑ j : Fin (M + 1), ε₀ j
  have hh : 0 < h := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  set C := (1 / h ^ 2) * ((1 / 2) * (M + 1 : ℝ) ^ 2 * finMax ε₀ * finMax ε₁)
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (finMax_nonneg ε₀)) (finMax_nonneg ε₁))
  have hsq_pt : ∀ i : Fin (M + 1), g i ^ 2 ≤ C * ∑ k : Fin M,
      (ε₁ k * discreteFirstDeriv ε₁ g k ^ 2) * prePoincareWeight ε₀ i k := fun i ↦ by
    have hpt_sq := pow_le_pow_left₀ (abs_nonneg _) (prePoincare_pointwise hε₀ hε₁ hmean i) 2
    rw [sq_abs, mul_pow, one_div_pow, show (∑ k : Fin M, ε₁ k * |discreteFirstDeriv ε₁ g k| *
        prePoincareWeight ε₀ i k) = ∑ k : Fin M, (ε₁ k * prePoincareWeight ε₀ i k) *
        |discreteFirstDeriv ε₁ g k| from Finset.sum_congr rfl fun _ _ ↦ by ring] at hpt_sq
    have hcs := weighted_cs_sq (Finset.univ : Finset (Fin M))
      (fun k _ ↦ mul_nonneg (hε₁ k).le (prePoincareWeight_nonneg (fun j ↦ (hε₀ j).le) i k))
      (discreteFirstDeriv ε₁ g)
    have hrow : (∑ k : Fin M, ε₁ k * prePoincareWeight ε₀ i k) ≤
        (1 / 2) * (M + 1 : ℝ) ^ 2 * finMax ε₀ * finMax ε₁ :=
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (le_finMax ε₁ k)
        (prePoincareWeight_nonneg (fun j ↦ (hε₀ j).le) i k)).trans (by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_prePoincareWeight_le i)
          (finMax_nonneg ε₁)).trans (le_of_eq (by ring)))
    have hd_nn : 0 ≤ ∑ k : Fin M, ε₁ k * prePoincareWeight ε₀ i k * discreteFirstDeriv ε₁ g k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (hε₁ k).le (prePoincareWeight_nonneg (fun j ↦ (hε₀ j).le) i k)) (sq_nonneg _)
    refine hpt_sq.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow hd_nn) (by positivity)).trans
        (le_of_eq ?_)))
    dsimp only [C]; rw [show (∑ k : Fin M, ε₁ k * prePoincareWeight ε₀ i k *
      discreteFirstDeriv ε₁ g k ^ 2) = ∑ k : Fin M, (ε₁ k * discreteFirstDeriv ε₁ g k ^ 2) *
      prePoincareWeight ε₀ i k from Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hsum_sq : (∑ i : Fin (M + 1), ε₀ i * g i ^ 2) ≤
      ((1 / 2) * (M + 1 : ℝ)) ^ 2 * (finMax ε₀ * finMax ε₁) *
        ∑ k : Fin M, ε₁ k * discreteFirstDeriv ε₁ g k ^ 2 := by
    refine ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq_pt i) (hε₀ i).le).trans
      (le_of_eq (sum_mul_const_sum ε₀ C (fun k ↦ ε₁ k * discreteFirstDeriv ε₁ g k ^ 2)))).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (sum_mul_prePoincareWeight_le ε₀ k)
        (mul_nonneg (hε₁ k).le (sq_nonneg _))) hC).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; dsimp only [C]; field_simp [pow_ne_zero 2 hh.ne']; ring
  simp only [discreteLpNorm2_apply]
  refine (Real.sqrt_le_sqrt hsum_sq).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (mul_nonneg (finMax_nonneg ε₀) (finMax_nonneg ε₁))),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Linear-factor `ℓ²` discrete Poincaré inequality (`APosteriori.tex` Section 3.3, line 1298). -/
theorem discretePoincare_l2_linear {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLpNorm2 ε₀ g ≤
      (1 / 2) * (M + 1 : ℝ) * max (finMax ε₀) (finMax ε₁) *
        discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ g) := by
  refine (discretePoincare_l2_sharp hε₀ hε₁ hmean).trans ?_
  rw [discreteLpNorm2_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_mul_le_max (finMax_nonneg ε₀) (finMax_nonneg ε₁)) (by positivity)) (Real.sqrt_nonneg _)

/-- `ℓ²` discrete Poincaré inequality (`\label{Lemma:DiscPoincareNonUniMesh}`, `p = 2`). -/
theorem discretePoincare_l2 {M : ℕ} {ε₀ : Fin (M + 1) → ℝ} {ε₁ : Fin M → ℝ}
    (hε₀ : ∀ j : Fin (M + 1), 0 < ε₀ j) (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {g : Fin (M + 1) → ℝ} (hmean : ∑ j : Fin (M + 1), ε₀ j * g j = 0) :
    discreteLpNorm2 ε₀ g ≤
      (1 / 2) * (((M + 1 : ℝ) ^ 2 * max (finMax ε₀) (finMax ε₁) ^ 2) / ∑ j : Fin (M + 1), ε₀ j) *
        discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ g) := by
  set h := ∑ j : Fin (M + 1), ε₀ j
  have hh : 0 < h := Finset.sum_pos (fun j _ ↦ hε₀ j) Finset.univ_nonempty
  set S := max (finMax ε₀) (finMax ε₁)
  have hS : 0 ≤ S := (finMax_nonneg ε₀).trans (le_max_left _ _)
  have hh_le : h ≤ (M + 1 : ℝ) * S :=
    (sum_eps0_le_mul_finMax ε₀).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  refine (discretePoincare_l2_linear hε₀ hε₁ hmean).trans ?_
  rw [discreteLpNorm2_apply]; refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : (M + 1 : ℝ) * S ≤ ((M + 1 : ℝ) ^ 2 * S ^ 2) / h := by
    rw [le_div_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hh_le (mul_nonneg (by positivity : 0 ≤ (M + 1 : ℝ)) hS)]
  linarith

/-! ### 5. Discrete Friedrichs Inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`) -/

private lemma dirichlet_left_abs_le {M : ℕ} {ε₁ : Fin M → ℝ} (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (i : Fin (M + 1)) :
    |f i| ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < i.val),
      ε₁ k * |discreteFirstDeriv ε₁ f k| := by
  simpa [hf0] using abs_sub_le_sum_between hε₁ f (Fin.zero_le i)

private lemma dirichlet_right_abs_le {M : ℕ} {ε₁ : Fin M → ℝ} (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hfM : f (Fin.last M) = 0) (i : Fin (M + 1)) :
    |f i| ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ i.val ≤ k.val),
      ε₁ k * |discreteFirstDeriv ε₁ f k| := by
  have h := abs_sub_le_sum_between hε₁ f (Fin.le_last i)
  rw [hfM, zero_sub, abs_neg, Fin.val_last] at h
  rwa [show Finset.univ.filter (fun k : Fin M ↦ i.val ≤ k.val ∧ k.val < M) =
    Finset.univ.filter (fun k : Fin M ↦ i.val ≤ k.val) by ext k; simp] at h

private lemma eq_zero_of_not_mem_interiorNodes {M : ℕ} {f : Fin (M + 1) → ℝ}
    (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) {i : Fin (M + 1)} (hi : i ∉ interiorNodes M) :
    f i = 0 := by
  rw [mem_interiorNodes_iff] at hi
  rcases eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = 0 := Fin.ext h0; rw [hi0, hf0]
  · have hiM : i.val = M := by have := i.isLt; omega
    have hil : i = Fin.last M := Fin.ext hiM; rw [hil, hfM]

private lemma card_interiorNodes_le (M : ℕ) : (interiorNodes M).card ≤ M :=
  (Finset.card_le_card (s := interiorNodes M)
    (t := Finset.univ.filter (fun i : Fin (M + 1) ↦ i.val < M)) fun i hi ↦ by
      simpa using (mem_interiorNodes_iff.mp hi).2).trans (card_filter_lt_le M)

/-- Sharp `ℓ¹` discrete Friedrichs inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`, `p = 1`). -/
theorem discreteFriedrichs_l1_sharp {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLpNorm1 ε₀ f ≤
      (1 / 2) * (M : ℝ) * interiorMax ε₀ * discreteLpNorm1 ε₁ (discreteFirstDeriv ε₁ f) := by
  simp only [discreteLpNorm1_apply]
  set D1 := ∑ k : Fin M, ε₁ k * |discreteFirstDeriv ε₁ f k|
  have hD1 : 0 ≤ D1 := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hε₁ k).le (abs_nonneg _)
  have hpt : ∀ i : Fin (M + 1), |f i| ≤ (1 / 2) * D1 := fun i ↦ by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ k.val < i.val)
      (fun k ↦ ε₁ k * |discreteFirstDeriv ε₁ f k|)
    rw [show Finset.univ.filter (fun k : Fin M ↦ ¬ k.val < i.val) =
      Finset.univ.filter (fun k : Fin M ↦ i.val ≤ k.val) by ext k; simp] at hpart
    linarith [dirichlet_left_abs_le hε₁ hf0 i, dirichlet_right_abs_le hε₁ hfM i]
  rw [(Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [eq_zero_of_not_mem_interiorNodes hf0 hfM hi, abs_zero, mul_zero]).symm]
  refine (Finset.sum_le_sum (g := fun _ ↦ interiorMax ε₀ * ((1 / 2) * D1)) fun i hi ↦ ?_).trans ?_
  · rcases mem_interiorNodes_iff.mp hi with ⟨h0, hM⟩
    exact mul_le_mul (le_interiorMax ε₀ h0 hM) (hpt i) (abs_nonneg _) (interiorMax_nonneg ε₀)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_interiorNodes_le M))
      (mul_nonneg (interiorMax_nonneg ε₀) (by positivity))).trans (le_of_eq (by ring))

/-- Repaired `ℓ¹` discrete Friedrichs inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`). -/
theorem discreteFriedrichs_l1 {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLpNorm1 ε₀ f ≤
      (1 / 2) * (M : ℝ) * max (interiorMax ε₀) (finMax ε₁) *
        discreteLpNorm1 ε₁ (discreteFirstDeriv ε₁ f) :=
  (discreteFriedrichs_l1_sharp ε₀ hε₁ hf0 hfM).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (discreteLpNorm1_nonneg hε₁ _))

/-- Sharp `ℓ^∞` discrete Friedrichs inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`). -/
theorem discreteFriedrichs_linf_sharp {M : ℕ} {ε₁ : Fin M → ℝ} (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLinfNorm f ≤
      (1 / 2) * (M : ℝ) * finMax ε₁ * discreteLinfNorm (discreteFirstDeriv ε₁ f) := by
  rw [discreteLinfNorm_le_iff]
  set C := finMax ε₁ * discreteLinfNorm (discreteFirstDeriv ε₁ f)
  have hC : 0 ≤ C := mul_nonneg (finMax_nonneg ε₁) (discreteLinfNorm_nonneg _)
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (finMax_nonneg ε₁)) (discreteLinfNorm_nonneg _),
    fun i ↦ ?_⟩
  have hL : |f i| ≤ (i.val : ℝ) * C :=
    (dirichlet_left_abs_le hε₁ hf0 i).trans ((Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (le_finMax ε₁ k) (abs_le_discreteLinfNorm _ k) (abs_nonneg _) (finMax_nonneg ε₁)).trans
      (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_lt_le i.val)) hC))
  have hR : |f i| ≤ ((M - i.val : ℕ) : ℝ) * C :=
    (dirichlet_right_abs_le hε₁ hfM i).trans ((Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (le_finMax ε₁ k) (abs_le_discreteLinfNorm _ k) (abs_nonneg _) (finMax_nonneg ε₁)).trans
      (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_ge_le i.val)) hC))
  have hsum : (i.val : ℝ) + ((M - i.val : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
  have h2 : 2 * |f i| ≤ (M : ℝ) * C := by nlinarith
  have hgoal : (1 / 2) * (M : ℝ) * finMax ε₁ * discreteLinfNorm (discreteFirstDeriv ε₁ f) =
      (1 / 2) * ((M : ℝ) * C) := by dsimp only [C]; ring
  linarith

/-- Repaired `ℓ^∞` discrete Friedrichs inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`). -/
theorem discreteFriedrichs_linf {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLinfNorm f ≤
      (1 / 2) * (M : ℝ) * max (interiorMax ε₀) (finMax ε₁) *
        discreteLinfNorm (discreteFirstDeriv ε₁ f) :=
  (discreteFriedrichs_linf_sharp hε₁ hf0 hfM).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (discreteLinfNorm_nonneg _))

private lemma four_mul_sum_Ico_min_le :
    ∀ M : ℕ, 4 * (∑ k ∈ Finset.Ico 1 M, min k (M - k)) ≤ M ^ 2
  | 0 | 1 => by simp
  | 2 => by decide
  | m + 3 => by
      have ih := four_mul_sum_Ico_min_le (m + 1)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)]
      have hs : (∑ k ∈ Finset.Ico 2 (m + 2), min k (m + 3 - k)) =
          ∑ j ∈ Finset.Ico 1 (m + 1), (min j (m + 1 - j) + 1) := by
        rw [← Finset.sum_Ico_add' (fun k ↦ min k (m + 3 - k)) 1 (m + 1) 1]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega
      rw [hs, Finset.sum_add_distrib, show (∑ _j ∈ Finset.Ico 1 (m + 1), 1) = m by
        simp [Nat.card_Ico], show min 1 (m + 3 - 1) = 1 by omega,
        show min (m + 2) (m + 3 - (m + 2)) = 1 by omega]; nlinarith

/-- Sharp `ℓ²` discrete Friedrichs inequality via Cauchy–Schwarz. -/
theorem discreteFriedrichs_l2_sharp {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLpNorm2 ε₀ f ≤
      (1 / 2) * (M : ℝ) * Real.sqrt (interiorMax ε₀ * finMax ε₁) *
        discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ f) := by
  set D2 := ∑ k : Fin M, ε₁ k * discreteFirstDeriv ε₁ f k ^ 2
  have hD2 : 0 ≤ D2 := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hε₁ k).le (sq_nonneg _)
  have hcs_sub : ∀ S : Finset (Fin M),
      (∑ k ∈ S, ε₁ k * |discreteFirstDeriv ε₁ f k|) ^ 2 ≤ (S.card : ℝ) * finMax ε₁ * D2 := fun S ↦
    (weighted_cs_sq S (fun k _ ↦ (hε₁ k).le) (discreteFirstDeriv ε₁ f)).trans
      (mul_le_mul ((Finset.sum_le_sum fun k _ ↦ le_finMax ε₁ k).trans (by simp))
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (hε₁ k).le (sq_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hε₁ k).le (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (finMax_nonneg ε₁)))
  have hpt_sq : ∀ i : Fin (M + 1),
      f i ^ 2 ≤ ((min i.val (M - i.val) : ℕ) : ℝ) * finMax ε₁ * D2 := fun i ↦ by
    rw [← sq_abs (f i)]
    rcases le_total i.val (M - i.val) with hmin | hmin
    · rw [min_eq_left hmin]
      exact (pow_le_pow_left₀ (abs_nonneg _) (dirichlet_left_abs_le hε₁ hf0 i) 2).trans
        ((hcs_sub _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_lt_le i.val)) (finMax_nonneg ε₁)) hD2))
    · rw [min_eq_right hmin]
      exact (pow_le_pow_left₀ (abs_nonneg _) (dirichlet_right_abs_le hε₁ hfM i) 2).trans
        ((hcs_sub _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_ge_le i.val)) (finMax_nonneg ε₁)) hD2))
  have hbij : (∑ i ∈ interiorNodes M, ((min i.val (M - i.val) : ℕ) : ℝ)) ≤
      (1 / 4) * (M : ℝ) ^ 2 := by
    have heq : (∑ i ∈ interiorNodes M, ((min i.val (M - i.val) : ℕ) : ℝ)) =
        ((∑ k ∈ Finset.Ico 1 M, min k (M - k) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_Ico.mpr (mem_interiorNodes_iff.mp hi))
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, mem_interiorNodes_iff.mpr hk, rfl⟩
    rw [heq]; have h4 : (4 : ℝ) * ((∑ k ∈ Finset.Ico 1 M, min k (M - k) : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 :=
      by exact_mod_cast four_mul_sum_Ico_min_le M
    linarith
  have hsum_sq : (∑ i : Fin (M + 1), ε₀ i * f i ^ 2) ≤
      ((1 / 2) * (M : ℝ)) ^ 2 * (interiorMax ε₀ * finMax ε₁) * D2 := by
    rw [(Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [eq_zero_of_not_mem_interiorNodes hf0 hfM hi, sq, mul_zero, mul_zero]).symm]
    refine (Finset.sum_le_sum (g := fun i ↦ interiorMax ε₀ *
        (((min i.val (M - i.val) : ℕ) : ℝ) * finMax ε₁ * D2)) fun i hi ↦ ?_).trans ?_
    · rcases mem_interiorNodes_iff.mp hi with ⟨h0, hM⟩
      exact mul_le_mul (le_interiorMax ε₀ h0 hM) (hpt_sq i) (sq_nonneg _) (interiorMax_nonneg ε₀)
    · rw [show (∑ i ∈ interiorNodes M, interiorMax ε₀ *
          (((min i.val (M - i.val) : ℕ) : ℝ) * finMax ε₁ * D2)) =
          (interiorMax ε₀ * finMax ε₁ * D2) *
          ∑ i ∈ interiorNodes M, ((min i.val (M - i.val) : ℕ) : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (mul_le_mul_of_nonneg_left hbij
        (mul_nonneg (mul_nonneg (interiorMax_nonneg ε₀) (finMax_nonneg ε₁)) hD2)).trans
        (le_of_eq (by ring))
  simp only [discreteLpNorm2_apply]
  refine (Real.sqrt_le_sqrt hsum_sq).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _)
    (mul_nonneg (interiorMax_nonneg ε₀) (finMax_nonneg ε₁))),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Repaired `ℓ²` discrete Friedrichs inequality (`\label{Lemma:DiscFriedrichNonUniMesh}`). -/
theorem discreteFriedrichs_l2 {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLpNorm2 ε₀ f ≤
      (1 / 2) * (M : ℝ) * max (interiorMax ε₀) (finMax ε₁) *
        discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ f) := by
  refine (discreteFriedrichs_l2_sharp ε₀ hε₁ hf0 hfM).trans ?_
  rw [discreteLpNorm2_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_mul_le_max (interiorMax_nonneg ε₀) (finMax_nonneg ε₁)) (by positivity))
    (Real.sqrt_nonneg _)

/-- Uniform-bound specialization of `discreteFriedrichs_l2` (`APosteriori.tex`, line 1161). -/
theorem discreteFriedrichs_l2_uniform_bound {M : ℕ} (ε₀ : Fin (M + 1) → ℝ) {ε₁ : Fin M → ℝ}
    (hε₁ : ∀ k : Fin M, 0 < ε₁ k) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₀_le : ∀ i ∈ interiorNodes M, ε₀ i ≤ ε) (hε₁_le : ∀ k : Fin M, ε₁ k ≤ ε)
    {f : Fin (M + 1) → ℝ} (hf0 : f 0 = 0) (hfM : f (Fin.last M) = 0) :
    discreteLpNorm2 ε₀ f ≤
      (1 / 2) * (M : ℝ) * ε * discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ f) := by
  refine (discreteFriedrichs_l2 ε₀ hε₁ hf0 hfM).trans ?_
  rw [discreteLpNorm2_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (max_le (finsetMax_le_iff.mpr ⟨hε, hε₀_le⟩) (finMax_le_iff.mpr ⟨hε, hε₁_le⟩))
    (by positivity)) (Real.sqrt_nonneg _)

/-- Counterexample to omitting `j = L` from `\max \varepsilon^1_j` in
`\label{Lemma:DiscFriedrichNonUniMesh}` (`APosteriori.tex`, lines 2557–2559,
`arXiv:1112.5480v1`). -/
theorem discreteFriedrichs_linf_counterexample :
    ∃ (ε₀ : Fin 4 → ℝ) (ε₁ : Fin 3 → ℝ) (f : Fin 4 → ℝ),
      (∀ i : Fin 4, 0 < ε₀ i) ∧ (∀ k : Fin 3, 0 < ε₁ k) ∧ f 0 = 0 ∧ f (Fin.last 3) = 0 ∧
      (1 / 2) * (4 - 1 : ℝ) *
        finsetMax (Finset.univ.filter fun k : Fin 3 ↦ k.val < 2) (fun k ↦ max (ε₀ k.succ) (ε₁ k)) *
        discreteLinfNorm (discreteFirstDeriv ε₁ f) < discreteLinfNorm f := by
  refine ⟨![1, 1, 1, 1], ![1, 1, 100], ![0, 1, 2, 0], by simp [Fin.forall_fin_succ],
    by simp [Fin.forall_fin_succ], rfl, rfl, ?_⟩
  have hf_ge : (2 : ℝ) ≤ discreteLinfNorm (![0, 1, 2, 0] : Fin 4 → ℝ) := by
    have h2 := abs_le_discreteLinfNorm (![0, 1, 2, 0] : Fin 4 → ℝ) 2; norm_num at h2; exact h2
  have hdf_le : discreteLinfNorm
      (discreteFirstDeriv (![1, 1, 100] : Fin 3 → ℝ) (![0, 1, 2, 0] : Fin 4 → ℝ)) ≤ 1 := by
    rw [discreteLinfNorm_le_iff]; refine ⟨by norm_num, ?_⟩; simp [Fin.forall_fin_succ]; norm_num
  have hmax_le : finsetMax (Finset.univ.filter fun k : Fin 3 ↦ k.val < 2)
      (fun k ↦ max ((![1, 1, 1, 1] : Fin 4 → ℝ) k.succ) ((![1, 1, 100] : Fin 3 → ℝ) k)) ≤ 1 := by
    rw [finsetMax_le_iff]; refine ⟨by norm_num, ?_⟩; simp [Fin.forall_fin_succ]
  linarith [mul_le_mul hmax_le hdf_le (discreteLinfNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]

/-! ### 6. Discrete Affine Interpolation Error Bounds (`\label{Theo:BoundOnIntErr}`) -/

/-- Discrete affine interpolant matching `f` at `0` and `Fin.last M`. -/
def discreteAffineInterp {M : ℕ} (ε₁ : Fin M → ℝ) (f : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  f 0 + ((∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < i.val), ε₁ k) / ∑ k : Fin M, ε₁ k) *
    (f (Fin.last M) - f 0)
theorem discreteAffineInterp_def {M : ℕ} (ε₁ : Fin M → ℝ) (f : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    discreteAffineInterp ε₁ f i = f 0 + ((∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < i.val),
      ε₁ k) / ∑ k : Fin M, ε₁ k) * (f (Fin.last M) - f 0) := by rfl
@[simp] theorem discreteAffineInterp_apply {M : ℕ} (ε₁ : Fin M → ℝ) (f : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) : discreteAffineInterp ε₁ f i = f 0 +
      ((∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.val < i.val), ε₁ k) / ∑ k : Fin M, ε₁ k) *
        (f (Fin.last M) - f 0) := by rfl
theorem discreteAffineInterp_zero {M : ℕ} (ε₁ : Fin M → ℝ) (f : Fin (M + 1) → ℝ) :
    discreteAffineInterp ε₁ f 0 = f 0 := by simp [discreteAffineInterp_apply]
theorem sub_discreteAffineInterp_fin_one (ε₁ : Fin 0 → ℝ) (f : Fin 1 → ℝ) :
    f - discreteAffineInterp ε₁ f = 0 := by ext i; rw [Subsingleton.elim i 0]; simp

/-- Right-endpoint interpolation property `F (Fin.last (m + 1)) = f (Fin.last (m + 1))`. -/
theorem discreteAffineInterp_last {m : ℕ} {ε₁ : Fin (m + 1) → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (f : Fin (m + 2) → ℝ) :
    discreteAffineInterp ε₁ f (Fin.last (m + 1)) = f (Fin.last (m + 1)) := by
  have hh₁ : 0 < ∑ k : Fin (m + 1), ε₁ k := Finset.sum_pos (fun k _ ↦ hε₁ k) Finset.univ_nonempty
  have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < (Fin.last (m + 1)).val) =
      Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, k.isLt]
  simp only [discreteAffineInterp_apply, hfilt, div_self hh₁.ne', one_mul, add_sub_cancel]

/-- Constant first discrete derivative `(f_last - f_0) / ∑_j ε₁_j` of `discreteAffineInterp`. -/
theorem discreteFirstDeriv_discreteAffineInterp {m : ℕ} {ε₁ : Fin (m + 1) → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (f : Fin (m + 2) → ℝ) (k : Fin (m + 1)) :
    discreteFirstDeriv ε₁ (discreteAffineInterp ε₁ f) k =
      (f (Fin.last (m + 1)) - f 0) / ∑ j : Fin (m + 1), ε₁ j := by
  have hins : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.succ.val) =
      insert k (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.castSucc.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  have hnotmem : k ∉ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.castSucc.val) := by simp
  simp only [discreteFirstDeriv_apply, discreteAffineInterp_apply, hins, Finset.sum_insert hnotmem]
  field_simp [(hε₁ k).ne']; ring

/-- Vanishing second discrete derivative `F'' = 0` of `discreteAffineInterp`. -/
theorem discreteSecondDeriv_discreteAffineInterp {m : ℕ} {ε₁ : Fin (m + 1) → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (ε₂ : Fin m → ℝ) (f : Fin (m + 2) → ℝ) (j : Fin m) :
    discreteSecondDeriv ε₁ ε₂ (discreteAffineInterp ε₁ f) j = 0 := by
  rw [discreteSecondDeriv_apply, discreteFirstDeriv_discreteAffineInterp hε₁,
    discreteFirstDeriv_discreteAffineInterp hε₁, sub_self, zero_div]

/-- Weighted zero-mean property `∑_k ε₁_k * (f - F)'_k = 0` of the affine interpolation error. -/
theorem sum_mul_discreteFirstDeriv_sub_discreteAffineInterp {m : ℕ} {ε₁ : Fin (m + 1) → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (f : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 1), ε₁ k * discreteFirstDeriv ε₁ (f - discreteAffineInterp ε₁ f) k) = 0 := by
  let g := f - discreteAffineInterp ε₁ f
  have htel := sub_eq_sum_discreteFirstDeriv (fun k ↦ (hε₁ k).ne') g
    (Fin.zero_le (Fin.last (m + 1)))
  rw [show Finset.univ.filter (fun k : Fin (m + 1) ↦ (0 : Fin (m + 2)).val ≤ k.val ∧
      k.val < (Fin.last (m + 1)).val) = Finset.univ by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, zero_le,
      Fin.val_last, k.isLt]] at htel
  have hg0 : g 0 = 0 := by simp [g]
  have hgl : g (Fin.last (m + 1)) = 0 := by
    simp only [g, Pi.sub_apply, discreteAffineInterp_last hε₁, sub_self]
  linarith

/-- Sharp `ℓ¹` discrete affine interpolation error bound (`\label{Theo:BoundOnIntErr}`, `p = 1`). -/
theorem boundOnIntErr_l1_sharp {m : ℕ} (ε₀ : Fin (m + 2) → ℝ)
    {ε₁ : Fin (m + 1) → ℝ} {ε₂ : Fin m → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (hε₂ : ∀ j : Fin m, 0 < ε₂ j) (f : Fin (m + 2) → ℝ) :
    discreteLpNorm1 ε₀ (f - discreteAffineInterp ε₁ f) ≤
      (1 / 4) * ((((m + 1 : ℝ) * interiorMax ε₀) * (((m + 1 : ℝ) * finMax ε₁) ^ 2)) /
        ∑ k : Fin (m + 1), ε₁ k) * discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ f) := by
  let g := f - discreteAffineInterp ε₁ f
  have hgl : g (Fin.last (m + 1)) = 0 := by
    simp only [g, Pi.sub_apply, discreteAffineInterp_last hε₁, sub_self]
  have hF := discreteFriedrichs_l1_sharp ε₀ hε₁ (by simp [g] : g 0 = 0) hgl
  have hP := discretePoincare_l1_sharp hε₁ hε₂
    (sum_mul_discreteFirstDeriv_sub_discreteAffineInterp hε₁ f)
  have hg2 : discreteFirstDeriv ε₂ (discreteFirstDeriv ε₁ g) = discreteSecondDeriv ε₁ ε₂ f := by
    ext j; change discreteSecondDeriv ε₁ ε₂ (f - discreteAffineInterp ε₁ f) j = _
    rw [discreteSecondDeriv_sub, discreteSecondDeriv_discreteAffineInterp hε₁, sub_zero]
  rw [hg2] at hP
  refine (hF.trans (mul_le_mul_of_nonneg_left hP
    (mul_nonneg (by positivity) (interiorMax_nonneg ε₀)))).trans (le_of_eq ?_)
  push_cast; ring

/-- Repaired `ℓ¹` discrete affine interpolation error bound (`\label{Theo:BoundOnIntErr}`). -/
theorem boundOnIntErr_l1 {m : ℕ} (ε₀ : Fin (m + 2) → ℝ) {ε₁ : Fin (m + 1) → ℝ} {ε₂ : Fin m → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (hε₂ : ∀ j : Fin m, 0 < ε₂ j) (f : Fin (m + 2) → ℝ) :
    discreteLpNorm1 ε₀ (f - discreteAffineInterp ε₁ f) ≤
      (1 / 4) * (((m + 2 : ℝ) ^ 3 * max (interiorMax ε₀) (finMax ε₁) *
        max (finMax ε₁) (finMax ε₂) ^ 2) / ∑ k : Fin (m + 1), ε₁ k) *
        discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ f) := by
  have hh₁ : 0 < ∑ k : Fin (m + 1), ε₁ k := Finset.sum_pos (fun k _ ↦ hε₁ k) Finset.univ_nonempty
  refine (boundOnIntErr_l1_sharp ε₀ hε₁ hε₂ f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hh₁.le) (by norm_num))
    (discreteLpNorm1_nonneg hε₂ _))
  have hm3 : (m + 1 : ℝ) * (m + 1 : ℝ) ^ 2 ≤ (m + 2 : ℝ) ^ 3 := by
    have h12 : (m + 1 : ℝ) ≤ m + 2 := by linarith
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (m + 1 : ℝ)) h12 3]
  have hprod : interiorMax ε₀ * finMax ε₁ ^ 2 ≤
      max (interiorMax ε₀) (finMax ε₁) * max (finMax ε₁) (finMax ε₂) ^ 2 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (finMax_nonneg ε₁) (le_max_left _ _) 2)
      (sq_nonneg _) ((interiorMax_nonneg ε₀).trans (le_max_left _ _))
  linarith [mul_le_mul hm3 hprod (mul_nonneg (interiorMax_nonneg ε₀) (sq_nonneg _))
    (by positivity : 0 ≤ (m + 2 : ℝ) ^ 3)]

/-- Sharp `ℓ^∞` discrete affine interpolation error bound (`\label{Theo:BoundOnIntErr}`). -/
theorem boundOnIntErr_linf_sharp {m : ℕ} {ε₁ : Fin (m + 1) → ℝ} {ε₂ : Fin m → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (hε₂ : ∀ j : Fin m, 0 < ε₂ j) (f : Fin (m + 2) → ℝ) :
    discreteLinfNorm (f - discreteAffineInterp ε₁ f) ≤
      (1 / 4) * (((m + 1 : ℝ) ^ 3 * finMax ε₁ ^ 2 * finMax ε₂) / ∑ k : Fin (m + 1), ε₁ k) *
        discreteLinfNorm (discreteSecondDeriv ε₁ ε₂ f) := by
  let g := f - discreteAffineInterp ε₁ f
  have hgl : g (Fin.last (m + 1)) = 0 := by
    simp only [g, Pi.sub_apply, discreteAffineInterp_last hε₁, sub_self]
  have hF := discreteFriedrichs_linf_sharp hε₁ (by simp [g] : g 0 = 0) hgl
  have hP := discretePoincare_linf_sharp hε₁ hε₂
    (sum_mul_discreteFirstDeriv_sub_discreteAffineInterp hε₁ f)
  have hg2 : discreteFirstDeriv ε₂ (discreteFirstDeriv ε₁ g) = discreteSecondDeriv ε₁ ε₂ f := by
    ext j; change discreteSecondDeriv ε₁ ε₂ (f - discreteAffineInterp ε₁ f) j = _
    rw [discreteSecondDeriv_sub, discreteSecondDeriv_discreteAffineInterp hε₁, sub_zero]
  rw [hg2] at hP
  refine (hF.trans (mul_le_mul_of_nonneg_left hP
    (mul_nonneg (by positivity) (finMax_nonneg ε₁)))).trans (le_of_eq ?_)
  push_cast; ring

/-- Repaired `ℓ^∞` discrete affine interpolation error bound (`\label{Theo:BoundOnIntErr}`). -/
theorem boundOnIntErr_linf {m : ℕ} (ε₀ : Fin (m + 2) → ℝ) {ε₁ : Fin (m + 1) → ℝ} {ε₂ : Fin m → ℝ}
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (hε₂ : ∀ j : Fin m, 0 < ε₂ j) (f : Fin (m + 2) → ℝ) :
    discreteLinfNorm (f - discreteAffineInterp ε₁ f) ≤
      (1 / 4) * (((m + 2 : ℝ) ^ 3 * max (interiorMax ε₀) (finMax ε₁) *
        max (finMax ε₁) (finMax ε₂) ^ 2) / ∑ k : Fin (m + 1), ε₁ k) *
        discreteLinfNorm (discreteSecondDeriv ε₁ ε₂ f) := by
  have hh₁ : 0 < ∑ k : Fin (m + 1), ε₁ k := Finset.sum_pos (fun k _ ↦ hε₁ k) Finset.univ_nonempty
  refine (boundOnIntErr_linf_sharp hε₁ hε₂ f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hh₁.le)
      (by norm_num)) (discreteLinfNorm_nonneg _))
  have hm3 : (m + 1 : ℝ) ^ 3 ≤ (m + 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hprod : finMax ε₁ ^ 2 * finMax ε₂ ≤
      max (interiorMax ε₀) (finMax ε₁) * max (finMax ε₁) (finMax ε₂) ^ 2 := by
    rw [show finMax ε₁ ^ 2 * finMax ε₂ = finMax ε₁ * (finMax ε₁ * finMax ε₂) by ring]
    exact mul_le_mul (le_max_right _ _) (mul_le_max_sq (finMax_nonneg ε₁) (finMax_nonneg ε₂))
      (mul_nonneg (finMax_nonneg ε₁) (finMax_nonneg ε₂))
      ((finMax_nonneg ε₁).trans (le_max_right _ _))
  linarith [mul_le_mul hm3 hprod (mul_nonneg (sq_nonneg _) (finMax_nonneg ε₂))
    (by positivity : 0 ≤ (m + 2 : ℝ) ^ 3)]

/-- Specialized `ε`-bounded trapezoidal quadrature interpolation error bound (`APosteriori.tex`,
line 1244). -/
theorem boundOnIntErr_trapezoidal_l1 {m : ℕ} {ε₀ : Fin (m + 2) → ℝ}
    {ε₁ : Fin (m + 1) → ℝ} {ε₂ : Fin m → ℝ} {ε : ℝ} (hε₀ : ∀ i : Fin (m + 2), 0 ≤ ε₀ i)
    (hε₁ : ∀ k : Fin (m + 1), 0 < ε₁ k) (hε₂ : ∀ j : Fin m, 0 < ε₂ j)
    (hε : 0 ≤ ε) (hε₀_le : ∀ i ∈ interiorNodes (m + 1), ε₀ i ≤ ε)
    (hε₁_le : ∀ k : Fin (m + 1), ε₁ k ≤ ε) (f : Fin (m + 2) → ℝ) :
    |∑ i : Fin (m + 2), ε₀ i * (f i - discreteAffineInterp ε₁ f i)| ≤
      (1 / 4) * ((((m + 1 : ℝ) * ε) * (((m + 2 : ℝ) * ε) ^ 2)) / ∑ k : Fin (m + 1), ε₁ k) *
        discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ f) := by
  have hh₁ : 0 < ∑ k : Fin (m + 1), ε₁ k := Finset.sum_pos (fun k _ ↦ hε₁ k) Finset.univ_nonempty
  have habs : |∑ i : Fin (m + 2), ε₀ i * (f i - discreteAffineInterp ε₁ f i)| ≤
      discreteLpNorm1 ε₀ (f - discreteAffineInterp ε₁ f) := by
    rw [discreteLpNorm1_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _; rw [abs_mul, abs_of_nonneg (hε₀ i), Pi.sub_apply]
  refine habs.trans ((boundOnIntErr_l1_sharp ε₀ hε₁ hε₂ f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hh₁.le) (by norm_num))
    (discreteLpNorm1_nonneg hε₂ _)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (finsetMax_le_iff.mpr ⟨hε, hε₀_le⟩) (by positivity))
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (finMax_nonneg ε₁))
      (mul_le_mul (by linarith) (finMax_le_iff.mpr ⟨hε, hε₁_le⟩) (finMax_nonneg ε₁)
        (by positivity)) 2) (sq_nonneg _) (mul_nonneg (by positivity) hε)

/-- Counterexamples to both literal discrepancies in `\label{Theo:BoundOnIntErr}`
(`APosteriori.tex`, lines 2602–2615, `arXiv:1112.5480v1`): using `ε⁰` instead of `ε¹` in `F_i`, and
omitting the square on `max(ε¹, ε²)` in display (2613) for `p = 1` and `p = ∞`. -/
theorem boundOnIntErr_counterexample :
    (∃ (ε₀ : Fin 3 → ℝ) (ε₁ : Fin 2 → ℝ) (ε₂ : Fin 1 → ℝ) (f : Fin 3 → ℝ),
      (∀ i, 0 < ε₀ i) ∧ (∀ k, 0 < ε₁ k) ∧ (∀ j, 0 < ε₂ j) ∧
      (∀ j, discreteSecondDeriv ε₁ ε₂ f j = 0) ∧
      0 < discreteLpNorm1 ε₀ (fun i ↦ f i -
        (f 0 + ((∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.val < i.val), ε₀ k.succ) /
          ∑ k : Fin 2, ε₀ k.succ) * (f (Fin.last 2) - f 0))) ∧
      0 < discreteLinfNorm (fun i ↦ f i -
        (f 0 + ((∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.val < i.val), ε₀ k.succ) /
          ∑ k : Fin 2, ε₀ k.succ) * (f (Fin.last 2) - f 0)))) ∧
    (∃ (ε₀ : Fin 3 → ℝ) (ε₁ : Fin 2 → ℝ) (ε₂ : Fin 1 → ℝ) (f : Fin 3 → ℝ),
      (∀ i, 0 < ε₀ i) ∧ (∀ k, 0 < ε₁ k) ∧ (∀ j, 0 < ε₂ j) ∧
      (1 / 4) * (((3 : ℝ) ^ 3 * finMax ε₀ * finMax ε₁ * finMax ε₂) / ∑ k : Fin 2, ε₁ k) *
        discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ f) <
        discreteLpNorm1 ε₀ (f - discreteAffineInterp ε₁ f) ∧
      (1 / 4) * (((3 : ℝ) ^ 3 * finMax ε₀ * finMax ε₁ * finMax ε₂) / ∑ k : Fin 2, ε₁ k) *
        discreteLinfNorm (discreteSecondDeriv ε₁ ε₂ f) <
        discreteLinfNorm (f - discreteAffineInterp ε₁ f)) := by
  have h0 : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 0) = ∅ := by ext k; simp
  have h1 : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 1) = {0} := by
    ext ⟨n, hn⟩; rcases n with _ | n; · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]; omega
  have h2 : Finset.univ.filter (fun k : Fin 2 ↦ k.val < 2) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k.isLt]
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  let w₀ : Fin 3 → ℝ := ![1, 1, 1]
  constructor
  · let u₁ : Fin 3 → ℝ := ![0, 1, 3]
    refine ⟨w₀, ![1, 2], ![1], u₁, by simp [w₀, Fin.forall_fin_succ],
      by simp [Fin.forall_fin_succ], by simp, fun j ↦ by rw [Subsingleton.elim j 0]; norm_num [u₁],
      ?_, ?_⟩
    · rw [discreteLpNorm1_apply, Fin.sum_univ_three]
      simp only [w₀, u₁, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, hlast,
        Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_two]; norm_num
    · let d : Fin 3 → ℝ := fun i ↦ u₁ i - (u₁ 0 +
        ((∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.val < i.val), w₀ k.succ) /
          ∑ k : Fin 2, w₀ k.succ) * (u₁ (Fin.last 2) - u₁ 0))
      have hd1 : (1 / 2 : ℝ) ≤ |d 1| := by
        simp only [d, w₀, u₁, Fin.val_one, h1, hlast, Finset.sum_singleton, Fin.sum_univ_two]
        norm_num
      exact lt_of_lt_of_le (by norm_num) (hd1.trans (abs_le_discreteLinfNorm d 1))
  · let w₁ : Fin 2 → ℝ := ![10, 10]
    let w₂ : Fin 1 → ℝ := ![1 / 1000]
    let u₂ : Fin 3 → ℝ := ![0, 10, 0]
    have hm0 : finMax w₀ ≤ 1 := finMax_le_iff.mpr ⟨by norm_num, by simp [w₀, Fin.forall_fin_succ]⟩
    have hm1 : finMax w₁ ≤ 10 := finMax_le_iff.mpr ⟨by norm_num, by simp [w₁, Fin.forall_fin_succ]⟩
    have hm2 : finMax w₂ ≤ 1 / 1000 :=
      finMax_le_iff.mpr ⟨by norm_num, fun j ↦ by rw [Subsingleton.elim j 0]; norm_num [w₂]⟩
    have hp12 : finMax w₀ * finMax w₁ ≤ 10 := by
      linarith [mul_le_mul hm0 hm1 (finMax_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have hp123 : finMax w₀ * finMax w₁ * finMax w₂ ≤ 1 / 100 := by
      linarith [mul_le_mul hp12 hm2 (finMax_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)]
    have hsum1 : (∑ k : Fin 2, w₁ k) = 20 := by rw [Fin.sum_univ_two]; norm_num [w₁]
    refine ⟨w₀, w₁, w₂, u₂, by simp [w₀, Fin.forall_fin_succ], by simp [w₁, Fin.forall_fin_succ],
      fun j ↦ by rw [Subsingleton.elim j 0]; norm_num [w₂], ?_, ?_⟩
    · have hd2 : discreteLpNorm1 w₂ (discreteSecondDeriv w₁ w₂ u₂) = 2 := by
        rw [discreteLpNorm1_apply, Fin.sum_univ_one]; norm_num [w₁, w₂, u₂]
      have hlhs : discreteLpNorm1 w₀ (u₂ - discreteAffineInterp w₁ u₂) = 10 := by
        rw [discreteLpNorm1_apply, Fin.sum_univ_three]
        simp only [w₀, w₁, u₂, Pi.sub_apply, discreteAffineInterp_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, h0, h1, h2, hlast, Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_two]
        norm_num
      rw [hd2, hlhs, hsum1]; linarith
    · have hd2 : discreteLinfNorm (discreteSecondDeriv w₁ w₂ u₂) ≤ 2000 :=
        discreteLinfNorm_le_iff.mpr ⟨by norm_num,
          fun j ↦ by rw [Subsingleton.elim j 0]; norm_num [w₁, w₂, u₂]⟩
      have h1_le := abs_le_discreteLinfNorm (u₂ - discreteAffineInterp w₁ u₂) 1
      have hval : |(u₂ - discreteAffineInterp w₁ u₂) 1| = 10 := by
        simp only [w₁, u₂, Pi.sub_apply, discreteAffineInterp_apply, Fin.val_one, h1, hlast,
          Finset.sum_singleton, Fin.sum_univ_two]; norm_num
      rw [hsum1]
      linarith [mul_le_mul hp123 hd2 (discreteLinfNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 100)]

end Papers.arxiv_1112_5480
