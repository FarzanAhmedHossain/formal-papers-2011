module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Z. Emiris, Vissarion Fisikopoulos,
   Christos Konaxis, Luis Peñaranda, "An Oracle-based, Output-sensitive Algorithm for
   Projections of Resultant Polytopes", arXiv:1108.5985, https://arxiv.org/abs/1108.5985.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1108_5985.Cayley
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hashing of Determinants and Cayley Block-Determinant Reduction (Section 4)

Formalizes the determinantal predicates and complexity results of Section 4 of `arXiv:1108.5985`:

* Homogeneous Volume matrix `volumeMatrix` (`(d + 1) × (d + 1)`) and Orientation matrix
  `orientationMatrix` (`(d + 2) × (d + 2)`, `main.tex:1222–1236`).
* Laplace expansion of `orientationDet` along the lifting row `ŵ` into `d + 2` signed
  `volumeDet` minors that are completely independent of `ŵ` (`main.tex:1228–1232`), plus the
  expansion of `volumeDet` into `d + 1` coordinate minors of size `d × d`.
* Operational memoized evaluator (`evalVolumeHashed`, `evalOrientationHashed`) proving
  soundness and **Lemma 7 (`main.tex:1307–1311`)**: when all required minors are already in the
  hash table, the Orientation and Volume predicates take `O(n)` and `O(1)` operations
  respectively (exported both as exact counts and via `Cslib.CostIsBigO`), together with the
  uncached `O(k!)` Laplace recurrence bound (`main.tex:1301–1306`).
* **Cayley Block-Determinant Reduction (`main.tex:1335–1348`)**: for any `(2n) × (2n)` matrix
  whose bottom `n` rows are Cayley basis indicators `{0, e₁, …, eₙ}`, either some bottom row is
  zero and `det M = 0`, or there exists a column permutation `σ` splitting `M` into `n × n`
  blocks `B, A, D, I` such that `det M = sign(σ) * det (B - A * D)` and every column of `A * D`
  is either `0` or a direct copy of a single column of `A`.
-/

public section

namespace Papers.arxiv_1108_5985

open Matrix Finset Asymptotics Cslib

section OrientationAndVolume

/-- Homogeneous `(d + 1) × (d + 1)` Volume matrix `P^{hom}_{(1,…,d+1)}` (`main.tex:1233–1236`):
the first `d` rows hold the coordinates of the `d + 1` points indexed by `cols`, and the last row
is all `1`s. -/
@[expose] def volumeMatrix {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (cols : Fin (d + 1) → ι) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun r j ↦ Fin.lastCases (1 : ℝ) (fun k ↦ A k (cols j)) r

/-- Homogeneous `(d + 2) × (d + 2)` Orientation matrix `P^{hom}_{(1,…,d+2)}`
(`main.tex:1222–1231`): the first `d` rows hold the coordinates of the `d + 2` points indexed by
`cols`, row `d` (next-to-last) holds the lifting values `w`, and row `d + 1` (last) is all `1`s. -/
@[expose] def orientationMatrix {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (w : ι → ℝ)
    (cols : Fin (d + 2) → ι) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun r j ↦
    Fin.lastCases (1 : ℝ) (fun r' ↦ Fin.lastCases (w (cols j)) (fun k ↦ A k (cols j)) r') r

/-- The Volume determinant `det P^{hom}_{(1,…,d+1)}` (`main.tex:1233–1236`). -/
noncomputable def volumeDet {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (cols : Fin (d + 1) → ι) :
    ℝ :=
  (volumeMatrix A cols).det

/-- The Orientation determinant `det P^{hom}_{(1,…,d+2)}` (`main.tex:1222–1231`). -/
noncomputable def orientationDet {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (w : ι → ℝ)
    (cols : Fin (d + 2) → ι) : ℝ :=
  (orientationMatrix A w cols).det

/-- Deleting the lifting row `d` and column `j` from `orientationMatrix A w cols` produces
`volumeMatrix A (cols ∘ j.succAbove)` identically (independent of the lifting `w`). -/
theorem orientationMatrix_submatrix_liftRow {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (w : ι → ℝ)
    (cols : Fin (d + 2) → ι) (j : Fin (d + 2)) :
    (orientationMatrix A w cols).submatrix (Fin.castSucc (Fin.last d)).succAbove j.succAbove =
      volumeMatrix A (cols ∘ j.succAbove) := by
  ext r c
  simp only [Matrix.submatrix_apply, orientationMatrix, volumeMatrix, Matrix.of_apply,
    Function.comp_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · have hlast : (Fin.castSucc (Fin.last d)).succAbove (Fin.last d) = Fin.last (d + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
      exact Fin.succ_last d
    rw [hlast, Fin.lastCases_last, Fin.lastCases_last]
  · have hlt : Fin.castSucc (Fin.castSucc k) < Fin.castSucc (Fin.last d) := by
      simp [Fin.lt_def, k.isLt]
    have hcast : (Fin.castSucc (Fin.last d)).succAbove (Fin.castSucc k) =
        Fin.castSucc (Fin.castSucc k) :=
      Fin.succAbove_of_castSucc_lt _ _ hlt
    rw [hcast, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- **Laplace expansion of the Orientation determinant along the lifting row
(`main.tex:1228–1231`)**: `orientationDet A w cols` is a linear combination of the `d + 2` lifting
values `w (cols j)` weighted by the `w`-independent Volume minors
`volumeDet A (cols ∘ j.succAbove)`. -/
theorem orientationDet_laplace_expansion {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (w : ι → ℝ)
    (cols : Fin (d + 2) → ι) :
    orientationDet A w cols =
      ∑ j : Fin (d + 2), (-1 : ℝ) ^ (d + j.val) * w (cols j) *
        volumeDet A (cols ∘ j.succAbove) := by
  unfold orientationDet volumeDet
  rw [Matrix.det_succ_row (orientationMatrix A w cols) (Fin.castSucc (Fin.last d))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orientationMatrix_submatrix_liftRow]
  have hentry : orientationMatrix A w cols (Fin.castSucc (Fin.last d)) j = w (cols j) := by
    simp [orientationMatrix]
  rw [hentry]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- **Laplace expansion of the Volume determinant along the `1` row (`main.tex:1233–1236`)**:
`volumeDet A cols` expands into `d + 1` coordinate minors of size `d × d`. -/
theorem volumeDet_laplace_expansion {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ)
    (cols : Fin (d + 1) → ι) :
    volumeDet A cols =
      ∑ j : Fin (d + 1), (-1 : ℝ) ^ (d + j.val) *
        (Matrix.of fun (r : Fin d) (c : Fin d) ↦ A r (cols (j.succAbove c))).det := by
  unfold volumeDet
  rw [Matrix.det_succ_row (volumeMatrix A cols) (Fin.last d)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : volumeMatrix A cols (Fin.last d) j = 1 := by simp [volumeMatrix]
  have hsub : (volumeMatrix A cols).submatrix (Fin.last d).succAbove j.succAbove =
      Matrix.of fun (r : Fin d) (c : Fin d) ↦ A r (cols (j.succAbove c)) := by
    ext r c
    simp [Matrix.submatrix_apply, volumeMatrix]
  rw [hentry, mul_one, hsub, Fin.val_last]

end OrientationAndVolume

section HashedEvaluatorAndLemma7

/-- Uncached recursive Laplace expansion operation count for a `k × k` determinant
(`main.tex:1301–1306`): `laplaceOps 0 = 1`, `laplaceOps (k + 1) = (k + 1) * (laplaceOps k + 2)`. -/
def laplaceOps : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * (laplaceOps k + 2)

/-- The uncached Laplace expansion cost is `O(k!)` (`laplaceOps k ≤ 7 * k!`,
`main.tex:1305`). -/
theorem laplaceOps_le_seven_mul_factorial (k : ℕ) : laplaceOps k ≤ 7 * k.factorial := by
  have hstrong : ∀ m : ℕ, 2 ≤ m → laplaceOps m + 4 ≤ 7 * m.factorial := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm2
      · -- m = 1, succ m = 2: laplaceOps 2 = 10, 10 + 4 = 14 ≤ 7 * 2!
        decide
      · have ihm : laplaceOps m + 4 ≤ 7 * m.factorial := ih hm2
        simp only [laplaceOps, Nat.factorial_succ]
        have hstep : (m + 1) * (laplaceOps m + 2) + 2 * (m + 1) ≤ (m + 1) * (7 * m.factorial) := by
          calc (m + 1) * (laplaceOps m + 2) + 2 * (m + 1)
              = (m + 1) * (laplaceOps m + 4) := by ring
            _ ≤ (m + 1) * (7 * m.factorial) := Nat.mul_le_mul_left (m + 1) ihm
        have hmul : (m + 1) * (7 * m.factorial) = 7 * ((m + 1) * m.factorial) := by ring
        omega
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have h := hstrong (k + 2) (by omega)
    omega

/-- A hash table (partial map) caching `(d + 1) × (d + 1)` Volume determinants
(`main.tex:1290–1299`). -/
abbrev MinorCache (d : ℕ) (ι : Type*) : Type _ :=
  (Fin (d + 1) → ι) → Option ℝ

/-- A `MinorCache` is sound for point coordinate matrix `A` if every cached entry stores the
exact `volumeDet A cols`. -/
def IsSoundCache {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ) (cache : MinorCache d ι) : Prop :=
  ∀ (cols : Fin (d + 1) → ι) (v : ℝ), cache cols = some v → v = volumeDet A cols

/-- Constructor for `IsSoundCache`. -/
theorem isSoundCache_mk {d : ℕ} {ι : Type*} {A : Fin d → ι → ℝ} {cache : MinorCache d ι}
    (h : ∀ (cols : Fin (d + 1) → ι) (v : ℝ), cache cols = some v → v = volumeDet A cols) :
    IsSoundCache A cache := by
  exact h

/-- All minors needed by `evalOrientationHashed` on `cols` are present in `cache`. -/
def AllMinorsCached {d : ℕ} {ι : Type*} (cache : MinorCache d ι) (cols : Fin (d + 2) → ι) :
    Prop :=
  ∀ j : Fin (d + 2), (cache (cols ∘ j.succAbove)).isSome

/-- Constructor for `AllMinorsCached`. -/
theorem allMinorsCached_mk {d : ℕ} {ι : Type*} {cache : MinorCache d ι}
    {cols : Fin (d + 2) → ι} (h : ∀ j : Fin (d + 2), (cache (cols ∘ j.succAbove)).isSome) :
    AllMinorsCached cache cols := by
  exact h

/-- Memoized Volume predicate evaluation returning `(determinant, opCount)`: a cache hit costs
`1` table lookup; a cache miss pays the uncached Laplace cost `laplaceOps (d + 1)`. -/
noncomputable def evalVolumeHashed {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ)
    (cache : MinorCache d ι) (cols : Fin (d + 1) → ι) : ℝ × ℕ :=
  match cache cols with
  | some v => (v, 1)
  | none => (volumeDet A cols, laplaceOps (d + 1))

/-- Memoized Orientation predicate evaluation returning `(determinant, opCount)` via Laplace
expansion along the lifting row (`main.tex:1228–1231, 1301–1311`): each of the `d + 2` terms
queries `evalVolumeHashed` and performs `2` arithmetic operations (multiplication and addition). -/
noncomputable def evalOrientationHashed {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ)
    (cache : MinorCache d ι) (w : ι → ℝ) (cols : Fin (d + 2) → ι) : ℝ × ℕ :=
  (∑ j : Fin (d + 2), (-1 : ℝ) ^ (d + j.val) * w (cols j) *
      (evalVolumeHashed A cache (cols ∘ j.succAbove)).1,
   ∑ j : Fin (d + 2), ((evalVolumeHashed A cache (cols ∘ j.succAbove)).2 + 2))

/-- Soundness of `evalVolumeHashed`: under a sound cache, it returns the exact `volumeDet`. -/
theorem evalVolumeHashed_val {d : ℕ} {ι : Type*} {A : Fin d → ι → ℝ} {cache : MinorCache d ι}
    (hsound : IsSoundCache A cache) (cols : Fin (d + 1) → ι) :
    (evalVolumeHashed A cache cols).1 = volumeDet A cols := by
  unfold evalVolumeHashed
  cases hc : cache cols with
  | none => rfl
  | some v => exact hsound cols v hc

/-- Soundness of `evalOrientationHashed`: under a sound cache, it returns the exact
`orientationDet`. -/
theorem evalOrientationHashed_val {d : ℕ} {ι : Type*} {A : Fin d → ι → ℝ} {cache : MinorCache d ι}
    (hsound : IsSoundCache A cache) (w : ι → ℝ) (cols : Fin (d + 2) → ι) :
    (evalOrientationHashed A cache w cols).1 = orientationDet A w cols := by
  unfold evalOrientationHashed
  dsimp only
  rw [orientationDet_laplace_expansion]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalVolumeHashed_val hsound]

/-- Exact operation count of `evalVolumeHashed` on a cache hit: `1` lookup. -/
theorem evalVolumeHashed_ops_of_cached {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ)
    {cache : MinorCache d ι} {cols : Fin (d + 1) → ι} (hc : (cache cols).isSome) :
    (evalVolumeHashed A cache cols).2 = 1 := by
  unfold evalVolumeHashed
  cases h : cache cols with
  | none => simp [h] at hc
  | some v => rfl

/-- Exact operation count of `evalOrientationHashed` when all `d + 2` minors are cached:
`3 * (d + 2)` operations (for `d = 2n`, `6n + 6` operations). -/
theorem evalOrientationHashed_ops_of_cached {d : ℕ} {ι : Type*} (A : Fin d → ι → ℝ)
    {cache : MinorCache d ι} (w : ι → ℝ) {cols : Fin (d + 2) → ι}
    (hc : AllMinorsCached cache cols) :
    (evalOrientationHashed A cache w cols).2 = 3 * (d + 2) := by
  unfold evalOrientationHashed
  have hterm : ∀ j : Fin (d + 2),
      (evalVolumeHashed A cache (cols ∘ j.succAbove)).2 + 2 = 3 := fun j ↦ by
    rw [evalVolumeHashed_ops_of_cached A (hc j)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- A cached Volume query input bundled with its dimension `n` (`d = 2n`). -/
structure CachedVolumeQuery where
  /-- Ambient support dimension `n` (Cayley dimension `2n`). -/
  n : ℕ
  /-- Point index set size. -/
  numPts : ℕ
  /-- Coordinate matrix `A` of size `2n × numPts`. -/
  A : Fin (2 * n) → Fin numPts → ℝ
  /-- Cached minor table. -/
  cache : MinorCache (2 * n) (Fin numPts)
  /-- Selected `2n + 1` columns. -/
  cols : Fin (2 * n + 1) → Fin numPts
  /-- Cache-hit precondition: the minor is already computed. -/
  cached : (cache cols).isSome

/-- A cached Orientation query input bundled with its dimension `n` (`d = 2n`). -/
structure CachedOrientationQuery where
  /-- Ambient support dimension `n` (Cayley dimension `2n`). -/
  n : ℕ
  /-- Point index set size. -/
  numPts : ℕ
  /-- Coordinate matrix `A` of size `2n × numPts`. -/
  A : Fin (2 * n) → Fin numPts → ℝ
  /-- Lifting function `w`. -/
  w : Fin numPts → ℝ
  /-- Cached minor table. -/
  cache : MinorCache (2 * n) (Fin numPts)
  /-- Selected `2n + 2` columns. -/
  cols : Fin (2 * n + 2) → Fin numPts
  /-- Cache-hit precondition: all `2n + 2` minors have already been computed. -/
  cached : AllMinorsCached cache cols

/-- **Lemma 7 (Volume part, `main.tex:1307–1311`)**: using hashing of determinants, the
complexity of the Volume predicate is `O(1)` when all minors have already been computed. -/
theorem lemma_hashed_volume_O1 :
    CostIsBigO Filter.atTop (fun _ : ℕ ↦ (1 : ℝ))
      (fun q : CachedVolumeQuery ↦ q.n)
      (fun q : CachedVolumeQuery ↦ (evalVolumeHashed q.A q.cache q.cols).2) := by
  refine CostIsBigO.of_le_nat (F := fun _ : ℕ ↦ 1) (fun _ _ _ ↦ le_rfl) ?_ fun q ↦ ?_
  · exact IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  · rw [evalVolumeHashed_ops_of_cached q.A q.cached]

/-- **Lemma 7 (Orientation part, `main.tex:1307–1311`)**: using hashing of determinants, the
complexity of the Orientation predicate is `O(n)` when all minors have already been computed. -/
theorem lemma_hashed_orientation_On :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun q : CachedOrientationQuery ↦ q.n)
      (fun q : CachedOrientationQuery ↦ (evalOrientationHashed q.A q.cache q.w q.cols).2) := by
  refine CostIsBigO.of_le_add_mul 6 6 fun q ↦ ?_
  rw [evalOrientationHashed_ops_of_cached q.A q.w q.cached]
  omega

end HashedEvaluatorAndLemma7

section CayleyBlockReduction

/-- Cayley indicator property for the bottom `n` rows of a `(2n) × (2n)` matrix `M`
(`main.tex:1335–1343`): every column's bottom `n` entries form either `0` or a standard unit
vector `e_k` (`k : Fin n`). -/
def HasCayleyBottomRows {R : Type*} [Zero R] [One R] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : Prop :=
  ∀ j : Fin (2 * n),
    (∀ i : Fin n, M (finTwoMulEquiv n (Sum.inr i)) j = 0) ∨
    ∃ k : Fin n, ∀ i : Fin n, M (finTwoMulEquiv n (Sum.inr i)) j = if i = k then 1 else 0

/-- Constructor for `HasCayleyBottomRows`. -/
theorem hasCayleyBottomRows_mk {R : Type*} [Zero R] [One R] {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (h : ∀ j : Fin (2 * n),
      (∀ i : Fin n, M (finTwoMulEquiv n (Sum.inr i)) j = 0) ∨
      ∃ k : Fin n, ∀ i : Fin n, M (finTwoMulEquiv n (Sum.inr i)) j = if i = k then 1 else 0) :
    HasCayleyBottomRows M := by
  exact h

/-- If any of the last `n` rows of a `(2n) × (2n)` Cayley minor matrix is identically zero, its
determinant vanishes (`main.tex:1342–1343`). -/
theorem cayleyMinor_det_eq_zero_of_zero_row {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (i : Fin n)
    (hzero : ∀ j : Fin (2 * n), M (finTwoMulEquiv n (Sum.inr i)) j = 0) :
    M.det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (finTwoMulEquiv n (Sum.inr i)) hzero

/-- **Cayley Block-Determinant Reduction (`main.tex:1335–1348`)**: let `M` be a `(2n) × (2n)`
matrix over a nontrivial commutative ring whose bottom `n` rows have the Cayley indicator
structure (`HasCayleyBottomRows M`). If every bottom row contains at least one `1`, then there
exist a column permutation `σ` and `n × n` blocks `A, B, D` such that:

1. `M` permuted by `σ` (and split via `finTwoMulEquiv n`) equals `Matrix.fromBlocks B A D 1`,
2. every column of `D` has at most one `1` (rest `0`),
3. `M.det = (Equiv.Perm.sign σ : R) * (B - A * D).det` (i.e. `det M = ± det (B - A D)`),
4. every column `j` of `A * D` is either `0` or a direct copy of a single column `k` of `A`. -/
theorem cayleyMinor_block_reduction {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (hcayley : HasCayleyBottomRows M)
    (hones : ∀ i : Fin n, ∃ j : Fin (2 * n), M (finTwoMulEquiv n (Sum.inr i)) j = 1) :
    ∃ (σ : Equiv.Perm (Fin (2 * n))) (A B D : Matrix (Fin n) (Fin n) R),
      M.submatrix (finTwoMulEquiv n) (σ ∘ finTwoMulEquiv n) = Matrix.fromBlocks B A D 1 ∧
      (∀ j : Fin n, (∀ i : Fin n, D i j = 0) ∨
        ∃ k : Fin n, ∀ i : Fin n, D i j = if i = k then 1 else 0) ∧
      M.det = (Equiv.Perm.sign σ : R) * (B - A * D).det ∧
      (∀ j : Fin n, (∀ i : Fin n, (A * D) i j = 0) ∨
        ∃ k : Fin n, ∀ i : Fin n, (A * D) i j = A i k) := by
  classical
  choose c hc using hones
  have hc_col : ∀ i i' : Fin n,
      M (finTwoMulEquiv n (Sum.inr i')) (c i) = if i' = i then 1 else 0 := by
    intro i i'
    rcases hcayley (c i) with h0 | ⟨k, hk⟩
    · exfalso
      have h1 := hc i
      rw [h0 i] at h1
      exact zero_ne_one h1
    · have hik : i = k := by
        have h1 := hc i
        rw [hk i] at h1
        by_contra hne
        rw [ite_eq_right hne] at h1
        exact zero_ne_one h1
      subst hik
      exact hk i'
  have hc_inj : Function.Injective c := by
    intro i₁ i₂ h
    have h1 := hc_col i₁ i₁
    rw [ite_eq_left rfl, h, hc_col i₂ i₁] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact zero_ne_one h1
  set S : Finset (Fin (2 * n)) := Finset.univ.image c
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : Fintype.card {j : Fin (2 * n) // j ∉ S} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
    omega
  let eLeft : Fin n ≃ {j : Fin (2 * n) // j ∉ S} := (Fintype.equivFinOfCardEq hcompl_card).symm
  let f : Fin n ⊕ Fin n → Fin (2 * n) := Sum.elim (fun j ↦ (eLeft j).1) c
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl j₁ =>
      cases y with
      | inl j₂ =>
        congr 1
        exact eLeft.injective (Subtype.ext hxy)
      | inr i₂ =>
        exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
        exact (eLeft j₁).2 (hxy ▸ Finset.mem_image_of_mem c (Finset.mem_univ i₂))
    | inr i₁ =>
      cases y with
      | inl j₂ =>
        exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
        exact (eLeft j₂).2 (hxy.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ i₁))
      | inr i₂ =>
        congr 1
        exact hc_inj hxy
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let eSum : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective f hf_bij
  let σ : Equiv.Perm (Fin (2 * n)) := (finTwoMulEquiv n).symm.trans eSum
  have hσ_comp : σ ∘ finTwoMulEquiv n = f := by
    funext x
    simp [σ, eSum]
  let B : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ M (finTwoMulEquiv n (Sum.inl i)) (eLeft j).1
  let A : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ M (finTwoMulEquiv n (Sum.inl i)) (c j)
  let D : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ M (finTwoMulEquiv n (Sum.inr i)) (eLeft j).1
  have hblocks : M.submatrix (finTwoMulEquiv n) (σ ∘ finTwoMulEquiv n) =
      Matrix.fromBlocks B A D 1 := by
    rw [hσ_comp]
    ext r j
    cases r with
    | inl i =>
      cases j with
      | inl k => simp [Matrix.submatrix_apply, f, B]
      | inr k => simp [Matrix.submatrix_apply, f, A]
    | inr i =>
      cases j with
      | inl k => simp [Matrix.submatrix_apply, f, D]
      | inr k =>
        simp only [Matrix.submatrix_apply, f, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply]
        exact hc_col k i
  have hD : ∀ j : Fin n, (∀ i : Fin n, D i j = 0) ∨
      ∃ k : Fin n, ∀ i : Fin n, D i j = if i = k then 1 else 0 := fun j ↦ by
    simpa only [D, Matrix.of_apply] using hcayley (eLeft j).1
  have hdet : M.det = (Equiv.Perm.sign σ : R) * (B - A * D).det := by
    have h1 : (M.submatrix (finTwoMulEquiv n) (σ ∘ finTwoMulEquiv n)).det = (B - A * D).det := by
      rw [hblocks, Matrix.det_fromBlocks_one₂₂]
    have h2 : (M.submatrix (finTwoMulEquiv n) (σ ∘ finTwoMulEquiv n)).det =
        (Equiv.Perm.sign σ : R) * M.det := by
      have hre : M.submatrix (finTwoMulEquiv n) (σ ∘ finTwoMulEquiv n) =
          (M.submatrix id σ).submatrix (finTwoMulEquiv n) (finTwoMulEquiv n) := rfl
      rw [hre, Matrix.det_submatrix_equiv_self]
      have hinv : M.submatrix id σ = (Mᵀ.submatrix σ id)ᵀ := by ext i j; rfl
      rw [hinv, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
    have hsign_sq : (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R) = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    calc M.det = 1 * M.det := (one_mul _).symm
      _ = ((Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R)) * M.det := by rw [hsign_sq]
      _ = (Equiv.Perm.sign σ : R) * ((Equiv.Perm.sign σ : R) * M.det) := by rw [mul_assoc]
      _ = (Equiv.Perm.sign σ : R) * (B - A * D).det := by rw [← h2, h1]
  have hAD : ∀ j : Fin n, (∀ i : Fin n, (A * D) i j = 0) ∨
      ∃ k : Fin n, ∀ i : Fin n, (A * D) i j = A i k := fun j ↦ by
    rcases hD j with h0 | ⟨k, hk⟩
    · left
      intro i
      simp only [Matrix.mul_apply, h0, mul_zero, Finset.sum_const_zero]
    · right
      refine ⟨k, fun i ↦ ?_⟩
      simp only [Matrix.mul_apply, hk]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
  exact ⟨σ, A, B, D, hblocks, hD, hdet, hAD⟩

end CayleyBlockReduction

end Papers.arxiv_1108_5985
