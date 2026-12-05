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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cayley Pointsets, Mixed Cells, and the Homogeneity Linear System

Formalizes the combinatorial setup of Sections 1–2 of `arXiv:1108.5985`:

* The affine basis `e₀, …, eₙ` of `ℝⁿ` and the Cayley pointset `𝒜 = ⋃ᵢ (Aᵢ × {eᵢ}) ⊂ ℤ²ⁿ`
  (Equation (1), `EQ:Cayley`, `main.tex:133–139`), together with the cardinality identity
  `|𝒜| = ∑ᵢ |Aᵢ|`.
* Essential families of supports (`main.tex:554–556`) and the lower bound `2n + 1 ≤ |𝒜|`.
* Normalized lattice simplex volume, the GKZ volume vector `φ_T` (Equation (2),
  `Evolume_embed`, `main.tex:488–490`), `i`-mixed Cayley cells (`main.tex:524–527`), and
  the resultant vertex vector `ρ_T` (Equation (5), `Eq:rho`, `main.tex:618–621`) with its
  integrality and domination `0 ≤ ρ_T(a) ≤ φ_T(a)`.
* The `(2n + 1) × |𝒜|` homogeneity matrix `M = [M₁ M₂]` and coordinate reconstruction
  `X = M₁⁻¹ (C - M₂ V)` (`main.tex:680–699`), yielding an affine equivalence between the
  homogeneity fiber and the projected coordinates.
-/

public section

namespace Papers.arxiv_1108_5985

open Finset Set Matrix

section CayleySetup

/-- Canonical bijection `Fin n ⊕ Fin n ≃ Fin (2 * n)` splitting Cayley coordinates into support
coordinates (left) and Cayley simplex coordinates (right). -/
@[expose] def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Standard affine basis vectors `e₀, …, eₙ` in `ℤⁿ`: `e₀ = 0` and `e_{k+1}` is the `k`-th
standard unit vector (`main.tex:136–138`). -/
@[expose] def cayleyBasisVec (n : ℕ) : Fin (n + 1) → (Fin n → ℤ) :=
  Fin.cases (0 : Fin n → ℤ) (fun k ↦ Pi.single k (1 : ℤ))

/-- Real Euclidean realization of the affine basis vectors `e₀, …, eₙ` in `ℝⁿ`. -/
noncomputable def cayleyBasisVecReal (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ (cayleyBasisVec n i k : ℝ))

/-- At index `0`, `cayleyBasisVec n 0` is the zero vector. -/
@[simp] theorem cayleyBasisVec_zero (n : ℕ) : cayleyBasisVec n 0 = 0 := rfl

/-- At successor index `k.succ`, `cayleyBasisVec n k.succ` is the `k`-th unit vector. -/
@[simp] theorem cayleyBasisVec_succ (n : ℕ) (k : Fin n) :
    cayleyBasisVec n k.succ = Pi.single k (1 : ℤ) := rfl

/-- The Cayley basis vectors `e₀, …, eₙ` are pairwise distinct. -/
theorem cayleyBasisVec_injective (n : ℕ) : Function.Injective (cayleyBasisVec n) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ l =>
      exfalso
      have h0 := congrFun hij l
      simp only [cayleyBasisVec_zero, cayleyBasisVec_succ, Pi.zero_apply, Pi.single_eq_same] at h0
      omega
  | succ k =>
    induction j using Fin.cases with
    | zero =>
      exfalso
      have h0 := congrFun hij k
      simp only [cayleyBasisVec_zero, cayleyBasisVec_succ, Pi.zero_apply, Pi.single_eq_same] at h0
      omega
    | succ l =>
      congr 1
      by_contra hne
      have h0 := congrFun hij k
      simp only [cayleyBasisVec_succ, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
      omega

private lemma cayleyBasisVecReal_succ_eq (n : ℕ) (k : Fin n) :
    cayleyBasisVecReal n k.succ = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis k := by
  ext j
  have hr : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis k) j =
      if j = k then (1 : ℝ) else 0 := by
    rw [OrthonormalBasis.coe_toBasis, ← EuclideanSpace.basisFun_inner,
      orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal j k]
  rw [hr]
  change (cayleyBasisVec n k.succ j : ℝ) = if j = k then (1 : ℝ) else 0
  rw [cayleyBasisVec_succ]
  by_cases hjk : j = k
  · subst hjk
    simp [Pi.single_eq_same]
  · simp [hjk]

/-- The real Cayley basis vectors `e₀, …, eₙ` are affinely independent in `ℝⁿ`
(`main.tex:136`). -/
theorem affineIndependent_cayleyBasisVecReal (n : ℕ) :
    AffineIndependent ℝ (cayleyBasisVecReal n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (cayleyBasisVecReal n) 0]
  have hzero : cayleyBasisVecReal n 0 = 0 := by
    ext k
    simp [cayleyBasisVecReal]
  have hlin : LinearIndependent ℝ (fun k : Fin n ↦ cayleyBasisVecReal n k.succ) := by
    have heq : (fun k : Fin n ↦ cayleyBasisVecReal n k.succ) =
        ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
      funext (cayleyBasisVecReal_succ_eq n)
    rw [heq]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent
  let e : {x : Fin (n + 1) // x ≠ 0} ≃ Fin n :=
    { toFun := fun x ↦ x.1.pred x.2
      invFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
      left_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2)
      right_inv := fun k ↦ Fin.pred_succ k }
  have hcomp : (fun x : {x : Fin (n + 1) // x ≠ 0} ↦
      cayleyBasisVecReal n x.1 -ᵥ cayleyBasisVecReal n 0) =
      (fun k : Fin n ↦ cayleyBasisVecReal n k.succ) ∘ e := by
    funext x
    simp only [Function.comp_apply, vsub_eq_sub, hzero, sub_zero]
    change cayleyBasisVecReal n x.1 = cayleyBasisVecReal n (x.1.pred x.2).succ
    rw [Fin.succ_pred]
  rw [hcomp]
  exact hlin.comp e e.injective

/-- The real Cayley basis vectors `e₀, …, eₙ` affinely span `ℝⁿ` (`main.tex:136`). -/
theorem affineSpan_cayleyBasisVecReal_eq_top (n : ℕ) :
    affineSpan ℝ (Set.range (cayleyBasisVecReal n)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ affineSpan ℝ (Set.range (cayleyBasisVecReal n)) :=
    subset_affineSpan ℝ _ ⟨0, by ext k; simp [cayleyBasisVecReal]⟩
  have hmemk : ∀ k : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis k ∈
      affineSpan ℝ (Set.range (cayleyBasisVecReal n)) := fun k ↦
    subset_affineSpan ℝ _ ⟨k.succ, cayleyBasisVecReal_succ_eq n k⟩
  have hdir : (affineSpan ℝ (Set.range (cayleyBasisVecReal n))).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hspan : v ∈ Submodule.span ℝ (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := by
      rw [(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq]
      trivial
    refine Submodule.span_le.mpr ?_ hspan
    rintro _ ⟨k, rfl⟩
    have hvsub := AffineSubspace.vsub_mem_direction (hmemk k) hmem0
    rw [vsub_eq_sub, sub_zero] at hvsub
    exact hvsub
  have hx : x -ᵥ (0 : EuclideanSpace ℝ (Fin n)) ∈
      (affineSpan ℝ (Set.range (cayleyBasisVecReal n))).direction := by
    rw [hdir]; trivial
  simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using
    AffineSubspace.vadd_mem_of_mem_direction hx hmem0

/-- The Cayley embedding `(a, eᵢ) ∈ ℤ²ⁿ` for `a ∈ Aᵢ ⊂ ℤⁿ` (Equation (1), `EQ:Cayley`,
`main.tex:133–135`). -/
@[expose] def cayleyEmbed {n : ℕ} (i : Fin (n + 1)) (a : Fin n → ℤ) : Fin (2 * n) → ℤ :=
  fun r ↦
    match (finTwoMulEquiv n).symm r with
    | Sum.inl k => a k
    | Sum.inr k => cayleyBasisVec n i k

/-- Support coordinate projection of a Cayley point in `ℤ²ⁿ`. -/
@[expose] def cayleyFst {n : ℕ} (p : Fin (2 * n) → ℤ) : Fin n → ℤ :=
  fun k ↦ p (finTwoMulEquiv n (Sum.inl k))

/-- Cayley simplex coordinate projection of a point in `ℤ²ⁿ`. -/
@[expose] def cayleySnd {n : ℕ} (p : Fin (2 * n) → ℤ) : Fin n → ℤ :=
  fun k ↦ p (finTwoMulEquiv n (Sum.inr k))

/-- Recovering the support coordinate from a Cayley-embedded point. -/
@[simp] theorem cayleyFst_cayleyEmbed {n : ℕ} (i : Fin (n + 1)) (a : Fin n → ℤ) :
    cayleyFst (cayleyEmbed i a) = a := by
  funext k
  simp [cayleyFst, cayleyEmbed]

/-- Recovering the Cayley basis vector from a Cayley-embedded point. -/
@[simp] theorem cayleySnd_cayleyEmbed {n : ℕ} (i : Fin (n + 1)) (a : Fin n → ℤ) :
    cayleySnd (cayleyEmbed i a) = cayleyBasisVec n i := by
  funext k
  simp [cayleySnd, cayleyEmbed]

/-- The Cayley embedding is jointly injective on `(i, a)`. -/
theorem cayleyEmbed_injective (n : ℕ) :
    Function.Injective (fun p : Fin (n + 1) × (Fin n → ℤ) ↦ cayleyEmbed p.1 p.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h1 : a = b := by
    have := congrArg cayleyFst h
    simpa only [cayleyFst_cayleyEmbed] using this
  have h2 : i = j := by
    have := congrArg cayleySnd h
    simp only [cayleySnd_cayleyEmbed] at this
    exact cayleyBasisVec_injective n this
  exact Prod.ext h2 h1

/-- The Cayley pointset `𝒜 = ⋃_{i=0}^n (Aᵢ × {eᵢ}) ⊂ ℤ²ⁿ` for supports `A₀, …, Aₙ ⊂ ℤⁿ`
(Equation (1), `EQ:Cayley`, `main.tex:133–135`). -/
def cayleyPointSet {n : ℕ} (A : Fin (n + 1) → Finset (Fin n → ℤ)) :
    Finset (Fin (2 * n) → ℤ) :=
  Finset.univ.biUnion fun i ↦ (A i).image (cayleyEmbed i)

/-- Membership characterization for the Cayley pointset `𝒜`. -/
theorem mem_cayleyPointSet_iff {n : ℕ} (A : Fin (n + 1) → Finset (Fin n → ℤ))
    (p : Fin (2 * n) → ℤ) :
    p ∈ cayleyPointSet A ↔ ∃ i : Fin (n + 1), ∃ a ∈ A i, cayleyEmbed i a = p := by
  simp [cayleyPointSet]

/-- The cardinality of the Cayley pointset equals the sum of the support cardinalities:
`|𝒜| = |A₀| + ⋯ + |Aₙ|` (`main.tex:139`). -/
theorem card_cayleyPointSet {n : ℕ} (A : Fin (n + 1) → Finset (Fin n → ℤ)) :
    (cayleyPointSet A).card = ∑ i : Fin (n + 1), (A i).card := by
  unfold cayleyPointSet
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ ?_
    intro a b hab
    exact (Prod.mk.inj (cayleyEmbed_injective n hab)).2
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.1 hpi with ⟨a, _, rfl⟩
    rcases Finset.mem_image.1 hpj with ⟨b, _, hba⟩
    exact hij (Prod.mk.inj (cayleyEmbed_injective n hba)).1.symm

/-- Real Euclidean embedding of an integer support point in `ℤⁿ`. -/
noncomputable def supportToReal {n : ℕ} (a : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ (a k : ℝ))

/-- Coordinate formula for `supportToReal`. -/
theorem supportToReal_apply {n : ℕ} (a : Fin n → ℤ) (k : Fin n) :
    (supportToReal a).ofLp k = (a k : ℝ) := by
  rfl

/-- A family of supports `A₀, …, Aₙ ⊂ ℤⁿ` is *essential* if they jointly affinely span `ℝⁿ` and
every nonempty proper subfamily of cardinality `j` (`1 ≤ j ≤ n`) has affine dimension at least `j`
(Sturmfels 1994; `main.tex:554–556`). -/
def IsEssential {n : ℕ} (A : Fin (n + 1) → Finset (Fin n → ℤ)) : Prop :=
  affineSpan ℝ (⋃ i : Fin (n + 1), supportToReal '' (A i : Set (Fin n → ℤ))) = ⊤ ∧
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I.card ≤ n →
    I.card ≤ Module.finrank ℝ
      (vectorSpan ℝ (⋃ i ∈ I, supportToReal '' (A i : Set (Fin n → ℤ))))

/-- Constructor for `IsEssential`. -/
theorem isEssential_mk {n : ℕ} {A : Fin (n + 1) → Finset (Fin n → ℤ)}
    (hspan : affineSpan ℝ (⋃ i : Fin (n + 1), supportToReal '' (A i : Set (Fin n → ℤ))) = ⊤)
    (hsub : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I.card ≤ n →
      I.card ≤ Module.finrank ℝ
        (vectorSpan ℝ (⋃ i ∈ I, supportToReal '' (A i : Set (Fin n → ℤ))))) :
    IsEssential A := by
  exact ⟨hspan, hsub⟩

/-- Every support in an essential family (`n ≥ 1`) has at least `2` points. -/
theorem IsEssential.two_le_card {n : ℕ} (hn : 1 ≤ n)
    {A : Fin (n + 1) → Finset (Fin n → ℤ)} (hA : IsEssential A) (i : Fin (n + 1)) :
    2 ≤ (A i).card := by
  have hdim := hA.2 {i} (Finset.singleton_nonempty i) (by simpa using hn)
  have hunion : (⋃ j ∈ ({i} : Finset (Fin (n + 1))),
      supportToReal '' (A j : Set (Fin n → ℤ))) = supportToReal '' (A i : Set (Fin n → ℤ)) := by
    ext x
    simp
  rw [Finset.card_singleton, hunion] at hdim
  by_contra hlt
  have hle1 : (A i).card ≤ 1 := by omega
  have hsub : (supportToReal '' (A i : Set (Fin n → ℤ))).Subsingleton := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg supportToReal (Finset.card_le_one.1 hle1 a ha b hb)
  have hvspan : vectorSpan ℝ (supportToReal '' (A i : Set (Fin n → ℤ))) = ⊥ := by
    rw [vectorSpan_def, Submodule.span_eq_bot]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [hsub hx hy, vsub_self]
  rw [hvspan, finrank_bot] at hdim
  omega

/-- For every essential family `A₀, …, Aₙ ⊂ ℤⁿ`, the Cayley pointset satisfies `2n + 1 ≤ |𝒜|`,
so the dimension `|𝒜| - 2n - 1` of the resultant polytope is nonnegative (`main.tex:676–677`). -/
theorem IsEssential.two_mul_add_one_le_card {n : ℕ}
    {A : Fin (n + 1) → Finset (Fin n → ℤ)} (hA : IsEssential A) :
    2 * n + 1 ≤ (cayleyPointSet A).card := by
  rw [card_cayleyPointSet]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.mul_zero, zero_add]
    rw [Fin.sum_univ_one]
    by_contra hlt
    have hempty : A 0 = ∅ := Finset.card_eq_zero.1 (by omega)
    have htop := hA.1
    have hbot : (⋃ i : Fin 1, supportToReal '' (A i : Set (Fin 0 → ℤ))) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro i a ha _
      rw [Fin.eq_zero i, hempty] at ha
      exact Finset.notMem_empty a ha
    rw [hbot, (affineSpan_eq_bot ℝ (s := ∅)).2 rfl] at htop
    have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈
        (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 0))) := by
      rw [htop]; trivial
    exact h0
  · have hsum : ∑ _i : Fin (n + 1), 2 ≤ ∑ i : Fin (n + 1), (A i).card :=
      Finset.sum_le_sum fun i _ ↦ hA.two_le_card hn i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega

end CayleySetup

section VolumeAndMixedCells

/-- Homogeneous `(d + 1) × (d + 1)` matrix of `d + 1` points `v₀, …, v_d ∈ ℝᵈ`, with the point
coordinates in rows `0, …, d - 1` and `1` in the last row. -/
@[expose] def simplexHomMatrix {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (1 : ℝ) (fun k ↦ v j k) i

/-- Integer homogeneous `(d + 1) × (d + 1)` matrix for `d + 1` lattice points in `ℤᵈ`. -/
@[expose] def latticeSimplexHomMatrix {d : ℕ} (v : Fin (d + 1) → (Fin d → ℤ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.lastCases (1 : ℤ) (fun k ↦ v j k) i

/-- Normalized volume `vol(σ) = |det [v₀ … v_d; 1 … 1]|` of a `d`-simplex in `ℝᵈ`
(`main.tex:479–480`). -/
noncomputable def normalizedVol {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) : ℝ :=
  |(simplexHomMatrix v).det|

/-- Normalized integer volume of a lattice `d`-simplex in `ℤᵈ`, valued in `ℕ`
(`main.tex:479, 624`). -/
def normalizedLatticeVol {d : ℕ} (v : Fin (d + 1) → (Fin d → ℤ)) : ℕ :=
  (latticeSimplexHomMatrix v).det.natAbs

/-- The real normalized volume of a lattice simplex equals the cast of its natural-number
normalized lattice volume (`main.tex:624–634`). -/
theorem normalizedVol_intCast {d : ℕ} (v : Fin (d + 1) → (Fin d → ℤ)) :
    normalizedVol (fun j k ↦ (v j k : ℝ)) = (normalizedLatticeVol v : ℝ) := by
  unfold normalizedVol normalizedLatticeVol
  have hmat : simplexHomMatrix (fun j k ↦ (v j k : ℝ)) =
      (Int.castRingHom ℝ).mapMatrix (latticeSimplexHomMatrix v) := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;>
      simp [simplexHomMatrix, latticeSimplexHomMatrix]
  rw [hmat, ← RingHom.map_det (Int.castRingHom ℝ), eq_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  rfl

/-- Normalized simplex volume is always nonnegative. -/
theorem normalizedVol_nonneg {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    0 ≤ normalizedVol v :=
  abs_nonneg _

/-- Normalized simplex volume is invariant under relabeling the vertices. -/
theorem normalizedVol_reindex {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ))
    (e : Fin (d + 1) ≃ Fin (d + 1)) :
    normalizedVol (v ∘ e) = normalizedVol v := by
  unfold normalizedVol
  have hmat : simplexHomMatrix (v ∘ e) = (simplexHomMatrix v).submatrix id e := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [simplexHomMatrix]
  rw [hmat]
  exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e (simplexHomMatrix v)

/-- A finite subset `σ ⊂ ℤ²ⁿ` of Cayley points is *`i`-mixed* if it contains exactly `1` point
with Cayley coordinate `eᵢ` and exactly `2` points with Cayley coordinate `eⱼ` for each `j ≠ i`
(`main.tex:524–527, 622–623`). -/
def IsIMixed {n : ℕ} (i : Fin (n + 1)) (σ : Finset (Fin (2 * n) → ℤ)) : Prop :=
  (∀ p ∈ σ, ∃ j : Fin (n + 1), cayleySnd p = cayleyBasisVec n j) ∧
  (σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n i)).card = 1 ∧
  ∀ j : Fin (n + 1), j ≠ i →
    (σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n j)).card = 2

/-- A subset `σ ⊂ ℤ²ⁿ` is *`a`-mixed* (for `a ∈ σ`) if it is `i`-mixed for the Cayley index `i`
of `a` (`main.tex:524–526, 619–623`). -/
def IsAMixed {n : ℕ} (a : Fin (2 * n) → ℤ) (σ : Finset (Fin (2 * n) → ℤ)) : Prop :=
  a ∈ σ ∧ ∃ i : Fin (n + 1), cayleySnd a = cayleyBasisVec n i ∧ IsIMixed i σ

/-- Every `i`-mixed cell in `ℤ²ⁿ` has exactly `2n + 1` vertices (the vertex count of a
full-dimensional `2n`-simplex in the Cayley triangulation). -/
theorem IsIMixed.card_eq {n : ℕ} {i : Fin (n + 1)} {σ : Finset (Fin (2 * n) → ℤ)}
    (hσ : IsIMixed i σ) : σ.card = 2 * n + 1 := by
  classical
  have hpart : σ = Finset.univ.biUnion
      (fun j : Fin (n + 1) ↦ σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n j)) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hp ↦ let ⟨j, hj⟩ := hσ.1 p hp; ⟨j, hp, hj⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))
      (fun j ↦ σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n j)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have e₁ := (Finset.mem_filter.1 hp₁).2
    have e₂ := (Finset.mem_filter.1 hp₂).2
    exact hne (cayleyBasisVec_injective n (e₁.symm.trans e₂))
  rw [hpart, Finset.card_biUnion hdisj, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hσ.2.1]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n j)).card =
      ∑ _j ∈ Finset.univ.erase i, 2 :=
    Finset.sum_congr rfl fun j hj ↦ hσ.2.2 j (Finset.ne_of_mem_erase hj)
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
  omega

/-- Every `i`-mixed cell contains a unique vertex `vᵢ` with Cayley coordinate `eᵢ`
(`main.tex:524–526`). -/
theorem IsIMixed.existsUnique_vertex {n : ℕ} {i : Fin (n + 1)}
    {σ : Finset (Fin (2 * n) → ℤ)} (hσ : IsIMixed i σ) :
    ∃! a, a ∈ σ ∧ cayleySnd a = cayleyBasisVec n i := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hσ.2.1
  refine ⟨a, ?_, fun b hb ↦ ?_⟩
  · have hmem : a ∈ σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n i) := by
      rw [ha]; exact Finset.mem_singleton_self a
    exact Finset.mem_filter.1 hmem
  · have hmem : b ∈ σ.filter (fun p ↦ cayleySnd p = cayleyBasisVec n i) :=
      Finset.mem_filter.2 hb
    rw [ha] at hmem
    exact Finset.mem_singleton.1 hmem

/-- An `i`-mixed cell determines its unique mixed index `i` (`n ≥ 1`). -/
theorem IsIMixed.unique_index {n : ℕ} {i j : Fin (n + 1)}
    {σ : Finset (Fin (2 * n) → ℤ)} (hi : IsIMixed i σ) (hj : IsIMixed j σ) :
    i = j := by
  by_contra hne
  have h1 := hi.2.2 j (Ne.symm hne)
  have h2 := hj.2.1
  omega

/-- The GKZ volume vector `φ_T(a) = ∑_{σ ∈ T, a ∈ σ} vol(σ)` (Equation (2), `Evolume_embed`,
`main.tex:488–490`) for a finite collection `T` of `(2n)`-simplices with volume function `vol`. -/
def gkzVector {α β : Type*} [DecidableEq α] (T : Finset β) (verts : β → Finset α)
    (vol : β → ℝ) (a : α) : ℝ :=
  ∑ σ ∈ T.filter (fun σ ↦ a ∈ verts σ), vol σ

/-- The resultant vertex vector `ρ_T(a) = ∑_{σ ∈ T, a-mixed} vol(σ)` (Equation (5), `Eq:rho`,
`main.tex:618–621`), summing normalized volumes of `a`-mixed simplices in `T`. -/
noncomputable def resultantVector {n : ℕ} {β : Type*} (T : Finset β)
    (verts : β → Finset (Fin (2 * n) → ℤ)) (vol : β → ℝ) (a : Fin (2 * n) → ℤ) : ℝ :=
  let _ := Classical.decPred (fun σ ↦ IsAMixed a (verts σ))
  ∑ σ ∈ T.filter (fun σ ↦ IsAMixed a (verts σ)), vol σ

/-- Natural-number resultant vector for lattice simplices (`main.tex:624–634`). -/
noncomputable def resultantVectorNat {n : ℕ} {β : Type*} (T : Finset β)
    (verts : β → Finset (Fin (2 * n) → ℤ)) (volNat : β → ℕ) (a : Fin (2 * n) → ℤ) : ℕ :=
  let _ := Classical.decPred (fun σ ↦ IsAMixed a (verts σ))
  ∑ σ ∈ T.filter (fun σ ↦ IsAMixed a (verts σ)), volNat σ

/-- Every coordinate of `ρ_T` is nonnegative whenever simplex volumes are nonnegative. -/
theorem resultantVector_nonneg {n : ℕ} {β : Type*} (T : Finset β)
    (verts : β → Finset (Fin (2 * n) → ℤ)) {vol : β → ℝ} (hvol : ∀ σ ∈ T, 0 ≤ vol σ)
    (a : Fin (2 * n) → ℤ) : 0 ≤ resultantVector T verts vol a := by
  classical
  unfold resultantVector
  exact Finset.sum_nonneg fun σ hσ ↦ hvol σ (Finset.mem_filter.1 hσ).1

/-- Every coordinate of `ρ_T` is bounded above by the corresponding coordinate of the GKZ vector
`φ_T` (`0 ≤ ρ_T(a) ≤ φ_T(a)`). -/
theorem resultantVector_le_gkzVector {n : ℕ} {β : Type*} (T : Finset β)
    (verts : β → Finset (Fin (2 * n) → ℤ)) {vol : β → ℝ} (hvol : ∀ σ ∈ T, 0 ≤ vol σ)
    (a : Fin (2 * n) → ℤ) :
    resultantVector T verts vol a ≤ gkzVector T verts vol a := by
  classical
  unfold resultantVector gkzVector
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun σ hσ _ ↦ hvol σ (Finset.mem_filter.1 hσ).1)
  intro σ hσ
  obtain ⟨hσT, hmix⟩ := Finset.mem_filter.1 hσ
  exact Finset.mem_filter.2 ⟨hσT, hmix.1⟩

/-- For lattice simplices with integer normalized volumes, `ρ_T(a) ∈ ℕ` (`main.tex:620, 624`). -/
theorem resultantVector_eq_natCast {n : ℕ} {β : Type*} (T : Finset β)
    (verts : β → Finset (Fin (2 * n) → ℤ)) (volNat : β → ℕ) (a : Fin (2 * n) → ℤ) :
    resultantVector T verts (fun σ ↦ (volNat σ : ℝ)) a =
      (resultantVectorNat T verts volNat a : ℝ) := by
  classical
  unfold resultantVector resultantVectorNat
  push_cast
  rfl

end VolumeAndMixedCells

section HomogeneitySystem

/-- The `(2n + 1) × |𝒜|` homogeneity matrix `M` (`main.tex:681–686`) whose `j`-th column consists
of the support point `a_j ∈ ℝⁿ` followed by the `i_j`-th standard unit vector in `ℝ^{n+1}`. -/
@[expose] def homogeneityMatrix {n : ℕ} {ι : Type*} (idx : ι → Fin (n + 1))
    (pts : ι → (Fin n → ℝ)) : Matrix (Fin n ⊕ Fin (n + 1)) ι ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl k => pts j k
    | Sum.inr i => if i = idx j then 1 else 0

/-- Block-matrix coordinate reconstruction for the homogeneity linear system `M [X; V] = C`
(`main.tex:691–699`): if `M = [M₁ M₂]` with `M₁` invertible, then `M₁ X + M₂ V = C` holds if and
only if `X = M₁⁻¹ (C - M₂ V)`. -/
theorem homogeneity_reconstruct {R : Type*} [CommRing R]
    {m k u : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    (M₁ : Matrix m m R) (M₂ : Matrix m k R) [Invertible M₁]
    (X : Matrix m u R) (V : Matrix k u R) (C : Matrix m u R) :
    M₁ * X + M₂ * V = C ↔ X = ⅟M₁ * (C - M₂ * V) := by
  constructor
  · intro h
    calc X = ⅟M₁ * (M₁ * X) := by rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      _ = ⅟M₁ * (C - M₂ * V) := by rw [← h, add_sub_cancel_right]
  · intro h
    rw [h, ← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul, sub_add_cancel]

/-- Vector form of the homogeneity linear reconstruction (`main.tex:688–699`): when `M = [M₁ M₂]`
has invertible square block `M₁`, the projection `(x, v) ↦ v` restricted to the homogeneity fiber
`{(x, v) | M₁ *ᵥ x + M₂ *ᵥ v = c}` is a bijection onto the projected coordinate space, with
explicit affine inverse `v ↦ (⅟M₁ *ᵥ (c - M₂ *ᵥ v), v)`. -/
theorem homogeneity_proj_bijective {R : Type*} [CommRing R]
    {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    (M₁ : Matrix m m R) (M₂ : Matrix m k R) [Invertible M₁] (c : m → R) :
    Function.Bijective
      (fun p : {z : (m → R) × (k → R) // M₁ *ᵥ z.1 + M₂ *ᵥ z.2 = c} ↦ p.1.2) := by
  constructor
  · rintro ⟨⟨x₁, v₁⟩, h₁⟩ ⟨⟨x₂, v₂⟩, h₂⟩ hv
    dsimp only at hv
    subst hv
    have hx : M₁ *ᵥ x₁ = M₁ *ᵥ x₂ := by
      calc M₁ *ᵥ x₁ = c - M₂ *ᵥ v₁ := eq_sub_of_add_eq h₁
        _ = M₁ *ᵥ x₂ := (eq_sub_of_add_eq h₂).symm
    have hx' : x₁ = x₂ := by
      calc x₁ = (⅟M₁ * M₁) *ᵥ x₁ := by rw [invOf_mul_self, Matrix.one_mulVec]
        _ = ⅟M₁ *ᵥ (M₁ *ᵥ x₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = ⅟M₁ *ᵥ (M₁ *ᵥ x₂) := by rw [hx]
        _ = (⅟M₁ * M₁) *ᵥ x₂ := Matrix.mulVec_mulVec _ _ _
        _ = x₂ := by rw [invOf_mul_self, Matrix.one_mulVec]
    exact Subtype.ext (Prod.ext hx' rfl)
  · intro v
    refine ⟨⟨(⅟M₁ *ᵥ (c - M₂ *ᵥ v), v), ?_⟩, rfl⟩
    rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec, sub_add_cancel]

end HomogeneitySystem

end Papers.arxiv_1108_5985
