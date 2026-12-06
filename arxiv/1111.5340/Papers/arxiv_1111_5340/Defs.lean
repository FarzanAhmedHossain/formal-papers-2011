module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "On the Expected
   Complexity of Random Convex Hulls", arXiv:1111.5340, https://arxiv.org/abs/1111.5340.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for "On the Expected Complexity of Random Convex Hulls"

Core definitions and semantic API for the formalization of Sariel Har-Peled's paper
*"On the Expected Complexity of Random Convex Hulls"* (`arXiv:1111.5340v1`).

## Main definitions

* **Uniform i.i.d. sampling**: `uniformMeasure`, `iidUniformMeasure`, `expectedConvexHullArea`,
  `expectedConvexHullVertices`.
* **Planar regions**: `Plane`, `disk`, `unitDisk`, `unitSquare`, `DiskCap`.
* **Generalized `𝒟`-convexity** (Section 3): `unitDir`, `IsDirectionSet`, `allDirections`,
  `rectilinearDirections`, `rotatedRectilinearDirections`, `IsDConvex`, `dConvexHullBasic`,
  `IsDConvexFn`, `functionalDConvexHull`, `IsFunctionallyDConvex`, `det2`, `ccwAngle`, `IsDPair`,
  `pspan`, `leftQuadrant`, `rightQuadrant`, `leftHalfPlane`, `rightHalfPlane`,
  `directionQuadrants`, `translates`, `directionTranslates`, `dConvexHull`, `directionDensity`,
  `IsFlatBoundaryPoint`, `polygonalVertices`, `IsPolygonalSet`, `IsSafePoint`, `unsafeSet`,
  `expectedDConvexHullArea`, `expectedDConvexHullVertices`.
* **Higher-dimensional quadrant hull** (Section 4): `qHull`, `openOrthant`, `translatedOrthant`,
  `orthantComplements`, `quadrantHull`, `IsQscExposedPoint`, `IsQscExposedSet`,
  `quadrantBoundaryCount`, `unitHypercube`, `expectedQuadrantBoundaryCount`, `IsMaximum`,
  `maximaSet`, `expectedMaximaCount`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-- The Euclidean plane `ℝ²` modeled by `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Uniform sampling and planar shapes -/

/-- The uniform probability measure on a measurable subset `C ⊆ ℝᵈ`, defined as the Lebesgue
volume conditioned on `C`. -/
noncomputable def uniformMeasure {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume C

/-- The distribution of `n` points chosen uniformly and independently from `C ⊆ ℝᵈ`. -/
noncomputable def iidUniformMeasure {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin n ↦ uniformMeasure C)

/-- The closed disk `B_r` of radius `r` centered at the origin in `ℝ²` (`main.tex:928-931`). -/
noncomputable def disk (r : ℝ) : Set Plane := Metric.closedBall (0 : Plane) r

/-- The closed unit disk `B₁` centered at the origin in `ℝ²`. -/
noncomputable def unitDisk : Set Plane := disk 1

/-- The unit square `[0, 1]²` in `ℝ²`. -/
def unitSquare : Set Plane := EuclideanGeometry.unitCoordSquare

/-- The vertices of the convex hull of `S`, defined as its extreme points. -/
def convexHullVertices {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (convexHull ℝ S).extremePoints ℝ

/-- The expected area of the convex hull of `n` i.i.d. uniform points in `C ⊆ ℝ²`. -/
noncomputable def expectedConvexHullArea (C : Set Plane) (n : ℕ) : ℝ :=
  ∫ ω, volume.real (convexHull ℝ (Set.range ω)) ∂(iidUniformMeasure C n)

/-- The expected number of vertices of the convex hull of `n` i.i.d. uniform points in `C ⊆ ℝᵈ`. -/
noncomputable def expectedConvexHullVertices {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  ∫ ω, ((convexHullVertices (Set.range ω)).ncard : ℝ) ∂(iidUniformMeasure C n)

/-- Unfolding characterization of `iidUniformMeasure`. -/
theorem iidUniformMeasure_eq_pi {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    iidUniformMeasure C n = Measure.pi (fun _ : Fin n ↦ uniformMeasure C) := by rfl

/-- Characterization of `convexHullVertices`. -/
theorem convexHullVertices_eq {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    convexHullVertices S = (convexHull ℝ S).extremePoints ℝ := by rfl

/-- Integral representation of `expectedConvexHullArea`. -/
theorem expectedConvexHullArea_eq (C : Set Plane) (n : ℕ) :
    expectedConvexHullArea C n =
      ∫ ω, volume.real (convexHull ℝ (Set.range ω)) ∂(iidUniformMeasure C n) := by rfl

/-- Integral representation of `expectedConvexHullVertices`. -/
theorem expectedConvexHullVertices_eq {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    expectedConvexHullVertices C n =
      ∫ ω, ((convexHullVertices (Set.range ω)).ncard : ℝ) ∂(iidUniformMeasure C n) := by rfl

/-- Membership in `disk r` is norm at most `r`. -/
theorem mem_disk_iff {r : ℝ} {p : Plane} : p ∈ disk r ↔ ‖p‖ ≤ r := by
  simp [disk, Metric.mem_closedBall, dist_zero_right]

/-- Membership in `unitDisk` is norm at most `1`. -/
theorem mem_unitDisk_iff {p : Plane} : p ∈ unitDisk ↔ ‖p‖ ≤ 1 :=
  mem_disk_iff

/-- `disk r` is closed. -/
theorem isClosed_disk (r : ℝ) : IsClosed (disk r) := Metric.isClosed_closedBall

/-- `disk r` is compact. -/
theorem isCompact_disk (r : ℝ) : IsCompact (disk r) := isCompact_closedBall (0 : Plane) r

/-- `disk r` is bounded. -/
theorem isBounded_disk (r : ℝ) : Bornology.IsBounded (disk r) := Metric.isBounded_closedBall

/-- `disk r` is convex. -/
theorem convex_disk (r : ℝ) : Convex ℝ (disk r) := convex_closedBall (0 : Plane) r

/-- `disk r` is measurable. -/
theorem measurableSet_disk (r : ℝ) : MeasurableSet (disk r) := (isClosed_disk r).measurableSet

/-- `unitDisk` equals `disk 1`. -/
theorem unitDisk_eq : unitDisk = disk 1 := by rfl

/-- `unitDisk` is closed. -/
theorem isClosed_unitDisk : IsClosed unitDisk := isClosed_disk 1

/-- `unitDisk` is compact. -/
theorem isCompact_unitDisk : IsCompact unitDisk := isCompact_disk 1

/-- `unitDisk` is bounded. -/
theorem isBounded_unitDisk : Bornology.IsBounded unitDisk := isBounded_disk 1

/-- `unitDisk` is convex. -/
theorem convex_unitDisk : Convex ℝ unitDisk := convex_disk 1

/-- `unitDisk` is measurable. -/
theorem measurableSet_unitDisk : MeasurableSet unitDisk := measurableSet_disk 1

/-- Lebesgue area of `disk r` for `r ≥ 0`. -/
theorem volume_disk {r : ℝ} (hr : 0 ≤ r) : volume (disk r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [disk, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Real Lebesgue area of `disk r` for `r ≥ 0`. -/
theorem volume_real_disk {r : ℝ} (hr : 0 ≤ r) : volume.real (disk r) = Real.pi * r ^ 2 := by
  rw [Measure.real, volume_disk hr, ENNReal.toReal_ofReal (by positivity)]

/-- Lebesgue area of `unitDisk`. -/
theorem volume_unitDisk : volume unitDisk = ENNReal.ofReal Real.pi := by
  simpa [unitDisk] using volume_disk (r := 1) zero_le_one

/-- Real Lebesgue area of `unitDisk`. -/
theorem volume_real_unitDisk : volume.real unitDisk = Real.pi := by
  simpa [unitDisk] using volume_real_disk (r := 1) zero_le_one

/-- `unitDisk` has nonzero area. -/
theorem volume_unitDisk_ne_zero : volume unitDisk ≠ 0 := by
  rw [volume_unitDisk]
  exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'

/-- `unitDisk` has finite area. -/
theorem volume_unitDisk_ne_top : volume unitDisk ≠ ∞ := by
  rw [volume_unitDisk]
  exact ENNReal.ofReal_ne_top

/-- Membership in `unitSquare`. -/
theorem mem_unitSquare_iff {p : Plane} : p ∈ unitSquare ↔ p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1 :=
  EuclideanGeometry.mem_unitCoordSquare_iff

/-- `unitSquare` is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare := EuclideanGeometry.isClosed_unitCoordSquare

/-- `unitSquare` is measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  EuclideanGeometry.measurableSet_unitCoordSquare

/-- Lebesgue area of `unitSquare`. -/
theorem volume_unitSquare : volume unitSquare = 1 := EuclideanGeometry.volume_unitCoordSquare

/-- Real Lebesgue area of `unitSquare`. -/
theorem volume_real_unitSquare : volume.real unitSquare = 1 :=
  EuclideanGeometry.volume_real_unitCoordSquare

/-- `unitSquare` is convex. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquare_iff] at hx hy ⊢
  constructor <;> constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · nlinarith [hx.1.1, hy.1.1]
  · nlinarith [hx.1.2, hy.1.2]
  · nlinarith [hx.2.1, hy.2.1]
  · nlinarith [hx.2.2, hy.2.2]

/-- `unitSquare` is bounded. -/
theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset ?_
  intro p hp
  rw [mem_unitSquare_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  nlinarith [norm_nonneg p]

/-- `uniformMeasure C` is a probability measure whenever `0 < volume C < ∞`. -/
theorem isProbabilityMeasure_uniformMeasure {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) :
    IsProbabilityMeasure (uniformMeasure C) := by
  refine ⟨?_⟩
  rw [uniformMeasure, ProbabilityTheory.cond_apply' MeasurableSet.univ, Set.inter_univ,
    ENNReal.inv_mul_cancel h0 htop]

/-- `iidUniformMeasure C n` is a probability measure whenever `0 < volume C < ∞`. -/
theorem isProbabilityMeasure_iidUniformMeasure {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (n : ℕ) :
    IsProbabilityMeasure (iidUniformMeasure C n) := by
  have := isProbabilityMeasure_uniformMeasure h0 htop
  exact Measure.pi.instIsProbabilityMeasure _

/-- Measure of a set under `uniformMeasure C` when `C` is measurable. -/
theorem uniformMeasure_apply {d : ℕ} {C A : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) :
    uniformMeasure C A = (volume C)⁻¹ * volume (C ∩ A) :=
  ProbabilityTheory.cond_apply hC volume A

/-- Measure of a measurable set under `uniformMeasure C`. -/
theorem uniformMeasure_apply' {d : ℕ} {C A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    uniformMeasure C A = (volume C)⁻¹ * volume (C ∩ A) :=
  ProbabilityTheory.cond_apply' hA volume

/-- Real probability of a set under `uniformMeasure C`. -/
theorem uniformMeasure_real_apply {d : ℕ} {C A : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) :
    (uniformMeasure C).real A = volume.real (C ∩ A) / volume.real C := by
  rw [Measure.real, uniformMeasure_apply hC, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, Measure.real, Measure.real]

/-- Almost every point drawn from `uniformMeasure C` lies in `C`. -/
theorem ae_mem_uniformMeasure {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) :
    ∀ᵐ x ∂(uniformMeasure C), x ∈ C := by
  rw [ae_iff, uniformMeasure_apply hC]
  have h : C ∩ {a | a ∉ C} = ∅ := by ext x; simp
  simp [h]

/-- Almost every `n`-tuple drawn from `iidUniformMeasure C n` has all points in `C`. -/
theorem ae_range_subset_iidUniformMeasure {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (n : ℕ) :
    ∀ᵐ ω ∂(iidUniformMeasure C n), Set.range ω ⊆ C := by
  have := isProbabilityMeasure_uniformMeasure h0 htop
  have h1 : ∀ i : Fin n, ∀ᵐ ω ∂(iidUniformMeasure C n), ω i ∈ C := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (iidUniformMeasure C n) (uniformMeasure C) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure C) i
    exact hmp.quasiMeasurePreserving.ae (ae_mem_uniformMeasure hC)
  filter_upwards [ae_all_iff.mpr h1] with ω hω
  rintro _ ⟨i, rfl⟩
  exact hω i

/-- Probability that all `n` i.i.d. uniform points in `C` miss a measurable set `A`. -/
theorem iidUniformMeasure_disjoint_range {d : ℕ} {C A : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hA : MeasurableSet A)
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (n : ℕ) :
    (iidUniformMeasure C n).real {ω | Set.range ω ∩ A = ∅} =
      (1 - volume.real (C ∩ A) / volume.real C) ^ n := by
  have := isProbabilityMeasure_uniformMeasure h0 htop
  have hset : {ω : Fin n → EuclideanSpace ℝ (Fin d) | Set.range ω ∩ A = ∅} =
      Set.univ.pi (fun _ : Fin n ↦ Aᶜ) := by
    ext ω
    simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
  rw [hset, Measure.real, iidUniformMeasure, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  have hcompl : uniformMeasure C Aᶜ = 1 - uniformMeasure C A := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ]
  rw [hcompl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  exact congrArg (1 - ·) (uniformMeasure_real_apply hC)

/-! ### Generalized `𝒟`-convexity (Section 3) -/

/-- The unit direction vector `(cos θ, sin θ)` in `ℝ²`. -/
noncomputable def unitDir (θ : ℝ) : Plane :=
  EuclideanGeometry.planarPoint (Real.cos θ) (Real.sin θ)

/-- First coordinate of `unitDir θ`. -/
@[simp] theorem unitDir_apply_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ :=
  EuclideanGeometry.planarPoint_apply_zero _ _

/-- Second coordinate of `unitDir θ`. -/
@[simp] theorem unitDir_apply_one (θ : ℝ) : unitDir θ 1 = Real.sin θ :=
  EuclideanGeometry.planarPoint_apply_one _ _

/-- `unitDir θ` has unit Euclidean norm. -/
@[simp] theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  have hsq : ‖unitDir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitDir θ)]

/-- Inner product of two unit direction vectors. -/
theorem inner_unitDir_unitDir (θ₁ θ₂ : ℝ) :
    inner ℝ (unitDir θ₁) (unitDir θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [Real.cos_sub, mul_comm]

/-- A set `D ⊆ ℝ²` is a *set of directions* if every `v ∈ D` has unit norm and `D` is centrally
symmetric (`main.tex:678-680`). -/
def IsDirectionSet (D : Set Plane) : Prop :=
  (∀ v ∈ D, ‖v‖ = 1) ∧ (∀ v ∈ D, -v ∈ D)

/-- Characterization of `IsDirectionSet`. -/
theorem isDirectionSet_iff {D : Set Plane} :
    IsDirectionSet D ↔ (∀ v ∈ D, ‖v‖ = 1) ∧ (∀ v ∈ D, -v ∈ D) := by rfl

/-- The set `𝒟_ℝ` of all unit directions in `ℝ²` (`main.tex:681`). -/
def allDirections : Set Plane := {v : Plane | ‖v‖ = 1}

/-- Membership in `allDirections`. -/
theorem mem_allDirections_iff {v : Plane} : v ∈ allDirections ↔ ‖v‖ = 1 := by rfl

/-- The axis-aligned rectilinear direction set `𝒟_{xy} = {(0,1), (1,0), (0,-1), (-1,0)}`
(`main.tex:796-797`). -/
noncomputable def rectilinearDirections : Set Plane :=
  {unitDir 0, unitDir (Real.pi / 2), unitDir Real.pi, unitDir (3 * Real.pi / 2)}

/-- Membership in `rectilinearDirections`. -/
theorem mem_rectilinearDirections_iff {v : Plane} :
    v ∈ rectilinearDirections ↔
      v = unitDir 0 ∨ v = unitDir (Real.pi / 2) ∨ v = unitDir Real.pi ∨
        v = unitDir (3 * Real.pi / 2) := by
  simp [rectilinearDirections]

/-- The 45-degree rotated rectilinear direction set `𝒟_{xy}'` (`main.tex:1288-1289`). -/
noncomputable def rotatedRectilinearDirections : Set Plane :=
  {unitDir (Real.pi / 4), unitDir (3 * Real.pi / 4),
   unitDir (5 * Real.pi / 4), unitDir (7 * Real.pi / 4)}

/-- Membership in `rotatedRectilinearDirections`. -/
theorem mem_rotatedRectilinearDirections_iff {v : Plane} :
    v ∈ rotatedRectilinearDirections ↔
      v = unitDir (Real.pi / 4) ∨ v = unitDir (3 * Real.pi / 4) ∨
        v = unitDir (5 * Real.pi / 4) ∨ v = unitDir (7 * Real.pi / 4) := by
  simp [rotatedRectilinearDirections]

/-- A set `C ⊆ ℝ²` is `D`-convex if its intersection with every line in direction `v ∈ D` is
connected (`main.tex:681-683`). -/
def IsDConvex (D : Set Plane) (C : Set Plane) : Prop :=
  ∀ x : Plane, ∀ v ∈ D, IsConnected ({t : ℝ | x + t • v ∈ C}) ∨
    {t : ℝ | x + t • v ∈ C} = ∅

/-- Equivalently, `C` is `D`-convex iff every line slice in direction `v ∈ D` is preconnected. -/
theorem isDConvex_iff_preconnected (D C : Set Plane) :
    IsDConvex D C ↔ ∀ x : Plane, ∀ v ∈ D, IsPreconnected {t : ℝ | x + t • v ∈ C} := by
  constructor
  · intro h x v hv
    rcases h x v hv with hc | he
    · exact hc.isPreconnected
    · rw [he]
      exact isPreconnected_empty
  · intro h x v hv
    by_cases hne : ({t : ℝ | x + t • v ∈ C}).Nonempty
    · exact Or.inl ⟨hne, h x v hv⟩
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The `D`-convex hull `𝒞ℋ_D(C)`: the smallest `D`-convex set containing `C`
(`main.tex:687-689`). -/
def dConvexHullBasic (D : Set Plane) (C : Set Plane) : Set Plane :=
  ⋂₀ {K : Set Plane | C ⊆ K ∧ IsDConvex D K}

/-- Membership in `dConvexHullBasic`. -/
theorem mem_dConvexHullBasic_iff {D C : Set Plane} {x : Plane} :
    x ∈ dConvexHullBasic D C ↔ ∀ K : Set Plane, C ⊆ K → IsDConvex D K → x ∈ K := by
  simp [dConvexHullBasic]

/-- A real function `f : ℝ² → ℝ` is `D`-convex on a `D`-convex set `C` if for every `x ∈ C` and
`v ∈ D`, the slice `t ↦ f (x + t • v)` is convex on `{t | x + t • v ∈ C}`
(Definition, `main.tex:701-711`). -/
def IsDConvexFn (D : Set Plane) (C : Set Plane) (f : Plane → ℝ) : Prop :=
  IsDConvex D C ∧ ∀ x ∈ C, ∀ v ∈ D, ConvexOn ℝ {t : ℝ | x + t • v ∈ C} (fun t ↦ f (x + t • v))

/-- Characterization of `IsDConvexFn`. -/
theorem isDConvexFn_iff {D C : Set Plane} {f : Plane → ℝ} :
    IsDConvexFn D C f ↔
      IsDConvex D C ∧
        ∀ x ∈ C, ∀ v ∈ D, ConvexOn ℝ {t : ℝ | x + t • v ∈ C} (fun t ↦ f (x + t • v)) := by rfl

/-- The functional `D`-convex hull `𝒞ℋ^D(C)` (Definition, `main.tex:713-724`), guarded against
unbounded or empty `C` via universal upper bounds. -/
def functionalDConvexHull (D : Set Plane) (C : Set Plane) : Set Plane :=
  {x : Plane | ∀ f : Plane → ℝ, IsDConvexFn D Set.univ f →
    ∀ M : ℝ, (∀ y ∈ C, f y ≤ M) → f x ≤ M}

/-- Membership in `functionalDConvexHull`. -/
theorem mem_functionalDConvexHull_iff {D C : Set Plane} {x : Plane} :
    x ∈ functionalDConvexHull D C ↔
      ∀ f : Plane → ℝ, IsDConvexFn D Set.univ f → ∀ M : ℝ, (∀ y ∈ C, f y ≤ M) → f x ≤ M := by rfl

/-- A set `C ⊆ ℝ²` is *functionally `D`-convex* if `C = 𝒞ℋ^D(C)` (`main.tex:722-723`). -/
def IsFunctionallyDConvex (D : Set Plane) (C : Set Plane) : Prop :=
  C = functionalDConvexHull D C

/-- Characterization of `IsFunctionallyDConvex`. -/
theorem isFunctionallyDConvex_iff {D C : Set Plane} :
    IsFunctionallyDConvex D C ↔ C = functionalDConvexHull D C := by rfl

/-- The two-dimensional determinant (oriented cross product) `v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0`. -/
def det2 (v₁ v₂ : Plane) : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0

/-- Formula for `det2`. -/
theorem det2_eq (v₁ v₂ : Plane) : det2 v₁ v₂ = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by rfl

/-- Determinant of two unit direction vectors is `sin (θ₂ - θ₁)`. -/
theorem det2_unitDir_unitDir (θ₁ θ₂ : ℝ) :
    det2 (unitDir θ₁) (unitDir θ₂) = Real.sin (θ₂ - θ₁) := by
  rw [det2_eq, unitDir_apply_zero, unitDir_apply_one, unitDir_apply_zero, unitDir_apply_one,
    Real.sin_sub]
  ring

/-- The counterclockwise angle from `v₁` to `v₂` in `(0, 2π]` for unit vectors `v₁, v₂ ∈ ℝ²`. -/
noncomputable def ccwAngle (v₁ v₂ : Plane) : ℝ :=
  let a := Complex.arg ((inner ℝ v₁ v₂ : ℂ) + (det2 v₁ v₂ : ℂ) * Complex.I)
  if 0 < a then a else a + 2 * Real.pi

/-- Evaluation of `ccwAngle` in terms of `Complex.arg`. -/
theorem ccwAngle_eq (v₁ v₂ : Plane) :
    ccwAngle v₁ v₂ =
      let a := Complex.arg ((inner ℝ v₁ v₂ : ℂ) + (det2 v₁ v₂ : ℂ) * Complex.I)
      if 0 < a then a else a + 2 * Real.pi := by rfl

/-- `ccwAngle` is always strictly positive. -/
theorem ccwAngle_pos (v₁ v₂ : Plane) : 0 < ccwAngle v₁ v₂ := by
  rw [ccwAngle_eq]
  dsimp only
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg ((inner ℝ v₁ v₂ : ℂ) + (det2 v₁ v₂ : ℂ) * Complex.I)]

/-- `ccwAngle` is at most `2π`. -/
theorem ccwAngle_le_two_pi (v₁ v₂ : Plane) : ccwAngle v₁ v₂ ≤ 2 * Real.pi := by
  rw [ccwAngle_eq]
  dsimp only
  split_ifs with h
  · linarith [Complex.arg_le_pi ((inner ℝ v₁ v₂ : ℂ) + (det2 v₁ v₂ : ℂ) * Complex.I), Real.pi_pos]
  · linarith

/-- A pair `(v₁, v₂)` of vectors in `D` is a `D`-pair if `v₂` is counterclockwise from `v₁` and
no vector of `D` lies strictly counterclockwise between `v₁` and `v₂`
(Definition, `main.tex:727-731`). -/
def IsDPair (D : Set Plane) (v₁ v₂ : Plane) : Prop :=
  v₁ ∈ D ∧ v₂ ∈ D ∧ v₁ ≠ v₂ ∧ ∀ w ∈ D, ¬ (ccwAngle v₁ w < ccwAngle v₁ v₂)

/-- Characterization of `IsDPair`. -/
theorem isDPair_iff {D : Set Plane} {v₁ v₂ : Plane} :
    IsDPair D v₁ v₂ ↔
      v₁ ∈ D ∧ v₂ ∈ D ∧ v₁ ≠ v₂ ∧ ∀ w ∈ D, ¬ (ccwAngle v₁ w < ccwAngle v₁ v₂) := by rfl

/-- The positive span `pspan(u₁, u₂) = {a • u₁ + b • u₂ | a > 0, b > 0}`
(Definition, `main.tex:732-737`). -/
def pspan (u₁ u₂ : Plane) : Set Plane :=
  {x : Plane | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), x = a • u₁ + b • u₂}

/-- Membership in `pspan`. -/
theorem mem_pspan_iff {u₁ u₂ x : Plane} :
    x ∈ pspan u₁ u₂ ↔ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), x = a • u₁ + b • u₂ := by rfl

/-- The left quadrant `(v₁, v₂)_L = pspan(-v₁, v₂)` (`main.tex:737`). -/
def leftQuadrant (v₁ v₂ : Plane) : Set Plane := pspan (-v₁) v₂

/-- Characterization of `leftQuadrant`. -/
theorem leftQuadrant_eq (v₁ v₂ : Plane) : leftQuadrant v₁ v₂ = pspan (-v₁) v₂ := by rfl

/-- The right quadrant `(v₁, v₂)_R = pspan(v₁, -v₂)` (`main.tex:738`). -/
def rightQuadrant (v₁ v₂ : Plane) : Set Plane := pspan v₁ (-v₂)

/-- Characterization of `rightQuadrant`. -/
theorem rightQuadrant_eq (v₁ v₂ : Plane) : rightQuadrant v₁ v₂ = pspan v₁ (-v₂) := by rfl

/-- The open left half-plane `v_L = {x | det2 v x > 0}` defined by the line through `v`
(`main.tex:740-742`). -/
def leftHalfPlane (v : Plane) : Set Plane := {x : Plane | 0 < det2 v x}

/-- Membership in `leftHalfPlane`. -/
theorem mem_leftHalfPlane_iff {v x : Plane} : x ∈ leftHalfPlane v ↔ 0 < det2 v x := by rfl

/-- The open right half-plane `v_R = {x | det2 v x < 0}` defined by the line through `v`
(`main.tex:740-742`). -/
def rightHalfPlane (v : Plane) : Set Plane := {x : Plane | det2 v x < 0}

/-- Membership in `rightHalfPlane`. -/
theorem mem_rightHalfPlane_iff {v x : Plane} : x ∈ rightHalfPlane v ↔ det2 v x < 0 := by rfl

/-- The family `𝒬(D)` of open half-planes and quadrants induced by `D`
(Definition, `main.tex:743-748`). -/
def directionQuadrants (D : Set Plane) : Set (Set Plane) :=
  {Q | (∃ v ∈ D, Q = leftHalfPlane v ∨ Q = rightHalfPlane v) ∨
       (∃ v₁ v₂, IsDPair D v₁ v₂ ∧ (Q = rightQuadrant v₁ v₂ ∨ Q = leftQuadrant v₁ v₂))}

/-- Membership in `directionQuadrants`. -/
theorem mem_directionQuadrants_iff {D : Set Plane} {Q : Set Plane} :
    Q ∈ directionQuadrants D ↔
      (∃ v ∈ D, Q = leftHalfPlane v ∨ Q = rightHalfPlane v) ∨
      (∃ v₁ v₂, IsDPair D v₁ v₂ ∧ (Q = rightQuadrant v₁ v₂ ∨ Q = leftQuadrant v₁ v₂)) := by
  rfl

/-- The set `T(S)` of all translates `S + p` of `S ⊆ ℝ²` (Definition, `main.tex:752-755`). -/
def translates (S : Set Plane) : Set (Set Plane) :=
  {I | ∃ p : Plane, I = (fun x ↦ x + p) '' S}

/-- Membership in `translates`. -/
theorem mem_translates_iff {S I : Set Plane} :
    I ∈ translates S ↔ ∃ p : Plane, I = (fun x ↦ x + p) '' S := by rfl

/-- The set `𝒯(D) = ⋃_{Q ∈ 𝒬(D)} T(Q)` of all translates of quadrants and half-planes in `𝒬(D)`
(Definition, `main.tex:755-758`). -/
def directionTranslates (D : Set Plane) : Set (Set Plane) :=
  ⋃ Q ∈ directionQuadrants D, translates Q

/-- Membership in `directionTranslates`. -/
theorem mem_directionTranslates_iff {D I : Set Plane} :
    I ∈ directionTranslates D ↔ ∃ Q ∈ directionQuadrants D, I ∈ translates Q := by
  simp [directionTranslates]

/-- The generalized `D`-convex hull `D-𝒞ℋ(S)` obtained by removing from `ℝ²` all sets in
`𝒯(D)` disjoint from `S` (`main.tex:768-771`). -/
def dConvexHull (D : Set Plane) (S : Set Plane) : Set Plane :=
  (⋃ I ∈ {I ∈ directionTranslates D | I ∩ S = ∅}, I)ᶜ

/-- Membership in `dConvexHull D S`: every set in `𝒯(D)` containing `x` intersects `S`. -/
theorem mem_dConvexHull_iff {D S : Set Plane} {x : Plane} :
    x ∈ dConvexHull D S ↔ ∀ I ∈ directionTranslates D, x ∈ I → (I ∩ S).Nonempty := by
  simp only [dConvexHull, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists,
    Set.nonempty_iff_ne_empty]
  constructor
  · intro h I hI hx hempty
    exact h I ⟨hI, hempty⟩ hx
  · intro h I ⟨hI, hempty⟩ hx
    exact h I hI hx hempty

/-- The density `α(D) = sup_{(v₁, v₂) ∈ D_pairs} α(v₁, v₂)` of a set of directions `D`
(Definition, `main.tex:801-810`). -/
noncomputable def directionDensity (D : Set Plane) : ℝ :=
  sSup (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2))

/-- Formula for `directionDensity`. -/
theorem directionDensity_eq (D : Set Plane) :
    directionDensity D =
      sSup (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)) := by
  rfl

/-- A boundary point `v ∈ ∂C` is *flat* if locally in some ball `B(v, ε)`, `∂C` coincides with
an open line segment through `v`. -/
def IsFlatBoundaryPoint (C : Set Plane) (v : Plane) : Prop :=
  v ∈ frontier C ∧
    ∃ ε > (0 : ℝ), ∃ u : Plane, ‖u‖ = 1 ∧
      frontier C ∩ Metric.ball v ε = {p : Plane | ∃ t ∈ Set.Ioo (-ε) ε, p = v + t • u}

/-- Characterization of `IsFlatBoundaryPoint`. -/
theorem isFlatBoundaryPoint_iff {C : Set Plane} {v : Plane} :
    IsFlatBoundaryPoint C v ↔
      v ∈ frontier C ∧
        ∃ ε > (0 : ℝ), ∃ u : Plane, ‖u‖ = 1 ∧
          frontier C ∩ Metric.ball v ε = {p : Plane | ∃ t ∈ Set.Ioo (-ε) ε, p = v + t • u} := by
  rfl

/-- The geometric vertices (corners, endpoints, junctions, and isolated points) of a planar set
`C`: all boundary points that are not locally flat line segments. -/
def polygonalVertices (C : Set Plane) : Set Plane :=
  {v ∈ frontier C | ¬ IsFlatBoundaryPoint C v}

/-- Membership in `polygonalVertices`. -/
theorem mem_polygonalVertices_iff {C : Set Plane} {v : Plane} :
    v ∈ polygonalVertices C ↔ v ∈ frontier C ∧ ¬ IsFlatBoundaryPoint C v := by rfl

/-- A planar set `C` is a *polygonal set* if its boundary is a finite union of closed line
segments (including degenerate singleton segments for isolated points). -/
def IsPolygonalSet (C : Set Plane) : Prop :=
  ∃ segs : Finset (Plane × Plane), frontier C = ⋃ e ∈ segs, segment ℝ e.1 e.2

/-- Characterization of `IsPolygonalSet`. -/
theorem isPolygonalSet_iff {C : Set Plane} :
    IsPolygonalSet C ↔
      ∃ segs : Finset (Plane × Plane), frontier C = ⋃ e ∈ segs, segment ℝ e.1 e.2 := by rfl

/-- The expected area of `D-𝒞ℋ(N)` for `n` i.i.d. uniform points in `C ⊆ ℝ²`. -/
noncomputable def expectedDConvexHullArea (D C : Set Plane) (n : ℕ) : ℝ :=
  ∫ ω, volume.real (dConvexHull D (Set.range ω)) ∂(iidUniformMeasure C n)

/-- Integral representation of `expectedDConvexHullArea`. -/
theorem expectedDConvexHullArea_eq (D C : Set Plane) (n : ℕ) :
    expectedDConvexHullArea D C n =
      ∫ ω, volume.real (dConvexHull D (Set.range ω)) ∂(iidUniformMeasure C n) := by rfl

/-- The expected number of vertices of `D-𝒞ℋ(N)` for `n` i.i.d. uniform points in `C ⊆ ℝ²`. -/
noncomputable def expectedDConvexHullVertices (D C : Set Plane) (n : ℕ) : ℝ :=
  ∫ ω, ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ) ∂(iidUniformMeasure C n)

/-- Integral representation of `expectedDConvexHullVertices`. -/
theorem expectedDConvexHullVertices_eq (D C : Set Plane) (n : ℕ) :
    expectedDConvexHullVertices D C n =
      ∫ ω, ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)
        ∂(iidUniformMeasure C n) := by rfl

/-- A point `p ∈ B₁` is *safe* relative to `B_r` if the radial segment `[0, p]` lies in
`D-𝒞ℋ(B_r ∪ {p})` (Definition, `main.tex:1003-1009`). -/
def IsSafePoint (D : Set Plane) (r : ℝ) (p : Plane) : Prop :=
  p ∈ unitDisk ∧ segment ℝ (0 : Plane) p ⊆ dConvexHull D (disk r ∪ {p})

/-- Characterization of `IsSafePoint`. -/
theorem isSafePoint_iff {D : Set Plane} {r : ℝ} {p : Plane} :
    IsSafePoint D r p ↔ p ∈ unitDisk ∧ segment ℝ (0 : Plane) p ⊆ dConvexHull D (disk r ∪ {p}) := by
  rfl

/-- The unsafe area in `B₁` relative to `B_r`. -/
def unsafeSet (D : Set Plane) (r : ℝ) : Set Plane :=
  {p ∈ unitDisk | ¬ IsSafePoint D r p}

/-- Membership in `unsafeSet`. -/
theorem mem_unsafeSet_iff {D : Set Plane} {r : ℝ} {p : Plane} :
    p ∈ unsafeSet D r ↔ p ∈ unitDisk ∧ ¬ IsSafePoint D r p := by rfl

/-- A circular cap of the unit disk `B₁` determined by an outward unit normal `direction` and
height `height ∈ [0, 2]`. -/
@[ext] structure DiskCap where
  /-- Unit normal direction pointing to the apex of the cap. -/
  direction : Plane
  /-- Height of the cap measured inward from the boundary of `B₁`. -/
  height : ℝ
  /-- The normal direction has unit Euclidean norm. -/
  norm_direction : ‖direction‖ = 1
  /-- The cap height is nonnegative. -/
  height_nonneg : 0 ≤ height
  /-- The cap height is at most the diameter `2` of the unit disk. -/
  height_le_two : height ≤ 2

/-- The subset of the unit disk covered by a circular cap. -/
def DiskCap.toSet (c : DiskCap) : Set Plane :=
  {p ∈ unitDisk | 1 - c.height ≤ inner ℝ p c.direction}

/-- Membership in `DiskCap.toSet`. -/
theorem DiskCap.mem_toSet_iff {c : DiskCap} {p : Plane} :
    p ∈ c.toSet ↔ p ∈ unitDisk ∧ 1 - c.height ≤ inner ℝ p c.direction := by rfl

/-- The chord length of the base of a circular cap of the unit disk. -/
noncomputable def DiskCap.baseLength (c : DiskCap) : ℝ :=
  2 * Real.sqrt (c.height * (2 - c.height))

/-- Formula for `DiskCap.baseLength`. -/
theorem DiskCap.baseLength_eq (c : DiskCap) :
    c.baseLength = 2 * Real.sqrt (c.height * (2 - c.height)) := by rfl

/-! ### Higher-dimensional quadrant hull (Section 4) -/

/-- For a family `𝒬` of subsets of `ℝᵈ`, the `𝒬`-hull `𝒬-co(A) = ⋂ {Q ∈ 𝒬 | A ⊆ Q}`
(Definition, `main.tex:1368-1375`). -/
def qHull {d : ℕ} (𝒬 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂₀ {Q ∈ 𝒬 | A ⊆ Q}

/-- Membership in `qHull`. -/
theorem mem_qHull_iff {d : ℕ} {𝒬 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ qHull 𝒬 A ↔ ∀ Q ∈ 𝒬, A ⊆ Q → x ∈ Q := by
  simp [qHull]

/-- The open orthant `q_s = {x ∈ ℝᵈ | ∀ i, sign(x_i) = s_i}` for a sign vector
`s : Fin d → Bool` (`true` for `+1`, `false` for `-1`) (`main.tex:1377-1382`). -/
def openOrthant {d : ℕ} (s : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, if s i then 0 < x i else x i < 0}

/-- Membership in `openOrthant`. -/
theorem mem_openOrthant_iff {d : ℕ} {s : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openOrthant s ↔ ∀ i : Fin d, if s i then 0 < x i else x i < 0 := by rfl

/-- The translated open orthant `q_s(a) = q_s + a` (`main.tex:1383`). -/
def translatedOrthant {d : ℕ} (s : Fin d → Bool) (a : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, if s i then a i < x i else x i < a i}

/-- Membership in `translatedOrthant`. -/
theorem mem_translatedOrthant_iff {d : ℕ} {s : Fin d → Bool}
    {a x : EuclideanSpace ℝ (Fin d)} :
    x ∈ translatedOrthant s a ↔ ∀ i : Fin d, if s i then a i < x i else x i < a i := by rfl

/-- The family `𝒬_{sc} = {ℝᵈ \ q_s(a) | a ∈ ℝᵈ, s ∈ {-1, +1}ᵈ}` (`main.tex:1384-1385`). -/
def orthantComplements (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q | ∃ (a : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool), Q = (translatedOrthant s a)ᶜ}

/-- The quadrant hull `𝒬_{sc}-co(A)` of `A ⊆ ℝᵈ` (Definition, `main.tex:1386-1388`). -/
def quadrantHull {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  qHull (orthantComplements d) A

/-- Membership in `quadrantHull`: every translated open orthant containing `x` hits `A`. -/
theorem mem_quadrantHull_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ quadrantHull A ↔
      ∀ (a : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool),
        x ∈ translatedOrthant s a → (translatedOrthant s a ∩ A).Nonempty := by
  simp only [quadrantHull, mem_qHull_iff, orthantComplements, mem_ofPred_eq]
  constructor
  · intro h a s hxa
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : A ⊆ (translatedOrthant s a)ᶜ := by
      intro y hy hyq
      exact Set.eq_empty_iff_forall_notMem.mp hne y ⟨hyq, hy⟩
    exact h _ ⟨a, s, rfl⟩ hsub hxa
  · rintro h _ ⟨a, s, rfl⟩ hsub hxa
    obtain ⟨y, hyq, hyA⟩ := h a s hxa
    exact hsub hyA hyq

/-- A point `p ∈ ℝᵈ` is `𝒬_{sc}`-exposed relative to `S` if some open orthant `q_s(p)` is
disjoint from `S` (Definition, `main.tex:1391-1395`). -/
def IsQscExposedPoint {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ s : Fin d → Bool, translatedOrthant s p ∩ S = ∅

/-- Characterization of `IsQscExposedPoint`. -/
theorem isQscExposedPoint_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    IsQscExposedPoint S p ↔ ∃ s : Fin d → Bool, translatedOrthant s p ∩ S = ∅ := by rfl

/-- A set `C ⊆ ℝᵈ` is `𝒬_{sc}`-exposed relative to `S` if it contains a `𝒬_{sc}`-exposed point
(Definition, `main.tex:1395-1396`). -/
def IsQscExposedSet {d : ℕ} (S C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ p ∈ C, IsQscExposedPoint S p

/-- Characterization of `IsQscExposedSet`. -/
theorem isQscExposedSet_iff {d : ℕ} {S C : Set (EuclideanSpace ℝ (Fin d))} :
    IsQscExposedSet S C ↔ ∃ p ∈ C, IsQscExposedPoint S p := by rfl

/-- The number `n_{sc}(S)` of points of `S` on the boundary of `𝒬_{sc}-co(S)`
(Definition, `main.tex:1399-1402`). -/
noncomputable def quadrantBoundaryCount {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (S ∩ frontier (quadrantHull S)).ncard

/-- Formula for `quadrantBoundaryCount`. -/
theorem quadrantBoundaryCount_eq {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    quadrantBoundaryCount S = (S ∩ frontier (quadrantHull S)).ncard := by rfl

/-- An axis-parallel unit hypercube `∏ i, [a i, a i + 1]` in `ℝᵈ` with lower corner `a`. -/
def unitHypercube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (a i) (a i + 1)}

/-- Membership in `unitHypercube`. -/
theorem mem_unitHypercube_iff {d : ℕ} {a x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHypercube a ↔ ∀ i : Fin d, x i ∈ Set.Icc (a i) (a i + 1) := by rfl

/-- The expected number of points of `S` on the boundary of `𝒬_{sc}-co(S)` for `n` i.i.d. uniform
points in `C ⊆ ℝᵈ`. -/
noncomputable def expectedQuadrantBoundaryCount {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  ∫ ω, (quadrantBoundaryCount (Set.range ω) : ℝ) ∂(iidUniformMeasure C n)

/-- Integral representation of `expectedQuadrantBoundaryCount`. -/
theorem expectedQuadrantBoundaryCount_eq {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    expectedQuadrantBoundaryCount C n =
      ∫ ω, (quadrantBoundaryCount (Set.range ω) : ℝ) ∂(iidUniformMeasure C n) := by rfl

/-- A point `p ∈ S` is a *maximum* (Pareto-maximal point) of `S ⊆ ℝᵈ` if no other point `p' ∈ S`
dominates `p` coordinatewise (`main.tex:1512-1514`). -/
def IsMaximum {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  p ∈ S ∧ ∀ p' ∈ S, p' ≠ p → ¬ (∀ i : Fin d, p i ≤ p' i)

/-- Characterization of `IsMaximum`. -/
theorem isMaximum_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    IsMaximum S p ↔ p ∈ S ∧ ∀ p' ∈ S, p' ≠ p → ¬ (∀ i : Fin d, p i ≤ p' i) := by rfl

/-- The set of maxima of `S ⊆ ℝᵈ`. -/
def maximaSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | IsMaximum S p}

/-- Membership in `maximaSet`. -/
theorem mem_maximaSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ maximaSet S ↔ IsMaximum S p := by rfl

/-- The expected number of maxima of `n` i.i.d. uniform points in `C ⊆ ℝᵈ`. -/
noncomputable def expectedMaximaCount {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  ∫ ω, ((maximaSet (Set.range ω)).ncard : ℝ) ∂(iidUniformMeasure C n)

/-- Integral representation of `expectedMaximaCount`. -/
theorem expectedMaximaCount_eq {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    expectedMaximaCount C n =
      ∫ ω, ((maximaSet (Set.range ω)).ncard : ℝ) ∂(iidUniformMeasure C n) := by rfl

end Papers.arxiv_1111_5340
