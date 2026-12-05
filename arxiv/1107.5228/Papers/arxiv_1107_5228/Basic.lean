module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Dennunzio, Enrico Formenti, Julien
   Provillard, "Non-Uniform Cellular Automata: classes, dynamics, and decidability",
   arXiv:1107.5228 (v1), https://arxiv.org/abs/1107.5228. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Non-Uniform Cellular Automata: Cantor Space, Cylinders, and Subclasses

This module formalizes Section 2 and the foundational definitions of Section 3 of
*Non-Uniform Cellular Automata: classes, dynamics, and decidability* (`arXiv:1107.5228v1`) by
Alberto Dennunzio, Enrico Formenti, and Julien Provillard under standard Lean axioms.

## Main declarations

* **Cantor metric on `ℤ → A`**: `cantorFirstDiff`, `cantorDist`, `cantorMetricSpace`, and
  `cantorMetricSpace_dist`, equipping `ℤ → A` over a discrete alphabet `A` with the standard
  ultrametric inducing the product topology.
* **Cylinders and `a`-finite configurations**: `cylinder` (with clopenness and nonemptiness) and
  `IsAFinite`.
* **Local rules, cellular automata, and non-uniform cellular automata**: `LocalRule`,
  `caGlobalRule`, `uniformContinuous_caGlobalRule`, `wordRule`, `NonUniformCA`,
  `NonUniformCA.globalRule`, continuity of every non-uniform CA global rule, and the
  characterization `continuous_iff_exists_nonUniformCA` over finite discrete alphabets.
* **Subclass predicates**: `intModFin`, `intModFin_val`, `intModFin_mul_add`, structural
  predicates `IsCAWith`, `IsCA`, `IsDNUCAWith`, `IsDNUCA`, `IsPNUCAWith`, `IsPNUCA`,
  `IsRNUCAWith`, `IsRNUCA`, and global-map predicates `InCA`, `InDNUCA`, `InPNUCA`, `InRNUCA`,
  `InNUCA`.

## Source correspondence

Corresponds to Section 2 and Section 3 (lines 229–478) of
`latajou.tex` (`arXiv:1107.5228v1`):

* Cantor metric, cylinders, `a`-finite configurations, CA global rule, uniform continuity, and
  word extension: `cantorFirstDiff`, `cantorDist`, `cantorMetricSpace`, `cylinder`, `IsAFinite`,
  `LocalRule`, `caGlobalRule`, `uniformContinuous_caGlobalRule`, `wordRule`.
* Non-uniform cellular automata and continuity characterization: `NonUniformCA`,
  `NonUniformCA.globalRule`, `NonUniformCA.continuous_globalRule`,
  `continuous_iff_exists_nonUniformCA`.
* Subclasses `CA`, `dν-CA`, `pν-CA`, `rν-CA`: `IsCA`, `IsDNUCA`, `IsPNUCA`, `IsRNUCA`, `InCA`,
  `InDNUCA`, `InPNUCA`, `InRNUCA`, `InNUCA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### Cantor metric on `ℤ → A` -/

section CantorMetric

/-- Least nonnegative index `n : ℕ` at which `x n ≠ y n` or `x (-n) ≠ y (-n)`, or `0` if
`x = y`. -/
noncomputable def cantorFirstDiff {A : Type*} (x y : ℤ → A) : ℕ :=
  @dite _ (∃ n : ℕ, x n ≠ y n ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ))) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 0)

/-- Definitional expansion of `cantorFirstDiff`. -/
theorem cantorFirstDiff_def {A : Type*} (x y : ℤ → A) :
    cantorFirstDiff x y =
      @dite _ (∃ n : ℕ, x n ≠ y n ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ))) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) := rfl

private lemma exists_nat_ne_of_ne {A : Type*} {x y : ℤ → A} (h : x ≠ y) :
    ∃ n : ℕ, x n ≠ y n ∨ x (-(n : ℤ)) ≠ y (-(n : ℤ)) := by
  by_contra! hall
  apply h
  funext i
  rcases Int.natAbs_eq i with hi | hi <;> rw [hi]
  · exact (hall i.natAbs).1
  · exact (hall i.natAbs).2

/-- At index `n = cantorFirstDiff x y`, distinct configurations `x ≠ y` disagree at `n` or `-n`. -/
theorem apply_cantorFirstDiff_ne {A : Type*} {x y : ℤ → A} (h : x ≠ y) :
    x (cantorFirstDiff x y) ≠ y (cantorFirstDiff x y) ∨
      x (-(cantorFirstDiff x y : ℤ)) ≠ y (-(cantorFirstDiff x y : ℤ)) := by
  have hex := exists_nat_ne_of_ne h
  have hdef : cantorFirstDiff x y = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex :=
    dite_eq_left hex
  rw [hdef]
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex

/-- Two configurations `x, y : ℤ → A` agree at every site `i : ℤ` with
`|i| < cantorFirstDiff x y`. -/
theorem apply_eq_of_abs_lt_cantorFirstDiff {A : Type*} {x y : ℤ → A} {i : ℤ}
    (hi : |i| < cantorFirstDiff x y) : x i = y i := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hex := exists_nat_ne_of_ne hxy
    have hdef : cantorFirstDiff x y = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex :=
      dite_eq_left hex
    rw [hdef] at hi
    rw [abs_lt] at hi
    have hlt : i.natAbs < @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by omega
    have hmin := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex _ hlt
    push Not at hmin
    rcases Int.natAbs_eq i with heq | heq <;> rw [heq]
    · exact hmin.1
    · exact hmin.2

private lemma cantorFirstDiff_le_comm {A : Type*} (x y : ℤ → A) :
    cantorFirstDiff x y ≤ cantorFirstDiff y x := by
  by_cases hxy : x = y
  · subst hxy; exact le_rfl
  · by_contra! hlt
    have h1 : |((cantorFirstDiff y x : ℕ) : ℤ)| < cantorFirstDiff x y := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_lt.mpr hlt
    have h2 : |(-(cantorFirstDiff y x : ℤ))| < cantorFirstDiff x y := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact Int.ofNat_lt.mpr hlt
    rcases apply_cantorFirstDiff_ne (Ne.symm hxy) with hne | hne
    · exact hne (apply_eq_of_abs_lt_cantorFirstDiff h1).symm
    · exact hne (apply_eq_of_abs_lt_cantorFirstDiff h2).symm

/-- Symmetry of `cantorFirstDiff`. -/
theorem cantorFirstDiff_comm {A : Type*} (x y : ℤ → A) :
    cantorFirstDiff x y = cantorFirstDiff y x :=
  le_antisymm (cantorFirstDiff_le_comm x y) (cantorFirstDiff_le_comm y x)

/-- Ultrametric index inequality for `cantorFirstDiff`. -/
theorem min_cantorFirstDiff_le {A : Type*} (x y z : ℤ → A) (h : x ≠ z) :
    min (cantorFirstDiff x y) (cantorFirstDiff y z) ≤ cantorFirstDiff x z := by
  by_contra! hlt
  rw [lt_min_iff] at hlt
  have h1 : |((cantorFirstDiff x z : ℕ) : ℤ)| < cantorFirstDiff x y := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_lt.mpr hlt.1
  have h2 : |((cantorFirstDiff x z : ℕ) : ℤ)| < cantorFirstDiff y z := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_lt.mpr hlt.2
  have h3 : |(-(cantorFirstDiff x z : ℤ))| < cantorFirstDiff x y := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_lt.mpr hlt.1
  have h4 : |(-(cantorFirstDiff x z : ℤ))| < cantorFirstDiff y z := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_lt.mpr hlt.2
  rcases apply_cantorFirstDiff_ne h with hne | hne
  · exact hne ((apply_eq_of_abs_lt_cantorFirstDiff h1).trans
      (apply_eq_of_abs_lt_cantorFirstDiff h2))
  · exact hne ((apply_eq_of_abs_lt_cantorFirstDiff h3).trans
      (apply_eq_of_abs_lt_cantorFirstDiff h4))

/-- Standard Cantor ultrametric distance on `ℤ → A`: `0` if `x = y`, and `(1 / 2) ^ n` where
`n = cantorFirstDiff x y` otherwise. -/
noncomputable def cantorDist {A : Type*} (x y : ℤ → A) : ℝ :=
  have := Classical.propDecidable
  if x = y then 0 else (1 / 2 : ℝ) ^ cantorFirstDiff x y

/-- Definitional expansion of `cantorDist`. -/
theorem cantorDist_def {A : Type*} (x y : ℤ → A) :
    cantorDist x y =
      have := Classical.propDecidable
      if x = y then 0 else (1 / 2 : ℝ) ^ cantorFirstDiff x y := rfl

/-- Self-distance vanishes under `cantorDist`. -/
@[simp]
theorem cantorDist_self {A : Type*} (x : ℤ → A) : cantorDist x x = 0 := by
  classical
  simp [cantorDist_def]

private lemma cantorDist_of_ne {A : Type*} {x y : ℤ → A} (h : x ≠ y) :
    cantorDist x y = (1 / 2 : ℝ) ^ cantorFirstDiff x y := by
  classical
  simp [cantorDist_def, h]

private lemma cantorDist_nonneg {A : Type*} (x y : ℤ → A) : 0 ≤ cantorDist x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [cantorDist_of_ne h]
    positivity

/-- Symmetry of `cantorDist`. -/
theorem cantorDist_comm {A : Type*} (x y : ℤ → A) : cantorDist x y = cantorDist y x := by
  classical
  simp [cantorDist_def, @eq_comm _ x y, cantorFirstDiff_comm]

/-- Triangle inequality for `cantorDist`. -/
theorem cantorDist_triangle {A : Type*} (x y z : ℤ → A) :
    cantorDist x z ≤ cantorDist x y + cantorDist y z := by
  have hna : cantorDist x z ≤ max (cantorDist x y) (cantorDist y z) := by
    rcases eq_or_ne x z with rfl | hxz
    · simp [cantorDist_nonneg]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rcases eq_or_ne y z with rfl | hyz
    · simp
    rw [cantorDist_of_ne hxz, cantorDist_of_ne hxy, cantorDist_of_ne hyz, le_max_iff]
    rcases min_le_iff.mp (min_cantorFirstDiff_le x y z hxz) with h | h
    · exact Or.inl (pow_le_pow_of_le_one (by positivity) (by norm_num) h)
    · exact Or.inr (pow_le_pow_of_le_one (by positivity) (by norm_num) h)
  exact hna.trans (max_le_add_of_nonneg (cantorDist_nonneg _ _) (cantorDist_nonneg _ _))

/-- Zero `cantorDist` implies equality of configurations. -/
theorem eq_of_cantorDist_eq_zero {A : Type*} {x y : ℤ → A} (h : cantorDist x y = 0) :
    x = y := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · rw [cantorDist_of_ne hne] at h
    exact absurd h (by positivity)

/-- Characterization of `cantorDist x y < (1 / 2) ^ n` via agreement on `[-n, n]`. -/
theorem cantorDist_lt_pow_half_iff {A : Type*} {x y : ℤ → A} {n : ℕ} :
    cantorDist x y < (1 / 2 : ℝ) ^ n ↔ ∀ i : ℤ, |i| ≤ n → x i = y i := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [cantorDist_of_ne hne]
    have hpow : (1 / 2 : ℝ) ^ cantorFirstDiff x y < (1 / 2 : ℝ) ^ n ↔
        n < cantorFirstDiff x y := by
      simp only [one_div, inv_pow]
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_iff_right₀ one_lt_two
    rw [hpow]
    refine ⟨fun hn i hi ↦ apply_eq_of_abs_lt_cantorFirstDiff ?_, fun hall ↦ ?_⟩
    · rw [abs_le] at hi
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · by_contra! hle
      have hpos : |((cantorFirstDiff x y : ℕ) : ℤ)| ≤ (n : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr hle
      have hneg : |(-(cantorFirstDiff x y : ℤ))| ≤ (n : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact Int.ofNat_le.mpr hle
      rcases apply_cantorFirstDiff_ne hne with h | h
      · exact h (hall _ hpos)
      · exact h (hall _ hneg)

/-- Lower bound `(1 / 2) ^ i.natAbs ≤ cantorDist x y` whenever `x i ≠ y i`. -/
theorem pow_half_natAbs_le_cantorDist {A : Type*} {x y : ℤ → A} {i : ℤ} (h : x i ≠ y i) :
    (1 / 2 : ℝ) ^ i.natAbs ≤ cantorDist x y := by
  have hne : x ≠ y := fun heq ↦ h (congrFun heq i)
  rw [cantorDist_of_ne hne]
  refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
  by_contra! hlt
  have habs : |i| < (cantorFirstDiff x y : ℤ) := by
    rw [abs_lt]
    rcases Int.natAbs_eq i with hi | hi <;> omega
  exact h (apply_eq_of_abs_lt_cantorFirstDiff habs)

/-- Characterization of product-topology open subsets of `ℤ → A` in terms of `cantorDist`. -/
theorem isOpen_iff_cantorDist {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (s : Set (ℤ → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, cantorDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨U, u, hu, hUs⟩ := isOpen_pi_iff.mp hs x hx
    refine ⟨(1 / 2 : ℝ) ^ (U.sup Int.natAbs), by positivity, fun y hy ↦ hUs fun i hi ↦ ?_⟩
    have hsup : i.natAbs ≤ U.sup Int.natAbs := Finset.le_sup hi
    have hle : |i| ≤ ((U.sup Int.natAbs : ℕ) : ℤ) := by
      rw [abs_le]
      rcases Int.natAbs_eq i with heq | heq <;> omega
    rw [← cantorDist_lt_pow_half_iff.mp hy i hle]
    exact (hu i hi).2
  · intro h
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hy⟩ := h x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    refine ⟨(Finset.Icc (-(n : ℤ)) (n : ℤ) : Set ℤ).pi fun i ↦ {x i}, fun y hyt ↦ hy y ?_,
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _, fun _ _ ↦ rfl⟩
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hn
    exact (hyt i (Finset.mem_Icc.mpr (abs_le.mp hi))).symm

/-- Metric space structure on `ℤ → A` induced by `cantorDist` over a discrete alphabet `A`,
whose underlying topology is definitionally `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def cantorMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ → A) :=
  MetricSpace.ofDistTopology cantorDist cantorDist_self cantorDist_comm cantorDist_triangle
    isOpen_iff_cantorDist (fun _ _ ↦ eq_of_cantorDist_eq_zero)

/-- Distance in `cantorMetricSpace A` agrees definitionally with `cantorDist`. -/
theorem cantorMetricSpace_dist {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (x y : ℤ → A) :
    let _ := cantorMetricSpace A
    dist x y = cantorDist x y := rfl

end CantorMetric

/-! ### Cylinders and `a`-finite configurations -/

section CylindersAndFiniteConfigs

/-- Cylinder set `[u]_i` of configurations `x : ℤ → A` whose block `x_{[i, i + k)}` equals
`u : Fin k → A`. -/
def cylinder {A : Type*} {k : ℕ} (u : Fin k → A) (i : ℤ) : Set (ℤ → A) :=
  { x | ∀ j : Fin k, x (i + j.1) = u j }

/-- Definitional expansion of `cylinder`. -/
theorem cylinder_def {A : Type*} {k : ℕ} (u : Fin k → A) (i : ℤ) :
    cylinder u i = { x | ∀ j : Fin k, x (i + j.1) = u j } := rfl

/-- Membership characterization for `cylinder u i`. -/
@[simp, grind =]
theorem mem_cylinder_iff {A : Type*} {k : ℕ} {u : Fin k → A} {i : ℤ} {x : ℤ → A} :
    x ∈ cylinder u i ↔ ∀ j : Fin k, x (i + j.1) = u j := Iff.rfl

private lemma cylinder_eq_iInter {A : Type*} {k : ℕ} (u : Fin k → A) (i : ℤ) :
    cylinder u i = ⋂ j : Fin k, (fun x : ℤ → A ↦ x (i + j.1)) ⁻¹' {u j} := by
  ext x
  simp

/-- Every cylinder `cylinder u i` is open in the product topology over a discrete alphabet. -/
theorem isOpen_cylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {k : ℕ} (u : Fin k → A) (i : ℤ) : IsOpen (cylinder u i) := by
  rw [cylinder_eq_iInter]
  exact isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply _)

/-- Every cylinder `cylinder u i` is closed in the product topology over a discrete alphabet. -/
theorem isClosed_cylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {k : ℕ} (u : Fin k → A) (i : ℤ) : IsClosed (cylinder u i) := by
  rw [cylinder_eq_iInter]
  exact isClosed_iInter fun j ↦ (isClosed_discrete _).preimage (continuous_apply _)

/-- Every cylinder `cylinder u i` is nonempty whenever the alphabet `A` is nonempty. -/
theorem nonempty_cylinder {A : Type*} [Nonempty A] {k : ℕ} (u : Fin k → A) (i : ℤ) :
    (cylinder u i).Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨fun m ↦ if h : 0 ≤ m - i ∧ m - i < k then u ⟨(m - i).natAbs, by omega⟩ else a,
    fun j ↦ ?_⟩
  have hj : 0 ≤ (i + (j.1 : ℤ)) - i ∧ (i + (j.1 : ℤ)) - i < k := by omega
  simp only [hj]
  exact congrArg u (Fin.ext (by dsimp only; omega))

/-- A configuration `x : ℤ → A` is `a`-finite if `x i = a` outside some finite symmetric interval
`[-k, k]`. -/
def IsAFinite {A : Type*} (a : A) (x : ℤ → A) : Prop :=
  ∃ k : ℕ, ∀ i : ℤ, (k : ℤ) < |i| → x i = a

/-- Definitional expansion of `IsAFinite`. -/
theorem isAFinite_def {A : Type*} (a : A) (x : ℤ → A) :
    IsAFinite a x = ∃ k : ℕ, ∀ i : ℤ, (k : ℤ) < |i| → x i = a := rfl

/-- Characterization of `IsAFinite a x`. -/
@[simp, grind =]
theorem isAFinite_iff {A : Type*} {a : A} {x : ℤ → A} :
    IsAFinite a x ↔ ∃ k : ℕ, ∀ i : ℤ, (k : ℤ) < |i| → x i = a := Iff.rfl

end CylindersAndFiniteConfigs

/-! ### Local rules, classical CA, word extension, and Non-Uniform CA -/

section LocalRulesAndNUCA

/-- A one-dimensional cellular automaton local rule of radius `r` on alphabet `A`. -/
@[ext]
structure LocalRule (A : Type*) where
  /-- Neighborhood radius of the local rule. -/
  radius : ℕ
  /-- Local transition function on windows of length `2 * radius + 1`. -/
  rule : (Fin (2 * radius + 1) → A) → A

/-- Global transition map `(ℤ → A) → (ℤ → A)` induced by `f : LocalRule A`. -/
def caGlobalRule {A : Type*} (f : LocalRule A) : (ℤ → A) → (ℤ → A) :=
  Dynamics.twoSidedCA f.radius f.rule

/-- Definitional expansion of `caGlobalRule`. -/
theorem caGlobalRule_def {A : Type*} (f : LocalRule A) :
    caGlobalRule f = Dynamics.twoSidedCA f.radius f.rule := rfl

/-- Pointwise evaluation of `caGlobalRule f x` at site `i : ℤ`. -/
@[simp, grind =]
theorem caGlobalRule_apply {A : Type*} (f : LocalRule A) (x : ℤ → A) (i : ℤ) :
    caGlobalRule f x i = f.rule (Dynamics.twoSidedWindow f.radius x i) := rfl

/-- Over a discrete alphabet `A`, `caGlobalRule f` is continuous. -/
@[fun_prop]
theorem continuous_caGlobalRule {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : LocalRule A) : Continuous (caGlobalRule f) :=
  Dynamics.continuous_twoSidedCA f.radius f.rule

/-- Over a discrete alphabet `A`, `caGlobalRule f` is uniformly continuous with respect to
`cantorMetricSpace A`. -/
theorem uniformContinuous_caGlobalRule {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : LocalRule A) :
    let _ := cantorMetricSpace A
    UniformContinuous (caGlobalRule f) := by
  let _ := cantorMetricSpace A
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨(1 / 2 : ℝ) ^ (n + f.radius), by positivity, fun {x y} hxy ↦ ?_⟩
  rw [cantorMetricSpace_dist] at hxy ⊢
  have hagree := cantorDist_lt_pow_half_iff.mp hxy
  refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hn
  refine Dynamics.twoSidedCA_apply_congr f.radius f.rule fun j hj ↦ hagree j ?_
  rw [Finset.mem_Icc] at hj
  rw [abs_le] at hi ⊢
  omega

/-- `caGlobalRule f` commutes with the two-sided shift `Dynamics.twoSidedShift A`. -/
theorem caGlobalRule_twoSidedShift {A : Type*} [TopologicalSpace A]
    (f : LocalRule A) (x : ℤ → A) :
    caGlobalRule f (Dynamics.twoSidedShift A x) = Dynamics.twoSidedShift A (caGlobalRule f x) :=
  Dynamics.twoSidedCA_twoSidedShift f.radius f.rule x

/-- Extension of a radius-`r` local rule `f` to finite words `w : List A`, returning `[]` when
`w.length ≤ 2 * r` and sliding `f` over subwords of length `2 * r + 1` otherwise. -/
def wordRule {A : Type*} (r : ℕ) (f : (Fin (2 * r + 1) → A) → A) (w : List A) : List A :=
  if h : w.length ≤ 2 * r then []
  else List.ofFn fun i : Fin (w.length - 2 * r) ↦
    f fun k : Fin (2 * r + 1) ↦ w[i.1 + k.1]'(by omega)

/-- Definitional expansion of `wordRule`. -/
theorem wordRule_def {A : Type*} (r : ℕ) (f : (Fin (2 * r + 1) → A) → A) (w : List A) :
    wordRule r f w =
      if h : w.length ≤ 2 * r then []
      else List.ofFn fun i : Fin (w.length - 2 * r) ↦
        f fun k : Fin (2 * r + 1) ↦ w[i.1 + k.1]'(by omega) := rfl

/-- Length of `wordRule r f w`. -/
@[simp]
theorem wordRule_length {A : Type*} (r : ℕ) (f : (Fin (2 * r + 1) → A) → A) (w : List A) :
    (wordRule r f w).length = w.length - 2 * r := by
  by_cases h : w.length ≤ 2 * r
  · rw [wordRule_def, dite_eq_left h, List.length_nil]
    omega
  · rw [wordRule_def, dite_eq_right h, List.length_ofFn]

/-- Elementwise evaluation of `wordRule r f w` at a valid index `i`. -/
theorem wordRule_getElem {A : Type*} (r : ℕ) (f : (Fin (2 * r + 1) → A) → A) (w : List A)
    (i : ℕ) (hi : i < (wordRule r f w).length) :
    (wordRule r f w)[i] =
      f fun k : Fin (2 * r + 1) ↦ w[i + k.1]'(by rw [wordRule_length] at hi; omega) := by
  by_cases h : w.length ≤ 2 * r
  · rw [wordRule_length] at hi
    omega
  · simp only [wordRule_def, dite_eq_right h, List.getElem_ofFn]

/-- A one-dimensional Non-Uniform Cellular Automaton (`ν`-CA) on alphabet `A`, assigning a local
rule `localRule i` to each site `i : ℤ`. -/
@[ext]
structure NonUniformCA (A : Type*) where
  /-- Local rule applied at each integer site `i : ℤ`. -/
  localRule : ℤ → LocalRule A

/-- Global transition map `H(x)_i = h_i(x_{i - r_i}, ..., x_{i + r_i})` of a `NonUniformCA A`. -/
def NonUniformCA.globalRule {A : Type*} (H : NonUniformCA A) (x : ℤ → A) (i : ℤ) : A :=
  Dynamics.twoSidedCA (H.localRule i).radius (H.localRule i).rule x i

/-- Definitional expansion of `NonUniformCA.globalRule`. -/
theorem NonUniformCA.globalRule_def {A : Type*} (H : NonUniformCA A) (x : ℤ → A) :
    H.globalRule x =
      fun i ↦ Dynamics.twoSidedCA (H.localRule i).radius (H.localRule i).rule x i := rfl

/-- Pointwise evaluation of `H.globalRule x` at site `i : ℤ`. -/
@[simp, grind =]
theorem NonUniformCA.globalRule_apply {A : Type*} (H : NonUniformCA A) (x : ℤ → A) (i : ℤ) :
    H.globalRule x i =
      (H.localRule i).rule (Dynamics.twoSidedWindow (H.localRule i).radius x i) := rfl

/-- Pointwise congruence for `H.globalRule` when `x₁` and `x₂` agree on the neighborhood
`[i - r_i, i + r_i]`. -/
theorem NonUniformCA.globalRule_apply_congr {A : Type*} (H : NonUniformCA A)
    {x₁ x₂ : ℤ → A} {i : ℤ}
    (h : ∀ j ∈ Finset.Icc (i - ((H.localRule i).radius : ℤ))
      (i + ((H.localRule i).radius : ℤ)), x₁ j = x₂ j) :
    H.globalRule x₁ i = H.globalRule x₂ i :=
  Dynamics.twoSidedCA_apply_congr (H.localRule i).radius (H.localRule i).rule h

/-- Over a discrete alphabet `A`, the global rule `H.globalRule` of any `NonUniformCA A` is
continuous. -/
@[fun_prop]
theorem NonUniformCA.continuous_globalRule {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (H : NonUniformCA A) : Continuous H.globalRule :=
  continuous_pi fun i ↦
    (continuous_of_discreteTopology.comp
      (Dynamics.continuous_twoSidedWindow (H.localRule i).radius i)).congr
      fun _ ↦ rfl

/-- Over a finite discrete alphabet `A`, a map `G : (ℤ → A) → (ℤ → A)` is continuous if and only
if it is the global rule of some `NonUniformCA A`. -/
theorem continuous_iff_exists_nonUniformCA {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (G : (ℤ → A) → (ℤ → A)) :
    Continuous G ↔ ∃ H : NonUniformCA A, H.globalRule = G := by
  classical
  refine ⟨fun hG ↦ ?_, ?_⟩
  · have hloc : ∀ i : ℤ, ∃ f : LocalRule A,
        ∀ x : ℤ → A, Dynamics.twoSidedCA f.radius f.rule x i = G x i := by
      intro i
      have hcoord : Continuous fun x : ℤ → A ↦ G x i := (continuous_apply i).comp hG
      have hpi : ∀ x : ℤ → A, ∃ Fx : Finset ℤ,
          ∀ y : ℤ → A, (∀ j ∈ Fx, y j = x j) → G y i = G x i := by
        intro x
        obtain ⟨Fx, ux, hux, hsub⟩ := isOpen_pi_iff.mp
          ((isOpen_discrete {G x i}).preimage hcoord) x rfl
        exact ⟨Fx, fun y hy ↦ hsub fun j hj ↦ (hy j hj).symm ▸ (hux j hj).2⟩
      choose Fx hFx using hpi
      let U : (ℤ → A) → Set (ℤ → A) := fun x ↦ { y | ∀ j ∈ Fx x, y j = x j }
      have hU_open : ∀ x : ℤ → A, IsOpen (U x) := fun x ↦ by
        have heq : U x = (Fx x : Set ℤ).pi fun j ↦ {x j} := by
          ext y
          simp [U]
        rw [heq]
        exact isOpen_set_pi (Fx x).finite_toSet fun _ _ ↦ isOpen_discrete _
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
        fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩
      let F : Finset ℤ := t.biUnion Fx
      let r : ℕ := F.sup fun j ↦ (j - i).natAbs
      have hcongr : ∀ y₁ y₂ : ℤ → A,
          (∀ j ∈ Finset.Icc (i - (r : ℤ)) (i + (r : ℤ)), y₁ j = y₂ j) → G y₁ i = G y₂ i := by
        intro y₁ y₂ hy
        obtain ⟨x, hxt, hy₁⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y₁))
        have hy₂ : y₂ ∈ U x := fun j hj ↦ by
          have hjF : j ∈ F := Finset.subset_biUnion_of_mem Fx hxt hj
          have hsup : (j - i).natAbs ≤ r :=
            Finset.le_sup (f := fun m ↦ (m - i).natAbs) hjF
          have hj_mem : j ∈ Finset.Icc (i - (r : ℤ)) (i + (r : ℤ)) := by
            rw [Finset.mem_Icc]
            rcases Int.natAbs_eq (j - i) with heq | heq <;> omega
          exact (hy j hj_mem).symm.trans (hy₁ j hj)
        exact (hFx x y₁ hy₁).trans (hFx x y₂ hy₂).symm
      refine ⟨⟨r, fun w ↦ G (fun j : ℤ ↦
        if h : 0 ≤ j - (i - (r : ℤ)) ∧ j - (i - (r : ℤ)) < 2 * (r : ℤ) + 1 then
          w ⟨(j - (i - (r : ℤ))).natAbs, by omega⟩
        else w ⟨0, by omega⟩) i⟩, fun x ↦ ?_⟩
      simp only [Dynamics.twoSidedCA_apply]
      refine hcongr _ x fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hrange : 0 ≤ j - (i - (r : ℤ)) ∧ j - (i - (r : ℤ)) < 2 * (r : ℤ) + 1 := by omega
      simp only [hrange, Dynamics.twoSidedWindow_apply]
      have hnat : (((j - (i - (r : ℤ))).natAbs : ℕ) : ℤ) = j - (i - (r : ℤ)) :=
        Int.natAbs_of_nonneg hrange.1
      exact congrArg x (by omega)
    choose rules hrules using hloc
    exact ⟨⟨rules⟩, funext fun x ↦ funext fun i ↦ hrules i x⟩
  · rintro ⟨H, rfl⟩
    exact H.continuous_globalRule

end LocalRulesAndNUCA

/-! ### Subclasses (`CA`, `dν-CA`, `pν-CA`, `rν-CA`) -/

section Subclasses

/-- Canonical remainder `i mod p` as an element of `Fin p` for `0 < p`. -/
def intModFin (i : ℤ) (p : ℕ) (hp : 0 < p) : Fin p :=
  ⟨(i % (p : ℤ)).natAbs,
    Int.ofNat_lt.mp ((Int.natAbs_of_nonneg
      (Int.emod_nonneg i (Nat.cast_pos.mpr hp).ne')).symm ▸
        Int.emod_lt_of_pos i (Nat.cast_pos.mpr hp))⟩

/-- Underlying natural value of `intModFin i p hp`. -/
@[simp]
theorem intModFin_val (i : ℤ) (p : ℕ) (hp : 0 < p) :
    (intModFin i p hp).1 = (i % (p : ℤ)).natAbs := rfl

/-- Invariance of `intModFin` under shifts by multiples of a multiple `m` of `p`. -/
theorem intModFin_mul_add {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) (q : ℤ) (j : ℤ) :
    intModFin (q * (m : ℤ) + j) p hp = intModFin j p hp := by
  obtain ⟨c, rfl⟩ := hpm
  ext
  simp only [intModFin_val, Nat.cast_mul]
  have hmod : (q * ((p : ℤ) * (c : ℤ)) + j) % (p : ℤ) = j % (p : ℤ) := by
    have heq : q * ((p : ℤ) * (c : ℤ)) + j = j + (p : ℤ) * (q * (c : ℤ)) := by ring
    rw [heq, Int.add_mul_emod_self_left]
  rw [hmod]

/-- `H : NonUniformCA A` is a cellular automaton with local rule `f : LocalRule A`. -/
def IsCAWith {A : Type*} (H : NonUniformCA A) (f : LocalRule A) : Prop :=
  ∀ i : ℤ, H.localRule i = f

/-- Definitional expansion of `IsCAWith`. -/
theorem isCAWith_def {A : Type*} (H : NonUniformCA A) (f : LocalRule A) :
    IsCAWith H f = ∀ i : ℤ, H.localRule i = f := rfl

/-- Characterization of `IsCAWith H f`. -/
@[simp, grind =]
theorem isCAWith_iff {A : Type*} {H : NonUniformCA A} {f : LocalRule A} :
    IsCAWith H f ↔ ∀ i : ℤ, H.localRule i = f := Iff.rfl

/-- `H : NonUniformCA A` is a cellular automaton (`CA`). -/
def IsCA {A : Type*} (H : NonUniformCA A) : Prop :=
  ∃ f : LocalRule A, IsCAWith H f

/-- Definitional expansion of `IsCA`. -/
theorem isCA_def {A : Type*} (H : NonUniformCA A) :
    IsCA H = ∃ f : LocalRule A, IsCAWith H f := rfl

/-- Characterization of `IsCA H`. -/
@[simp, grind =]
theorem isCA_iff {A : Type*} {H : NonUniformCA A} :
    IsCA H ↔ ∃ f : LocalRule A, IsCAWith H f := Iff.rfl

/-- `H : NonUniformCA A` is a `dν-CA` with cutoff `k` and default local rule `f`. -/
def IsDNUCAWith {A : Type*} (H : NonUniformCA A) (k : ℕ) (f : LocalRule A) : Prop :=
  ∀ i : ℤ, (k : ℤ) < |i| → H.localRule i = f

/-- Definitional expansion of `IsDNUCAWith`. -/
theorem isDNUCAWith_def {A : Type*} (H : NonUniformCA A) (k : ℕ) (f : LocalRule A) :
    IsDNUCAWith H k f = ∀ i : ℤ, (k : ℤ) < |i| → H.localRule i = f := rfl

/-- Characterization of `IsDNUCAWith H k f`. -/
@[simp, grind =]
theorem isDNUCAWith_iff {A : Type*} {H : NonUniformCA A} {k : ℕ} {f : LocalRule A} :
    IsDNUCAWith H k f ↔ ∀ i : ℤ, (k : ℤ) < |i| → H.localRule i = f := Iff.rfl

/-- `H : NonUniformCA A` is a `dν-CA` (ultimately uniform outside a finite interval). -/
def IsDNUCA {A : Type*} (H : NonUniformCA A) : Prop :=
  ∃ (k : ℕ) (f : LocalRule A), IsDNUCAWith H k f

/-- Definitional expansion of `IsDNUCA`. -/
theorem isDNUCA_def {A : Type*} (H : NonUniformCA A) :
    IsDNUCA H = ∃ (k : ℕ) (f : LocalRule A), IsDNUCAWith H k f := rfl

/-- Characterization of `IsDNUCA H`. -/
@[simp, grind =]
theorem isDNUCA_iff {A : Type*} {H : NonUniformCA A} :
    IsDNUCA H ↔ ∃ (k : ℕ) (f : LocalRule A), IsDNUCAWith H k f := Iff.rfl

/-- `H : NonUniformCA A` is a `pν-CA` with cutoff `k`, uniform tail radius `r`, structural
period `p > 0`, right periodic rules `f`, and left periodic rules `g`. -/
def IsPNUCAWith {A : Type*} (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) : Prop :=
  ∃ hp : 0 < p,
    (∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f (intModFin i p hp)⟩) ∧
    (∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g (intModFin i p hp)⟩)

/-- Definitional expansion of `IsPNUCAWith`. -/
theorem isPNUCAWith_def {A : Type*} (H : NonUniformCA A) (k r p : ℕ)
    (f g : Fin p → (Fin (2 * r + 1) → A) → A) :
    IsPNUCAWith H k r p f g =
      ∃ hp : 0 < p,
        (∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f (intModFin i p hp)⟩) ∧
        (∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g (intModFin i p hp)⟩) := rfl

/-- Characterization of `IsPNUCAWith H k r p f g`. -/
@[simp, grind =]
theorem isPNUCAWith_iff {A : Type*} {H : NonUniformCA A} {k r p : ℕ}
    {f g : Fin p → (Fin (2 * r + 1) → A) → A} :
    IsPNUCAWith H k r p f g ↔
      ∃ hp : 0 < p,
        (∀ i : ℤ, (k : ℤ) < i → H.localRule i = ⟨r, f (intModFin i p hp)⟩) ∧
        (∀ i : ℤ, i < -(k : ℤ) → H.localRule i = ⟨r, g (intModFin i p hp)⟩) := Iff.rfl

/-- `H : NonUniformCA A` is a `pν-CA` (spatially periodic outside a finite interval). -/
def IsPNUCA {A : Type*} (H : NonUniformCA A) : Prop :=
  ∃ k r p f g, IsPNUCAWith H k r p f g

/-- Definitional expansion of `IsPNUCA`. -/
theorem isPNUCA_def {A : Type*} (H : NonUniformCA A) :
    IsPNUCA H = ∃ k r p f g, IsPNUCAWith H k r p f g := rfl

/-- Characterization of `IsPNUCA H`. -/
@[simp, grind =]
theorem isPNUCA_iff {A : Type*} {H : NonUniformCA A} :
    IsPNUCA H ↔ ∃ k r p f g, IsPNUCAWith H k r p f g := Iff.rfl

/-- `H : NonUniformCA A` is an `rν-CA` of uniform radius `r`. -/
def IsRNUCAWith {A : Type*} (H : NonUniformCA A) (r : ℕ) : Prop :=
  ∀ i : ℤ, (H.localRule i).radius = r

/-- Definitional expansion of `IsRNUCAWith`. -/
theorem isRNUCAWith_def {A : Type*} (H : NonUniformCA A) (r : ℕ) :
    IsRNUCAWith H r = ∀ i : ℤ, (H.localRule i).radius = r := rfl

/-- Characterization of `IsRNUCAWith H r`. -/
@[simp, grind =]
theorem isRNUCAWith_iff {A : Type*} {H : NonUniformCA A} {r : ℕ} :
    IsRNUCAWith H r ↔ ∀ i : ℤ, (H.localRule i).radius = r := Iff.rfl

/-- `H : NonUniformCA A` is an `rν-CA` (bounded/constant neighborhood radius across all sites). -/
def IsRNUCA {A : Type*} (H : NonUniformCA A) : Prop :=
  ∃ r : ℕ, IsRNUCAWith H r

/-- Definitional expansion of `IsRNUCA`. -/
theorem isRNUCA_def {A : Type*} (H : NonUniformCA A) :
    IsRNUCA H = ∃ r : ℕ, IsRNUCAWith H r := rfl

/-- Characterization of `IsRNUCA H`. -/
@[simp, grind =]
theorem isRNUCA_iff {A : Type*} {H : NonUniformCA A} :
    IsRNUCA H ↔ ∃ r : ℕ, IsRNUCAWith H r := Iff.rfl

/-- Global transition map `G : (ℤ → A) → (ℤ → A)` belongs to the class `CA`. -/
def InCA {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ H : NonUniformCA A, IsCA H ∧ H.globalRule = G

/-- Definitional expansion of `InCA`. -/
theorem inCA_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    InCA G = ∃ H : NonUniformCA A, IsCA H ∧ H.globalRule = G := rfl

/-- Characterization of `InCA G`. -/
@[simp, grind =]
theorem inCA_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    InCA G ↔ ∃ H : NonUniformCA A, IsCA H ∧ H.globalRule = G := Iff.rfl

/-- Global transition map `G : (ℤ → A) → (ℤ → A)` belongs to the class `dν-CA`. -/
def InDNUCA {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ H : NonUniformCA A, IsDNUCA H ∧ H.globalRule = G

/-- Definitional expansion of `InDNUCA`. -/
theorem inDNUCA_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    InDNUCA G = ∃ H : NonUniformCA A, IsDNUCA H ∧ H.globalRule = G := rfl

/-- Characterization of `InDNUCA G`. -/
@[simp, grind =]
theorem inDNUCA_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    InDNUCA G ↔ ∃ H : NonUniformCA A, IsDNUCA H ∧ H.globalRule = G := Iff.rfl

/-- Global transition map `G : (ℤ → A) → (ℤ → A)` belongs to the class `pν-CA`. -/
def InPNUCA {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ H : NonUniformCA A, IsPNUCA H ∧ H.globalRule = G

/-- Definitional expansion of `InPNUCA`. -/
theorem inPNUCA_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    InPNUCA G = ∃ H : NonUniformCA A, IsPNUCA H ∧ H.globalRule = G := rfl

/-- Characterization of `InPNUCA G`. -/
@[simp, grind =]
theorem inPNUCA_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    InPNUCA G ↔ ∃ H : NonUniformCA A, IsPNUCA H ∧ H.globalRule = G := Iff.rfl

/-- Global transition map `G : (ℤ → A) → (ℤ → A)` belongs to the class `rν-CA`. -/
def InRNUCA {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ H : NonUniformCA A, IsRNUCA H ∧ H.globalRule = G

/-- Definitional expansion of `InRNUCA`. -/
theorem inRNUCA_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    InRNUCA G = ∃ H : NonUniformCA A, IsRNUCA H ∧ H.globalRule = G := rfl

/-- Characterization of `InRNUCA G`. -/
@[simp, grind =]
theorem inRNUCA_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    InRNUCA G ↔ ∃ H : NonUniformCA A, IsRNUCA H ∧ H.globalRule = G := Iff.rfl

/-- Global transition map `G : (ℤ → A) → (ℤ → A)` belongs to the class `ν-CA`. -/
def InNUCA {A : Type*} (G : (ℤ → A) → (ℤ → A)) : Prop :=
  ∃ H : NonUniformCA A, H.globalRule = G

/-- Definitional expansion of `InNUCA`. -/
theorem inNUCA_def {A : Type*} (G : (ℤ → A) → (ℤ → A)) :
    InNUCA G = ∃ H : NonUniformCA A, H.globalRule = G := rfl

/-- Characterization of `InNUCA G`. -/
@[simp, grind =]
theorem inNUCA_iff {A : Type*} {G : (ℤ → A) → (ℤ → A)} :
    InNUCA G ↔ ∃ H : NonUniformCA A, H.globalRule = G := Iff.rfl

end Subclasses

end Papers.arxiv_1107_5228

end
