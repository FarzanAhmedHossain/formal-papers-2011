module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Karapinar, "Quartet fixed point for
   nonlinear contraction", arXiv:1106.5472v1, https://arxiv.org/abs/1106.5472. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_5472.QuartetDefs
public import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Existence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 2 Main Theorem: Quartet Coincidence and Fixed Point Existence

Formalization of the repaired cyclic Theorem 16 (lines 359–813) of Erdal Karapinar,
*Quartet fixed point theorems for nonlinear contractions in partially ordered metric spaces*
(`arXiv:1106.5472v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1106.5472».qLiftStep`, `qLiftStep_def`, `g_qLiftStep_1`, `g_qLiftStep_2_1`,
  `g_qLiftStep_2_2_1`, `g_qLiftStep_2_2_2`: one step of the cyclic quartet `g`-preimage iteration.
- `Papers.«arxiv-1106.5472».quartet_coincidence_exists_of_continuous`: continuous branch `(a)` of
  the repaired cyclic Theorem 16.
- `Papers.«arxiv-1106.5472».quartet_coincidence_exists_of_orderRegular`: order-regular branch `(b)`
  of the repaired cyclic Theorem 16.
- `Papers.«arxiv-1106.5472».quartet_coincidence_exists`: combined repaired cyclic statement of
  Theorem 16 (`Continuous F ∨ (IsCoupledOrderRegular X ∧ Monotone g)`).
- `Papers.«arxiv-1106.5472».quartet_fixedPoint_exists`: `g = id` specialization yielding a cyclic
  quartet fixed point.
- `Papers.«arxiv-1106.5472».exists_nontrivial_quartet_coincidence_witness`: joint-satisfiability
  witness on `Set.Icc (0 : ℝ) 1` with nonlinear `φ t = t / (t + 1)` and non-identity `g`.
- `Papers.«arxiv-1106.5472».swap_iteration_not_antitone_on_Icc`: counterexample showing the 2-by-2
  swap iteration Eq. (2.8) fails the claimed antitonicity Eqs. (2.9)–(2.10) at `n = 2`.

## Source correspondence

- `main.tex`, Section 2 (lines 359–813):
  - Repaired cyclic iteration construction (replacing Eq. (2.8)): `qLiftStep`, `qLiftIter`
  - Monotonicity and antitonicity Eqs. (2.9)–(2.11) (lines 415–455): `qLiftIter_g_mono_anti`
  - Step-distance contraction Eq. (2.12) and convergence Eq. (2.19) (lines 457–536):
    `quartetSumDist_g4_qLiftStep_le`, `qLiftIter_delta_tendsto_zero`
  - Cauchy argument by minimal-index contradiction (lines 539–686): `qLiftIter_g_cauchySeq`
  - Branch `(a)` continuous case (lines 723–773): `quartet_coincidence_exists_of_continuous`
  - Branch `(b)` order-regular case (lines 784–812): `quartet_coincidence_exists_of_orderRegular`
  - Combined Theorem 16 (lines 359–398): `quartet_coincidence_exists`, `quartet_fixedPoint_exists`

## Formalization notes

- In `arXiv:1106.5472v1`, Eq. (2.6) omits `g` inside the right-hand sum while the proof
  (lines 472–501 and 631–671) uses `(d(g x, g u) + d(g y, g v) + d(g z, g r) + d(g w, g t)) / 4`;
  necessity of `g` on the right-hand side is shown in `ContractionSwapCounterexamples.lean`
  (`counterexample_main_literal_contraction_without_g_rhs`).
- Continuity of `g` is used in line 696 of both branches (`ContinuityCounterexample.lean` and
  `OrderContinuityCounterexample.lean`), and monotonicity of `g` is used in branch `(b)` (line 798;
  `Counterexamples.lean`). Line 789 also prints reversed inequalities for the monotone/antitone
  limit bounds.
- `arXiv:1106.5472v1` mixes the 2-by-2 swap equations `(F(x,y,z,w), F(x,w,z,y), F(z,y,x,w),
  F(z,w,x,y))` (Definition 12, Theorem 16 Eq. (2.7), and iteration Eq. (2.8)) with the cyclic
  shifts `(F(x,y,z,w), F(y,z,w,x), F(z,w,x,y), F(w,x,y,z))` (Definition 14, and proof lines 480,
  489, 499, 640, 652, 666, 780, 807). Under mixed `g`-monotonicity (`x ↑, y ↓, z ↑, w ↓`), the
  2-by-2 swap iteration Eq. (2.8) fails the claimed antitonicity Eqs. (2.9)–(2.10) (lines
  415–421, 439, 441) at `n = 2` (`swap_iteration_not_antitone_on_Icc` on `Set.Icc (0 : ℝ) 1`), and
  branch `(b)` with `g = id` fails under 2-by-2 swap seeding Eq. (2.7)
  (`counterexample_main_orderRegular_swap_seed_with_id` in `ContractionSwapCounterexamples.lean`).
  Replacing the 2-by-2 swap seeding, iteration, and conclusion with the cyclic shifts yields a
  valid proof throughout.
- Line 681 contains a stray `+ t_k` term in the upper bound on `t_k`.
-/

@[expose] public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_1106_5472

section QuartetIteration

/-- One step of the cyclic quartet `g`-preimage lift: given `Set.range F ⊆ Set.range g` and
`p = (x, y, z, w)`, chooses preimages under `g` of `F (x, y, z, w)`, `F (y, z, w, x)`,
`F (z, w, x, y)`, and `F (w, x, y, z)`. -/
noncomputable def qLiftStep {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) : X × X × X × X :=
  ((hrange ⟨(p.1, p.2.1, p.2.2.1, p.2.2.2), rfl⟩).choose,
    (hrange ⟨(p.2.1, p.2.2.1, p.2.2.2, p.1), rfl⟩).choose,
    (hrange ⟨(p.2.2.1, p.2.2.2, p.1, p.2.1), rfl⟩).choose,
    (hrange ⟨(p.2.2.2, p.1, p.2.1, p.2.2.1), rfl⟩).choose)

/-- Definitional unfolding of `qLiftStep`. -/
theorem qLiftStep_def {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) :
    qLiftStep g F hrange p =
      ((hrange ⟨(p.1, p.2.1, p.2.2.1, p.2.2.2), rfl⟩).choose,
        (hrange ⟨(p.2.1, p.2.2.1, p.2.2.2, p.1), rfl⟩).choose,
        (hrange ⟨(p.2.2.1, p.2.2.2, p.1, p.2.1), rfl⟩).choose,
        (hrange ⟨(p.2.2.2, p.1, p.2.1, p.2.2.1), rfl⟩).choose) :=
  rfl

/-- First coordinate of `g` applied componentwise to `qLiftStep`. -/
theorem g_qLiftStep_1 {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) :
    g (qLiftStep g F hrange p).1 = F (p.1, p.2.1, p.2.2.1, p.2.2.2) :=
  (hrange ⟨(p.1, p.2.1, p.2.2.1, p.2.2.2), rfl⟩).choose_spec

/-- Second coordinate of `g` applied componentwise to `qLiftStep`. -/
theorem g_qLiftStep_2_1 {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) :
    g (qLiftStep g F hrange p).2.1 = F (p.2.1, p.2.2.1, p.2.2.2, p.1) :=
  (hrange ⟨(p.2.1, p.2.2.1, p.2.2.2, p.1), rfl⟩).choose_spec

/-- Third coordinate of `g` applied componentwise to `qLiftStep`. -/
theorem g_qLiftStep_2_2_1 {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) :
    g (qLiftStep g F hrange p).2.2.1 = F (p.2.2.1, p.2.2.2, p.1, p.2.1) :=
  (hrange ⟨(p.2.2.1, p.2.2.2, p.1, p.2.1), rfl⟩).choose_spec

/-- Fourth coordinate of `g` applied componentwise to `qLiftStep`. -/
theorem g_qLiftStep_2_2_2 {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X × X × X) :
    g (qLiftStep g F hrange p).2.2.2 = F (p.2.2.2, p.1, p.2.1, p.2.2.1) :=
  (hrange ⟨(p.2.2.2, p.1, p.2.1, p.2.2.1), rfl⟩).choose_spec

private def g4 {X : Type*} (g : X → X) (p : X × X × X × X) : X × X × X × X :=
  (g p.1, g p.2.1, g p.2.2.1, g p.2.2.2)

private def QLe {X : Type*} [LE X] (a b : X × X × X × X) : Prop :=
  a.1 ≤ b.1 ∧ b.2.1 ≤ a.2.1 ∧ a.2.2.1 ≤ b.2.2.1 ∧ b.2.2.2 ≤ a.2.2.2

private theorem qLe_g4_qLiftStep {X : Type*} [Preorder X] {g : X → X} {F : X × X × X × X → X}
    (hrange : Set.range F ⊆ Set.range g) (hmono : IsQuartetMixedGMonotone g F)
    {a b : X × X × X × X} (hab : QLe (g4 g a) (g4 g b)) :
    QLe (g4 g (qLiftStep g F hrange a)) (g4 g (qLiftStep g F hrange b)) := by
  rcases hab with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [g4]; rw [g_qLiftStep_1 g F hrange, g_qLiftStep_1 g F hrange]
    exact hmono.apply_le_apply h1 h2 h3 h4
  · dsimp only [g4]; rw [g_qLiftStep_2_1 g F hrange, g_qLiftStep_2_1 g F hrange]
    exact hmono.apply_le_apply h2 h3 h4 h1
  · dsimp only [g4]; rw [g_qLiftStep_2_2_1 g F hrange, g_qLiftStep_2_2_1 g F hrange]
    exact hmono.apply_le_apply h3 h4 h1 h2
  · dsimp only [g4]; rw [g_qLiftStep_2_2_2 g F hrange, g_qLiftStep_2_2_2 g F hrange]
    exact hmono.apply_le_apply h4 h1 h2 h3

private noncomputable def qLiftIter {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p₀ : X × X × X × X) (n : ℕ) : X × X × X × X :=
  (qLiftStep g F hrange)^[n] p₀

private theorem qLiftIter_succ {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p₀ : X × X × X × X) (n : ℕ) :
    qLiftIter g F hrange p₀ (n + 1) = qLiftStep g F hrange (qLiftIter g F hrange p₀ n) :=
  Function.iterate_succ_apply' (qLiftStep g F hrange) n p₀

private theorem qLiftIter_g_mono_anti {X : Type*} [Preorder X] {g : X → X}
    {F : X × X × X × X → X} (hrange : Set.range F ⊆ Set.range g)
    (hmono : IsQuartetMixedGMonotone g F) {x₀ y₀ z₀ w₀ : X}
    (hx₀ : g x₀ ≤ F (x₀, y₀, z₀, w₀)) (hy₀ : F (y₀, z₀, w₀, x₀) ≤ g y₀)
    (hz₀ : g z₀ ≤ F (z₀, w₀, x₀, y₀)) (hw₀ : F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    let G := fun n ↦ g4 g (qLiftIter g F hrange (x₀, y₀, z₀, w₀) n)
    Monotone (fun n ↦ (G n).1) ∧ Antitone (fun n ↦ (G n).2.1) ∧
      Monotone (fun n ↦ (G n).2.2.1) ∧ Antitone (fun n ↦ (G n).2.2.2) := by
  intro G
  have hstep : ∀ n, QLe (G n) (G (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [G, g4, qLiftIter, g_qLiftStep_1 g F hrange] using hx₀
      · simpa [G, g4, qLiftIter, g_qLiftStep_2_1 g F hrange] using hy₀
      · simpa [G, g4, qLiftIter, g_qLiftStep_2_2_1 g F hrange] using hz₀
      · simpa [G, g4, qLiftIter, g_qLiftStep_2_2_2 g F hrange] using hw₀
    | succ n ih =>
      simpa only [G, qLiftIter_succ] using qLe_g4_qLiftStep hrange hmono ih
  exact ⟨monotone_nat_of_le_succ fun n ↦ (hstep n).1,
    antitone_nat_of_succ_le fun n ↦ (hstep n).2.1,
    monotone_nat_of_le_succ fun n ↦ (hstep n).2.2.1,
    antitone_nat_of_succ_le fun n ↦ (hstep n).2.2.2⟩

private theorem quartetSumDist_g4_qLiftStep_le {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {g : X → X} {F : X × X × X × X → X} {φ : ℝ → ℝ}
    (hrange : Set.range F ⊆ Set.range g)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    {a b : X × X × X × X} (hab : QLe (g4 g a) (g4 g b)) :
    quartetSumDist (g4 g (qLiftStep g F hrange a)) (g4 g (qLiftStep g F hrange b)) ≤
      4 * φ (quartetSumDist (g4 g a) (g4 g b) / 4) := by
  rcases hab with ⟨h1, h2, h3, h4⟩
  dsimp only [g4] at h1 h2 h3 h4
  have hc1 := hcontr h1 h2 h3 h4
  have hc2 := hcontr h2 h3 h4 h1
  have hc3 := hcontr h3 h4 h1 h2
  have hc4 := hcontr h4 h1 h2 h3
  have heq1 : (dist (g a.1) (g b.1) + dist (g a.2.1) (g b.2.1) +
      dist (g a.2.2.1) (g b.2.2.1) + dist (g a.2.2.2) (g b.2.2.2)) / 4 =
      quartetSumDist (g4 g a) (g4 g b) / 4 := by
    simp [g4]
  have heq2 : (dist (g b.2.1) (g a.2.1) + dist (g b.2.2.1) (g a.2.2.1) +
      dist (g b.2.2.2) (g a.2.2.2) + dist (g b.1) (g a.1)) / 4 =
      quartetSumDist (g4 g a) (g4 g b) / 4 := by
    simp only [g4, quartetSumDist_apply, dist_comm (g b.1) (g a.1),
      dist_comm (g b.2.1) (g a.2.1), dist_comm (g b.2.2.1) (g a.2.2.1),
      dist_comm (g b.2.2.2) (g a.2.2.2)]
    ring
  have heq3 : (dist (g a.2.2.1) (g b.2.2.1) + dist (g a.2.2.2) (g b.2.2.2) +
      dist (g a.1) (g b.1) + dist (g a.2.1) (g b.2.1)) / 4 =
      quartetSumDist (g4 g a) (g4 g b) / 4 := by
    simp [g4]; ring
  have heq4 : (dist (g b.2.2.2) (g a.2.2.2) + dist (g b.1) (g a.1) +
      dist (g b.2.1) (g a.2.1) + dist (g b.2.2.1) (g a.2.2.1)) / 4 =
      quartetSumDist (g4 g a) (g4 g b) / 4 := by
    simp only [g4, quartetSumDist_apply, dist_comm (g b.1) (g a.1),
      dist_comm (g b.2.1) (g a.2.1), dist_comm (g b.2.2.1) (g a.2.2.1),
      dist_comm (g b.2.2.2) (g a.2.2.2)]
    ring
  rw [quartetSumDist_apply, g4, g4, g_qLiftStep_1 g F hrange, g_qLiftStep_1 g F hrange,
    g_qLiftStep_2_1 g F hrange, g_qLiftStep_2_1 g F hrange,
    g_qLiftStep_2_2_1 g F hrange, g_qLiftStep_2_2_1 g F hrange,
    g_qLiftStep_2_2_2 g F hrange, g_qLiftStep_2_2_2 g F hrange]
  dsimp only
  rw [heq1] at hc1
  rw [dist_comm (F (b.2.1, b.2.2.1, b.2.2.2, b.1)), heq2] at hc2
  rw [heq3] at hc3
  rw [dist_comm (F (b.2.2.2, b.1, b.2.1, b.2.2.1)), heq4] at hc4
  linarith

private theorem qLiftIter_delta_tendsto_zero {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {g : X → X} {F : X × X × X × X → X} {φ : ℝ → ℝ} (hrange : Set.range F ⊆ Set.range g)
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    {x₀ y₀ z₀ w₀ : X} (hx₀ : g x₀ ≤ F (x₀, y₀, z₀, w₀)) (hy₀ : F (y₀, z₀, w₀, x₀) ≤ g y₀)
    (hz₀ : g z₀ ≤ F (z₀, w₀, x₀, y₀)) (hw₀ : F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    let p := qLiftIter g F hrange (x₀, y₀, z₀, w₀)
    let δ : ℕ → ℝ := fun n ↦ quartetSumDist (g4 g (p n)) (g4 g (p (n + 1)))
    Tendsto δ atTop (𝓝 0) := by
  intro p δ
  have hm := qLiftIter_g_mono_anti hrange hmono hx₀ hy₀ hz₀ hw₀
  have hstep_le : ∀ n, δ (n + 1) ≤ 4 * φ (δ n / 4) := by
    intro n
    have hq : QLe (g4 g (p n)) (g4 g (p (n + 1))) :=
      ⟨hm.1 (Nat.le_succ n), hm.2.1 (Nat.le_succ n), hm.2.2.1 (Nat.le_succ n),
        hm.2.2.2 (Nat.le_succ n)⟩
    simpa only [δ, p, qLiftIter_succ] using quartetSumDist_g4_qLiftStep_le hrange hcontr hq
  have hnonneg : ∀ n, 0 ≤ δ n := fun n ↦ quartetSumDist_nonneg _ _
  have hanti : Antitone δ := antitone_nat_of_succ_le fun n ↦ by
    have hle := hφ.map_le_self (div_nonneg (hnonneg n) (by norm_num : (0 : ℝ) ≤ 4))
    linarith [hstep_le n]
  have hbdd : BddBelow (Set.range δ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  have hlim : Tendsto δ atTop (𝓝 (⨅ n, δ n)) := tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ n, δ n
  have hL0 : 0 ≤ L := le_ciInf hnonneg
  have hL_eq : L = 0 := by
    rcases eq_or_lt_of_le hL0 with h0 | hpos
    · exact h0.symm
    · have hdiv_lim : Tendsto (fun n ↦ δ n / 4) atTop (𝓝 (L / 4)) := hlim.div_const 4
      have hdiv_within : Tendsto (fun n ↦ δ n / 4) atTop (𝓝[Ici 0] (L / 4)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_lim
          (Eventually.of_forall fun n ↦ mem_Ici.mpr (div_nonneg (hnonneg n) (by norm_num)))
      have hcont : ContinuousWithinAt φ (Ici 0) (L / 4) :=
        hφ.2.1 (L / 4) (mem_Ici.mpr (div_nonneg hL0 (by norm_num)))
      have hphi_lim : Tendsto (fun n ↦ 4 * φ (δ n / 4)) atTop (𝓝 (4 * φ (L / 4))) :=
        (hcont.tendsto.comp hdiv_within).const_mul 4
      have hshift : Tendsto (fun n ↦ δ (n + 1)) atTop (𝓝 L) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have hL_le : L ≤ 4 * φ (L / 4) :=
        le_of_tendsto_of_tendsto hshift hphi_lim (Eventually.of_forall hstep_le)
      have hlt : φ (L / 4) < L / 4 := hφ.2.2 (L / 4) (by linarith)
      linarith
  rwa [hL_eq] at hlim

private theorem qLiftIter_g_cauchySeq {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {g : X → X} {F : X × X × X × X → X} {φ : ℝ → ℝ} (hrange : Set.range F ⊆ Set.range g)
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    {x₀ y₀ z₀ w₀ : X} (hx₀ : g x₀ ≤ F (x₀, y₀, z₀, w₀)) (hy₀ : F (y₀, z₀, w₀, x₀) ≤ g y₀)
    (hz₀ : g z₀ ≤ F (z₀, w₀, x₀, y₀)) (hw₀ : F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    CauchySeq (fun n ↦ g4 g (qLiftIter g F hrange (x₀, y₀, z₀, w₀) n)) := by
  classical
  let p := qLiftIter g F hrange (x₀, y₀, z₀, w₀)
  let G : ℕ → X × X × X × X := fun n ↦ g4 g (p n)
  let δ : ℕ → ℝ := fun n ↦ quartetSumDist (G n) (G (n + 1))
  have hδ : Tendsto δ atTop (𝓝 0) :=
    qLiftIter_delta_tendsto_zero hrange hmono hφ hcontr hx₀ hy₀ hz₀ hw₀
  have hm := qLiftIter_g_mono_anti hrange hmono hx₀ hy₀ hz₀ hw₀
  by_contra hnc
  rw [cauchySeq_iff_quartetSumDist] at hnc
  push Not at hnc
  rcases hnc with ⟨ε, hε, hfail⟩
  have hpair : ∀ k : ℕ, ∃ m ≥ k, ∃ n > m, ε ≤ quartetSumDist (G n) (G m) := by
    intro k
    rcases hfail k with ⟨m₀, hm₀, n₀, hn₀, hdist⟩
    rcases lt_trichotomy m₀ n₀ with hlt | rfl | hgt
    · exact ⟨m₀, hm₀, n₀, hlt, by rw [quartetSumDist_comm]; exact hdist⟩
    · simp only [quartetSumDist_self] at hdist
      linarith
    · exact ⟨n₀, hn₀, m₀, hgt, hdist⟩
  let m : ℕ → ℕ := fun k ↦ (hpair k).choose
  have hm_ge : ∀ k, m k ≥ k := fun k ↦ (hpair k).choose_spec.1
  have hn_ex : ∀ k, ∃ n, n > m k ∧ ε ≤ quartetSumDist (G n) (G (m k)) :=
    fun k ↦ (hpair k).choose_spec.2
  let n : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hn_gt : ∀ k, n k > m k := fun k ↦ (Nat.find_spec (hn_ex k)).1
  have hn_ge_eps : ∀ k, ε ≤ quartetSumDist (G (n k)) (G (m k)) :=
    fun k ↦ (Nat.find_spec (hn_ex k)).2
  have hn_prev_lt : ∀ k, quartetSumDist (G (n k - 1)) (G (m k)) < ε := by
    intro k
    have hgt := hn_gt k
    rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hgt) with heq | hlt
    · rw [Nat.pred_eq_sub_one] at heq
      rw [← heq, quartetSumDist_self]
      exact hε
    · have hnot := Nat.find_min (hn_ex k) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
        zero_lt_one)
      push Not at hnot
      exact hnot hlt
  let t : ℕ → ℝ := fun k ↦ quartetSumDist (G (n k)) (G (m k))
  have ht_ub : ∀ k, t k ≤ δ (n k - 1) + ε := by
    intro k
    have h1 : n k - 1 + 1 = n k :=
      Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) (hn_gt k))
    have htri := quartetSumDist_triangle (G (n k)) (G (n k - 1)) (G (m k))
    have hcomm : quartetSumDist (G (n k)) (G (n k - 1)) = δ (n k - 1) := by
      rw [quartetSumDist_comm]
      simp only [δ, h1]
    linarith [hn_prev_lt k]
  have h_tend_n_sub : Tendsto (fun k ↦ n k - 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hm_ge k).trans (Nat.le_pred_of_lt (hn_gt k))) tendsto_id
  have h_tend_n : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hm_ge k).trans (hn_gt k).le) tendsto_id
  have h_tend_m : Tendsto m atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
  have hδ1 : Tendsto (fun k ↦ δ (n k - 1)) atTop (𝓝 0) := hδ.comp h_tend_n_sub
  have hδn : Tendsto (fun k ↦ δ (n k)) atTop (𝓝 0) := hδ.comp h_tend_n
  have hδm : Tendsto (fun k ↦ δ (m k)) atTop (𝓝 0) := hδ.comp h_tend_m
  have ht_lim : Tendsto t atTop (𝓝 ε) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hn_ge_eps ht_ub
    simpa using hδ1.add_const ε
  have ht_contr : ∀ k, t k ≤ δ (n k) + 4 * φ (t k / 4) + δ (m k) := by
    intro k
    have htri1 := quartetSumDist_triangle (G (n k)) (G (n k + 1)) (G (m k))
    have htri2 := quartetSumDist_triangle (G (n k + 1)) (G (m k + 1)) (G (m k))
    have hcomm : quartetSumDist (G (m k + 1)) (G (m k)) = δ (m k) :=
      quartetSumDist_comm _ _
    have hq : QLe (g4 g (p (m k))) (g4 g (p (n k))) :=
      ⟨hm.1 (hn_gt k).le, hm.2.1 (hn_gt k).le, hm.2.2.1 (hn_gt k).le, hm.2.2.2 (hn_gt k).le⟩
    have hstep := quartetSumDist_g4_qLiftStep_le hrange hcontr hq
    have hcomm2 : quartetSumDist (G (n k + 1)) (G (m k + 1)) =
        quartetSumDist (g4 g (qLiftStep g F hrange (p (m k))))
          (g4 g (qLiftStep g F hrange (p (n k)))) := by
      rw [quartetSumDist_comm]
      simp only [G, p, qLiftIter_succ]
    have hcomm3 : quartetSumDist (g4 g (p (m k))) (g4 g (p (n k))) = t k :=
      quartetSumDist_comm _ _
    rw [← hcomm2, hcomm3] at hstep
    linarith
  have ht_div_lim : Tendsto (fun k ↦ t k / 4) atTop (𝓝 (ε / 4)) := ht_lim.div_const 4
  have ht_div_within : Tendsto (fun k ↦ t k / 4) atTop (𝓝[Ici 0] (ε / 4)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_div_lim
      (Eventually.of_forall fun k ↦ mem_Ici.mpr (div_nonneg (quartetSumDist_nonneg _ _)
        (by norm_num)))
  have hcont : ContinuousWithinAt φ (Ici 0) (ε / 4) :=
    hφ.2.1 (ε / 4) (mem_Ici.mpr (by linarith))
  have hrhs_lim : Tendsto (fun k ↦ δ (n k) + 4 * φ (t k / 4) + δ (m k)) atTop
      (𝓝 (4 * φ (ε / 4))) := by
    have h := (hδn.add ((hcont.tendsto.comp ht_div_within).const_mul 4)).add hδm
    simpa using h
  have h_le : ε ≤ 4 * φ (ε / 4) :=
    le_of_tendsto_of_tendsto ht_lim hrhs_lim (Eventually.of_forall ht_contr)
  have h_lt : φ (ε / 4) < ε / 4 := hφ.2.2 (ε / 4) (by linarith)
  linarith

private theorem qLiftIter_g_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X] [Preorder X]
    {g : X → X} {F : X × X × X × X → X} {φ : ℝ → ℝ} (hrange : Set.range F ⊆ Set.range g)
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    {x₀ y₀ z₀ w₀ : X} (hx₀ : g x₀ ≤ F (x₀, y₀, z₀, w₀)) (hy₀ : F (y₀, z₀, w₀, x₀) ≤ g y₀)
    (hz₀ : g z₀ ≤ F (z₀, w₀, x₀, y₀)) (hw₀ : F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    ∃ p : X × X × X × X,
      Tendsto (fun n ↦ g4 g (qLiftIter g F hrange (x₀, y₀, z₀, w₀) n)) atTop (𝓝 p) :=
  cauchySeq_tendsto_of_complete
    (qLiftIter_g_cauchySeq hrange hmono hφ hcontr hx₀ hy₀ hz₀ hw₀)

end QuartetIteration

section MainTheorems

/-- **Cyclic Quartet Coincidence Point Theorem (Continuous Branch)**: if `(X, d, ≤)` is a complete
partially ordered metric space, `F : X^4 → X` is continuous and mixed `g`-monotone, `g : X → X` is
continuous and commutes with `F` with `Set.range F ⊆ Set.range g`, the nonlinear `φ`-contraction
holds for some `φ ∈ Φ` (`IsQuartetPhi φ`), and there exists a seed `(x₀, y₀, z₀, w₀)` satisfying
the cyclic seeding inequalities `g x₀ ≤ F (x₀, y₀, z₀, w₀)`, `F (y₀, z₀, w₀, x₀) ≤ g y₀`,
`g z₀ ≤ F (z₀, w₀, x₀, y₀)`, `F (w₀, x₀, y₀, z₀) ≤ g w₀`, then `F` and `g` admit a cyclic quartet
coincidence point. -/
theorem quartet_coincidence_exists_of_continuous {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {F : X × X × X × X → X} {g : X → X} {φ : ℝ → ℝ}
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    (hrange : Set.range F ⊆ Set.range g) (hg_cont : Continuous g)
    (hcomm : QuartetCommutes g F) (hF_cont : Continuous F)
    (hseed : ∃ x₀ y₀ z₀ w₀ : X,
      g x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (y₀, z₀, w₀, x₀) ≤ g y₀ ∧
        g z₀ ≤ F (z₀, w₀, x₀, y₀) ∧ F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    ∃ p : X × X × X × X, IsCyclicQuartetCoincidencePoint g F p := by
  rcases hseed with ⟨x₀, y₀, z₀, w₀, hx₀, hy₀, hz₀, hw₀⟩
  rcases qLiftIter_g_tendsto hrange hmono hφ hcontr hx₀ hy₀ hz₀ hw₀ with
    ⟨⟨x, y, z, w⟩, hlim⟩
  let q := qLiftIter g F hrange (x₀, y₀, z₀, w₀)
  let G : ℕ → X × X × X × X := fun n ↦ g4 g (q n)
  have h1 : Tendsto (fun n ↦ (G n).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n ↦ (G n).2.1) atTop (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have h3 : Tendsto (fun n ↦ (G n).2.2.1) atTop (𝓝 z) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have h4 : Tendsto (fun n ↦ (G n).2.2.2) atTop (𝓝 w) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hg1 : Tendsto (fun n ↦ g (G (n + 1)).1) atTop (𝓝 (g x)) :=
    ((hg_cont.tendsto x).comp h1).comp (tendsto_add_atTop_nat 1)
  have hg2 : Tendsto (fun n ↦ g (G (n + 1)).2.1) atTop (𝓝 (g y)) :=
    ((hg_cont.tendsto y).comp h2).comp (tendsto_add_atTop_nat 1)
  have hg3 : Tendsto (fun n ↦ g (G (n + 1)).2.2.1) atTop (𝓝 (g z)) :=
    ((hg_cont.tendsto z).comp h3).comp (tendsto_add_atTop_nat 1)
  have hg4 : Tendsto (fun n ↦ g (G (n + 1)).2.2.2) atTop (𝓝 (g w)) :=
    ((hg_cont.tendsto w).comp h4).comp (tendsto_add_atTop_nat 1)
  have heq1 : (fun n ↦ g (G (n + 1)).1) = fun n ↦ F (G n) := by
    ext n; dsimp only [G, g4, q]
    rw [qLiftIter_succ, g_qLiftStep_1 g F hrange]; exact hcomm _ _ _ _
  have heq2 : (fun n ↦ g (G (n + 1)).2.1) =
      fun n ↦ F ((G n).2.1, (G n).2.2.1, (G n).2.2.2, (G n).1) := by
    ext n; dsimp only [G, g4, q]
    rw [qLiftIter_succ, g_qLiftStep_2_1 g F hrange]; exact hcomm _ _ _ _
  have heq3 : (fun n ↦ g (G (n + 1)).2.2.1) =
      fun n ↦ F ((G n).2.2.1, (G n).2.2.2, (G n).1, (G n).2.1) := by
    ext n; dsimp only [G, g4, q]
    rw [qLiftIter_succ, g_qLiftStep_2_2_1 g F hrange]; exact hcomm _ _ _ _
  have heq4 : (fun n ↦ g (G (n + 1)).2.2.2) =
      fun n ↦ F ((G n).2.2.2, (G n).1, (G n).2.1, (G n).2.2.1) := by
    ext n; dsimp only [G, g4, q]
    rw [qLiftIter_succ, g_qLiftStep_2_2_2 g F hrange]; exact hcomm _ _ _ _
  have hF1 : Tendsto (fun n ↦ F (G n)) atTop (𝓝 (F (x, y, z, w))) :=
    (hF_cont.tendsto _).comp hlim
  have hF2 : Tendsto (fun n ↦ F ((G n).2.1, (G n).2.2.1, (G n).2.2.2, (G n).1)) atTop
      (𝓝 (F (y, z, w, x))) :=
    (hF_cont.tendsto _).comp (h2.prodMk_nhds (h3.prodMk_nhds (h4.prodMk_nhds h1)))
  have hF3 : Tendsto (fun n ↦ F ((G n).2.2.1, (G n).2.2.2, (G n).1, (G n).2.1)) atTop
      (𝓝 (F (z, w, x, y))) :=
    (hF_cont.tendsto _).comp (h3.prodMk_nhds (h4.prodMk_nhds (h1.prodMk_nhds h2)))
  have hF4 : Tendsto (fun n ↦ F ((G n).2.2.2, (G n).1, (G n).2.1, (G n).2.2.1)) atTop
      (𝓝 (F (w, x, y, z))) :=
    (hF_cont.tendsto _).comp (h4.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds h3)))
  rw [heq1] at hg1
  rw [heq2] at hg2
  rw [heq3] at hg3
  rw [heq4] at hg4
  exact ⟨(x, y, z, w), tendsto_nhds_unique hF1 hg1, tendsto_nhds_unique hF2 hg2,
    tendsto_nhds_unique hF3 hg3, tendsto_nhds_unique hF4 hg4⟩

/-- **Cyclic Quartet Coincidence Point Theorem (Order-Regular Branch)**: if `(X, d, ≤)` is a
complete partially ordered metric space satisfying `CoupledMixedMonotone.IsCoupledOrderRegular X`,
`F : X^4 → X` (not assumed continuous) is mixed `g`-monotone, `g : X → X` is monotone, continuous,
and commutes with `F` with `Set.range F ⊆ Set.range g`, the nonlinear `φ`-contraction holds for
some `φ ∈ Φ` (`IsQuartetPhi φ`), and there exists a seed `(x₀, y₀, z₀, w₀)` satisfying the cyclic
seeding inequalities, then `F` and `g` admit a cyclic quartet coincidence point. -/
theorem quartet_coincidence_exists_of_orderRegular {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {F : X × X × X × X → X} {g : X → X} {φ : ℝ → ℝ}
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    (hrange : Set.range F ⊆ Set.range g) (hg_cont : Continuous g)
    (hcomm : QuartetCommutes g F)
    (hreg : CoupledMixedMonotone.IsCoupledOrderRegular X ∧ Monotone g)
    (hseed : ∃ x₀ y₀ z₀ w₀ : X,
      g x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (y₀, z₀, w₀, x₀) ≤ g y₀ ∧
        g z₀ ≤ F (z₀, w₀, x₀, y₀) ∧ F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    ∃ p : X × X × X × X, IsCyclicQuartetCoincidencePoint g F p := by
  rcases hseed with ⟨x₀, y₀, z₀, w₀, hx₀, hy₀, hz₀, hw₀⟩
  rcases qLiftIter_g_tendsto hrange hmono hφ hcontr hx₀ hy₀ hz₀ hw₀ with
    ⟨⟨x, y, z, w⟩, hlim⟩
  let q := qLiftIter g F hrange (x₀, y₀, z₀, w₀)
  let G : ℕ → X × X × X × X := fun n ↦ g4 g (q n)
  have hm := qLiftIter_g_mono_anti hrange hmono hx₀ hy₀ hz₀ hw₀
  have h1 : Tendsto (fun n ↦ (G n).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n ↦ (G n).2.1) atTop (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have h3 : Tendsto (fun n ↦ (G n).2.2.1) atTop (𝓝 z) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have h4 : Tendsto (fun n ↦ (G n).2.2.2) atTop (𝓝 w) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hx_le : ∀ n, (G n).1 ≤ x := hreg.1.1 hm.1 h1
  have hy_ge : ∀ n, y ≤ (G n).2.1 := hreg.1.2 hm.2.1 h2
  have hz_le : ∀ n, (G n).2.2.1 ≤ z := hreg.1.1 hm.2.2.1 h3
  have hw_ge : ∀ n, w ≤ (G n).2.2.2 := hreg.1.2 hm.2.2.2 h4
  have hg1 : Tendsto (fun n ↦ g (G n).1) atTop (𝓝 (g x)) := (hg_cont.tendsto x).comp h1
  have hg2 : Tendsto (fun n ↦ g (G n).2.1) atTop (𝓝 (g y)) := (hg_cont.tendsto y).comp h2
  have hg3 : Tendsto (fun n ↦ g (G n).2.2.1) atTop (𝓝 (g z)) := (hg_cont.tendsto z).comp h3
  have hg4 : Tendsto (fun n ↦ g (G n).2.2.2) atTop (𝓝 (g w)) := (hg_cont.tendsto w).comp h4
  let s : ℕ → ℝ := fun n ↦ quartetSumDist (g4 g (G n)) (g4 g (x, y, z, w)) / 4
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hd1 : Tendsto (fun n ↦ dist (g (G n).1) (g x)) atTop (𝓝 0) := by
      simpa only [dist_self] using hg1.dist (tendsto_const_nhds (x := g x))
    have hd2 : Tendsto (fun n ↦ dist (g (G n).2.1) (g y)) atTop (𝓝 0) := by
      simpa only [dist_self] using hg2.dist (tendsto_const_nhds (x := g y))
    have hd3 : Tendsto (fun n ↦ dist (g (G n).2.2.1) (g z)) atTop (𝓝 0) := by
      simpa only [dist_self] using hg3.dist (tendsto_const_nhds (x := g z))
    have hd4 : Tendsto (fun n ↦ dist (g (G n).2.2.2) (g w)) atTop (𝓝 0) := by
      simpa only [dist_self] using hg4.dist (tendsto_const_nhds (x := g w))
    simpa [s, g4] using (((hd1.add hd2).add hd3).add hd4).div_const 4
  have hphi_lim : Tendsto (fun n ↦ φ (s n)) atTop (𝓝 0) := by
    have hwithin : Tendsto s atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall fun n ↦ mem_Ici.mpr
          (div_nonneg (quartetSumDist_nonneg _ _) (by norm_num)))
    have hcont : ContinuousWithinAt φ (Ici 0) 0 := hφ.2.1 0 (mem_Ici.mpr le_rfl)
    simpa only [Function.comp_def, hφ.map_zero] using hcont.tendsto.comp hwithin
  have hfinish : ∀ {a b : X} {seq : ℕ → X},
      Tendsto (fun n ↦ g (seq n)) atTop (𝓝 a) →
      (∀ n, dist (g (seq n)) b ≤ φ (s n)) → b = a := by
    intro a b seq hseq hbd
    have htri : ∀ n, dist a b ≤ dist a (g (seq n)) + φ (s n) :=
      fun n ↦ (dist_triangle _ (g (seq n)) _).trans (add_le_add le_rfl (hbd n))
    have hrhs : Tendsto (fun n ↦ dist a (g (seq n)) + φ (s n)) atTop (𝓝 0) := by
      have hd : Tendsto (fun n ↦ dist a (g (seq n))) atTop (𝓝 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := a)).dist hseq
      simpa only [add_zero] using hd.add hphi_lim
    have hle0 : dist a b ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall htri)
    exact (dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)).symm
  refine ⟨(x, y, z, w), ?_, ?_, ?_, ?_⟩
  · refine hfinish (seq := fun n ↦ (G (n + 1)).1) (hg1.comp (tendsto_add_atTop_nat 1))
      fun n ↦ ?_
    have heq : g (G (n + 1)).1 = F (G n) := by
      dsimp only [G, g4, q]; rw [qLiftIter_succ, g_qLiftStep_1 g F hrange]; exact hcomm _ _ _ _
    rw [heq]
    have hc := hcontr (hreg.2 (hx_le n)) (hreg.2 (hy_ge n)) (hreg.2 (hz_le n)) (hreg.2 (hw_ge n))
    simpa [s, g4] using hc
  · refine hfinish (seq := fun n ↦ (G (n + 1)).2.1) (hg2.comp (tendsto_add_atTop_nat 1))
      fun n ↦ ?_
    have heq : g (G (n + 1)).2.1 = F ((G n).2.1, (G n).2.2.1, (G n).2.2.2, (G n).1) := by
      dsimp only [G, g4, q]
      rw [qLiftIter_succ, g_qLiftStep_2_1 g F hrange]; exact hcomm _ _ _ _
    rw [heq, dist_comm]
    have hc := hcontr (hreg.2 (hy_ge n)) (hreg.2 (hz_le n)) (hreg.2 (hw_ge n)) (hreg.2 (hx_le n))
    have hs_eq : (dist (g y) (g (G n).2.1) + dist (g z) (g (G n).2.2.1) +
        dist (g w) (g (G n).2.2.2) + dist (g x) (g (G n).1)) / 4 = s n := by
      simp only [s, g4, quartetSumDist_apply, dist_comm (g x) (g (G n).1),
        dist_comm (g y) (g (G n).2.1), dist_comm (g z) (g (G n).2.2.1),
        dist_comm (g w) (g (G n).2.2.2)]
      ring
    rwa [hs_eq] at hc
  · refine hfinish (seq := fun n ↦ (G (n + 1)).2.2.1) (hg3.comp (tendsto_add_atTop_nat 1))
      fun n ↦ ?_
    have heq : g (G (n + 1)).2.2.1 = F ((G n).2.2.1, (G n).2.2.2, (G n).1, (G n).2.1) := by
      dsimp only [G, g4, q]
      rw [qLiftIter_succ, g_qLiftStep_2_2_1 g F hrange]; exact hcomm _ _ _ _
    rw [heq]
    have hc := hcontr (hreg.2 (hz_le n)) (hreg.2 (hw_ge n)) (hreg.2 (hx_le n)) (hreg.2 (hy_ge n))
    have hs_eq : (dist (g (G n).2.2.1) (g z) + dist (g (G n).2.2.2) (g w) +
        dist (g (G n).1) (g x) + dist (g (G n).2.1) (g y)) / 4 = s n := by
      simp [s, g4]; ring
    rwa [hs_eq] at hc
  · refine hfinish (seq := fun n ↦ (G (n + 1)).2.2.2) (hg4.comp (tendsto_add_atTop_nat 1))
      fun n ↦ ?_
    have heq : g (G (n + 1)).2.2.2 = F ((G n).2.2.2, (G n).1, (G n).2.1, (G n).2.2.1) := by
      dsimp only [G, g4, q]
      rw [qLiftIter_succ, g_qLiftStep_2_2_2 g F hrange]; exact hcomm _ _ _ _
    rw [heq, dist_comm]
    have hc := hcontr (hreg.2 (hw_ge n)) (hreg.2 (hx_le n)) (hreg.2 (hy_ge n)) (hreg.2 (hz_le n))
    have hs_eq : (dist (g w) (g (G n).2.2.2) + dist (g x) (g (G n).1) +
        dist (g y) (g (G n).2.1) + dist (g z) (g (G n).2.2.1)) / 4 = s n := by
      simp only [s, g4, quartetSumDist_apply, dist_comm (g x) (g (G n).1),
        dist_comm (g y) (g (G n).2.1), dist_comm (g z) (g (G n).2.2.1),
        dist_comm (g w) (g (G n).2.2.2)]
      ring
    rwa [hs_eq] at hc

/-- **Combined Cyclic Quartet Coincidence Point Theorem**: under the mixed `g`-monotonicity,
`φ`-contraction (`φ ∈ Φ`), range inclusion, continuity/commutativity of `g`, and cyclic seeding
hypotheses, together with either `(a)` `Continuous F` or `(b)`
`CoupledMixedMonotone.IsCoupledOrderRegular X ∧ Monotone g`, there exists a cyclic quartet
coincidence point of `F` and `g`. -/
theorem quartet_coincidence_exists {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    {F : X × X × X × X → X} {g : X → X} {φ : ℝ → ℝ}
    (hmono : IsQuartetMixedGMonotone g F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) + dist (g w) (g t)) / 4))
    (hrange : Set.range F ⊆ Set.range g) (hg_cont : Continuous g)
    (hcomm : QuartetCommutes g F)
    (hreg_or_cont : Continuous F ∨ (CoupledMixedMonotone.IsCoupledOrderRegular X ∧ Monotone g))
    (hseed : ∃ x₀ y₀ z₀ w₀ : X,
      g x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (y₀, z₀, w₀, x₀) ≤ g y₀ ∧
        g z₀ ≤ F (z₀, w₀, x₀, y₀) ∧ F (w₀, x₀, y₀, z₀) ≤ g w₀) :
    ∃ p : X × X × X × X, IsCyclicQuartetCoincidencePoint g F p := by
  rcases hreg_or_cont with hF_cont | hreg
  · exact quartet_coincidence_exists_of_continuous hmono hφ hcontr hrange hg_cont hcomm hF_cont
      hseed
  · exact quartet_coincidence_exists_of_orderRegular hmono hφ hcontr hrange hg_cont hcomm hreg
      hseed

/-- **Cyclic Quartet Fixed Point Theorem (`g = id` Specialization)**: if `(X, d, ≤)` is a complete
partially ordered metric space, `F : X^4 → X` is quartet mixed monotone, satisfies the nonlinear
`φ`-contraction for `φ ∈ Φ`, admits a seed `(x₀, y₀, z₀, w₀)` with `x₀ ≤ F (x₀, y₀, z₀, w₀)`,
`F (y₀, z₀, w₀, x₀) ≤ y₀`, `z₀ ≤ F (z₀, w₀, x₀, y₀)`, `F (w₀, x₀, y₀, z₀) ≤ w₀`, and satisfies
either `Continuous F` or `CoupledMixedMonotone.IsCoupledOrderRegular X`, then `F` admits a cyclic
quartet fixed point `IsCyclicQuartetCoincidencePoint id F p`. -/
theorem quartet_fixedPoint_exists {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    {F : X × X × X × X → X} {φ : ℝ → ℝ}
    (hmono : IsQuartetMixedMonotone F) (hφ : IsQuartetPhi φ)
    (hcontr : ∀ ⦃x y z w u v r t : X⦄,
      x ≤ u → v ≤ y → z ≤ r → t ≤ w →
      dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
        φ ((dist x u + dist y v + dist z r + dist w t) / 4))
    (hreg_or_cont : Continuous F ∨ CoupledMixedMonotone.IsCoupledOrderRegular X)
    (hseed : ∃ x₀ y₀ z₀ w₀ : X,
      x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (y₀, z₀, w₀, x₀) ≤ y₀ ∧
        z₀ ≤ F (z₀, w₀, x₀, y₀) ∧ F (w₀, x₀, y₀, z₀) ≤ w₀) :
    ∃ p : X × X × X × X, IsCyclicQuartetCoincidencePoint id F p := by
  have hrc : Continuous F ∨
      (CoupledMixedMonotone.IsCoupledOrderRegular X ∧ Monotone (id : X → X)) :=
    hreg_or_cont.elim Or.inl fun hreg ↦ Or.inr ⟨hreg, monotone_id⟩
  exact quartet_coincidence_exists (isQuartetMixedGMonotone_id_iff.mpr hmono) hφ hcontr
    (fun _ hy ↦ ⟨_, hy.choose_spec⟩) continuous_id (fun _ _ _ _ ↦ rfl) hrc hseed

end MainTheorems

section NonVacuityAndCounterexample

private noncomputable def zeroI : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private noncomputable def oneI : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private noncomputable def unitIntervalG (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2 + (x.1 - 1 / 2) / 2, by
    have hx := x.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private noncomputable def unitIntervalF
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2 + (p.1.1 - p.2.1.1 + p.2.2.1.1 - p.2.2.2.1) / 16, by
    have h1 := p.1.2
    have h2 := p.2.1.2
    have h3 := p.2.2.1.2
    have h4 := p.2.2.2.2
    exact ⟨by linarith [h1.1, h2.2, h3.1, h4.2], by linarith [h1.2, h2.1, h3.2, h4.1]⟩⟩

private noncomputable def unitIntervalPhi (t : ℝ) : ℝ := t / (t + 1)

private theorem unitIntervalG_ne_id : unitIntervalG ≠ id := by
  intro h
  have h0 := congrArg (fun k : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 ↦ (k zeroI).1) h
  simp [unitIntervalG, zeroI] at h0
  norm_num at h0

private theorem unitIntervalF_nonconst : ∃ a b, unitIntervalF a ≠ unitIntervalF b := by
  refine ⟨(oneI, zeroI, oneI, zeroI), (zeroI, oneI, zeroI, oneI), ?_⟩
  intro h
  have hv := congrArg Subtype.val h
  simp [unitIntervalF, zeroI, oneI] at hv
  norm_num at hv

private theorem unitIntervalG_le_iff (a b : Set.Icc (0 : ℝ) 1) :
    unitIntervalG a ≤ unitIntervalG b ↔ a ≤ b := by
  change 1 / 2 + (a.1 - 1 / 2) / 2 ≤ 1 / 2 + (b.1 - 1 / 2) / 2 ↔ a.1 ≤ b.1
  constructor <;> intro h <;> linarith

private theorem unitInterval_mixedGMonotone :
    IsQuartetMixedGMonotone unitIntervalG unitIntervalF := by
  refine ⟨fun y z w x₁ x₂ hx ↦ ?_, fun x z w y₁ y₂ hy ↦ ?_,
    fun x y w z₁ z₂ hz ↦ ?_, fun x y z w₁ w₂ hw ↦ ?_⟩
  · rw [unitIntervalG_le_iff] at hx
    change 1 / 2 + (x₁.1 - y.1 + z.1 - w.1) / 16 ≤ 1 / 2 + (x₂.1 - y.1 + z.1 - w.1) / 16
    linarith [show x₁.1 ≤ x₂.1 from hx]
  · rw [unitIntervalG_le_iff] at hy
    change 1 / 2 + (x.1 - y₂.1 + z.1 - w.1) / 16 ≤ 1 / 2 + (x.1 - y₁.1 + z.1 - w.1) / 16
    linarith [show y₁.1 ≤ y₂.1 from hy]
  · rw [unitIntervalG_le_iff] at hz
    change 1 / 2 + (x.1 - y.1 + z₁.1 - w.1) / 16 ≤ 1 / 2 + (x.1 - y.1 + z₂.1 - w.1) / 16
    linarith [show z₁.1 ≤ z₂.1 from hz]
  · rw [unitIntervalG_le_iff] at hw
    change 1 / 2 + (x.1 - y.1 + z.1 - w₂.1) / 16 ≤ 1 / 2 + (x.1 - y.1 + z.1 - w₁.1) / 16
    linarith [show w₁.1 ≤ w₂.1 from hw]

private theorem unitInterval_contr :
    ∀ ⦃x y z w u v r t : Set.Icc (0 : ℝ) 1⦄,
      unitIntervalG x ≤ unitIntervalG u → unitIntervalG v ≤ unitIntervalG y →
      unitIntervalG z ≤ unitIntervalG r → unitIntervalG t ≤ unitIntervalG w →
      dist (unitIntervalF (x, y, z, w)) (unitIntervalF (u, v, r, t)) ≤
        unitIntervalPhi ((dist (unitIntervalG x) (unitIntervalG u) +
          dist (unitIntervalG y) (unitIntervalG v) +
          dist (unitIntervalG z) (unitIntervalG r) +
          dist (unitIntervalG w) (unitIntervalG t)) / 4) := by
  intro x y z w u v r t _ _ _ _
  set s : ℝ := (dist (unitIntervalG x) (unitIntervalG u) +
    dist (unitIntervalG y) (unitIntervalG v) +
    dist (unitIntervalG z) (unitIntervalG r) +
    dist (unitIntervalG w) (unitIntervalG t)) / 4
  have hdg : ∀ a b : Set.Icc (0 : ℝ) 1, dist (unitIntervalG a) (unitIntervalG b) =
      |a.1 - b.1| / 2 := by
    intro a b
    rw [Subtype.dist_eq, Real.dist_eq]
    have hdiff : (unitIntervalG a).1 - (unitIntervalG b).1 = (a.1 - b.1) / 2 := by
      simp only [unitIntervalG]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs_eq : s = (|x.1 - u.1| + |y.1 - v.1| + |z.1 - r.1| + |w.1 - t.1|) / 8 := by
    simp only [s, hdg]; ring
  have hs_nonneg : 0 ≤ s := by rw [hs_eq]; positivity
  have habs_le1 : ∀ a b : Set.Icc (0 : ℝ) 1, |a.1 - b.1| ≤ 1 := by
    intro a b
    rw [abs_le]
    exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
  have hs_le : s ≤ 1 / 2 := by
    rw [hs_eq]
    linarith [habs_le1 x u, habs_le1 y v, habs_le1 z r, habs_le1 w t]
  have hdistF : dist (unitIntervalF (x, y, z, w)) (unitIntervalF (u, v, r, t)) ≤ s / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hdiff : (unitIntervalF (x, y, z, w)).1 - (unitIntervalF (u, v, r, t)).1 =
        ((x.1 - u.1) - (y.1 - v.1) + (z.1 - r.1) - (w.1 - t.1)) / 16 := by
      simp only [unitIntervalF]; ring
    have htri : |(x.1 - u.1) - (y.1 - v.1) + (z.1 - r.1) - (w.1 - t.1)| ≤
        |x.1 - u.1| + |y.1 - v.1| + |z.1 - r.1| + |w.1 - t.1| := by
      have ha := abs_sub (x.1 - u.1) (y.1 - v.1)
      have hb := abs_add_le ((x.1 - u.1) - (y.1 - v.1)) (z.1 - r.1)
      have hc := abs_sub ((x.1 - u.1) - (y.1 - v.1) + (z.1 - r.1)) (w.1 - t.1)
      linarith
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), hs_eq]
    linarith
  have hs_phi : s / 2 ≤ unitIntervalPhi s := by
    change s / 2 ≤ s / (s + 1)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact hdistF.trans hs_phi

private theorem unitInterval_range : Set.range unitIntervalF ⊆ Set.range unitIntervalG := by
  rintro _ ⟨⟨x, y, z, w⟩, rfl⟩
  refine ⟨⟨1 / 2 + (x.1 - y.1 + z.1 - w.1) / 8, ?_⟩, ?_⟩
  · exact ⟨by linarith [x.2.1, y.2.2, z.2.1, w.2.2],
      by linarith [x.2.2, y.2.1, z.2.2, w.2.1]⟩
  · apply Subtype.ext
    simp only [unitIntervalG, unitIntervalF]
    ring

private theorem unitIntervalG_continuous : Continuous unitIntervalG :=
  Continuous.subtype_mk
    (continuous_const.add ((continuous_subtype_val.sub continuous_const).div_const 2)) _

private theorem unitInterval_commutes : QuartetCommutes unitIntervalG unitIntervalF := by
  intro x y z w
  apply Subtype.ext
  simp only [unitIntervalG, unitIntervalF]
  ring

private theorem unitIntervalF_continuous : Continuous unitIntervalF := by
  refine Continuous.subtype_mk ?_ _
  have hc1 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
      Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
      Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.2.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hc3 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
      Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.2.2.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc4 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
      Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ p.2.2.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact continuous_const.add ((((hc1.sub hc2).add hc3).sub hc4).div_const 16)

private theorem unitInterval_orderRegular :
    CoupledMixedMonotone.IsCoupledOrderRegular (Set.Icc (0 : ℝ) 1) ∧ Monotone unitIntervalG :=
  ⟨CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular (Set.Icc (0 : ℝ) 1),
    fun a b hab ↦ (unitIntervalG_le_iff a b).mpr hab⟩

/-- Concrete non-degenerate joint-satisfiability witness on `Set.Icc (0 : ℝ) 1` demonstrating that
all hypotheses of `quartet_coincidence_exists` (including both `Continuous F` and
`IsCoupledOrderRegular ∧ Monotone g`) are jointly consistent for a non-identity `g`, a
non-constant `F`, the nonlinear control function `φ t = t / (t + 1)`, and a non-coincidence
cyclic seed `(0, 1, 0, 1)`. -/
theorem exists_nontrivial_quartet_coincidence_witness :
    ∃ (F : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
          Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (φ : ℝ → ℝ),
      g ≠ id ∧
      (∃ a b, F a ≠ F b) ∧
      IsQuartetMixedGMonotone g F ∧
      IsQuartetPhi φ ∧
      (∀ ⦃x y z w u v r t : Set.Icc (0 : ℝ) 1⦄,
        g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
        dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
          φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) +
            dist (g w) (g t)) / 4)) ∧
      Set.range F ⊆ Set.range g ∧
      Continuous g ∧
      QuartetCommutes g F ∧
      Continuous F ∧
      (CoupledMixedMonotone.IsCoupledOrderRegular (Set.Icc (0 : ℝ) 1) ∧ Monotone g) ∧
      (∃ x₀ y₀ z₀ w₀ : Set.Icc (0 : ℝ) 1,
        g x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (y₀, z₀, w₀, x₀) ≤ g y₀ ∧
        g z₀ ≤ F (z₀, w₀, x₀, y₀) ∧ F (w₀, x₀, y₀, z₀) ≤ g w₀ ∧
        ¬ IsCyclicQuartetCoincidencePoint g F (x₀, y₀, z₀, w₀)) ∧
      ∃ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        IsCyclicQuartetCoincidencePoint g F p := by
  have hseed_strict : unitIntervalG zeroI ≤ unitIntervalF (zeroI, oneI, zeroI, oneI) ∧
      unitIntervalF (oneI, zeroI, oneI, zeroI) ≤ unitIntervalG oneI ∧
      unitIntervalG zeroI ≤ unitIntervalF (zeroI, oneI, zeroI, oneI) ∧
      unitIntervalF (oneI, zeroI, oneI, zeroI) ≤ unitIntervalG oneI ∧
      ¬ IsCyclicQuartetCoincidencePoint unitIntervalG unitIntervalF
        (zeroI, oneI, zeroI, oneI) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 1 / 2 + ((0 : ℝ) - 1 / 2) / 2 ≤ 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16
      norm_num
    · change 1 / 2 + ((1 : ℝ) - 0 + 1 - 0) / 16 ≤ 1 / 2 + ((1 : ℝ) - 1 / 2) / 2
      norm_num
    · change 1 / 2 + ((0 : ℝ) - 1 / 2) / 2 ≤ 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16
      norm_num
    · change 1 / 2 + ((1 : ℝ) - 0 + 1 - 0) / 16 ≤ 1 / 2 + ((1 : ℝ) - 1 / 2) / 2
      norm_num
    · intro hco
      have hfst := congrArg Subtype.val hco.1
      simp [unitIntervalF, unitIntervalG, zeroI, oneI] at hfst
      norm_num at hfst
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have hcoin := quartet_coincidence_exists unitInterval_mixedGMonotone isQuartetPhi_ratComparison
    unitInterval_contr unitInterval_range unitIntervalG_continuous unitInterval_commutes
    (Or.inl unitIntervalF_continuous) ⟨zeroI, oneI, zeroI, oneI, hseed_strict.1, hseed_strict.2.1,
      hseed_strict.2.2.1, hseed_strict.2.2.2.1⟩
  exact ⟨unitIntervalF, unitIntervalG, unitIntervalPhi, unitIntervalG_ne_id,
    unitIntervalF_nonconst, unitInterval_mixedGMonotone, isQuartetPhi_ratComparison,
    unitInterval_contr, unitInterval_range, unitIntervalG_continuous, unitInterval_commutes,
    unitIntervalF_continuous, unitInterval_orderRegular,
    ⟨zeroI, oneI, zeroI, oneI, hseed_strict⟩, hcoin⟩

/-- Counterexample on `Set.Icc (0 : ℝ) 1` showing that for the 2-by-2 swap iteration, every lifted
sequence starting at the seed `(0, 1, 0, 1)` fails antitonicity in the second and fourth
coordinates at step `2` (`g y₁ < g y₂` and `g w₁ < g w₂`), even when `F` is continuous and mixed
`g`-monotone, `g` is continuous and monotone, `Set.range F ⊆ Set.range g`, `g` commutes with `F`,
the contraction holds for `φ t = t / (t + 1)`, and the 2-by-2 swap seeding holds. -/
theorem swap_iteration_not_antitone_on_Icc :
    ∃ (F : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
          Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (φ : ℝ → ℝ)
      (x₀ y₀ z₀ w₀ : Set.Icc (0 : ℝ) 1),
      g ≠ id ∧
      IsQuartetMixedGMonotone g F ∧
      IsQuartetPhi φ ∧
      (∀ ⦃x y z w u v r t : Set.Icc (0 : ℝ) 1⦄,
        g x ≤ g u → g v ≤ g y → g z ≤ g r → g t ≤ g w →
        dist (F (x, y, z, w)) (F (u, v, r, t)) ≤
          φ ((dist (g x) (g u) + dist (g y) (g v) + dist (g z) (g r) +
            dist (g w) (g t)) / 4)) ∧
      Set.range F ⊆ Set.range g ∧
      Continuous g ∧
      QuartetCommutes g F ∧
      Continuous F ∧
      (CoupledMixedMonotone.IsCoupledOrderRegular (Set.Icc (0 : ℝ) 1) ∧ Monotone g) ∧
      (g x₀ ≤ F (x₀, y₀, z₀, w₀) ∧ F (x₀, w₀, z₀, y₀) ≤ g y₀ ∧
        g z₀ ≤ F (z₀, y₀, x₀, w₀) ∧ F (z₀, w₀, x₀, y₀) ≤ g w₀) ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ×
          Set.Icc (0 : ℝ) 1,
        p 0 = (x₀, y₀, z₀, w₀) →
        (∀ n,
          g (p (n + 1)).1 = F (p n) ∧
          g (p (n + 1)).2.1 = F ((p n).1, (p n).2.2.2, (p n).2.2.1, (p n).2.1) ∧
          g (p (n + 1)).2.2.1 = F ((p n).2.2.1, (p n).2.1, (p n).1, (p n).2.2.2) ∧
          g (p (n + 1)).2.2.2 = F ((p n).2.2.1, (p n).2.2.2, (p n).1, (p n).2.1)) →
        g (p 1).2.1 < g (p 2).2.1 ∧ g (p 1).2.2.2 < g (p 2).2.2.2 ∧
          ¬ Antitone (fun n ↦ g (p n).2.1) ∧ ¬ Antitone (fun n ↦ g (p n).2.2.2) := by
  refine ⟨unitIntervalF, unitIntervalG, unitIntervalPhi, zeroI, oneI, zeroI, oneI,
    unitIntervalG_ne_id, unitInterval_mixedGMonotone, isQuartetPhi_ratComparison,
    unitInterval_contr, unitInterval_range, unitIntervalG_continuous, unitInterval_commutes,
    unitIntervalF_continuous, unitInterval_orderRegular, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 / 2 + ((0 : ℝ) - 1 / 2) / 2 ≤ 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16; norm_num
    · change 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16 ≤ 1 / 2 + ((1 : ℝ) - 1 / 2) / 2; norm_num
    · change 1 / 2 + ((0 : ℝ) - 1 / 2) / 2 ≤ 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16; norm_num
    · change 1 / 2 + ((0 : ℝ) - 1 + 0 - 1) / 16 ≤ 1 / 2 + ((1 : ℝ) - 1 / 2) / 2; norm_num
  · intro p hp0 hstep
    have h0 := hstep 0
    have h1 := hstep 1
    rw [hp0] at h0
    have hx1 : (p 1).1.1 = 1 / 4 := by
      have hv := congrArg Subtype.val h0.1
      simp only [unitIntervalG, unitIntervalF, zeroI, oneI] at hv
      linarith
    have hy1 : (p 1).2.1.1 = 1 / 4 := by
      have hv := congrArg Subtype.val h0.2.1
      simp only [unitIntervalG, unitIntervalF, zeroI, oneI] at hv
      linarith
    have hz1 : (p 1).2.2.1.1 = 1 / 4 := by
      have hv := congrArg Subtype.val h0.2.2.1
      simp only [unitIntervalG, unitIntervalF, zeroI, oneI] at hv
      linarith
    have hw1 : (p 1).2.2.2.1 = 1 / 4 := by
      have hv := congrArg Subtype.val h0.2.2.2
      simp only [unitIntervalG, unitIntervalF, zeroI, oneI] at hv
      linarith
    have hgy1 : (unitIntervalG (p 1).2.1).1 = 3 / 8 := by
      simp only [unitIntervalG, hy1]; norm_num
    have hgw1 : (unitIntervalG (p 1).2.2.2).1 = 3 / 8 := by
      simp only [unitIntervalG, hw1]; norm_num
    have hgy2 : (unitIntervalG (p 2).2.1).1 = 1 / 2 := by
      have hv := congrArg Subtype.val h1.2.1
      simp only [unitIntervalF, hx1, hy1, hz1, hw1] at hv
      linarith
    have hgw2 : (unitIntervalG (p 2).2.2.2).1 = 1 / 2 := by
      have hv := congrArg Subtype.val h1.2.2.2
      simp only [unitIntervalF, hx1, hy1, hz1, hw1] at hv
      linarith
    have hlt_y : unitIntervalG (p 1).2.1 < unitIntervalG (p 2).2.1 := by
      change (unitIntervalG (p 1).2.1).1 < (unitIntervalG (p 2).2.1).1
      linarith
    have hlt_w : unitIntervalG (p 1).2.2.2 < unitIntervalG (p 2).2.2.2 := by
      change (unitIntervalG (p 1).2.2.2).1 < (unitIntervalG (p 2).2.2.2).1
      linarith
    refine ⟨hlt_y, hlt_w, ?_, ?_⟩
    · intro hanti
      exact absurd (hanti (by omega : (1 : ℕ) ≤ 2)) (not_le_of_gt hlt_y)
    · intro hanti
      exact absurd (hanti (by omega : (1 : ℕ) ≤ 2)) (not_le_of_gt hlt_w)

end NonVacuityAndCounterexample

end Papers.arxiv_1106_5472
