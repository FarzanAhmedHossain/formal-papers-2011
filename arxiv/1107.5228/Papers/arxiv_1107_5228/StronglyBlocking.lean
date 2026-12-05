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

public import Papers.arxiv_1107_5228.Basic
public import Papers.arxiv_1107_5228.DynamicsDefs

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Compatibility, Light-Cone Walls, and Strongly Blocking Words

This module formalizes `n`-compatibility for uniform-radius non-uniform cellular automata,
light-cone wall propagation, Kůrka's ultimate-periodicity characterization of equicontinuous
cellular automata, and canonical wall simulation for strongly blocking words under standard Lean
axioms.

## Main declarations

* **`n`-compatibility**: `IsNCompatible`, `isNCompatible_def`, `isNCompatible_iff`.
* **Light-cone propagation and shift invariance**: `two_walls_agrees`,
  `rnuCA_iterate_apply_congr_of_le`, `isStronglyBlockingWord_agrees_on_shift`,
  `two_walls_agrees_across`, `iterate_eq_ca_on_interior`.
* **Equicontinuity, blocking words, and canonical wall simulation**:
  `ca_equicontinuous_iff_isUltimatelyPeriodic`, `isAlmostEquicontinuous_of_agrees_on_cylinders`,
  `ca_isAlmostEquicontinuous_of_isBlockingWord`, `isStronglyBlockingWord_agrees_across_rules`.

## Source correspondence

Corresponds to Section 6 (lines 986–1082) of `latajou.tex`
(`arXiv:1107.5228v1`):

* `n`-compatible `rν-CA`: `IsNCompatible`.
* Strongly `s`-blocking word translation, wall simulation, and light-cone propagation:
  `two_walls_agrees`, `isStronglyBlockingWord_agrees_on_shift`, `two_walls_agrees_across`,
  `isStronglyBlockingWord_agrees_across_rules`, `iterate_eq_ca_on_interior`.
* Classical CA equicontinuity and blocking-word background:
  `ca_equicontinuous_iff_isUltimatelyPeriodic`, `ca_isAlmostEquicontinuous_of_isBlockingWord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### `n`-compatibility for `rν-CA` -/

section NCompatibility

/-- An `rν-CA` `H` of radius `f.radius` is `n`-compatible with a local rule `f` if arbitrarily far
to the right and to the left of the origin there are intervals of length `n` on which `H` applies
`f`. -/
def IsNCompatible {A : Type*} (H : NonUniformCA A) (n : ℕ) (f : LocalRule A) : Prop :=
  IsRNUCAWith H f.radius ∧
    ∀ k : ℕ, ∃ k₁ k₂ : ℤ, (k : ℤ) < k₁ ∧ k₂ < -(k : ℤ) ∧
      (∀ i : ℤ, k₁ ≤ i → i < k₁ + (n : ℤ) → H.localRule i = f) ∧
      (∀ i : ℤ, k₂ ≤ i → i < k₂ + (n : ℤ) → H.localRule i = f)

/-- Definitional expansion of `IsNCompatible`. -/
theorem isNCompatible_def {A : Type*} (H : NonUniformCA A) (n : ℕ) (f : LocalRule A) :
    IsNCompatible H n f =
      (IsRNUCAWith H f.radius ∧
        ∀ k : ℕ, ∃ k₁ k₂ : ℤ, (k : ℤ) < k₁ ∧ k₂ < -(k : ℤ) ∧
          (∀ i : ℤ, k₁ ≤ i → i < k₁ + (n : ℤ) → H.localRule i = f) ∧
          (∀ i : ℤ, k₂ ≤ i → i < k₂ + (n : ℤ) → H.localRule i = f)) := rfl

/-- Characterization of `IsNCompatible H n f`. -/
@[simp, grind =]
theorem isNCompatible_iff {A : Type*} {H : NonUniformCA A} {n : ℕ} {f : LocalRule A} :
    IsNCompatible H n f ↔
      IsRNUCAWith H f.radius ∧
        ∀ k : ℕ, ∃ k₁ k₂ : ℤ, (k : ℤ) < k₁ ∧ k₂ < -(k : ℤ) ∧
          (∀ i : ℤ, k₁ ≤ i → i < k₁ + (n : ℤ) → H.localRule i = f) ∧
          (∀ i : ℤ, k₂ ≤ i → i < k₂ + (n : ℤ) → H.localRule i = f) := Iff.rfl

end NCompatibility

/-! ### Light-cone propagation, shift invariance, and canonical wall simulation -/

section LightConeAndShift

/-- If `H` is an `rν-CA` of uniform radius `r`, `x` and `y` agree initially on `[a, b + r)`, and
for every step `t : ℕ` their `H`-iterates agree on the left wall `[a, a + r)` and the right wall
`[b, b + r)`, then their `H`-iterates agree on `[a, b + r)` for all `t : ℕ`. -/
theorem two_walls_agrees {A : Type*} {H : NonUniformCA A} {r : ℕ} (hH : IsRNUCAWith H r)
    {x y : ℤ → A} {a b : ℤ}
    (h0 : ∀ i : ℤ, a ≤ i → i < b + (r : ℤ) → x i = y i)
    (hL : ∀ t : ℕ, ∀ i : ℤ, a ≤ i → i < a + (r : ℤ) →
      H.globalRule^[t] x i = H.globalRule^[t] y i)
    (hR : ∀ t : ℕ, ∀ i : ℤ, b ≤ i → i < b + (r : ℤ) →
      H.globalRule^[t] x i = H.globalRule^[t] y i) :
    ∀ t : ℕ, ∀ i : ℤ, a ≤ i → i < b + (r : ℤ) →
      H.globalRule^[t] x i = H.globalRule^[t] y i := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i ha hb
    by_cases h1 : i < a + (r : ℤ)
    · exact hL (t + 1) i ha h1
    · by_cases h2 : b ≤ i
      · exact hR (t + 1) i h2 hb
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine H.globalRule_apply_congr fun j hj ↦ ?_
        rw [Finset.mem_Icc, isRNUCAWith_iff.mp hH i] at hj
        exact ih j (by omega) (by omega)

/-- Light-cone congruence for `H.globalRule^[t]` when all local radii are bounded by `r`. -/
theorem rnuCA_iterate_apply_congr_of_le {A : Type*} (H : NonUniformCA A) (r : ℕ)
    (hH : ∀ i : ℤ, (H.localRule i).radius ≤ r) (t : ℕ) {x y : ℤ → A} {i : ℤ}
    (h : ∀ j : ℤ, i - ((t * r : ℕ) : ℤ) ≤ j → j ≤ i + ((t * r : ℕ) : ℤ) → x j = y j) :
    H.globalRule^[t] x i = H.globalRule^[t] y i := by
  induction t generalizing i with
  | zero => exact h i (by simp) (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hr : ((H.localRule i).radius : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr (hH i)
    have hmul : (((t + 1) * r : ℕ) : ℤ) = ((t * r : ℕ) : ℤ) + (r : ℤ) := by push_cast; ring
    refine H.globalRule_apply_congr fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact ih fun m hm1 hm2 ↦ h m (by omega) (by omega)

private def shiftNonUniformCA {A : Type*} (H : NonUniformCA A) (k : ℤ) : NonUniformCA A where
  localRule i := H.localRule (i + k)

private lemma shiftNonUniformCA_localRule_of_eq {A : Type*} {H : NonUniformCA A} {l : ℕ}
    {f : LocalRule A} {k : ℤ} (hloc : ∀ j : Fin l, H.localRule (k + (j.1 : ℤ)) = f) :
    ∀ i : Fin l, (shiftNonUniformCA H k).localRule (i.1 : ℤ) = f := fun i ↦ by
  simpa only [shiftNonUniformCA, add_comm (i.1 : ℤ) k] using hloc i

private lemma shiftNonUniformCA_semiconj {A : Type*} [TopologicalSpace A]
    (H : NonUniformCA A) (k : ℤ) :
    Function.Semiconj (⇑(Dynamics.twoSidedShift A ^ k))
      H.globalRule (shiftNonUniformCA H k).globalRule := fun x ↦ by
  funext i
  simp only [NonUniformCA.globalRule_apply, shiftNonUniformCA, Dynamics.twoSidedShift_zpow_apply]
  congr 1; funext m
  simp only [Dynamics.twoSidedWindow_apply, Dynamics.twoSidedShift_zpow_apply]
  exact congrArg x (by omega)

private lemma shiftNonUniformCA_iterate {A : Type*} [TopologicalSpace A]
    (H : NonUniformCA A) (k : ℤ) (t : ℕ) (x : ℤ → A) (i : ℤ) :
    (shiftNonUniformCA H k).globalRule^[t] ((Dynamics.twoSidedShift A ^ k) x) i =
      H.globalRule^[t] x (i + k) := by
  simpa only [Dynamics.twoSidedShift_zpow_apply] using
    (congrFun ((shiftNonUniformCA_semiconj H k).iterate_right t x) i).symm

private lemma twoSidedShift_zpow_mem_cylinder_zero {A : Type*} [TopologicalSpace A]
    {l : ℕ} {u : Fin l → A} {k : ℤ} {x : ℤ → A} (hx : x ∈ cylinder u k) :
    (Dynamics.twoSidedShift A ^ k) x ∈ cylinder u 0 := by
  rw [mem_cylinder_iff] at hx ⊢
  intro j
  simpa only [Dynamics.twoSidedShift_zpow_apply, zero_add, add_comm (j.1 : ℤ) k] using hx j

/-- Shifted blocking property of a strongly `s`-blocking word `u : Fin l → A` placed at any site
`k : ℤ`. -/
theorem isStronglyBlockingWord_agrees_on_shift {A : Type*} [TopologicalSpace A]
    {f : LocalRule A} {l s : ℕ} {u : Fin l → A} (hu : IsStronglyBlockingWord f s u) :
    0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
      ∀ (H : NonUniformCA A) (k : ℤ), (∀ j : Fin l, H.localRule (k + (j.1 : ℤ)) = f) →
        ∀ x y : ℤ → A, x ∈ cylinder u k → y ∈ cylinder u k →
          ∀ t : ℕ, ∀ j : Fin s,
            H.globalRule^[t] x (k + (d : ℤ) + (j.1 : ℤ)) =
              H.globalRule^[t] y (k + (d : ℤ) + (j.1 : ℤ)) := by
  obtain ⟨hs, hsl, d, hdl, hblock⟩ := hu
  refine ⟨hs, hsl, d, hdl, fun H k hloc x y hx hy t j ↦ ?_⟩
  have heq := hblock (shiftNonUniformCA H k) (shiftNonUniformCA_localRule_of_eq hloc)
    ((Dynamics.twoSidedShift A ^ k) x) ((Dynamics.twoSidedShift A ^ k) y)
    (twoSidedShift_zpow_mem_cylinder_zero hx) (twoSidedShift_zpow_mem_cylinder_zero hy) t j
  rw [shiftNonUniformCA_iterate, shiftNonUniformCA_iterate] at heq
  have hidx : (d : ℤ) + (j.1 : ℤ) + k = k + (d : ℤ) + (j.1 : ℤ) := by omega
  rwa [hidx] at heq

private lemma isBlockingWord_agrees_on_shift {A : Type*} [TopologicalSpace A]
    {f : LocalRule A} {l s : ℕ} {u : Fin l → A} (hu : IsBlockingWord (caGlobalRule f) s u) :
    0 < s ∧ s ≤ l ∧ ∃ d : ℕ, d + s ≤ l ∧
      ∀ (k : ℤ) (x y : ℤ → A), x ∈ cylinder u k → y ∈ cylinder u k →
        ∀ t : ℕ, ∀ j : Fin s,
          (caGlobalRule f)^[t] x (k + (d : ℤ) + (j.1 : ℤ)) =
            (caGlobalRule f)^[t] y (k + (d : ℤ) + (j.1 : ℤ)) := by
  obtain ⟨hs, hsl, d, hdl, hblock⟩ := hu
  refine ⟨hs, hsl, d, hdl, fun k x y hx hy t j ↦ ?_⟩
  have heq := hblock ((Dynamics.twoSidedShift A ^ k) x) ((Dynamics.twoSidedShift A ^ k) y)
    (twoSidedShift_zpow_mem_cylinder_zero hx) (twoSidedShift_zpow_mem_cylinder_zero hy) t j
  rw [caGlobalRule_def, Dynamics.twoSidedCA_iterate_twoSidedShift_zpow,
    Dynamics.twoSidedCA_iterate_twoSidedShift_zpow] at heq
  simp only [Dynamics.twoSidedShift_zpow_apply] at heq
  have hidx : (d : ℤ) + (j.1 : ℤ) + k = k + (d : ℤ) + (j.1 : ℤ) := by omega
  rwa [hidx] at heq

private lemma iterate_mul_add_eq_of_iterate_add_eq {α : Type*} {G : α → α} {p q : ℕ} {z : α}
    (hpq : G^[p + q] z = G^[q] z) (m : ℕ) :
    G^[m * p + q] z = G^[q] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1) * p + q = m * p + (p + q) := by ring
    rw [h1, Function.iterate_add_apply, hpq, ← Function.iterate_add_apply, ih]

private lemma exists_le_add_iterate_eq {α : Type*} {G : α → α} {p q : ℕ} (hp : 0 < p)
    (hpq : ∀ x : α, G^[p + q] x = G^[q] x) (n : ℕ) :
    ∃ m ≤ p + q, ∀ x : α, G^[n] x = G^[m] x := by
  by_cases hnq : n < q
  · exact ⟨n, by omega, fun _ ↦ rfl⟩
  · refine ⟨(n - q) % p + q, by have := Nat.mod_lt (n - q) hp; omega, fun x ↦ ?_⟩
    have hn : n = (n - q) % p + ((n - q) / p * p + q) := by
      have hdm := Nat.div_add_mod (n - q) p
      rw [Nat.mul_comm] at hdm; omega
    conv_lhs => rw [hn]
    rw [Function.iterate_add_apply, iterate_mul_add_eq_of_iterate_add_eq (hpq x),
      ← Function.iterate_add_apply]

private def perWord {A : Type*} (m : ℕ) (u : Fin (2 * m + 1) → A) (j : ℤ) : A :=
  u ⟨((j + (m : ℤ)) % ((2 * m + 1 : ℕ) : ℤ)).natAbs, by
    have hL : (0 : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by positivity
    have h1 : 0 ≤ (j + (m : ℤ)) % ((2 * m + 1 : ℕ) : ℤ) := Int.emod_nonneg _ hL.ne'
    have h2 : (j + (m : ℤ)) % ((2 * m + 1 : ℕ) : ℤ) < ((2 * m + 1 : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hL
    omega⟩

private lemma perWord_apply_of_abs_le {A : Type*} (m : ℕ) (u : Fin (2 * m + 1) → A) {j : ℤ}
    (hj : |j| ≤ (m : ℤ)) :
    perWord m u j = u ⟨(j + (m : ℤ)).natAbs, by rw [abs_le] at hj; omega⟩ := by
  rw [abs_le] at hj
  simp only [perWord]
  congr 1; ext; dsimp only
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

private lemma perWord_add_period {A : Type*} (m : ℕ) (u : Fin (2 * m + 1) → A) (j : ℤ) :
    perWord m u (j + ((2 * m + 1 : ℕ) : ℤ)) = perWord m u j := by
  simp only [perWord]
  congr 1; ext; dsimp only
  have heq : j + ((2 * m + 1 : ℕ) : ℤ) + (m : ℤ) =
      (j + (m : ℤ)) + ((2 * m + 1 : ℕ) : ℤ) := by ring
  rw [heq, Int.add_emod_right]

private lemma eq_of_add_period_eq_on_fin {A : Type*} (L : ℕ) (hL : 0 < L) {y₁ y₂ : ℤ → A}
    (hy₁ : ∀ j : ℤ, y₁ (j + (L : ℤ)) = y₁ j) (hy₂ : ∀ j : ℤ, y₂ (j + (L : ℤ)) = y₂ j)
    (hfin : ∀ k : Fin L, y₁ (k.1 : ℤ) = y₂ (k.1 : ℤ)) : y₁ = y₂ := by
  have hstep : ∀ (y : ℤ → A), (∀ j : ℤ, y (j + (L : ℤ)) = y j) →
      ∀ (r q : ℤ), y (r + (L : ℤ) * q) = y r := by
    intro y hy r q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      have heq : r + (L : ℤ) * ((q : ℤ) + 1) = (r + (L : ℤ) * (q : ℤ)) + (L : ℤ) := by ring
      rw [heq, hy, ih]
    | pred q ih =>
      have heq : r + (L : ℤ) * (-(q : ℤ) - 1) + (L : ℤ) = r + (L : ℤ) * -(q : ℤ) := by ring
      rw [← hy (r + (L : ℤ) * (-(q : ℤ) - 1)), heq, ih]
  funext j
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hrem_nonneg : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j hLpos.ne'
  have hrem_lt : j % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j hLpos
  have hdivmod : j % (L : ℤ) + (L : ℤ) * (j / (L : ℤ)) = j := Int.emod_add_mul_ediv j (L : ℤ)
  have hk : ((⟨(j % (L : ℤ)).natAbs, by omega⟩ : Fin L).1 : ℤ) = j % (L : ℤ) := by
    dsimp only; omega
  rw [← hdivmod, hstep y₁ hy₁, hstep y₂ hy₂, ← hk]
  exact hfin ⟨(j % (L : ℤ)).natAbs, by omega⟩

/-- Kůrka's theorem characterizing equicontinuity of a cellular automaton over a finite discrete
alphabet by ultimate periodicity of its global transition map. -/
theorem ca_equicontinuous_iff_isUltimatelyPeriodic {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (f : LocalRule A) :
    let _ := cantorMetricSpace A
    IsEquicontinuous (caGlobalRule f) ↔ IsUltimatelyPeriodic (caGlobalRule f) := by
  let _ := cantorMetricSpace A
  let _ := Fintype.ofFinite A
  dsimp only
  rw [isEquicontinuous_iff, isUltimatelyPeriodic_iff]
  refine ⟨fun heq ↦ ?_, fun ⟨p, q, hp, hpq⟩ ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hdist⟩ := heq 1 zero_lt_one
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
    have hagree : ∀ y₁ y₂ : ℤ → A, (∀ j : ℤ, |j| ≤ (m : ℤ) → y₁ j = y₂ j) →
        ∀ n : ℕ, (caGlobalRule f)^[n] y₁ 0 = (caGlobalRule f)^[n] y₂ 0 := by
      intro y₁ y₂ hy n
      have hd1 : dist y₁ y₂ < δ := by
        rw [cantorMetricSpace_dist]
        exact (cantorDist_lt_pow_half_iff.mpr hy).trans hm
      have hd2 : dist ((caGlobalRule f)^[n] y₁) ((caGlobalRule f)^[n] y₂) < (1 / 2 : ℝ) ^ 0 := by
        simpa only [pow_zero] using hdist y₁ y₂ hd1 n
      rw [cantorMetricSpace_dist] at hd2
      exact cantorDist_lt_pow_half_iff.mp hd2 0 (by simp)
    have hper_word : ∀ u : Fin (2 * m + 1) → A,
        ∃ pu qu : ℕ, 0 < pu ∧
          (caGlobalRule f)^[pu + qu] (perWord m u) = (caGlobalRule f)^[qu] (perWord m u) := by
      intro u
      let φ : ℕ → (Fin (2 * m + 1) → A) :=
        fun n k ↦ (caGlobalRule f)^[n] (perWord m u) (k.1 : ℤ)
      obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite φ
      have hshift_eq : ∀ n : ℕ, ∀ j : ℤ,
          (caGlobalRule f)^[n] (perWord m u) (j + ((2 * m + 1 : ℕ) : ℤ)) =
            (caGlobalRule f)^[n] (perWord m u) j := by
        intro n j
        have h1 : (Dynamics.twoSidedShift A ^ ((2 * m + 1 : ℕ) : ℤ)) (perWord m u) =
            perWord m u := funext fun s ↦ by
          rw [Dynamics.twoSidedShift_zpow_apply, perWord_add_period]
        have h2 : (Dynamics.twoSidedShift A ^ ((2 * m + 1 : ℕ) : ℤ))
            ((caGlobalRule f)^[n] (perWord m u)) =
            (caGlobalRule f)^[n] (perWord m u) := by
          rw [caGlobalRule_def, ← Dynamics.twoSidedCA_iterate_twoSidedShift_zpow]
          exact congrArg ((caGlobalRule f)^[n]) h1
        simpa only [Dynamics.twoSidedShift_zpow_apply] using congrFun h2 j
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨b - a, a, by omega, ?_⟩
        have hba : b - a + a = b := by omega
        rw [hba]
        exact eq_of_add_period_eq_on_fin (2 * m + 1) (by omega)
          (hshift_eq b) (hshift_eq a) (fun k ↦ (congrFun hfab k).symm)
      · refine ⟨a - b, b, by omega, ?_⟩
        have hab' : a - b + b = a := by omega
        rw [hab']
        exact eq_of_add_period_eq_on_fin (2 * m + 1) (by omega)
          (hshift_eq a) (hshift_eq b) (fun k ↦ congrFun hfab k)
    choose pu qu hpu hpqu using hper_word
    let q : ℕ := Finset.univ.sup qu
    let p : ℕ := ∏ u : Fin (2 * m + 1) → A, pu u
    refine ⟨p, q, Finset.prod_pos fun u _ ↦ hpu u, fun x ↦ funext fun i ↦ ?_⟩
    let u : Fin (2 * m + 1) → A := fun k ↦ x (i - (m : ℤ) + (k.1 : ℤ))
    have hshift_agree : ∀ j : ℤ, |j| ≤ (m : ℤ) →
        ((Dynamics.twoSidedShift A ^ i) x) j = perWord m u j := by
      intro j hj
      rw [Dynamics.twoSidedShift_zpow_apply, perWord_apply_of_abs_le m u hj]
      rw [abs_le] at hj; dsimp only [u]
      exact congrArg x (by omega)
    have h1 : (caGlobalRule f)^[p + q] x i = (caGlobalRule f)^[p + q] (perWord m u) 0 := by
      have hsem := congrFun (Dynamics.twoSidedCA_iterate_twoSidedShift_zpow
        f.radius f.rule (p + q) i x) 0
      rw [Dynamics.twoSidedShift_zpow_apply, zero_add] at hsem
      exact hsem.symm.trans (hagree _ _ hshift_agree (p + q))
    have h2 : (caGlobalRule f)^[q] x i = (caGlobalRule f)^[q] (perWord m u) 0 := by
      have hsem := congrFun (Dynamics.twoSidedCA_iterate_twoSidedShift_zpow
        f.radius f.rule q i x) 0
      rw [Dynamics.twoSidedShift_zpow_apply, zero_add] at hsem
      exact hsem.symm.trans (hagree _ _ hshift_agree q)
    have hdvd : pu u ∣ p := Finset.dvd_prod_of_mem pu (Finset.mem_univ u)
    obtain ⟨c, hc⟩ := hdvd
    have hle : qu u ≤ q := Finset.le_sup (Finset.mem_univ u)
    have hpq_u : (caGlobalRule f)^[p + q] (perWord m u) = (caGlobalRule f)^[q] (perWord m u) := by
      have hdecomp : p + q = (q - qu u) + (c * pu u + qu u) := by
        rw [hc, Nat.mul_comm (pu u) c]; omega
      rw [hdecomp, Function.iterate_add_apply,
        iterate_mul_add_eq_of_iterate_add_eq (hpqu u) c, ← Function.iterate_add_apply]
      have hqeq : (q - qu u) + qu u = q := by omega
      rw [hqeq]
    rw [h1, h2, hpq_u]
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    let M : ℕ := N + (p + q) * f.radius
    refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun x y hxy n ↦ ?_⟩
    rw [cantorMetricSpace_dist] at hxy ⊢
    have hxy' := cantorDist_lt_pow_half_iff.mp hxy
    obtain ⟨m, hm_le, hm_eq⟩ := exists_le_add_iterate_eq (by omega) hpq n
    rw [hm_eq x, hm_eq y]
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hN
    let H : NonUniformCA A := ⟨fun _ ↦ f⟩
    change H.globalRule^[m] x i = H.globalRule^[m] y i
    refine rnuCA_iterate_apply_congr_of_le H f.radius (fun _ ↦ le_rfl) m fun j hj1 hj2 ↦ hxy' j ?_
    rw [abs_le] at hi ⊢
    have hmul : ((m * f.radius : ℕ) : ℤ) ≤ (((p + q) * f.radius : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right f.radius hm_le)
    have hM : (M : ℤ) = (N : ℤ) + (((p + q) * f.radius : ℕ) : ℤ) := by push_cast [M]; rfl
    omega

private lemma completeSpace_cantor (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    @CompleteSpace (ℤ → A) (cantorMetricSpace A).toUniformSpace := by
  let _ := cantorMetricSpace A
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hconv : ∀ i : ℤ, ∃ N : ℕ, ∀ n ≥ N, x n i = x N i := by
    intro i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ((1 / 2 : ℝ) ^ i.natAbs) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have hle := pow_half_natAbs_le_cantorDist hne
    rw [← cantorMetricSpace_dist] at hle
    exact (hle.trans_lt (hN n hn N le_rfl)).false
  choose N hN using hconv
  refine ⟨fun i ↦ x (N i) i, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨(Finset.Icc (-(K : ℤ)) (K : ℤ)).sup N, fun n hn ↦ ?_⟩
  rw [cantorMetricSpace_dist]
  refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hK
  exact hN i n ((Finset.le_sup (Finset.mem_Icc.mpr (abs_le.mp hi))).trans hn)

/-- Baire-category criterion: if arbitrarily far to the right and left there exist cylinder
positions at which `u` blocks a column of width `r` (`0 < r`) for an `rν-CA` `H`, then `H` is
almost equicontinuous. -/
theorem isAlmostEquicontinuous_of_agrees_on_cylinders {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (H : NonUniformCA A) (r : ℕ) (hr : 0 < r) (hH : IsRNUCAWith H r)
    (l : ℕ) (u : Fin l → A) (d : ℕ) (hdl : d + r ≤ l)
    (hwall : ∀ k : ℕ, ∃ k₁ k₂ : ℤ, ((k + l : ℕ) : ℤ) < k₁ ∧ k₂ < -((k + l : ℕ) : ℤ) ∧
      (∀ x y : ℤ → A, x ∈ cylinder u k₁ → y ∈ cylinder u k₁ →
        ∀ t : ℕ, ∀ j : Fin r,
          H.globalRule^[t] x (k₁ + (d : ℤ) + (j.1 : ℤ)) =
            H.globalRule^[t] y (k₁ + (d : ℤ) + (j.1 : ℤ))) ∧
      (∀ x y : ℤ → A, x ∈ cylinder u k₂ → y ∈ cylinder u k₂ →
        ∀ t : ℕ, ∀ j : Fin r,
          H.globalRule^[t] x (k₂ + (d : ℤ) + (j.1 : ℤ)) =
            H.globalRule^[t] y (k₂ + (d : ℤ) + (j.1 : ℤ)))) :
    let _ := cantorMetricSpace A
    IsAlmostEquicontinuous H.globalRule := by
  let _ := cantorMetricSpace A
  have _ : CompleteSpace (ℤ → A) := completeSpace_cantor A
  have _ : BaireSpace (ℤ → A) := inferInstance
  dsimp only; rw [isAlmostEquicontinuous_iff]
  let WallAt : ℤ → Prop := fun k ↦
    ∀ x y : ℤ → A, x ∈ cylinder u k → y ∈ cylinder u k →
      ∀ t : ℕ, ∀ j : Fin r,
        H.globalRule^[t] x (k + (d : ℤ) + (j.1 : ℤ)) =
          H.globalRule^[t] y (k + (d : ℤ) + (j.1 : ℤ))
  let T : ℕ → Set (ℤ → A) := fun k ↦
    { x : ℤ → A | ∃ k₁ k₂ : ℤ, ((k + l : ℕ) : ℤ) < k₁ ∧ k₂ < -((k + l : ℕ) : ℤ) ∧
      (WallAt k₁ ∧ WallAt k₂) ∧ x ∈ cylinder u k₁ ∧ x ∈ cylinder u k₂ }
  have hT_open : ∀ k : ℕ, IsOpen (T k) := fun k ↦ by
    have heq : T k = ⋃ (k₁ : ℤ) (_ : ((k + l : ℕ) : ℤ) < k₁) (k₂ : ℤ)
        (_ : k₂ < -((k + l : ℕ) : ℤ)) (_ : WallAt k₁ ∧ WallAt k₂),
        cylinder u k₁ ∩ cylinder u k₂ := by
      ext x
      simp only [T, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨k₁, k₂, h1, h2, hw, hx1, hx2⟩ ↦ ⟨k₁, h1, k₂, h2, hw, hx1, hx2⟩,
        fun ⟨k₁, h1, k₂, h2, hw, hx1, hx2⟩ ↦ ⟨k₁, k₂, h1, h2, hw, hx1, hx2⟩⟩
    rw [heq]
    exact isOpen_iUnion fun k₁ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun k₂ ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
        (isOpen_cylinder u k₁).inter (isOpen_cylinder u k₂)
  have hT_dense : ∀ k : ℕ, Dense (T k) := fun k ↦ by
    refine dense_iff_inter_open.mpr fun U hU ⟨z, hz⟩ ↦ ?_
    obtain ⟨F, v, hv, hFU⟩ := isOpen_pi_iff.mp hU z hz
    obtain ⟨k₁, k₂, hk₁, hk₂, hw₁, hw₂⟩ := hwall (max (k + l) (F.sup Int.natAbs))
    let x : ℤ → A := fun i ↦
      if h1 : k₁ ≤ i ∧ i < k₁ + (l : ℤ) then u ⟨(i - k₁).natAbs, by omega⟩
      else if h2 : k₂ ≤ i ∧ i < k₂ + (l : ℤ) then u ⟨(i - k₂).natAbs, by omega⟩
      else z i
    have hxU : x ∈ U := hFU fun i hiF ↦ by
      have hi_le : i.natAbs ≤ F.sup Int.natAbs := Finset.le_sup hiF
      have h1 : ¬ (k₁ ≤ i ∧ i < k₁ + (l : ℤ)) := by omega
      have h2 : ¬ (k₂ ≤ i ∧ i < k₂ + (l : ℤ)) := by omega
      have hxi : x i = z i := by dsimp only [x]; rw [dite_eq_right h1, dite_eq_right h2]
      rw [hxi]; exact (hv i hiF).2
    have hxk₁ : x ∈ cylinder u k₁ := mem_cylinder_iff.mpr fun j ↦ by
      have h1 : k₁ ≤ k₁ + (j.1 : ℤ) ∧ k₁ + (j.1 : ℤ) < k₁ + (l : ℤ) := by omega
      simp only [x, dite_eq_left h1]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    have hxk₂ : x ∈ cylinder u k₂ := mem_cylinder_iff.mpr fun j ↦ by
      have h1 : ¬ (k₁ ≤ k₂ + (j.1 : ℤ) ∧ k₂ + (j.1 : ℤ) < k₁ + (l : ℤ)) := by omega
      have h2 : k₂ ≤ k₂ + (j.1 : ℤ) ∧ k₂ + (j.1 : ℤ) < k₂ + (l : ℤ) := by omega
      simp only [x, dite_eq_right h1, dite_eq_left h2]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    exact ⟨x, hxU, k₁, k₂, by omega, by omega, ⟨hw₁, hw₂⟩, hxk₁, hxk₂⟩
  have hsub : (⋂ k : ℕ, T k) ⊆ equicontinuityPts H.globalRule := fun x hx ↦ by
    rw [mem_equicontinuityPts_iff, isEquicontinuityPt_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    obtain ⟨k₁, k₂, hk₁_gt, hk₂_lt, ⟨hw₁, hw₂⟩, hxk₁, hxk₂⟩ := Set.mem_iInter.mp hx k
    let M : ℕ := (max (-k₂) (k₁ + (l : ℤ))).natAbs
    refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun y hy t ↦ ?_⟩
    rw [cantorMetricSpace_dist] at hy ⊢
    have hy' := cantorDist_lt_pow_half_iff.mp hy
    have hy_interval : ∀ i : ℤ, k₂ ≤ i → i < k₁ + (l : ℤ) → y i = x i :=
      fun i hi1 hi2 ↦ hy' i (by rw [abs_le]; omega)
    have hyk₁ : y ∈ cylinder u k₁ := mem_cylinder_iff.mpr fun j ↦
      (hy_interval _ (by omega) (by omega)).trans (mem_cylinder_iff.mp hxk₁ j)
    have hyk₂ : y ∈ cylinder u k₂ := mem_cylinder_iff.mpr fun j ↦
      (hy_interval _ (by omega) (by omega)).trans (mem_cylinder_iff.mp hxk₂ j)
    have hwalls : ∀ t' : ℕ, ∀ i : ℤ, k₂ + (d : ℤ) ≤ i → i < k₁ + (d : ℤ) + (r : ℤ) →
        H.globalRule^[t'] y i = H.globalRule^[t'] x i := by
      refine two_walls_agrees hH (fun i hi1 hi2 ↦ hy_interval i (by omega) (by omega))
        (fun t' i hi1 hi2 ↦ ?_) (fun t' i hi1 hi2 ↦ ?_)
      · have hij : i = k₂ + (d : ℤ) + ((⟨(i - (k₂ + (d : ℤ))).natAbs, by omega⟩ : Fin r).1 : ℤ) :=
          by dsimp only; omega
        rw [hij]; exact hw₂ y x hyk₂ hxk₂ t' ⟨(i - (k₂ + (d : ℤ))).natAbs, by omega⟩
      · have hij : i = k₁ + (d : ℤ) + ((⟨(i - (k₁ + (d : ℤ))).natAbs, by omega⟩ : Fin r).1 : ℤ) :=
          by dsimp only; omega
        rw [hij]; exact hw₁ y x hyk₁ hxk₁ t' ⟨(i - (k₁ + (d : ℤ))).natAbs, by omega⟩
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hk
    rw [abs_le] at hi; exact hwalls t i (by omega) (by omega)
  exact Filter.mem_of_superset
    (residual_of_dense_Gδ (.iInter_of_isOpen hT_open) (dense_iInter_of_isOpen hT_open hT_dense))
    hsub

/-- Any cellular automaton over a discrete alphabet admitting an `f.radius`-blocking word
(`0 < f.radius`) is almost equicontinuous. -/
theorem ca_isAlmostEquicontinuous_of_isBlockingWord {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (f : LocalRule A) (hf : 0 < f.radius)
    (hblock : ∃ l : ℕ, ∃ u : Fin l → A, IsBlockingWord (caGlobalRule f) f.radius u) :
    let _ := cantorMetricSpace A
    IsAlmostEquicontinuous (caGlobalRule f) := by
  obtain ⟨l, u, hu⟩ := hblock
  obtain ⟨_, _, d, hdl, hshift⟩ := isBlockingWord_agrees_on_shift hu
  let H : NonUniformCA A := ⟨fun _ ↦ f⟩
  change let _ := cantorMetricSpace A; IsAlmostEquicontinuous H.globalRule
  refine isAlmostEquicontinuous_of_agrees_on_cylinders H f.radius hf (fun _ ↦ rfl) l u d hdl
    fun k ↦ ⟨((k + l + 1 : ℕ) : ℤ), -((k + l + 1 : ℕ) : ℤ), by omega, by omega,
      fun x y hx hy t j ↦ hshift _ x y hx hy t j,
      fun x y hx hy t j ↦ hshift _ x y hx hy t j⟩

/-- Cross-automaton two-wall light-cone propagation: if `H₁` and `H₂` share the same radius-`r`
local rules on `[a + r, b)` and agree on the walls `[a, a + r)` and `[b, b + r)` for all steps,
then their iterates agree on `[a, b + r)` whenever `x₁` and `x₂` agree initially on `[a, b + r)`.
-/
theorem two_walls_agrees_across {A : Type*} {H₁ H₂ : NonUniformCA A} {r : ℕ}
    {x₁ x₂ : ℤ → A} {a b : ℤ}
    (hloc : ∀ i : ℤ, a + (r : ℤ) ≤ i → i < b →
      H₁.localRule i = H₂.localRule i ∧ (H₁.localRule i).radius = r)
    (h0 : ∀ i : ℤ, a ≤ i → i < b + (r : ℤ) → x₁ i = x₂ i)
    (hL : ∀ t : ℕ, ∀ i : ℤ, a ≤ i → i < a + (r : ℤ) →
      H₁.globalRule^[t] x₁ i = H₂.globalRule^[t] x₂ i)
    (hR : ∀ t : ℕ, ∀ i : ℤ, b ≤ i → i < b + (r : ℤ) →
      H₁.globalRule^[t] x₁ i = H₂.globalRule^[t] x₂ i) :
    ∀ t : ℕ, ∀ i : ℤ, a ≤ i → i < b + (r : ℤ) →
      H₁.globalRule^[t] x₁ i = H₂.globalRule^[t] x₂ i := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i ha hb
    by_cases h1 : i < a + (r : ℤ)
    · exact hL (t + 1) i ha h1
    · by_cases h2 : b ≤ i
      · exact hR (t + 1) i h2 hb
      · obtain ⟨heq_rule, hrad⟩ := hloc i (by omega) (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          NonUniformCA.globalRule_apply, NonUniformCA.globalRule_apply, heq_rule]
        congr 1; funext m
        simp only [Dynamics.twoSidedWindow_apply]
        have hrad2 : (H₂.localRule i).radius = r := by rw [← heq_rule, hrad]
        have hm : (m.1 : ℤ) < 2 * (r : ℤ) + 1 := by have := Int.ofNat_lt.mpr m.2; omega
        exact ih _ (by omega) (by omega)

private def wallCanonicalCA {A : Type*} (f : LocalRule A) (l : ℕ) : NonUniformCA A where
  localRule i :=
    if i < 0 then ⟨f.radius, fun w ↦ w ⟨0, by omega⟩⟩
    else if i < (l : ℤ) then f
    else ⟨f.radius, fun w ↦ w ⟨2 * f.radius, by omega⟩⟩

private lemma wallCanonicalCA_iterate_neg {A : Type*} (f : LocalRule A) (l : ℕ) (z : ℤ → A)
    (s : ℕ) {i : ℤ} (hi : i < 0) :
    (wallCanonicalCA f l).globalRule^[s] z i = z (i - ((s * f.radius : ℕ) : ℤ)) := by
  induction s generalizing i z with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih ((wallCanonicalCA f l).globalRule z) hi,
      NonUniformCA.globalRule_apply]
    have hlt : i - ((s * f.radius : ℕ) : ℤ) < 0 := by omega
    have hloc : (wallCanonicalCA f l).localRule (i - ((s * f.radius : ℕ) : ℤ)) =
        ⟨f.radius, fun w ↦ w ⟨0, by omega⟩⟩ := by simp only [wallCanonicalCA, ite_eq_left hlt]
    rw [hloc]; simp only [Dynamics.twoSidedWindow_apply]
    refine congrArg z ?_
    change i - ((s * f.radius : ℕ) : ℤ) - (f.radius : ℤ) + 0 = i - (((s + 1) * f.radius : ℕ) : ℤ)
    push_cast; ring

private lemma wallCanonicalCA_iterate_ge {A : Type*} (f : LocalRule A) (l : ℕ) (z : ℤ → A)
    (s : ℕ) {i : ℤ} (hi : (l : ℤ) ≤ i) :
    (wallCanonicalCA f l).globalRule^[s] z i = z (i + ((s * f.radius : ℕ) : ℤ)) := by
  induction s generalizing i z with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih ((wallCanonicalCA f l).globalRule z) hi,
      NonUniformCA.globalRule_apply]
    have h1 : ¬ (i + ((s * f.radius : ℕ) : ℤ) < 0) := by omega
    have h2 : ¬ (i + ((s * f.radius : ℕ) : ℤ) < (l : ℤ)) := by omega
    have hloc : (wallCanonicalCA f l).localRule (i + ((s * f.radius : ℕ) : ℤ)) =
        ⟨f.radius, fun w ↦ w ⟨2 * f.radius, by omega⟩⟩ := by
      simp only [wallCanonicalCA, ite_eq_right h1, ite_eq_right h2]
    rw [hloc]; simp only [Dynamics.twoSidedWindow_apply]
    exact congrArg z (by push_cast; ring)

private lemma wallCanonicalCA_simulation {A : Type*} (f : LocalRule A) (hf : 0 < f.radius)
    (l : ℕ) (u : Fin l → A) (H : NonUniformCA A)
    (hloc : ∀ j : Fin l, H.localRule (j.1 : ℤ) = f) (x : ℤ → A) (hx : x ∈ cylinder u 0) :
    ∃ z : ℤ → A, z ∈ cylinder u 0 ∧
      ∀ s : ℕ, ∀ i : ℤ, -(f.radius : ℤ) ≤ i → i < (l : ℤ) + (f.radius : ℤ) →
        (wallCanonicalCA f l).globalRule^[s] z i = H.globalRule^[s] x i := by
  let z : ℤ → A := fun i ↦
    if i < 0 then
      H.globalRule^[(-1 - i).natAbs / f.radius] x
        (-(((-1 - i).natAbs % f.radius : ℕ) : ℤ) - 1)
    else if i < (l : ℤ) then x i
    else
      H.globalRule^[(i - (l : ℤ)).natAbs / f.radius] x
        ((l : ℤ) + (((i - (l : ℤ)).natAbs % f.radius : ℕ) : ℤ))
  refine ⟨z, ?_, fun s ↦ ?_⟩
  · rw [mem_cylinder_iff] at hx ⊢
    intro j
    have h1 : ¬ (0 + (j.1 : ℤ) < 0) := by omega
    have h2 : 0 + (j.1 : ℤ) < (l : ℤ) := by omega
    simpa only [z, ite_eq_right h1, ite_eq_left h2] using hx j
  · induction s with
    | zero =>
      intro i hi1 hi2
      simp only [Function.iterate_zero, id_eq]
      by_cases h1 : i < 0
      · simp only [z, ite_eq_left h1]
        have hlt : (-1 - i).natAbs < f.radius := by omega
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        exact congrArg x (by omega)
      · by_cases h2 : i < (l : ℤ)
        · simp only [z, ite_eq_right h1, ite_eq_left h2]
        · simp only [z, ite_eq_right h1, ite_eq_right h2]
          have hlt : (i - (l : ℤ)).natAbs < f.radius := by omega
          rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
          exact congrArg x (by omega)
    | succ s ih =>
      intro i hi1 hi2
      by_cases h1 : i < 0
      · rw [wallCanonicalCA_iterate_neg f l z (s + 1) h1]
        have hlt : i - (((s + 1) * f.radius : ℕ) : ℤ) < 0 := by omega
        simp only [z, ite_eq_left hlt]
        let rem : ℕ := (-1 - i).natAbs
        have hrem_lt : rem < f.radius := by dsimp [rem]; omega
        have habs : (-1 - (i - (((s + 1) * f.radius : ℕ) : ℤ))).natAbs =
            f.radius * (s + 1) + rem := by
          dsimp [rem]; zify; rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by omega)]; ring
        rw [habs, Nat.mul_add_div hf, Nat.div_eq_of_lt hrem_lt, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hrem_lt, Nat.add_zero]
        have hrem_eq : (rem : ℤ) = -1 - i := Int.natAbs_of_nonneg (by omega)
        exact congrArg (H.globalRule^[s + 1] x) (by rw [hrem_eq]; ring)
      · by_cases h2 : i < (l : ℤ)
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            NonUniformCA.globalRule_apply, NonUniformCA.globalRule_apply]
          have hcan : (wallCanonicalCA f l).localRule i = f := by
            simp only [wallCanonicalCA, ite_eq_right h1, ite_eq_left h2]
          have hH : H.localRule i = f := by
            have hij : i = ((⟨i.natAbs, by omega⟩ : Fin l).1 : ℤ) := by dsimp only; omega
            rw [hij]; exact hloc ⟨i.natAbs, by omega⟩
          rw [hcan, hH]; congr 1; funext m
          simp only [Dynamics.twoSidedWindow_apply]
          exact ih _ (by omega) (by omega)
        · rw [wallCanonicalCA_iterate_ge f l z (s + 1) (by omega)]
          have hlt1 : ¬ (i + (((s + 1) * f.radius : ℕ) : ℤ) < 0) := by omega
          have hlt2 : ¬ (i + (((s + 1) * f.radius : ℕ) : ℤ) < (l : ℤ)) := by omega
          simp only [z, ite_eq_right hlt1, ite_eq_right hlt2]
          let rem : ℕ := (i - (l : ℤ)).natAbs
          have hrem_lt : rem < f.radius := by dsimp [rem]; omega
          have habs : (i + (((s + 1) * f.radius : ℕ) : ℤ) - (l : ℤ)).natAbs =
              f.radius * (s + 1) + rem := by
            dsimp [rem]; zify; rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by omega)]; ring
          rw [habs, Nat.mul_add_div hf, Nat.div_eq_of_lt hrem_lt, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hrem_lt, Nat.add_zero]
          have hrem_eq : (rem : ℤ) = i - (l : ℤ) := Int.natAbs_of_nonneg (by omega)
          exact congrArg (H.globalRule^[s + 1] x) (by rw [hrem_eq]; ring)

/-- A strongly `f.radius`-blocking word `u` (`0 < f.radius`) forces the blocked column of width
`f.radius` to agree even across two different non-uniform cellular automata `H₁` and `H₂` applying
`f` on `[k₁, k₁ + l)` and `[k₂, k₂ + l)`. -/
theorem isStronglyBlockingWord_agrees_across_rules {A : Type*} [TopologicalSpace A]
    {f : LocalRule A} (hf : 0 < f.radius) {l : ℕ} {u : Fin l → A}
    (hu : IsStronglyBlockingWord f f.radius u) :
    ∃ d : ℕ, d + f.radius ≤ l ∧
      ∀ (H₁ H₂ : NonUniformCA A) (k₁ k₂ : ℤ),
        (∀ j : Fin l, H₁.localRule (k₁ + (j.1 : ℤ)) = f) →
        (∀ j : Fin l, H₂.localRule (k₂ + (j.1 : ℤ)) = f) →
        ∀ x₁ x₂ : ℤ → A, x₁ ∈ cylinder u k₁ → x₂ ∈ cylinder u k₂ →
          ∀ t : ℕ, ∀ j : Fin f.radius,
            H₁.globalRule^[t] x₁ (k₁ + (d : ℤ) + (j.1 : ℤ)) =
              H₂.globalRule^[t] x₂ (k₂ + (d : ℤ) + (j.1 : ℤ)) := by
  obtain ⟨_, _, d, hdl, hblock⟩ := hu
  refine ⟨d, hdl, fun H₁ H₂ k₁ k₂ hloc₁ hloc₂ x₁ x₂ hx₁ hx₂ t j ↦ ?_⟩
  obtain ⟨z₁, hz₁, hsim₁⟩ := wallCanonicalCA_simulation f hf l u (shiftNonUniformCA H₁ k₁)
    (shiftNonUniformCA_localRule_of_eq hloc₁) ((Dynamics.twoSidedShift A ^ k₁) x₁)
    (twoSidedShift_zpow_mem_cylinder_zero hx₁)
  obtain ⟨z₂, hz₂, hsim₂⟩ := wallCanonicalCA_simulation f hf l u (shiftNonUniformCA H₂ k₂)
    (shiftNonUniformCA_localRule_of_eq hloc₂) ((Dynamics.twoSidedShift A ^ k₂) x₂)
    (twoSidedShift_zpow_mem_cylinder_zero hx₂)
  have hcan_loc : ∀ i : Fin l, (wallCanonicalCA f l).localRule (i.1 : ℤ) = f := fun i ↦ by
    have h1 : ¬ ((i.1 : ℤ) < 0) := by omega
    have h2 : (i.1 : ℤ) < (l : ℤ) := Int.ofNat_lt.mpr i.2
    simp only [wallCanonicalCA, ite_eq_right h1, ite_eq_left h2]
  have hcan_eq := hblock (wallCanonicalCA f l) hcan_loc z₁ z₂ hz₁ hz₂ t j
  have h1 : H₁.globalRule^[t] x₁ (k₁ + (d : ℤ) + (j.1 : ℤ)) =
      (wallCanonicalCA f l).globalRule^[t] z₁ ((d : ℤ) + (j.1 : ℤ)) := by
    have hidx : k₁ + (d : ℤ) + (j.1 : ℤ) = ((d : ℤ) + (j.1 : ℤ)) + k₁ := by omega
    rw [hidx, ← shiftNonUniformCA_iterate]
    exact (hsim₁ t ((d : ℤ) + (j.1 : ℤ)) (by omega) (by omega)).symm
  have h2 : H₂.globalRule^[t] x₂ (k₂ + (d : ℤ) + (j.1 : ℤ)) =
      (wallCanonicalCA f l).globalRule^[t] z₂ ((d : ℤ) + (j.1 : ℤ)) := by
    have hidx : k₂ + (d : ℤ) + (j.1 : ℤ) = ((d : ℤ) + (j.1 : ℤ)) + k₂ := by omega
    rw [hidx, ← shiftNonUniformCA_iterate]
    exact (hsim₂ t ((d : ℤ) + (j.1 : ℤ)) (by omega) (by omega)).symm
  rw [h1, h2, hcan_eq]

/-- On the interior `[n * r, k - n * r)` of an interval `[0, k)` on which `H` applies `f`, the
`n`-th iterate of `H.globalRule` agrees with `(caGlobalRule f)^[n]`. -/
theorem iterate_eq_ca_on_interior {A : Type*} (f : LocalRule A) (k : ℕ)
    (H : NonUniformCA A) (hloc : ∀ i : Fin k, H.localRule (i.1 : ℤ) = f)
    (z : ℤ → A) (n : ℕ) {i : ℤ}
    (hi1 : ((n * f.radius : ℕ) : ℤ) ≤ i) (hi2 : i + ((n * f.radius : ℕ) : ℤ) < (k : ℤ)) :
    H.globalRule^[n] z i = (caGlobalRule f)^[n] z i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      NonUniformCA.globalRule_apply, caGlobalRule_apply]
    have hmul : (((n + 1) * f.radius : ℕ) : ℤ) = ((n * f.radius : ℕ) : ℤ) + (f.radius : ℤ) := by
      push_cast; ring
    have hi_fin : i = ((⟨i.natAbs, by omega⟩ : Fin k).1 : ℤ) := by dsimp only; omega
    have hHi : H.localRule i = f := by rw [hi_fin]; exact hloc ⟨i.natAbs, by omega⟩
    rw [hHi]; congr 1; funext m
    simp only [Dynamics.twoSidedWindow_apply]
    have hm : (m.1 : ℤ) < 2 * (f.radius : ℤ) + 1 := Int.ofNat_lt.mpr m.2
    exact ih (by omega) (by omega)

end LightConeAndShift

end Papers.arxiv_1107_5228

end
