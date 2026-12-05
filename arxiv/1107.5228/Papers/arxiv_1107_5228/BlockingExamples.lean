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

/-!
# Blocking-Word Almost Equicontinuous Cellular Automata and Equicontinuous Perturbations

This module formalizes the general radius-`1` blocking-word bridge to almost equicontinuity, the
first example, and the third example of Section 6.1 ("Perturbing almost
equicontinuous CA") of *Non-Uniform Cellular Automata: classes, dynamics, and decidability*
(`arXiv:1107.5228v1`) by Alberto Dennunzio, Enrico Formenti, and Julien Provillard under standard
Lean axioms.

## Main declarations

* **Radius-`1` blocking-word bridge**: `isAlmostEquicontinuous_ca_of_isBlockingWord_radiusOne`,
  showing that any radius-`1` cellular automaton admitting an `s`-blocking word is almost
  equicontinuous on `cantorMetricSpace A`.
* **First Section 6.1 example (`exSec6_1_rule`)**: the ternary radius-`1` cellular automaton from
  Example `\ref{exa:caeq}` (`exSec6_1_localFn`, `exSec6_1_rule`, `caGlobalRule_exSec6_1_apply`),
  admitting `![2, 0, 2]` as a `1`-blocking word at offset `1` (`exSec6_1_word202_isBlockingWord`),
  hence almost equicontinuous (`exSec6_1_isAlmostEquicontinuous`) yet not equicontinuous
  (`exSec6_1_not_isEquicontinuous`).
* **Third Section 6.1 example (`exSec6_3`)**: the `2`-spreading right-shift local rule
  `exSec6_3_rule`, admitting `![2]` as a `1`-blocking word (`exSec6_3_word2_isBlockingWord`),
  almost equicontinuous (`exSec6_3_ca_isAlmostEquicontinuous`), restricting to the two-sided shift
  on `{0, 1}`-valued configurations (`exSec6_3_ca_binary_shift`), and not equicontinuous
  (`exSec6_3_ca_not_isEquicontinuous`), together with its site-`0` `dν-CA` perturbation `exSec6_3`
  (`exSec6_3_isDNUCA`), whose global rule is equicontinuous (`exSec6_3_isEquicontinuous`).

## Source correspondence

Corresponds to Section 6.1 ("Perturbing almost equicontinuous CA", lines 1176–1225 and 1552–1592)
of `latajou.tex` (`arXiv:1107.5228v1`):

* Blocking-word bridge to almost equicontinuity:
  `isAlmostEquicontinuous_ca_of_isBlockingWord_radiusOne`.
* First example (`\label{exa:caeq}`, lines 1180–1225): `exSec6_1_localFn`, `exSec6_1_rule`,
  `caGlobalRule_exSec6_1_apply`, `exSec6_1_word202_isBlockingWord`,
  `exSec6_1_isAlmostEquicontinuous`, `exSec6_1_not_isEquicontinuous`.
* Third example (lines 1557–1592): `exSec6_3_rule`, `exSec6_3_word2_isBlockingWord`,
  `exSec6_3_ca_isAlmostEquicontinuous`, `exSec6_3_ca_binary_shift`,
  `exSec6_3_ca_not_isEquicontinuous`, `exSec6_3`, `exSec6_3_isDNUCA`, `exSec6_3_isEquicontinuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

private lemma caGlobalRule_const_zero_fixed (f : LocalRule (Fin 3))
    (hf0 : f.rule (fun _ ↦ 0) = 0) (n : ℕ) :
    (caGlobalRule f)^[n] (fun _ : ℤ ↦ (0 : Fin 3)) = fun _ ↦ 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    rw [caGlobalRule_apply]
    exact hf0

/-! ### General blocking-word bridge for radius-`1` cellular automata -/

section BlockingBridge

private lemma dense_iUnion_cylinder_shifted {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {l : ℕ} (u : Fin l → A) (f : ℕ → ℤ)
    (hf : ∀ K : ℕ, ∃ n : ℕ, ∀ m : ℤ, |m| ≤ (K : ℤ) → ¬ (0 ≤ m - f n ∧ m - f n < (l : ℤ))) :
    let _ := cantorMetricSpace A
    Dense (⋃ n : ℕ, cylinder u (f n)) := by
  intro _
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hr one_half_lt_one
  obtain ⟨n, hn⟩ := hf K
  let i : ℤ := f n
  let w : ℤ → A := fun m ↦
    if h : 0 ≤ m - i ∧ m - i < (l : ℤ) then u ⟨(m - i).natAbs, by omega⟩ else z m
  refine ⟨w, ?_, Set.mem_iUnion.mpr ⟨n, fun j ↦ ?_⟩⟩
  · rw [Metric.mem_ball, dist_comm, cantorMetricSpace_dist]
    refine (cantorDist_lt_pow_half_iff.mpr fun m hm ↦ ?_).trans hK
    dsimp only [w]
    rw [dite_eq_right (hn m hm)]
  · have hj : 0 ≤ (i + (j.1 : ℤ)) - i ∧ (i + (j.1 : ℤ)) - i < (l : ℤ) := by omega
    dsimp only [w]
    rw [dite_eq_left hj]
    exact congrArg u (Fin.ext (by dsimp only; omega))

/-- Any radius-`1` cellular automaton `caGlobalRule f` over a discrete alphabet `A` admitting an
`s`-blocking word `u` is almost equicontinuous on `cantorMetricSpace A`. -/
theorem isAlmostEquicontinuous_ca_of_isBlockingWord_radiusOne
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : LocalRule A} (hf : f.radius = 1) {l s : ℕ} {u : Fin l → A}
    (hu : IsBlockingWord (caGlobalRule f) s u) :
    let _ := cantorMetricSpace A
    IsAlmostEquicontinuous (caGlobalRule f) := by
  intro _
  obtain ⟨hs, hsl, d, hdl, hblock⟩ := hu
  have hd_lt : d < l := by omega
  let F : (ℤ → A) → (ℤ → A) := caGlobalRule f
  have hshift : ∀ (x y : ℤ → A) (i : ℤ),
      (∀ j : Fin l, x (i + j.1) = u j) → (∀ j : Fin l, y (i + j.1) = u j) →
      ∀ n : ℕ, F^[n] x (i + (d : ℤ)) = F^[n] y (i + (d : ℤ)) := by
    intro x y i hx hy n
    have hx' : (Dynamics.twoSidedShift A ^ i) x ∈ cylinder u 0 := fun j ↦ by
      simp only [Dynamics.twoSidedShift_zpow_apply, zero_add]
      rw [add_comm (j.1 : ℤ) i]
      exact hx j
    have hy' : (Dynamics.twoSidedShift A ^ i) y ∈ cylinder u 0 := fun j ↦ by
      simp only [Dynamics.twoSidedShift_zpow_apply, zero_add]
      rw [add_comm (j.1 : ℤ) i]
      exact hy j
    have hcomm_x := Dynamics.twoSidedCA_iterate_twoSidedShift_zpow f.radius f.rule n i x
    have hcomm_y := Dynamics.twoSidedCA_iterate_twoSidedShift_zpow f.radius f.rule n i y
    have h0 := hblock ((Dynamics.twoSidedShift A ^ i) x) ((Dynamics.twoSidedShift A ^ i) y)
      hx' hy' n ⟨0, hs⟩
    simp only [Nat.cast_zero, add_zero] at h0
    have h0' : ((Dynamics.twoSidedShift A ^ i) (F^[n] x)) (d : ℤ) =
        ((Dynamics.twoSidedShift A ^ i) (F^[n] y)) (d : ℤ) := by
      change ((Dynamics.twoSidedShift A ^ i) ((Dynamics.twoSidedCA f.radius f.rule)^[n] x)) d =
        ((Dynamics.twoSidedShift A ^ i) ((Dynamics.twoSidedCA f.radius f.rule)^[n] y)) d
      rw [← hcomm_x, ← hcomm_y]
      exact h0
    simpa only [Dynamics.twoSidedShift_zpow_apply, add_comm (d : ℤ) i] using h0'
  have htrap : ∀ (x y : ℤ → A) (k₁ k₂ : ℤ),
      (∀ j : ℤ, k₁ ≤ j → j ≤ k₂ → x j = y j) →
      (∀ n : ℕ, F^[n] x k₁ = F^[n] y k₁) → (∀ n : ℕ, F^[n] x k₂ = F^[n] y k₂) →
      ∀ n : ℕ, ∀ j : ℤ, k₁ ≤ j → j ≤ k₂ → F^[n] x j = F^[n] y j := by
    intro x y k₁ k₂ hinit hk₁ hk₂ n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      intro j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hj1'
      · exact hk₁ (n + 1)
      · rcases eq_or_lt_of_le hj2 with rfl | hj2'
        · exact hk₂ (n + 1)
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change Dynamics.twoSidedCA f.radius f.rule (F^[n] x) j =
            Dynamics.twoSidedCA f.radius f.rule (F^[n] y) j
          refine Dynamics.twoSidedCA_apply_congr f.radius f.rule fun m hm ↦ ?_
          rw [Finset.mem_Icc, hf] at hm
          exact ih m (by omega) (by omega)
  let ULeft : ℕ → Set (ℤ → A) := fun M ↦ ⋃ n : ℕ, cylinder u (-((M + n + l : ℕ) : ℤ))
  let URight : ℕ → Set (ℤ → A) := fun M ↦ ⋃ n : ℕ, cylinder u ((M + n + 1 : ℕ) : ℤ)
  have hUL_open : ∀ M : ℕ, IsOpen (ULeft M) := fun M ↦ isOpen_iUnion fun _ ↦ isOpen_cylinder u _
  have hUR_open : ∀ M : ℕ, IsOpen (URight M) := fun M ↦ isOpen_iUnion fun _ ↦ isOpen_cylinder u _
  have hUL_dense : ∀ M : ℕ, Dense (ULeft M) := fun M ↦
    dense_iUnion_cylinder_shifted u (fun n ↦ -((M + n + l : ℕ) : ℤ))
      fun K ↦ ⟨K, fun m hm ↦ by rw [abs_le] at hm; omega⟩
  have hUR_dense : ∀ M : ℕ, Dense (URight M) := fun M ↦
    dense_iUnion_cylinder_shifted u (fun n ↦ ((M + n + 1 : ℕ) : ℤ))
      fun K ↦ ⟨K, fun m hm ↦ by rw [abs_le] at hm; omega⟩
  have hS_Gδ : IsGδ ((⋂ M : ℕ, ULeft M) ∩ (⋂ M : ℕ, URight M)) :=
    (IsGδ.iInter_of_isOpen hUL_open).inter (IsGδ.iInter_of_isOpen hUR_open)
  have hS_dense : Dense ((⋂ M : ℕ, ULeft M) ∩ (⋂ M : ℕ, URight M)) :=
    (dense_iInter_of_isOpen_nat hUL_open hUL_dense).inter_of_Gδ
      (IsGδ.iInter_of_isOpen hUL_open) (IsGδ.iInter_of_isOpen hUR_open)
      (dense_iInter_of_isOpen_nat hUR_open hUR_dense)
  refine Filter.mem_of_superset
    (mem_residual.mpr ⟨_, Set.Subset.rfl, hS_Gδ, hS_dense⟩) fun x hx ε hε ↦ ?_
  obtain ⟨hxL, hxR⟩ := hx
  rw [Set.mem_iInter] at hxL hxR
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  obtain ⟨n₁, hxi₁⟩ := Set.mem_iUnion.mp (hxL (M + l))
  obtain ⟨n₂, hxi₂⟩ := Set.mem_iUnion.mp (hxR (M + 1))
  let i₁ : ℤ := -(((M + l) + n₁ + l : ℕ) : ℤ)
  let i₂ : ℤ := (((M + 1) + n₂ + 1 : ℕ) : ℤ)
  let N : ℕ := max i₁.natAbs i₂.natAbs + l
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun y hy n ↦ ?_⟩
  rw [cantorMetricSpace_dist] at hy ⊢
  have hagree : ∀ m : ℤ, |m| ≤ (N : ℤ) → y m = x m := cantorDist_lt_pow_half_iff.mp hy
  have hyi₁ : ∀ j : Fin l, y (i₁ + j.1) = u j := fun j ↦
    (hagree _ (by rw [abs_le]; rcases Int.natAbs_eq i₁ with h | h <;> omega)).trans (hxi₁ j)
  have hyi₂ : ∀ j : Fin l, y (i₂ + j.1) = u j := fun j ↦
    (hagree _ (by rw [abs_le]; rcases Int.natAbs_eq i₂ with h | h <;> omega)).trans (hxi₂ j)
  have hband : ∀ j : ℤ, i₁ + (d : ℤ) ≤ j → j ≤ i₂ + (d : ℤ) → y j = x j := fun j hj1 hj2 ↦
    hagree j (by
      rw [abs_le]
      rcases Int.natAbs_eq i₁ with h₁ | h₁ <;>
        rcases Int.natAbs_eq i₂ with h₂ | h₂ <;>
        omega)
  have htrap_n := htrap y x (i₁ + d) (i₂ + d) hband
    (hshift y x i₁ hyi₁ hxi₁) (hshift y x i₂ hyi₂ hxi₂) n
  refine (cantorDist_lt_pow_half_iff.mpr fun j hj ↦ ?_).trans hM
  rw [abs_le] at hj
  exact htrap_n j (by omega) (by omega)

end BlockingBridge

/-! ### First Section 6.1 example: strictly almost equicontinuous CA -/

section FirstExample

/-- Local transition function `f : A³ → A` of the first Section 6.1 cellular automaton on
`A = Fin 3`. -/
def exSec6_1_localFn (x c y : Fin 3) : Fin 3 :=
  if c = 0 then (if x = 1 ∨ y = 1 then 1 else 0)
  else if c = 1 then (if x = 2 ∨ y = 2 then 2 else 1)
  else (if x = 1 ∨ y = 1 then 0 else 2)

/-- Definitional expansion of `exSec6_1_localFn`. -/
theorem exSec6_1_localFn_def (x c y : Fin 3) :
    exSec6_1_localFn x c y =
      if c = 0 then (if x = 1 ∨ y = 1 then 1 else 0)
      else if c = 1 then (if x = 2 ∨ y = 2 then 2 else 1)
      else (if x = 1 ∨ y = 1 then 0 else 2) := rfl

/-- First Section 6.1 cellular automaton local rule of radius `1` on `Fin 3`. -/
def exSec6_1_rule : LocalRule (Fin 3) where
  radius := 1
  rule w := exSec6_1_localFn (w 0) (w 1) (w 2)

/-- Neighborhood radius of `exSec6_1_rule`. -/
@[simp]
theorem exSec6_1_rule_radius : exSec6_1_rule.radius = 1 := rfl

/-- Local rule evaluation for `exSec6_1_rule`. -/
@[simp]
theorem exSec6_1_rule_rule (w : Fin 3 → Fin 3) :
    exSec6_1_rule.rule w = exSec6_1_localFn (w 0) (w 1) (w 2) := rfl

/-- Pointwise evaluation of `caGlobalRule exSec6_1_rule` at site `i : ℤ`. -/
theorem caGlobalRule_exSec6_1_apply (z : ℤ → Fin 3) (i : ℤ) :
    caGlobalRule exSec6_1_rule z i = exSec6_1_localFn (z (i - 1)) (z i) (z (i + 1)) := by
  simp only [caGlobalRule_apply, exSec6_1_rule, Dynamics.twoSidedWindow_apply]
  congr 1 <;> exact congrArg z (by dsimp; omega)

/-- On `{0, 2}`-valued triples `(a, b, c)`, `exSec6_1_localFn` preserves the center symbol `b`. -/
theorem exSec6_1_localFn_ne_one_eq_mid {a b c : Fin 3}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) : exSec6_1_localFn a b c = b := by
  revert a b c ha hb hc; decide

/-- On `{0, 2}`-valued triples `(a, b, c)`, `exSec6_1_localFn a b c` never equals `1`. -/
theorem exSec6_1_localFn_ne_one_of_ne_one {a b c : Fin 3}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) : exSec6_1_localFn a b c ≠ 1 := by
  revert a b c ha hb hc; decide

private def exSec6_1_inv (z : ℤ → Fin 3) : Prop :=
  ∃ a b : ℤ, a ≤ 0 ∧ 2 ≤ b ∧ z a = 2 ∧ z b = 2 ∧ ∀ i : ℤ, a < i → i < b → z i = 0

private lemma exSec6_1_inv_step {z : ℤ → Fin 3} (hz : exSec6_1_inv z) :
    exSec6_1_inv (caGlobalRule exSec6_1_rule z) := by
  obtain ⟨a, b, ha, hb, hza, hzb, hz0⟩ := hz
  have hz_mid : ∀ i : ℤ, a < i → i < b → caGlobalRule exSec6_1_rule z i = 0 := by
    intro i hai hib
    rw [caGlobalRule_exSec6_1_apply, hz0 i hai hib]
    have hleft : z (i - 1) ≠ 1 := by
      rcases eq_or_lt_of_le (by omega : a ≤ i - 1) with h | h
      · rw [← h, hza]; decide
      · rw [hz0 (i - 1) h (by omega)]; decide
    have hright : z (i + 1) ≠ 1 := by
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ b) with h | h
      · rw [h, hzb]; decide
      · rw [hz0 (i + 1) (by omega) h]; decide
    exact exSec6_1_localFn_ne_one_eq_mid hleft (by decide) hright
  have hz_ap1 : z (a + 1) = 0 := hz0 (a + 1) (by omega) (by omega)
  have hz_bm1 : z (b - 1) = 0 := hz0 (b - 1) (by omega) (by omega)
  have hleft_branch : ∃ a' : ℤ, a - 1 ≤ a' ∧ a' ≤ a ∧ caGlobalRule exSec6_1_rule z a' = 2 ∧
      (a' = a - 1 → caGlobalRule exSec6_1_rule z a = 0) := by
    by_cases ham1 : z (a - 1) = 1
    · refine ⟨a - 1, le_rfl, by omega, ?_, fun _ ↦ ?_⟩
      · rw [caGlobalRule_exSec6_1_apply, show a - 1 + 1 = a by omega, ham1, hza]
        simp [exSec6_1_localFn]
      · rw [caGlobalRule_exSec6_1_apply, ham1, hza]
        simp [exSec6_1_localFn]
    · refine ⟨a, by omega, le_rfl, ?_, fun h ↦ by omega⟩
      rw [caGlobalRule_exSec6_1_apply, hza, hz_ap1]
      exact exSec6_1_localFn_ne_one_eq_mid ham1 (by decide) (by decide)
  have hright_branch : ∃ b' : ℤ, b ≤ b' ∧ b' ≤ b + 1 ∧ caGlobalRule exSec6_1_rule z b' = 2 ∧
      (b' = b + 1 → caGlobalRule exSec6_1_rule z b = 0) := by
    by_cases hbp1 : z (b + 1) = 1
    · refine ⟨b + 1, by omega, le_rfl, ?_, fun _ ↦ ?_⟩
      · rw [caGlobalRule_exSec6_1_apply, show b + 1 - 1 = b by omega, hzb, hbp1]
        simp [exSec6_1_localFn]
      · rw [caGlobalRule_exSec6_1_apply, hzb, hbp1]
        simp [exSec6_1_localFn]
    · refine ⟨b, le_rfl, by omega, ?_, fun h ↦ by omega⟩
      rw [caGlobalRule_exSec6_1_apply, hz_bm1, hzb]
      exact exSec6_1_localFn_ne_one_eq_mid (by decide) (by decide) hbp1
  obtain ⟨a', ha1, ha'a, hza', ha'_mid⟩ := hleft_branch
  obtain ⟨b', hbb', hb1, hzb', hb'_mid⟩ := hright_branch
  refine ⟨a', b', by omega, by omega, hza', hzb', fun i ha'i hib' ↦ ?_⟩
  rcases lt_trichotomy i a with hia | ha_eq | hai
  · exact (by omega : False).elim
  · rw [ha_eq] at ha'i ⊢
    exact ha'_mid (by omega)
  · rcases lt_trichotomy i b with hib | hb_eq | hbi
    · exact hz_mid i hai hib
    · rw [hb_eq] at hib' ⊢
      exact hb'_mid (by omega)
    · exact (by omega : False).elim

/-- The word `![2, 0, 2]` is `1`-blocking at offset `1` for `caGlobalRule exSec6_1_rule`. -/
theorem exSec6_1_word202_isBlockingWord :
    IsBlockingWord (caGlobalRule exSec6_1_rule) 1 ![2, 0, 2] := by
  refine ⟨Nat.one_pos, by omega, 1, by omega, fun x y hx hy n j ↦ ?_⟩
  have hinv : ∀ z : ℤ → Fin 3, z ∈ cylinder (![2, 0, 2] : Fin 3 → Fin 3) 0 →
      ∀ m : ℕ, (caGlobalRule exSec6_1_rule)^[m] z 1 = 0 := by
    intro z hz m
    have h0 : exSec6_1_inv z := ⟨0, 2, le_rfl, le_rfl,
      by simpa using hz ⟨0, by omega⟩, by simpa using hz ⟨2, by omega⟩,
      fun i hi0 hi2 ↦ by rw [show i = 1 by omega]; simpa using hz ⟨1, by omega⟩⟩
    have hm : exSec6_1_inv ((caGlobalRule exSec6_1_rule)^[m] z) := by
      induction m with
      | zero => exact h0
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact exSec6_1_inv_step ih
    obtain ⟨_, _, _, _, _, _, hzero⟩ := hm
    exact hzero 1 (by omega) (by omega)
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [hinv x hx n, hinv y hy n]

/-- `caGlobalRule exSec6_1_rule` is almost equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_1_isAlmostEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    IsAlmostEquicontinuous (caGlobalRule exSec6_1_rule) :=
  isAlmostEquicontinuous_ca_of_isBlockingWord_radiusOne rfl exSec6_1_word202_isBlockingWord

private lemma exSec6_1_binary_spread {z : ℤ → Fin 3} (hz : ∀ i : ℤ, z i ≠ 2) (i : ℤ) :
    (caGlobalRule exSec6_1_rule z i ≠ 2) ∧
      (caGlobalRule exSec6_1_rule z i = 1 ↔ z (i - 1) = 1 ∨ z i = 1 ∨ z (i + 1) = 1) := by
  rw [caGlobalRule_exSec6_1_apply]
  have h1 := hz (i - 1); have h2 := hz i; have h3 := hz (i + 1)
  generalize z (i - 1) = a at h1 ⊢
  generalize z i = b at h2 ⊢
  generalize z (i + 1) = c at h3 ⊢
  revert a b c h1 h2 h3; decide

private lemma exSec6_1_pulse_spread (m : ℤ) (k : ℕ) :
    (∀ i : ℤ, (caGlobalRule exSec6_1_rule)^[k] (fun j ↦ if j = m then (1 : Fin 3) else 0) i ≠ 2) ∧
    (∀ i : ℤ, (caGlobalRule exSec6_1_rule)^[k] (fun j ↦ if j = m then (1 : Fin 3) else 0) i = 1 ↔
      m - (k : ℤ) ≤ i ∧ i ≤ m + (k : ℤ)) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ by simp only [Function.iterate_zero_apply]; split_ifs <;> decide,
      fun i ↦ by
        simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero, add_zero]
        split_ifs with h
        · subst h; simp
        · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hle ↦ absurd (by omega) h⟩⟩
  | succ k ih =>
    obtain ⟨ih2, ih1⟩ := ih
    refine ⟨fun i ↦ by rw [Function.iterate_succ_apply']; exact (exSec6_1_binary_spread ih2 i).1,
      fun i ↦ by
        rw [Function.iterate_succ_apply', (exSec6_1_binary_spread ih2 i).2,
          ih1 (i - 1), ih1 i, ih1 (i + 1)]
        omega⟩

/-- `caGlobalRule exSec6_1_rule` is not equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_1_not_isEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    ¬ IsEquicontinuous (caGlobalRule exSec6_1_rule) := by
  intro _ heq
  obtain ⟨δ, hδ, hclose⟩ := heq (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  let n : ℕ := m + 1
  let x₀ : ℤ → Fin 3 := fun _ ↦ 0
  let yₙ : ℤ → Fin 3 := fun i ↦ if i = (n : ℤ) then 1 else 0
  have hxy : dist x₀ yₙ < δ := by
    rw [cantorMetricSpace_dist]
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hm
    rw [abs_le] at hi
    exact (ite_eq_right (by omega : i ≠ (n : ℤ))).symm
  have hfar := hclose x₀ yₙ hxy n
  rw [cantorMetricSpace_dist] at hfar
  have h0 : (caGlobalRule exSec6_1_rule)^[n] x₀ 0 = 0 :=
    congrFun (caGlobalRule_const_zero_fixed exSec6_1_rule (by decide) n) 0
  have h1 : (caGlobalRule exSec6_1_rule)^[n] yₙ 0 = 1 :=
    (exSec6_1_pulse_spread (n : ℤ) n).2 0 |>.mpr ⟨by omega, by omega⟩
  have hne : (caGlobalRule exSec6_1_rule)^[n] x₀ 0 ≠ (caGlobalRule exSec6_1_rule)^[n] yₙ 0 := by
    rw [h0, h1]; decide
  have hle : (1 : ℝ) ≤ cantorDist ((caGlobalRule exSec6_1_rule)^[n] x₀)
      ((caGlobalRule exSec6_1_rule)^[n] yₙ) := by
    simpa only [Int.natAbs_zero, pow_zero] using pow_half_natAbs_le_cantorDist hne
  linarith

end FirstExample

/-! ### Third Section 6.1 example: equicontinuous `dν-CA` with almost equicontinuous default rule -/

section ThirdExample

/-- Default radius-`1` local rule of the third Section 6.1 example: outputs `2` whenever `2`
appears in the neighborhood, and otherwise shifts the right neighbor `w 2`. -/
def exSec6_3_rule : LocalRule (Fin 3) where
  radius := 1
  rule w := if w 0 = 2 ∨ w 1 = 2 ∨ w 2 = 2 then 2 else w 2

/-- Neighborhood radius of `exSec6_3_rule`. -/
@[simp]
theorem exSec6_3_rule_radius : exSec6_3_rule.radius = 1 := rfl

/-- Pointwise evaluation of `caGlobalRule exSec6_3_rule` at site `i : ℤ`. -/
theorem caGlobalRule_exSec6_3_apply (z : ℤ → Fin 3) (i : ℤ) :
    caGlobalRule exSec6_3_rule z i =
      if z (i - 1) = 2 ∨ z i = 2 ∨ z (i + 1) = 2 then 2 else z (i + 1) := by
  simp only [caGlobalRule_apply, exSec6_3_rule, Dynamics.twoSidedWindow_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero, sub_add_cancel]
  rw [show i - 1 + 2 = i + 1 by omega]

/-- The single-letter word `![2]` is `1`-blocking at offset `0` for
`caGlobalRule exSec6_3_rule`. -/
theorem exSec6_3_word2_isBlockingWord :
    IsBlockingWord (caGlobalRule exSec6_3_rule) 1 ![2] := by
  refine ⟨Nat.one_pos, le_rfl, 0, by omega, fun x y hx hy n j ↦ ?_⟩
  have hfix : ∀ z : ℤ → Fin 3, z ∈ cylinder (![2] : Fin 1 → Fin 3) 0 →
      ∀ m : ℕ, (caGlobalRule exSec6_3_rule)^[m] z 0 = 2 := by
    intro z hz m
    induction m with
    | zero => simpa using hz ⟨0, by omega⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', caGlobalRule_exSec6_3_apply, ih]
      simp
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [hfix x hx n, hfix y hy n]

/-- `caGlobalRule exSec6_3_rule` is almost equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_3_ca_isAlmostEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    IsAlmostEquicontinuous (caGlobalRule exSec6_3_rule) :=
  isAlmostEquicontinuous_ca_of_isBlockingWord_radiusOne rfl exSec6_3_word2_isBlockingWord

/-- On `{0, 1}`-valued configurations `x : ℤ → Fin 3` (i.e., `∀ i, x i ≠ 2`),
`caGlobalRule exSec6_3_rule` coincides with the two-sided shift `Dynamics.twoSidedShift (Fin 3)`. -/
theorem exSec6_3_ca_binary_shift {x : ℤ → Fin 3} (hx : ∀ i : ℤ, x i ≠ 2) :
    caGlobalRule exSec6_3_rule x = Dynamics.twoSidedShift (Fin 3) x := by
  funext i
  rw [caGlobalRule_exSec6_3_apply, Dynamics.twoSidedShift_apply,
    ite_eq_right (by push Not; exact ⟨hx (i - 1), hx i, hx (i + 1)⟩)]

private lemma exSec6_3_pulse_shift (m : ℤ) (k : ℕ) :
    (caGlobalRule exSec6_3_rule)^[k] (fun j ↦ if j = m then (1 : Fin 3) else 0) =
      fun j ↦ if j + (k : ℤ) = m then (1 : Fin 3) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, exSec6_3_ca_binary_shift fun i ↦ by split_ifs <;> decide]
    funext i
    rw [Dynamics.twoSidedShift_apply]
    simp only [show i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) by omega]

/-- `caGlobalRule exSec6_3_rule` is not equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_3_ca_not_isEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    ¬ IsEquicontinuous (caGlobalRule exSec6_3_rule) := by
  intro _ heq
  obtain ⟨δ, hδ, hclose⟩ := heq (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  let n : ℕ := m + 1
  let x₀ : ℤ → Fin 3 := fun _ ↦ 0
  let yₙ : ℤ → Fin 3 := fun i ↦ if i = (n : ℤ) then 1 else 0
  have hxy : dist x₀ yₙ < δ := by
    rw [cantorMetricSpace_dist]
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hm
    rw [abs_le] at hi
    exact (ite_eq_right (by omega : i ≠ (n : ℤ))).symm
  have hfar := hclose x₀ yₙ hxy n
  rw [cantorMetricSpace_dist] at hfar
  have h0 : (caGlobalRule exSec6_3_rule)^[n] x₀ 0 = 0 :=
    congrFun (caGlobalRule_const_zero_fixed exSec6_3_rule (by decide) n) 0
  have h1 : (caGlobalRule exSec6_3_rule)^[n] yₙ 0 = 1 := by
    rw [congrFun (exSec6_3_pulse_shift (n : ℤ) n) 0]; simp
  have hne : (caGlobalRule exSec6_3_rule)^[n] x₀ 0 ≠ (caGlobalRule exSec6_3_rule)^[n] yₙ 0 := by
    rw [h0, h1]; decide
  have hle : (1 : ℝ) ≤ cantorDist ((caGlobalRule exSec6_3_rule)^[n] x₀)
      ((caGlobalRule exSec6_3_rule)^[n] yₙ) := by
    simpa only [Int.natAbs_zero, pow_zero] using pow_half_natAbs_le_cantorDist hne
  linarith

/-- Third Section 6.1 non-uniform CA on `Fin 3`, fixing site `0` to `2` and applying
`exSec6_3_rule` elsewhere. -/
def exSec6_3 : NonUniformCA (Fin 3) where
  localRule i := if i = 0 then ⟨0, fun _ ↦ 2⟩ else exSec6_3_rule

/-- Pointwise evaluation of `exSec6_3.globalRule` at site `i : ℤ`. -/
theorem exSec6_3_globalRule_apply (z : ℤ → Fin 3) (i : ℤ) :
    exSec6_3.globalRule z i =
      if i = 0 then 2 else
        if z (i - 1) = 2 ∨ z i = 2 ∨ z (i + 1) = 2 then 2 else z (i + 1) := by
  rw [NonUniformCA.globalRule_apply]
  by_cases hi : i = 0
  · subst hi; rfl
  · have hloc : exSec6_3.localRule i = exSec6_3_rule := by simp [exSec6_3, hi]
    rw [hloc, ite_eq_right hi, ← caGlobalRule_apply]
    exact caGlobalRule_exSec6_3_apply z i

/-- `exSec6_3` is a `dν-CA` with cutoff `0` and default rule `exSec6_3_rule`. -/
theorem exSec6_3_isDNUCA : IsDNUCA exSec6_3 := by
  refine ⟨0, exSec6_3_rule, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi
  have hne : i ≠ 0 := by omega
  simp [exSec6_3, hne]

private lemma exSec6_3_spread_two (x : ℤ → Fin 3) (k : ℕ) (i : ℤ) (hi : |i| < (k : ℤ)) :
    exSec6_3.globalRule^[k] x i = 2 := by
  induction k generalizing i with
  | zero =>
    have habs := abs_nonneg i
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', exSec6_3_globalRule_apply]
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [ite_eq_right (by omega), ite_eq_left]
      right; right
      exact ih (i + 1) (by rw [abs_lt] at hi ⊢; omega)
    · simp
    · rw [ite_eq_right (by omega), ite_eq_left]
      left
      exact ih (i - 1) (by rw [abs_lt] at hi ⊢; omega)

private lemma exSec6_3_finite_prop (x y : ℤ → Fin 3) (k : ℕ) (M : ℤ)
    (hxy : ∀ j : ℤ, |j| ≤ M + (k : ℤ) → x j = y j) :
    ∀ i : ℤ, |i| ≤ M → exSec6_3.globalRule^[k] x i = exSec6_3.globalRule^[k] y i := by
  induction k generalizing M with
  | zero => intro i hi; exact hxy i (by simpa using hi)
  | succ k ih =>
    intro i hi
    have ih1 : ∀ j : ℤ, |j| ≤ M + 1 →
        exSec6_3.globalRule^[k] x j = exSec6_3.globalRule^[k] y j :=
      ih (M + 1) fun j hj ↦ hxy j (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      exSec6_3_globalRule_apply, exSec6_3_globalRule_apply]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [ite_eq_right hi0]
      rw [abs_le] at hi
      rw [ih1 (i - 1) (abs_le.mpr ⟨by omega, by omega⟩),
        ih1 i (abs_le.mpr ⟨by omega, by omega⟩),
        ih1 (i + 1) (abs_le.mpr ⟨by omega, by omega⟩)]

/-- `exSec6_3.globalRule` is equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_3_isEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    IsEquicontinuous exSec6_3.globalRule := by
  intro _ ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨(1 / 2 : ℝ) ^ (2 * n), by positivity, fun x y hxy k ↦ ?_⟩
  rw [cantorMetricSpace_dist] at hxy ⊢
  have hagree : ∀ j : ℤ, |j| ≤ ((2 * n : ℕ) : ℤ) → x j = y j :=
    cantorDist_lt_pow_half_iff.mp hxy
  refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hn
  rcases le_or_gt k n with hkn | hnk
  · exact exSec6_3_finite_prop x y k (n : ℤ) (fun j hj ↦ hagree j (by omega)) i hi
  · have hik : |i| < (k : ℤ) := by omega
    rw [exSec6_3_spread_two x k i hik, exSec6_3_spread_two y k i hik]

end ThirdExample

end Papers.arxiv_1107_5228

end
