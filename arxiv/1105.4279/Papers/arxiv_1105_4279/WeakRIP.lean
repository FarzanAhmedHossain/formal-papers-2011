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

public import Papers.arxiv_1105_4279.Defs
public import PaperLib.Probability.Concentration.UniformSubset

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Section V-A: The Weak Restricted Isometry Property (`arXiv:1105.4279v1`)

This module formalizes Section V-A (*The Weak Restricted Isometry Property*, lines 742–770) of
Dustin G. Mixon, Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and Sparse Signal
Processing"* (`arXiv:1105.4279v1`), proving **Theorem 14**
(`hasWeakRIP_of_hasStrongCoherenceProperty`) together with the reusable without-replacement
weighted Hoeffding concentration engine on finite injections and random permutations.

## Main declarations

* `Papers.«arxiv-1105.4279».finInjections`, `Papers.«arxiv-1105.4279».injMean`:
  injections `Fin r → α` landing in a finite set `U` and their uniform mean.
* `Papers.«arxiv-1105.4279».finInjections_mgf_le`,
  `Papers.«arxiv-1105.4279».finInjections_two_sided_tail_le`:
  inductive MGF and two-sided Hoeffding tail bounds for without-replacement weighted sums with
  antitone coordinate bounds.
* `Papers.«arxiv-1105.4279».selfInterference`, `Papers.«arxiv-1105.4279».selfInterferenceMean`,
  `Papers.«arxiv-1105.4279».norm_selfInterferenceMean_le`,
  `Papers.«arxiv-1105.4279».perm_selfInterference_tail_le`,
  `Papers.«arxiv-1105.4279».perm_selfInterference_norm_tail_le`:
  complex self-interference tail bounds under uniform random permutations (reused by Section V-B).
* `Papers.«arxiv-1105.4279».norm_toEuclideanLin_sq_sub_norm_sq`:
  energy expansion for unit norm frames.
* `Papers.«arxiv-1105.4279».hasWeakRIP_of_hasStrongCoherenceProperty_mul`,
  `Papers.«arxiv-1105.4279».hasWeakRIP_of_hasStrongCoherenceProperty`,
  `Papers.«arxiv-1105.4279».hasWeakRIP_strict_of_hasStrongCoherenceProperty`:
  **Theorem 14** (lines 765–769): Strong Coherence Property implies Weak RIP.
-/

public section

namespace Papers.arxiv_1105_4279

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

/-! ### Part 1: Without-Replacement Weighted Hoeffding Inequality on Injections -/

/-- Non-dependent `Fin.cons` prepending `u` to a tuple `w : Fin r → α`. -/
def finCons {α : Type*} {r : ℕ} (u : α) (w : Fin r → α) : Fin (r + 1) → α :=
  Fin.cons (α := fun _ ↦ α) u w

theorem finCons_zero {α : Type*} {r : ℕ} (u : α) (w : Fin r → α) :
    finCons u w 0 = u := by rfl

theorem finCons_succ {α : Type*} {r : ℕ} (u : α) (w : Fin r → α) (k : Fin r) :
    finCons u w k.succ = w k := by rfl

private lemma finCons_injective {α : Type*} {r : ℕ} (u : α) :
    Function.Injective (finCons u : (Fin r → α) → Fin (r + 1) → α) := fun _ _ h ↦
  funext fun k ↦ by simpa [finCons] using congrFun h k.succ

/-- All injective maps `Fin r → α` whose image is contained in `U`. -/
def finInjections {α : Type*} [DecidableEq α] : Finset α → (r : ℕ) → Finset (Fin r → α)
  | _, 0 => {Fin.elim0}
  | U, r + 1 => U.biUnion fun u ↦ (finInjections (U.erase u) r).image (finCons u)

theorem finInjections_zero {α : Type*} [DecidableEq α] (U : Finset α) :
    finInjections U 0 = {Fin.elim0} := by rfl

theorem finInjections_succ {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) :
    finInjections U (r + 1) =
      U.biUnion fun u ↦ (finInjections (U.erase u) r).image (finCons u) := by rfl

theorem mem_finInjections_iff {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
    {w : Fin r → α} :
    w ∈ finInjections U r ↔ Function.Injective w ∧ ∀ k : Fin r, w k ∈ U := by
  induction r generalizing U with
  | zero =>
    rw [finInjections_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩,
      fun _ ↦ funext fun a ↦ Fin.elim0 a⟩
  | succ r ih =>
    rw [finInjections_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hw⟩
      rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
      rcases (ih (U := U.erase u)).mp hw' with ⟨hinj', hmem'⟩
      refine ⟨fun a b ↦ ?_, fun k ↦ Fin.cases (by simpa [finCons] using hu)
        (fun k' ↦ Finset.mem_of_mem_erase (hmem' k')) k⟩
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
      · rfl
      · rw [finCons_zero, finCons_succ] at hab
        exact absurd hab.symm (Finset.ne_of_mem_erase (hmem' b'))
      · rw [finCons_zero, finCons_succ] at hab
        exact absurd hab (Finset.ne_of_mem_erase (hmem' a'))
      · rw [finCons_succ, finCons_succ] at hab
        exact congrArg Fin.succ (hinj' hab)
    · rintro ⟨hinj, hmem⟩
      refine ⟨w 0, hmem 0, Finset.mem_image.mpr ⟨w ∘ Fin.succ, ?_, Fin.cons_self_tail w⟩⟩
      rw [ih]
      exact ⟨hinj.comp (Fin.succ_injective r), fun k ↦
        Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero k (hinj h), hmem k.succ⟩⟩

private lemma finInjections_pairwiseDisjoint {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) :
    (U : Set α).PairwiseDisjoint
      (fun u ↦ (finInjections (U.erase u) r).image (finCons u)) := by
  intro u₁ _ u₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨w₁, _, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨w₂, _, heq⟩
  exact hne (by simpa [finCons_zero] using (congrFun heq 0).symm)

theorem sum_finInjections_succ {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) (g : (Fin (r + 1) → α) → ℝ) :
    ∑ w ∈ finInjections U (r + 1), g w =
      ∑ u ∈ U, ∑ w' ∈ finInjections (U.erase u) r, g (finCons u w') := by
  rw [finInjections_succ, Finset.sum_biUnion (finInjections_pairwiseDisjoint U r)]
  exact Finset.sum_congr rfl fun u _ ↦
    Finset.sum_image (fun _ _ _ _ h ↦ finCons_injective u h)

private lemma succ_mul_descFactorial (m r : ℕ) :
    (m + 1) * m.descFactorial r = (m + 1).descFactorial (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← ih,
      show m + 1 - (r + 1) = m - r by omega]
    ring

theorem card_finInjections {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) :
    (finInjections U r).card = U.card.descFactorial r := by
  induction r generalizing U with
  | zero => simp [finInjections_zero]
  | succ r ih =>
    rw [finInjections_succ, Finset.card_biUnion (finInjections_pairwiseDisjoint U r)]
    have hterm : ∀ u ∈ U,
        ((finInjections (U.erase u) r).image (finCons u)).card =
          (U.card - 1).descFactorial r := fun u hu ↦ by
      rw [Finset.card_image_of_injective _ (finCons_injective u), ih, Finset.card_erase_of_mem hu]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · simp [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm, Nat.succ_sub_one]
      exact succ_mul_descFactorial m r

theorem card_finInjections_pos {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
    (hr : r ≤ U.card) :
    0 < (finInjections U r).card := by
  rw [card_finInjections]
  exact Nat.descFactorial_pos.mpr hr

/-- Mean of `∑ k : Fin r, f k (w k)` over uniform injections `w ∈ finInjections U r`. -/
noncomputable def injMean {α : Type*} (U : Finset α) (r : ℕ) (f : Fin r → α → ℝ) : ℝ :=
  ∑ k : Fin r, (∑ u ∈ U, f k u) / (U.card : ℝ)

theorem injMean_def {α : Type*} (U : Finset α) (r : ℕ) (f : Fin r → α → ℝ) :
    injMean U r f = ∑ k : Fin r, (∑ u ∈ U, f k u) / (U.card : ℝ) := by rfl

private lemma inj_step_decomp {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) (hr : r + 1 ≤ U.card) (f : Fin (r + 1) → α → ℝ)
    {u : α} (hu : u ∈ U) (w' : Fin r → α) :
    let c₀ : α → ℝ := fun v ↦ f 0 v - ((U.card : ℝ) - 1)⁻¹ * ∑ k : Fin r, f k.succ v
    (∑ k : Fin (r + 1), f k (finCons u w' k)) - injMean U (r + 1) f =
      (c₀ u - (∑ v ∈ U, c₀ v) / (U.card : ℝ)) +
        ((∑ k : Fin r, f k.succ (w' k)) - injMean (U.erase u) r (fun k ↦ f k.succ)) := by
  intro c₀
  rcases r with _ | r
  · simp [c₀, injMean, finCons_zero]
  · have hN_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hN1_ne : (U.card : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (U.card : ℝ) := Nat.one_lt_cast.mpr (by omega)
      linarith
    have herase_card : ((U.erase u).card : ℝ) = (U.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_c₀ : ∑ v ∈ U, c₀ v =
        (∑ v ∈ U, f 0 v) - ((U.card : ℝ) - 1)⁻¹ * ∑ k : Fin (r + 1), ∑ v ∈ U, f k.succ v := by
      simp only [c₀, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2; exact Finset.sum_comm
    have hmean_erase : injMean (U.erase u) (r + 1) (fun k ↦ f k.succ) =
        ((∑ k : Fin (r + 1), ∑ v ∈ U, f k.succ v) - ∑ k : Fin (r + 1), f k.succ u) /
          ((U.card : ℝ) - 1) := by
      simp only [injMean, herase_card, ← Finset.sum_div, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_erase_eq_sub hu
    have hmean_full : injMean U (r + 1 + 1) f =
        (∑ v ∈ U, f 0 v) / (U.card : ℝ) +
          (∑ k : Fin (r + 1), ∑ v ∈ U, f k.succ v) / (U.card : ℝ) := by
      rw [injMean, Fin.sum_univ_succ, ← Finset.sum_div]
    rw [Fin.sum_univ_succ, finCons_zero]
    simp only [finCons_succ]
    rw [hmean_full, hmean_erase, hsum_c₀]
    dsimp only [c₀]
    field_simp [hN_ne, hN1_ne]
    ring

/-- **Inductive MGF bound for without-replacement weighted sums** with antitone coordinate bounds
`B 0 ≥ B 1 ≥ ... ≥ B (r - 1) ≥ 0`. -/
theorem finInjections_mgf_le {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) (hr : r ≤ U.card)
    (f : Fin r → α → ℝ) (B : Fin r → ℝ)
    (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hf : ∀ k, ∀ u ∈ U, |f k u| ≤ B k) (θ : ℝ) :
    (∑ w ∈ finInjections U r,
      Real.exp (θ * ((∑ k : Fin r, f k (w k)) - injMean U r f))) /
        ((finInjections U r).card : ℝ) ≤
      Real.exp (2 * θ ^ 2 * ∑ k : Fin r, B k ^ 2) := by
  induction r generalizing U with
  | zero => simp [finInjections_zero, injMean]
  | succ r ih =>
    have hU_nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
    let c₀ : α → ℝ := fun v ↦ f 0 v - ((U.card : ℝ) - 1)⁻¹ * ∑ k : Fin r, f k.succ v
    have hc₀_bound : ∀ v ∈ U, |c₀ v| ≤ 2 * B 0 := fun v hv ↦ by
      rcases r with _ | r'
      · simp only [c₀, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero]
        linarith [hf 0 v hv, hB_nonneg 0]
      · have hN1_pos : (0 : ℝ) < (U.card : ℝ) - 1 := by
          have : (1 : ℝ) < (U.card : ℝ) := Nat.one_lt_cast.mpr (by omega); linarith
        have hr_le : ((r' + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) - 1 := by
          have : ((r' + 1 : ℕ) : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hr
          linarith
        have htail : |∑ k : Fin (r' + 1), f k.succ v| ≤ ((r' + 1 : ℕ) : ℝ) * B 0 :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun k _ ↦
              (hf k.succ v hv).trans (hB_anti (Fin.zero_le k.succ))).trans_eq (by simp)
        have hdiv : ((U.card : ℝ) - 1)⁻¹ * |∑ k : Fin (r' + 1), f k.succ v| ≤ B 0 :=
          (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hN1_pos.le)).trans <|
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (hB_nonneg 0))
              (inv_nonneg.mpr hN1_pos.le)).trans_eq (inv_mul_cancel_left₀ hN1_pos.ne' _)
        have htri : |c₀ v| ≤ |f 0 v| + ((U.card : ℝ) - 1)⁻¹ * |∑ k : Fin (r' + 1), f k.succ v| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
        linarith [hf 0 v hv]
    have hstep0 : ∑ u ∈ U, Real.exp (θ * (c₀ u - (∑ v ∈ U, c₀ v) / (U.card : ℝ))) ≤
        (U.card : ℝ) * Real.exp (2 * θ ^ 2 * B 0 ^ 2) := by
      have hhoeff := ProbabilityTheory.finset_exp_mul_sub_mean_le hU_nonempty
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hB_nonneg 0))
        (fun x hx y hy ↦ by linarith [abs_sub (c₀ x) (c₀ y), hc₀_bound x hx, hc₀_bound y hy]) θ
      rw [show θ ^ 2 * (4 * B 0) ^ 2 / 8 = 2 * θ ^ 2 * B 0 ^ 2 by ring] at hhoeff
      exact ((div_le_iff₀ hU_pos).mp hhoeff).trans_eq (mul_comm _ _)
    have hinner : ∀ u ∈ U,
        ∑ w' ∈ finInjections (U.erase u) r,
          Real.exp (θ * ((∑ k : Fin (r + 1), f k (finCons u w' k)) - injMean U (r + 1) f)) ≤
        Real.exp (θ * (c₀ u - (∑ v ∈ U, c₀ v) / (U.card : ℝ))) *
          (((U.card - 1).descFactorial r : ℝ) *
            Real.exp (2 * θ ^ 2 * ∑ k : Fin r, B k.succ ^ 2)) := fun u hu ↦ by
      have hr_erase : r ≤ (U.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
      have hih := ih (U.erase u) hr_erase (fun k ↦ f k.succ) (fun k ↦ B k.succ)
        (fun k ↦ hB_nonneg k.succ) (fun _ _ h ↦ hB_anti (Fin.succ_le_succ_iff.mpr h))
        (fun k v hv ↦ hf k.succ v (Finset.mem_of_mem_erase hv))
      have hih_mul :
          ∑ w' ∈ finInjections (U.erase u) r,
            Real.exp (θ * ((∑ k : Fin r, f k.succ (w' k)) -
              injMean (U.erase u) r (fun k ↦ f k.succ))) ≤
            ((U.card - 1).descFactorial r : ℝ) *
              Real.exp (2 * θ ^ 2 * ∑ k : Fin r, B k.succ ^ 2) := by
        have hcard_eq : ((finInjections (U.erase u) r).card : ℝ) =
            ((U.card - 1).descFactorial r : ℝ) := by
          rw [card_finInjections, Finset.card_erase_of_mem hu]
        rw [← hcard_eq]
        exact ((div_le_iff₀ (Nat.cast_pos.mpr (card_finInjections_pos hr_erase))).mp hih).trans_eq
          (mul_comm _ _)
      have heq :
          ∑ w' ∈ finInjections (U.erase u) r,
            Real.exp (θ * ((∑ k : Fin (r + 1), f k (finCons u w' k)) - injMean U (r + 1) f)) =
          Real.exp (θ * (c₀ u - (∑ v ∈ U, c₀ v) / (U.card : ℝ))) *
            ∑ w' ∈ finInjections (U.erase u) r,
              Real.exp (θ * ((∑ k : Fin r, f k.succ (w' k)) -
                injMean (U.erase u) r (fun k ↦ f k.succ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        rw [inj_step_decomp U r hr f hu w', mul_add, Real.exp_add]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hih_mul (Real.exp_pos _).le
    have hcard_total :
        ((finInjections U (r + 1)).card : ℝ) =
          (U.card : ℝ) * ((U.card - 1).descFactorial r : ℝ) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U.card ≠ 0)
      rw [card_finInjections, hm, Nat.succ_sub_one, ← succ_mul_descFactorial m r, Nat.cast_mul]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (card_finInjections_pos hr)), sum_finInjections_succ]
    calc ∑ u ∈ U, ∑ w' ∈ finInjections (U.erase u) r,
            Real.exp (θ * ((∑ k : Fin (r + 1), f k (finCons u w' k)) - injMean U (r + 1) f))
        ≤ (∑ u ∈ U, Real.exp (θ * (c₀ u - (∑ v ∈ U, c₀ v) / (U.card : ℝ)))) *
            (((U.card - 1).descFactorial r : ℝ) *
              Real.exp (2 * θ ^ 2 * ∑ k : Fin r, B k.succ ^ 2)) :=
          (Finset.sum_le_sum hinner).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ ((U.card : ℝ) * Real.exp (2 * θ ^ 2 * B 0 ^ 2)) *
            (((U.card - 1).descFactorial r : ℝ) *
              Real.exp (2 * θ ^ 2 * ∑ k : Fin r, B k.succ ^ 2)) :=
          mul_le_mul_of_nonneg_right hstep0 (by positivity)
      _ = Real.exp (2 * θ ^ 2 * ∑ k : Fin (r + 1), B k ^ 2) *
            ((finInjections U (r + 1)).card : ℝ) := by
          rw [hcard_total, Fin.sum_univ_succ, mul_add, Real.exp_add]; ring

private lemma finInjections_upper_tail_le {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) (hr : r ≤ U.card)
    (f : Fin r → α → ℝ) (B : Fin r → ℝ)
    (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hf : ∀ k, ∀ u ∈ U, |f k u| ≤ B k)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V) (hBV : ∑ k : Fin r, B k ^ 2 ≤ V) :
    (((finInjections U r).filter (fun w ↦
      s ≤ (∑ k : Fin r, f k (w k)) - injMean U r f)).card : ℝ) /
        ((finInjections U r).card : ℝ) ≤
      Real.exp (- s ^ 2 / (8 * V)) := by
  set θ : ℝ := s / (4 * V)
  have hθ : 0 ≤ θ := div_nonneg hs (by positivity)
  have hcard_pos : (0 : ℝ) < ((finInjections U r).card : ℝ) :=
    Nat.cast_pos.mpr (card_finInjections_pos hr)
  have hmarkov :
      (((finInjections U r).filter (fun w ↦
        s ≤ (∑ k : Fin r, f k (w k)) - injMean U r f)).card : ℝ) * Real.exp (θ * s) ≤
      ∑ w ∈ finInjections U r, Real.exp (θ * ((∑ k : Fin r, f k (w k)) - injMean U r f)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hθ)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmgf := (finInjections_mgf_le U r hr f B hB_nonneg hB_anti hf θ).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBV (by positivity)))
  have hdiv :
      (((finInjections U r).filter (fun w ↦
        s ≤ (∑ k : Fin r, f k (w k)) - injMean U r f)).card : ℝ) /
          ((finInjections U r).card : ℝ) ≤
        Real.exp (2 * θ ^ 2 * V) / Real.exp (θ * s) := by
    rw [div_le_div_iff₀ hcard_pos (Real.exp_pos _)]
    linarith [(div_le_iff₀ hcard_pos).mp hmgf]
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; dsimp [θ]; field_simp [hV.ne']; ring

/-- **Two-sided without-replacement weighted Hoeffding inequality on injections**. -/
theorem finInjections_two_sided_tail_le {α : Type*} [DecidableEq α]
    (U : Finset α) (r : ℕ) (hr : r ≤ U.card)
    (f : Fin r → α → ℝ) (B : Fin r → ℝ)
    (hB_nonneg : ∀ k, 0 ≤ B k) (hB_anti : Antitone B)
    (hf : ∀ k, ∀ u ∈ U, |f k u| ≤ B k)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V) (hBV : ∑ k : Fin r, B k ^ 2 ≤ V) :
    (((finInjections U r).filter (fun w ↦
      s ≤ |(∑ k : Fin r, f k (w k)) - injMean U r f|)).card : ℝ) /
        ((finInjections U r).card : ℝ) ≤
      2 * Real.exp (- s ^ 2 / (8 * V)) := by
  have hup := finInjections_upper_tail_le U r hr f B hB_nonneg hB_anti hf hs hV hBV
  have hlo := finInjections_upper_tail_le U r hr (fun k u ↦ - f k u) B hB_nonneg hB_anti
    (fun k u hu ↦ by rw [abs_neg]; exact hf k u hu) hs hV hBV
  have hsub :
      (finInjections U r).filter (fun w ↦ s ≤ |(∑ k : Fin r, f k (w k)) - injMean U r f|) ⊆
      (finInjections U r).filter (fun w ↦ s ≤ (∑ k : Fin r, f k (w k)) - injMean U r f) ∪
      (finInjections U r).filter (fun w ↦
        s ≤ (∑ k : Fin r, - f k (w k)) - injMean U r (fun k u ↦ - f k u)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_mem, habs⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.sum_neg_distrib,
      show injMean U r (fun k u ↦ - f k u) = - injMean U r f by
        simp [injMean, Finset.sum_neg_distrib, neg_div]]
    rcases le_total 0 ((∑ k : Fin r, f k (w k)) - injMean U r f) with hpos | hneg
    · exact Or.inl ⟨hw_mem, by rwa [abs_of_nonneg hpos] at habs⟩
    · exact Or.inr ⟨hw_mem, by rw [abs_of_nonpos hneg] at habs; linarith⟩
  have hcard :
      (((finInjections U r).filter (fun w ↦
        s ≤ |(∑ k : Fin r, f k (w k)) - injMean U r f|)).card : ℝ) ≤
      (((finInjections U r).filter (fun w ↦
        s ≤ (∑ k : Fin r, f k (w k)) - injMean U r f)).card : ℝ) +
      (((finInjections U r).filter (fun w ↦
        s ≤ (∑ k : Fin r, - f k (w k)) - injMean U r (fun k u ↦ - f k u))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg (finInjections U r).card)
  rw [add_div] at hdiv; linarith

/-! ### Part 2: Lifting from Injections to Uniform Permutations -/

private lemma card_perm_fiber_eq {n : Type*} [Fintype n] [DecidableEq n]
    (i u : n) (T : Finset n) (hi : i ∉ T) (e : Fin T.card ≃ T)
    {w : Fin T.card → n} (hw : w ∈ finInjections (Finset.univ.erase u) T.card) :
    ((Finset.univ : Finset (Equiv.Perm n)).filter
      (fun π ↦ π i = u ∧ (fun k ↦ π (e k)) = w)).card =
      Nat.factorial (Fintype.card {x : n // x ∉ insert i T}) := by
  classical
  rcases mem_finInjections_iff.mp hw with ⟨hw_inj, hw_mem⟩
  have hu_not_img : u ∉ Finset.univ.image w := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    exact (Finset.ne_of_mem_erase (hw_mem k)) hk
  set D : Finset n := insert i T
  set C : Finset n := insert u (Finset.univ.image w)
  have hDC_card : D.card = C.card := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hu_not_img,
      Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  let toC : {x : n // x ∈ D} → {y : n // y ∈ C} := fun x ↦
    if hx : x.1 = i then ⟨u, Finset.mem_insert_self _ _⟩
    else ⟨w (e.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩),
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ _))⟩
  let ofC : {y : n // y ∈ C} → {x : n // x ∈ D} := fun y ↦
    if hy : y.1 = u then ⟨i, Finset.mem_insert_self _ _⟩
    else
      have hk : ∃ k : Fin T.card, w k = y.1 := by
        simpa using Finset.mem_image.mp ((Finset.mem_insert.mp y.2).resolve_left hy)
      ⟨(e (Classical.choose hk)).1, Finset.mem_insert_of_mem (e (Classical.choose hk)).2⟩
  let φ₀ : {x : n // x ∈ D} ≃ {y : n // y ∈ C} :=
    { toFun := toC
      invFun := ofC
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext; dsimp [toC, ofC]
        by_cases hxi : x = i
        · simp [hxi]
        · have hxT : x ∈ T := (Finset.mem_insert.mp hx).resolve_left hxi
          have hne : w (e.symm ⟨x, hxT⟩) ≠ u :=
            Finset.ne_of_mem_erase (hw_mem (e.symm ⟨x, hxT⟩))
          simp only [hxi, ↓reduceDIte, hne]
          have hch := Classical.choose_spec (show ∃ k, w k = w (e.symm ⟨x, hxT⟩) from ⟨_, rfl⟩)
          rw [hw_inj hch, Equiv.apply_symm_apply]
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext; dsimp [toC, ofC]
        by_cases hyu : y = u
        · simp [hyu]
        · have hex : ∃ k : Fin T.card, w k = y := by
            simpa using Finset.mem_image.mp ((Finset.mem_insert.mp hy).resolve_left hyu)
          have hne : (e (Classical.choose hex)).1 ≠ i :=
            fun h ↦ hi (h ▸ (e (Classical.choose hex)).2)
          simp only [hyu, ↓reduceDIte, hne]
          rw [e.symm_apply_apply]
          exact Classical.choose_spec hex }
  have hcond_iff : ∀ π : Equiv.Perm n,
      (π i = u ∧ (fun k ↦ π (e k)) = w) ↔ ∀ x : {x : n // x ∈ D}, π x.1 = (φ₀ x).1 := fun π ↦ by
    refine ⟨fun ⟨hπi, hπe⟩ ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨?_, funext fun k ↦ ?_⟩⟩
    · dsimp [φ₀, toC]
      by_cases hxi : x = i
      · simp [hxi, hπi]
      · have hxT : x ∈ T := (Finset.mem_insert.mp hx).resolve_left hxi
        simp only [hxi, ↓reduceDIte]
        simpa using congrFun hπe (e.symm ⟨x, hxT⟩)
    · simpa [φ₀, toC] using h ⟨i, Finset.mem_insert_self _ _⟩
    · have hne : (e k).1 ≠ i := fun h' ↦ hi (h' ▸ (e k).2)
      simpa [φ₀, toC, hne] using h ⟨(e k).1, Finset.mem_insert_of_mem (e k).2⟩
  let fiberEquiv :
      {π : Equiv.Perm n // π i = u ∧ (fun k ↦ π (e k)) = w} ≃
        ({x : n // x ∉ D} ≃ {y : n // y ∉ C}) :=
    { toFun := fun ⟨π, hπ⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨π x, fun hmem ↦ hx (by
            have h1 := (hcond_iff π).mp hπ (φ₀.symm ⟨π x, hmem⟩)
            rw [Equiv.apply_symm_apply] at h1
            rw [← π.injective h1]; exact (φ₀.symm ⟨π x, hmem⟩).2)⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, fun hmem ↦ hy (by
            have h1 := (hcond_iff π).mp hπ ⟨π.symm y, hmem⟩
            rw [Equiv.apply_symm_apply] at h1
            rw [h1]; exact (φ₀ ⟨π.symm y, hmem⟩).2)⟩
          left_inv := fun ⟨_, _⟩ ↦ by ext; simp
          right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
      invFun := fun ψ ↦
        let π : Equiv.Perm n :=
          (Equiv.sumCompl (· ∈ D)).symm.trans
            ((Equiv.sumCongr φ₀ ψ).trans (Equiv.sumCompl (· ∈ C)))
        ⟨π, (hcond_iff π).mpr fun ⟨x, hx⟩ ↦ by simp [π, Equiv.sumCompl_symm_apply_of_pos hx]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext x
        by_cases hx : x ∈ D
        · simp [Equiv.sumCompl_symm_apply_of_pos hx, (hcond_iff π).mp hπ ⟨x, hx⟩]
        · simp [Equiv.sumCompl_symm_apply_of_neg hx]
      right_inv := fun ψ ↦ by ext ⟨x, hx⟩; simp }
  have hcompl_equiv : {x : n // x ∉ D} ≃ {y : n // y ∉ C} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hDC_card])
  rw [← Fintype.card_subtype, Fintype.card_congr fiberEquiv,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) hcompl_equiv.symm), Fintype.card_perm]

private lemma perm_prob_le_of_finInjections {n : Type*} [Fintype n] [DecidableEq n]
    (i : n) (T : Finset n) (hi : i ∉ T) (e : Fin T.card ≃ T)
    (Q : n → (Fin T.card → n) → Prop) [∀ u, DecidablePred (Q u)] {B : ℝ}
    (hB : ∀ u : n,
      (((finInjections (Finset.univ.erase u) T.card).filter (Q u)).card : ℝ) ≤
        B * ((finInjections (Finset.univ.erase u) T.card).card : ℝ)) :
    ((Finset.univ.filter (fun π : Equiv.Perm n ↦ Q (π i) (fun k ↦ π (e k)))).card : ℝ) /
      (Fintype.card (Equiv.Perm n) : ℝ) ≤ B := by
  classical
  set C : ℕ := Nat.factorial (Fintype.card {x : n // x ∉ insert i T})
  have hpart : ∀ (R : Equiv.Perm n → Prop) [DecidablePred R],
      (Finset.univ.filter R).card =
        ∑ u : n, (Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ R π)).card := by
    intro R _
    rw [← Finset.card_biUnion]
    · congr 1; ext π; simp
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hfiber_sum : ∀ (u : n) (P : (Fin T.card → n) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ P (fun k ↦ π (e k)))).card =
        C * ((finInjections (Finset.univ.erase u) T.card).filter P).card := by
    intro u P _
    have hEq :
        Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ P (fun k ↦ π (e k))) =
        ((finInjections (Finset.univ.erase u) T.card).filter P).biUnion
          (fun w ↦ Finset.univ.filter
            (fun π : Equiv.Perm n ↦ π i = u ∧ (fun k ↦ π (e k)) = w)) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      refine ⟨fun ⟨hπi, hP⟩ ↦ ⟨fun k ↦ π (e k), ⟨?_, hP⟩, hπi, rfl⟩,
        fun ⟨_, ⟨_, hP⟩, hπi, hEq⟩ ↦ ⟨hπi, hEq ▸ hP⟩⟩
      rw [mem_finInjections_iff]
      exact ⟨π.injective.comp (Subtype.val_injective.comp e.injective), fun k ↦
        Finset.mem_erase.mpr
          ⟨fun h ↦ hi (π.injective (h.trans hπi.symm) ▸ (e k).2), Finset.mem_univ _⟩⟩
    rw [hEq, Finset.card_biUnion]
    · calc ∑ w ∈ (finInjections (Finset.univ.erase u) T.card).filter P,
              (Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ (fun k ↦ π (e k)) = w)).card
          = ∑ _w ∈ (finInjections (Finset.univ.erase u) T.card).filter P, C :=
            Finset.sum_congr rfl fun w hw ↦
              card_perm_fiber_eq i u T hi e (Finset.mem_filter.mp hw).1
        _ = C * ((finInjections (Finset.univ.erase u) T.card).filter P).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hnum :
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦ Q (π i) (fun k ↦ π (e k)))).card : ℝ) =
      (C : ℝ) * ∑ u : n,
        (((finInjections (Finset.univ.erase u) T.card).filter (Q u)).card : ℝ) := by
    rw [hpart (fun π ↦ Q (π i) (fun k ↦ π (e k))), Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcongr :
        Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ Q (π i) (fun k ↦ π (e k))) =
        Finset.univ.filter (fun π : Equiv.Perm n ↦ π i = u ∧ Q u (fun k ↦ π (e k))) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
    rw [hcongr, hfiber_sum u (Q u), Nat.cast_mul]
  have hden :
      (Fintype.card (Equiv.Perm n) : ℝ) =
      (C : ℝ) * ∑ u : n, ((finInjections (Finset.univ.erase u) T.card).card : ℝ) := by
    rw [show Fintype.card (Equiv.Perm n) = (Finset.univ.filter (fun _ : Equiv.Perm n ↦ True)).card
      by simp, hpart (fun _ ↦ True), Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simpa using congrArg (Nat.cast (R := ℝ)) (hfiber_sum u (fun _ ↦ True))
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) := by
    rw [Fintype.card_perm]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hperm_pos, hnum, hden]
  calc (C : ℝ) * ∑ u : n, (((finInjections (Finset.univ.erase u) T.card).filter (Q u)).card : ℝ)
      ≤ (C : ℝ) * ∑ u : n, (B * ((finInjections (Finset.univ.erase u) T.card).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hB u) (Nat.cast_nonneg C)
    _ = B * ((C : ℝ) * ∑ u : n, ((finInjections (Finset.univ.erase u) T.card).card : ℝ)) := by
        rw [← Finset.mul_sum]; ring

/-! ### Part 3: Complex Self-Interference Tail Bound -/

/-- Self-interference sum `∑ j ∈ T, x j * ⟪f_{π i}, f_{π j}⟫` for a permutation `π`. -/
noncomputable def selfInterference {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (x : n → 𝕜) (T : Finset n) (i : n) (π : Equiv.Perm n) : 𝕜 :=
  ∑ j ∈ T, x j * ⟪frameCol F (π i), frameCol F (π j)⟫_𝕜

theorem selfInterference_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (x : n → 𝕜) (T : Finset n) (i : n) (π : Equiv.Perm n) :
    selfInterference F x T i π =
      ∑ j ∈ T, x j * ⟪frameCol F (π i), frameCol F (π j)⟫_𝕜 := by rfl

/-- Conditional mean of `selfInterference F x T i π` given `π i = u`. -/
noncomputable def selfInterferenceMean {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (x : n → 𝕜) (T : Finset n) (u : n) : 𝕜 :=
  (∑ j ∈ T, x j) *
    (((Fintype.card n : ℝ) - 1)⁻¹ •
      ∑ w ∈ Finset.univ.erase u, ⟪frameCol F u, frameCol F w⟫_𝕜)

theorem selfInterferenceMean_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (x : n → 𝕜) (T : Finset n) (u : n) :
    selfInterferenceMean F x T u =
      (∑ j ∈ T, x j) *
        (((Fintype.card n : ℝ) - 1)⁻¹ •
          ∑ w ∈ Finset.univ.erase u, ⟪frameCol F u, frameCol F w⟫_𝕜) := by rfl

private lemma sum_norm_le_sqrt_card_mul_norm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (x : n → 𝕜) (T : Finset n) :
    ∑ j ∈ T, ‖x j‖ ≤ Real.sqrt (T.card : ℝ) * ‖WithLp.toLp 2 x‖ := by
  have hcs : (∑ j ∈ T, ‖x j‖) ^ 2 ≤ (T.card : ℝ) * ∑ j ∈ T, ‖x j‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j‖)
  have hsub : ∑ j ∈ T, ‖x j‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))

/-- Norm bound on the conditional self-interference mean in terms of `averageCoherence F`. -/
theorem norm_selfInterferenceMean_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (hN : 1 < Fintype.card n) (x : n → 𝕜)
    (T : Finset n) (u : n) :
    ‖selfInterferenceMean F x T u‖ ≤
      Real.sqrt (T.card : ℝ) * ‖WithLp.toLp 2 x‖ * averageCoherence F := by
  have hN1_pos : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card n : ℝ) := Nat.one_lt_cast.mpr hN; linarith
  rw [selfInterferenceMean_def, norm_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
  refine mul_le_mul ((norm_sum_le _ _).trans (sum_norm_le_sqrt_card_mul_norm x T)) ?_
    (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (norm_sum_inner_erase_le_averageCoherence F hN u)
    (inv_nonneg.mpr hN1_pos.le)).trans_eq (inv_mul_cancel_left₀ hN1_pos.ne' _)

private lemma exists_antitone_equiv {𝕜 n : Type*} [RCLike 𝕜] (x : n → 𝕜) (T : Finset n) :
    ∃ e : Fin T.card ≃ T, Antitone (fun k : Fin T.card ↦ ‖x (e k)‖) := by
  let e₀ : Fin T.card ≃ T := T.equivFin.symm
  let v : Fin T.card → ℝ := fun k ↦ - ‖x (e₀ k)‖
  refine ⟨(Tuple.sort v).trans e₀, fun a b hab ↦ ?_⟩
  have h := Tuple.monotone_sort v hab
  simp only [Equiv.trans_apply]
  dsimp [v] at h
  linarith

private lemma rclike_norm_lt_of_re_im {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} {s : ℝ}
    (hs : 0 ≤ s) (hre : |RCLike.re z| < s / Real.sqrt 2)
    (him : |RCLike.im z| < s / Real.sqrt 2) :
    ‖z‖ < s := by
  have hre2 : RCLike.re z ^ 2 < s ^ 2 / 2 := by
    have h1 := sq_lt_sq' (by linarith [abs_nonneg (RCLike.re z)]) hre
    rwa [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have him2 : RCLike.im z ^ 2 < s ^ 2 / 2 := by
    have h1 := sq_lt_sq' (by linarith [abs_nonneg (RCLike.im z)]) him
    rwa [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
  refine lt_of_pow_lt_pow_left₀ 2 hs ?_
  rw [RCLike.norm_sq_eq_def, ← sq, ← sq]
  linarith

/-- **Complex self-interference tail bound under uniform random permutations** (reused by both
Theorem 14 and Theorem 15). -/
theorem perm_selfInterference_tail_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (x : n → 𝕜) (T : Finset n) {i : n} (hi : i ∉ T)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V)
    (hV_ge : worstCaseCoherence F ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ V) :
    ((Finset.univ.filter (fun π : Equiv.Perm n ↦
      s ≤ ‖selfInterference F x T i π - selfInterferenceMean F x T (π i)‖)).card : ℝ) /
        (Fintype.card (Equiv.Perm n) : ℝ) ≤
      4 * Real.exp (- s ^ 2 / (16 * V)) := by
  classical
  obtain ⟨e, he_anti⟩ := exists_antitone_equiv x T
  have hT_le_card : T.card ≤ Fintype.card n - 1 := by
    have hsub : T ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h' ↦ hi (h' ▸ hj), Finset.mem_univ j⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h
  let Q : n → (Fin T.card → n) → Prop := fun u w ↦
    s ≤ ‖(∑ k : Fin T.card, x (e k) * ⟪frameCol F u, frameCol F (w k)⟫_𝕜) -
      selfInterferenceMean F x T u‖
  have hfilter_eq :
      Finset.univ.filter (fun π : Equiv.Perm n ↦
        s ≤ ‖selfInterference F x T i π - selfInterferenceMean F x T (π i)‖) =
      Finset.univ.filter (fun π : Equiv.Perm n ↦ Q (π i) (fun k ↦ π (e k))) := by
    ext π
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Q, selfInterference_def]
    have hsum : ∑ j ∈ T, x j * ⟪frameCol F (π i), frameCol F (π j)⟫_𝕜 =
        ∑ k : Fin T.card, x (e k) * ⟪frameCol F (π i), frameCol F (π (e k))⟫_𝕜 := by
      rw [← Finset.sum_coe_sort T (fun j ↦ x j * ⟪frameCol F (π i), frameCol F (π j)⟫_𝕜)]
      exact (Equiv.sum_comp e (fun j : T ↦ x j.1 * ⟪frameCol F (π i), frameCol F (π j.1)⟫_𝕜)).symm
    rw [hsum]
  rw [hfilter_eq]
  refine perm_prob_le_of_finInjections i T hi e Q fun u ↦ ?_
  set U : Finset n := Finset.univ.erase u
  have hr : T.card ≤ U.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; exact hT_le_card
  have hU_card_cast : (U.card : ℝ) = (Fintype.card n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u⟩), Nat.cast_one]
  let B : Fin T.card → ℝ := fun k ↦ worstCaseCoherence F * ‖x (e k)‖
  have hB_nonneg : ∀ k, 0 ≤ B k := fun k ↦ mul_nonneg (worstCaseCoherence_nonneg F) (norm_nonneg _)
  have hB_anti : Antitone B := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (he_anti h) (worstCaseCoherence_nonneg F)
  have hBV : ∑ k : Fin T.card, B k ^ 2 ≤ V := by
    have hsum_sq : ∑ k : Fin T.card, ‖x (e k)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [show ∑ k : Fin T.card, ‖x (e k)‖ ^ 2 = ∑ j ∈ T, ‖x j‖ ^ 2 from by
        rw [← Finset.sum_coe_sort T (fun j ↦ ‖x j‖ ^ 2)]
        exact Equiv.sum_comp e (fun j : T ↦ ‖x j.1‖ ^ 2), EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    calc ∑ k : Fin T.card, B k ^ 2
        = worstCaseCoherence F ^ 2 * ∑ k : Fin T.card, ‖x (e k)‖ ^ 2 := by
          simp only [B, mul_pow, ← Finset.mul_sum]
      _ ≤ worstCaseCoherence F ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ ≤ V := hV_ge
  let fre : Fin T.card → n → ℝ := fun k v ↦ RCLike.re (x (e k) * ⟪frameCol F u, frameCol F v⟫_𝕜)
  let fim : Fin T.card → n → ℝ := fun k v ↦ RCLike.im (x (e k) * ⟪frameCol F u, frameCol F v⟫_𝕜)
  have hnorm_bound :
      ∀ k, ∀ v ∈ U, ‖x (e k) * ⟪frameCol F u, frameCol F v⟫_𝕜‖ ≤ B k := fun k v hv ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_inner_le_worstCaseCoherence F (Finset.ne_of_mem_erase hv).symm) (norm_nonneg _)
  have hsumT : ∑ j ∈ T, x j = ∑ k : Fin T.card, x (e k) := by
    rw [← Finset.sum_coe_sort T x]; exact (Equiv.sum_comp e (fun j : T ↦ x j.1)).symm
  have hmean_re : RCLike.re (selfInterferenceMean F x T u) = injMean U T.card fre := by
    rw [selfInterferenceMean_def, injMean_def, hsumT, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, ← hU_card_cast,
      inv_mul_eq_div, Finset.mul_sum, map_sum]
  have hmean_im : RCLike.im (selfInterferenceMean F x T u) = injMean U T.card fim := by
    rw [selfInterferenceMean_def, injMean_def, hsumT, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, RCLike.real_smul_eq_coe_mul, RCLike.im_ofReal_mul, ← hU_card_cast,
      inv_mul_eq_div, Finset.mul_sum, map_sum]
  set s' : ℝ := s / Real.sqrt 2
  have hs' : 0 ≤ s' := div_nonneg hs (Real.sqrt_nonneg _)
  have hre_tail := finInjections_two_sided_tail_le U T.card hr fre B hB_nonneg hB_anti
    (fun k v hv ↦ (RCLike.abs_re_le_norm _).trans (hnorm_bound k v hv)) hs' hV hBV
  have him_tail := finInjections_two_sided_tail_le U T.card hr fim B hB_nonneg hB_anti
    (fun k v hv ↦ (RCLike.abs_im_le_norm _).trans (hnorm_bound k v hv)) hs' hV hBV
  have hsub :
      (finInjections U T.card).filter (Q u) ⊆
      (finInjections U T.card).filter (fun w ↦
        s' ≤ |(∑ k : Fin T.card, fre k (w k)) - injMean U T.card fre|) ∪
      (finInjections U T.card).filter (fun w ↦
        s' ≤ |(∑ k : Fin T.card, fim k (w k)) - injMean U T.card fim|) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_mem, hQ⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot; push Not at hnot
    have hre_lt : |RCLike.re ((∑ k : Fin T.card, x (e k) * ⟪frameCol F u, frameCol F (w k)⟫_𝕜) -
        selfInterferenceMean F x T u)| < s' := by
      rw [map_sub, map_sum, hmean_re]; exact hnot.1 hw_mem
    have him_lt : |RCLike.im ((∑ k : Fin T.card, x (e k) * ⟪frameCol F u, frameCol F (w k)⟫_𝕜) -
        selfInterferenceMean F x T u)| < s' := by
      rw [map_sub, map_sum, hmean_im]; exact hnot.2 hw_mem
    exact absurd (rclike_norm_lt_of_re_im hs hre_lt him_lt) (not_lt.mpr hQ)
  have hcard_le :
      (((finInjections U T.card).filter (Q u)).card : ℝ) ≤
      (((finInjections U T.card).filter (fun w ↦
        s' ≤ |(∑ k : Fin T.card, fre k (w k)) - injMean U T.card fre|)).card : ℝ) +
      (((finInjections U T.card).filter (fun w ↦
        s' ≤ |(∑ k : Fin T.card, fim k (w k)) - injMean U T.card fim|)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hexp_eq : - s' ^ 2 / (8 * V) = - s ^ 2 / (16 * V) := by
    dsimp [s']; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hexp_eq] at hre_tail him_tail
  have hcard_pos : (0 : ℝ) < ((finInjections U T.card).card : ℝ) :=
    Nat.cast_pos.mpr (card_finInjections_pos hr)
  linarith [(div_le_iff₀ hcard_pos).mp hre_tail, (div_le_iff₀ hcard_pos).mp him_tail]

/-- Uncentered complex self-interference tail bound combining `norm_selfInterferenceMean_le` and
`perm_selfInterference_tail_le`. -/
theorem perm_selfInterference_norm_tail_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (hN : 1 < Fintype.card n)
    (x : n → 𝕜) (T : Finset n) {i : n} (hi : i ∉ T)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V)
    (hV_ge : worstCaseCoherence F ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ V) :
    ((Finset.univ.filter (fun π : Equiv.Perm n ↦
      Real.sqrt (T.card : ℝ) * ‖WithLp.toLp 2 x‖ * averageCoherence F + s ≤
        ‖selfInterference F x T i π‖)).card : ℝ) /
        (Fintype.card (Equiv.Perm n) : ℝ) ≤
      4 * Real.exp (- s ^ 2 / (16 * V)) := by
  have hsub :
      Finset.univ.filter (fun π : Equiv.Perm n ↦
        Real.sqrt (T.card : ℝ) * ‖WithLp.toLp 2 x‖ * averageCoherence F + s ≤
          ‖selfInterference F x T i π‖) ⊆
      Finset.univ.filter (fun π : Equiv.Perm n ↦
        s ≤ ‖selfInterference F x T i π - selfInterferenceMean F x T (π i)‖) := fun π hπ ↦ by
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have htri := norm_add_le (selfInterferenceMean F x T (π i))
      (selfInterference F x T i π - selfInterferenceMean F x T (π i))
    simp only [add_sub_cancel] at htri
    linarith [hπ.2, norm_selfInterferenceMean_le F hN x T (π i)]
  have hcard :
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦
        Real.sqrt (T.card : ℝ) * ‖WithLp.toLp 2 x‖ * averageCoherence F + s ≤
          ‖selfInterference F x T i π‖)).card : ℝ) ≤
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦
        s ≤ ‖selfInterference F x T i π - selfInterferenceMean F x T (π i)‖)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)).trans
    (perm_selfInterference_tail_le F x T hi hs hV hV_ge)

/-! ### Part 4: Energy Identity and Theorem 14 (Weak RIP) -/

/-- Energy expansion for a unit norm frame `F`: `‖F y‖² - ‖y‖²` equals the real part of the
off-diagonal quadratic form over the support of `y`. -/
theorem norm_toEuclideanLin_sq_sub_norm_sq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) (y : n → 𝕜) :
    ‖F.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 - ‖WithLp.toLp 2 y‖ ^ 2 =
      RCLike.re (∑ i ∈ supportFinset y,
        star (y i) * ∑ j ∈ (supportFinset y).erase i, y j * ⟪frameCol F i, frameCol F j⟫_𝕜) := by
  have hnorm_Fy :
      ((‖F.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 : ℝ) : 𝕜) =
        ∑ i : n, ∑ j : n, star (y i) * y j * ⟪frameCol F i, frameCol F j⟫_𝕜 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
    have hcoord : ∀ k : m, (F.toEuclideanLin (WithLp.toLp 2 y)).ofLp k = ∑ j : n, F k j * y j :=
      fun k ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [inner_frameCol]
    simp only [PiLp.inner_apply, RCLike.inner_apply, hcoord, ← starRingEnd_apply,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit :
      (∑ i : n, ∑ j : n, star (y i) * y j * ⟪frameCol F i, frameCol F j⟫_𝕜) =
        ((‖WithLp.toLp 2 y‖ ^ 2 : ℝ) : 𝕜) +
          ∑ i : n, star (y i) *
            ∑ j ∈ Finset.univ.erase i, y j * ⟪frameCol F i, frameCol F j⟫_𝕜 := by
    have hrow : ∀ i : n,
        ∑ j : n, star (y i) * y j * ⟪frameCol F i, frameCol F j⟫_𝕜 =
          ((‖y i‖ ^ 2 : ℝ) : 𝕜) +
            star (y i) *
              ∑ j ∈ Finset.univ.erase i, y j * ⟪frameCol F i, frameCol F j⟫_𝕜 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hF.inner_self i, mul_one, Finset.mul_sum]
      congr 1
      · rw [mul_comm, ← starRingEnd_apply, RCLike.mul_conj, RCLike.ofReal_pow]
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1; rw [EuclideanSpace.norm_sq_eq]; push_cast; rfl
  have hsupp :
      (∑ i : n, star (y i) * ∑ j ∈ Finset.univ.erase i, y j * ⟪frameCol F i, frameCol F j⟫_𝕜) =
        ∑ i ∈ supportFinset y,
          star (y i) * ∑ j ∈ (supportFinset y).erase i, y j * ⟪frameCol F i, frameCol F j⟫_𝕜 := by
    symm
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [not_ne_iff.mp (mt mem_supportFinset_iff.mpr hi)]).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) fun j hj hj' ↦ ?_
    have hj_not : j ∉ supportFinset y := fun hm ↦
      hj' (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hm⟩)
    simp [not_ne_iff.mp (mt mem_supportFinset_iff.mpr hj_not)]
  have hre := congrArg (RCLike.re (K := 𝕜)) (hnorm_Fy.trans (hsplit.trans (by rw [hsupp])))
  simp only [RCLike.ofReal_re, map_add] at hre
  linarith

private lemma abs_energy_diff_le_of_selfInterference_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F)
    (x : n → 𝕜) (π : Equiv.Perm n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ supportFinset x,
      ‖selfInterference F x ((supportFinset x).erase i) i π‖ ≤ B) :
    |‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 -
        ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2| ≤
      Real.sqrt ((supportFinset x).card : ℝ) * ‖WithLp.toLp 2 x‖ * B := by
  set y : n → 𝕜 := permuteVec π x
  rw [norm_toEuclideanLin_sq_sub_norm_sq hF y]
  have hsupp_y : supportFinset y = (supportFinset x).map π.toEmbedding := by
    ext j
    simp only [mem_supportFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun hj ↦ ⟨π.symm j, ?_, Equiv.apply_symm_apply π j⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
    · simpa [y, permuteVec_apply] using hj
    · subst h; simpa [y, permuteVec_apply] using hi
  have hinner_eq : ∀ i ∈ supportFinset x,
      ∑ q ∈ (supportFinset y).erase (π i), y q * ⟪frameCol F (π i), frameCol F q⟫_𝕜 =
        selfInterference F x ((supportFinset x).erase i) i π := fun i _ ↦ by
    have herase : (supportFinset y).erase (π i) =
        ((supportFinset x).erase i).map π.toEmbedding := by
      ext q
      simp only [Finset.mem_erase, hsupp_y, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨hne, j, hj, h⟩ ↦ ⟨j, ⟨fun h' ↦ hne (h' ▸ h.symm), hj⟩, h⟩,
        fun ⟨j, ⟨hne, hj⟩, h⟩ ↦ ⟨fun h' ↦ hne (π.injective (h.trans h')), j, hj, h⟩⟩
    rw [herase, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [y, permuteVec_apply]
  have houter :
      ∑ l ∈ supportFinset y,
        star (y l) * ∑ q ∈ (supportFinset y).erase l, y q * ⟪frameCol F l, frameCol F q⟫_𝕜 =
      ∑ i ∈ supportFinset x,
        star (x i) * selfInterference F x ((supportFinset x).erase i) i π := by
    rw [Finset.sum_congr hsupp_y (fun _ _ ↦ rfl), Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Equiv.coe_toEmbedding, hinner_eq i hi]
    simp [y, permuteVec_apply]
  rw [houter]
  calc |RCLike.re (∑ i ∈ supportFinset x,
          star (x i) * selfInterference F x ((supportFinset x).erase i) i π)|
      ≤ ∑ i ∈ supportFinset x,
          ‖star (x i) * selfInterference F x ((supportFinset x).erase i) i π‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ (∑ i ∈ supportFinset x, ‖x i‖) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hbound i hi) (norm_nonneg _)
    _ ≤ Real.sqrt ((supportFinset x).card : ℝ) * ‖WithLp.toLp 2 x‖ * B :=
        mul_le_mul_of_nonneg_right (sum_norm_le_sqrt_card_mul_norm x (supportFinset x)) hB

private lemma one_le_log_of_ge_three {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have hexp : Real.exp 1 ≤ (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)

private lemma coherence_mul_of_le_min {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {K : ℕ} {δ : ℝ}
    (hK : 2 * (K : ℝ) * Real.log (Fintype.card n) ≤
      min (δ ^ 2 / (100 * worstCaseCoherence F ^ 2)) (Fintype.card m : ℝ)) :
    200 * (K : ℝ) * Real.log (Fintype.card n) * worstCaseCoherence F ^ 2 ≤ δ ^ 2 ∧
      2 * (K : ℝ) * Real.log (Fintype.card n) ≤ (Fintype.card m : ℝ) := by
  refine ⟨?_, hK.trans (min_le_right _ _)⟩
  by_cases hμ0 : worstCaseCoherence F = 0
  · simp [hμ0, sq_nonneg]
  · have hpos : 0 < 100 * worstCaseCoherence F ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero hμ0)
    linarith [(le_div_iff₀ hpos).mp (hK.trans (min_le_left _ _))]

private lemma weakRIP_failure_prob_lt {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F : Matrix m n 𝕜} (hSCP : HasStrongCoherenceProperty F)
    (hN : 1 ≤ Fintype.card n) {K : ℕ} (hK_pos : 1 ≤ K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hK_coh : 200 * (K : ℝ) * Real.log (Fintype.card n) * worstCaseCoherence F ^ 2 ≤ δ ^ 2)
    (hK_M : 2 * (K : ℝ) * Real.log (Fintype.card n) ≤ (Fintype.card m : ℝ))
    {x : n → 𝕜} (hx : IsKSparse K x) :
    1 - 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 <
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦
        (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
          ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
        ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
          (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm n) : ℝ) := by
  classical
  rcases hasStrongCoherenceProperty_iff.mp hSCP with ⟨hF, _, hSCP2⟩
  have hx_card : (supportFinset x).card ≤ K := isKSparse_iff.mp hx
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) := by
    rw [Fintype.card_perm]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  set good : Finset (Equiv.Perm n) :=
    Finset.univ.filter (fun π : Equiv.Perm n ↦
      (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
        ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
      ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
        (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2)
  have hgood_nonneg : 0 ≤ ((good).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) := by positivity
  by_cases hN3 : Fintype.card n < 3
  · rcases (by omega : Fintype.card n = 1 ∨ Fintype.card n = 2) with hN1 | hN2
    · have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
      have hlt : 1 - 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 < 0 := by
        rw [hN1]; norm_num; linarith
      exact hlt.trans_le hgood_nonneg
    · by_cases hK2 : 2 ≤ K
      · have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        have hlt : 1 - 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 < 0 := by
          rw [hN2]; norm_num; linarith
        exact hlt.trans_le hgood_nonneg
      · have hK1 : K = 1 := by omega
        subst hK1
        have hgood_all : good = Finset.univ := by
          ext π; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hcard_p : (supportFinset (permuteVec π x)).card ≤ 1 := by
            have heq : supportFinset (permuteVec π x) = (supportFinset x).image π := by
              ext j; simp only [mem_supportFinset_iff, permuteVec_apply, Finset.mem_image]
              exact ⟨fun hj ↦ ⟨π.symm j, hj, π.apply_symm_apply j⟩,
                fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi⟩
            rw [heq, Finset.card_image_of_injective _ π.injective]; exact hx_card
          have hdiff := norm_toEuclideanLin_sq_sub_norm_sq hF (permuteVec π x)
          have hsum0 : ∑ i ∈ supportFinset (permuteVec π x),
              star (permuteVec π x i) *
                ∑ j ∈ (supportFinset (permuteVec π x)).erase i,
                  permuteVec π x j * ⟪frameCol F i, frameCol F j⟫_𝕜 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have herase : (supportFinset (permuteVec π x)).erase i = ∅ := by
              rw [Finset.erase_eq_empty_iff]
              exact Or.inr (Finset.Subset.antisymm
                (fun j hj ↦ Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard_p j hj i hi))
                (Finset.singleton_subset_iff.mpr hi))
            simp [herase]
          rw [hsum0, map_zero] at hdiff
          have hnorm_eq : ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 =
              ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 := sub_eq_zero.mp hdiff
          rw [hnorm_eq]
          have hsq : 0 ≤ ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 := sq_nonneg _
          exact ⟨by nlinarith, by nlinarith⟩
        rw [hgood_all, Finset.card_univ, div_self hperm_pos.ne', hN2]; norm_num
  have hN_ge3 : 3 ≤ Fintype.card n := by omega
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : 1 < Fintype.card n := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log (Fintype.card n) := one_le_log_of_ge_three hN_ge3
  have hlog_pos : 0 < Real.log (Fintype.card n) := by linarith
  have h4K_pos : 0 < 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 := by positivity
  by_cases hx0 : x = 0
  · have hgood_all : good = Finset.univ := by
      ext π; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpy : WithLp.toLp 2 (permuteVec π x) = 0 := by ext j; simp [hx0]
      rw [hpy, map_zero, norm_zero]; norm_num
    rw [hgood_all, Finset.card_univ, div_self hperm_pos.ne']; linarith
  · have hsupp_nonempty : (supportFinset x).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra h; push Not at h; exact hx0 (funext h)
      exact ⟨j, mem_supportFinset_iff.mpr hj⟩
    have hx_norm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦
      hx0 (funext fun j ↦ by simpa using congrFun (congrArg WithLp.ofLp h) j)
    by_cases hμ0 : worstCaseCoherence F = 0
    · have hgood_all : good = Finset.univ := by
        ext π; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hzero : ∀ i ∈ supportFinset x,
            ‖selfInterference F x ((supportFinset x).erase i) i π‖ ≤ 0 := fun i _ ↦ by
          have hsi : selfInterference F x ((supportFinset x).erase i) i π = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne : π i ≠ π j := fun h ↦ (Finset.ne_of_mem_erase hj) (π.injective h).symm
              have h0 : ⟪frameCol F (π i), frameCol F (π j)⟫_𝕜 = 0 :=
                norm_le_zero_iff.mp ((norm_inner_le_worstCaseCoherence F hne).trans_eq hμ0)
              simp [h0]
          simp [hsi]
        have habs := abs_energy_diff_le_of_selfInterference_le hF x π le_rfl hzero
        rw [mul_zero] at habs
        rw [sub_eq_zero.mp (abs_nonpos_iff.mp habs)]
        have hsq : 0 ≤ ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 := sq_nonneg _
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hgood_all, Finset.card_univ, div_self hperm_pos.ne']; linarith
    · have hμ_pos : 0 < worstCaseCoherence F :=
        lt_of_le_of_ne (worstCaseCoherence_nonneg F) (Ne.symm hμ0)
      have hM_pos : (0 : ℝ) < (Fintype.card m : ℝ) := by
        have : 0 < 2 * (K : ℝ) * Real.log (Fintype.card n) := by positivity
        linarith
      set B : ℝ := (δ / Real.sqrt (K : ℝ)) * ‖WithLp.toLp 2 x‖
      set s : ℝ := (19 / 20 : ℝ) * B
      have hB_nonneg : 0 ≤ B := by positivity
      have hs_nonneg : 0 ≤ s := by positivity
      have hmean_le : ∀ i ∈ supportFinset x,
          Real.sqrt (((supportFinset x).erase i).card : ℝ) * ‖WithLp.toLp 2 x‖ *
            averageCoherence F ≤ (1 / 20 : ℝ) * B := fun i _ ↦ by
        have hcard_le : (((supportFinset x).erase i).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.card_erase_le.trans hx_card)
        have hlin_bound : 20 * (K : ℝ) * worstCaseCoherence F ≤
            Real.sqrt (Fintype.card m) * δ := by
          have hprod := mul_le_mul hK_M hK_coh (by positivity) hM_pos.le
          have hlog2 : 1 ≤ (Real.log (Fintype.card n)) ^ 2 := by nlinarith
          have hfac : 0 ≤ 400 * (K : ℝ) ^ 2 * worstCaseCoherence F ^ 2 := by positivity
          refine le_of_sq_le_sq ?_ (by positivity)
          simp only [mul_pow, Real.sq_sqrt hM_pos.le]
          nlinarith
        have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_real_pos
        have hsqrtM_pos : 0 < Real.sqrt (Fintype.card m) := Real.sqrt_pos.mpr hM_pos
        have hnu_bound : Real.sqrt (K : ℝ) * averageCoherence F ≤
            (1 / 20 : ℝ) * (δ / Real.sqrt (K : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left hSCP2 hsqrtK_pos.le).trans ?_
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hsqrtM_pos hsqrtK_pos]
          have hKK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
            Real.mul_self_sqrt hK_real_pos.le
          nlinarith
        calc Real.sqrt (((supportFinset x).erase i).card : ℝ) * ‖WithLp.toLp 2 x‖ *
                averageCoherence F
            ≤ (Real.sqrt (K : ℝ) * averageCoherence F) * ‖WithLp.toLp 2 x‖ := by
              rw [mul_right_comm (Real.sqrt (K : ℝ))]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (norm_nonneg _))
                (averageCoherence_nonneg F (by omega))
          _ ≤ ((1 / 20 : ℝ) * (δ / Real.sqrt (K : ℝ))) * ‖WithLp.toLp 2 x‖ :=
              mul_le_mul_of_nonneg_right hnu_bound (norm_nonneg _)
          _ = (1 / 20 : ℝ) * B := by dsimp [B]; ring
      let bad : n → Finset (Equiv.Perm n) := fun i ↦
        Finset.univ.filter (fun π : Equiv.Perm n ↦
          B < ‖selfInterference F x ((supportFinset x).erase i) i π‖)
      have hbad_cover : goodᶜ ⊆ (supportFinset x).biUnion bad := fun π hπ ↦ by
        rw [Finset.mem_compl] at hπ
        by_contra hnot; rw [Finset.mem_biUnion] at hnot; push Not at hnot
        have hbound : ∀ i ∈ supportFinset x,
            ‖selfInterference F x ((supportFinset x).erase i) i π‖ ≤ B := fun i hi ↦
          not_lt.mp fun hlt ↦ (Finset.mem_filter.not.mp (hnot i hi)) ⟨Finset.mem_univ _, hlt⟩
        have habs := abs_energy_diff_le_of_selfInterference_le hF x π hB_nonneg hbound
        have hsqrt_le : Real.sqrt ((supportFinset x).card : ℝ) ≤ Real.sqrt (K : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hx_card)
        have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_real_pos
        have hrhs : Real.sqrt ((supportFinset x).card : ℝ) * ‖WithLp.toLp 2 x‖ * B ≤
            δ * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 := by
          rw [norm_toLp_permuteVec]
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)) hB_nonneg).trans_eq ?_
          dsimp [B]; field_simp [hsqrtK_pos.ne']
        have hle := abs_le.mp (habs.trans hrhs)
        exact hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by linarith⟩)
      have hbad_i : ∀ i ∈ supportFinset x,
          ((bad i).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) <
            4 / (Fintype.card n : ℝ) ^ 2 := fun i hi ↦ by
        set V : ℝ := worstCaseCoherence F ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2
        have hV_pos : 0 < V := by positivity
        have hsub_i : bad i ⊆
            Finset.univ.filter (fun π : Equiv.Perm n ↦
              Real.sqrt (((supportFinset x).erase i).card : ℝ) * ‖WithLp.toLp 2 x‖ *
                averageCoherence F + s ≤
                ‖selfInterference F x ((supportFinset x).erase i) i π‖) := fun π hπ ↦ by
          rw [Finset.mem_filter] at hπ ⊢
          have hm := hmean_le i hi
          have hB_eq : (1 / 20 : ℝ) * B + s = B := by dsimp [s]; ring
          exact ⟨Finset.mem_univ _, by linarith [hπ.2]⟩
        have hcard_i : ((bad i).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) ≤
            4 * Real.exp (- s ^ 2 / (16 * V)) :=
          (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_i)
            (Nat.cast_nonneg _)).trans
            (perm_selfInterference_norm_tail_le F hN_gt1 x ((supportFinset x).erase i)
              (Finset.notMem_erase i _) hs_nonneg hV_pos le_rfl)
        have hexp_lt : - s ^ 2 / (16 * V) < - 2 * Real.log (Fintype.card n) := by
          have hnum_eq : s ^ 2 / (16 * V) =
              (361 / 6400 : ℝ) * (δ ^ 2 / ((K : ℝ) * worstCaseCoherence F ^ 2)) := by
            simp only [s, B, V, mul_pow, div_pow, Real.sq_sqrt hK_real_pos.le]
            field_simp [hμ_pos.ne', hx_norm_pos.ne', hK_real_pos.ne']; ring
          have hcoh_div : 200 * Real.log (Fintype.card n) ≤
              δ ^ 2 / ((K : ℝ) * worstCaseCoherence F ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          rw [neg_div]
          nlinarith
        have h1 : Real.exp (- s ^ 2 / (16 * V)) < ((Fintype.card n : ℝ) ^ 2)⁻¹ := by
          refine (Real.exp_lt_exp.mpr hexp_lt).trans_eq ?_
          rw [show - 2 * Real.log (Fintype.card n) = - (((2 : ℕ) : ℝ) * Real.log (Fintype.card n))
            by norm_num, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
        calc ((bad i).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ)
            ≤ 4 * Real.exp (- s ^ 2 / (16 * V)) := hcard_i
          _ < 4 * ((Fintype.card n : ℝ) ^ 2)⁻¹ := by linarith
          _ = 4 / (Fintype.card n : ℝ) ^ 2 := by ring
      have hbad_total :
          ((goodᶜ).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) <
            4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 := by
        have hunion : ((goodᶜ).card : ℝ) ≤ ∑ i ∈ supportFinset x, ((bad i).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hbad_cover).trans Finset.card_biUnion_le
        calc ((goodᶜ).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ)
            ≤ ∑ i ∈ supportFinset x, ((bad i).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) :=
              (div_le_div_of_nonneg_right hunion (Nat.cast_nonneg _)).trans_eq
                (Finset.sum_div _ _ _)
          _ < ∑ _i ∈ supportFinset x, (4 / (Fintype.card n : ℝ) ^ 2) :=
              Finset.sum_lt_sum_of_nonempty hsupp_nonempty hbad_i
          _ ≤ (K : ℝ) * (4 / (Fintype.card n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx_card) (by positivity)
          _ = 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 := by ring
      have hcompl_add : ((good).card : ℝ) + ((goodᶜ).card : ℝ) =
          (Fintype.card (Equiv.Perm n) : ℝ) := by
        exact_mod_cast Finset.card_add_card_compl good
      have hdiv_add : ((good).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) +
          ((goodᶜ).card : ℝ) / (Fintype.card (Equiv.Perm n) : ℝ) = 1 := by
        rw [← add_div, hcompl_add, div_self hperm_pos.ne']
      linarith

/-- **Theorem 14 (multiplied coherence condition, lines 765–769)**:
Any `M × N` unit norm frame `F` satisfying the Strong Coherence Property satisfies the
`(K, δ, 4K / N²)`-Weak RIP whenever `0 ≤ δ`, `200 K (log N) μ_F² ≤ δ²`, and `2 K log N ≤ M`.
This form also covers the zero-coherence boundary case `μ_F = 0`. -/
theorem hasWeakRIP_of_hasStrongCoherenceProperty_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {F : Matrix m n 𝕜}
    (hSCP : HasStrongCoherenceProperty F)
    {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hK_coh : 200 * (K : ℝ) * Real.log (Fintype.card n) * worstCaseCoherence F ^ 2 ≤ δ ^ 2)
    (hK_M : 2 * (K : ℝ) * Real.log (Fintype.card n) ≤ (Fintype.card m : ℝ)) :
    HasWeakRIP F K δ (4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2) := by
  rw [hasWeakRIP_def]
  intro x hx
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) := by
    rw [Fintype.card_perm]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hN0 | hN1
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hN0
    have hall :
        Finset.univ.filter (fun π : Equiv.Perm n ↦
          (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
            ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
          ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
            (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2) = Finset.univ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpy : WithLp.toLp 2 (permuteVec π x) = 0 := by ext j; exact isEmptyElim j
      rw [hpy, map_zero, norm_zero]; norm_num
    rw [hall, Finset.card_univ, div_self hperm_pos.ne', hN0]; simp
  · rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hx0 : x = 0 := funext fun j ↦ by
        by_contra hj
        have hpos : 0 < (supportFinset x).card :=
          Finset.card_pos.mpr ⟨j, mem_supportFinset_iff.mpr hj⟩
        exact absurd (isKSparse_iff.mp hx) (not_le.mpr hpos)
      have hall :
          Finset.univ.filter (fun π : Equiv.Perm n ↦
            (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
              ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
            ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
              (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2) = Finset.univ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpy : WithLp.toLp 2 (permuteVec π x) = 0 := by ext j; simp [hx0]
        rw [hpy, map_zero, norm_zero]; norm_num
      rw [hall, Finset.card_univ, div_self hperm_pos.ne']; simp
    · exact (weakRIP_failure_prob_lt hSCP hN1 hK_pos hδ hK_coh hK_M hx).le

/-- **Theorem 14 (lines 765–769)**:
Any `M × N` unit norm frame `F` that satisfies the Strong Coherence Property also satisfies the
`(K, δ, 4K / N²)`-Weak Restricted Isometry Property provided `0 ≤ δ` and
`2 K log N ≤ min {δ² / (100 μ_F²), M}`. -/
theorem hasWeakRIP_of_hasStrongCoherenceProperty {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {F : Matrix m n 𝕜}
    (hSCP : HasStrongCoherenceProperty F)
    {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : 2 * (K : ℝ) * Real.log (Fintype.card n) ≤
      min (δ ^ 2 / (100 * worstCaseCoherence F ^ 2)) (Fintype.card m : ℝ)) :
    HasWeakRIP F K δ (4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2) := by
  rcases coherence_mul_of_le_min hK with ⟨hK_coh, hK_M⟩
  exact hasWeakRIP_of_hasStrongCoherenceProperty_mul hSCP hδ hK_coh hK_M

/-- **Theorem 14 (strict probability bound matching "exceeding `1 - p`" in Definition 13)**:
for `1 ≤ N` and `1 ≤ K`, the Weak RIP event holds with probability strictly exceeding
`1 - 4K / N²`. -/
theorem hasWeakRIP_strict_of_hasStrongCoherenceProperty {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {F : Matrix m n 𝕜}
    (hSCP : HasStrongCoherenceProperty F) (hN : 1 ≤ Fintype.card n)
    {K : ℕ} (hK_pos : 1 ≤ K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : 2 * (K : ℝ) * Real.log (Fintype.card n) ≤
      min (δ ^ 2 / (100 * worstCaseCoherence F ^ 2)) (Fintype.card m : ℝ))
    {x : n → 𝕜} (hx : IsKSparse K x) :
    1 - 4 * (K : ℝ) / (Fintype.card n : ℝ) ^ 2 <
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦
        (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
          ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
        ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
          (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm n) : ℝ) := by
  rcases coherence_mul_of_le_min hK with ⟨hK_coh, hK_M⟩
  exact weakRIP_failure_prob_lt hSCP hN hK_pos hδ hK_coh hK_M hx

end Papers.arxiv_1105_4279
