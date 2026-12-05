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

public import Papers.arxiv_1111_5340.QuadrantHullBasic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Boundary Complexity of the Quadrant Hull in a Hypercube (Theorem 4.5 & Remark 4.6)

This module proves the expected volume lower bound for the quadrant hull `𝒬_{sc}-co(S)` of `n`
i.i.d. uniform points in the unit hypercube `[0, 1]^d`, **Theorem 4.5** (`theorem_main`,
`main.tex:1404-1411`), and the maxima and convex-hull vertex corollaries of **Remark 4.6**
(`main.tex:1511-1528`).

## Main results

* `expectedVolume_quadrantHull_unitHypercube_ge`: `E[Vol(𝒬_{sc}-co(S))] ≥ 1 - O_d(log^{d-1} n / n)`.
* `theorem_main`: **Theorem 4.5** (`main.tex:1404-1411`).
* `theorem_expected_maxima_hypercube`, `theorem_expected_convexHull_vertices_hypercube`:
  **Remark 4.6** (`main.tex:1511-1528`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Pointwise

namespace Papers.arxiv_1111_5340

/-! ### Expected volume of `quadrantHull` in `[0, 1]^d` and Theorem 4.5 -/

/-- Coordinate reflection `x ↦ (if s r then 1 - x r else x r)` on `ℝᵈ`. -/
private noncomputable def hypercubeRefl {d : ℕ} (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun r : Fin d ↦ if s r then 1 - x r else x r)

private theorem hypercubeRefl_involutive {d : ℕ} (s : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    hypercubeRefl s (hypercubeRefl s x) = x := by
  ext r; simp only [hypercubeRefl, WithLp.ofLp_toLp]; cases s r <;> simp

private theorem continuous_hypercubeRefl {d : ℕ} (s : Fin d → Bool) :
    Continuous (hypercubeRefl s) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
  cases s r
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r
  · exact continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r)

private theorem measurePreserving_hypercubeRefl_volume {d : ℕ} (s : Fin d → Bool) :
    MeasurePreserving (hypercubeRefl s) volume volume := by
  -- Express `hypercubeRefl s` via the volume-preserving coordinate equiv
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x r ↦ if s r then 1 - x r else x r
  have hmp_neg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
    refine ⟨continuous_neg.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply continuous_neg.measurable hA]
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' A = (-1 : ℝ) • A := by
      ext t
      simp only [mem_preimage, Set.mem_smul_set, smul_eq_mul, neg_one_mul]
      exact ⟨fun h ↦ ⟨-t, h, neg_neg t⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [hpre, Measure.addHaar_smul]
    simp [Module.finrank_self]
  have hmp1 : ∀ r : Fin d, MeasurePreserving (fun t : ℝ ↦ if s r then 1 -
    t else t) volume volume := by
    intro r; cases s r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact MeasurePreserving.id volume
    · simp only [↓reduceIte]
      have heq : (fun t : ℝ ↦ 1 - t) = (fun t ↦ t + 1) ∘ (fun t ↦ -t) := by
        funext t; simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact (measurePreserving_add_right volume 1).comp hmp_neg
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun r ↦ (hmp1 r).measurable.comp (measurable_pi_apply r)
  have hmp_pi : MeasurePreserving φ (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    refine ⟨hφ_meas, ?_⟩
    symm
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hA)]
    have hpre : φ ⁻¹' Set.univ.pi A =
      Set.univ.pi (fun r ↦ (fun t ↦ if s r then 1 - t else t) ⁻¹' A r) := by
      ext x; simp [φ, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun r _ ↦ (hmp1 r).measure_preimage (hA r).nullMeasurableSet
  have heq : hypercubeRefl s =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘ φ ∘ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm := by
    funext x; ext r; simp [hypercubeRefl, φ]
  rw [heq]
  have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  exact (hmp_toLp.comp hmp_pi).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d))

private theorem hypercubeRefl_image_unitHypercube {d : ℕ} (s : Fin d → Bool) :
    hypercubeRefl s '' unitHypercube 0 = unitHypercube 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_unitHypercube_iff] at hy ⊢
    intro r
    have hyr := hy r
    simp only [PiLp.zero_apply, zero_add, mem_Icc] at hyr ⊢
    simp only [hypercubeRefl, WithLp.ofLp_toLp]
    cases s r <;> simp <;> constructor <;> linarith
  · intro hx
    refine ⟨hypercubeRefl s x, mem_unitHypercube_iff.mpr fun r ↦ ?_,
      hypercubeRefl_involutive s x⟩
    have hxr := mem_unitHypercube_iff.mp hx r
    simp only [PiLp.zero_apply, zero_add, mem_Icc] at hxr ⊢
    simp only [hypercubeRefl, WithLp.ofLp_toLp]
    cases s r <;> simp <;> constructor <;> linarith

private theorem measurePreserving_hypercubeRefl_uniform {d : ℕ} (s : Fin d → Bool) :
    MeasurePreserving (hypercubeRefl s) (uniformMeasure (unitHypercube 0))
      (uniformMeasure (unitHypercube 0)) := by
  refine ⟨(continuous_hypercubeRefl s).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (continuous_hypercubeRefl s).measurable hA,
    uniformMeasure_apply (measurableSet_unitHypercube 0),
    uniformMeasure_apply (measurableSet_unitHypercube 0), volume_unitHypercube, inv_one,
    one_mul, one_mul]
  have hpre : unitHypercube 0 ∩ hypercubeRefl s ⁻¹' A =
      hypercubeRefl s ⁻¹' (unitHypercube 0 ∩ A) := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hx, hxA⟩
      have h1 : hypercubeRefl s x ∈ hypercubeRefl s '' unitHypercube 0 := ⟨x, hx, rfl⟩
      rw [hypercubeRefl_image_unitHypercube] at h1
      exact ⟨h1, hxA⟩
    · rintro ⟨hx, hxA⟩
      have h1 : hypercubeRefl s (hypercubeRefl s x) ∈ hypercubeRefl s '' unitHypercube 0 :=
        ⟨hypercubeRefl s x, hx, rfl⟩
      rw [hypercubeRefl_involutive, hypercubeRefl_image_unitHypercube] at h1
      exact ⟨h1, hxA⟩
  rw [hpre]
  exact (measurePreserving_hypercubeRefl_volume s).measure_preimage
    ((measurableSet_unitHypercube 0).inter hA).nullMeasurableSet

/-- Exponential-harmonic `d`-dimensional grid sum bound:
`∑_{idx : Fin d → Fin n} exp(-(∏ r, idx r) / n^{d-1}) ≤ (d + 2) * (log n + 1)^{d-1} * n^{d-1}`
for `d ≥ 1` and `n ≥ 1`. -/
private theorem sum_exp_hypercube_grid {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∑ idx : Fin d → Fin n,
      Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) ≤
        ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpow_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ (d - 1) := one_le_pow₀ (by linarith)
  -- Split `Fin d → Fin n` into boundary (`∃ r, (idx r).1 = 0`) and interior (`∀ r, 1 ≤ (idx r).1`)
  let Bdy : Finset (Fin d → Fin n) := Finset.univ.filter fun idx ↦ ∃ r : Fin d, (idx r).1 = 0
  let Int : Finset (Fin d → Fin n) := Finset.univ.filter fun idx ↦ ∀ r : Fin d, 1 ≤ (idx r).1
  have hdisj : Disjoint Bdy Int := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨r, hr0⟩ := (Finset.mem_filter.mp h1).2
    have hr1 := (Finset.mem_filter.mp h2).2 r
    omega
  have hunion : Bdy ∪ Int = Finset.univ := by
    ext idx; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Bdy, Int]
    by_cases h : ∃ r : Fin d, (idx r).1 = 0
    · exact Or.inl h
    · push Not at h; exact Or.inr fun r ↦ Nat.pos_of_ne_zero (h r)
  rw [← hunion, Finset.sum_union hdisj]
  -- Boundary sum ≤ d * n^{d-1}
  have hBdy_card : (Bdy.card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (d - 1) := by
    have hcov : Bdy ⊆ Finset.univ.biUnion fun r : Fin d ↦
        Finset.univ.filter fun idx : Fin d → Fin n ↦ (idx r).1 = 0 := by
      intro idx hidx
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hidx).2
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hr⟩⟩
    have hslice : ∀ r : Fin d,
        ((Finset.univ.filter fun idx : Fin d → Fin n ↦ (idx r).1 = 0).card : ℝ) =
          (n : ℝ) ^ (d - 1) := by
      intro r
      let e : {idx : Fin d → Fin n // (idx r).1 = 0} ≃ ({j : Fin d // j ≠ r} → Fin n) :=
        { toFun := fun idx j ↦ idx.1 j.1
          invFun := fun f ↦
            ⟨fun j ↦ if h : j = r then ⟨0, hn⟩ else f ⟨j, h⟩, by simp⟩
          left_inv := fun ⟨idx, hidx⟩ ↦ by
            ext j; by_cases h : j = r
            · subst h; simp [hidx]
            · simp [h]
          right_inv := fun f ↦ by
            funext ⟨j, hj⟩; simp [hj] }
      have hcard : (Finset.univ.filter fun idx : Fin d → Fin n ↦ (idx r).1 = 0).card =
          Fintype.card ({j : Fin d // j ≠ r} → Fin n) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr e
      rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
      push_cast; rfl
    have hle_nat : Bdy.card ≤ ∑ r : Fin d,
        (Finset.univ.filter fun idx : Fin d → Fin n ↦ (idx r).1 = 0).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc (Bdy.card : ℝ)
        ≤ ∑ r : Fin d, ((Finset.univ.filter fun idx : Fin d → Fin n ↦ (idx r).1 = 0).card : ℝ) := by
          exact_mod_cast hle_nat
      _ = ∑ _r : Fin d, (n : ℝ) ^ (d - 1) := Finset.sum_congr rfl fun r _ ↦ hslice r
      _ = (d : ℝ) * (n : ℝ) ^ (d - 1) := by simp
  have hBdy_sum : ∑ idx ∈ Bdy, Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) ≤
      (d : ℝ) * (n : ℝ) ^ (d - 1) := by
    calc ∑ idx ∈ Bdy, Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1))
        ≤ ∑ _idx ∈ Bdy, (1 : ℝ) := Finset.sum_le_sum fun idx _ ↦ by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (by positivity)
      _ = (Bdy.card : ℝ) := by simp
      _ ≤ (d : ℝ) * (n : ℝ) ^ (d - 1) := hBdy_card
  -- Interior sum: peel off coordinate `r₀ = ⟨0, hd⟩`, sum over `idx r₀` first via
  -- `sum_exp_neg_mul_le`,
  -- then factor the remaining `d - 1` coordinates via `Fintype.prod_sum`.
  let r₀ : Fin d := ⟨0, hd⟩
  let Rest := {r : Fin d // r ≠ r₀}
  have hRest_card : Fintype.card Rest = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let IntRest : Finset (Rest → Fin n) := Finset.univ.filter fun f ↦ ∀ r : Rest, 1 ≤ (f r).1
  let Int0 : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.1
  let splitEquiv : (Fin d → Fin n) ≃ Fin n × (Rest → Fin n) :=
    { toFun := fun idx ↦ (idx r₀, fun r ↦ idx r.1)
      invFun := fun p r ↦ if h : r = r₀ then p.1 else p.2 ⟨r, h⟩
      left_inv := fun idx ↦ by
        funext r; by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ⟨k, f⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2]) }
  have hInt_sum_eq : ∑ idx ∈ Int, Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) =
      ∑ f ∈ IntRest, ∑ k ∈ Int0,
        Real.exp (-((k.1 : ℝ) * (∏ r : Rest, ((f r).1 : ℝ))) / (n : ℝ) ^ (d - 1)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun idx ↦ (fun r : Rest ↦ idx r.1, idx r₀)) ?_ ?_ ?_ ?_
    · intro idx hidx
      have h := (Finset.mem_filter.mp hidx).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ h r.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h r₀⟩⟩
    · intro idx₁ _ idx₂ _ heq
      have h1 : ∀ r : Rest, idx₁ r.1 = idx₂ r.1 := congrFun (Prod.mk.inj heq).1
      have h2 : idx₁ r₀ = idx₂ r₀ := (Prod.mk.inj heq).2
      funext r
      by_cases hr : r = r₀
      · subst hr; exact h2
      · exact h1 ⟨r, hr⟩
    · rintro ⟨f, k⟩ hfk
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        IntRest, Int0] at hfk
      let idx : Fin d → Fin n := fun r ↦ if h : r = r₀ then k else f ⟨r, h⟩
      refine ⟨idx, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩), ?_⟩
      · by_cases h : r = r₀
        · simp [idx, h, hfk.2]
        · simp [idx, h, hfk.1 ⟨r, h⟩]
      · ext r
        · simp [idx, r.2]
        · simp [idx]
    · intro idx _
      congr 2
      have hprod : ∏ r : Fin d, ((idx r).1 : ℝ) =
          ((idx r₀).1 : ℝ) * ∏ r : Rest, ((idx r.1).1 : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin d ↦ ((idx r).1 : ℝ))
          (Finset.mem_univ r₀)]
        congr 1
        symm
        refine Finset.prod_nbij (fun r : Rest ↦ r.1) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ r.1⟩
        · intro r₁ _ r₂ _ h; exact Subtype.ext h
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hr
          exact ⟨⟨r, hr⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro _ _; rfl
      rw [hprod]
  -- Bound the inner sum over `k ∈ Int0` using `sum_exp_neg_mul_le`
  have hinner : ∀ f ∈ IntRest,
      ∑ k ∈ Int0,
        Real.exp (-((k.1 : ℝ) * (∏ r : Rest, ((f r).1 : ℝ))) / (n : ℝ) ^ (d - 1)) ≤
        1 + (n : ℝ) ^ (d - 1) * ∏ r : Rest, (1 / ((f r).1 : ℝ)) := by
    intro f hf
    have hf1 : ∀ r : Rest, 1 ≤ (f r).1 := (Finset.mem_filter.mp hf).2
    let P : ℝ := ∏ r : Rest, ((f r).1 : ℝ)
    have hP_pos : 0 < P := Finset.prod_pos fun r _ ↦ by
      have : 1 ≤ (f r).1 := hf1 r; positivity
    have hrate : 0 < P / (n : ℝ) ^ (d - 1) := div_pos hP_pos (by positivity)
    have hreidx : ∑ k ∈ Int0,
        Real.exp (-((k.1 : ℝ) * P) / (n : ℝ) ^ (d - 1)) =
        ∑ j ∈ Finset.Ico 1 n, Real.exp (-(j : ℝ) * (P / (n : ℝ) ^ (d - 1))) := by
      refine Finset.sum_nbij (fun k : Fin n ↦ k.1) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨⟨j, hj.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩), rfl⟩
      · intro k _; congr 1; ring
    have hsub : Finset.Ico 1 n ⊆ Finset.range n := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    calc ∑ k ∈ Int0, Real.exp (-((k.1 : ℝ) * P) / (n : ℝ) ^ (d - 1))
        = ∑ j ∈ Finset.Ico 1 n, Real.exp (-(j : ℝ) * (P / (n : ℝ) ^ (d - 1))) := hreidx
      _ ≤ ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ) * (P / (n : ℝ) ^ (d - 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ 1 + 1 / (P / (n : ℝ) ^ (d - 1)) := sum_exp_neg_mul_le hrate n
      _ = 1 + (n : ℝ) ^ (d - 1) * ∏ r : Rest, (1 / ((f r).1 : ℝ)) := by
          have hinv : 1 / (P / (n : ℝ) ^ (d - 1)) = (n : ℝ) ^ (d - 1) * P⁻¹ := by
            field_simp [hP_pos.ne', (show (0 : ℝ) < (n : ℝ) ^ (d - 1) by positivity).ne']
          rw [hinv]
          congr 2
          dsimp only [P]
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ by rw [one_div]
  have hInt0_harm : ∑ k ∈ Int0, (1 / (k.1 : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
    have heq : ∑ k ∈ Int0, (1 / (k.1 : ℝ)) = ∑ j ∈ Finset.range (n - 1), (1 / ((j : ℝ) + 1)) := by
      refine Finset.sum_nbij (fun k : Fin n ↦ k.1 - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have h1 := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Int0] at hk₁ hk₂
        dsimp only at h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨⟨j + 1, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.succ_le_succ (Nat.zero_le j)⟩), ?_⟩
        dsimp only; omega
      · intro k hk
        have h1 := (Finset.mem_filter.mp hk).2
        have hcast : ((k.1 - 1 : ℕ) : ℝ) + 1 = (k.1 : ℝ) := by rw [Nat.cast_sub h1]; simp
        rw [hcast]
    rw [heq]
    have hsub : Finset.range (n - 1) ⊆ Finset.range n := Finset.range_mono (Nat.sub_le n 1)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (by simpa [Nat.cast_add, Nat.cast_one] using sum_inv_le_log_add_one n)
  have hIntRest_eq : IntRest = Fintype.piFinset (fun _ : Rest ↦ Int0) := by
    ext f; simp [IntRest, Int0, Fintype.mem_piFinset]
  have hprod_sum : ∑ f ∈ IntRest, ∏ r : Rest, (1 / ((f r).1 : ℝ)) =
      (∑ k ∈ Int0, (1 / (k.1 : ℝ))) ^ (d - 1) := by
    have hps := (Finset.prod_univ_sum (t := fun _ : Rest ↦ Int0)
      (f := fun (_ : Rest) (k : Fin n) ↦ (1 / (k.1 : ℝ)))).symm
    rw [hIntRest_eq, hps, Finset.prod_const, Finset.card_univ, hRest_card]
  have hIntRest_card : (IntRest.card : ℝ) ≤ (n : ℝ) ^ (d - 1) := by
    have hle : IntRest.card ≤ Fintype.card (Rest → Fin n) := Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_fin, hRest_card] at hle
    exact_mod_cast hle
  have hInt_sum : ∑ idx ∈ Int, Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) ≤
      (n : ℝ) ^ (d - 1) + (n : ℝ) ^ (d - 1) * (Real.log (n : ℝ) + 1) ^ (d - 1) := by
    rw [hInt_sum_eq]
    calc ∑ f ∈ IntRest, ∑ k ∈ Int0,
          Real.exp (-((k.1 : ℝ) * (∏ r : Rest, ((f r).1 : ℝ))) / (n : ℝ) ^ (d - 1))
        ≤ ∑ f ∈ IntRest, (1 + (n : ℝ) ^ (d - 1) * ∏ r : Rest, (1 / ((f r).1 : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = (IntRest.card : ℝ) +
        (n : ℝ) ^ (d - 1) * ∑ f ∈ IntRest, ∏ r : Rest, (1 / ((f r).1 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ (n : ℝ) ^ (d - 1) + (n : ℝ) ^ (d - 1) * (Real.log (n : ℝ) + 1) ^ (d - 1) := by
          rw [hprod_sum]
          have hpow : (∑ k ∈ Int0, (1 / (k.1 : ℝ))) ^ (d - 1) ≤ (Real.log (n : ℝ) + 1) ^ (d - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hInt0_harm _
          nlinarith [pow_nonneg hnR.le (d - 1)]
  have hpow_nn : 0 ≤ (n : ℝ) ^ (d - 1) := pow_nonneg hnR.le (d - 1)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hcomb : (d : ℝ) * (n : ℝ) ^ (d - 1) +
      ((n : ℝ) ^ (d - 1) + (n : ℝ) ^ (d - 1) * (Real.log (n : ℝ) + 1) ^ (d - 1)) ≤
      ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
    nlinarith [hpow_ge1, hpow_nn, hd_nn]
  linarith

/-- Expected volume lower bound for `quadrantHull` of `n` i.i.d. uniform points in
`unitHypercube 0 ⊆ ℝᵈ` (`d ≥ 1`, `n ≥ 1`):
`E[Vol(𝒬_{sc}-co(S))] ≥ 1 - 2^d * (d + 2) * (log n + 1)^{d - 1} / n`. -/
theorem expectedVolume_quadrantHull_unitHypercube_ge {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    1 - (2 : ℝ) ^ d * ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ) ≤
      ∫ ω, volume.real (quadrantHull (Set.range ω))
        ∂(iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) n) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hvol0 : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [volume_unitHypercube]; exact one_ne_zero
  have hvoltop : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  have hprob :
      IsProbabilityMeasure (iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) n) :=
    isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  let cell : (Fin d → Fin n) → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦
    coordBox (fun r ↦ ((idx r).1 : ℝ) / n) (fun r ↦ (((idx r).1 : ℝ) + 1) / n)
  let negBox : (Fin d → Fin n) → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦
    openCoordBox (fun _ ↦ 0) (fun r ↦ ((idx r).1 : ℝ) / n)
  let avoidNeg : (Fin d → Fin n) → Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun idx ↦
    {ω | Set.range ω ∩ negBox idx = ∅}
  have hcell_vol : ∀ idx : Fin d → Fin n, volume.real (cell idx) = 1 / (n : ℝ) ^ d := by
    intro idx
    rw [Measure.real, volume_coordBox]
    have hfac : ∀ r : Fin d, ENNReal.ofReal ((((idx r).1 : ℝ) + 1) / n - ((idx r).1 : ℝ) / n) =
        ENNReal.ofReal (1 / (n : ℝ)) := fun r ↦ by congr 1; field_simp [hnR.ne']; ring
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity), one_div,
      inv_pow, one_div]
  have hcell_sub : ∀ idx : Fin d → Fin n, cell idx ⊆ unitHypercube 0 := by
    intro idx x hx
    rw [mem_unitHypercube_iff]
    intro r
    have hxr := mem_coordBox_iff.mp hx r
    simp only [PiLp.zero_apply, zero_add, mem_Icc] at hxr ⊢
    exact ⟨le_trans (by positivity) hxr.1,
      hxr.2.trans ((div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt (idx r).2))⟩
  have hnegBox_sub : ∀ idx : Fin d → Fin n, negBox idx ⊆ unitHypercube 0 := by
    intro idx x hx
    rw [mem_unitHypercube_iff]
    intro r
    have hxr := mem_openCoordBox_iff.mp hx r
    simp only [PiLp.zero_apply, zero_add, mem_Icc, mem_Ioo] at hxr ⊢
    exact ⟨hxr.1.le, hxr.2.le.trans ((div_le_one hnR).mpr (by exact_mod_cast (idx r).2.le))⟩
  have hcover : unitHypercube (0 : EuclideanSpace ℝ (Fin d)) ⊆ ⋃ idx : Fin d → Fin n, cell idx := by
    intro x hx
    have hcoord : ∀ r : Fin d, ∃ k : Fin n,
        x r ∈ Icc ((k.1 : ℝ) / n) (((k.1 : ℝ) + 1) / n) := by
      intro r
      have hxr := mem_unitHypercube_iff.mp hx r
      simp only [PiLp.zero_apply, zero_add, mem_Icc] at hxr
      let k : ℕ := min (Nat.floor ((n : ℝ) * x r)) (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hnR]
        have hle : (k : ℝ) ≤ (Nat.floor ((n : ℝ) * x r) : ℝ) := by exact_mod_cast min_le_left _ _
        exact (hle.trans (Nat.floor_le (mul_nonneg hnR.le hxr.1))).trans (by ring_nf; rfl)
      · rw [le_div_iff₀ hnR]
        change x r * (n : ℝ) ≤ (k : ℝ) + 1
        dsimp only [k]
        by_cases hfl : Nat.floor ((n : ℝ) * x r) < n - 1
        · rw [min_eq_left hfl.le]; linarith [Nat.lt_floor_add_one ((n : ℝ) * x r)]
        · rw [min_eq_right (by omega), Nat.cast_sub hn]; simp only [Nat.cast_one]
          nlinarith [hxr.2]
    choose idx hidx using hcoord
    exact mem_iUnion.mpr ⟨idx, mem_coordBox_iff.mpr hidx⟩
  have havoid_meas : ∀ idx : Fin d → Fin n, MeasurableSet (avoidNeg idx) := by
    intro idx
    have heq : avoidNeg idx = Set.univ.pi (fun _ : Fin n ↦ (negBox idx)ᶜ) := by
      ext ω; simp [avoidNeg, Set.eq_empty_iff_forall_notMem, Set.mem_pi]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ (isOpen_openCoordBox _ _).measurableSet.compl
  let BadNeg : (Fin n → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) := fun ω ↦
    ⋃ idx : Fin d → Fin n, if ω ∈ avoidNeg idx then cell idx else ∅
  have hBadNeg_meas : ∀ ω, MeasurableSet (BadNeg ω) := fun ω ↦
    MeasurableSet.iUnion fun idx ↦ by
      by_cases h : ω ∈ avoidNeg idx
      · simp only [h, ↓reduceIte]; exact (isClosed_coordBox _ _).measurableSet
      · simp only [h, ↓reduceIte]; exact MeasurableSet.empty
  have hBadNeg_sub : ∀ ω, BadNeg ω ⊆ unitHypercube 0 := by
    intro ω x hx
    obtain ⟨idx, hidx⟩ := mem_iUnion.mp hx
    by_cases h : ω ∈ avoidNeg idx
    · simp only [h, ↓reduceIte] at hidx; exact hcell_sub idx hidx
    · simp only [h, ↓reduceIte] at hidx; exact False.elim hidx
  have hBadNeg_le : ∀ ω, volume.real (BadNeg ω) ≤
      ∑ idx : Fin d →
        Fin n, (1 / (n : ℝ) ^ d) * Set.indicator (avoidNeg idx) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    calc volume.real (BadNeg ω)
        ≤ ∑ idx : Fin d → Fin n, volume.real (if ω ∈ avoidNeg idx then cell idx else ∅) :=
          measureReal_iUnion_fintype_le _
      _ = ∑ idx : Fin d → Fin n,
            (1 / (n : ℝ) ^ d) * Set.indicator (avoidNeg idx) (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          by_cases h : ω ∈ avoidNeg idx
          · simp only [h, ↓reduceIte, Set.indicator_of_mem h, mul_one, hcell_vol idx]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem h, mul_zero, measureReal_empty]
  -- Reflection equivariance of `translatedOrthant`
  let s₀ : Fin d → Bool := fun _ ↦ false
  have hrefl_orthant : ∀ (s : Fin d → Bool) (p y : EuclideanSpace ℝ (Fin d)),
      y ∈ translatedOrthant s p ↔ hypercubeRefl s y ∈ translatedOrthant s₀ (hypercubeRefl s p) := by
    intro s p y
    simp only [mem_translatedOrthant_iff, s₀, Bool.false_eq_true, ↓reduceIte, hypercubeRefl]
    refine forall_congr' fun r ↦ ?_
    cases s r <;> simp
  -- Pointwise coverage of `unitHypercube 0 \ quadrantHull (Set.range ω)`
  let ReflSample : (Fin d → Bool) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) := fun s ω k ↦ hypercubeRefl s (ω k)
  let G : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun ω ↦
    ∑ idx : Fin d → Fin n, (1 / (n : ℝ) ^ d) * Set.indicator (avoidNeg idx) (fun _ ↦ (1 : ℝ)) ω
  have hmiss_pt : ∀ ω : Fin n → EuclideanSpace ℝ (Fin d), Set.range ω ⊆ unitHypercube 0 →
      1 - volume.real (quadrantHull (Set.range ω)) ≤ ∑ s : Fin d → Bool, G (ReflSample s ω) := by
    intro ω hω
    have hQ_sub : quadrantHull (Set.range ω) ⊆ unitHypercube 0 :=
      quadrantHull_subset_unitHypercube hω
    have hQ_meas : MeasurableSet (quadrantHull (Set.range ω)) :=
      (isClosed_quadrantHull _).measurableSet
    rw [← volume_real_unitHypercube (0 : EuclideanSpace ℝ (Fin d)),
      ← measureReal_sdiff (μ := volume) hQ_sub hQ_meas hvoltop]
    have hcov : unitHypercube 0 \ quadrantHull (Set.range ω) ⊆
        ⋃ s : Fin d → Bool, (hypercubeRefl s) ⁻¹' BadNeg (ReflSample s ω) := by
      intro x ⟨hxC, hxQ⟩
      have hx_not_int : x ∉ interior (quadrantHull (Set.range ω)) :=
        fun hint ↦ hxQ (interior_subset hint)
      rw [mem_interior_quadrantHull_iff, not_not] at hx_not_int
      obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hx_not_int
      refine mem_iUnion.mpr ⟨s, ?_⟩
      change hypercubeRefl s x ∈ BadNeg (ReflSample s ω)
      have hx'_mem : hypercubeRefl s x ∈ unitHypercube 0 := by
        have h1 : hypercubeRefl s x ∈ hypercubeRefl s '' unitHypercube 0 := ⟨x, hxC, rfl⟩
        rwa [hypercubeRefl_image_unitHypercube] at h1
      obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hcover hx'_mem)
      refine mem_iUnion.mpr ⟨idx, ?_⟩
      have havoid : ReflSample s ω ∈ avoidNeg idx := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨k, rfl⟩ hyBox
        have horth : hypercubeRefl s (ω k) ∈ translatedOrthant s₀ (hypercubeRefl s x) :=
          mem_translatedOrthant_iff.mpr fun r ↦ by
            simp only [s₀, Bool.false_eq_true, ↓reduceIte]
            exact lt_of_lt_of_le (mem_openCoordBox_iff.mp hyBox r).2
              (mem_coordBox_iff.mp hidx r).1
        have horth' : ω k ∈ translatedOrthant s x := (hrefl_orthant s x (ω k)).mpr horth
        exact Set.eq_empty_iff_forall_notMem.mp hs (ω k) ⟨horth', ⟨k, rfl⟩⟩
      simp only [havoid, ↓reduceIte]; exact hidx
    have hunion_ne_top : volume (⋃ s : Fin d →
      Bool, (hypercubeRefl s) ⁻¹' BadNeg (ReflSample s ω)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (by
        have h1 : ∀ s : Fin d → Bool,
            volume ((hypercubeRefl s) ⁻¹' BadNeg (ReflSample s ω)) ≤ 1 := fun s ↦ by
          rw [(measurePreserving_hypercubeRefl_volume s).measure_preimage
            (hBadNeg_meas _).nullMeasurableSet]
          exact (measure_mono (hBadNeg_sub _)).trans (by rw [volume_unitHypercube])
        have h2 : ∑ _s : Fin d → Bool, (1 : ℝ≥0∞) ≠ ∞ := by simp
        exact h2) ?_
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [(measurePreserving_hypercubeRefl_volume s).measure_preimage
        (hBadNeg_meas _).nullMeasurableSet]
      exact (measure_mono (hBadNeg_sub _)).trans (by rw [volume_unitHypercube])
    calc volume.real (unitHypercube 0 \ quadrantHull (Set.range ω))
        ≤ volume.real (⋃ s : Fin d → Bool, (hypercubeRefl s) ⁻¹' BadNeg (ReflSample s ω)) :=
          measureReal_mono hcov hunion_ne_top
      _ ≤ ∑ s : Fin d → Bool, volume.real ((hypercubeRefl s) ⁻¹' BadNeg (ReflSample s ω)) :=
          measureReal_iUnion_fintype_le _
      _ = ∑ s : Fin d → Bool, volume.real (BadNeg (ReflSample s ω)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Measure.real, Measure.real,
            (measurePreserving_hypercubeRefl_volume s).measure_preimage
              (hBadNeg_meas _).nullMeasurableSet]
      _ ≤ ∑ s : Fin d → Bool, G (ReflSample s ω) :=
          Finset.sum_le_sum fun s _ ↦ hBadNeg_le (ReflSample s ω)
  -- Integrability and measure preservation of `ReflSample s`
  have hmp_refl : ∀ s : Fin d → Bool, MeasurePreserving (ReflSample s)
      (iidUniformMeasure (unitHypercube 0) n) (iidUniformMeasure (unitHypercube 0) n) := by
    intro s
    have hprobU := isProbabilityMeasure_uniformMeasure hvol0 hvoltop
    have hmeas : Measurable (ReflSample s) :=
      measurable_pi_iff.mpr fun k ↦
        (continuous_hypercubeRefl s).measurable.comp (measurable_pi_apply k)
    refine ⟨hmeas, ?_⟩
    symm
    rw [iidUniformMeasure_eq_pi]
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA)]
    have hpre : ReflSample s ⁻¹' Set.univ.pi A = Set.univ.pi (fun k ↦ hypercubeRefl s ⁻¹' A k) := by
      ext ω; simp [ReflSample, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun k _ ↦
      (measurePreserving_hypercubeRefl_uniform s).measure_preimage (hA k).nullMeasurableSet
  have hint_Q : Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      volume.real (quadrantHull (Set.range ω))) (iidUniformMeasure (unitHypercube 0) n) := by
    have hmeas : Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
        volume.real (quadrantHull (Set.range ω))) :=
      ENNReal.measurable_toReal.comp
        (measurable_volume_of_measurable_graph (isClosed_graph_quadrantHull d n).measurableSet)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_range_subset_iidUniformMeasure
      (measurableSet_unitHypercube 0) hvol0 hvoltop n] with ω hω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (quadrantHull_subset_unitHypercube hω) hvoltop).trans
      (by rw [volume_real_unitHypercube])
  have hint_avoid : ∀ idx : Fin d → Fin n, Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (1 / (n : ℝ) ^ d) * Set.indicator (avoidNeg idx) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure (unitHypercube 0) n) := fun idx ↦
    (Integrable.indicator (integrable_const (1 : ℝ)) (havoid_meas idx)).const_mul _
  have hint_G : Integrable G (iidUniformMeasure (unitHypercube 0) n) :=
    integrable_finsetSum _ fun idx _ ↦ hint_avoid idx
  have hint_G_refl : ∀ s : Fin d → Bool,
      Integrable (fun ω ↦ G (ReflSample s ω)) (iidUniformMeasure (unitHypercube 0) n) := by
    intro s
    refine Integrable.of_bound (hint_G.aestronglyMeasurable.comp_measurePreserving (hmp_refl s))
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun idx _ ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    calc G (ReflSample s ω) ≤ ∑ _idx : Fin d → Fin n, (1 / (n : ℝ) ^ d) :=
          Finset.sum_le_sum fun idx _ ↦ by
            have : Set.indicator (avoidNeg idx) (fun _ ↦ (1 : ℝ)) (ReflSample s ω) ≤ 1 := by
              by_cases h : ReflSample s ω ∈ avoidNeg idx <;> simp [h]
            exact mul_le_of_le_one_right (by positivity) this
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          field_simp [(show (0 : ℝ) < (n : ℝ) ^ d by positivity).ne']
  have h1 := integral_mono_ae ((integrable_const (1 : ℝ)).sub hint_Q)
    (integrable_finsetSum _ fun s _ ↦ hint_G_refl s)
    ((ae_range_subset_iidUniformMeasure
      (measurableSet_unitHypercube 0) hvol0 hvoltop n).mono hmiss_pt)
  change ∫ ω, ((1 : ℝ) - volume.real (quadrantHull (Set.range ω)))
      ∂(iidUniformMeasure (unitHypercube 0) n) ≤ _ at h1
  rw [integral_sub (integrable_const (1 : ℝ)) hint_Q, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul, integral_finsetSum _ fun s _ ↦ hint_G_refl s] at h1
  have hrefl_int : ∀ s : Fin d → Bool,
      ∫ ω, G (ReflSample s ω) ∂(iidUniformMeasure (unitHypercube 0) n) =
        ∫ ω, G ω ∂(iidUniformMeasure (unitHypercube 0) n) := fun s ↦ by
    have hm := integral_map (hmp_refl s).measurable.aemeasurable
      (by rw [(hmp_refl s).map_eq]; exact hint_G.aestronglyMeasurable)
    rw [(hmp_refl s).map_eq] at hm
    exact hm.symm
  simp_rw [hrefl_int, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
  have hG_int : ∫ ω, G ω ∂(iidUniformMeasure (unitHypercube 0) n) =
      (1 / (n : ℝ) ^ d) * ∑ idx : Fin d → Fin n,
        (iidUniformMeasure (unitHypercube 0) n).real (avoidNeg idx) := by
    dsimp only [G]
    rw [integral_finsetSum _ fun idx _ ↦ hint_avoid idx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (havoid_meas idx), smul_eq_mul,
      mul_one]
  -- Bound each `avoidNeg idx` probability
  have havoid_prob : ∀ idx : Fin d → Fin n,
      (iidUniformMeasure (unitHypercube 0) n).real (avoidNeg idx) ≤
        Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) := by
    intro idx
    rw [iidUniformMeasure_disjoint_range (measurableSet_unitHypercube 0)
      (isOpen_openCoordBox _ _).measurableSet hvol0 hvoltop n,
      Set.inter_eq_right.mpr (hnegBox_sub idx), volume_real_unitHypercube, div_one]
    have hvol_box : volume.real (negBox idx) = (∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ d := by
      rw [Measure.real, volume_openCoordBox]
      have hfac : ∀ r : Fin d, ENNReal.ofReal (((idx r).1 : ℝ) / n - 0) =
          ENNReal.ofReal (((idx r).1 : ℝ) / n) := fun r ↦ by rw [sub_zero]
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ by positivity),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ ↦ by positivity),
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hvol_box]
    have hle1 : (∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ d ≤ 1 := by
      rw [← hvol_box]
      exact (measureReal_mono (hnegBox_sub idx) hvoltop).trans (by rw [volume_real_unitHypercube])
    have hexp := one_sub_pow_le_exp_neg hle1 n
    convert hexp using 2
    have hpow : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hpow]
    field_simp [hnR.ne', (show (0 : ℝ) < (n : ℝ) ^ (d - 1) by positivity).ne']
  have hG_le : ∫ ω, G ω ∂(iidUniformMeasure (unitHypercube 0) n) ≤
      ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ) := by
    rw [hG_int]
    calc (1 / (n : ℝ) ^ d) * ∑ idx : Fin d → Fin n,
            (iidUniformMeasure (unitHypercube 0) n).real (avoidNeg idx)
        ≤ (1 / (n : ℝ) ^ d) * ∑ idx : Fin d → Fin n,
            Real.exp (-(∏ r : Fin d, ((idx r).1 : ℝ)) / (n : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ havoid_prob idx) (by positivity)
      _ ≤ (1 / (n : ℝ) ^ d) * (((d : ℝ) + 2) * (Real.log (n : ℝ) +
        1) ^ (d - 1) * (n : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (sum_exp_hypercube_grid hd hn) (by positivity)
      _ = ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ) := by
          have hpow : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
          rw [hpow]
          field_simp [hnR.ne', (show (0 : ℝ) < (n : ℝ) ^ (d - 1) by positivity).ne']
  have h2G : (2 : ℝ) ^ d * ∫ ω, G ω ∂(iidUniformMeasure (unitHypercube 0) n) ≤
      (2 : ℝ) ^ d * ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ) := by
    calc (2 : ℝ) ^ d * ∫ ω, G ω ∂(iidUniformMeasure (unitHypercube 0) n)
        ≤ (2 : ℝ) ^ d * (((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hG_le (by positivity)
      _ = (2 : ℝ) ^ d * ((d : ℝ) + 2) * (Real.log (n : ℝ) + 1) ^ (d - 1) / (n : ℝ) := by ring
  linarith

/-- Translation invariance of `expectedQuadrantBoundaryCount` on `unitHypercube a`. -/
private theorem expectedQuadrantBoundaryCount_unitHypercube_eq {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    expectedQuadrantBoundaryCount (unitHypercube a) n =
      expectedQuadrantBoundaryCount (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) n := by
  have hvol0 : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [volume_unitHypercube]; exact one_ne_zero
  have hvoltop : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  have hvola0 : volume (unitHypercube a) ≠ 0 := by rw [volume_unitHypercube]; exact one_ne_zero
  have hvolatop : volume (unitHypercube a) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  have hprob0 := isProbabilityMeasure_uniformMeasure hvol0 hvoltop
  have hproba := isProbabilityMeasure_uniformMeasure hvola0 hvolatop
  let τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x + a
  have hτ_meas : Measurable τ := (continuous_id.add continuous_const).measurable
  have hmp1 : MeasurePreserving τ (uniformMeasure (unitHypercube 0))
      (uniformMeasure (unitHypercube a)) := by
    refine ⟨hτ_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hτ_meas hA,
      uniformMeasure_apply (measurableSet_unitHypercube 0),
      uniformMeasure_apply (measurableSet_unitHypercube a),
      volume_unitHypercube, volume_unitHypercube, inv_one, one_mul, one_mul]
    have hpre : unitHypercube 0 ∩ τ ⁻¹' A = τ ⁻¹' (unitHypercube a ∩ A) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_unitHypercube_iff, PiLp.zero_apply, zero_add,
        τ, PiLp.add_apply, mem_Icc]
      constructor
      · rintro ⟨hx, hxA⟩; exact ⟨fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, hxA⟩
      · rintro ⟨hx, hxA⟩; exact ⟨fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, hxA⟩
    rw [hpre]
    exact (measurePreserving_add_right volume a).measure_preimage
      ((measurableSet_unitHypercube a).inter hA).nullMeasurableSet
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun ω k ↦ τ (ω k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun k ↦
      (continuous_id.add continuous_const).measurable.comp (measurable_pi_apply k)
  have hmp_pi : MeasurePreserving Φ (iidUniformMeasure (unitHypercube 0) n)
      (iidUniformMeasure (unitHypercube a) n) := by
    refine ⟨hΦ_meas, ?_⟩
    symm; rw [iidUniformMeasure_eq_pi]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun k ↦ τ ⁻¹' s k) := by
      ext ω; simp [Φ, Set.mem_pi]
    rw [hpre, iidUniformMeasure_eq_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl fun k _ ↦ hmp1.measure_preimage (hs k).nullMeasurableSet
  rw [expectedQuadrantBoundaryCount_eq, expectedQuadrantBoundaryCount_eq, ← hmp_pi.map_eq,
    integral_map hΦ_meas.aemeasurable (measurable_quadrantBoundaryCount d n).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [quadrantBoundaryCount_eq, quadrantBoundaryCount_eq]
  have himg : Set.range (Φ ω) ∩ frontier (quadrantHull (Set.range (Φ ω))) =
      τ '' (Set.range ω ∩ frontier (quadrantHull (Set.range ω))) := by
    ext y
    constructor
    · intro hy
      rw [mem_inter_frontier_quadrantHull_iff] at hy
      rcases hy.1 with ⟨k, rfl⟩
      refine ⟨ω k, mem_inter_frontier_quadrantHull_iff.mpr ⟨⟨k, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hy.2
      refine isQscExposedPoint_iff.mpr ⟨s, ?_⟩
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hz ⟨j, rfl⟩
      have hz' : τ (ω j) ∈ translatedOrthant s (τ (ω k)) := mem_translatedOrthant_iff.mpr fun i ↦ by
        have hi := mem_translatedOrthant_iff.mp hz i
        cases hsi : s i <;>
          simp only [hsi, Bool.false_eq_true, ↓reduceIte, τ, PiLp.add_apply] at hi ⊢ <;> linarith
      exact Set.eq_empty_iff_forall_notMem.mp hs (τ (ω j)) ⟨hz', ⟨j, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_inter_frontier_quadrantHull_iff] at hx ⊢
      rcases hx.1 with ⟨k, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hx.2
      refine isQscExposedPoint_iff.mpr ⟨s, ?_⟩
      ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hz ⟨j, rfl⟩
      have hz' : ω j ∈ translatedOrthant s (ω k) := mem_translatedOrthant_iff.mpr fun i ↦ by
        have hi := mem_translatedOrthant_iff.mp hz i
        cases hsi : s i <;>
          simp only [hsi, Bool.false_eq_true, ↓reduceIte, Φ, τ, PiLp.add_apply] at hi ⊢ <;> linarith
      exact Set.eq_empty_iff_forall_notMem.mp hs (ω j) ⟨hz', ⟨j, rfl⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (add_left_injective a)]

/-- **Theorem 4.5** (`theorem:main`, `main.tex:1404-1411`):
For every dimension `d ≥ 1`, there exists a constant `C > 0` (depending only on `d`) such that for
every axis-parallel unit hypercube `unitHypercube a ⊆ ℝᵈ` and every `n ≥ 1`, the expected number
of points of an i.i.d. uniform sample `S` of size `n` lying on the boundary of `𝒬_{sc}-co(S)` is
at most `C * (log n + 1) ^ (d - 1)`. -/
theorem theorem_main (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) (n : ℕ), 1 ≤ n →
      expectedQuadrantBoundaryCount (unitHypercube a) n ≤
        C * (Real.log (n : ℝ) + 1) ^ (d - 1) := by
  let C₀ : ℝ := (2 : ℝ) ^ d * ((d : ℝ) + 2)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨3 * C₀, by positivity, fun a n hn ↦ ?_⟩
  rw [expectedQuadrantBoundaryCount_unitHypercube_eq a n]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hvol0 : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [volume_unitHypercube]; exact one_ne_zero
  have hvoltop : volume (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  by_cases hn1 : n = 1
  · subst hn1
    have hprob := isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop 1
    rw [expectedQuadrantBoundaryCount_eq]
    have hle1 : ∫ ω, (quadrantBoundaryCount (Set.range ω) : ℝ)
        ∂(iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) 1) ≤ 1 := by
      have hint : Integrable (fun ω : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
          (quadrantBoundaryCount (Set.range ω) : ℝ))
          (iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) 1) := by
        refine Integrable.of_bound (measurable_quadrantBoundaryCount d 1).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), quadrantBoundaryCount_eq]
        have hle : (Set.range ω ∩ frontier (quadrantHull (Set.range ω))).ncard ≤ 1 :=
          (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_range ω)).trans
            (ncard_range_fin_le ω)
        exact_mod_cast hle
      have hmono := integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ by
        rw [quadrantBoundaryCount_eq]
        have hle : (Set.range ω ∩ frontier (quadrantHull (Set.range ω))).ncard ≤ 1 :=
          (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_range ω)).trans
            (ncard_range_fin_le ω)
        exact_mod_cast hle
      simpa [Measure.real, measure_univ] using hmono
    have hge1 : (1 : ℝ) ≤ 3 * C₀ := by
      dsimp only [C₀]
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hd2 : (2 : ℝ) ≤ (d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith
    simp only [Nat.cast_one, Real.log_one, zero_add, one_pow, mul_one]
    linarith
  · -- For `n ≥ 2`, apply `efron_abstract_bound` with `k = n / 2`
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_pos : 1 ≤ m := by omega
    have hk_le : (m + 1) / 2 ≤ m := by omega
    have hk_pos : 1 ≤ (m + 1) / 2 := by omega
    let k : ℕ := (m + 1) / 2
    let Exc : (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) := fun η ↦
      ⋃ j : Fin k, ⋃ r : Fin d, {x : EuclideanSpace ℝ (Fin d) | x r = η j r}
    have hgraphE : MeasurableSet {p : (Fin k → EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) | p.2 ∈ Exc p.1} := by
      have heq : {p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ Exc p.1} = ⋃ j : Fin k, ⋃ r : Fin d, {p | p.2 r = p.1 j r} := by
        ext ⟨η, x⟩; simp [Exc]
      rw [heq]
      exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun r ↦
        (isClosed_eq ((PiLp.continuous_apply 2 _ r).comp continuous_snd)
          ((PiLp.continuous_apply 2 _ r).comp
            ((continuous_apply j).comp continuous_fst))).measurableSet
    have hExc_zero : ∀ η : Fin k → EuclideanSpace ℝ (Fin d), volume (Exc η) = 0 := by
      intro η
      refine measure_iUnion_null fun j ↦ measure_iUnion_null fun r ↦ ?_
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        { carrier := {x | x r = 0}
          add_mem' := fun {u v} hu hv ↦ by
            change u r = 0 at hu; change v r = 0 at hv; change (u + v) r = 0
            simp [PiLp.add_apply, hu, hv]
          zero_mem' := by simp
          smul_mem' := fun c {u} hu ↦ by
            change u r = 0 at hu; change (c • u) r = 0
            simp [PiLp.smul_apply, hu] }
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single r (1 : ℝ) ∈ W := by rw [htop]; trivial
        change (EuclideanSpace.single r (1 : ℝ)) r = 0 at hmem
        simp at hmem
      have heq : {x : EuclideanSpace ℝ (Fin d) | x r = η j r} =
          (fun x ↦ x + η j) '' (W : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x
        constructor
        · intro hx
          change x r = η j r at hx
          refine ⟨x - η j, ?_, sub_add_cancel x (η j)⟩
          change (x - η j) r = 0
          simp [PiLp.sub_apply, hx]
        · rintro ⟨y, hy, rfl⟩
          change (y + η j) r = η j r
          have hy0 : y r = 0 := hy
          simp [PiLp.add_apply, hy0]
      rw [heq, Set.image_add_right, measure_preimage_add_right]
      exact Measure.addHaar_submodule volume W hW_ne_top
    have hB_out : ∀ (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)),
        ω i ∈ Set.range ω ∩ frontier (quadrantHull (Set.range ω)) →
          ω i ∉ quadrantHull (Set.range (subSample i hk_le ω)) ∨
          ω i ∈ Exc (subSample i hk_le ω) := by
      intro ω i hi
      by_cases hmem : ω i ∈ quadrantHull (Set.range (subSample i hk_le ω))
      · right
        rw [mem_inter_frontier_quadrantHull_iff] at hi
        obtain ⟨s, hs⟩ := isQscExposedPoint_iff.mp hi.2
        have hexp_sub : IsQscExposedPoint (Set.range (subSample i hk_le ω)) (ω i) := by
          refine isQscExposedPoint_iff.mpr ⟨s, ?_⟩
          have hsub : translatedOrthant s (ω i) ∩ Set.range (subSample i hk_le ω) ⊆
              translatedOrthant s (ω i) ∩ Set.range ω :=
            Set.inter_subset_inter_right _ (range_subSample_subset i hk_le ω)
          exact Set.eq_empty_of_subset_empty (hs ▸ hsub)
        have hfr : ω i ∈ frontier (quadrantHull (Set.range (subSample i hk_le ω))) := by
          rw [frontier, (isClosed_quadrantHull _).closure_eq, Set.mem_sdiff,
            mem_interior_quadrantHull_iff, not_not]
          exact ⟨hmem, hexp_sub⟩
        exact frontier_quadrantHull_range_subset_hyperplanes (subSample i hk_le ω) hfr
      · exact Or.inl hmem
    have hB_meas : Measurable (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦
        ((Set.range ω ∩ frontier (quadrantHull (Set.range ω))).ncard : ℝ)) := by
      simpa only [quadrantBoundaryCount_eq] using measurable_quadrantBoundaryCount d (m + 1)
    have habs := efron_abstract_bound (measurableSet_unitHypercube 0) hvol0 hvoltop hk_le
      (fun S ↦ quadrantHull S) (fun ω ↦ Set.range ω ∩ frontier (quadrantHull (Set.range ω))) Exc
      (isClosed_graph_quadrantHull d k).measurableSet hgraphE hExc_zero
      (fun _ ↦ Set.inter_subset_left) hB_meas hB_out
    have harea_eq : ∫ η, volume.real
          (unitHypercube (0 : EuclideanSpace ℝ (Fin d)) ∩ quadrantHull (Set.range η))
          ∂(iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) k) =
        ∫ η, volume.real (quadrantHull (Set.range η))
          ∂(iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) k) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_range_subset_iidUniformMeasure
        (measurableSet_unitHypercube 0) hvol0 hvoltop k] with η hη
      rw [Set.inter_eq_right.mpr (quadrantHull_subset_unitHypercube hη)]
    rw [harea_eq, volume_real_unitHypercube, div_one] at habs
    have hvol_ge := expectedVolume_quadrantHull_unitHypercube_ge hd hk_pos
    have hdiff_le : 1 - ∫ η, volume.real (quadrantHull (Set.range η))
        ∂(iidUniformMeasure (unitHypercube (0 : EuclideanSpace ℝ (Fin d))) k) ≤
        C₀ * (Real.log (k : ℝ) + 1) ^ (d - 1) / (k : ℝ) := by
      dsimp only [C₀]; linarith
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hratio : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hkR]
      have : m + 1 ≤ 3 * k := by dsimp only [k]; omega
      exact_mod_cast this
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hkR (by exact_mod_cast Nat.div_le_self (m + 1) 2)
    have hpow_le : (Real.log (k : ℝ) + 1) ^ (d - 1) ≤ (Real.log ((m + 1 : ℕ) : ℝ) + 1) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤
        (k : ℝ) by exact_mod_cast hk_pos)])
        (by linarith) _
    rw [expectedQuadrantBoundaryCount_eq]
    calc ∫ ω, (quadrantBoundaryCount (Set.range ω) : ℝ) ∂(iidUniformMeasure (unitHypercube 0) (m +
      1))
        = ∫ ω, ((Set.range ω ∩ frontier (quadrantHull (Set.range ω))).ncard : ℝ)
            ∂(iidUniformMeasure (unitHypercube 0) (m + 1)) := by
          simp only [quadrantBoundaryCount_eq]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (1 - ∫ η, volume.real (quadrantHull (Set.range η))
            ∂(iidUniformMeasure (unitHypercube 0) k)) := habs
      _ ≤ ((m + 1 : ℕ) : ℝ) * (C₀ * (Real.log (k : ℝ) + 1) ^ (d - 1) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
      _ = C₀ * (((m + 1 : ℕ) : ℝ) / (k : ℝ)) * (Real.log (k : ℝ) + 1) ^ (d - 1) := by ring
      _ ≤ C₀ * 3 * (Real.log ((m + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by
          have h1 : C₀ * (((m + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ C₀ * 3 := by nlinarith
          have h2 : 0 ≤ (Real.log (k : ℝ) + 1) ^ (d - 1) :=
            pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤
              (k : ℝ) by exact_mod_cast hk_pos)]) _
          nlinarith
      _ = 3 * C₀ * (Real.log ((m + 1 : ℕ) : ℝ) + 1) ^ (d - 1) := by ring

/-- **Remark 4.6 (part 1, `main.tex:1511-1520`)**:
For every dimension `d ≥ 1`, the expected number of maxima of `n` points chosen uniformly and
independently from any axis-parallel unit hypercube in `ℝᵈ` is `O_d((log n + 1)^{d - 1})`. -/
theorem theorem_expected_maxima_hypercube (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) (n : ℕ), 1 ≤ n →
      expectedMaximaCount (unitHypercube a) n ≤ C * (Real.log (n : ℝ) + 1) ^ (d - 1) := by
  obtain ⟨C, hC_pos, hmain⟩ := theorem_main d hd
  refine ⟨C, hC_pos, fun a n hn ↦ ?_⟩
  have hvol0 : volume (unitHypercube a) ≠ 0 := by rw [volume_unitHypercube]; exact one_ne_zero
  have hvoltop : volume (unitHypercube a) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  have hprob := isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  have hint_max : Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((maximaSet (Set.range ω)).ncard : ℝ)) (iidUniformMeasure (unitHypercube a) n) := by
    refine Integrable.of_bound (measurable_maximaSet_ncard d n).aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsub : maximaSet (Set.range ω) ⊆ Set.range ω :=
      fun _ hp ↦ (isMaximum_iff.mp (mem_maximaSet_iff.mp hp)).1
    exact_mod_cast (Set.ncard_le_ncard hsub (Set.finite_range ω)).trans
      (ncard_range_fin_le ω)
  have hint_bdy : Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (quadrantBoundaryCount (Set.range ω) : ℝ)) (iidUniformMeasure (unitHypercube a) n) := by
    refine Integrable.of_bound (measurable_quadrantBoundaryCount d n).aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), quadrantBoundaryCount_eq]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_range ω)).trans
      (ncard_range_fin_le ω)
  have hle : expectedMaximaCount (unitHypercube a) n ≤
      expectedQuadrantBoundaryCount (unitHypercube a) n := by
    rw [expectedMaximaCount_eq, expectedQuadrantBoundaryCount_eq]
    refine integral_mono hint_max hint_bdy fun ω ↦ ?_
    rw [quadrantBoundaryCount_eq]
    have hfin : (Set.range ω ∩ frontier (quadrantHull (Set.range ω))).Finite :=
      (Set.finite_range ω).subset Set.inter_subset_left
    exact_mod_cast Set.ncard_le_ncard (maximaSet_subset_frontier_quadrantHull hd (Set.range ω)) hfin
  exact hle.trans (hmain a n hn)

/-- **Remark 4.6 (part 2, `main.tex:1522-1528`)**:
For every dimension `d ≥ 1`, the expected number of vertices of the convex hull of `n` points
chosen uniformly and independently from any axis-parallel unit hypercube in `ℝᵈ` is
`O_d((log n + 1)^{d - 1})`. -/
theorem theorem_expected_convexHull_vertices_hypercube (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) (n : ℕ), 1 ≤ n →
      expectedConvexHullVertices (unitHypercube a) n ≤ C * (Real.log (n : ℝ) + 1) ^ (d - 1) := by
  obtain ⟨C, hC_pos, hmain⟩ := theorem_main d hd
  refine ⟨C, hC_pos, fun a n hn ↦ ?_⟩
  have hvol0 : volume (unitHypercube a) ≠ 0 := by rw [volume_unitHypercube]; exact one_ne_zero
  have hvoltop : volume (unitHypercube a) ≠ ∞ := by
    rw [volume_unitHypercube]; exact ENNReal.one_ne_top
  have hprob := isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  have hint_ch := integrable_convexHullVertices_ncard hvol0 hvoltop n
  have hint_bdy : Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (quadrantBoundaryCount (Set.range ω) : ℝ)) (iidUniformMeasure (unitHypercube a) n) := by
    refine Integrable.of_bound (measurable_quadrantBoundaryCount d n).aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), quadrantBoundaryCount_eq]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_range ω)).trans
      (ncard_range_fin_le ω)
  have hle : expectedConvexHullVertices (unitHypercube a) n ≤
      expectedQuadrantBoundaryCount (unitHypercube a) n := by
    rw [expectedConvexHullVertices_eq, expectedQuadrantBoundaryCount_eq]
    refine integral_mono hint_ch hint_bdy fun ω ↦ ?_
    rw [quadrantBoundaryCount_eq]
    have hfin : (Set.range ω ∩ frontier (quadrantHull (Set.range ω))).Finite :=
      (Set.finite_range ω).subset Set.inter_subset_left
    exact_mod_cast Set.ncard_le_ncard
      (convexHullVertices_subset_frontier_quadrantHull hd (Set.finite_range ω)) hfin
  exact hle.trans (hmain a n hn)

end Papers.arxiv_1111_5340
