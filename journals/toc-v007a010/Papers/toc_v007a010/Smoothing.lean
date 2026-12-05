module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Jain and Shengyu Zhang, "The Influence
   Lower Bound Via Query Elimination", toc-v007a010, DOI:
   https://doi.org/10.4086/toc.2011.v007a010. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
public import Papers.toc_v007a010.OSSS
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed Influence Lower Bound and the Perturbed Tribes Separation

Formalization of Corollary 1.4 (the smoothed influence lower bound) and the Tribes separation
example from Section 1 of Rahul Jain and Shengyu Zhang,
*The Influence Lower Bound Via Query Elimination*
(`toc-v007a010`, doi:10.4086/toc.2011.v007a010), together with joint-hypothesis non-vacuity
witnesses for all headline theorems.

## Main definitions

* `Papers.«toc-v007a010».probNe`: disagreement probability `Pr_{X ~ ν}[f(X) ≠ g(X)]`.
* `Papers.«toc-v007a010».eventDensity`: uniform probability `Pr_{X ~ unif}[X ∈ S]`.
* `Papers.«toc-v007a010».perturbedTribes`: the Section 1 function `f(x) = x₁` on a cylinder
  `S = {0, 1} × S'` and `f(x) = Tribes(x)` outside `S` (using `tribesLen_pos` for the first bit).

## Main results

* `Papers.«toc-v007a010».distExpectedQueryComplexity_le_of_probNe_le`:
  `D_{ε + δ}^ν(g) ≤ D_ε^ν(f)` whenever `Pr[f(X) ≠ g(X)] ≤ δ`.
* `Papers.«toc-v007a010».corollary_1_4`, `Papers.«toc-v007a010».corollary_1_4_iid`,
  `Papers.«toc-v007a010».corollary_1_4_mul`: Corollary 1.4.
* `Papers.«toc-v007a010».half_mul_eventDensity_le_influence_zero_perturbedTribes`,
  `Papers.«toc-v007a010».direct_eq2_bound_perturbedTribes_le`: the direct Equation (2) lower bound
  on `perturbedTribes` is at most `2 / δ`.
* `Papers.«toc-v007a010».tribes_smoothing_lower_bound`: Corollary 1.4 yields the lower bound
  `n / (24 * log n)` on `perturbedTribes`.
* `Papers.«toc-v007a010».explicit_tribes_separation`: explicit unconditional separation family at
  `δ = 1 / 8`, `ε = 1 / 8` for all `w ≥ 4`.
-/

public section

namespace Papers.toc_v007a010

open Convexity Finset Function
open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Corollary 1.4: The Smoothed Influence Lower Bound -/

section Corollary14

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Disagreement probability `Pr_{X ~ ν}[f(X) ≠ g(X)]`. -/
noncomputable def probNe (ν : PMF (∀ i, α i)) (f g : (∀ i, α i) → Z) : ℝ := by
  classical
  exact ∑ x, (ν x).toReal * if f x = g x then 0 else 1

theorem probNe_nonneg (ν : PMF (∀ i, α i)) (f g : (∀ i, α i) → Z) : 0 ≤ probNe ν f g := by
  classical
  unfold probNe
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- Triangle inequality for distributional error: `ε_g(t) ≤ ε_f(t) + Pr[f(X) ≠ g(X)]`. -/
theorem QueryTree.distributionalError_le_add_probNe (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f g : (∀ i, α i) → Z) :
    t.distributionalError ν g ≤ t.distributionalError ν f + probNe ν f g := by
  classical
  simp only [QueryTree.distributionalError_eq_sum, probNe, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h1 : t.eval x = f x <;> by_cases h2 : f x = g x
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h2]
  · by_cases h3 : t.eval x = g x
    · simp only [h2, h3, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h1, h2, h3, ↓reduceIte]; norm_num

/-- Triangle inequality for randomized distributional error:
`ε_g(P) ≤ ε_f(P) + Pr[f(X) ≠ g(X)]`. -/
theorem RandomizedQueryTree.distributionalError_le_add_probNe (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f g : (∀ i, α i) → Z) :
    P.distributionalError ν g ≤ P.distributionalError ν f + probNe ν f g := by
  have htot : ∑ t ∈ P.weights.support, P.weights t = 1 := P.total
  rw [RandomizedQueryTree.distributionalError_eq_sum,
    RandomizedQueryTree.distributionalError_eq_sum]
  calc
    P.weights.sum (fun t w => w * t.distributionalError ν g)
      ≤ P.weights.sum fun t w => w * (t.distributionalError ν f + probNe ν f g) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (t.distributionalError_le_add_probNe ν f g) (P.weights_nonneg t)
    _ = (P.weights.sum fun t w => w * t.distributionalError ν f) + probNe ν f g := by
        simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [htot, one_mul]

/-- If `Pr_{X ~ ν}[f(X) ≠ g(X)] ≤ δ`, then `D_{ε + δ}^ν(g) ≤ D_ε^ν(f)`. -/
theorem distExpectedQueryComplexity_le_of_probNe_le (ν : PMF (∀ i, α i))
    {ε δ : ℝ} (hε : 0 ≤ ε) {f g : (∀ i, α i) → Z} (hfg : probNe ν f g ≤ δ) :
    distExpectedQueryComplexity ν (ε + δ) g ≤ distExpectedQueryComplexity ν ε f :=
  le_distExpectedQueryComplexity hε fun P hP =>
    distExpectedQueryComplexity_le ((P.distributionalError_le_add_probNe ν f g).trans (by linarith))

/-- Division-free form of **Corollary 1.4**. -/
theorem corollary_1_4_mul (p : ∀ j, PMF (α j)) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {f g : (∀ j, α j) → Z} (hfg : probNe (pi p) f g ≤ δ) :
    1 - fMax (pi p) g - ε - δ ≤ distExpectedQueryComplexity (pi p) (ε + δ) g * maxInfluence p g ∧
      distExpectedQueryComplexity (pi p) (ε + δ) g ≤ distExpectedQueryComplexity (pi p) ε f := by
  refine ⟨?_, distExpectedQueryComplexity_le_of_probNe_le (pi p) hε hfg⟩
  have h := theorem_1_3_query_complexity_mul p (add_nonneg hε hδ) g
  linarith

/-- **Corollary 1.4 (Smoothed influence lower bound, general independent product `pi p`)**:
if `Pr[f(X) ≠ g(X)] ≤ δ` and `inf_max(g, p) > 0`, then
`D_ε^{pi p}(f) ≥ D_{ε + δ}^{pi p}(g) ≥ (1 - f_max(g) - ε - δ) / inf_max(g, p)`. -/
theorem corollary_1_4 (p : ∀ j, PMF (α j)) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {f g : (∀ j, α j) → Z} (hfg : probNe (pi p) f g ≤ δ) (hinf : 0 < maxInfluence p g) :
    (1 - fMax (pi p) g - ε - δ) / maxInfluence p g ≤
        distExpectedQueryComplexity (pi p) (ε + δ) g ∧
      distExpectedQueryComplexity (pi p) (ε + δ) g ≤ distExpectedQueryComplexity (pi p) ε f := by
  refine ⟨?_, distExpectedQueryComplexity_le_of_probNe_le (pi p) hε hfg⟩
  have h := theorem_1_3_query_complexity p (add_nonneg hε hδ) g hinf
  simpa only [sub_add_eq_sub_sub] using h

/-- **Corollary 1.4** specialized to the i.i.d. product distribution `μ^{\otimes n}` on
`Fin n → X`. -/
theorem corollary_1_4_iid {n : ℕ} {X : Type*} [Fintype X] (μ : PMF X)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {f g : (Fin n → X) → Z}
    (hfg : probNe (pi fun _ : Fin n => μ) f g ≤ δ)
    (hinf : 0 < maxInfluence (fun _ => μ) g) :
    (1 - fMax (pi fun _ : Fin n => μ) g - ε - δ) / maxInfluence (fun _ => μ) g ≤
        distExpectedQueryComplexity (pi fun _ : Fin n => μ) (ε + δ) g ∧
      distExpectedQueryComplexity (pi fun _ : Fin n => μ) (ε + δ) g ≤
        distExpectedQueryComplexity (pi fun _ : Fin n => μ) ε f :=
  corollary_1_4 (fun _ => μ) hε hδ hfg hinf

end Corollary14

/-! ### Section 1 Example: Tribes Perturbed on a Cylinder Set -/

section TribesExample

open Cslib.BitString

/-- For `w ≥ 2`, `tribesSize w * w` is strictly positive. -/
theorem tribesLen_pos {w : ℕ} (hw : 2 ≤ w) : 0 < tribesSize w * w :=
  Nat.mul_pos (lt_of_lt_of_le Nat.one_le_two_pow (two_pow_sub_one_le_tribesSize (by omega)))
    (by omega)

/-- Uniform density `Pr_{X ~ unif}[S X]` of a subset `S` of `{0, 1}^n`. -/
noncomputable def eventDensity {n : ℕ} (S : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ∑ x, (pi (fun _ : Fin n => uniformOfFintype Bool) x).toReal * if S x then 1 else 0

theorem eventDensity_nonneg {n : ℕ} (S : (Fin n → Bool) → Prop) : 0 ≤ eventDensity S := by
  classical
  unfold eventDensity
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- **Section 1 perturbed Tribes function**: `f(x) = x₀` if `x ∈ S`, else `Tribes_{w, s}(x)`,
where `s = tribesSize w`. -/
noncomputable def perturbedTribes (w : ℕ) (hw : 2 ≤ w)
    (S : (Fin (tribesSize w * w) → Bool) → Prop) (x : Fin (tribesSize w * w) → Bool) : Bool := by
  classical
  exact if S x then x ⟨0, tribesLen_pos hw⟩ else tribes w (tribesSize w) x

/-- `perturbedTribes` disagrees with `tribes` on at most `S`, so `Pr[f(X) ≠ g(X)] ≤ density(S)`. -/
theorem probNe_perturbedTribes_le {w : ℕ} (hw : 2 ≤ w)
    (S : (Fin (tribesSize w * w) → Bool) → Prop) :
    probNe (pi fun _ => uniformOfFintype Bool)
      (perturbedTribes w hw S) (tribes w (tribesSize w)) ≤ eventDensity S := by
  classical
  simp only [probNe, eventDensity, perturbedTribes]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hS : S x
  · by_cases heq : x ⟨0, tribesLen_pos hw⟩ = tribes w (tribesSize w) x <;> simp [hS, heq]
  · simp [hS]

/-- If `S = {0, 1} × S'` is independent of the first bit, then the first bit has influence at
least `density(S) / 2` on `perturbedTribes`. -/
theorem half_mul_eventDensity_le_influence_zero_perturbedTribes {w : ℕ} (hw : 2 ≤ w)
    (S : (Fin (tribesSize w * w) → Bool) → Prop)
    (hS : ∀ x b, S (Function.update x ⟨0, tribesLen_pos hw⟩ b) ↔ S x) :
    (1 / 2 : ℝ) * eventDensity S ≤
      influence (fun _ => uniformOfFintype Bool)
        (perturbedTribes w hw S) ⟨0, tribesLen_pos hw⟩ := by
  classical
  let i₀ : Fin (tribesSize w * w) := ⟨0, tribesLen_pos hw⟩
  rw [eventDensity, influence_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hSx : S x
  · simp only [hSx, ↓reduceIte, mul_one]
    have hinner :
        (∑ y : Bool, ((uniformOfFintype Bool) y).toReal *
            if perturbedTribes w hw S x = perturbedTribes w hw S (Function.update x i₀ y)
            then (0 : ℝ) else 1) = 1 / 2 := by
      rw [Fintype.sum_bool]
      simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, perturbedTribes, i₀, hS x, hSx, ↓reduceIte, Function.update_self]
      cases x ⟨0, tribesLen_pos hw⟩ <;> norm_num
    linarith
  · simp only [hSx, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- Applying Equation (2) directly to `perturbedTribes` gives a lower bound of at most `2 / δ`,
independent of `n`. -/
theorem direct_eq2_bound_perturbedTribes_le {w : ℕ} (hw : 2 ≤ w)
    (S : (Fin (tribesSize w * w) → Bool) → Prop)
    (hS : ∀ x b, S (Function.update x ⟨0, tribesLen_pos hw⟩ b) ↔ S x)
    (hpos : 0 < eventDensity S) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 - fMax (pi fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) - ε) /
        maxInfluence (fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) ≤
      2 / eventDensity S := by
  have hinf0 : (1 / 2 : ℝ) * eventDensity S ≤
      maxInfluence (fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) :=
    (half_mul_eventDensity_le_influence_zero_perturbedTribes hw S hS).trans
      (influence_le_maxInfluence _ _ _)
  have hinf_pos : 0 < maxInfluence (fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) :=
    lt_of_lt_of_le (by positivity) hinf0
  have hfmax0 : 0 ≤ fMax (pi fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) := by
    obtain ⟨z, hz⟩ := exists_outputProb_eq_fMax _ (perturbedTribes w hw S)
    exact hz ▸ outputProb_nonneg _ _ z
  calc
    (1 - fMax (pi fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) - ε) /
        maxInfluence (fun _ => uniformOfFintype Bool) (perturbedTribes w hw S)
      ≤ 1 / maxInfluence (fun _ => uniformOfFintype Bool) (perturbedTribes w hw S) := by
        gcongr
        linarith
    _ ≤ 1 / ((1 / 2 : ℝ) * eventDensity S) := by
        exact one_div_le_one_div_of_le (by positivity) hinf0
    _ = 2 / eventDensity S := by field_simp

/-- Upper and lower bounds on `maxInfluence` of balanced `Tribes` under the uniform distribution
(combining `CslibFrontier`'s `TribesInfluence` with Definition 1.1). -/
theorem maxInfluence_tribes_bounds {w : ℕ} (hw : 2 ≤ w) :
    Real.log (tribesSize w * w : ℕ) / (8 * (tribesSize w * w : ℕ)) ≤
        maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) ∧
      maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) ≤
        3 * Real.log (tribesSize w * w : ℕ) / (tribesSize w * w : ℕ) := by
  have hn : 0 < tribesSize w * w := tribesLen_pos hw
  have hlog_nonneg : 0 ≤ Real.log (tribesSize w * w : ℕ) := Real.log_natCast_nonneg _
  constructor
  · let k₀ : Fin (tribesSize w * w) := ⟨0, hn⟩
    refine le_trans ?_ (influence_le_maxInfluence _ _ k₀)
    rw [influence_uniformBool_eq_half_cslib]
    have hlo := log_div_le_influence_tribes (by omega : 1 ≤ w) k₀
    calc
      Real.log (tribesSize w * w : ℕ) / (8 * (tribesSize w * w : ℕ))
        = (1 / 2 : ℝ) * (Real.log (tribesSize w * w : ℕ) / (4 * (tribesSize w * w : ℕ))) := by
          ring
      _ ≤ (1 / 2 : ℝ) *
            Cslib.BitString.influence k₀ (fun x => signVal (tribes w (tribesSize w) x)) := by
          linarith
  · refine maxInfluence_le (by positivity) fun k => ?_
    rw [influence_uniformBool_eq_half_cslib]
    have hhi := influence_tribes_le hw k
    calc
      (1 / 2 : ℝ) *
          Cslib.BitString.influence k (fun x => signVal (tribes w (tribesSize w) x))
        ≤ (1 / 2 : ℝ) * (6 * Real.log (tribesSize w * w : ℕ) / (tribesSize w * w : ℕ)) := by
          linarith
      _ = 3 * Real.log (tribesSize w * w : ℕ) / (tribesSize w * w : ℕ) := by ring

/-- For balanced `Tribes`, `f_max ≤ 1 / 2 + 2 ^ (-w)`. -/
theorem fMax_tribes_le (w : ℕ) :
    fMax (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) ≤
      1 / 2 + (2⁻¹ : ℝ) ^ w := by
  have htrue :
      outputProb (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) true =
        𝔼 x, bitVal ℝ (tribes w (tribesSize w) x) := by
    rw [outputProb_eq_sum, pi_uniformOfFintype, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    cases tribes w (tribesSize w) x <;> simp [bitVal]
  have hsum := outputProb_false_add_outputProb_true
    (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w))
  have hbal := abs_le.mp (abs_expect_bitVal_tribes_sub_half_le
    (one_div_two_le_pow_tribesSize w) (pow_tribesSize_add_one_lt_one_div_two w))
  refine fMax_le fun b => ?_
  cases b
  · linarith
  · linarith

/-- **Section 1 Tribes smoothing lower bound**: for `w ≥ 3`, any `S` of density `≤ δ`, and any
`ε, δ ≥ 0` with `ε + δ ≤ 1 / 4`, Corollary 1.4 yields
`D_ε^{unif}(perturbedTribes) ≥ n / (24 * log n)` where `n = tribesSize w * w`. -/
theorem tribes_smoothing_lower_bound {w : ℕ} (hw : 3 ≤ w)
    (S : (Fin (tribesSize w * w) → Bool) → Prop)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hS : eventDensity S ≤ δ) (hεδ : ε + δ ≤ 1 / 4) :
    ((tribesSize w * w : ℕ) : ℝ) / (24 * Real.log (tribesSize w * w : ℕ)) ≤
      distExpectedQueryComplexity (pi fun _ => uniformOfFintype Bool) ε
        (perturbedTribes w (by omega) S) := by
  have hw2 : 2 ≤ w := by omega
  have hN_ge : (2 : ℝ) ≤ ((tribesSize w * w : ℕ) : ℝ) := by
    have h1 : 1 ≤ tribesSize w :=
      Nat.one_le_two_pow.trans (two_pow_sub_one_le_tribesSize (by omega))
    exact_mod_cast (show 2 ≤ tribesSize w * w by nlinarith)
  have hN_pos : (0 : ℝ) < ((tribesSize w * w : ℕ) : ℝ) := by linarith
  have hlog_pos : 0 < Real.log ((tribesSize w * w : ℕ) : ℝ) := Real.log_pos (by linarith)
  obtain ⟨hinf_lo, hinf_hi⟩ := maxInfluence_tribes_bounds hw2
  have hinf_pos : 0 < maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) :=
    lt_of_lt_of_le (by positivity) hinf_lo
  have hpow : (2⁻¹ : ℝ) ^ w ≤ 1 / 8 :=
    calc
      (2⁻¹ : ℝ) ^ w ≤ (2⁻¹ : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 8 := by norm_num
  have hnum : (1 / 8 : ℝ) ≤
      1 - fMax (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) - ε - δ := by
    linarith [fMax_tribes_le w]
  have hcor := corollary_1_4_iid (uniformOfFintype Bool) hε hδ
    ((probNe_perturbedTribes_le hw2 S).trans hS) hinf_pos
  have hratio :
      ((tribesSize w * w : ℕ) : ℝ) / (24 * Real.log (tribesSize w * w : ℕ)) ≤
        (1 - fMax (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) - ε - δ) /
          maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) := by
    calc
      ((tribesSize w * w : ℕ) : ℝ) / (24 * Real.log (tribesSize w * w : ℕ))
        = (1 / 8 : ℝ) / (3 * Real.log (tribesSize w * w : ℕ) / (tribesSize w * w : ℕ)) := by
          field_simp
          ring
      _ ≤ (1 / 8 : ℝ) /
            maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) :=
          div_le_div_of_nonneg_left (by norm_num) hinf_pos hinf_hi
      _ ≤ (1 - fMax (pi fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) - ε - δ) /
            maxInfluence (fun _ => uniformOfFintype Bool) (tribes w (tribesSize w)) :=
          div_le_div_of_nonneg_right hnum hinf_pos.le
  exact hratio.trans (hcor.1.trans hcor.2)

/-- Explicit cylinder set `S_w = {x | x₁ = true ∧ x₂ = true ∧ x₃ = true}` of exact density `1 / 8`
for `w ≥ 4` (so `n = tribesSize w * w ≥ 32 ≥ 4`). -/
def explicitTribesCylinder (w : ℕ) (hw : 4 ≤ w) (x : Fin (tribesSize w * w) → Bool) : Prop :=
  have hn : 4 ≤ tribesSize w * w := by
    have hpow : 8 ≤ 2 ^ (w - 1) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs : 8 ≤ tribesSize w := hpow.trans (two_pow_sub_one_le_tribesSize (by omega))
    nlinarith
  x ⟨1, by omega⟩ = true ∧ x ⟨2, by omega⟩ = true ∧ x ⟨3, by omega⟩ = true

theorem eventDensity_explicitTribesCylinder {w : ℕ} (hw : 4 ≤ w) :
    eventDensity (explicitTribesCylinder w hw) = 1 / 8 := by
  classical
  have hn : 4 ≤ tribesSize w * w := by
    have hpow : 8 ≤ 2 ^ (w - 1) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs : 8 ≤ tribesSize w := hpow.trans (two_pow_sub_one_le_tribesSize (by omega))
    nlinarith
  let u : PMF Bool := uniformOfFintype Bool
  let i1 : Fin (tribesSize w * w) := ⟨1, by omega⟩
  let i2 : Fin (tribesSize w * w) := ⟨2, by omega⟩
  let i3 : Fin (tribesSize w * w) := ⟨3, by omega⟩
  have h21 : i2 ≠ i1 := by simp [i1, i2]
  have h31 : i3 ≠ i1 := by simp [i1, i3]
  have h32 : i3 ≠ i2 := by simp [i2, i3]
  have hu (b : Bool) : (u b).toReal = 1 / 2 := by
    simp [u, uniformOfFintype_apply]
  have h1 :
      eventDensity (explicitTribesCylinder w hw) =
        (1 / 2 : ℝ) * ∑ x : Fin (tribesSize w * w) → Bool,
          ((pi fun _ => u) x).toReal * if x i2 = true ∧ x i3 = true then 1 else 0 := by
    rw [eventDensity, sum_pi_mul_update (fun _ => u) i1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Fintype.sum_bool]
    simp only [explicitTribesCylinder, i1, i2, i3, Function.update_self,
      Function.update_of_ne h21, Function.update_of_ne h31, hu]
    cases x ⟨2, by omega⟩ <;> cases x ⟨3, by omega⟩ <;> norm_num
  have h2 :
      (∑ x : Fin (tribesSize w * w) → Bool,
          ((pi fun _ => u) x).toReal * if x i2 = true ∧ x i3 = true then 1 else 0) =
        (1 / 2 : ℝ) * ∑ x : Fin (tribesSize w * w) → Bool,
          ((pi fun _ => u) x).toReal * if x i3 = true then 1 else 0 := by
    rw [sum_pi_mul_update (fun _ => u) i2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    congr 1
    rw [Fintype.sum_bool]
    simp only [Function.update_self, Function.update_of_ne h32, hu]
    cases x i3 <;> norm_num
  have h3 :
      (∑ x : Fin (tribesSize w * w) → Bool,
          ((pi fun _ => u) x).toReal * if x i3 = true then 1 else 0) = 1 / 2 := by
    rw [sum_pi_mul_eval (fun _ => u) i3 (fun b => if b = true then (1 : ℝ) else 0),
      Fintype.sum_bool]
    simp [hu]
  rw [h1, h2, h3]
  norm_num

/-- **Explicit unconditional separation between Equation (2) and Corollary 1.4 (Section 1)**:
for every `w ≥ 4`, the explicit perturbed Tribes function `f_w` satisfies:
1. Direct Equation (2) yields at most the constant `16` (for every `ε ≥ 0`);
2. Corollary 1.4 yields `D_{1/8}^{unif}(f_w) ≥ n / (24 * log n)` with `n = tribesSize w * w`. -/
theorem explicit_tribes_separation {w : ℕ} (hw : 4 ≤ w) :
    (1 - fMax (pi fun _ => uniformOfFintype Bool)
          (perturbedTribes w (by omega) (explicitTribesCylinder w hw)) - (1 / 8 : ℝ)) /
        maxInfluence (fun _ => uniformOfFintype Bool)
          (perturbedTribes w (by omega) (explicitTribesCylinder w hw)) ≤ 16 ∧
      ((tribesSize w * w : ℕ) : ℝ) / (24 * Real.log (tribesSize w * w : ℕ)) ≤
        distExpectedQueryComplexity (pi fun _ => uniformOfFintype Bool) (1 / 8)
          (perturbedTribes w (by omega) (explicitTribesCylinder w hw)) := by
  have hdens := eventDensity_explicitTribesCylinder hw
  have hS_indep :
      ∀ x b, explicitTribesCylinder w hw (Function.update x ⟨0, tribesLen_pos (by omega)⟩ b) ↔
        explicitTribesCylinder w hw x := by
    intro x b
    simp [explicitTribesCylinder]
  refine ⟨?_, ?_⟩
  · have hdir := direct_eq2_bound_perturbedTribes_le (by omega) (explicitTribesCylinder w hw)
      hS_indep (by rw [hdens]; norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [hdens] at hdir
    linarith
  · exact tribes_smoothing_lower_bound (by omega) (explicitTribesCylinder w hw)
      (by norm_num) (by norm_num) hdens.le (by norm_num)

end TribesExample

/-! ### Joint-hypothesis non-vacuity witnesses for all headline theorems -/

section NonVacuityWitnesses

/-- Non-degenerate 3-bit majority function witnessing Theorem 1.2, Theorem 1.3, Corollary 1.4,
Remark 1.5, and the transitive monotone `Ω(n^{2/3})` lower bound. -/
def majority3 (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Non-vacuity witness for the transitive monotone lower bound (`majority3` on `Fin 3`):
`majority3` is monotone, nonconstant, and invariant under all permutations of `Fin 3`, giving a
concrete critical threshold `p ∈ (0, 1)` with `D_0^{μ_p^{\otimes 3}}(majority3) ≥ 3 ^ (2 / 3)`. -/
theorem majority3_transitive_monotone_witness :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      outputProb (pi fun _ => biasPMF p hp0.le hp1.le) majority3 true = 1 / 2 ∧
      ((3 : ℝ) ^ ((2 : ℝ) / 3)) ≤
        distExpectedQueryComplexity (pi fun _ => biasPMF p hp0.le hp1.le) 0 majority3 := by
  have hmono : Monotone majority3 := by
    intro x y hxy
    have h0 := hxy 0; have h1 := hxy 1; have h2 := hxy 2
    revert h0 h1 h2
    simp only [majority3]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
  have hnc : ∃ x y, majority3 x ≠ majority3 y :=
    ⟨fun _ => false, fun _ => true, by decide⟩
  have htrans : ∀ i j : Fin 3, ∃ σ : Equiv.Perm (Fin 3), σ i = j ∧
      ∀ x, majority3 (x ∘ σ) = majority3 x := by
    intro i j
    refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun x => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp only [majority3, Function.comp_apply, Equiv.swap_apply_def, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      generalize x 0 = b0 <;> generalize x 1 = b1 <;> generalize x 2 = b2 <;>
      cases b0 <;> cases b1 <;> cases b2 <;> rfl
  simpa using transitive_monotone_query_complexity_ge hmono hnc htrans

/-- Non-vacuity witness for **Theorem 1.2 (OSSS)**: on `majority3` under the uniform distribution
on `Fin 3 → Bool`, `Var[signVal ∘ majority3] > 0`, `maxInfluence > 0`, and Theorem 1.2 gives a
nontrivial zero-error lower bound. -/
theorem majority3_osss_witness :
    let p : Fin 3 → PMF Bool := fun _ => uniformOfFintype Bool
    0 < distVariance (pi p) (fun x => Cslib.BitString.signVal (majority3 x)) ∧
      0 < maxInfluence p majority3 ∧
      distVariance (pi p) (fun x => Cslib.BitString.signVal (majority3 x)) /
          (2 * maxInfluence p majority3) ≤
        distExpectedQueryComplexity (pi p) 0 majority3 := by
  intro p
  have hf_true : outputProb (pi p) majority3 true = 1 / 2 := by
    rw [outputProb_eq_sum, pi_uniformOfFintype]
    have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num
    have hsum :
        (∑ x : Fin 3 → Bool, if majority3 x = true then (1 : ℝ) else 0) = 4 := by
      have hcount :
          (Finset.univ.filter fun x : Fin 3 → Bool => majority3 x = true).card = 4 := by decide
      rw [Finset.sum_boole, hcount]
      norm_num
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard,
      ← Finset.mul_sum, hsum]
    norm_num
  have hf_false : outputProb (pi p) majority3 false = 1 / 2 := by
    linarith [outputProb_false_add_outputProb_true (pi p) majority3]
  have hvar : distVariance (pi p) (fun x => Cslib.BitString.signVal (majority3 x)) = 1 := by
    rw [distVariance_signVal_eq_four_mul, hf_false, hf_true]
    norm_num
  have hvar_pos : 0 < distVariance (pi p) (fun x => Cslib.BitString.signVal (majority3 x)) := by
    linarith
  have hinf := maxInfluence_pos_of_variance_pos p hvar_pos
  exact ⟨hvar_pos, hinf, theorem_1_2_query_complexity p majority3 hinf⟩

/-- Non-vacuity witness for Theorem 1.3 (non-Boolean alphabet `Fin 3`, Remark 1.5(1)) and
Remark 1.5(2) (metric space `ℝ`): the coordinate sum `f(x) = x₀ + x₁` on `(Fin 2 → Fin 3) → ℝ`
has strictly positive `maxInfluence` and satisfies both Equation (2) and the metric-space
inequality for every randomized query tree `P`. -/
theorem nonboolean_metric_witness :
    let p : Fin 2 → PMF (Fin 3) := fun _ => uniformOfFintype (Fin 3)
    let f : (Fin 2 → Fin 3) → ℝ := fun x => (x 0 : ℕ) + (x 1 : ℕ)
    0 < maxInfluence p f ∧
      (1 - fMax (pi p) f - (1 / 10 : ℝ)) / maxInfluence p f ≤
        distExpectedQueryComplexity (pi p) (1 / 10) f ∧
      ∀ P : RandomizedQueryTree (Fin 2) (fun _ => Fin 3) ℝ,
        pairExpectedDist (pi p) f / 2 - P.metricError (pi p) f ≤
          ∑ i, P.queryProb (pi p) i * metricInfluence p f i := by
  intro p f
  have hfmax : fMax (pi p) f < 1 := by
    have hne : f (fun _ => 0) ≠ f (fun _ => 1) := by norm_num [f]
    have h0pos : (0 : ℝ) < ((pi p) (fun _ => (0 : Fin 3))).toReal := by
      simp [p, pi_apply, uniformOfFintype_apply]
    have h1pos : (0 : ℝ) < ((pi p) (fun _ => (1 : Fin 3))).toReal := by
      simp [p, pi_apply, uniformOfFintype_apply]
    have hsum_le (z : ℝ) (x₀ : Fin 2 → Fin 3) (hx₀ : f x₀ ≠ z) :
        outputProb (pi p) f z + ((pi p) x₀).toReal ≤ 1 := by
      classical
      calc
        outputProb (pi p) f z + ((pi p) x₀).toReal
          = (∑ x ∈ Finset.univ.erase x₀, ((pi p) x).toReal * if f x = z then 1 else 0) +
              ((pi p) x₀).toReal := by
            rw [outputProb_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
            simp [hx₀]
        _ ≤ (∑ x ∈ Finset.univ.erase x₀, ((pi p) x).toReal) + ((pi p) x₀).toReal := by
            gcongr with x _
            by_cases hx : f x = z
            · simp [hx]
            · simp only [hx, ↓reduceIte, mul_zero]
              exact ENNReal.toReal_nonneg
        _ = ∑ x : Fin 2 → Fin 3, ((pi p) x).toReal := by
            rw [add_comm]
            exact Finset.add_sum_erase _ (fun x => ((pi p) x).toReal) (Finset.mem_univ x₀)
        _ = 1 := sum_toReal (pi p)
    obtain ⟨z, hz⟩ := exists_outputProb_eq_fMax (pi p) f
    rw [← hz]
    by_cases h0 : f (fun _ => 0) = z
    · have h1 : f (fun _ => 1) ≠ z := fun h => hne (h0.trans h.symm)
      linarith [hsum_le z (fun _ => 1) h1]
    · linarith [hsum_le z (fun _ => 0) h0]
  have hinf := maxInfluence_pos_of_fMax_lt_one p hfmax
  exact ⟨hinf, theorem_1_3_query_complexity p (by norm_num) f hinf,
    fun P => remark_1_5_metric_pair_dist p f P⟩

end NonVacuityWitnesses

end Papers.toc_v007a010
