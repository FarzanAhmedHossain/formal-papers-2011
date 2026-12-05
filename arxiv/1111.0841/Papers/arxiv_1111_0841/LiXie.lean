module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo, Xuecheng Pang, "A Non explicit
   counterexample to a problem of quasi-normality", arXiv:1111.0841 (v1),
   https://arxiv.org/abs/1111.0841. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_0841.ZalcmanLimit

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.Order

/-!
# The Li–Xie Higher-Derivative Normality Theorem via Zalcman's Lemma (`arXiv:1111.0841`)

This module completes the Nevanlinna-free proof of the Li–Xie higher-derivative normality criterion
from Section 2 of Shahar Nevo and Xuecheng Pang, *A Non explicit counterexample to a problem of
quasi-normality* (`arXiv:1111.0841v1`, 2011-11-03), under standard Lean axioms:

1. **Sufficiency direction `(⇐)` (`isNormalMeromorphicOn_of_isLocallyBoundedHigherQuotOn`)**:
   for `1 ≤ k` and a meromorphic family `ℱ` on an open planar set `D` whose zeros in `D` all have
   multiplicity at least `k`, local uniform boundedness of `|f^(k)(z)| / (1 + |f(z)|^(k + 1))`
   implies normality of `ℱ` on `D`. By Zalcman's rescaling lemma and
   `zalcmanLimitFamily_subset_boundedDegreePolySphereFamily`, any non-normality blow-up limit `g`
   would be a nonconstant polynomial `P` of degree at most `k - 1`; by algebraic closedness of `ℂ`,
   `P` has a root `ζ₀`, where Hurwitz's zero-multiplicity theorem forces root multiplicity `≥ k`,
   contradicting `0 < P.natDegree ≤ k - 1`.
2. **Full `↔` characterization (`isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn` and
   `isNormalMeromorphicSeqOn_iff_isLocallyBoundedHigherQuotOn`)**: combining sufficiency with the
   zero-multiplicity-free necessity theorem `isLocallyBoundedHigherQuotOn_of_isNormalMeromorphicOn`
   from `Papers.arxiv_1111_0841.PoleEscape` yields the full equivalence for families and sequences.
3. **Intended-domain joint non-vacuity (`liXieWitnessFamily_joint_nonvacuity`)**: for every
   `1 ≤ k`, the infinite family `liXieWitnessFamily k` of rational maps
   `z ↦ ((z - 1 / (n + 2)) / (z - 2)) ^ k` into `OnePoint ℂ` on `ball (0 : ℂ) 3` consists of
   nonconstant meromorphic maps each possessing both an interior pole at `2 ∈ ball (0 : ℂ) 3` and
   an interior zero of exact multiplicity `k` at `1 / (n + 2) ∈ ball (0 : ℂ) 3`, and satisfies all
   hypotheses and both sides of the equivalence simultaneously.

## Main declarations

* `Papers.arxiv_1111_0841.isNormalMeromorphicOn_of_isLocallyBoundedHigherQuotOn`: sufficiency
  direction `(⇐)` of the Li–Xie normality criterion.
* `Papers.arxiv_1111_0841.isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn`,
  `Papers.arxiv_1111_0841.isNormalMeromorphicSeqOn_iff_isLocallyBoundedHigherQuotOn`: full `↔`
  Li–Xie normality criterion for meromorphic families and sequences (`1 ≤ k`).
* `Papers.arxiv_1111_0841.liXieWitnessNode`, `Papers.arxiv_1111_0841.liXieWitnessSeq`,
  `Papers.arxiv_1111_0841.liXieWitnessLimit`, `Papers.arxiv_1111_0841.liXieWitnessFamily`,
  `Papers.arxiv_1111_0841.liXieWitnessFamily_joint_nonvacuity`: infinite pole-and-zero meromorphic
  family witnessing joint satisfiability of all hypotheses and conclusions on `ball (0 : ℂ) 3`.

## Source correspondence

In `main.tex` (`arXiv:1111.0841v1`): Abstract (lines 173–180), Theorem 2 (eq. `(2)`, lines
230–241), and Section 2 (lines 309–322, combined with lines 323–401 in
`Papers.arxiv_1111_0841.PoleEscape`).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Function Metric OnePoint Polynomial Set Topology
open scoped Manifold

/-! ### Section 1: Sufficiency direction `(⇐)` and full `↔` Li–Xie criterion -/

section LiXieTheorem

private lemma deriv_comp_affine_pt (F : ℂ → ℂ) (z₀ c ζ : ℂ) :
    deriv (fun w ↦ F (z₀ + c * w)) ζ = c * deriv F (z₀ + c * ζ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have haff : HasDerivAt (fun w : ℂ ↦ z₀ + c * w) c ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul c).const_add z₀
    by_cases hF : DifferentiableAt ℂ F (z₀ + c * ζ)
    · simpa only [Function.comp_def, mul_comm] using (hF.hasDerivAt.comp ζ haff).deriv
    · have hnF : ¬ DifferentiableAt ℂ (fun w ↦ F (z₀ + c * w)) ζ := fun hcomp ↦ hF <| by
        have hinv : DifferentiableAt ℂ (fun y : ℂ ↦ c⁻¹ * (y - z₀)) (z₀ + c * ζ) :=
          (differentiableAt_id.sub_const z₀).const_mul c⁻¹
        have hpt : c⁻¹ * (z₀ + c * ζ - z₀) = ζ := by
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        have hsub : ((fun w ↦ F (z₀ + c * w)) ∘ fun y ↦ c⁻¹ * (y - z₀)) = F := by
          ext y; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
        exact hsub ▸ (hpt ▸ hcomp).comp (z₀ + c * ζ) hinv
      rw [deriv_zero_of_not_differentiableAt hF, deriv_zero_of_not_differentiableAt hnF, mul_zero]

private lemma iteratedDeriv_comp_affine_pt (m : ℕ) (F : ℂ → ℂ) (z₀ c ζ : ℂ) :
    iteratedDeriv m (fun w ↦ F (z₀ + c * w)) ζ = c ^ m * iteratedDeriv m F (z₀ + c * ζ) := by
  induction m generalizing ζ with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun w ↦ F (z₀ + c * w)) =
        fun w ↦ c ^ m * iteratedDeriv m F (z₀ + c * w) from funext ih,
      deriv_const_mul_field, deriv_comp_affine_pt, ← mul_assoc, ← pow_succ,
      ← congrFun iteratedDeriv_succ (z₀ + c * ζ)]

private lemma analyticOrderAt_affineChart_comp_affine_ge {k : ℕ} {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) {z₀ c ζ : ℂ}
    (hwD : z₀ + c * ζ ∈ D) (hf0 : f (z₀ + c * ζ) = ((0 : ℂ) : OnePoint ℂ))
    (hord : (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) (z₀ + c * ζ)) :
    (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f (z₀ + c * w))) ζ := by
  have hf_cont : ContinuousAt f (z₀ + c * ζ) :=
    ((hf _ hwD).mdifferentiableAt (hD.mem_nhds hwD)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hwD)
    (hf_cont.eventually (isOpen_ne.mem_nhds (hf0 ▸ OnePoint.coe_ne_infty 0))))
  let F : ℂ → ℂ := fun w ↦ OnePoint.affineChart (f w)
  have hF_diff : DifferentiableOn ℂ F (ball (z₀ + c * ζ) r) :=
    differentiableOn_affineChart_comp isOpen_ball
      (hf.mono fun w hw ↦ (hball hw).1) fun w hw ↦ (hball hw).2
  have hF_an : AnalyticAt ℂ F (z₀ + c * ζ) :=
    (hF_diff.analyticOnNhd isOpen_ball) (z₀ + c * ζ) (mem_ball_self hr)
  have haff_an : AnalyticAt ℂ (fun w : ℂ ↦ z₀ + c * w) ζ :=
    (analyticAt_const (v := z₀)).add
      ((analyticAt_const (v := c)).mul (analyticAt_id (𝕜 := ℂ) (z := ζ)))
  have hG_an : AnalyticAt ℂ (fun w ↦ F (z₀ + c * w)) ζ :=
    AnalyticAt.comp (g := F) (f := fun w : ℂ ↦ z₀ + c * w) hF_an haff_an
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF_an] at hord
  rw [show (fun w ↦ OnePoint.affineChart (f (z₀ + c * w))) = fun w ↦ F (z₀ + c * w) from rfl,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG_an]
  intro i hi
  rw [iteratedDeriv_comp_affine_pt i F z₀ c ζ, hord i hi, mul_zero]

private lemma eventually_affine_in_open {z : ℕ → ℂ} {z₀ : ℂ} {ρ : ℕ → ℝ} {D : Set ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hz : Tendsto z atTop (𝓝 z₀))
    (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) (ζ₀ : ℂ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ ζ ∈ ball ζ₀ R, z n + (ρ n : ℂ) * ζ ∈ D := by
  obtain ⟨r, hr, hball_D⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let M : ℝ := ‖ζ₀‖ + max R 0 + 1
  have hM : 0 < M := by positivity
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))),
    hρ.eventually (gt_mem_nhds (div_pos (half_pos hr) hM))] with n hzn hρn ζ hζ
  refine hball_D ?_
  rw [mem_ball, dist_eq_norm, show z n + (ρ n : ℂ) * ζ - z₀ = (z n - z₀) + (ρ n : ℂ) * ζ by ring]
  have hζ_le : ‖ζ‖ ≤ M := by
    have hd : ‖ζ - ζ₀‖ ≤ max R 0 := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hζ).le.trans (le_max_left R 0)
    linarith [norm_le_norm_sub_add ζ ζ₀]
  have hprod : ‖(ρ n : ℂ) * ζ‖ < r / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
    exact (mul_le_mul_of_nonneg_left hζ_le (hρ_pos n).le).trans_lt ((lt_div_iff₀ hM).mp hρn)
  have hzn' : ‖z n - z₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hzn
  linarith [norm_add_le (z n - z₀) ((ρ n : ℂ) * ζ)]

/-- Sufficiency direction `(⇐)` of the Li–Xie normality criterion: if `1 ≤ k`, `ℱ` consists of
meromorphic maps on an open planar set `D` whose zeros in `D` all have multiplicity at least `k`,
and `IsLocallyBoundedHigherQuotOn k ℱ D`, then `ℱ` is normal on `D`. -/
theorem isNormalMeromorphicOn_of_isLocallyBoundedHigherQuotOn {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} (hD : IsOpen D)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hzeros : ∀ f ∈ ℱ, ∀ z ∈ D, f z = ((0 : ℂ) : OnePoint ℂ) →
      (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) z)
    (hbdd : IsLocallyBoundedHigherQuotOn k ℱ D) :
    IsNormalMeromorphicOn ℱ D := by
  by_contra hnot
  obtain ⟨z₀, hz₀, f, z, ρ, g, hf, hzD, hz, hρ_pos, hρ, hg, hnc, hconv⟩ :=
    (Complex.not_isNormalMeromorphicOn_iff_zalcman hD hℱ).mp hnot
  have hg_mem : g ∈ zalcmanLimitFamily ℱ D :=
    mem_zalcmanLimitFamily_iff.mpr ⟨hg, hnc, z₀, hz₀, f, z, ρ, hf, hzD, hz, hρ_pos, hρ, hconv⟩
  have hg_poly : g ∈ boundedDegreePolySphereFamily (k - 1) :=
    zalcmanLimitFamily_subset_boundedDegreePolySphereFamily hk hD hℱ hbdd hg_mem
  obtain ⟨P, hP_deg, hgP⟩ := mem_boundedDegreePolySphereFamily_iff.mp hg_poly
  have hP_pos_deg : 0 < P.natDegree := by
    by_contra hle0
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos hle0
    obtain ⟨ζ₁, ζ₂, hne⟩ := hnc
    rw [hgP ζ₁, hgP ζ₂, Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hne
    simp at hne
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_pos_deg
  have hdeg_pos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP_ne]
    exact WithBot.coe_lt_coe.mpr hP_pos_deg
  obtain ⟨ζ₀, hζ₀_root⟩ := Complex.exists_root hdeg_pos
  have hg_ζ₀ : g ζ₀ = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hgP ζ₀, Polynomial.IsRoot.def.mp hζ₀_root]
  let G : ℕ → ℂ → OnePoint ℂ := fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)
  have hev_in_D := eventually_affine_in_open hD hz₀ hz hρ_pos hρ ζ₀ 1
  have hev_G_md : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G n) (ball ζ₀ 1) :=
    hev_in_D.mono fun n hn ζ hζ ↦
      (((hℱ _ (hf n) _ (hn ζ hζ)).mdifferentiableAt (hD.mem_nhds (hn ζ hζ))).comp ζ
        (mdifferentiableAt_iff_differentiableAt.mpr
          ((differentiableAt_id.const_mul (ρ n : ℂ)).const_add (z n)))).mdifferentiableWithinAt
  have hev_G_mult : ∀ᶠ n in atTop, ∀ ζ ∈ ball ζ₀ 1, G n ζ = ((0 : ℂ) : OnePoint ℂ) →
      (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (G n w)) ζ :=
    hev_in_D.mono fun n hn ζ hζ hG0 ↦
      analyticOrderAt_affineChart_comp_affine_ge hD (hℱ _ (hf n)) (hn ζ hζ) hG0
        (hzeros (f n) (hf n) _ (hn ζ hζ) hG0)
  have hord_g : (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (g w)) ζ₀ :=
    (hconv.mono (subset_univ (ball ζ₀ 1))).analyticOrderAt_affineChart_ge isOpen_ball hev_G_md
      hev_G_mult (mem_ball_self one_pos) hg_ζ₀
  have haff_eq : (fun w ↦ OnePoint.affineChart (g w)) = fun w ↦ P.eval w := by
    ext w; simp [hgP w]
  rw [haff_eq, Polynomial.analyticOrderAt_eval hP_ne ζ₀] at hord_g
  have hk_le_rm : k ≤ P.rootMultiplicity ζ₀ := WithTop.coe_le_coe.mp hord_g
  have hdvd : (Polynomial.X - Polynomial.C ζ₀) ^ P.rootMultiplicity ζ₀ ∣ P :=
    Polynomial.pow_rootMultiplicity_dvd P ζ₀
  have hdeg_dvd := Polynomial.natDegree_le_of_dvd hdvd hP_ne
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg_dvd
  omega

/-- The Li–Xie higher-derivative normality criterion (family form): for `1 ≤ k` and a family `ℱ`
of meromorphic maps on an open planar set `D` whose zeros in `D` all have multiplicity at least `k`,
`ℱ` is normal on `D` if and only if `{f^(k) / (1 + |f|^(k + 1)) : f ∈ ℱ}` is locally uniformly
bounded on `D`. -/
theorem isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} (hD : IsOpen D)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hzeros : ∀ f ∈ ℱ, ∀ z ∈ D, f z = ((0 : ℂ) : OnePoint ℂ) →
      (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) z) :
    IsNormalMeromorphicOn ℱ D ↔ IsLocallyBoundedHigherQuotOn k ℱ D :=
  ⟨isLocallyBoundedHigherQuotOn_of_isNormalMeromorphicOn hk hD hℱ,
    isNormalMeromorphicOn_of_isLocallyBoundedHigherQuotOn hk hD hℱ hzeros⟩

/-- Sequential form of the Li–Xie higher-derivative normality criterion (`1 ≤ k`). -/
theorem isNormalMeromorphicSeqOn_iff_isLocallyBoundedHigherQuotOn {k : ℕ} (hk : 1 ≤ k)
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hzeros : ∀ n, ∀ z ∈ D, F n z = ((0 : ℂ) : OnePoint ℂ) →
      (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (F n w)) z) :
    IsNormalMeromorphicSeqOn F D ↔ IsLocallyBoundedHigherQuotOn k (Set.range F) D := by
  rw [isNormalMeromorphicSeqOn_iff_setOn hF]
  exact isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn hk hD
    (by rintro _ ⟨n, rfl⟩; exact hF n)
    (by rintro _ ⟨n, rfl⟩ z hz h0; exact hzeros n z hz h0)

end LiXieTheorem

/-! ### Section 2: Concrete intended-domain joint non-vacuity witness -/

section IntendedDomainWitness

/-- Zero node `a_n = 1 / (n + 2)` in `ball (0 : ℂ) 3` for the intended-domain meromorphic witness
sequence. -/
noncomputable def liXieWitnessNode (n : ℕ) : ℂ := ((n : ℂ) + 2)⁻¹

theorem liXieWitnessNode_def (n : ℕ) : liXieWitnessNode n = ((n : ℂ) + 2)⁻¹ := by rfl

/-- Concrete meromorphic witness sequence `z ↦ ((z - a_n) / (z - 2)) ^ k` into `OnePoint ℂ`, taking
the pole value `∞` at `z = 2` and a multiplicity-`k` zero at `z = a_n = 1 / (n + 2)`. -/
noncomputable def liXieWitnessSeq (k n : ℕ) (z : ℂ) : OnePoint ℂ :=
  @ite (OnePoint ℂ) (z = 2) (Classical.propDecidable (z = 2)) ∞
    ((((z - liXieWitnessNode n) / (z - 2)) ^ k : ℂ) : OnePoint ℂ)

/-- Chordal limit `z ↦ (z / (z - 2)) ^ k` into `OnePoint ℂ` of `liXieWitnessSeq k`. -/
noncomputable def liXieWitnessLimit (k : ℕ) (z : ℂ) : OnePoint ℂ :=
  @ite (OnePoint ℂ) (z = 2) (Classical.propDecidable (z = 2)) ∞
    (((z / (z - 2)) ^ k : ℂ) : OnePoint ℂ)

/-- Infinite meromorphic witness family `{liXieWitnessSeq k n : n ∈ ℕ}` on `ball (0 : ℂ) 3`. -/
noncomputable def liXieWitnessFamily (k : ℕ) : Set (ℂ → OnePoint ℂ) :=
  Set.range (liXieWitnessSeq k)

theorem liXieWitnessFamily_def (k : ℕ) :
    liXieWitnessFamily k = Set.range (liXieWitnessSeq k) := by rfl

@[simp, grind =]
theorem mem_liXieWitnessFamily_iff {k : ℕ} {f : ℂ → OnePoint ℂ} :
    f ∈ liXieWitnessFamily k ↔ ∃ n : ℕ, liXieWitnessSeq k n = f := by rfl

@[simp, grind =]
theorem liXieWitnessSeq_pole (k n : ℕ) : liXieWitnessSeq k n 2 = ∞ := by
  simp [liXieWitnessSeq]

theorem liXieWitnessSeq_of_ne_two (k n : ℕ) {z : ℂ} (hz : z ≠ 2) :
    liXieWitnessSeq k n z = ((((z - liXieWitnessNode n) / (z - 2)) ^ k : ℂ) : OnePoint ℂ) := by
  simp [liXieWitnessSeq, hz]

private lemma liXieWitnessNode_norm_le_half (n : ℕ) : ‖liXieWitnessNode n‖ ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcast : liXieWitnessNode n = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
    rw [liXieWitnessNode_def]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), one_div]
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma liXieWitnessNode_mem_ball (n : ℕ) : liXieWitnessNode n ∈ ball (0 : ℂ) 3 := by
  rw [mem_ball_zero_iff]
  exact (liXieWitnessNode_norm_le_half n).trans_lt (by norm_num)

private lemma liXieWitnessNode_ne_two (n : ℕ) : liXieWitnessNode n ≠ 2 := by
  intro h
  have hn := liXieWitnessNode_norm_le_half n
  rw [h, Complex.norm_ofNat] at hn
  linarith

private lemma liXieWitnessNode_injective : Injective liXieWitnessNode := fun m n hmn ↦ by
  rw [liXieWitnessNode_def, liXieWitnessNode_def, inv_inj] at hmn
  have h1 : (m : ℂ) = (n : ℂ) := add_right_cancel hmn
  exact Nat.cast_injective h1

private lemma recipSphere_liXieWitnessSeq_of_ne_node {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {z : ℂ}
    (hz : z ≠ liXieWitnessNode n) :
    recipSphere (liXieWitnessSeq k n z) =
      ((((z - 2) / (z - liXieWitnessNode n)) ^ k : ℂ) : OnePoint ℂ) := by
  by_cases hz2 : z = 2
  · subst hz2
    rw [liXieWitnessSeq_pole, recipSphere_infty, sub_self, zero_div,
      zero_pow (Nat.ne_zero_of_lt hk)]
  · rw [liXieWitnessSeq_of_ne_two k n hz2]
    have hnum : z - liXieWitnessNode n ≠ 0 := sub_ne_zero.mpr hz
    have hden : z - 2 ≠ 0 := sub_ne_zero.mpr hz2
    have hq_ne : ((z - liXieWitnessNode n) / (z - 2)) ^ k ≠ 0 :=
      pow_ne_zero k (div_ne_zero hnum hden)
    rw [recipSphere_coe_of_ne_zero hq_ne, ← inv_pow, inv_div]

private lemma recipSphere_liXieWitnessLimit_of_ne_zero {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    recipSphere (liXieWitnessLimit k z) = ((((z - 2) / z) ^ k : ℂ) : OnePoint ℂ) := by
  by_cases hz2 : z = 2
  · subst hz2
    have hinf : liXieWitnessLimit k 2 = ∞ := by simp [liXieWitnessLimit]
    rw [hinf, recipSphere_infty, sub_self, zero_div, zero_pow (Nat.ne_zero_of_lt hk)]
  · have hval : liXieWitnessLimit k z = (((z / (z - 2)) ^ k : ℂ) : OnePoint ℂ) := by
      simp [liXieWitnessLimit, hz2]
    have hq_ne : (z / (z - 2)) ^ k ≠ 0 := pow_ne_zero k (div_ne_zero hz (sub_ne_zero.mpr hz2))
    rw [hval, recipSphere_coe_of_ne_zero hq_ne, ← inv_pow, inv_div]

/-- Global meromorphy of `liXieWitnessSeq k n` (`1 ≤ k`) on `ℂ`. -/
theorem mdifferentiable_liXieWitnessSeq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (liXieWitnessSeq k n) := fun z ↦ by
  by_cases hz2 : z = 2
  · have hza : z ≠ liXieWitnessNode n := hz2 ▸ (liXieWitnessNode_ne_two n).symm
    have hrat_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ ((w - 2) / (w - liXieWitnessNode n)) ^ k) z :=
      (((differentiableAt_id.sub_const 2).div
        (differentiableAt_id.sub_const (liXieWitnessNode n)) (sub_ne_zero.mpr hza)).pow k)
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ ((((w - 2) / (w - liXieWitnessNode n)) ^ k : ℂ) : OnePoint ℂ)) z :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr
        (mdifferentiableAt_iff_differentiableAt.mpr hrat_diff)
    have hrec_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ recipSphere (liXieWitnessSeq k n w)) z :=
      hcoe_md.congr_of_eventuallyEq <| by
        filter_upwards [isOpen_ne.mem_nhds hza] with w hw
        exact recipSphere_liXieWitnessSeq_of_ne_node hk n hw
    exact ((mdifferentiable_recipSphere _).comp z hrec_md).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (recipSphere_recipSphere (liXieWitnessSeq k n w)).symm)
  · have hrat_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ ((w - liXieWitnessNode n) / (w - 2)) ^ k) z :=
      (((differentiableAt_id.sub_const (liXieWitnessNode n)).div
        (differentiableAt_id.sub_const 2) (sub_ne_zero.mpr hz2)).pow k)
    have hcoe_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ ((((w - liXieWitnessNode n) / (w - 2)) ^ k : ℂ) : OnePoint ℂ)) z :=
      OnePoint.mdifferentiableAt_coe_comp_iff.mpr
        (mdifferentiableAt_iff_differentiableAt.mpr hrat_diff)
    exact hcoe_md.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_ne.mem_nhds hz2] with w hw
      exact liXieWitnessSeq_of_ne_two k n hw

private lemma liXieWitnessSeq_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) :
    liXieWitnessSeq k n z = ((0 : ℂ) : OnePoint ℂ) ↔ z = liXieWitnessNode n := by
  by_cases hz2 : z = 2
  · subst hz2
    simp [liXieWitnessSeq_pole, (liXieWitnessNode_ne_two n).symm]
  · rw [liXieWitnessSeq_of_ne_two k n hz2, OnePoint.coe_eq_coe, pow_eq_zero_iff
      (Nat.ne_zero_of_lt hk), div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hz2, Or.inl⟩

private lemma analyticOrderAt_liXieWitnessSeq (k n : ℕ) :
    analyticOrderAt (fun w ↦ OnePoint.affineChart (liXieWitnessSeq k n w))
      (liXieWitnessNode n) = (k : ℕ∞) := by
  let a := liXieWitnessNode n
  let P : ℂ[X] := (Polynomial.X - Polynomial.C a) ^ k
  have hP_ne : P ≠ 0 := pow_ne_zero k (Polynomial.X_sub_C_ne_zero a)
  have hP_ord : analyticOrderAt (fun w : ℂ ↦ P.eval w) a = (k : ℕ∞) := by
    rw [Polynomial.analyticOrderAt_eval hP_ne a]
    simp [P, Polynomial.rootMultiplicity_X_sub_C_pow]
  let q : ℂ → ℂ := fun w ↦ ((w - 2) ^ k)⁻¹
  have ha2 : a - 2 ≠ 0 := sub_ne_zero.mpr (liXieWitnessNode_ne_two n)
  have hq_an : AnalyticAt ℂ q a :=
    (((analyticAt_id.sub (analyticAt_const (v := (2 : ℂ)))).pow k).inv (pow_ne_zero k ha2))
  have hq_ne0 : q a ≠ 0 := inv_ne_zero (pow_ne_zero k ha2)
  have hq_ord : analyticOrderAt q a = 0 := hq_an.analyticOrderAt_eq_zero.mpr hq_ne0
  have hP_an : AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) a := P.differentiable.analyticAt a
  have hev : (fun w ↦ OnePoint.affineChart (liXieWitnessSeq k n w)) =ᶠ[𝓝 a]
      (q * fun w ↦ P.eval w) := by
    filter_upwards [isOpen_ne.mem_nhds (liXieWitnessNode_ne_two n)] with w hw
    rw [liXieWitnessSeq_of_ne_two k n hw, OnePoint.affineChart_coe]
    change ((w - a) / (w - 2)) ^ k = ((w - 2) ^ k)⁻¹ * P.eval w
    rw [div_pow]
    simp only [P, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      div_eq_mul_inv, mul_comm]
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hq_an hP_an, hq_ord, hP_ord, zero_add]

private lemma tendsto_norm_liXieWitnessNode :
    Tendsto (fun n ↦ ‖liXieWitnessNode n‖) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine hreal.congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcast : liXieWitnessNode n = ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
    rw [liXieWitnessNode_def]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]

private lemma tendstoLocallyUniformlyOn_pow_of_continuousOn {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hconv : TendstoLocallyUniformlyOn F g atTop U) (hg : ContinuousOn g U)
    (k : ℕ) : TendstoLocallyUniformlyOn (fun n z ↦ F n z ^ k) (fun z ↦ g z ^ k) atTop U := by
  induction k with
  | zero =>
    exact Metric.tendstoLocallyUniformlyOn_iff.mpr fun _ hε _ _ ↦
      ⟨U, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩
  | succ m ihm =>
    exact ((ihm.mul₀ hconv (hg.pow m) hg).congr fun _ _ _ ↦ (pow_succ _ _).symm).congr_right
      fun _ _ ↦ (pow_succ _ _).symm

private lemma tendstoChordallyOn_liXieWitnessSeq {k : ℕ} (hk : 1 ≤ k) :
    TendstoChordallyOn (liXieWitnessSeq k) (liXieWitnessLimit k) atTop univ := by
  have hcompl2 : TendstoChordallyOn (liXieWitnessSeq k) (liXieWitnessLimit k) atTop {2}ᶜ := by
    have hloc_base : TendstoLocallyUniformlyOn
        (fun n z ↦ (z - liXieWitnessNode n) / (z - 2))
        (fun z ↦ z / (z - 2)) atTop ({2}ᶜ : Set ℂ) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton]
      intro K hK_sub hK
      by_cases hKne : K.Nonempty
      · obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne
          ((continuous_id.sub continuous_const).norm.continuousOn)
        let δ : ℝ := ‖z_min - 2‖
        have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hK_sub hz_min))
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [tendsto_norm_liXieWitnessNode.eventually
          (gt_mem_nhds (mul_pos hε hδ_pos))] with n hn z hzK
        have hz_ge : δ ≤ ‖z - 2‖ := hmin hzK
        have hdiff : z / (z - 2) - (z - liXieWitnessNode n) / (z - 2) =
            liXieWitnessNode n / (z - 2) := by
          have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr (hK_sub hzK)
          field_simp [hz2]; ring
        rw [dist_eq_norm, hdiff, norm_div]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hz_ge).trans_lt
          ((div_lt_iff₀ hδ_pos).mpr hn)
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact tendstoUniformlyOn_empty
    have hcont_lim : ContinuousOn (fun z : ℂ ↦ z / (z - 2)) {2}ᶜ :=
      continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        fun _ hz ↦ sub_ne_zero.mpr hz
    have hpow_loc := tendstoLocallyUniformlyOn_pow_of_continuousOn hloc_base hcont_lim k
    exact (hpow_loc.tendstoChordallyOn_coe.congr
      (Eventually.of_forall fun n z hz ↦ (liXieWitnessSeq_of_ne_two k n hz).symm)).congr_right
      fun z hz ↦ by simp [liXieWitnessLimit, show z ≠ 2 from hz]
  have hcompl0 : TendstoChordallyOn (liXieWitnessSeq k) (liXieWitnessLimit k) atTop {(0 : ℂ)}ᶜ := by
    rw [← tendstoChordallyOn_recipSphere_iff]
    have hloc_rec : TendstoLocallyUniformlyOn
        (fun n z ↦ (z - 2) / (z - liXieWitnessNode n))
        (fun z ↦ (z - 2) / z) atTop ({(0 : ℂ)}ᶜ : Set ℂ) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton]
      intro K hK_sub hK
      by_cases hKne : K.Nonempty
      · obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
        obtain ⟨z_max, hz_max, hmax⟩ := hK.exists_isMaxOn hKne
          ((continuous_id.sub continuous_const).norm.continuousOn)
        let δ : ℝ := ‖z_min‖
        have hδ_pos : 0 < δ := norm_pos_iff.mpr (hK_sub hz_min)
        let M : ℝ := max ‖z_max - 2‖ 1
        have hM_pos : 0 < M := by positivity
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        let η : ℝ := min (δ / 2) (ε * (δ ^ 2 / 2) / M)
        have hη_pos : 0 < η := by positivity
        filter_upwards [tendsto_norm_liXieWitnessNode.eventually (gt_mem_nhds hη_pos)]
          with n hn z hzK
        have hz_ge : δ ≤ ‖z‖ := hmin hzK
        have han_lt : ‖liXieWitnessNode n‖ < δ / 2 := hn.trans_le (min_le_left _ _)
        have hza_ge : δ / 2 ≤ ‖z - liXieWitnessNode n‖ := by
          have htri := norm_sub_norm_le z (liXieWitnessNode n)
          linarith
        have hza_ne : z - liXieWitnessNode n ≠ 0 := norm_pos_iff.mp (by linarith)
        have hz_ne : z ≠ 0 := hK_sub hzK
        have hdiff : (z - 2) / z - (z - 2) / (z - liXieWitnessNode n) =
            -(z - 2) * liXieWitnessNode n / (z * (z - liXieWitnessNode n)) := by
          field_simp [hz_ne, hza_ne]; ring
        have hnum_le : ‖z - 2‖ ≤ M := (hmax hzK).trans (le_max_left _ _)
        have hden_ge : δ ^ 2 / 2 ≤ ‖z * (z - liXieWitnessNode n)‖ := by
          rw [norm_mul]
          nlinarith
        rw [dist_eq_norm, hdiff, norm_div, norm_mul, norm_neg]
        have hfrac1 : ‖z - 2‖ * ‖liXieWitnessNode n‖ / ‖z * (z - liXieWitnessNode n)‖ ≤
            M * ‖liXieWitnessNode n‖ / (δ ^ 2 / 2) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hnum_le (norm_nonneg _)) (by positivity) hden_ge
        have han_lt2 : ‖liXieWitnessNode n‖ < ε * (δ ^ 2 / 2) / M := hn.trans_le (min_le_right _ _)
        have hfrac2 : M * ‖liXieWitnessNode n‖ / (δ ^ 2 / 2) < ε := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 / 2)]
          have hmul := mul_lt_mul_of_pos_left han_lt2 hM_pos
          rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
        exact hfrac1.trans_lt hfrac2
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact tendstoUniformlyOn_empty
    have hcont_lim0 : ContinuousOn (fun z : ℂ ↦ (z - 2) / z) {(0 : ℂ)}ᶜ :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id fun _ hz ↦ hz
    have hpow_rec := tendstoLocallyUniformlyOn_pow_of_continuousOn hloc_rec hcont_lim0 k
    have hcoe_rec := (hpow_rec.tendstoChordallyOn_coe).congr_right fun z hz ↦
      (recipSphere_liXieWitnessLimit_of_ne_zero hk hz).symm
    rw [tendstoChordallyOn_iff, Metric.tendstoLocallyUniformlyOn_iff]
    rw [tendstoChordallyOn_iff, Metric.tendstoLocallyUniformlyOn_iff] at hcoe_rec
    intro ε hε z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := hz₀
    obtain ⟨t, ht, hev_t⟩ := hcoe_rec ε hε z₀ hz₀
    let r₀ : ℝ := ‖z₀‖ / 2
    have hr₀ : 0 < r₀ := half_pos (norm_pos_iff.mpr hz₀_ne)
    refine ⟨t ∩ ball z₀ r₀, inter_mem ht (nhdsWithin_le_nhds (isOpen_ball.mem_nhds
      (mem_ball_self hr₀))), ?_⟩
    filter_upwards [hev_t, tendsto_norm_liXieWitnessNode.eventually (gt_mem_nhds hr₀)]
      with n hn_t hn_node z ⟨hz_t, hz_ball⟩
    have hz_ne_node : z ≠ liXieWitnessNode n := by
      intro heq
      have hzb : ‖z - z₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hz_ball
      have htri := norm_sub_norm_le z₀ z
      rw [norm_sub_rev, heq] at htri
      rw [heq] at hzb
      dsimp [r₀] at hzb hn_node
      linarith
    simpa only [recipSphere_liXieWitnessSeq_of_ne_node hk n hz_ne_node] using hn_t z hz_t
  have hcov : ({2}ᶜ : Set ℂ) ∪ {(0 : ℂ)}ᶜ = univ := by
    ext z
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hz : z = 2
    · right; rw [hz]; norm_num
    · left; exact hz
  rw [← hcov]
  exact hcompl2.union isOpen_compl_singleton isOpen_compl_singleton hcompl0

/-- Joint intended-domain non-vacuity for the Li–Xie theorem (`1 ≤ k`): on `ball (0 : ℂ) 3`, the
family `liXieWitnessFamily k` is infinite, consists of nonconstant meromorphic functions each
having both an interior pole at `2 ∈ ball (0 : ℂ) 3` and an interior zero of exact multiplicity `k`
at `liXieWitnessNode n ∈ ball (0 : ℂ) 3`, has all zeros in `ball (0 : ℂ) 3` of multiplicity `≥ k`,
is normal on `ball (0 : ℂ) 3`, and has locally uniformly bounded `k`-th higher-derivative quotient
on `ball (0 : ℂ) 3`. -/
theorem liXieWitnessFamily_joint_nonvacuity {k : ℕ} (hk : 1 ≤ k) :
    (liXieWitnessFamily k).Infinite ∧
      (∀ f ∈ liXieWitnessFamily k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball (0 : ℂ) 3)) ∧
      (∀ f ∈ liXieWitnessFamily k, (2 : ℂ) ∈ ball (0 : ℂ) 3 ∧ f 2 = ∞ ∧
        ∃ a ∈ ball (0 : ℂ) 3, f a = ((0 : ℂ) : OnePoint ℂ) ∧
          analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) a = (k : ℕ∞)) ∧
      (∀ f ∈ liXieWitnessFamily k, ∀ z ∈ ball (0 : ℂ) 3, f z = ((0 : ℂ) : OnePoint ℂ) →
        (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) z) ∧
      IsNormalMeromorphicOn (liXieWitnessFamily k) (ball (0 : ℂ) 3) ∧
      IsLocallyBoundedHigherQuotOn k (liXieWitnessFamily k) (ball (0 : ℂ) 3) := by
  have hinj : Injective (liXieWitnessSeq k) := fun m n hmn ↦ by
    have h0 : liXieWitnessSeq k m (liXieWitnessNode m) = ((0 : ℂ) : OnePoint ℂ) :=
      (liXieWitnessSeq_eq_zero_iff hk m _).mpr rfl
    rw [hmn] at h0
    exact liXieWitnessNode_injective ((liXieWitnessSeq_eq_zero_iff hk n _).mp h0)
  have hinf_fam : (liXieWitnessFamily k).Infinite := Set.infinite_range_of_injective hinj
  have hmd_fam : ∀ f ∈ liXieWitnessFamily k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball (0 : ℂ) 3) := by
    rintro _ ⟨n, rfl⟩
    exact fun z _ ↦ (mdifferentiable_liXieWitnessSeq hk n z).mdifferentiableWithinAt
  have hpole_in : (2 : ℂ) ∈ ball (0 : ℂ) 3 := by rw [mem_ball_zero_iff]; norm_num
  have hzeros_fam : ∀ f ∈ liXieWitnessFamily k, ∀ z ∈ ball (0 : ℂ) 3,
      f z = ((0 : ℂ) : OnePoint ℂ) →
        (k : ℕ∞) ≤ analyticOrderAt (fun w ↦ OnePoint.affineChart (f w)) z := by
    rintro _ ⟨n, rfl⟩ z _ hz0
    rw [(liXieWitnessSeq_eq_zero_iff hk n z).mp hz0, analyticOrderAt_liXieWitnessSeq k n]
  have hseq_norm : IsNormalMeromorphicSeqOn (liXieWitnessSeq k) (ball (0 : ℂ) 3) :=
    isNormalMeromorphicSeqOn_of_tendstoChordallyOn isOpen_ball
      (Eventually.of_forall fun n z _ ↦
        (mdifferentiable_liXieWitnessSeq hk n z).mdifferentiableWithinAt)
      fun ψ hψ ↦ ⟨id, liXieWitnessLimit k, strictMono_id,
        ((tendstoChordallyOn_liXieWitnessSeq hk).mono (subset_univ _)).comp_tendsto_index
          hψ.tendsto_atTop⟩
  have hfam_norm : IsNormalMeromorphicOn (liXieWitnessFamily k) (ball (0 : ℂ) 3) :=
    (isNormalMeromorphicSeqOn_iff_setOn fun n z _ ↦
      (mdifferentiable_liXieWitnessSeq hk n z).mdifferentiableWithinAt).mp hseq_norm
  have hfam_bdd : IsLocallyBoundedHigherQuotOn k (liXieWitnessFamily k) (ball (0 : ℂ) 3) :=
    (isNormalMeromorphicOn_iff_isLocallyBoundedHigherQuotOn hk isOpen_ball hmd_fam hzeros_fam).mp
      hfam_norm
  refine ⟨hinf_fam, hmd_fam, ?_, hzeros_fam, hfam_norm, hfam_bdd⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨hpole_in, liXieWitnessSeq_pole k n, liXieWitnessNode n, liXieWitnessNode_mem_ball n,
    (liXieWitnessSeq_eq_zero_iff hk n _).mpr rfl, analyticOrderAt_liXieWitnessSeq k n⟩

end IntendedDomainWitness

end Papers.arxiv_1111_0841

end
