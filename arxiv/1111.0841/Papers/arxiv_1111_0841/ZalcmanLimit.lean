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

public import PaperLib.Analysis.Complex.MeromorphicNormal.Zalcman
public import Papers.arxiv_1111_0841.PoleEscape

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Royden's Criterion, Zalcman's Lemma, and Polynomial Zalcman Limits (`arXiv:1111.0841`)

This module formalizes Section 1 of Shahar Nevo and Xuecheng Pang, *A Non explicit counterexample
to a problem of quasi-normality* (`arXiv:1111.0841v1`, 2011-11-03), establishing Royden's
first-derivative normality criterion, Zalcman's rescaling lemma, and the proof that every Zalcman
rescaling limit under a locally uniform higher-derivative quotient bound is a polynomial of degree
at most `k - 1` (so the collection of Zalcman blow-up limits is quasi-normal of order at most
`k - 1`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1111_0841.isNormalMeromorphicOn_of_royden_bound`,
  `Papers.arxiv_1111_0841.isNormalMeromorphicOn_of_pos_increasing_deriv_bound`: Royden's
  first-derivative normality criterion in monotone and positive-increasing forms.
* `Papers.arxiv_1111_0841.not_isNormalMeromorphicAt_iff_zalcman_limit`: Zalcman's rescaling
  characterization of non-normality at a point `z₀ ∈ D`.
* `Papers.arxiv_1111_0841.zalcmanPoleSet`, `Papers.arxiv_1111_0841.zalcmanLimitFamily`: pole
  locus `P_g` of a blow-up limit `g` and collection of all Zalcman rescaling limits of `ℱ` on `D`.
* `Papers.arxiv_1111_0841.tendstoLocallyUniformlyOn_rescaled_compl_zalcmanPoleSet`,
  `Papers.arxiv_1111_0841.tendstoLocallyUniformlyOn_pow_mul_iteratedDeriv_rescaled`,
  `Papers.arxiv_1111_0841.iteratedDeriv_eq_zero_compl_zalcmanPoleSet_of_higherQuot_le`,
  `Papers.arxiv_1111_0841.zalcmanPoleSet_eq_empty_and_mem_boundedDegreePoly`: Euclidean
  convergence off `P_g`, rescaled `k`-th derivative convergence, vanishing of `g^(k)` off `P_g`,
  absence of poles, and polynomial structure of `g`.
* `Papers.arxiv_1111_0841.zalcman_limit_mem_boundedDegreePoly_of_ball_bound`,
  `Papers.arxiv_1111_0841.zalcmanLimitFamily_subset_boundedDegreePolySphereFamily`,
  `Papers.arxiv_1111_0841.isQuasiNormalOfOrderAtMostOn_zalcmanLimitFamily`,
  `Papers.arxiv_1111_0841.isQuasiNormalMeromorphicOn_zalcmanLimitFamily`: polynomial degree bound
  `≤ k - 1` for Zalcman limits and quasi-normality of the Zalcman limit family.

## Source correspondence

In `main.tex` (`arXiv:1111.0841v1`): Theorem 1 (eq. `(1)`, lines 206–215), Lemma 1 (Zalcman's
Lemma, eq. `(3)`, lines 265–274), and the Zalcman blow-up limit polynomial argument (eqs.
`(4)`–`(5)`, lines 276–300).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Function Metric OnePoint Polynomial Set Topology
open scoped Manifold Nat

/-! ### Section 1: Royden's normality criterion and Zalcman's rescaling lemma -/

section RoydenAndZalcman

/-- Royden's normality criterion on an open planar domain `D`: if `ℱ` consists of meromorphic maps
`ℂ → OnePoint ℂ` on `D` and on every compact `K ⊆ D` there is a function `h : ℝ → ℝ` monotone on
`[0, ∞)` bounding `‖f'(z)‖ ≤ h ‖f(z)‖` at regular points `f z ≠ ∞` in `K`, then `ℱ` is normal on
`D`. -/
theorem isNormalMeromorphicOn_of_royden_bound {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbound : ∀ K ⊆ D, IsCompact K → ∃ h : ℝ → ℝ, MonotoneOn h (Ici 0) ∧
      ∀ f ∈ ℱ, ∀ z ∈ K, f z ≠ ∞ →
        ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ ≤ h ‖OnePoint.affineChart (f z)‖) :
    IsNormalMeromorphicOn ℱ D :=
  Complex.isNormalMeromorphicOn_of_royden hD hℱ hbound

/-- Royden's normality criterion with positive increasing majorants `h_K` on `[0, ∞)`. -/
theorem isNormalMeromorphicOn_of_pos_increasing_deriv_bound {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbound : ∀ K ⊆ D, IsCompact K → ∃ h : ℝ → ℝ, (∀ x ≥ 0, 0 < h x) ∧ MonotoneOn h (Ici 0) ∧
      ∀ f ∈ ℱ, ∀ z ∈ K, f z ≠ ∞ →
        ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ ≤ h ‖OnePoint.affineChart (f z)‖) :
    IsNormalMeromorphicOn ℱ D :=
  isNormalMeromorphicOn_of_royden_bound hD hℱ fun K hKD hK ↦ by
    obtain ⟨h, -, hmono, hbd⟩ := hbound K hKD hK
    exact ⟨h, hmono, hbd⟩

/-- Zalcman's rescaling lemma at a point `z₀ ∈ D`: a meromorphic family `ℱ` on an open planar set
`D` fails to be normal at `z₀` if and only if there exist `f_n ∈ ℱ`, `z_n ∈ D` with `z_n → z₀`,
scales `ρ_n > 0` with `ρ_n → 0`, and a nonconstant meromorphic map `g : ℂ → OnePoint ℂ` such that
`f_n(z_n + ρ_n ζ) → g(ζ)` chordally locally uniformly on `ℂ`. -/
theorem not_isNormalMeromorphicAt_iff_zalcman_limit {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    ¬ IsNormalMeromorphicAt ℱ D z₀ ↔
      ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
        (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
        (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ :=
  Complex.not_isNormalMeromorphicAt_iff_zalcman hD hz₀ hℱ

end RoydenAndZalcman

/-! ### Section 2: Pole locus, Zalcman limit family, and rescaled higher-derivative limits -/

section ZalcmanPolynomialLimits

/-- The pole locus `P_g = {ζ ∈ ℂ | g ζ = ∞}` of a map `g : ℂ → OnePoint ℂ`. -/
def zalcmanPoleSet (g : ℂ → OnePoint ℂ) : Set ℂ := {ζ : ℂ | g ζ = ∞}

theorem zalcmanPoleSet_def (g : ℂ → OnePoint ℂ) : zalcmanPoleSet g = {ζ : ℂ | g ζ = ∞} := by rfl

@[simp, grind =]
theorem mem_zalcmanPoleSet_iff {g : ℂ → OnePoint ℂ} {ζ : ℂ} :
    ζ ∈ zalcmanPoleSet g ↔ g ζ = ∞ := by rfl

/-- Closedness of `zalcmanPoleSet g` for any continuous map `g : ℂ → OnePoint ℂ`. -/
theorem isClosed_zalcmanPoleSet {g : ℂ → OnePoint ℂ} (hg : Continuous g) :
    IsClosed (zalcmanPoleSet g) :=
  isClosed_singleton.preimage hg

/-- Openness of `(zalcmanPoleSet g)ᶜ = {ζ ∈ ℂ | g ζ ≠ ∞}` for meromorphic `g : ℂ → OnePoint ℂ`. -/
theorem isOpen_compl_zalcmanPoleSet {g : ℂ → OnePoint ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    IsOpen (zalcmanPoleSet g)ᶜ :=
  (isClosed_zalcmanPoleSet hg.continuous).isOpen_compl

/-- The family of all nonconstant global meromorphic Zalcman blow-up limits `g : ℂ → OnePoint ℂ`
arising from sequences `f_n ∈ ℱ`, points `z_n ∈ D` converging to some `z₀ ∈ D`, and positive scales
`ρ_n → 0`. -/
def zalcmanLimitFamily (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) : Set (ℂ → OnePoint ℂ) :=
  {g | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
    ∃ z₀ ∈ D, ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ),
      (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ}

theorem zalcmanLimitFamily_def (ℱ : Set (ℂ → OnePoint ℂ)) (D : Set ℂ) :
    zalcmanLimitFamily ℱ D =
      {g | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        ∃ z₀ ∈ D, ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ),
          (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
          (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
          TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ} := by rfl

@[simp, grind =]
theorem mem_zalcmanLimitFamily_iff {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {g : ℂ → OnePoint ℂ} :
    g ∈ zalcmanLimitFamily ℱ D ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        ∃ z₀ ∈ D, ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ),
          (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
          (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
          TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ := by rfl

private lemma deriv_comp_affine_point (F : ℂ → ℂ) (z₀ c ζ : ℂ) :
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

private lemma iteratedDeriv_comp_affine_point (k : ℕ) (F : ℂ → ℂ) (z₀ c ζ : ℂ) :
    iteratedDeriv k (fun w ↦ F (z₀ + c * w)) ζ = c ^ k * iteratedDeriv k F (z₀ + c * ζ) := by
  induction k generalizing ζ with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun w ↦ F (z₀ + c * w)) =
        fun w ↦ c ^ m * iteratedDeriv m F (z₀ + c * w) from funext ih,
      deriv_const_mul_field, deriv_comp_affine_point, ← mul_assoc, ← pow_succ,
      ← congrFun iteratedDeriv_succ (z₀ + c * ζ)]

private lemma eventually_affine_mem_ball {z : ℕ → ℂ} {z₀ : ℂ} {ρ : ℕ → ℝ} {r : ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hr : 0 < r) (ζ₀ : ℂ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ζ₀ R, z n + (ρ n : ℂ) * ζ ∈ ball z₀ r := by
  let M : ℝ := ‖ζ₀‖ + max R 0 + 1
  have hM : 0 < M := by positivity
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))),
    hρ.eventually (gt_mem_nhds (div_pos (half_pos hr) hM))] with n hzn hρn ζ hζ
  rw [mem_ball, dist_eq_norm, show z n + (ρ n : ℂ) * ζ - z₀ = (z n - z₀) + (ρ n : ℂ) * ζ by ring]
  have hζ_le : ‖ζ‖ ≤ M := by
    have hd : ‖ζ - ζ₀‖ ≤ max R 0 := by
      rw [← dist_eq_norm]; exact (mem_closedBall.mp hζ).trans (le_max_left R 0)
    linarith [norm_le_norm_sub_add ζ ζ₀]
  have hprod : ‖(ρ n : ℂ) * ζ‖ < r / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
    exact (mul_le_mul_of_nonneg_left hζ_le (hρ_pos n).le).trans_lt ((lt_div_iff₀ hM).mp hρn)
  have hzn' : ‖z n - z₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hzn
  linarith [norm_add_le (z n - z₀) ((ρ n : ℂ) * ζ)]

private lemma differentiableOn_iteratedDeriv_open' (m : ℕ) {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) : DifferentiableOn ℂ (iteratedDeriv m f) V := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hV

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_open' {ι : Type*} {l : Filter ι} (m : ℕ)
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hconv : TendstoLocallyUniformlyOn F f l U) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv m (F i)) (iteratedDeriv m f) l U := by
  induction m with
  | zero => simpa using hconv
  | succ m ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (hF.mono fun _ hi ↦ differentiableOn_iteratedDeriv_open' m hU hi) hU

/-- Off the pole locus `zalcmanPoleSet g`, chordally locally uniform convergence of the rescaled
functions `f_n(z_n + ρ_n ζ)` to `g(ζ)` upgrades to Euclidean locally uniform convergence in
`OnePoint.affineChart`, and on every compact `K ⊆ (zalcmanPoleSet g)ᶜ` the rescaled functions are
eventually finite-valued. -/
theorem tendstoLocallyUniformlyOn_rescaled_compl_zalcmanPoleSet
    {f : ℕ → ℂ → OnePoint ℂ} {z : ℕ → ℂ} {ρ : ℕ → ℝ} {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hconv : TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ) :
    TendstoLocallyUniformlyOn
      (fun n ζ ↦ OnePoint.affineChart (f n (z n + (ρ n : ℂ) * ζ)))
      (fun ζ ↦ OnePoint.affineChart (g ζ)) atTop (zalcmanPoleSet g)ᶜ ∧
    ∀ K ⊆ (zalcmanPoleSet g)ᶜ, IsCompact K →
      ∀ᶠ n in atTop, ∀ ζ ∈ K, f n (z n + (ρ n : ℂ) * ζ) ≠ ∞ := by
  refine ⟨(hconv.mono (subset_univ _)).tendstoLocallyUniformlyOn_affineChart
    (hg.continuous.continuousOn.mono (subset_univ _)) fun _ hζ ↦ hζ, fun K hK_sub hK ↦ ?_⟩
  exact (hconv.mono (subset_univ _)).eventually_ne_infty_of_isCompact
    (hg.continuous.continuousOn.mono (subset_univ _)) (fun _ hζ ↦ hζ) hK_sub hK

/-- Differentiating the Euclidean locally uniform convergence `f_n(z_n + ρ_n ζ) ⇒ g(ζ)` `k` times
yields `ρ_n^k f_n^(k)(z_n + ρ_n ζ) ⇒ g^(k)(ζ)` locally uniformly on `(zalcmanPoleSet g)ᶜ`. -/
theorem tendstoLocallyUniformlyOn_pow_mul_iteratedDeriv_rescaled (k : ℕ)
    {f : ℕ → ℂ → OnePoint ℂ} {z : ℕ → ℂ} {z₀ : ℂ} {ρ : ℕ → ℝ} {r : ℝ} {g : ℂ → OnePoint ℂ}
    (hr : 0 < r) (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) (ball z₀ r))
    (hz : Tendsto z atTop (𝓝 z₀)) (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hconv : TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ) :
    TendstoLocallyUniformlyOn
      (fun n ζ ↦ (ρ n : ℂ) ^ k *
        iteratedDeriv k (fun w ↦ OnePoint.affineChart (f n w)) (z n + (ρ n : ℂ) * ζ))
      (iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w))) atTop (zalcmanPoleSet g)ᶜ := by
  have hU_open : IsOpen (zalcmanPoleSet g)ᶜ := isOpen_compl_zalcmanPoleSet hg
  obtain ⟨hconv_aff, hev_cpt⟩ := tendstoLocallyUniformlyOn_rescaled_compl_zalcmanPoleSet hg hconv
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε ζ₀ hζ₀
  obtain ⟨δ, hδ, hcb_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hζ₀)
  have hball_sub : ball ζ₀ δ ⊆ (zalcmanPoleSet g)ᶜ := ball_subset_closedBall.trans hcb_sub
  let G_aff : ℕ → ℂ → ℂ := fun n ζ ↦ OnePoint.affineChart (f n (z n + (ρ n : ℂ) * ζ))
  have hev_in_ball := eventually_affine_mem_ball hz hρ_pos hρ hr ζ₀ δ
  have hev_fin := hev_cpt (closedBall ζ₀ δ) hcb_sub (isCompact_closedBall ζ₀ δ)
  have hev_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (G_aff n) (ball ζ₀ δ) :=
    (hev_in_ball.and hev_fin).mono fun n ⟨hn_in, hn_fin⟩ ↦ by
      have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
          (fun ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) (ball ζ₀ δ) := fun ζ hζ ↦
        (((hf n _ (hn_in ζ (ball_subset_closedBall hζ))).mdifferentiableAt
          (isOpen_ball.mem_nhds (hn_in ζ (ball_subset_closedBall hζ)))).comp ζ
          (mdifferentiableAt_iff_differentiableAt.mpr
            ((differentiableAt_id.const_mul (ρ n : ℂ)).const_add (z n)))).mdifferentiableWithinAt
      exact differentiableOn_affineChart_comp isOpen_ball hmd
        fun ζ hζ ↦ hn_fin ζ (ball_subset_closedBall hζ)
  have hk_ball := tendstoLocallyUniformlyOn_iteratedDeriv_open' k isOpen_ball hev_diff
    (hconv_aff.mono hball_sub)
  have hk_congr : TendstoLocallyUniformlyOn
      (fun n ζ ↦ (ρ n : ℂ) ^ k *
        iteratedDeriv k (fun w ↦ OnePoint.affineChart (f n w)) (z n + (ρ n : ℂ) * ζ))
      (iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w))) atTop (ball ζ₀ δ) :=
    hk_ball.congr fun n ζ _ ↦ by
      simpa only [G_aff] using (iteratedDeriv_comp_affine_point k
        (fun w ↦ OnePoint.affineChart (f n w)) (z n) (ρ n : ℂ) ζ)
  obtain ⟨t, ht, hev_t⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hk_congr ε hε ζ₀
    (mem_ball_self hδ)
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨ball ζ₀ (min δ η),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (lt_min hδ hη))), ?_⟩
  filter_upwards [hev_t] with n hn ζ hζ
  exact hn ζ (hη_sub ⟨mem_ball.mpr ((mem_ball.mp hζ).trans_le (min_le_right δ η)),
    mem_ball.mpr ((mem_ball.mp hζ).trans_le (min_le_left δ η))⟩)

/-- Under the higher-derivative quotient bound `|f_n^(k)(z)| / (1 + |f_n(z)|^(k + 1)) ≤ C` on
`ball z₀ r` (`1 ≤ k`), the limit `g` satisfies `g^(k)(ζ) = 0` for all `ζ ∈ (zalcmanPoleSet g)ᶜ`. -/
theorem iteratedDeriv_eq_zero_compl_zalcmanPoleSet_of_higherQuot_le {k : ℕ} (hk : 1 ≤ k)
    {f : ℕ → ℂ → OnePoint ℂ} {z : ℕ → ℂ} {z₀ : ℂ} {ρ : ℕ → ℝ} {r C : ℝ} {g : ℂ → OnePoint ℂ}
    (hr : 0 < r) (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) (ball z₀ r))
    (hz : Tendsto z atTop (𝓝 z₀)) (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hconv : TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ)
    (hbound : ∀ n, ∀ w ∈ ball z₀ r, f n w ≠ ∞ →
      ‖iteratedDeriv k (fun u ↦ OnePoint.affineChart (f n u)) w‖ /
        (1 + ‖OnePoint.affineChart (f n w)‖ ^ (k + 1)) ≤ C)
    {ζ : ℂ} (hζ : ζ ∈ (zalcmanPoleSet g)ᶜ) :
    iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ = 0 := by
  have hk_lim := (tendstoLocallyUniformlyOn_pow_mul_iteratedDeriv_rescaled k hr hf hz hρ_pos hρ hg
    hconv).tendsto_at hζ
  obtain ⟨hconv_aff, hev_cpt⟩ := tendstoLocallyUniformlyOn_rescaled_compl_zalcmanPoleSet hg hconv
  have hpt_aff := (hconv_aff.tendsto_at hζ).norm
  let M : ℝ := ‖OnePoint.affineChart (g ζ)‖ + 1
  have hC_nonneg : 0 ≤ max C 0 := le_max_right C 0
  have hpow_lim : Tendsto (fun n ↦ ρ n ^ k * (max C 0 * (1 + M ^ (k + 1)))) atTop (𝓝 0) := by
    have hρk : Tendsto (fun n ↦ ρ n ^ k) atTop (𝓝 0) := by
      simpa only [zero_pow (Nat.ne_zero_of_lt hk)] using hρ.pow k
    simpa using hρk.mul_const (max C 0 * (1 + M ^ (k + 1)))
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hk_lim.norm hpow_lim ?_)
  filter_upwards [eventually_affine_mem_ball hz hρ_pos hρ hr ζ 0,
    hev_cpt {ζ} (singleton_subset_iff.mpr hζ) isCompact_singleton,
    hpt_aff.eventually (gt_mem_nhds (lt_add_one ‖OnePoint.affineChart (g ζ)‖))]
    with n hn_ball hn_fin hn_norm
  have hw_ball : z n + (ρ n : ℂ) * ζ ∈ ball z₀ r := hn_ball ζ (mem_closedBall_self le_rfl)
  have hw_fin : f n (z n + (ρ n : ℂ) * ζ) ≠ ∞ := hn_fin ζ rfl
  have hbd_n := (hbound n _ hw_ball hw_fin).trans (le_max_left C 0)
  have hden_pos : 0 < 1 + ‖OnePoint.affineChart (f n (z n + (ρ n : ℂ) * ζ))‖ ^ (k + 1) := by
    positivity
  have hnum_le : ‖iteratedDeriv k (fun u ↦ OnePoint.affineChart (f n u)) (z n + (ρ n : ℂ) * ζ)‖ ≤
      max C 0 * (1 + M ^ (k + 1)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hbd_n
    have hpow_le : ‖OnePoint.affineChart (f n (z n + (ρ n : ℂ) * ζ))‖ ^ (k + 1) ≤ M ^ (k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hn_norm.le (k + 1)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC_nonneg)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
  exact mul_le_mul_of_nonneg_left hnum_le (pow_nonneg (hρ_pos n).le k)

private lemma eq_zero_on_of_iteratedDeriv_eq_zero (m : ℕ) {h : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hz₀ : z₀ ∈ U) (hh : DifferentiableOn ℂ h U)
    (hjet : ∀ j < m, iteratedDeriv j h z₀ = 0) (hvan : ∀ z ∈ U, iteratedDeriv m h z = 0) :
    ∀ z ∈ U, h z = 0 := by
  induction m generalizing h with
  | zero => intro z hz; simpa using hvan z hz
  | succ m ih =>
    have hderiv_zero : ∀ z ∈ U, deriv h z = 0 :=
      ih (hh.deriv hU)
        (fun j hj ↦ by
          simpa only [iteratedDeriv_succ'] using hjet (j + 1) (Nat.succ_lt_succ hj))
        (fun z hz ↦ by simpa only [iteratedDeriv_succ'] using hvan z hz)
    intro z hz
    have hc := hU.is_const_of_deriv_eq_zero hconn hh hderiv_zero hz hz₀
    have hz₀_val : h z₀ = 0 := by simpa using hjet 0 (Nat.succ_pos m)
    exact hc.trans hz₀_val

private lemma exists_poly_natDegree_le_of_iteratedDeriv_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} (hU : IsOpen U) (hconn : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hf : DifferentiableOn ℂ f U) (hvan : ∀ z ∈ U, iteratedDeriv k f z = 0) :
    ∃ P : ℂ[X], P.natDegree ≤ k - 1 ∧ ∀ z ∈ U, f z = P.eval z := by
  let P : ℂ[X] := ∑ j ∈ Finset.range k,
    Polynomial.C (iteratedDeriv j f z₀ / (j ! : ℂ)) * (Polynomial.X - Polynomial.C z₀) ^ j
  have hP_deg : P.natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_sum_le (Finset.range k) _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hd_sub : (Polynomial.X - Polynomial.C z₀).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le z₀
    calc
      (Polynomial.C (iteratedDeriv j f z₀ / (j ! : ℂ)) *
          (Polynomial.X - Polynomial.C z₀) ^ j).natDegree
        ≤ (Polynomial.C (iteratedDeriv j f z₀ / (j ! : ℂ))).natDegree +
            ((Polynomial.X - Polynomial.C z₀) ^ j).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + j * (Polynomial.X - Polynomial.C z₀).natDegree := by
            rw [Polynomial.natDegree_C]
            exact add_le_add le_rfl Polynomial.natDegree_pow_le
      _ ≤ j * 1 := by simp only [zero_add]; exact Nat.mul_le_mul_left j hd_sub
      _ ≤ k - 1 := by omega
  have hmon_jet : ∀ (i j : ℕ), iteratedDeriv i (fun z : ℂ ↦ (z - z₀) ^ j) z₀ =
      if j = i then (i ! : ℂ) else 0 := by
    intro i
    induction i with
    | zero =>
      intro j
      rcases j with _ | j <;> simp
    | succ i ih =>
      intro j
      rcases j with _ | j
      · simp [iteratedDeriv_succ']
      · have hder : deriv (fun z : ℂ ↦ (z - z₀) ^ (j + 1)) =
            fun z ↦ ((j + 1 : ℕ) : ℂ) * (z - z₀) ^ j := by
          ext z
          exact (((hasDerivAt_id z).sub_const z₀).pow (j + 1)).deriv.trans (by simp)
        have hpow_cd : ContDiff ℂ i (fun z : ℂ ↦ (z - z₀) ^ j) :=
          (contDiff_id.sub (contDiff_const (c := z₀))).pow j
        have hcm := iteratedDeriv_const_mul (c := ((j + 1 : ℕ) : ℂ)) hpow_cd.contDiffAt (x := z₀)
        rw [iteratedDeriv_succ', hder]
        change iteratedDeriv i (fun z : ℂ ↦ ((j + 1 : ℕ) : ℂ) * (z - z₀) ^ j) z₀ = _
        rw [hcm, ih j]
        by_cases hji : j = i
        · subst hji
          simp [Nat.factorial_succ, mul_comm]
        · simp [hji]
  have hP_jet : ∀ i < k, iteratedDeriv i (fun z ↦ P.eval z) z₀ = iteratedDeriv i f z₀ := by
    intro i hi
    have hP_fun : (fun z : ℂ ↦ P.eval z) =
        fun z ↦ ∑ j ∈ Finset.range k, (iteratedDeriv j f z₀ / (j ! : ℂ)) * (z - z₀) ^ j := by
      ext z
      rw [← Polynomial.coe_evalRingHom]
      simp only [P, map_sum, map_mul, map_pow, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    have hsum_der : ∀ (s : Finset ℕ),
        iteratedDeriv i (fun z : ℂ ↦ ∑ j ∈ s,
          (iteratedDeriv j f z₀ / (j ! : ℂ)) * (z - z₀) ^ j) z₀ =
        ∑ j ∈ s, (iteratedDeriv j f z₀ / (j ! : ℂ)) *
          iteratedDeriv i (fun z : ℂ ↦ (z - z₀) ^ j) z₀ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ihs =>
        have hpow_a : ContDiff ℂ i (fun z : ℂ ↦ (z - z₀) ^ a) :=
          (contDiff_id.sub (contDiff_const (c := z₀))).pow a
        have ha_cd : ContDiff ℂ i (fun z : ℂ ↦
            (iteratedDeriv a f z₀ / (a ! : ℂ)) * (z - z₀) ^ a) := contDiff_const.mul hpow_a
        have hs_cd : ContDiff ℂ i (fun z : ℂ ↦ ∑ j ∈ s,
            (iteratedDeriv j f z₀ / (j ! : ℂ)) * (z - z₀) ^ j) :=
          ContDiff.sum fun j _ ↦
            contDiff_const.mul ((contDiff_id.sub (contDiff_const (c := z₀))).pow j)
        have hadd := iteratedDeriv_add ha_cd.contDiffAt hs_cd.contDiffAt (x := z₀)
        have hcmul := iteratedDeriv_const_mul (c := iteratedDeriv a f z₀ / (a ! : ℂ))
          hpow_a.contDiffAt (x := z₀)
        simp only [Finset.sum_cons]
        change iteratedDeriv i (((fun z : ℂ ↦ (iteratedDeriv a f z₀ / (a ! : ℂ)) * (z - z₀) ^ a) +
          fun z : ℂ ↦ ∑ j ∈ s, (iteratedDeriv j f z₀ / (j ! : ℂ)) * (z - z₀) ^ j)) z₀ = _
        rw [hadd, hcmul, ihs]
    rw [hP_fun, hsum_der]
    have hterm : ∀ j ∈ Finset.range k,
        (iteratedDeriv j f z₀ / (j ! : ℂ)) * iteratedDeriv i (fun z : ℂ ↦ (z - z₀) ^ j) z₀ =
          if j = i then iteratedDeriv i f z₀ else 0 := by
      intro j _
      rw [hmon_jet i j]
      by_cases hji : j = i
      · subst hji
        have hfac : ((j ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        simp [div_mul_cancel₀ _ hfac]
      · simp [hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range k) i]
    simp [Finset.mem_range.mpr hi]
  have hP_van : ∀ z : ℂ, iteratedDeriv k (fun w ↦ P.eval w) z = 0 := fun z ↦ by
    rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
      Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P k (by omega)]
    simp
  have hdiff : DifferentiableOn ℂ (fun z ↦ f z - P.eval z) U :=
    hf.sub P.differentiable.differentiableOn
  have hsub_zero := eq_zero_on_of_iteratedDeriv_eq_zero k hU hconn hz₀ hdiff
    (fun i hi ↦ by
      have hfU : AnalyticAt ℂ f z₀ := (hf.analyticOnNhd hU) z₀ hz₀
      have hPU : AnalyticAt ℂ (fun z ↦ P.eval z) z₀ := P.differentiable.analyticAt z₀
      have hsub := iteratedDeriv_sub (hfU.contDiffAt (n := i)) (hPU.contDiffAt (n := i)) (x := z₀)
      change iteratedDeriv i (f - fun z ↦ P.eval z) z₀ = 0
      rw [hsub, hP_jet i hi, sub_self])
    (fun z hz ↦ by
      have hfU : AnalyticAt ℂ f z := (hf.analyticOnNhd hU) z hz
      have hPU : AnalyticAt ℂ (fun w ↦ P.eval w) z := P.differentiable.analyticAt z
      have hsub := iteratedDeriv_sub (hfU.contDiffAt (n := k)) (hPU.contDiffAt (n := k)) (x := z)
      change iteratedDeriv k (f - fun w ↦ P.eval w) z = 0
      rw [hsub, hvan z hz, hP_van z, sub_zero])
  exact ⟨P, hP_deg, fun z hz ↦ sub_eq_zero.mp (hsub_zero z hz)⟩

private lemma coe_affineChart_eq_of_ne_infty {x : OnePoint ℂ} (hx : x ≠ ∞) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe _ => simp

/-- If a meromorphic map `g : ℂ → OnePoint ℂ` is not identically `∞` and its `k`-th derivative
(`1 ≤ k`) in `OnePoint.affineChart` vanishes on `(zalcmanPoleSet g)ᶜ`, then `zalcmanPoleSet g = ∅`,
`g^(k) = 0` everywhere on `ℂ`, and `g` belongs to `boundedDegreePolySphereFamily (k - 1)`. -/
theorem zalcmanPoleSet_eq_empty_and_mem_boundedDegreePoly {k : ℕ} (hk : 1 ≤ k)
    {g : ℂ → OnePoint ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hfin_ex : ∃ w : ℂ, g w ≠ ∞)
    (hvan : ∀ ζ ∈ (zalcmanPoleSet g)ᶜ,
      iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ = 0) :
    zalcmanPoleSet g = ∅ ∧
      (∀ ζ : ℂ, iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ = 0) ∧
      g ∈ boundedDegreePolySphereFamily (k - 1) := by
  have hpole_empty : zalcmanPoleSet g = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro ζ₀ hζ₀
    rw [mem_zalcmanPoleSet_iff] at hζ₀
    obtain ⟨w₀, hw₀⟩ := hfin_ex
    obtain ⟨δ₀, hδ₀, hne0_ball⟩ := Metric.mem_nhds_iff.mp
      ((hg ζ₀).continuousAt.eventually (isOpen_ne.mem_nhds (hζ₀ ▸ OnePoint.infty_ne_coe 0)))
    let h_inv : ℂ → ℂ := fun w ↦ (OnePoint.affineChart (g w))⁻¹
    have hh_diff : DifferentiableOn ℂ h_inv (ball ζ₀ δ₀) :=
      differentiableOn_inv_affineChart_comp isOpen_ball
        (fun w _ ↦ (hg w).mdifferentiableWithinAt) fun _ hw ↦ hne0_ball hw
    have hh_not_ev0 : ¬ (∀ᶠ z in 𝓝 ζ₀, h_inv z = 0) := fun hev0 ↦ hw₀ <| by
      refine eqOn_const_of_mdifferentiableOn_of_eventuallyEq isOpen_univ isPreconnected_univ
        (fun w _ ↦ (hg w).mdifferentiableWithinAt) (mem_univ ζ₀) ?_ w₀ (mem_univ w₀)
      filter_upwards [hev0, isOpen_ball.mem_nhds (mem_ball_self hδ₀)] with z hz0 hz_b
      by_contra hne_inf
      have hu_ne : OnePoint.affineChart (g z) ≠ 0 := by
        intro hu0
        exact hne0_ball hz_b (by rw [← coe_affineChart_eq_of_ne_infty hne_inf, hu0])
      exact hu_ne (inv_eq_zero.mp hz0)
    have hpunct : ∀ᶠ z in 𝓝[≠] ζ₀, h_inv z ≠ 0 :=
      (((hh_diff.analyticOnNhd isOpen_ball) ζ₀
        (mem_ball_self hδ₀)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hh_not_ev0
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpunct)
    let r : ℝ := min δ₀ δ₁ / 2
    have hr : 0 < r := half_pos (lt_min hδ₀ hδ₁)
    let c : ℂ := ζ₀ + (r : ℂ)
    have hball_sub : ball c r ⊆ (zalcmanPoleSet g)ᶜ := by
      intro z hz
      rw [mem_compl_iff, mem_zalcmanPoleSet_iff]
      have hzc : ‖z - (ζ₀ + (r : ℂ))‖ < r := by simpa [mem_ball, dist_eq_norm, c] using hz
      have hz_ne : z ≠ ζ₀ := by
        intro h_eq
        rw [h_eq, show ζ₀ - (ζ₀ + (r : ℂ)) = -(r : ℂ) by ring, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hr.le] at hzc
        exact lt_irrefl r hzc
      have hz_δ₁ : z ∈ ball ζ₀ δ₁ := by
        rw [mem_ball, dist_eq_norm, show z - ζ₀ = (z - (ζ₀ + (r : ℂ))) + (r : ℂ) by ring]
        have htri := norm_add_le (z - (ζ₀ + (r : ℂ))) (r : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at htri
        have h2r : 2 * r ≤ δ₁ := by
          dsimp [r]; linarith [min_le_right δ₀ δ₁]
        linarith
      intro hinf
      exact hδ₁_prop hz_δ₁ hz_ne (by simp [h_inv, hinf])
    have hg_ball_diff : DifferentiableOn ℂ (fun w ↦ OnePoint.affineChart (g w)) (ball c r) :=
      differentiableOn_affineChart_comp isOpen_ball
        (fun w _ ↦ (hg w).mdifferentiableWithinAt) fun w hw ↦ hball_sub hw
    obtain ⟨P, -, hP_eq⟩ := exists_poly_natDegree_le_of_iteratedDeriv_eq_zero hk isOpen_ball
      (convex_ball c r).isPreconnected (mem_ball_self hr) hg_ball_diff
      fun z hz ↦ hvan z (hball_sub hz)
    let γ : ℕ → ℂ := fun m ↦ ζ₀ + ((r / ((m : ℝ) + 2) : ℝ) : ℂ)
    have hγ_tendsto : Tendsto γ atTop (𝓝 ζ₀) := by
      have hreal : Tendsto (fun m : ℕ ↦ r / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        refine ⟨Nat.ceil (r / ε), fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        have hm1 : r / ε < (m : ℝ) + 2 :=
          lt_of_le_of_lt (Nat.le_ceil _) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm])
        linarith [(div_lt_iff₀ hε).mp hm1]
      simpa [γ] using tendsto_const_nhds.add ((continuous_ofReal.tendsto 0).comp hreal)
    have hγ_in_ball : ∀ m : ℕ, γ m ∈ ball c r := fun m ↦ by
      rw [mem_ball, dist_eq_norm]
      have ht_pos : 0 < r / ((m : ℝ) + 2) := by positivity
      have ht_lt : r / ((m : ℝ) + 2) < r :=
        div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hsub : γ m - c = (((r / ((m : ℝ) + 2) - r) : ℝ) : ℂ) := by
        dsimp [γ, c]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hγ_eq : ∀ m : ℕ, g (γ m) = ((P.eval (γ m) : ℂ) : OnePoint ℂ) := fun m ↦ by
      rw [← coe_affineChart_eq_of_ne_infty (hball_sub (hγ_in_ball m)), hP_eq (γ m) (hγ_in_ball m)]
    have hlim_inf : Tendsto (g ∘ γ) atTop (𝓝 (∞ : OnePoint ℂ)) :=
      hζ₀ ▸ (hg ζ₀).continuousAt.tendsto.comp hγ_tendsto
    have hlim_coe : Tendsto (g ∘ γ) atTop (𝓝 ((P.eval ζ₀ : ℂ) : OnePoint ℂ)) :=
      ((OnePoint.continuous_coe.tendsto (P.eval ζ₀)).comp
        (P.differentiable.continuous.tendsto ζ₀ |>.comp hγ_tendsto)).congr
        fun m ↦ (hγ_eq m).symm
    exact OnePoint.infty_ne_coe (P.eval ζ₀) (tendsto_nhds_unique hlim_inf hlim_coe)
  have hcompl_univ : (zalcmanPoleSet g)ᶜ = univ := by rw [hpole_empty, compl_empty]
  have hvan_all : ∀ ζ : ℂ, iteratedDeriv k (fun w ↦ OnePoint.affineChart (g w)) ζ = 0 := fun ζ ↦
    hvan ζ (hcompl_univ.symm ▸ mem_univ ζ)
  have hg_fin : ∀ ζ : ℂ, g ζ ≠ ∞ := fun ζ hinf ↦ by
    have hmem : ζ ∈ zalcmanPoleSet g := hinf
    rw [hpole_empty] at hmem; exact hmem
  have hg_diff : DifferentiableOn ℂ (fun w ↦ OnePoint.affineChart (g w)) univ :=
    differentiableOn_affineChart_comp isOpen_univ (fun w _ ↦ (hg w).mdifferentiableWithinAt)
      fun w _ ↦ hg_fin w
  obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_natDegree_le_of_iteratedDeriv_eq_zero hk isOpen_univ
    isPreconnected_univ (mem_univ (0 : ℂ)) hg_diff fun z _ ↦ hvan_all z
  refine ⟨hpole_empty, hvan_all, mem_boundedDegreePolySphereFamily_iff.mpr ⟨P, hP_deg, fun ζ ↦ ?_⟩⟩
  rw [← coe_affineChart_eq_of_ne_infty (hg_fin ζ), hP_eq ζ (mem_univ ζ)]

/-- Every nonconstant meromorphic Zalcman blow-up limit `g` of a sequence `f_n` satisfying
`|f_n^(k)(z)| / (1 + |f_n(z)|^(k + 1)) ≤ C` (`1 ≤ k`) on `ball z₀ r` is pole-free and belongs to
`boundedDegreePolySphereFamily (k - 1)`. -/
theorem zalcman_limit_mem_boundedDegreePoly_of_ball_bound {k : ℕ} (hk : 1 ≤ k)
    {f : ℕ → ℂ → OnePoint ℂ} {z : ℕ → ℂ} {z₀ : ℂ} {ρ : ℕ → ℝ} {r C : ℝ} {g : ℂ → OnePoint ℂ}
    (hr : 0 < r) (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) (ball z₀ r))
    (hz : Tendsto z atTop (𝓝 z₀)) (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hnc : ∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂)
    (hconv : TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ)
    (hbound : ∀ n, ∀ w ∈ ball z₀ r, f n w ≠ ∞ →
      ‖iteratedDeriv k (fun u ↦ OnePoint.affineChart (f n u)) w‖ /
        (1 + ‖OnePoint.affineChart (f n w)‖ ^ (k + 1)) ≤ C) :
    zalcmanPoleSet g = ∅ ∧ g ∈ boundedDegreePolySphereFamily (k - 1) := by
  have hfin_ex : ∃ w : ℂ, g w ≠ ∞ := by
    obtain ⟨ζ₁, ζ₂, hne⟩ := hnc
    by_cases h1 : g ζ₁ = ∞
    · exact ⟨ζ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨ζ₁, h1⟩
  obtain ⟨hpole, -, hmem⟩ := zalcmanPoleSet_eq_empty_and_mem_boundedDegreePoly hk hg hfin_ex
    fun ζ hζ ↦ iteratedDeriv_eq_zero_compl_zalcmanPoleSet_of_higherQuot_le hk hr hf hz hρ_pos hρ
      hg hconv hbound hζ
  exact ⟨hpole, hmem⟩

/-- If `IsLocallyBoundedHigherQuotOn k ℱ D` (`1 ≤ k`) holds for a meromorphic family `ℱ` on an open
planar set `D`, then every Zalcman blow-up limit `g ∈ zalcmanLimitFamily ℱ D` is a polynomial of
degree at most `k - 1`. -/
theorem zalcmanLimitFamily_subset_boundedDegreePolySphereFamily {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} (hD : IsOpen D)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbdd : IsLocallyBoundedHigherQuotOn k ℱ D) :
    zalcmanLimitFamily ℱ D ⊆ boundedDegreePolySphereFamily (k - 1) := by
  intro g hg_mem
  obtain ⟨hg, hnc, z₀, hz₀, f, z, ρ, hf, -, hz, hρ_pos, hρ, hconv⟩ :=
    mem_zalcmanLimitFamily_iff.mp hg_mem
  obtain ⟨r, hr, hcb_D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hz₀)
  obtain ⟨C, hC⟩ := isLocallyBoundedHigherQuotOn_iff.mp hbdd (closedBall z₀ r) hcb_D
    (isCompact_closedBall z₀ r)
  exact (zalcman_limit_mem_boundedDegreePoly_of_ball_bound hk hr
    (fun n ↦ (hℱ _ (hf n)).mono (ball_subset_closedBall.trans hcb_D))
    hz hρ_pos hρ hg hnc hconv
    fun n w hw hfin ↦ hC (f n) (hf n) w (ball_subset_closedBall hw) hfin).2

/-- Under `IsLocallyBoundedHigherQuotOn k ℱ D` (`1 ≤ k`), the collection `zalcmanLimitFamily ℱ D`
of all Zalcman blow-up limit functions is quasi-normal of order at most `k - 1` on any open set
`U ⊆ ℂ` (in particular on `U = ℂ`). -/
theorem isQuasiNormalOfOrderAtMostOn_zalcmanLimitFamily {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D U : Set ℂ} (hD : IsOpen D) (hU : IsOpen U)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbdd : IsLocallyBoundedHigherQuotOn k ℱ D) :
    IsQuasiNormalOfOrderAtMostOn (zalcmanLimitFamily ℱ D) U (k - 1) := by
  have hsub := zalcmanLimitFamily_subset_boundedDegreePolySphereFamily hk hD hℱ hbdd
  exact (isQuasiNormalOfOrderAtMostOn_boundedDegreePolySphereFamily (k - 1) hU).mono_family hsub

/-- Under `IsLocallyBoundedHigherQuotOn k ℱ D` (`1 ≤ k`), `zalcmanLimitFamily ℱ D` is a
quasi-normal meromorphic family on any open planar set `U` (in particular on `U = ℂ`). -/
theorem isQuasiNormalMeromorphicOn_zalcmanLimitFamily {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (ℂ → OnePoint ℂ)} {D U : Set ℂ} (hD : IsOpen D) (hU : IsOpen U)
    (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbdd : IsLocallyBoundedHigherQuotOn k ℱ D) :
    IsQuasiNormalMeromorphicOn (zalcmanLimitFamily ℱ D) U :=
  (isQuasiNormalOfOrderAtMostOn_zalcmanLimitFamily hk hD hU hℱ hbdd).isQuasiNormalMeromorphicOn

end ZalcmanPolynomialLimits

end Papers.arxiv_1111_0841

end
