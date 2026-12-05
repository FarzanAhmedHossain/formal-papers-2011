module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1112_5480.Variational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Stability and Local Lipschitz Continuity of the Atomistic Hessian

Formalizes Section 4 of Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum
Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, lines 1365–1484), together with the
directional-derivative, mean-value, and second-order Lagrange Taylor remainder bridges used in
Section 5 (lines 1520–1529 and 1624–1640), under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 1. Potential Iterated-Derivative Regularity, Concavity Sign, and `derivSupNorm` -/

/-- Supremum seminorm `M_i(S) = sup_{ξ ∈ S} |φ^{(i)}(ξ)|` (`\label{th:lip_hess}`, line 1482). -/
def derivSupNorm (i : ℕ) (φ : ℝ → ℝ) (S : Set ℝ) : ℝ := sSup ((fun ξ ↦ |iteratedDeriv i φ ξ|) '' S)
/-- Definitional unfolding of `derivSupNorm`. -/
theorem derivSupNorm_def (i : ℕ) (φ : ℝ → ℝ) (S : Set ℝ) :
    derivSupNorm i φ S = sSup ((fun ξ ↦ |iteratedDeriv i φ ξ|) '' S) := by rfl
/-- Nonnegativity of `derivSupNorm i φ S`. -/
theorem derivSupNorm_nonneg (i : ℕ) (φ : ℝ → ℝ) (S : Set ℝ) : 0 ≤ derivSupNorm i φ S := by
  rw [derivSupNorm_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hξ⟩ ↦ hξ ▸ abs_nonneg _
/-- Pointwise bound `|φ^{(i)}(ξ)| ≤ M_i(S)` for `ξ ∈ S` when `|φ^{(i)}|` is bounded above on `S`. -/
theorem abs_iteratedDeriv_le_derivSupNorm {i : ℕ} {φ : ℝ → ℝ} {S : Set ℝ} {ξ : ℝ}
    (hS : BddAbove ((fun x ↦ |iteratedDeriv i φ x|) '' S)) (hξ : ξ ∈ S) :
    |iteratedDeriv i φ ξ| ≤ derivSupNorm i φ S := by
  rw [derivSupNorm_def]; exact le_csSup hS ⟨ξ, hξ, rfl⟩
/-- Monotonicity of `derivSupNorm` under set inclusion on nonempty bounded domains. -/
theorem derivSupNorm_mono {i : ℕ} {φ : ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T) (hS : S.Nonempty)
    (hT : BddAbove ((fun x ↦ |iteratedDeriv i φ x|) '' T)) :
    derivSupNorm i φ S ≤ derivSupNorm i φ T := by
  rw [derivSupNorm_def, derivSupNorm_def]; exact csSup_le_csSup hT (hS.image _) (image_mono hST)
/-- Boundedness of `|φ^{(i)}|` on `[μ, +∞)` implies boundedness on `[2 * μ, +∞)` for `0 ≤ μ`. -/
theorem bddAbove_iteratedDeriv_Ici_two_mul {i : ℕ} {φ : ℝ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hM : BddAbove ((fun x ↦ |iteratedDeriv i φ x|) '' Ici μ)) :
    BddAbove ((fun x ↦ |iteratedDeriv i φ x|) '' Ici (2 * μ)) :=
  hM.mono (image_mono (Ici_subset_Ici.mpr (by linarith)))
/-- Continuity of `iteratedDeriv m φ` (`m ≤ 3`) at every `x > 0`. -/
theorem IsInteractionPotential.continuousAt_iteratedDeriv {φ : ℝ → ℝ} {rStar x : ℝ}
    (hφ : IsInteractionPotential φ rStar) {m : ℕ} (hm : m ≤ 3) (hx : 0 < x) :
    ContinuousAt (iteratedDeriv m φ) x :=
  ((hφ.contDiffOn.continuousOn_iteratedDerivWithin (m := m) (by exact_mod_cast hm)
    isOpen_Ioi.uniqueDiffOn).continuousAt (Ioi_mem_nhds hx)).congr
    (eventually_of_mem (Ioi_mem_nhds hx) (iteratedDerivWithin_of_isOpen isOpen_Ioi))
/-- Differentiability of `iteratedDeriv m φ` (`m < 3`) at every `x > 0`. -/
theorem IsInteractionPotential.hasDerivAt_iteratedDeriv {φ : ℝ → ℝ} {rStar x : ℝ}
    (hφ : IsInteractionPotential φ rStar) {m : ℕ} (hm : m < 3) (hx : 0 < x) :
    HasDerivAt (iteratedDeriv m φ) (iteratedDeriv (m + 1) φ x) x := by
  have hdiff := hφ.contDiffOn.differentiableOn_iteratedDerivWithin (m := m) (by exact_mod_cast hm)
    isOpen_Ioi.uniqueDiffOn
  have heq : iteratedDerivWithin m φ (Ioi 0) =ᶠ[𝓝 x] iteratedDeriv m φ :=
    eventually_of_mem (Ioi_mem_nhds hx) (iteratedDerivWithin_of_isOpen isOpen_Ioi)
  rw [iteratedDeriv_succ]
  exact (((hdiff x hx).differentiableAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq
    heq.symm).hasDerivAt
/-- Chain rule for `t ↦ deriv φ (a + t * b)` at `t = 0` (`a > 0`). -/
theorem IsInteractionPotential.hasDerivAt_deriv_comp_affine {φ : ℝ → ℝ} {rStar a b : ℝ}
    (hφ : IsInteractionPotential φ rStar) (ha : 0 < a) :
    HasDerivAt (fun t ↦ deriv φ (a + t * b)) (iteratedDeriv 2 φ a * b) 0 := by
  have h1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ a) (a + (0 : ℝ) * b) := by
    simpa using hφ.hasDerivAt_iteratedDeriv (m := 1) (by omega) ha
  simpa [Function.comp_def] using h1.comp (0 : ℝ)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
/-- Concavity of `φ` on `(rStar, +∞)` and `C³((0, +∞))` imply `iteratedDeriv 2 φ ξ ≤ 0`. -/
theorem IsInteractionPotential.iteratedDeriv_two_nonpos {φ : ℝ → ℝ} {rStar ξ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hξ : rStar ≤ ξ) : iteratedDeriv 2 φ ξ ≤ 0 := by
  have hanti : AntitoneOn (deriv φ) (Ioi rStar) :=
    hφ.concaveOn.antitoneOn_deriv fun y hy ↦ hφ.differentiableAt (lt_trans hφ.rStar_pos hy)
  have hgt : ∀ y : ℝ, rStar < y → iteratedDeriv 2 φ y ≤ 0 := fun y hy ↦ by
    have hd0 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ y) y := by
      simpa using hφ.hasDerivAt_iteratedDeriv (m := 1) (by omega) (lt_trans hφ.rStar_pos hy)
    refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp
      (hd0.hasDerivWithinAt (s := Ioi y))).mono_left
      (nhdsWithin_mono y (subset_sdiff_singleton Subset.rfl (notMem_Ioi.mpr le_rfl)))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz; rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hanti hy (lt_trans hy hz) hz.le)) (sub_nonneg.mpr hz.le)
  rcases eq_or_lt_of_le hξ with rfl | hlt
  · refine le_of_tendsto ((hφ.continuousAt_iteratedDeriv (by omega) hφ.rStar_pos).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi rStar))) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using hgt y hy
  · exact hgt ξ hlt
/-- Mean-value Lipschitz bound `|φ''(a) - φ''(b)| ≤ M_3([μ, +∞)) * |a - b|` for `a, b ≥ μ > 0`. -/
theorem IsInteractionPotential.abs_iteratedDeriv_two_sub_le {φ : ℝ → ℝ} {rStar μ a b : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici μ)) (ha : μ ≤ a) (hb : μ ≤ b) :
    |iteratedDeriv 2 φ a - iteratedDeriv 2 φ b| ≤ derivSupNorm 3 φ (Ici μ) * |a - b| := by
  have hlt : ∀ x y : ℝ, μ ≤ x → x < y →
      |iteratedDeriv 2 φ x - iteratedDeriv 2 φ y| ≤ derivSupNorm 3 φ (Ici μ) * |x - y| := by
    intro x y hx hxy
    have hd : ∀ t ∈ Icc x y, HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ t) t := fun t ht ↦
      hφ.hasDerivAt_iteratedDeriv (m := 2) (by omega) (lt_of_lt_of_le hμ (hx.trans ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv 2 φ) (iteratedDeriv 3 φ)
      hxy (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    rw [abs_sub_comm, ((eq_div_iff (sub_pos.mpr hxy).ne').mp hslope).symm,
      abs_mul, abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right
      (abs_iteratedDeriv_le_derivSupNorm hM3 (hx.trans hc.1.le)) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt a b ha hab
  · simp
  · simpa [abs_sub_comm] using hlt b a hb hba
/-- Scalar second-order Lagrange Taylor remainder for `φ` on `(0, +∞)`. -/
theorem IsInteractionPotential.exists_taylor_remainder_two {φ : ℝ → ℝ} {rStar a b : ℝ}
    (hφ : IsInteractionPotential φ rStar) (ha : 0 < a) (hb : 0 < b) :
    ∃ c ∈ uIcc a b,
      φ b - φ a - deriv φ a * (b - a) = (1 / 2) * iteratedDeriv 2 φ c * (b - a) ^ 2 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, left_mem_uIcc, by ring⟩
  · let F : ℝ → ℝ := fun t ↦ φ b - φ t - deriv φ t * (b - t)
    let F' : ℝ → ℝ := fun t ↦ -iteratedDeriv 2 φ t * (b - t)
    let G : ℝ → ℝ := fun t ↦ (b - t) ^ 2; let G' : ℝ → ℝ := fun t ↦ -2 * (b - t)
    have hsub : ∀ t : ℝ, HasDerivAt (fun s ↦ b - s) (-1) t := fun t ↦ by
      simpa using (hasDerivAt_id t).const_sub b
    have hF : ∀ t : ℝ, 0 < t → HasDerivAt F (F' t) t := fun t ht ↦ by
      have h1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
        simpa using hφ.hasDerivAt_iteratedDeriv (m := 1) (by omega) ht
      exact (((hasDerivAt_const t (φ b)).sub (hφ.hasDerivAt ht)).sub
        (h1.mul (hsub t))).congr_deriv (by simp only [F']; ring)
    have hG : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦
      (((hsub t).mul (hsub t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [G, sq]) :
        HasDerivAt G (-1 * (b - t) + (b - t) * -1) t).congr_deriv (by dsimp only [G']; ring)
    obtain ⟨c, hc, hr⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' (min_lt_max.mpr hab)
      (fun t ht ↦ (hF t (lt_of_lt_of_le (lt_min ha hb) ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF t (lt_of_lt_of_le (lt_min ha hb) ht.1.le))
      G G' (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ hG t)
    have hFb : F b = 0 := by simp [F]
    have hGb : G b = 0 := by simp [G]
    refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
    have hbc : b - c ≠ 0 := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · rw [min_eq_left h1.le, max_eq_right h1.le] at hc; exact sub_ne_zero.mpr (by linarith [hc.2])
      · rw [min_eq_right h2.le, max_eq_left h2.le] at hc; exact sub_ne_zero.mpr (by linarith [hc.1])
    have hr' : (b - c) * F a = (b - c) * ((1 / 2) * iteratedDeriv 2 φ c * (b - a) ^ 2) := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · rw [min_eq_left h1.le, max_eq_right h1.le] at hr; rw [hFb, hGb] at hr
        dsimp only [F', G, G'] at hr; linarith
      · rw [min_eq_right h2.le, max_eq_left h2.le] at hr; rw [hFb, hGb] at hr
        dsimp only [F', G, G'] at hr; linarith
    simpa [F] using mul_left_cancel₀ hbc hr'

/-! ### 2. Periodic Discrete Strains, Atomistic Hessian, and Calculus Bridges -/

private lemma sum_Icc_shift_add_one {N : ℕ} (hN : 0 < N) {g : ℤ → ℝ}
    (hg : ∀ ℓ : ℤ, g (ℓ + (N : ℤ)) = g ℓ) :
    (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g (ℓ + 1)) = ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ℓ :=
  Finset.sum_bij (fun ℓ _ ↦ if ℓ = (N : ℤ) then 1 else ℓ + 1)
    (fun _ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ ⊢; split_ifs <;> omega)
    (fun _ h₁ _ h₂ heq ↦ by simp only [Finset.mem_Icc] at h₁ h₂; split_ifs at heq <;> omega)
    (fun m hm ↦ by
      simp only [Finset.mem_Icc] at hm; rcases eq_or_lt_of_le hm.1 with rfl | _
      · exact ⟨(N : ℤ), by simp [Finset.mem_Icc]; omega, by simp⟩
      · exact ⟨m - 1, by simp [Finset.mem_Icc]; omega, by split_ifs <;> omega⟩)
    fun ℓ _ ↦ by split_ifs with hℓN; · rw [hℓN, add_comm, hg 1]
                 · rfl
private lemma sum_Icc_bond_pair_sq_le {N : ℕ} {db : ℤ → ℝ}
    (hper : ∀ ℓ : ℤ, db (ℓ + (N : ℤ)) = db ℓ) :
    (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (db ℓ + db (ℓ + 1)) ^ 2) ≤
      4 * atomL2NormSq N db := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [atomL2NormSq_def]
  · have hN := Nat.pos_of_ne_zero hN0
    have hsum : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (db ℓ + db (ℓ + 1)) ^ 2) ≤
        4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (db ℓ) ^ 2 :=
      (Finset.sum_le_sum fun ℓ _ ↦ show (db ℓ + db (ℓ + 1)) ^ 2 ≤
          2 * (db ℓ) ^ 2 + 2 * (db (ℓ + 1)) ^ 2 from by
        have hsq := sq_nonneg (db (ℓ + 1) - db ℓ)
        linarith [show (db ℓ + db (ℓ + 1)) ^ 2 + (db (ℓ + 1) - db ℓ) ^ 2 =
          2 * (db ℓ) ^ 2 + 2 * (db (ℓ + 1)) ^ 2 by ring]).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              sum_Icc_shift_add_one hN (g := fun m ↦ (db m) ^ 2) (fun m ↦ by simp [hper m])]; ring)
    rw [← Finset.mul_sum, atomL2NormSq_def, ← Finset.mul_sum, mul_left_comm 4 (atomSpacing N)]
    exact mul_le_mul_of_nonneg_left hsum (atomSpacing_nonneg N)
/-- `N`-periodicity of discrete strains for `vb ∈ U^ε` (`IsDiscreteAtomDisp`). -/
theorem atomStrain_periodic_of_discreteDisp {N : ℕ} {vb : ℤ → ℝ} (hvb : IsDiscreteAtomDisp N vb)
    (ℓ : ℤ) : atomStrain N vb (ℓ + (N : ℤ)) = atomStrain N vb ℓ := by
  rw [atomStrain_apply, atomStrain_apply, show ℓ + (N : ℤ) - 1 = ℓ - 1 + (N : ℤ) by omega,
    hvb.periodic ℓ, hvb.periodic (ℓ - 1)]
/-- `N`-periodicity of discrete strains for `yb ∈ Y^ε` (`IsDiscreteAtomDeform`). -/
theorem atomStrain_periodic_of_discreteDeform {N : ℕ} {F : ℝ} {yb : ℤ → ℝ}
    (hyb : IsDiscreteAtomDeform N F yb) (ℓ : ℤ) :
    atomStrain N yb (ℓ + (N : ℤ)) = atomStrain N yb ℓ := by
  obtain ⟨ub, hub, hy⟩ := (isDiscreteAtomDeform_def N F yb).mp hyb
  rw [atomStrain_apply, atomStrain_apply, show ℓ + (N : ℤ) - 1 = ℓ - 1 + (N : ℤ) by omega,
    hy (ℓ + (N : ℤ)), hy (ℓ - 1 + (N : ℤ)), hy ℓ, hy (ℓ - 1), hub.periodic ℓ, hub.periodic (ℓ - 1)]
  exact congrArg (· / atomSpacing N) (by push_cast; ring)
/-- `N`-periodicity of vectorized discrete strains for `y` satisfying `y(x + 1) = y(x) + F`. -/
theorem atomStrain_periodic_of_add_one_eq {N : ℕ} (hN : 0 < N) {y : ℝ → ℝ} {F : ℝ}
    (hy : ∀ x : ℝ, y (x + 1) = y x + F) (ℓ : ℤ) :
    atomStrain N (atomVec N y) (ℓ + (N : ℤ)) = atomStrain N (atomVec N y) ℓ := by
  have hs : ∀ m : ℤ, ((m + (N : ℤ) : ℤ) : ℝ) * atomSpacing N = (m : ℝ) * atomSpacing N + 1 :=
    fun m ↦ by push_cast; rw [add_mul, mul_atomSpacing_cancel hN]
  simp only [atomStrain_apply, atomVec_apply, show (ℓ + (N : ℤ) - 1 : ℤ) = (ℓ - 1) + (N : ℤ) by
    omega, hs ℓ, hs (ℓ - 1), hy _]
  exact congrArg (· / atomSpacing N) (by ring)
/-- `N`-periodicity of vectorized discrete strains for `y ∈ Y` (`IsAtomisticDeform`). -/
theorem atomStrain_periodic_of_deform {N : ℕ} {F : ℝ} {y : ℝ → ℝ} (hy : IsAtomisticDeform N F y)
    (ℓ : ℤ) : atomStrain N (atomVec N y) (ℓ + (N : ℤ)) = atomStrain N (atomVec N y) ℓ := by
  obtain ⟨u, hu, hy_eq⟩ := (isAtomisticDeform_def N F y).mp hy
  exact atomStrain_periodic_of_add_one_eq hu.pos (F := F)
    (fun x ↦ by rw [hy_eq (x + 1), hy_eq x, hu.periodic x]; ring) ℓ
/-- `N`-periodicity of vectorized discrete strains for `1`-periodic displacements `v`. -/
theorem atomStrain_periodic_of_periodic {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ}
    (hv : Function.Periodic v 1) (ℓ : ℤ) :
    atomStrain N (atomVec N v) (ℓ + (N : ℤ)) = atomStrain N (atomVec N v) ℓ :=
  atomStrain_periodic_of_add_one_eq hN (F := 0) (fun x ↦ by rw [hv x, add_zero]) ℓ
/-- Equivalence between global and fundamental-period lower bounds for `N`-periodic sequences. -/
theorem forall_le_iff_Icc_of_periodic {N : ℕ} (hN : 0 < N) {s : ℤ → ℝ}
    (hper : ∀ ℓ : ℤ, s (ℓ + (N : ℤ)) = s ℓ) (c : ℝ) :
    (∀ ℓ : ℤ, c ≤ s ℓ) ↔ ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), c ≤ s ℓ := by
  refine ⟨fun h ℓ _ ↦ h ℓ, fun h ℓ ↦ ?_⟩
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  let r : ℤ := (ℓ - 1) % (N : ℤ) + 1
  have hdiv := Int.emod_add_mul_ediv (ℓ - 1) (N : ℤ); rw [mul_comm (N : ℤ)] at hdiv
  have hper_z : s (r + ((ℓ - 1) / (N : ℤ)) * (N : ℤ)) = s r :=
    Function.Periodic.int_mul (f := s) hper ((ℓ - 1) / (N : ℤ)) r
  rw [show ℓ = r + ((ℓ - 1) / (N : ℤ)) * (N : ℤ) by dsimp only [r]; omega, hper_z]
  exact h r (Finset.mem_Icc.mpr ⟨by have := Int.emod_nonneg (ℓ - 1) hN_int.ne'; omega,
    by have := Int.emod_lt_of_pos (ℓ - 1) hN_int; omega⟩)
private lemma bond_diffQuot_false_eq_strain {N : ℕ} (i : Fin N) (y : ℝ → ℝ) :
    ((Bond.mk i false).range : ℝ) * bondDiffQuot ⟨i, false⟩ y =
      atomStrain N (atomVec N y) ((i.val : ℤ) + 1) := by
  rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight ⟨i, false⟩),
    bondLeft_def, bondRight_def, Bond.range_false, Nat.cast_one, one_mul]
  simp only [atomStrain_apply, atomVec_apply, Int.cast_add, Int.cast_natCast, Int.cast_one,
    add_sub_cancel_right, add_mul, one_mul, add_sub_cancel_left]
private lemma bond_diffQuot_true_eq_strain_add {N : ℕ} (i : Fin N) (y : ℝ → ℝ) :
    ((Bond.mk i true).range : ℝ) * bondDiffQuot ⟨i, true⟩ y =
      atomStrain N (atomVec N y) ((i.val : ℤ) + 1) +
        atomStrain N (atomVec N y) (((i.val : ℤ) + 1) + 1) := by
  have hε := (atomSpacing_pos (Nat.zero_lt_of_lt i.isLt)).ne'
  rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight ⟨i, true⟩),
    bondLeft_def, bondRight_def, Bond.range_true, Nat.cast_ofNat]
  simp only [atomStrain_apply, atomVec_apply, Int.cast_add, Int.cast_natCast, Int.cast_one,
    add_sub_cancel_right, ← add_div]
  have ha : ((i.val : ℝ) + 2) * atomSpacing N =
      (i.val : ℝ) * atomSpacing N + 2 * atomSpacing N := by ring
  have hb : ((i.val : ℝ) + 1 + 1) * atomSpacing N =
      (i.val : ℝ) * atomSpacing N + 2 * atomSpacing N := by ring
  rw [ha, hb, add_sub_cancel_left, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero two_ne_zero hε) hε]; ring
private lemma sum_fin_eq_sum_Icc {N : ℕ} (g : ℤ → ℝ) :
    (∑ i : Fin N, g ((i.val : ℤ) + 1)) = ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ℓ :=
  Finset.sum_bij (fun (i : Fin N) _ ↦ (i.val : ℤ) + 1)
    (fun _ _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
    (fun ℓ hℓ ↦ ⟨⟨(ℓ - 1).toNat, by simp only [Finset.mem_Icc] at hℓ; omega⟩, Finset.mem_univ _,
      by simp only [Finset.mem_Icc] at hℓ; dsimp only; omega⟩) (fun _ _ ↦ rfl)
/-- Forward discrete-strain representation of the atomistic stored energy `E_a(y)`. -/
theorem atomStoredEnergy_eq_strain_sum (N : ℕ) (φ y : ℝ → ℝ) :
    atomStoredEnergy N φ y =
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (atomStrain N (atomVec N y) ℓ)) +
        atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          φ (atomStrain N (atomVec N y) ℓ + atomStrain N (atomVec N y) (ℓ + 1)) := by
  rw [atomStoredEnergy_def, sum_bond_eq, Finset.mul_sum, Finset.mul_sum]
  simp_rw [bond_diffQuot_false_eq_strain, bond_diffQuot_true_eq_strain_add]
  rw [sum_fin_eq_sum_Icc (fun ℓ ↦ atomSpacing N * φ (atomStrain N (atomVec N y) ℓ)),
    sum_fin_eq_sum_Icc (fun ℓ ↦ atomSpacing N *
      φ (atomStrain N (atomVec N y) ℓ + atomStrain N (atomVec N y) (ℓ + 1)))]
/-- Forward discrete-strain representation of the first variation `E'_a(y)[v]`. -/
theorem atomStoredEnergyDeriv_eq_strain_sum (N : ℕ) (φ y v : ℝ → ℝ) :
    atomStoredEnergyDeriv N φ y v =
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          deriv φ (atomStrain N (atomVec N y) ℓ) * atomStrain N (atomVec N v) ℓ) +
        atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          deriv φ (atomStrain N (atomVec N y) ℓ + atomStrain N (atomVec N y) (ℓ + 1)) *
            (atomStrain N (atomVec N v) ℓ + atomStrain N (atomVec N v) (ℓ + 1)) := by
  let sy := atomStrain N (atomVec N y); let sv := atomStrain N (atomVec N v)
  rw [atomStoredEnergyDeriv_def, sum_bond_eq, Finset.mul_sum, Finset.mul_sum]
  simp_rw [bond_diffQuot_false_eq_strain, bond_diffQuot_true_eq_strain_add, mul_assoc]
  rw [sum_fin_eq_sum_Icc (fun ℓ ↦ atomSpacing N * (deriv φ (sy ℓ) * sv ℓ)),
    sum_fin_eq_sum_Icc (fun ℓ ↦
      atomSpacing N * (deriv φ (sy ℓ + sy (ℓ + 1)) * (sv ℓ + sv (ℓ + 1))))]
/-- Discrete atomistic stored-energy Hessian `E''_a(yb)[vb, wb]` (lines 1397–1401). -/
def atomHessian (N : ℕ) (φ : ℝ → ℝ) (yb vb wb : ℤ → ℝ) : ℝ :=
  atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      iteratedDeriv 2 φ (atomStrain N yb ℓ) * (atomStrain N vb ℓ * atomStrain N wb ℓ)) +
    atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) *
        ((atomStrain N vb ℓ + atomStrain N vb (ℓ + 1)) *
          (atomStrain N wb ℓ + atomStrain N wb (ℓ + 1)))
/-- Definitional unfolding of `atomHessian`. -/
theorem atomHessian_def (N : ℕ) (φ : ℝ → ℝ) (yb vb wb : ℤ → ℝ) :
    atomHessian N φ yb vb wb =
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iteratedDeriv 2 φ (atomStrain N yb ℓ) * (atomStrain N vb ℓ * atomStrain N wb ℓ)) +
        atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) *
            ((atomStrain N vb ℓ + atomStrain N vb (ℓ + 1)) *
              (atomStrain N wb ℓ + atomStrain N wb (ℓ + 1))) := by rfl
/-- Continuous atomistic stored-energy Hessian `E''_a(y)[v, w]` (`\label{Stability-1}`). -/
def atomStoredEnergyHessian (N : ℕ) (φ y v w : ℝ → ℝ) : ℝ :=
  atomHessian N φ (atomVec N y) (atomVec N v) (atomVec N w)
/-- Definitional unfolding of `atomStoredEnergyHessian`. -/
theorem atomStoredEnergyHessian_def (N : ℕ) (φ y v w : ℝ → ℝ) :
    atomStoredEnergyHessian N φ y v w = atomHessian N φ (atomVec N y) (atomVec N v) (atomVec N w) :=
  by rfl
/-- Evaluation of `atomStoredEnergyHessian` in terms of `atomHessian`. -/
@[simp] theorem atomStoredEnergyHessian_apply (N : ℕ) (φ y v w : ℝ → ℝ) :
    atomStoredEnergyHessian N φ y v w = atomHessian N φ (atomVec N y) (atomVec N v) (atomVec N w) :=
  by rfl
/-- Symmetry of `atomHessian` in `vb` and `wb`. -/
theorem atomHessian_symm (N : ℕ) (φ : ℝ → ℝ) (yb vb wb : ℤ → ℝ) :
    atomHessian N φ yb vb wb = atomHessian N φ yb wb vb := by
  simp only [atomHessian_def]; congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetry of `atomStoredEnergyHessian` in `v` and `w`. -/
theorem atomStoredEnergyHessian_symm (N : ℕ) (φ y v w : ℝ → ℝ) :
    atomStoredEnergyHessian N φ y v w = atomStoredEnergyHessian N φ y w v := by
  rw [atomStoredEnergyHessian_def, atomStoredEnergyHessian_def, atomHessian_symm]
/-- Bond-wise representation of `atomStoredEnergyHessian`. -/
theorem atomStoredEnergyHessian_eq_bond_sum (N : ℕ) (φ y v w : ℝ → ℝ) :
    atomStoredEnergyHessian N φ y v w =
      ∑ b : Bond N, atomSpacing N * iteratedDeriv 2 φ ((b.range : ℝ) * bondDiffQuot b y) *
        (((b.range : ℝ) * bondDiffQuot b v) * ((b.range : ℝ) * bondDiffQuot b w)) := by
  let sy := atomStrain N (atomVec N y); let sv := atomStrain N (atomVec N v)
  let sw := atomStrain N (atomVec N w)
  rw [atomStoredEnergyHessian_def, atomHessian_def, sum_bond_eq, Finset.mul_sum, Finset.mul_sum]
  simp_rw [bond_diffQuot_false_eq_strain, bond_diffQuot_true_eq_strain_add, mul_assoc]
  rw [sum_fin_eq_sum_Icc (fun ℓ ↦ atomSpacing N * (iteratedDeriv 2 φ (sy ℓ) * (sv ℓ * sw ℓ))),
    sum_fin_eq_sum_Icc (fun ℓ ↦ atomSpacing N *
      (iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * ((sv ℓ + sv (ℓ + 1)) * (sw ℓ + sw (ℓ + 1)))))]
/-- Directional derivative of `t ↦ E'_a(y + t w)[v]` at `t = 0` equals `E''_a(y)[v, w]`. -/
theorem hasDerivAt_atomStoredEnergyDeriv {N : ℕ} {φ : ℝ → ℝ} {rStar : ℝ}
    (hφ : IsInteractionPotential φ rStar) {y : ℝ → ℝ}
    (hy : ∀ ℓ : ℤ, 0 < atomStrain N (atomVec N y) ℓ) (v w : ℝ → ℝ) :
    HasDerivAt (fun t ↦ atomStoredEnergyDeriv N φ (fun x ↦ y x + t * w x) v)
      (atomStoredEnergyHessian N φ y v w) 0 := by
  rw [atomStoredEnergyHessian_eq_bond_sum]; simp only [atomStoredEnergyDeriv_def]
  refine HasDerivAt.fun_sum fun b _ ↦ ?_
  have hlt := bondLeft_lt_bondRight b
  have hb_pos : 0 < (b.range : ℝ) * bondDiffQuot b y := by
    rcases b with ⟨idx, false | true⟩
    · rw [bond_diffQuot_false_eq_strain]; exact hy _
    · rw [bond_diffQuot_true_eq_strain_add]; exact add_pos (hy _) (hy _)
  simp_rw [show ∀ t, (b.range : ℝ) * bondDiffQuot b (fun x ↦ y x + t * w x) =
      (b.range : ℝ) * bondDiffQuot b y + t * ((b.range : ℝ) * bondDiffQuot b w) from fun _ ↦ by
    simp only [bondDiffQuot_def, intervalDiffQuot_of_lt hlt]; ring]
  exact (((hφ.hasDerivAt_deriv_comp_affine hb_pos).const_mul (atomSpacing N)).mul_const
    ((b.range : ℝ) * bondDiffQuot b v)).congr_deriv (by ring)
/-- 1D Mean-Value Theorem bridge for `atomStoredEnergyDeriv` (used in Theorem 8, line 1520). -/
theorem exists_atomStoredEnergyDeriv_sub_eq_hessian {N : ℕ} {φ : ℝ → ℝ} {rStar : ℝ}
    (hφ : IsInteractionPotential φ rStar) {y z : ℝ → ℝ}
    (hy : ∀ ℓ : ℤ, 0 < atomStrain N (atomVec N y) ℓ)
    (hz : ∀ ℓ : ℤ, 0 < atomStrain N (atomVec N z) ℓ) (v : ℝ → ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      atomStoredEnergyDeriv N φ y v - atomStoredEnergyDeriv N φ z v =
        atomStoredEnergyHessian N φ (fun x ↦ (1 - s) * z x + s * y x) (fun x ↦ y x - z x) v := by
  let θ : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * z x + t * y x
  let g : ℝ → ℝ := fun t ↦ atomStoredEnergyDeriv N φ (θ t) v
  let g' : ℝ → ℝ := fun t ↦ atomStoredEnergyHessian N φ (θ t) (fun x ↦ y x - z x) v
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hpos_t : ∀ ℓ : ℤ, 0 < atomStrain N (atomVec N (θ t)) ℓ := fun ℓ ↦ by
      rw [show atomStrain N (atomVec N (θ t)) ℓ =
          (1 - t) * atomStrain N (atomVec N z) ℓ + t * atomStrain N (atomVec N y) ℓ by
        simp only [θ, atomStrain_apply, atomVec_apply]; ring]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hz ℓ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hz ℓ).le)
          (mul_pos ht0 (hy ℓ))
    let shift : ℝ → ℝ := fun r ↦ r - t
    have h0 : HasDerivAt
        (fun u ↦ atomStoredEnergyDeriv N φ (fun x ↦ θ t x + u * (y x - z x)) v)
        (atomStoredEnergyHessian N φ (θ t) v (fun x ↦ y x - z x)) (shift t) := by
      simpa [shift] using hasDerivAt_atomStoredEnergyDeriv hφ hpos_t v (fun x ↦ y x - z x)
    have hshift : HasDerivAt shift 1 t := by simpa [shift] using (hasDerivAt_id t).sub_const t
    exact ((h0.comp t hshift).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      congrArg (fun h ↦ atomStoredEnergyDeriv N φ h v)
        (funext fun _ ↦ by dsimp [θ, shift]; ring))).congr_deriv
      (by rw [mul_one, atomStoredEnergyHessian_symm])
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hg1 : g 1 = atomStoredEnergyDeriv N φ y v :=
    congrArg (fun h ↦ atomStoredEnergyDeriv N φ h v) (funext fun _ ↦ by dsimp [θ]; ring)
  have hg0 : g 0 = atomStoredEnergyDeriv N φ z v :=
    congrArg (fun h ↦ atomStoredEnergyDeriv N φ h v) (funext fun _ ↦ by dsimp [θ]; ring)
  rw [sub_zero, div_one, hg1, hg0] at hslope; exact ⟨s, Ioo_subset_Icc_self hs, hslope.symm⟩
/-- Mean-value theorem bridge specialized to deformations with strains `≥ μ > 0`. -/
theorem exists_atomStoredEnergyDeriv_sub_eq_hessian_of_ge {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ) {y z : ℝ → ℝ}
    (hy : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ)
    (hz : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ) (v : ℝ → ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      atomStoredEnergyDeriv N φ y v - atomStoredEnergyDeriv N φ z v =
        atomStoredEnergyHessian N φ (fun x ↦ (1 - s) * z x + s * y x) (fun x ↦ y x - z x) v :=
  exists_atomStoredEnergyDeriv_sub_eq_hessian hφ
    (fun ℓ ↦ lt_of_lt_of_le hμ (hy ℓ)) (fun ℓ ↦ lt_of_lt_of_le hμ (hz ℓ)) v
/-- Second-order Lagrange Taylor remainder identity for `atomStoredEnergy` (Lemma 9, line 1628). -/
theorem exists_atomStoredEnergy_taylor_remainder {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ) {y z : ℝ → ℝ}
    (hy : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ)
    (hz : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ) :
    ∃ ξ₁ ξ₂ : ℤ → ℝ, (∀ ℓ : ℤ, μ ≤ ξ₁ ℓ) ∧ (∀ ℓ : ℤ, 2 * μ ≤ ξ₂ ℓ) ∧
      atomStoredEnergy N φ z - atomStoredEnergy N φ y -
          atomStoredEnergyDeriv N φ y (fun x ↦ z x - y x) =
        (1 / 2) * atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iteratedDeriv 2 φ (ξ₁ ℓ) * (atomStrain N (atomVec N (fun x ↦ z x - y x)) ℓ) ^ 2) +
          (1 / 2) * atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            iteratedDeriv 2 φ (ξ₂ ℓ) * (atomStrain N (atomVec N (fun x ↦ z x - y x)) ℓ +
              atomStrain N (atomVec N (fun x ↦ z x - y x)) (ℓ + 1)) ^ 2 := by
  let sy := atomStrain N (atomVec N y); let sz := atomStrain N (atomVec N z)
  let db := atomStrain N (atomVec N (fun x ↦ z x - y x))
  have hex1 : ∀ ℓ : ℤ, ∃ c, μ ≤ c ∧
      φ (sz ℓ) - φ (sy ℓ) - deriv φ (sy ℓ) * db ℓ = (1 / 2) * iteratedDeriv 2 φ c * (db ℓ) ^ 2 :=
    fun ℓ ↦ by
      obtain ⟨c, hc, heq⟩ := hφ.exists_taylor_remainder_two
        (lt_of_lt_of_le hμ (hy ℓ)) (lt_of_lt_of_le hμ (hz ℓ))
      have hd : sz ℓ - sy ℓ = db ℓ := by
        simp only [sy, sz, db, atomStrain_apply, atomVec_apply]; ring
      exact ⟨c, le_trans (le_min (hy ℓ) (hz ℓ)) hc.1, by rwa [hd] at heq⟩
  have hex2 : ∀ ℓ : ℤ, ∃ c, 2 * μ ≤ c ∧
      φ (sz ℓ + sz (ℓ + 1)) - φ (sy ℓ + sy (ℓ + 1)) -
        deriv φ (sy ℓ + sy (ℓ + 1)) * (db ℓ + db (ℓ + 1)) =
      (1 / 2) * iteratedDeriv 2 φ c * (db ℓ + db (ℓ + 1)) ^ 2 := fun ℓ ↦ by
    have hay : 2 * μ ≤ sy ℓ + sy (ℓ + 1) := by dsimp only [sy]; linarith [hy ℓ, hy (ℓ + 1)]
    have haz : 2 * μ ≤ sz ℓ + sz (ℓ + 1) := by dsimp only [sz]; linarith [hz ℓ, hz (ℓ + 1)]
    obtain ⟨c, hc, heq⟩ := hφ.exists_taylor_remainder_two
      (lt_of_lt_of_le (mul_pos two_pos hμ) hay) (lt_of_lt_of_le (mul_pos two_pos hμ) haz)
    have hd : (sz ℓ + sz (ℓ + 1)) - (sy ℓ + sy (ℓ + 1)) = db ℓ + db (ℓ + 1) := by
      simp only [sy, sz, db, atomStrain_apply, atomVec_apply]; ring
    exact ⟨c, le_trans (le_min hay haz) hc.1, by rwa [hd] at heq⟩
  choose ξ₁ hξ₁_lo hξ₁_eq using hex1; choose ξ₂ hξ₂_lo hξ₂_eq using hex2
  refine ⟨ξ₁, ξ₂, hξ₁_lo, hξ₂_lo, ?_⟩
  rw [atomStoredEnergy_eq_strain_sum N φ z, atomStoredEnergy_eq_strain_sum N φ y,
    atomStoredEnergyDeriv_eq_strain_sum N φ y (fun x ↦ z x - y x)]
  have hs1 : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (sz ℓ)) -
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (sy ℓ)) -
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), deriv φ (sy ℓ) * db ℓ) =
      (1 / 2) * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), iteratedDeriv 2 φ (ξ₁ ℓ) * (db ℓ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hξ₁_eq ℓ]; ring
  have hs2 : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (sz ℓ + sz (ℓ + 1))) -
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (sy ℓ + sy (ℓ + 1))) -
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), deriv φ (sy ℓ + sy (ℓ + 1)) * (db ℓ + db (ℓ + 1))) =
      (1 / 2) * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        iteratedDeriv 2 φ (ξ₂ ℓ) * (db ℓ + db (ℓ + 1)) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hξ₂_eq ℓ]; ring
  dsimp only [sy, sz, db] at hs1 hs2
  have hm1 := congrArg (atomSpacing N * ·) hs1
  have hm2 := congrArg (atomSpacing N * ·) hs2
  simp only [mul_sub] at hm1 hm2
  linarith [hm1, hm2]
/-- Second-order Lagrange Taylor remainder bound for `atomStoredEnergy` (Lemma 9, lines 1624–1640).
-/
theorem abs_atomStoredEnergy_taylor_remainder_le {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM2 : BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici μ)) {y z : ℝ → ℝ}
    (hy : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ)
    (hz : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ)
    (hd_per : ∀ ℓ : ℤ, atomStrain N (atomVec N (fun x ↦ z x - y x)) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N (fun x ↦ z x - y x)) ℓ) :
    |atomStoredEnergy N φ z - atomStoredEnergy N φ y -
        atomStoredEnergyDeriv N φ y (fun x ↦ z x - y x)| ≤
      ((1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 2 φ (Ici (2 * μ))) *
        atomL2NormSq N (atomStrain N (atomVec N (fun x ↦ z x - y x))) := by
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, heq⟩ := exists_atomStoredEnergy_taylor_remainder hφ hμ hy hz
  have hM2_2 := bddAbove_iteratedDeriv_Ici_two_mul hμ.le hM2
  let db := atomStrain N (atomVec N (fun x ↦ z x - y x)); rw [heq]
  have hb1 : |(1 / 2) * atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      iteratedDeriv 2 φ (ξ₁ ℓ) * (db ℓ) ^ 2| ≤
      (1 / 2) * derivSupNorm 2 φ (Ici μ) * atomL2NormSq N db := by
    rw [mul_assoc, Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun ℓ ↦ derivSupNorm 2 φ (Ici μ) * (atomSpacing N * (db ℓ) ^ 2))
        fun ℓ _ ↦ ?_)) (by positivity)).trans_eq (by rw [← Finset.mul_sum, atomL2NormSq_def]; ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (atomSpacing_nonneg N), abs_of_nonneg (sq_nonneg (db ℓ)),
      ← mul_assoc, mul_comm (atomSpacing N), mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_le_derivSupNorm hM2 (hξ₁ ℓ))
      (mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _))
  have hb2 : |(1 / 2) * atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      iteratedDeriv 2 φ (ξ₂ ℓ) * (db ℓ + db (ℓ + 1)) ^ 2| ≤
      2 * derivSupNorm 2 φ (Ici (2 * μ)) * atomL2NormSq N db := by
    rw [mul_assoc, Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum
        (g := fun ℓ ↦ derivSupNorm 2 φ (Ici (2 * μ)) * (atomSpacing N * (db ℓ + db (ℓ + 1)) ^ 2))
        fun ℓ _ ↦ ?_)) (by positivity)).trans ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg (atomSpacing_nonneg N),
        abs_of_nonneg (sq_nonneg (db ℓ + db (ℓ + 1))), ← mul_assoc, mul_comm (atomSpacing N),
        mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_le_derivSupNorm hM2_2 (hξ₂ ℓ))
        (mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _))
    · rw [← Finset.mul_sum, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (sum_Icc_bond_pair_sq_le hd_per)
        (mul_nonneg (by positivity) (derivSupNorm_nonneg 2 φ _))).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 3. Strain-Gradient Identity, Stability Coefficients, and Lemma 6 -/

/-- Forward discrete strain gradient `v''_ℓ = (v'_{ℓ+1} - v'_ℓ) / ε` (line 1407). -/
def atomStrainSecondDiff (N : ℕ) (vb : ℤ → ℝ) (ℓ : ℤ) : ℝ :=
  (atomStrain N vb (ℓ + 1) - atomStrain N vb ℓ) / atomSpacing N
/-- Definitional unfolding of `atomStrainSecondDiff`. -/
theorem atomStrainSecondDiff_def (N : ℕ) (vb : ℤ → ℝ) (ℓ : ℤ) :
    atomStrainSecondDiff N vb ℓ = (atomStrain N vb (ℓ + 1) - atomStrain N vb ℓ) / atomSpacing N :=
  by rfl
/-- Evaluation of `atomStrainSecondDiff`. -/
@[simp] theorem atomStrainSecondDiff_apply (N : ℕ) (vb : ℤ → ℝ) (ℓ : ℤ) :
    atomStrainSecondDiff N vb ℓ = (atomStrain N vb (ℓ + 1) - atomStrain N vb ℓ) / atomSpacing N :=
  by rfl
/-- Strain-gradient identity `(v'_ℓ + v'_{ℓ+1})^2 = 2 (v'_ℓ)^2 + 2 (v'_{ℓ+1})^2 - ε^2 (v''_ℓ)^2`. -/
theorem atomStrain_add_succ_sq {N : ℕ} (hN : 0 < N) (vb : ℤ → ℝ) (ℓ : ℤ) :
    (atomStrain N vb ℓ + atomStrain N vb (ℓ + 1)) ^ 2 =
      2 * (atomStrain N vb ℓ) ^ 2 + 2 * (atomStrain N vb (ℓ + 1)) ^ 2 -
        (atomSpacing N) ^ 2 * (atomStrainSecondDiff N vb ℓ) ^ 2 := by
  rw [atomStrainSecondDiff_apply, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 (atomSpacing_pos hN).ne')]; ring
/-- Local atomistic stability coefficient `A_ℓ(yb)` (`\label{StabilityConstant-1}`, eq. (4.3)). -/
def stabilityCoeffA (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) : ℝ :=
  iteratedDeriv 2 φ (atomStrain N yb ℓ) +
    2 * iteratedDeriv 2 φ (atomStrain N yb (ℓ - 1) + atomStrain N yb ℓ) +
    2 * iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1))
/-- Definitional unfolding of `stabilityCoeffA`. -/
theorem stabilityCoeffA_def (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) :
    stabilityCoeffA N φ yb ℓ = iteratedDeriv 2 φ (atomStrain N yb ℓ) +
      2 * iteratedDeriv 2 φ (atomStrain N yb (ℓ - 1) + atomStrain N yb ℓ) +
      2 * iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) := by rfl
/-- Evaluation of `stabilityCoeffA`. -/
@[simp] theorem stabilityCoeffA_apply (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) :
    stabilityCoeffA N φ yb ℓ = iteratedDeriv 2 φ (atomStrain N yb ℓ) +
      2 * iteratedDeriv 2 φ (atomStrain N yb (ℓ - 1) + atomStrain N yb ℓ) +
      2 * iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) := by rfl
/-- Strain-gradient stability coefficient `B_ℓ(yb) = -φ''(y'_ℓ + y'_{ℓ+1})` (line 1421). -/
def stabilityCoeffB (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) : ℝ :=
  -iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1))
/-- Definitional unfolding of `stabilityCoeffB`. -/
theorem stabilityCoeffB_def (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) :
    stabilityCoeffB N φ yb ℓ = -iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) :=
  by rfl
/-- Evaluation of `stabilityCoeffB`. -/
@[simp] theorem stabilityCoeffB_apply (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) (ℓ : ℤ) :
    stabilityCoeffB N φ yb ℓ = -iteratedDeriv 2 φ (atomStrain N yb ℓ + atomStrain N yb (ℓ + 1)) :=
  by rfl
/-- Atomistic stability constant `A_*(yb) = min_{1 ≤ ℓ ≤ N} A_ℓ(yb)` (`\label{th:stab_lemma}`). -/
def stabilityConst (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) : ℝ :=
  if h : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty then
    (Finset.Icc (1 : ℤ) (N : ℤ)).inf' h (stabilityCoeffA N φ yb) else 0
/-- Definitional unfolding of `stabilityConst`. -/
theorem stabilityConst_def (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) :
    stabilityConst N φ yb = if h : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty then
      (Finset.Icc (1 : ℤ) (N : ℤ)).inf' h (stabilityCoeffA N φ yb) else 0 := by rfl
/-- Pointwise bound `A_*(yb) ≤ A_ℓ(yb)` for every `ℓ ∈ {1, ..., N}`. -/
theorem stabilityConst_le_stabilityCoeffA {N : ℕ} (φ : ℝ → ℝ) (yb : ℤ → ℝ) {ℓ : ℤ}
    (hℓ : ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
    stabilityConst N φ yb ≤ stabilityCoeffA N φ yb ℓ := by
  rw [stabilityConst_def, dite_eq_left ⟨ℓ, hℓ⟩]; exact Finset.inf'_le _ hℓ
/-- Characterization `c ≤ A_*(yb) ↔ ∀ ℓ ∈ {1, ..., N}, c ≤ A_ℓ(yb)` when `0 < N`. -/
theorem le_stabilityConst_iff {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} {yb : ℤ → ℝ} {c : ℝ} :
    c ≤ stabilityConst N φ yb ↔ ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), c ≤ stabilityCoeffA N φ yb ℓ := by
  have hne : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  rw [stabilityConst_def, dite_eq_left hne, Finset.le_inf'_iff]
/-- Attainment of `A_*(yb) = A_ℓ(yb)` at some index `ℓ ∈ {1, ..., N}` when `0 < N`. -/
theorem exists_stabilityCoeffA_eq_stabilityConst {N : ℕ} (hN : 0 < N) (φ : ℝ → ℝ) (yb : ℤ → ℝ) :
    ∃ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), stabilityCoeffA N φ yb ℓ = stabilityConst N φ yb := by
  have hne : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  rw [stabilityConst_def, dite_eq_left hne]
  exact (Finset.exists_mem_eq_inf' hne (stabilityCoeffA N φ yb)).imp fun _ ⟨hℓ, h⟩ ↦ ⟨hℓ, h.symm⟩
/-- Periodic summation-by-parts decomposition of `E''_a(yb)[vb, vb]` (lines 1410–1422). -/
theorem atomHessian_diag_eq_sum_stabilityCoeff {N : ℕ} (hN : 0 < N) (φ : ℝ → ℝ) {yb vb : ℤ → ℝ}
    (hyb : ∀ ℓ : ℤ, atomStrain N yb (ℓ + (N : ℤ)) = atomStrain N yb ℓ)
    (hvb : ∀ ℓ : ℤ, atomStrain N vb (ℓ + (N : ℤ)) = atomStrain N vb ℓ) :
    atomHessian N φ yb vb vb =
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          stabilityCoeffA N φ yb ℓ * (atomStrain N vb ℓ) ^ 2) +
        (atomSpacing N) ^ 3 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          stabilityCoeffB N φ yb ℓ * (atomStrainSecondDiff N vb ℓ) ^ 2 := by
  let sy := atomStrain N yb; let sv := atomStrain N vb; rw [atomHessian_def]
  have hterm : ∀ ℓ : ℤ,
      iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * ((sv ℓ + sv (ℓ + 1)) * (sv ℓ + sv (ℓ + 1))) =
      2 * iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * (sv ℓ) ^ 2 +
        2 * iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * (sv (ℓ + 1)) ^ 2 +
        (atomSpacing N) ^ 2 * (stabilityCoeffB N φ yb ℓ * (atomStrainSecondDiff N vb ℓ) ^ 2) :=
    fun ℓ ↦ by
      dsimp only [sy, sv]; rw [← sq, atomStrain_add_succ_sq hN vb ℓ, stabilityCoeffB_apply]; ring
  dsimp only [sy, sv] at hterm; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift := sum_Icc_shift_add_one hN
    (g := fun m ↦ 2 * iteratedDeriv 2 φ (sy (m - 1) + sy m) * (sv m) ^ 2) fun m ↦ by
      dsimp only [sy, sv]
      rw [show m + (N : ℤ) - 1 = (m - 1) + (N : ℤ) by omega, hyb (m - 1), hyb m, hvb m]
  simp only [sy, sv, add_sub_cancel_right] at hshift
  have hcomb : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), iteratedDeriv 2 φ (sy ℓ) * (sv ℓ * sv ℓ)) +
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), 2 * iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * (sv ℓ) ^ 2) +
      (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), 2 * iteratedDeriv 2 φ (sy (ℓ - 1) + sy ℓ) * (sv ℓ) ^ 2) =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), stabilityCoeffA N φ yb ℓ * (sv ℓ) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [sy, sv]; rw [stabilityCoeffA_apply]; ring
  dsimp only [sy, sv] at hcomb; rw [hshift]
  rw [mul_add, mul_add, ← mul_assoc (atomSpacing N), ← hcomb]; ring
/-- Nonnegativity of `B_ℓ(yb) = -φ''(y'_ℓ + y'_{ℓ+1})` whenever `y'_ℓ, y'_{ℓ+1} ≥ rStar / 2`. -/
theorem stabilityCoeffB_nonneg {N : ℕ} {φ : ℝ → ℝ} {rStar : ℝ} {yb : ℤ → ℝ} {ℓ : ℤ}
    (hφ : IsInteractionPotential φ rStar) (h1 : rStar / 2 ≤ atomStrain N yb ℓ)
    (h2 : rStar / 2 ≤ atomStrain N yb (ℓ + 1)) : 0 ≤ stabilityCoeffB N φ yb ℓ := by
  rw [stabilityCoeffB_apply, neg_nonneg]; exact hφ.iteratedDeriv_two_nonpos (by linarith)
/-- **Lemma 6 (Discrete Atomistic Stability Estimate, `\label{th:stab_lemma}`)**:
`A_*(yb) ‖vb'‖_{ℓ²_ε}^2 ≤ E''_a(yb)[vb, vb]` when `yb` has `N`-periodic strains `≥ rStar / 2`. -/
theorem atomHessian_ge_stabilityConst_mul_normSq {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} {rStar : ℝ}
    (hφ : IsInteractionPotential φ rStar) {yb vb : ℤ → ℝ}
    (hyb_per : ∀ ℓ : ℤ, atomStrain N yb (ℓ + (N : ℤ)) = atomStrain N yb ℓ)
    (hyb_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N yb ℓ)
    (hvb_per : ∀ ℓ : ℤ, atomStrain N vb (ℓ + (N : ℤ)) = atomStrain N vb ℓ) :
    stabilityConst N φ yb * atomL2NormSq N (atomStrain N vb) ≤ atomHessian N φ yb vb vb := by
  rw [atomHessian_diag_eq_sum_stabilityCoeff hN φ hyb_per hvb_per]
  have hB : 0 ≤ (atomSpacing N) ^ 3 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      stabilityCoeffB N φ yb ℓ * (atomStrainSecondDiff N vb ℓ) ^ 2 :=
    mul_nonneg (pow_nonneg (atomSpacing_nonneg N) 3) (Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (stabilityCoeffB_nonneg hφ (hyb_min ℓ) (hyb_min (ℓ + 1))) (sq_nonneg _))
  have hA : stabilityConst N φ yb * atomL2NormSq N (atomStrain N vb) ≤
      atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        stabilityCoeffA N φ yb ℓ * (atomStrain N vb ℓ) ^ 2 := by
    rw [atomL2NormSq_def, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [mul_left_comm (stabilityConst N φ yb) (atomSpacing N)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stabilityConst_le_stabilityCoeffA φ yb hℓ) (sq_nonneg _))
      (atomSpacing_nonneg N)
  linarith
/-- Continuous form of Lemma 6 on any atomistic deformation `y ∈ Y` with strains `≥ rStar / 2`. -/
theorem atomStoredEnergyHessian_ge_stabilityConst_of_deform {N : ℕ} {φ : ℝ → ℝ} {rStar F : ℝ}
    (hφ : IsInteractionPotential φ rStar) {y : ℝ → ℝ} (hy : IsAtomisticDeform N F y)
    (hy_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N y) ℓ)
    {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    stabilityConst N φ (atomVec N y) * (atomH1Norm N v) ^ 2 ≤
      atomStoredEnergyHessian N φ y v v := by
  have hN := hv.pos
  rw [atomStoredEnergyHessian_def, atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, Real.sq_sqrt (by
    rw [atomL2NormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _))]
  exact atomHessian_ge_stabilityConst_mul_normSq hN hφ
    (atomStrain_periodic_of_deform hy) hy_min (atomStrain_periodic_of_periodic hN hv.periodic)
/-- **Lemma 6 (Continuous Projected-QC Stability Estimate, `\label{th:stab_lemma}`)**:
`A_*(J_{U_qc} yb^qc) ‖v‖_{U^{1,2}}^2 ≤ E''_a(J_{U_qc} y_qc)[v, v]` for `y_qc ∈ Y_qc`, `v ∈ U`. -/
theorem atomStoredEnergyHessian_ge_stabilityConst {N : ℕ} {M : QCMesh N} {φ : ℝ → ℝ}
    {rStar F : ℝ} (hφ : IsInteractionPotential φ rStar) {y_qc : ℝ → ℝ}
    (hy_qc : IsQCDeform M F y_qc)
    (hy_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ)
    {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) * (atomH1Norm N v) ^ 2 ≤
      atomStoredEnergyHessian N φ (projDeformQCToAtom N F y_qc) v v :=
  atomStoredEnergyHessian_ge_stabilityConst_of_deform hφ
    (isAtomisticDeform_projDeformQCToAtom hy_qc) hy_min hv

/-! ### 4. Hessian Lipschitz Constant `hessianLipConst` and Lemma 7 -/

/-- Local Lipschitz constant `C_{Lip} = M_3([μ, +∞)) + 8 M_3([2μ, +∞))` (`\label{th:lip_hess}`). -/
def hessianLipConst (φ : ℝ → ℝ) (μ : ℝ) : ℝ :=
  derivSupNorm 3 φ (Ici μ) + 8 * derivSupNorm 3 φ (Ici (2 * μ))
/-- Definitional unfolding of `hessianLipConst`. -/
theorem hessianLipConst_def (φ : ℝ → ℝ) (μ : ℝ) :
    hessianLipConst φ μ = derivSupNorm 3 φ (Ici μ) + 8 * derivSupNorm 3 φ (Ici (2 * μ)) := by rfl
/-- Nonnegativity of `hessianLipConst φ μ`. -/
theorem hessianLipConst_nonneg (φ : ℝ → ℝ) (μ : ℝ) : 0 ≤ hessianLipConst φ μ := by
  rw [hessianLipConst_def]
  linarith [derivSupNorm_nonneg 3 φ (Ici μ), derivSupNorm_nonneg 3 φ (Ici (2 * μ))]
private lemma abs_strain_diff_succ_le_linf {N : ℕ} {db : ℤ → ℝ}
    (hper : ∀ ℓ : ℤ, db (ℓ + (N : ℤ)) = db ℓ) {ℓ : ℤ} (hℓ : ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
    |db (ℓ + 1)| ≤ atomLinfNorm N db := by
  simp only [Finset.mem_Icc] at hℓ; rcases lt_or_eq_of_le hℓ.2 with _ | rfl
  · exact abs_le_atomLinfNorm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · rw [add_comm, hper 1]; exact abs_le_atomLinfNorm (Finset.mem_Icc.mpr ⟨le_rfl, hℓ.1⟩)
private lemma abs_strain_diff_pred_le_linf {N : ℕ} {db : ℤ → ℝ}
    (hper : ∀ ℓ : ℤ, db (ℓ + (N : ℤ)) = db ℓ) {ℓ : ℤ} (hℓ : ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
    |db (ℓ - 1)| ≤ atomLinfNorm N db := by
  simp only [Finset.mem_Icc] at hℓ; rcases eq_or_lt_of_le hℓ.1 with rfl | _
  · rw [sub_self, ← hper 0, zero_add]; exact abs_le_atomLinfNorm (Finset.mem_Icc.mpr ⟨hℓ.2, le_rfl⟩)
  · exact abs_le_atomLinfNorm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
private lemma sum_spacing_abs_mul_le_sqrt {N : ℕ} (f g : ℤ → ℝ) :
    (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (|f ℓ| * |g ℓ|)) ≤
      Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (f ℓ) ^ 2) *
        Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (g ℓ) ^ 2) := by
  have hterm : ∀ ℓ : ℤ, atomSpacing N * (|f ℓ| * |g ℓ|) =
      (Real.sqrt (atomSpacing N) * |f ℓ|) * (Real.sqrt (atomSpacing N) * |g ℓ|) := fun ℓ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (atomSpacing_nonneg N)]
  have hsq : ∀ (h : ℤ → ℝ) (ℓ : ℤ),
      (Real.sqrt (atomSpacing N) * |h ℓ|) ^ 2 = atomSpacing N * (h ℓ) ^ 2 := fun h ℓ ↦ by
    rw [mul_pow, Real.sq_sqrt (atomSpacing_nonneg N), sq_abs]
  simp_rw [hterm]; simpa only [hsq] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc (1 : ℤ) (N : ℤ))
    (fun ℓ ↦ Real.sqrt (atomSpacing N) * |f ℓ|) (fun ℓ ↦ Real.sqrt (atomSpacing N) * |g ℓ|)
private lemma abs_iteratedDeriv_two_pair_sub_le {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici μ)) {yb zb : ℤ → ℝ} {i j : ℤ}
    (hyi : μ ≤ atomStrain N yb i) (hyj : μ ≤ atomStrain N yb j)
    (hzi : μ ≤ atomStrain N zb i) (hzj : μ ≤ atomStrain N zb j)
    (hdi : |atomStrain N yb i - atomStrain N zb i| ≤
      atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ))
    (hdj : |atomStrain N yb j - atomStrain N zb j| ≤
      atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ)) :
    |iteratedDeriv 2 φ (atomStrain N yb i + atomStrain N yb j) -
        iteratedDeriv 2 φ (atomStrain N zb i + atomStrain N zb j)| ≤
      2 * derivSupNorm 3 φ (Ici (2 * μ)) *
        atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ) := by
  have hd : |(atomStrain N yb i + atomStrain N yb j) - (atomStrain N zb i + atomStrain N zb j)| ≤
      2 * atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ) := by
    rw [add_sub_add_comm]; linarith [abs_add_le (atomStrain N yb i - atomStrain N zb i)
      (atomStrain N yb j - atomStrain N zb j)]
  exact ((hφ.abs_iteratedDeriv_two_sub_le (mul_pos two_pos hμ)
    (bddAbove_iteratedDeriv_Ici_two_mul hμ.le hM3) (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left hd (derivSupNorm_nonneg 3 φ _))).trans_eq (by ring)
/-- **Lemma 7 (Local Lipschitz Continuity of the Atomistic Hessian, `\label{th:lip_hess}`)**:
`|E''_a(yb)[vb, wb] - E''_a(zb)[vb, wb]| ≤ C_{Lip} ‖yb' - zb'‖_{ℓ^∞_ε} ‖vb'‖_{ℓ²_ε} ‖wb'‖_{ℓ²_ε}`.
-/
theorem abs_atomHessian_sub_le {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici μ)) {yb zb vb wb : ℤ → ℝ}
    (hyb_per : ∀ ℓ : ℤ, atomStrain N yb (ℓ + (N : ℤ)) = atomStrain N yb ℓ)
    (hzb_per : ∀ ℓ : ℤ, atomStrain N zb (ℓ + (N : ℤ)) = atomStrain N zb ℓ)
    (hyb_min : ∀ ℓ : ℤ, μ ≤ atomStrain N yb ℓ) (hzb_min : ∀ ℓ : ℤ, μ ≤ atomStrain N zb ℓ)
    (hvb_per : ∀ ℓ : ℤ, atomStrain N vb (ℓ + (N : ℤ)) = atomStrain N vb ℓ)
    (hwb_per : ∀ ℓ : ℤ, atomStrain N wb (ℓ + (N : ℤ)) = atomStrain N wb ℓ) :
    |atomHessian N φ yb vb wb - atomHessian N φ zb vb wb| ≤
      hessianLipConst φ μ * atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ) *
        atomL2Norm N (atomStrain N vb) * atomL2Norm N (atomStrain N wb) := by
  let sy := atomStrain N yb; let sz := atomStrain N zb
  let sv := atomStrain N vb; let sw := atomStrain N wb
  let db : ℤ → ℝ := fun ℓ ↦ sy ℓ - sz ℓ
  have hdb_per : ∀ ℓ : ℤ, db (ℓ + (N : ℤ)) = db ℓ := fun ℓ ↦ by
    simp only [db, sy, sz, hyb_per ℓ, hzb_per ℓ]
  rw [atomHessian_def, atomHessian_def, add_sub_add_comm, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (abs_add_le _ _).trans ?_
  have hb1 : |∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N *
      (iteratedDeriv 2 φ (sy ℓ) * (sv ℓ * sw ℓ) - iteratedDeriv 2 φ (sz ℓ) * (sv ℓ * sw ℓ))| ≤
      derivSupNorm 3 φ (Ici μ) * atomLinfNorm N db * atomL2Norm N sv * atomL2Norm N sw := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun ℓ ↦ (derivSupNorm 3 φ (Ici μ) * atomLinfNorm N db) *
        (atomSpacing N * (|sv ℓ| * |sw ℓ|))) fun ℓ hℓ ↦ ?_)).trans ?_
    · rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (atomSpacing_nonneg N)]
      have hlip := (hφ.abs_iteratedDeriv_two_sub_le hμ hM3 (hyb_min ℓ) (hzb_min ℓ)).trans
        (mul_le_mul_of_nonneg_left (abs_le_atomLinfNorm (vb := db) hℓ) (derivSupNorm_nonneg 3 φ _))
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlip (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (atomSpacing_nonneg N)).trans_eq (by ring)
    · rw [← Finset.mul_sum, atomL2Norm_def, atomL2Norm_def, atomL2NormSq_def, atomL2NormSq_def,
        mul_assoc (derivSupNorm 3 φ (Ici μ) * atomLinfNorm N db)]
      exact mul_le_mul_of_nonneg_left (sum_spacing_abs_mul_le_sqrt sv sw)
        (mul_nonneg (derivSupNorm_nonneg 3 φ _) (atomLinfNorm_nonneg N db))
  let pv : ℤ → ℝ := fun ℓ ↦ sv ℓ + sv (ℓ + 1); let pw : ℤ → ℝ := fun ℓ ↦ sw ℓ + sw (ℓ + 1)
  have hsqrt : ∀ {s : ℤ → ℝ}, (∀ ℓ : ℤ, s (ℓ + (N : ℤ)) = s ℓ) →
      Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (s ℓ + s (ℓ + 1)) ^ 2) ≤
        2 * atomL2Norm N s := fun hs ↦ by
    rw [atomL2Norm_def, ← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num]; exact Real.sqrt_le_sqrt (sum_Icc_bond_pair_sq_le hs)
  have hb2 : |∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N *
      (iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) * (pv ℓ * pw ℓ) -
        iteratedDeriv 2 φ (sz ℓ + sz (ℓ + 1)) * (pv ℓ * pw ℓ))| ≤
      8 * derivSupNorm 3 φ (Ici (2 * μ)) * atomLinfNorm N db *
        atomL2Norm N sv * atomL2Norm N sw := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun ℓ ↦ (2 * derivSupNorm 3 φ (Ici (2 * μ)) * atomLinfNorm N db) *
        (atomSpacing N * (|pv ℓ| * |pw ℓ|))) fun ℓ hℓ ↦ ?_)).trans ?_
    · rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (atomSpacing_nonneg N)]
      have hlip := abs_iteratedDeriv_two_pair_sub_le hφ hμ hM3
        (hyb_min ℓ) (hyb_min (ℓ + 1)) (hzb_min ℓ) (hzb_min (ℓ + 1))
        (abs_le_atomLinfNorm (vb := db) hℓ) (abs_strain_diff_succ_le_linf hdb_per hℓ)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlip (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (atomSpacing_nonneg N)).trans_eq (by ring)
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((sum_spacing_abs_mul_le_sqrt pv pw).trans
        (mul_le_mul (hsqrt hvb_per) (hsqrt hwb_per) (Real.sqrt_nonneg _)
          (mul_nonneg zero_le_two (by rw [atomL2Norm_def]; exact Real.sqrt_nonneg _))))
        (mul_nonneg (mul_nonneg zero_le_two (derivSupNorm_nonneg 3 φ _))
          (atomLinfNorm_nonneg N db))).trans_eq (by ring)
  dsimp only [sy, sz, sv, sw, pv, pw] at hb1 hb2; rw [hessianLipConst_def]; linarith
/-- Continuous form of Lemma 7 for `atomStoredEnergyHessian` measured in `atomH1Norm`. -/
theorem abs_atomStoredEnergyHessian_sub_le {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici μ)) {y z v w : ℝ → ℝ}
    (hy_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y) (ℓ + (N : ℤ)) = atomStrain N (atomVec N y) ℓ)
    (hz_per : ∀ ℓ : ℤ, atomStrain N (atomVec N z) (ℓ + (N : ℤ)) = atomStrain N (atomVec N z) ℓ)
    (hy_min : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ)
    (hz_min : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ)
    (hv_per : Function.Periodic v 1) (hw_per : Function.Periodic w 1) :
    |atomStoredEnergyHessian N φ y v w - atomStoredEnergyHessian N φ z v w| ≤
      hessianLipConst φ μ *
        atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y) ℓ - atomStrain N (atomVec N z) ℓ) *
        atomH1Norm N v * atomH1Norm N w := by
  rw [atomStoredEnergyHessian_def, atomStoredEnergyHessian_def, atomH1Norm_eq_atomL2Norm hN v,
    atomH1Norm_eq_atomL2Norm hN w]
  exact abs_atomHessian_sub_le hφ hμ hM3 hy_per hz_per hy_min hz_min
    (atomStrain_periodic_of_periodic hN hv_per) (atomStrain_periodic_of_periodic hN hw_per)
/-- Lipschitz bound `|A_*(yb) - A_*(zb)| ≤ C_{Lip} ‖yb' - zb'‖_{ℓ^∞_ε}` for `stabilityConst`. -/
theorem abs_stabilityConst_sub_le {N : ℕ} {φ : ℝ → ℝ} {rStar μ : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici μ)) {yb zb : ℤ → ℝ}
    (hyb_per : ∀ ℓ : ℤ, atomStrain N yb (ℓ + (N : ℤ)) = atomStrain N yb ℓ)
    (hzb_per : ∀ ℓ : ℤ, atomStrain N zb (ℓ + (N : ℤ)) = atomStrain N zb ℓ)
    (hyb_min : ∀ ℓ : ℤ, μ ≤ atomStrain N yb ℓ) (hzb_min : ∀ ℓ : ℤ, μ ≤ atomStrain N zb ℓ) :
    |stabilityConst N φ yb - stabilityConst N φ zb| ≤
      hessianLipConst φ μ * atomLinfNorm N (fun ℓ ↦ atomStrain N yb ℓ - atomStrain N zb ℓ) := by
  let sy := atomStrain N yb; let sz := atomStrain N zb
  let db : ℤ → ℝ := fun ℓ ↦ sy ℓ - sz ℓ
  have hdb_per : ∀ ℓ : ℤ, db (ℓ + (N : ℤ)) = db ℓ := fun ℓ ↦ by
    simp only [db, sy, sz, hyb_per ℓ, hzb_per ℓ]
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [stabilityConst_def, stabilityConst_def, dite_eq_right (by simp), dite_eq_right (by simp),
      sub_self, abs_zero]
    exact mul_nonneg (hessianLipConst_nonneg φ μ) (atomLinfNorm_nonneg 0 db)
  · have hN := Nat.pos_of_ne_zero hN0
    have hpt : ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |stabilityCoeffA N φ yb ℓ - stabilityCoeffA N φ zb ℓ| ≤
          hessianLipConst φ μ * atomLinfNorm N db := fun ℓ hℓ ↦ by
      let d0 := iteratedDeriv 2 φ (sy ℓ) - iteratedDeriv 2 φ (sz ℓ)
      let d1 := iteratedDeriv 2 φ (sy (ℓ - 1) + sy ℓ) - iteratedDeriv 2 φ (sz (ℓ - 1) + sz ℓ)
      let d2 := iteratedDeriv 2 φ (sy ℓ + sy (ℓ + 1)) - iteratedDeriv 2 φ (sz ℓ + sz (ℓ + 1))
      rw [stabilityCoeffA_apply, stabilityCoeffA_apply,
        show _ - _ = d0 + 2 * d1 + 2 * d2 by simp only [d0, d1, d2, sy, sz]; ring]
      have h0 := (hφ.abs_iteratedDeriv_two_sub_le hμ hM3 (hyb_min ℓ) (hzb_min ℓ)).trans
        (mul_le_mul_of_nonneg_left (abs_le_atomLinfNorm (vb := db) hℓ) (derivSupNorm_nonneg 3 φ _))
      have h1 := abs_iteratedDeriv_two_pair_sub_le hφ hμ hM3
        (hyb_min (ℓ - 1)) (hyb_min ℓ) (hzb_min (ℓ - 1)) (hzb_min ℓ)
        (abs_strain_diff_pred_le_linf hdb_per hℓ) (abs_le_atomLinfNorm (vb := db) hℓ)
      have h2 := abs_iteratedDeriv_two_pair_sub_le hφ hμ hM3
        (hyb_min ℓ) (hyb_min (ℓ + 1)) (hzb_min ℓ) (hzb_min (ℓ + 1))
        (abs_le_atomLinfNorm (vb := db) hℓ) (abs_strain_diff_succ_le_linf hdb_per hℓ)
      have ht1 := abs_add_le (d0 + 2 * d1) (2 * d2); have ht2 := abs_add_le d0 (2 * d1)
      rw [abs_mul 2 d2, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at ht1
      rw [abs_mul 2 d1, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at ht2
      change |d0| ≤ _ at h0; change |d1| ≤ _ at h1; change |d2| ≤ _ at h2
      rw [hessianLipConst_def]; linarith
    change |stabilityConst N φ yb - stabilityConst N φ zb| ≤ hessianLipConst φ μ * atomLinfNorm N db
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · rw [sub_le_comm, le_stabilityConst_iff hN]; intro ℓ hℓ
      linarith [stabilityConst_le_stabilityCoeffA φ yb hℓ, (abs_sub_le_iff.mp (hpt ℓ hℓ)).1]
    · rw [sub_le_comm, le_stabilityConst_iff hN]; intro ℓ hℓ
      linarith [stabilityConst_le_stabilityCoeffA φ zb hℓ, (abs_sub_le_iff.mp (hpt ℓ hℓ)).2]

end Papers.arxiv_1112_5480
end
