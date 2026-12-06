module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanyan Zhu, Hamidou Tembine, Tamer Basar,
   "Evolutionary Games for Multiple Access Control", arXiv:1103.2496 (v1),
   https://arxiv.org/abs/1103.2496. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_1103_2496.StrongEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Equilibrium Selection, Goodman's Jacobian Theorem, and Normalized Equilibria

This module formalizes Section 2.4 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): user Lagrangians on the
maximal face, Karush-Kuhn-Tucker stationarity, normalized multipliers $\zeta^*_i = c / \tau_i$,
Goodman's symmetrized Jacobian theorem for weighted payoff gradients, and uniqueness and existence
of normalized equilibria for strictly concave utilities.

## Main declarations

* `userLagrangian`, `IsKKTNormalizedPoint`, `IsLagrangianGameNash`, `IsNormalizedMultiplier`:
  User Lagrangian $L_i(\alpha, \zeta) = g_i(\alpha_i) - \zeta_i(\sum_k \alpha_k - C_{\mathcal{N}})$,
  KKT stationarity via `DifferentiableAt` and `deriv`, normal-form Lagrangian equilibrium, and
  normalized multipliers $\zeta^*_i = c / \tau_i$.
* `weightedGrad`, `goodmanJacobian`, `macGoodmanJacobian`, `macGoodmanJacobian_eq_goodmanJacobian`,
  `thm_goodman_symm_jacobian_nonpos`, `thm_goodman_symm_jacobian_negDef`,
  `thm_goodman_symm_jacobian_negDef_mac`, `counterexample_goodman_quartic_not_negDef`:
  Weighted gradient $h(\alpha, \zeta)_i = \zeta_i \partial_{\alpha_i} u_i(\alpha)$, its Jacobian
  $G(\alpha, \zeta)$, $C^2$ negative-semidefiniteness and strict negative-definiteness of $G + G^T$,
  separable MAC specialization, and smooth quartic counterexample at vanishing curvature.
* `strictAntiOn_weightedGrad_of_symm_jacobian_negDef`, `strictAnti_weightedGrad_mac`,
  `unique_of_strictAnti_weightedGrad`, `weightedSocialWelfare`,
  `cor_unique_normalizedEquilibrium`, `cor_unique_normalizedEquilibrium_of_differentiable`,
  `cor_existsUnique_normalizedEquilibrium_maximizer`,
  `strictMonoOn_of_monotoneOn_strictConcaveOn`, `pos_deriv_of_monotoneOn_strictConcaveOn`:
  Strict antimonotonicity of $h(\cdot, \zeta)$, Rosen's variational-inequality uniqueness, unique
  weighted welfare maximizer, and strict monotonicity and positive derivatives of utilities.
* `exists_normalizedMultiplier_lagrangianGameNash_of_slack`,
  `exists_normalizedMultiplier_symmetric_awgn`,
  `counterexample_skewed_weights_no_singleSum_lagrangianNash`: KKT normalized multiplier existence
  under slack proper-coalition constraints (including the symmetric AWGN MAC), contrasted with
  boundary proper-coalition activation under skewed weights.

## Source correspondence

* Section 2.4 (lines 347–372 of `ISDG2010v3.tex`,
  `arXiv:1103.2496v1`): `userLagrangian`, `IsKKTNormalizedPoint`, `IsLagrangianGameNash`,
  `IsNormalizedMultiplier`, `weightedGrad`, `goodmanJacobian`, `macGoodmanJacobian`,
  `macGoodmanJacobian_eq_goodmanJacobian`, `thm_goodman_symm_jacobian_nonpos`,
  `thm_goodman_symm_jacobian_negDef`, `thm_goodman_symm_jacobian_negDef_mac`,
  `counterexample_goodman_quartic_not_negDef`,
  `strictAntiOn_weightedGrad_of_symm_jacobian_negDef`, `strictAnti_weightedGrad_mac`,
  `cor_unique_normalizedEquilibrium`, `cor_unique_normalizedEquilibrium_of_differentiable`,
  `cor_existsUnique_normalizedEquilibrium_maximizer`,
  `strictMonoOn_of_monotoneOn_strictConcaveOn`, `pos_deriv_of_monotoneOn_strictConcaveOn`,
  `exists_normalizedMultiplier_lagrangianGameNash_of_slack`,
  `exists_normalizedMultiplier_symmetric_awgn`,
  `counterexample_skewed_weights_no_singleSum_lagrangianNash`.

## Formalization Notes

* In Section 2.4 (Theorem 3 [`subthm`, Sec. 2.4], lines 359–367), smooth strict concavity of
  $u_i$ in $\alpha_i$, convexity in $\alpha_{-i}$, and concavity of $\sum_{i=1}^N \zeta_i u_i$
  ($\zeta_i \ge 0$) imply negative semidefiniteness of $G(\alpha, \zeta) + G(\alpha, \zeta)^T$
  (`thm_goodman_symm_jacobian_nonpos`), whereas strict negative definiteness at $\alpha$ requires
  $\zeta_i > 0$ and $\partial_{\alpha_i}^2 u_i(\alpha) < 0$ (`thm_goodman_symm_jacobian_negDef`);
  for $u_i(\alpha) = -\alpha_i^4$ on $\mathrm{Fin}\,2$ with $\zeta_i = 1$, all stated hypotheses
  hold yet $G(0, \zeta) + G(0, \zeta)^T = 0$ (`counterexample_goodman_quartic_not_negDef`). For
  differentiable strictly concave separable utilities $g_i$ and $\zeta_i > 0$, global strict
  antimonotonicity of $h(\cdot, \zeta)$ holds directly (`strictAnti_weightedGrad_mac`), yielding
  uniqueness via Rosen's variational inequality
  (`cor_unique_normalizedEquilibrium_of_differentiable`).
* In Section 2.4 (lines 353–357 and 369–371), $L_i(\alpha, \zeta) = u_i(\alpha) -
  \zeta_i(\sum_{k=1}^N \alpha_k - C_{\mathcal{N}})$ penalizes only the grand-coalition sum
  constraint. Uniqueness (`cor_unique_normalizedEquilibrium`) and unique existence of the weighted
  welfare maximizer on $\mathrm{Face}_{\max}(\mathcal{C})$
  (`cor_existsUnique_normalizedEquilibrium_maximizer`) hold for all $\tau_i > 0$, whereas existence
  of $\zeta^*_i = c / \tau_i$ realizing an equilibrium of $\Gamma(\zeta^*)$ requires inactive
  proper-coalition constraints (`exists_normalizedMultiplier_lagrangianGameNash_of_slack`,
  `exists_normalizedMultiplier_symmetric_awgn`); for $\tau = (1, 100, 100)$ in the symmetric
  three-user AWGN MAC with $P_i = 25, h_i = 1, \sigma_0^2 = 1/10$ and $g_i(x) = \sqrt{x + 1}$, no
  single-sum normalized Lagrangian equilibrium exists
  (`counterexample_skewed_weights_no_singleSum_lagrangianNash`).
-/

public section

namespace Papers.arxiv_1103_2496

open scoped BigOperators Matrix Topology ContDiff

/-! ### Selection of Pure Equilibria, Goodman's Theorem, and Normalized Equilibrium -/

section EquilibriumSelection

variable {ι : Type*}

private lemma sum_univ_update_eq [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) (x : ℝ) :
    ∑ k : ι, Function.update α i x k = (∑ k : ι, α k) + (x - α i) := by
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ α (Finset.mem_univ i), Function.update_self]
  have herase :
      ∑ k ∈ Finset.univ.erase i, Function.update α i x k = ∑ k ∈ Finset.univ.erase i, α k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) x α
  rw [herase]; ring

/-- User $i$'s Lagrangian $L_i(\alpha, \zeta) = g_i(\alpha_i) - \zeta_i (\sum_k \alpha_k -
C_{\mathcal{N}})$ for constrained utility maximization on the maximal face
$\sum_{k \in \mathcal{N}} \alpha_k = C_{\mathcal{N}}$. -/
def userLagrangian [Fintype ι] (C_univ : ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (i : ι) (α : ι → ℝ) : ℝ :=
  g i (α i) - ζ i * (∑ k : ι, α k - C_univ)

theorem userLagrangian_def [Fintype ι]
    (C_univ : ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (i : ι) (α : ι → ℝ) :
    userLagrangian C_univ g ζ i α = g i (α i) - ζ i * (∑ k : ι, α k - C_univ) :=
  by rfl

/-- Partial derivative of user $i$'s Lagrangian $L_i(\alpha, \zeta)$ with respect to $\alpha_i$:
if $g_i$ has derivative $d$ at $\alpha_i$, then $x \mapsto L_i((x, \alpha_{-i}), \zeta)$ has
derivative $d - \zeta_i$ at $\alpha_i$. -/
theorem hasDerivAt_userLagrangian_update [Fintype ι] [DecidableEq ι]
    {C_univ : ℝ} {g : ι → ℝ → ℝ} {ζ : ι → ℝ} {i : ι} {α : ι → ℝ} {d : ℝ}
    (hg : HasDerivAt (g i) d (α i)) :
    HasDerivAt (fun x ↦ userLagrangian C_univ g ζ i (Function.update α i x)) (d - ζ i) (α i) := by
  have hfn : (fun x ↦ userLagrangian C_univ g ζ i (Function.update α i x)) =
      fun x ↦ g i x - ζ i * (x + ((∑ k : ι, α k) - α i - C_univ)) := by
    ext x; rw [userLagrangian_def, Function.update_self, sum_univ_update_eq]; ring
  rw [hfn]
  exact hg.sub (by simpa using ((hasDerivAt_id (α i)).add_const _).const_mul (ζ i))

/-- Karush-Kuhn-Tucker stationarity and feasibility conditions on the maximal face
$\mathrm{Face}_{\max}(\mathcal{C})$: $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$, each utility
$g_i$ is differentiable at $\alpha_i$, and $\mathrm{deriv}\,(g_i)(\alpha_i) = \zeta_i$ for all
$i \in \mathcal{N}$. -/
def IsKKTNormalizedPoint [Fintype ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ maxFace C ∧ (∀ i : ι, DifferentiableAt ℝ (g i) (α i)) ∧ ∀ i : ι, deriv (g i) (α i) = ζ i

theorem isKKTNormalizedPoint_def [Fintype ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (α : ι → ℝ) :
    IsKKTNormalizedPoint C g ζ α =
      (α ∈ maxFace C ∧ (∀ i : ι, DifferentiableAt ℝ (g i) (α i)) ∧
        ∀ i : ι, deriv (g i) (α i) = ζ i) := by rfl

@[simp, grind =]
theorem isKKTNormalizedPoint_iff [Fintype ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {ζ : ι → ℝ} {α : ι → ℝ} :
    IsKKTNormalizedPoint C g ζ α ↔
      α ∈ maxFace C ∧ (∀ i : ι, DifferentiableAt ℝ (g i) (α i)) ∧
        ∀ i : ι, deriv (g i) (α i) = ζ i := by exact Iff.rfl

/-- A rate profile $\alpha$ is an equilibrium of the Lagrangian normal-form game $\Gamma(\zeta)$ on
$\mathrm{Face}_{\max}(\mathcal{C})$ if $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ and each user
$i$ maximizes $x \mapsto L_i((x, \alpha_{-i}), \zeta)$ over $[0, C_{\{i\}}]$. -/
def IsLagrangianGameNash [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (α : ι → ℝ) : Prop :=
  α ∈ maxFace C ∧
    ∀ i : ι, ∀ x ∈ Set.Icc 0 (C {i}),
      userLagrangian (C Finset.univ) g ζ i (Function.update α i x) ≤
        userLagrangian (C Finset.univ) g ζ i α

theorem isLagrangianGameNash_def [Fintype ι] [DecidableEq ι]
    (C : Finset ι → ℝ) (g : ι → ℝ → ℝ) (ζ : ι → ℝ) (α : ι → ℝ) :
    IsLagrangianGameNash C g ζ α =
      (α ∈ maxFace C ∧ ∀ i : ι, ∀ x ∈ Set.Icc 0 (C {i}),
        userLagrangian (C Finset.univ) g ζ i (Function.update α i x) ≤
          userLagrangian (C Finset.univ) g ζ i α) := by rfl

@[simp, grind =]
theorem isLagrangianGameNash_iff [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {ζ : ι → ℝ} {α : ι → ℝ} :
    IsLagrangianGameNash C g ζ α ↔
      α ∈ maxFace C ∧ ∀ i : ι, ∀ x ∈ Set.Icc 0 (C {i}),
        userLagrangian (C Finset.univ) g ζ i (Function.update α i x) ≤
          userLagrangian (C Finset.univ) g ζ i α := by exact Iff.rfl

/-- Rosen's normalized multiplier condition $\zeta^*_i = c / \tau_i$ with $c > 0$ and
$\tau_i > 0$ for all $i \in \mathcal{N}$. -/
def IsNormalizedMultiplier (ζ : ι → ℝ) (c : ℝ) (τ : ι → ℝ) : Prop :=
  0 < c ∧ (∀ i, 0 < τ i) ∧ ∀ i, ζ i = c / τ i

theorem isNormalizedMultiplier_def (ζ : ι → ℝ) (c : ℝ) (τ : ι → ℝ) :
    IsNormalizedMultiplier ζ c τ = (0 < c ∧ (∀ i, 0 < τ i) ∧ ∀ i, ζ i = c / τ i) := by rfl

@[simp, grind =]
theorem isNormalizedMultiplier_iff {ζ : ι → ℝ} {c : ℝ} {τ : ι → ℝ} :
    IsNormalizedMultiplier ζ c τ ↔ 0 < c ∧ (∀ i, 0 < τ i) ∧ ∀ i, ζ i = c / τ i := by exact Iff.rfl

theorem pos_of_isNormalizedMultiplier {ζ : ι → ℝ} {c : ℝ} {τ : ι → ℝ}
    (hζ : IsNormalizedMultiplier ζ c τ) (i : ι) : 0 < ζ i := by
  rw [hζ.2.2 i]; exact div_pos hζ.1 (hζ.2.1 i)

private lemma concaveOn_le_add_mul_sub_of_hasDerivAt_set {S : Set ℝ} {f : ℝ → ℝ} {x y d : ℝ}
    (hconc : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f d x) :
    f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hslope := hconc.slope_le_of_hasDerivAt hx hy hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hslope; linarith
  · simp
  · have hslope := hconc.le_slope_of_hasDerivAt hy hx hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hslope; linarith

/-- Every KKT point $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ with differentiable concave
utilities $g_i$ on $[0, C_{\{i\}}]$ satisfying $\mathrm{deriv}\,(g_i)(\alpha_i) = \zeta_i$ is an
equilibrium of the Lagrangian normal-form game $\Gamma(\zeta)$. -/
theorem isLagrangianGameNash_of_isKKTNormalizedPoint [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (hkkt : IsKKTNormalizedPoint C g ζ α) (hconc : ∀ i, ConcaveOn ℝ (Set.Icc 0 (C {i})) (g i)) :
    IsLagrangianGameNash C g ζ α := by
  refine ⟨hkkt.1, fun i x hx ↦ ?_⟩
  have hαi_mem : α i ∈ Set.Icc 0 (C {i}) :=
    ⟨hkkt.1.1.1 i, le_singleton_of_mem_capacityRegion hkkt.1.1 i⟩
  have hfirst := concaveOn_le_add_mul_sub_of_hasDerivAt_set (hconc i) hαi_mem hx
    (hkkt.2.1 i).hasDerivAt
  rw [userLagrangian_def, userLagrangian_def, Function.update_self, sum_univ_update_eq,
    hkkt.1.2, ← hkkt.2.2 i]; linarith

/-- The weighted gradient map $h(\alpha, \zeta)_i = \zeta_i \frac{\partial u_i}{\partial \alpha_i}
(\alpha)$ associated with player payoff functions $u_i : (\iota \to \mathbb{R}) \to \mathbb{R}$ and
weights $\zeta : \iota \to \mathbb{R}$. -/
noncomputable def weightedGrad [DecidableEq ι]
    (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) : ι → ℝ :=
  fun i ↦ ζ i * deriv (fun x ↦ u i (Function.update α i x)) (α i)

theorem weightedGrad_def [DecidableEq ι] (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) :
    weightedGrad ζ u α = fun i ↦ ζ i * deriv (fun x ↦ u i (Function.update α i x)) (α i) := by rfl

@[simp, grind =]
theorem weightedGrad_apply [DecidableEq ι] (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) (i : ι) :
    weightedGrad ζ u α i = ζ i * deriv (fun x ↦ u i (Function.update α i x)) (α i) := by rfl

theorem weightedGrad_mac_apply [DecidableEq ι] (ζ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) (i : ι) :
    weightedGrad ζ (fun k β ↦ g k (β k)) α i = ζ i * deriv (g i) (α i) := by simp

/-- The Jacobian matrix $G(\alpha, \zeta)_{i, j} = \frac{\partial}{\partial \alpha_j}
h(\alpha, \zeta)_i$ of the weighted gradient map $h(\alpha, \zeta)$ with respect to $\alpha$. -/
noncomputable def goodmanJacobian [DecidableEq ι]
    (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ deriv (fun y ↦ weightedGrad ζ u (Function.update α j y) i) (α j)

theorem goodmanJacobian_def [DecidableEq ι] (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) :
    goodmanJacobian ζ u α =
      Matrix.of fun i j ↦ deriv (fun y ↦ weightedGrad ζ u (Function.update α j y) i) (α j) := by rfl

@[simp, grind =]
theorem goodmanJacobian_apply [DecidableEq ι]
    (ζ : ι → ℝ) (u : ι → (ι → ℝ) → ℝ) (α : ι → ℝ) (i j : ι) :
    goodmanJacobian ζ u α i j =
      deriv (fun y ↦ weightedGrad ζ u (Function.update α j y) i) (α j) := by rfl

/-- For separable multiple access channel payoffs $u_i(\alpha) = g_i(\alpha_i)$, the Jacobian matrix
$G(\alpha, \zeta)$ of $h(\alpha, \zeta)$ is the diagonal matrix
$\mathrm{diag}(\zeta_i g''_i(\alpha_i))$. -/
noncomputable def macGoodmanJacobian [DecidableEq ι]
    (ζ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ ζ i * deriv (deriv (g i)) (α i)

theorem macGoodmanJacobian_def [DecidableEq ι] (ζ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    macGoodmanJacobian ζ g α = Matrix.diagonal fun i ↦ ζ i * deriv (deriv (g i)) (α i) := by rfl

/-- For separable payoffs $u_i(\alpha) = g_i(\alpha_i)$, the general Jacobian `goodmanJacobian`
coincides with the diagonal matrix `macGoodmanJacobian`. -/
theorem macGoodmanJacobian_eq_goodmanJacobian [DecidableEq ι]
    (ζ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    goodmanJacobian ζ (fun i β ↦ g i (β i)) α = macGoodmanJacobian ζ g α := by
  ext i j
  simp only [goodmanJacobian_apply, weightedGrad_mac_apply, macGoodmanJacobian_def]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hij, Function.update_of_ne hij]

private lemma update_eq_add_sub_smul_single [DecidableEq ι] (α : ι → ℝ) (j : ι) (x : ℝ) :
    Function.update α j x = α + (x - α j) • Pi.single j (1 : ℝ) := by
  ext k; by_cases hkj : k = j <;> simp [hkj]

private lemma differentiable_of_contDiff_two [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable two_ne_zero

private lemma differentiable_fderiv_of_contDiff_two [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) :=
  fun x ↦ ((hf.contDiffAt (x := x)).fderiv_right
    (m := 1) (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero

private lemma symm_snd_fderiv_of_contDiff_two [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (α v w : ι → ℝ) :
    fderiv ℝ (fderiv ℝ f) α v w = fderiv ℝ (fderiv ℝ f) α w v :=
  (hf.contDiffAt (x := α)).isSymmSndFDerivAt (by simp) v w

private lemma hasDerivAt_line_of_contDiff_two [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (α v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (α + s • v)) (fderiv ℝ f (α + t • v) v) t :=
  (differentiable_of_contDiff_two hf (α + t • v)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const v).const_add α)

private lemma hasDerivAt_fderiv_line_of_contDiff_two [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (α v w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (α + s • v) w)
      (fderiv ℝ (fderiv ℝ f) (α + t • v) v w) t :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t <|
    (differentiable_fderiv_of_contDiff_two hf (α + t • v)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add α)

private lemma deriv_update_eq_fderiv_single [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (β : ι → ℝ) (j : ι) :
    deriv (fun x : ℝ ↦ f (Function.update β j x)) (β j) = fderiv ℝ f β (Pi.single j 1) := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - β j) 1 (β j) := by
    simpa using (hasDerivAt_id (β j)).sub_const (β j)
  have h0 : HasDerivAt (fun s : ℝ ↦ f (β + s • Pi.single j 1))
      (fderiv ℝ f β (Pi.single j 1)) ((fun x : ℝ ↦ x - β j) (β j)) := by
    simpa using hasDerivAt_line_of_contDiff_two hf β (Pi.single j 1) 0
  rw [show (fun x : ℝ ↦ f (Function.update β j x)) =
      (fun s : ℝ ↦ f (β + s • Pi.single j 1)) ∘ fun x : ℝ ↦ x - β j by
    ext x; simp [update_eq_add_sub_smul_single]]
  simpa using (HasDerivAt.comp (h := fun x : ℝ ↦ x - β j) (β j) h0 hsub).deriv

private lemma deriv_fderiv_update_eq_snd_fderiv [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (α : ι → ℝ) (j i : ι) :
    deriv (fun y : ℝ ↦ fderiv ℝ f (Function.update α j y) (Pi.single i 1)) (α j) =
      fderiv ℝ (fderiv ℝ f) α (Pi.single j 1) (Pi.single i 1) := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - α j) 1 (α j) := by
    simpa using (hasDerivAt_id (α j)).sub_const (α j)
  have h0 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (α + s • Pi.single j 1) (Pi.single i 1))
      (fderiv ℝ (fderiv ℝ f) α (Pi.single j 1) (Pi.single i 1))
      ((fun y : ℝ ↦ y - α j) (α j)) := by
    simpa using hasDerivAt_fderiv_line_of_contDiff_two hf α (Pi.single j 1) (Pi.single i 1) 0
  rw [show (fun y : ℝ ↦ fderiv ℝ f (Function.update α j y) (Pi.single i 1)) =
      (fun s : ℝ ↦ fderiv ℝ f (α + s • Pi.single j 1) (Pi.single i 1)) ∘ fun y : ℝ ↦ y - α j by
    ext y; simp [update_eq_add_sub_smul_single]]
  simpa using (HasDerivAt.comp (h := fun y : ℝ ↦ y - α j) (α j) h0 hsub).deriv

private lemma deriv_deriv_update_self_eq_snd_fderiv [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (α : ι → ℝ) (i : ι) :
    deriv (deriv fun x : ℝ ↦ f (Function.update α i x)) (α i) =
      fderiv ℝ (fderiv ℝ f) α (Pi.single i 1) (Pi.single i 1) := by
  have hfn : deriv (fun x : ℝ ↦ f (Function.update α i x)) =
      fun x : ℝ ↦ fderiv ℝ f (Function.update α i x) (Pi.single i 1) := by
    ext x
    have hupd : (fun z : ℝ ↦ f (Function.update α i z)) =
        fun z : ℝ ↦ f (Function.update (Function.update α i x) i z) := by ext z; simp
    rw [hupd, ← deriv_update_eq_fderiv_single hf (Function.update α i x) i, Function.update_self]
  rw [hfn, deriv_fderiv_update_eq_snd_fderiv hf α i i]

private lemma goodmanJacobian_eq_mul_snd_fderiv [Fintype ι] [DecidableEq ι]
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ} (h_smooth : ∀ i, ContDiff ℝ 2 (u i))
    (α : ι → ℝ) (i j : ι) :
    goodmanJacobian ζ u α i j =
      ζ i * fderiv ℝ (fderiv ℝ (u i)) α (Pi.single i 1) (Pi.single j 1) := by
  rw [goodmanJacobian_apply]
  have hfn : (fun y : ℝ ↦ weightedGrad ζ u (Function.update α j y) i) =
      fun y : ℝ ↦ ζ i * fderiv ℝ (u i) (Function.update α j y) (Pi.single i 1) := by
    ext y
    rw [weightedGrad_apply, deriv_update_eq_fderiv_single (h_smooth i) (Function.update α j y) i]
  have hconst :
      deriv (fun y : ℝ ↦ ζ i * fderiv ℝ (u i) (Function.update α j y) (Pi.single i 1)) (α j) =
        ζ i * deriv (fun y : ℝ ↦ fderiv ℝ (u i) (Function.update α j y) (Pi.single i 1)) (α j) := by
    simp [← smul_eq_mul, deriv_fun_const_smul_field]
  rw [hfn, hconst, deriv_fderiv_update_eq_snd_fderiv (h_smooth i) α j i,
    symm_snd_fderiv_of_contDiff_two (h_smooth i) α (Pi.single j 1) (Pi.single i 1)]

private lemma clm_apply_eq_sum_single [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ j : ι, v j * L (Pi.single j 1) := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

private lemma second_deriv_nonneg_of_convexOn_univ {φ φ' : ℝ → ℝ} {d₂ : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hφ' : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hd₂ : HasDerivAt φ' d₂ 0) : 0 ≤ d₂ := by
  have hmono : Monotone φ' := by
    rw [← monotoneOn_univ, ← show deriv φ = φ' from funext fun t ↦ (hφ' t).deriv]
    exact hconv.monotoneOn_deriv fun t _ ↦ (hφ' t).differentiableAt
  rw [← hd₂.deriv]; exact hmono.deriv_nonneg

private lemma second_deriv_nonpos_of_concaveOn_univ {φ φ' : ℝ → ℝ} {d₂ : ℝ}
    (hconc : ConcaveOn ℝ Set.univ φ) (hφ' : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hd₂ : HasDerivAt φ' d₂ 0) : d₂ ≤ 0 := by
  have hanti : Antitone φ' := by
    rw [← antitoneOn_univ, ← show deriv φ = φ' from funext fun t ↦ (hφ' t).deriv]
    exact hconc.antitoneOn_deriv fun t _ ↦ (hφ' t).differentiableAt
  rw [← hd₂.deriv]; exact hanti.deriv_nonpos

private lemma snd_fderiv_self_nonpos_of_concaveOn [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {α : ι → ℝ} {i : ι} (hf : ContDiff ℝ 2 f)
    (hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ f (Function.update α i x))) :
    fderiv ℝ (fderiv ℝ f) α (Pi.single i 1) (Pi.single i 1) ≤ 0 := by
  have hconc_line : ConcaveOn ℝ Set.univ (fun t : ℝ ↦ f (α + t • Pi.single i (1 : ℝ))) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩; dsimp only
    have hlin : ∀ t : ℝ, α + t • Pi.single i (1 : ℝ) = Function.update α i (α i + t) := fun t ↦ by
      rw [update_eq_add_sub_smul_single α i (α i + t), add_sub_cancel_left]
    have hcomb : α i + (a • t₁ + b • t₂) = a • (α i + t₁) + b • (α i + t₂) := by
      simp only [smul_eq_mul]; linear_combination -α i * hab
    rw [hlin t₁, hlin t₂, hlin (a • t₁ + b • t₂), hcomb]
    exact hconc.2 trivial trivial ha hb hab
  have hd₂ := hasDerivAt_fderiv_line_of_contDiff_two hf α (Pi.single i 1) (Pi.single i 1) 0
  rw [zero_smul, add_zero] at hd₂
  exact second_deriv_nonpos_of_concaveOn_univ hconc_line
    (hasDerivAt_line_of_contDiff_two hf α (Pi.single i 1)) hd₂

private lemma snd_fderiv_others_nonneg_of_convexOn [Fintype ι]
    {f : (ι → ℝ) → ℝ} {α w : ι → ℝ} {i : ι} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ {β : ι → ℝ | β i = α i} f) (hw : w i = 0) :
    0 ≤ fderiv ℝ (fderiv ℝ f) α w w := by
  have hmem : ∀ t : ℝ, α + t • w ∈ {β : ι → ℝ | β i = α i} := fun t ↦ by
    rw [Set.mem_ofPred]; simp [hw]
  have hconv_line : ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (α + t • w)) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩; dsimp only
    rw [show α + (a • t₁ + b • t₂) • w = a • (α + t₁ • w) + b • (α + t₂ • w) by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -(α k) * hab]
    exact hconv.2 (hmem t₁) (hmem t₂) ha hb hab
  have hd₂ := hasDerivAt_fderiv_line_of_contDiff_two hf α w w 0
  rw [zero_smul, add_zero] at hd₂
  exact second_deriv_nonneg_of_convexOn_univ hconv_line (hasDerivAt_line_of_contDiff_two hf α w) hd₂

private lemma weighted_snd_fderiv_nonpos_of_concaveOn [Fintype ι]
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ} (h_smooth : ∀ i, ContDiff ℝ 2 (u i))
    (h_weighted : ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : ι, ζ i * u i β)) (α v : ι → ℝ) :
    ∑ i : ι, ζ i * fderiv ℝ (fderiv ℝ (u i)) α v v ≤ 0 := by
  have hconc_line : ConcaveOn ℝ Set.univ (fun t : ℝ ↦ ∑ i : ι, ζ i * u i (α + t • v)) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩; dsimp only
    rw [show α + (a • t₁ + b • t₂) • v = a • (α + t₁ • v) + b • (α + t₂ • v) by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -(α k) * hab]
    exact h_weighted.2 trivial trivial ha hb hab
  have hφ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∑ i : ι, ζ i * u i (α + s • v))
      (∑ i : ι, ζ i * fderiv ℝ (u i) (α + t • v) v) t := fun t ↦
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_line_of_contDiff_two (h_smooth i) α v t).const_mul (ζ i)
  have hd₂ : HasDerivAt (fun s : ℝ ↦ ∑ i : ι, ζ i * fderiv ℝ (u i) (α + s • v) v)
      (∑ i : ι, ζ i * fderiv ℝ (fderiv ℝ (u i)) α v v) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hi := hasDerivAt_fderiv_line_of_contDiff_two (h_smooth i) α v v 0
      rw [zero_smul, add_zero] at hi; exact hi.const_mul (ζ i)
  exact second_deriv_nonpos_of_concaveOn_univ hconc_line hφ' hd₂

private lemma quad_add_transpose_eq_two_mul [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, v i * (M + M.transpose) i j * v j) =
      2 * ∑ i : ι, ∑ j : ι, v i * M i j * v j := by
  have h1 : (∑ i : ι, ∑ j : ι, v i * (M + M.transpose) i j * v j) =
      (∑ i : ι, ∑ j : ι, v i * M i j * v j) + ∑ i : ι, ∑ j : ι, v i * M j i * v j := by
    simp_rw [Matrix.add_apply, Matrix.transpose_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have h2 : (∑ i : ι, ∑ j : ι, v i * M j i * v j) = ∑ i : ι, ∑ j : ι, v i * M i j * v j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma symm_goodmanJacobian_quad_eq [Fintype ι] [DecidableEq ι]
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (h_smooth : ∀ i, ContDiff ℝ 2 (u i)) (v : ι → ℝ) :
    (∑ i : ι, ∑ j : ι,
      v i * (goodmanJacobian ζ u α + (goodmanJacobian ζ u α).transpose) i j * v j) =
      (∑ k : ι, ζ k * fderiv ℝ (fderiv ℝ (u k)) α v v) +
        (∑ k : ι, ζ k * (v k ^ 2 *
          fderiv ℝ (fderiv ℝ (u k)) α (Pi.single k 1) (Pi.single k 1))) -
        ∑ k : ι, ζ k *
          fderiv ℝ (fderiv ℝ (u k)) α (Function.update v k 0) (Function.update v k 0) := by
  rw [quad_add_transpose_eq_two_mul (goodmanJacobian ζ u α) v, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let B := fderiv ℝ (fderiv ℝ (u k)) α
  let w : ι → ℝ := Function.update v k 0
  let e : ι → ℝ := Pi.single k 1
  have hrow : ∑ j : ι, v k * goodmanJacobian ζ u α k j * v j = ζ k * (v k * B e v) := by
    rw [clm_apply_eq_sum_single (B e) v, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [goodmanJacobian_eq_mul_snd_fderiv h_smooth α k j]; dsimp [B, e]; ring
  have hvw : v = w + v k • e := by ext m; by_cases hmk : m = k <;> simp [w, e, hmk]
  have hBvv : B v v = B w w + v k * B w e + v k * B e w + v k ^ 2 * B e e := by
    conv_lhs => rw [hvw]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hBev : B e v = B e w + v k * B e e := by
    conv_lhs => rw [hvw]
    simp only [map_add, map_smul, smul_eq_mul]
  have hsymm : B w e = B e w := symm_snd_fderiv_of_contDiff_two (h_smooth k) α w e
  rw [hrow]; dsimp only [B, w, e] at hBvv hBev hsymm ⊢
  linear_combination ζ k * (2 * v k * hBev - hBvv - v k * hsymm)

/-- Goodman's symmetrized Jacobian theorem under $C^2$ concavity and convexity: if each payoff
$u_i : (\iota \to \mathbb{R}) \to \mathbb{R}$ is $C^2$, concave in own strategy $\alpha_i$ at
$\alpha$, and convex on the opponent slice $\{\beta \mid \beta_i = \alpha_i\}$, and for nonnegative
weights $\zeta_i \ge 0$ the weighted sum $\sum_i \zeta_i u_i$ is concave, then the symmetric matrix
$G(\alpha, \zeta) + G(\alpha, \zeta)^T$ is negative semidefinite:
$v^T (G(\alpha, \zeta) + G(\alpha, \zeta)^T) v \le 0$ for every $v : \iota \to \mathbb{R}$. -/
theorem thm_goodman_symm_jacobian_nonpos [Fintype ι] [DecidableEq ι]
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (h_smooth : ∀ i, ContDiff ℝ 2 (u i))
    (h_concave_self : ∀ i, ConcaveOn ℝ Set.univ (fun x ↦ u i (Function.update α i x)))
    (h_convex_others : ∀ i, ConvexOn ℝ {β : ι → ℝ | β i = α i} (u i))
    (hζ_nonneg : ∀ i, 0 ≤ ζ i)
    (h_weighted_concave : ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : ι, ζ i * u i β))
    (v : ι → ℝ) :
    ∑ i : ι, ∑ j : ι,
      v i * (goodmanJacobian ζ u α + (goodmanJacobian ζ u α).transpose) i j * v j ≤ 0 := by
  rw [symm_goodmanJacobian_quad_eq h_smooth v]
  have hterm1 := weighted_snd_fderiv_nonpos_of_concaveOn h_smooth h_weighted_concave α v
  have hterm2 : ∑ k : ι, ζ k * (v k ^ 2 *
      fderiv ℝ (fderiv ℝ (u k)) α (Pi.single k 1) (Pi.single k 1)) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hζ_nonneg k)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v k))
        (snd_fderiv_self_nonpos_of_concaveOn (h_smooth k) (h_concave_self k)))
  have hterm3 : 0 ≤ ∑ k : ι, ζ k *
      fderiv ℝ (fderiv ℝ (u k)) α (Function.update v k 0) (Function.update v k 0) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hζ_nonneg k)
      (snd_fderiv_others_nonneg_of_convexOn (h_smooth k) (h_convex_others k)
        (Function.update_self k 0 v))
  linarith

/-- Goodman's strict negative-definiteness theorem: if each payoff
$u_i : (\iota \to \mathbb{R}) \to \mathbb{R}$ is $C^2$, has strictly negative own second partial
derivative $\frac{\partial^2 u_i}{\partial \alpha_i^2}(\alpha) < 0$, and is convex on the opponent
slice $\{\beta \mid \beta_i = \alpha_i\}$, and for strictly positive weights $\zeta_i > 0$ the
weighted sum $\sum_i \zeta_i u_i$ is concave, then $G(\alpha, \zeta) + G(\alpha, \zeta)^T$ is
strictly negative definite: $v^T (G(\alpha, \zeta) + G(\alpha, \zeta)^T) v < 0$ for every
$v \ne 0$. -/
theorem thm_goodman_symm_jacobian_negDef [Fintype ι] [DecidableEq ι]
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ} {α : ι → ℝ}
    (h_smooth : ∀ i, ContDiff ℝ 2 (u i))
    (hζ_pos : ∀ i, 0 < ζ i)
    (h_neg_self : ∀ i, deriv (deriv fun x ↦ u i (Function.update α i x)) (α i) < 0)
    (h_convex_others : ∀ i, ConvexOn ℝ {β : ι → ℝ | β i = α i} (u i))
    (h_weighted_concave : ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : ι, ζ i * u i β))
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∑ i : ι, ∑ j : ι,
      v i * (goodmanJacobian ζ u α + (goodmanJacobian ζ u α).transpose) i j * v j < 0 := by
  rw [symm_goodmanJacobian_quad_eq h_smooth v]
  have hterm1 := weighted_snd_fderiv_nonpos_of_concaveOn h_smooth h_weighted_concave α v
  have hterm3 : 0 ≤ ∑ k : ι, ζ k *
      fderiv ℝ (fderiv ℝ (u k)) α (Function.update v k 0) (Function.update v k 0) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hζ_pos k).le
      (snd_fderiv_others_nonneg_of_convexOn (h_smooth k) (h_convex_others k)
        (Function.update_self k 0 v))
  rcases Function.ne_iff.mp hv with ⟨k₀, hk₀⟩
  have hself_neg : ∀ k,
      fderiv ℝ (fderiv ℝ (u k)) α (Pi.single k 1) (Pi.single k 1) < 0 := fun k ↦ by
    rw [← deriv_deriv_update_self_eq_snd_fderiv (h_smooth k) α k]; exact h_neg_self k
  have hterm2 : ∑ k : ι, ζ k * (v k ^ 2 *
      fderiv ℝ (fderiv ℝ (u k)) α (Pi.single k 1) (Pi.single k 1)) < 0 :=
    Finset.sum_neg'
      (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hζ_pos k).le
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v k)) (hself_neg k).le))
      ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg (hζ_pos k₀)
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hk₀) (hself_neg k₀))⟩
  linarith

/-- For separable MAC utilities $u_i(\alpha) = g_i(\alpha_i)$ with positive multipliers
$\zeta_i > 0$ and strictly negative second derivatives $\mathrm{deriv}\,(\mathrm{deriv}\,(g_i))
(\alpha_i) < 0$, the symmetric matrix $G(\alpha, \zeta) + G(\alpha, \zeta)^T =
\mathrm{diag}(2 \zeta_i g''_i(\alpha_i))$ satisfies
$v^T (G + G^T) v = 2 \sum_i \zeta_i g''_i(\alpha_i) v_i^2 < 0$ for every nonzero $v \ne 0$. -/
theorem thm_goodman_symm_jacobian_negDef_mac [Fintype ι] [DecidableEq ι]
    {ζ : ι → ℝ} {g : ι → ℝ → ℝ} {α : ι → ℝ}
    (hζ_pos : ∀ i, 0 < ζ i) (hg''_neg : ∀ i, deriv (deriv (g i)) (α i) < 0)
    {v : ι → ℝ} (hv : v ≠ 0) :
    (∑ i : ι, ∑ j : ι,
      v i * (macGoodmanJacobian ζ g α + (macGoodmanJacobian ζ g α).transpose) i j * v j) =
        2 * (∑ i : ι, ζ i * deriv (deriv (g i)) (α i) * v i ^ 2) ∧
      (∑ i : ι, ∑ j : ι,
        v i * (macGoodmanJacobian ζ g α + (macGoodmanJacobian ζ g α).transpose) i j * v j) < 0 := by
  have hquad : (∑ i : ι, ∑ j : ι,
      v i * (macGoodmanJacobian ζ g α + (macGoodmanJacobian ζ g α).transpose) i j * v j) =
        2 * (∑ i : ι, ζ i * deriv (deriv (g i)) (α i) * v i ^ 2) := by
    rw [quad_add_transpose_eq_two_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [macGoodmanJacobian, hji.symm])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp [macGoodmanJacobian]; ring
  refine ⟨hquad, ?_⟩; rw [hquad]
  rcases Function.ne_iff.mp hv with ⟨i₀, hi₀⟩
  have hsum_neg : ∑ i : ι, ζ i * deriv (deriv (g i)) (α i) * v i ^ 2 < 0 :=
    Finset.sum_neg'
      (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hζ_pos i).le (hg''_neg i).le) (sq_nonneg (v i)))
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (hζ_pos i₀) (hg''_neg i₀)) (sq_pos_of_ne_zero hi₀)⟩
  linarith

/-- Smooth quartic counterexample showing that smooth strict concavity in $\alpha_i$, convexity in
$\alpha_{-i}$, positive weights $\zeta_i > 0$, and concavity of $\sum_i \zeta_i u_i$ do not imply
strict negative definiteness of $G(\alpha, \zeta) + G(\alpha, \zeta)^T$ at points where
$\partial_{\alpha_i}^2 u_i(\alpha) = 0$: for $u_i(\alpha) = -\alpha_i^4$ on $\mathrm{Fin}\,2$ and
$\zeta_i = 1$, all hypotheses hold yet $G(0, \zeta) + G(0, \zeta)^T = 0$. -/
theorem counterexample_goodman_quartic_not_negDef :
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i α ↦ -(α i) ^ 4
    let ζ : Fin 2 → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℝ := ![1, 0]
    (∀ i, ContDiff ℝ ∞ (u i)) ∧
      (∀ i, ContDiff ℝ 2 (u i)) ∧
      (∀ i β, StrictConcaveOn ℝ Set.univ (fun x ↦ u i (Function.update β i x))) ∧
      (∀ (i : Fin 2) (α₀ : Fin 2 → ℝ), ConvexOn ℝ {β : Fin 2 → ℝ | β i = α₀ i} (u i)) ∧
      (∀ i, 0 < ζ i) ∧
      ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : Fin 2, ζ i * u i β) ∧
      goodmanJacobian ζ u 0 + (goodmanJacobian ζ u 0).transpose = 0 ∧
      v ≠ 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2,
        v i * (goodmanJacobian ζ u 0 + (goodmanJacobian ζ u 0).transpose) i j * v j) = 0 := by
  set u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i α ↦ -(α i) ^ 4
  set ζ : Fin 2 → ℝ := fun _ ↦ 1; set v : Fin 2 → ℝ := ![1, 0]
  have hstrict_quartic : StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ -x ^ 4) := by
    have hderiv_pow4 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 :=
      funext fun x ↦ (hasDerivAt_pow 4 x).deriv
    have hmono : StrictMono (deriv (fun x : ℝ ↦ x ^ 4)) := by
      rw [hderiv_pow4]; intro x y hxy; dsimp only
      have hdiff : 4 * y ^ 3 - 4 * x ^ 3 = (y - x) * ((2 * x + y) ^ 2 + 3 * y ^ 2) := by ring
      by_cases hy : y = 0
      · subst hy; nlinarith [sq_pos_of_ne_zero hxy.ne]
      · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero hy]
    exact (hmono.strictConvexOn_univ_of_deriv (continuous_pow 4)).neg
  have hconv_others : ∀ (i : Fin 2) (α₀ : Fin 2 → ℝ),
      ConvexOn ℝ {β : Fin 2 → ℝ | β i = α₀ i} (u i) := fun i α₀ ↦ by
    have hcomb : ∀ {x y : Fin 2 → ℝ} {a b : ℝ}, x i = α₀ i → y i = α₀ i → a + b = 1 →
        (a • x + b • y) i = α₀ i := fun hx hy hab ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]; linear_combination (α₀ i) * hab
    refine ⟨fun x hx y hy a b _ _ hab ↦ by
      rw [Set.mem_ofPred] at hx hy ⊢; exact hcomb hx hy hab, fun x hx y hy a b _ _ hab ↦ ?_⟩
    rw [Set.mem_ofPred] at hx hy
    simp only [u, hcomb hx hy hab, hx, hy, smul_eq_mul]; linear_combination (-(α₀ i) ^ 4) * hab.symm
  have hweighted : ConcaveOn ℝ Set.univ (fun β : Fin 2 → ℝ ↦ ∑ i : Fin 2, ζ i * u i β) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Fin.sum_univ_two, ζ, one_mul, smul_eq_mul]
    have h0 := hstrict_quartic.concaveOn.2 (x := x 0) (y := y 0) trivial trivial ha hb hab
    have h1 := hstrict_quartic.concaveOn.2 (x := x 1) (y := y 1) trivial trivial ha hb hab
    simp only [smul_eq_mul] at h0 h1; dsimp [u]; linarith
  have hjac_zero : goodmanJacobian ζ u 0 + (goodmanJacobian ζ u 0).transpose = 0 := by
    have hmac := macGoodmanJacobian_eq_goodmanJacobian ζ (fun _ x ↦ -x ^ 4) 0
    have hd1 : deriv (fun x : ℝ ↦ -x ^ 4) = fun x : ℝ ↦ -(4 * x ^ 3) :=
      funext fun x ↦ ((hasDerivAt_pow 4 x).neg).deriv
    have hd2 : deriv (deriv (fun x : ℝ ↦ -x ^ 4)) 0 = 0 := by
      have h3 : HasDerivAt (fun x : ℝ ↦ -(4 * x ^ 3)) (-(4 * (3 * (0 : ℝ) ^ 2))) 0 :=
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).neg
      rw [hd1, h3.deriv]; norm_num
    have hdiag : macGoodmanJacobian ζ (fun _ x ↦ -x ^ 4) 0 = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; rw [macGoodmanJacobian_def, Matrix.diagonal_apply_eq]
        change ζ i * deriv (deriv fun x : ℝ ↦ -x ^ 4) 0 = 0; rw [hd2, mul_zero]
      · simp [macGoodmanJacobian, hij]
    change goodmanJacobian ζ (fun i β ↦ -(β i) ^ 4) 0 + _ = 0
    rw [hmac, hdiag, Matrix.transpose_zero, add_zero]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 : v 0 = 0 := congr_fun h 0; norm_num [v] at h0
  refine ⟨fun i ↦ by dsimp [u]; fun_prop, fun i ↦ by dsimp [u]; fun_prop,
    fun i β ↦ by simpa [u] using hstrict_quartic, hconv_others, fun _ ↦ one_pos, hweighted,
    hjac_zero, hv_ne, by rw [hjac_zero]; simp⟩

/-- On any convex set $K \subseteq \mathbb{R}^\iota$, if the payoff functions $u_i$ are $C^2$ and
$G(\gamma, \zeta) + G(\gamma, \zeta)^T$ is strictly negative definite at every $\gamma \in K$, then
the weighted gradient $h(\cdot, \zeta)$ is strictly antimonotone on $K$:
$\sum_i (\beta_i - \alpha_i) (h(\beta, \zeta)_i - h(\alpha, \zeta)_i) < 0$ for all distinct
$\alpha, \beta \in K$. -/
theorem strictAntiOn_weightedGrad_of_symm_jacobian_negDef [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {u : ι → (ι → ℝ) → ℝ} {ζ : ι → ℝ}
    (h_smooth : ∀ i, ContDiff ℝ 2 (u i))
    (h_negDef : ∀ γ ∈ K, ∀ v : ι → ℝ, v ≠ 0 →
      ∑ i : ι, ∑ j : ι,
        v i * (goodmanJacobian ζ u γ + (goodmanJacobian ζ u γ).transpose) i j * v j < 0)
    {α β : ι → ℝ} (hα : α ∈ K) (hβ : β ∈ K) (hne : α ≠ β) :
    ∑ i : ι, (β i - α i) * (weightedGrad ζ u β i - weightedGrad ζ u α i) < 0 := by
  set v : ι → ℝ := β - α
  have hv : v ≠ 0 := sub_ne_zero.mpr hne.symm
  let φ : ℝ → ℝ := fun t ↦ ∑ i : ι, v i * weightedGrad ζ u (α + t • v) i
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (∑ i : ι, ∑ j : ι, v i * goodmanJacobian ζ u (α + t • v) i j * v j) t := by
    intro t
    have hfn : φ = fun s ↦ ∑ i : ι, v i * (ζ i * fderiv ℝ (u i) (α + s • v) (Pi.single i 1)) := by
      ext s; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [weightedGrad_apply, deriv_update_eq_fderiv_single (h_smooth i) (α + s • v) i]
    rw [hfn]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hi := hasDerivAt_fderiv_line_of_contDiff_two (h_smooth i) α v (Pi.single i 1) t
    have hsum_j : v i * (ζ i * fderiv ℝ (fderiv ℝ (u i)) (α + t • v) v (Pi.single i 1)) =
        ∑ j : ι, v i * goodmanJacobian ζ u (α + t • v) i j * v j := by
      rw [symm_snd_fderiv_of_contDiff_two (h_smooth i) (α + t • v) v (Pi.single i 1),
        clm_apply_eq_sum_single (fderiv ℝ (fderiv ℝ (u i)) (α + t • v) (Pi.single i 1)) v,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [goodmanJacobian_eq_mul_snd_fderiv h_smooth (α + t • v) i j]; ring
    rw [← hsum_j]; exact (hi.const_mul (ζ i)).const_mul (v i)
  have hanti : StrictAntiOn φ (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hmem : α + t • v ∈ K := by
      rw [show α + t • v = (1 - t) • α + t • β by
        ext k; simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
      exact hK hα hβ (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hneg := h_negDef (α + t • v) hmem v hv
    have hsymm := quad_add_transpose_eq_two_mul (goodmanJacobian ζ u (α + t • v)) v
    rw [(hφ_deriv t).deriv]; linarith
  have hlt : φ 1 < φ 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hdiff :
      ∑ i : ι, (β i - α i) * (weightedGrad ζ u β i - weightedGrad ζ u α i) = φ 1 - φ 0 := by
    simp only [φ, show α + (1 : ℝ) • v = β by simp [v], show α + (0 : ℝ) • v = α by simp,
      ← Finset.sum_sub_distrib, v, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- For separable utilities $u_i(\alpha) = g_i(\alpha_i)$ that are differentiable and strictly
concave on $[0, \infty)$ with positive multipliers $\zeta_i > 0$, the weighted gradient
$h(\alpha, \zeta)_i = \zeta_i \mathrm{deriv}\,(g_i)(\alpha_i)$ is strictly antimonotone across all
distinct nonnegative rate profiles $\alpha \ne \beta$. -/
theorem strictAnti_weightedGrad_mac [Fintype ι] [DecidableEq ι]
    {ζ : ι → ℝ} {g : ι → ℝ → ℝ}
    (hζ : ∀ i, 0 < ζ i) (hg_conc : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i))
    (hg_diff : ∀ i, ∀ x ≥ 0, DifferentiableAt ℝ (g i) x)
    {α β : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hne : α ≠ β) :
    ∑ i : ι, (β i - α i) *
      (weightedGrad ζ (fun k γ ↦ g k (γ k)) β i -
        weightedGrad ζ (fun k γ ↦ g k (γ k)) α i) < 0 := by
  have hterm_neg : ∀ i : ι, α i ≠ β i → (β i - α i) *
      (weightedGrad ζ (fun k γ ↦ g k (γ k)) β i -
        weightedGrad ζ (fun k γ ↦ g k (γ k)) α i) < 0 := by
    intro i hi; simp only [weightedGrad_mac_apply]
    have hanti_i : StrictAntiOn (deriv (g i)) (Set.Ici 0) :=
      (hg_conc i).strictAntiOn_deriv fun x hx ↦ hg_diff i x hx
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by nlinarith [hζ i, hanti_i (hα i) (hβ i) hlt])
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hgt) (by nlinarith [hζ i, hanti_i (hβ i) (hα i) hgt])
  rcases Function.ne_iff.mp hne with ⟨i₀, hi₀⟩
  refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hterm_neg i₀ hi₀⟩
  by_cases hi : α i = β i
  · simp [hi]
  · exact (hterm_neg i hi).le

/-- Rosen's variational inequality uniqueness lemma: if the weighted gradient `weightedGrad ζ u` is
strictly antimonotone on a set $K \subseteq \mathbb{R}^\iota$ in the sense that
$\sum_i (\beta_i - \alpha_i)(h(\beta, \zeta)_i - h(\alpha, \zeta)_i) < 0$ for all
$\alpha, \beta \in K$ with $\alpha \ne \beta$, then there is at most one point $\alpha \in K$
satisfying $\sum_i (\gamma_i - \alpha_i) h(\alpha, \zeta)_i \le 0$ for all $\gamma \in K$. -/
theorem unique_of_strictAnti_weightedGrad [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} {ζ : ι → ℝ} {u : ι → (ι → ℝ) → ℝ}
    (h_strict : ∀ α ∈ K, ∀ β ∈ K, α ≠ β →
      ∑ i : ι, (β i - α i) * (weightedGrad ζ u β i - weightedGrad ζ u α i) < 0)
    {α β : ι → ℝ} (hα : α ∈ K) (hβ : β ∈ K)
    (hvi_α : ∀ γ ∈ K, ∑ i : ι, (γ i - α i) * weightedGrad ζ u α i ≤ 0)
    (hvi_β : ∀ γ ∈ K, ∑ i : ι, (γ i - β i) * weightedGrad ζ u β i ≤ 0) :
    α = β := by
  by_contra hne
  have hlt := h_strict α hα β hβ hne
  have h1 := hvi_α β hβ; have h2 := hvi_β α hα
  have hsum : (∑ i : ι, (β i - α i) * (weightedGrad ζ u β i - weightedGrad ζ u α i)) =
      -(∑ i : ι, (β i - α i) * weightedGrad ζ u α i) -
        ∑ i : ι, (α i - β i) * weightedGrad ζ u β i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- The weighted social welfare $\sum_{i \in \mathcal{N}} \tau_i g_i(\alpha_i)$ associated with
positive user weights $\tau : \iota \to \mathbb{R}$. -/
def weightedSocialWelfare [Fintype ι] (τ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) : ℝ :=
  ∑ i : ι, τ i * g i (α i)

theorem weightedSocialWelfare_def [Fintype ι] (τ : ι → ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) :
    weightedSocialWelfare τ g α = ∑ i : ι, τ i * g i (α i) := by rfl

/-- If each utility function $g_i$ is strictly concave on $[0, \infty)$ and weights $\tau_i$ are
strictly positive, then the weighted social welfare $\sum_i \tau_i g_i(\alpha_i)$ is strictly
concave on the capacity region $\mathcal{C}$ (and on $\mathrm{Face}_{\max}(\mathcal{C})$). -/
theorem strictConcaveOn_weightedSocialWelfare_maxFace [Fintype ι]
    {C : Finset ι → ℝ} {τ : ι → ℝ} {g : ι → ℝ → ℝ}
    (hτ : ∀ i, 0 < τ i) (hg : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i)) :
    StrictConcaveOn ℝ (maxFace C) (weightedSocialWelfare τ g) := by
  refine ⟨convex_maxFace C, fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
  simp only [weightedSocialWelfare_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rcases Function.ne_iff.mp hne with ⟨i₀, hi₀⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hconc := (hg i).concaveOn.2 (hα.1.1 i) (hβ.1.1 i) ha.le hb.le hab
    simp only [smul_eq_mul] at hconc
    calc a * (τ i * g i (α i)) + b * (τ i * g i (β i))
        = τ i * (a * g i (α i) + b * g i (β i)) := by ring
      _ ≤ τ i * g i ((a • α + b • β) i) := mul_le_mul_of_nonneg_left hconc (hτ i).le
  · have hstrict := (hg i₀).2 (hα.1.1 i₀) (hβ.1.1 i₀) hi₀ ha hb hab
    simp only [smul_eq_mul] at hstrict
    calc a * (τ i₀ * g i₀ (α i₀)) + b * (τ i₀ * g i₀ (β i₀))
        = τ i₀ * (a * g i₀ (α i₀) + b * g i₀ (β i₀)) := by ring
      _ < τ i₀ * g i₀ ((a • α + b • β) i₀) := mul_lt_mul_of_pos_left hstrict (hτ i₀)

/-- Any equilibrium $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ of the Lagrangian normal-form
game $\Gamma(\zeta^*)$ with normalized multiplier $\zeta^*_i = c / \tau_i$ ($c > 0, \tau_i > 0$) is
a global maximizer of the weighted social welfare $\sum_i \tau_i g_i(\alpha_i)$ on
$\mathrm{Face}_{\max}(\mathcal{C})$. -/
theorem isMaxOn_weightedSocialWelfare_of_isLagrangianGameNash [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {ζ τ : ι → ℝ} {c : ℝ} {α : ι → ℝ}
    (hζ : IsNormalizedMultiplier ζ c τ) (hnash : IsLagrangianGameNash C g ζ α) :
    IsMaxOn (weightedSocialWelfare τ g) (maxFace C) α := by
  rw [isMaxOn_iff]; intro β hβ
  rw [weightedSocialWelfare_def, weightedSocialWelfare_def]
  have hle_each : ∀ i : ι, τ i * g i (β i) - τ i * g i (α i) ≤ c * (β i - α i) := by
    intro i
    have hlag := hnash.2 i (β i) ⟨hβ.1.1 i, le_singleton_of_mem_capacityRegion hβ.1 i⟩
    rw [userLagrangian_def, userLagrangian_def, Function.update_self, sum_univ_update_eq,
      hnash.1.2, sub_self, mul_zero, sub_zero, add_sub_cancel_left] at hlag
    have hmul := mul_le_mul_of_nonneg_left hlag (hζ.2.1 i).le
    have hτζ : τ i * (ζ i * (β i - α i)) = c * (β i - α i) := by
      rw [← mul_assoc, hζ.2.2 i, mul_div_cancel₀ c (hζ.2.1 i).ne']
    linarith
  have hsum_le : (∑ i : ι, τ i * g i (β i)) - ∑ i : ι, τ i * g i (α i) ≤
      c * ((∑ i : ι, β i) - ∑ i : ι, α i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hle_each i
  rw [hβ.2, hnash.1.2, sub_self, mul_zero] at hsum_le; linarith

/-- Uniqueness of normalized equilibrium via Rosen's variational inequality on `weightedGrad`: for
differentiable strictly concave utilities $g_i$ on $[0, \infty)$ and positive normalization weights
$\tau_i > 0$, strict antimonotonicity of the weighted gradient (`strictAnti_weightedGrad_mac`) and
`unique_of_strictAnti_weightedGrad` imply that at most one profile
$\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ is an equilibrium of $\Gamma(\zeta^*)$ with a
normalized multiplier $\zeta^*_i = c / \tau_i$. -/
theorem cor_unique_normalizedEquilibrium_of_differentiable [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) (hg_concave : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i))
    (hg_diff : ∀ i, ∀ x ≥ 0, DifferentiableAt ℝ (g i) x)
    {ζ₁ ζ₂ : ι → ℝ} {c₁ c₂ : ℝ} {α β : ι → ℝ}
    (hζ₁ : IsNormalizedMultiplier ζ₁ c₁ τ) (hζ₂ : IsNormalizedMultiplier ζ₂ c₂ τ)
    (hα : IsLagrangianGameNash C g ζ₁ α) (hβ : IsLagrangianGameNash C g ζ₂ β) :
    α = β := by
  have hvi : ∀ {ζ : ι → ℝ} {c : ℝ} {δ : ι → ℝ},
      IsNormalizedMultiplier ζ c τ → IsLagrangianGameNash C g ζ δ →
      ∀ γ ∈ maxFace C,
        ∑ i : ι, (γ i - δ i) * weightedGrad τ (fun k x ↦ g k (x k)) δ i ≤ 0 := by
    intro ζ c δ hζ hnash γ hγ
    have hle_i : ∀ i : ι, (γ i - δ i) * (τ i * deriv (g i) (δ i)) ≤ c * (γ i - δ i) := by
      intro i
      have hδi : δ i ∈ Set.Icc 0 (C {i}) :=
        ⟨hnash.1.1.1 i, le_singleton_of_mem_capacityRegion hnash.1.1 i⟩
      have hγi : γ i ∈ Set.Icc 0 (C {i}) :=
        ⟨hγ.1.1 i, le_singleton_of_mem_capacityRegion hγ.1 i⟩
      have hmax_i : IsMaxOn
          (fun x ↦ userLagrangian (C Finset.univ) g ζ i (Function.update δ i x))
          (Set.Icc 0 (C {i})) (δ i) := by
        rw [isMaxOn_iff]; intro x hx; simpa only [Function.update_eq_self] using hnash.2 i x hx
      have hderiv_i := hasDerivAt_userLagrangian_update
        (C_univ := C Finset.univ) (ζ := ζ) (hg_diff i (δ i) hδi.1).hasDerivAt
      have hcone := sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc 0 (C {i})).segment_subset hδi hγi)
      have hnonpos : (γ i - δ i) * (deriv (g i) (δ i) - ζ i) ≤ 0 := by
        simpa [ContinuousLinearMap.smulRight_apply] using
          hmax_i.isLocalMaxOn.hasFDerivWithinAt_nonpos hderiv_i.hasFDerivAt.hasFDerivWithinAt hcone
      have hmul := mul_nonpos_of_nonneg_of_nonpos (hτ i).le hnonpos
      have hτζ : τ i * ζ i = c := by rw [hζ.2.2 i, mul_div_cancel₀ c (hτ i).ne']
      have hrel : (γ i - δ i) * (τ i * deriv (g i) (δ i)) - c * (γ i - δ i) =
          τ i * ((γ i - δ i) * (deriv (g i) (δ i) - ζ i)) := by rw [← hτζ]; ring
      linarith
    calc ∑ i : ι, (γ i - δ i) * weightedGrad τ (fun k x ↦ g k (x k)) δ i
        = ∑ i : ι, (γ i - δ i) * (τ i * deriv (g i) (δ i)) := by simp
      _ ≤ ∑ i : ι, c * (γ i - δ i) := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = c * ((∑ i : ι, γ i) - ∑ i : ι, δ i) := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hγ.2, hnash.1.2, sub_self, mul_zero]
  exact unique_of_strictAnti_weightedGrad (K := maxFace C)
    (fun x hx y hy hne ↦ strictAnti_weightedGrad_mac hτ hg_concave hg_diff hx.1.1 hy.1.1 hne)
    hα.1 hβ.1 (hvi hζ₁ hα) (hvi hζ₂ hβ)

/-- Uniqueness of normalized equilibrium: for strictly concave utilities $g_i$ on $[0, \infty)$ and
positive normalization weights $\tau_i > 0$, there is at most one profile
$\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ that is an equilibrium of the normal-form Lagrangian
game $\Gamma(\zeta^*)$ with a normalized multiplier $\zeta^*_i = c / \tau_i$ (even across possibly
different normalization constants $c_1, c_2 > 0$). -/
theorem cor_unique_normalizedEquilibrium [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i)
    (hg_concave : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i))
    {ζ₁ ζ₂ : ι → ℝ} {c₁ c₂ : ℝ} {α β : ι → ℝ}
    (hζ₁ : IsNormalizedMultiplier ζ₁ c₁ τ)
    (hζ₂ : IsNormalizedMultiplier ζ₂ c₂ τ)
    (hα : IsLagrangianGameNash C g ζ₁ α)
    (hβ : IsLagrangianGameNash C g ζ₂ β) :
    α = β := by
  have hmax_α := isMaxOn_iff.mp (isMaxOn_weightedSocialWelfare_of_isLagrangianGameNash hζ₁ hα)
  have hmax_β := isMaxOn_iff.mp (isMaxOn_weightedSocialWelfare_of_isLagrangianGameNash hζ₂ hβ)
  by_contra hne
  have hstrict :=
    (strictConcaveOn_weightedSocialWelfare_maxFace (C := C) hτ hg_concave).2
      hα.1 hβ.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
  simp only [smul_eq_mul] at hstrict
  have hmid_mem : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β ∈ maxFace C :=
    convex_maxFace C hα.1 hβ.1 (by norm_num) (by norm_num) (by ring)
  linarith [hmax_α _ hmid_mem, hmax_β _ hmid_mem]

private lemma continuousOn_finset_sum_apply {s : Set (ι → ℝ)} (S : Finset ι)
    {f : ι → (ι → ℝ) → ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun α : ι → ℝ ↦ ∑ i ∈ S, f i α) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Existence and uniqueness of the normalized equilibrium welfare maximizer: whenever
$\mathrm{Face}_{\max}(\mathcal{C})$ is nonempty, the weights $\tau_i$ are strictly
positive, and the utilities $g_i$ are continuous and strictly concave on $[0, \infty)$, there
exists a unique rate profile $\alpha^* \in \mathrm{Face}_{\max}(\mathcal{C})$ maximizing the
weighted social welfare $\sum_i \tau_i g_i(\alpha_i)$ on $\mathrm{Face}_{\max}(\mathcal{C})$, and
$\alpha^*$ is a constrained strong equilibrium when $g_i$ are non-decreasing. -/
theorem cor_existsUnique_normalizedEquilibrium_maximizer [Fintype ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {τ : ι → ℝ}
    (hne : (maxFace C).Nonempty)
    (hτ : ∀ i, 0 < τ i)
    (hg_cont : ∀ i, ContinuousOn (g i) (Set.Icc 0 (C {i})))
    (hg_concave : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i))
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Ici 0)) :
    ∃! α : ι → ℝ,
      α ∈ maxFace C ∧
        IsMaxOn (weightedSocialWelfare τ g) (maxFace C) α ∧
        IsConstrainedStrongEquilibrium C g α := by
  have hcont_wsw : ContinuousOn (weightedSocialWelfare τ g) (maxFace C) :=
    continuousOn_finset_sum_apply Finset.univ fun i _ ↦
      continuousOn_const.mul <| (hg_cont i).comp (continuous_apply i).continuousOn fun α hα ↦
        ⟨hα.1.1 i, le_singleton_of_mem_capacityRegion hα.1 i⟩
  obtain ⟨α, hα_mem, hα_max⟩ := (isCompact_maxFace C).exists_isMaxOn hne hcont_wsw
  refine ⟨α, ⟨hα_mem, hα_max, thm_maxFace_isConstrainedStrongEquilibrium hg_mono hα_mem⟩, ?_⟩
  rintro β ⟨hβ_mem, hβ_max, -⟩
  by_contra hne_β
  have hstrict :=
    (strictConcaveOn_weightedSocialWelfare_maxFace (C := C) hτ hg_concave).2
      hβ_mem hα_mem hne_β (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
  simp only [smul_eq_mul] at hstrict
  have hmid_mem : (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • α ∈ maxFace C :=
    convex_maxFace C hβ_mem hα_mem (by norm_num) (by norm_num) (by ring)
  linarith [isMaxOn_iff.mp hα_max _ hmid_mem, isMaxOn_iff.mp hβ_max _ hmid_mem]

/-- Any function $f : \mathbb{R} \to \mathbb{R}$ that is non-decreasing and strictly concave on
$[0, \infty)$ is automatically strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_of_monotoneOn_strictConcaveOn {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ici 0)) (hconc : StrictConcaveOn ℝ (Set.Ici 0) f) :
    StrictMonoOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
  let z : ℝ := 2 * y - x
  have hz : z ∈ Set.Ici 0 := by change 0 ≤ 2 * y - x; linarith
  have hstrict := hconc.2 hx hz (by dsimp [z]; linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z = y by dsimp [z]; ring] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith [hmono hy hz (by dsimp [z]; linarith)]

/-- If $f : \mathbb{R} \to \mathbb{R}$ is non-decreasing and strictly concave on $[0, \infty)$ and
has derivative $d$ at $x \ge 0$, then $d > 0$. -/
theorem pos_deriv_of_monotoneOn_strictConcaveOn {f : ℝ → ℝ} {x d : ℝ}
    (hmono : MonotoneOn f (Set.Ici 0)) (hconc : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hx : 0 ≤ x) (hd : HasDerivAt f d x) :
    0 < d := by
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx
  have hy_mem : x + 1 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ x + 1; linarith
  have hslope_lt : slope f x (x + 1) < d :=
    hconc.slope_lt_of_hasDerivAt hx_mem hy_mem (by linarith) hd
  rw [slope_def_field, add_sub_cancel_left, div_one] at hslope_lt
  linarith [hmono hx_mem hy_mem (by linarith)]

/-- Existence of a KKT normalized multiplier and Lagrangian normal-form equilibrium when proper
coalition constraints are slack: if $\alpha \in \mathrm{Face}_{\max}(\mathcal{C})$ maximizes the
weighted social welfare $\sum_i \tau_i g_i(\alpha_i)$ on $\mathrm{Face}_{\max}(\mathcal{C})$ with
$\tau_i > 0$, $\alpha_i > 0$, slack proper-coalition capacity constraints
$\sum_{k \in \Omega} \alpha_k < C_\Omega$ ($\emptyset \ne \Omega \ne \mathcal{N}$), and
differentiable non-decreasing strictly concave utilities $g_i$, then there exists $c > 0$ such that
$\zeta^*_i = c / \tau_i$ satisfies `IsNormalizedMultiplier`, `IsKKTNormalizedPoint`, and
`IsLagrangianGameNash`. -/
theorem exists_normalizedMultiplier_lagrangianGameNash_of_slack
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {C : Finset ι → ℝ} {g : ι → ℝ → ℝ} {τ : ι → ℝ} {α : ι → ℝ}
    (hα_mem : α ∈ maxFace C)
    (hmax : IsMaxOn (weightedSocialWelfare τ g) (maxFace C) α)
    (hτ : ∀ i, 0 < τ i)
    (hα_pos : ∀ i, 0 < α i)
    (hslack : ∀ Ω : Finset ι, Ω.Nonempty → Ω ≠ Finset.univ → ∑ k ∈ Ω, α k < C Ω)
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Ici 0))
    (hg_conc : ∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (α i)) :
    ∃ c > 0,
      IsNormalizedMultiplier (fun i ↦ c / τ i) c τ ∧
        IsKKTNormalizedPoint C g (fun i ↦ c / τ i) α ∧
        IsLagrangianGameNash C g (fun i ↦ c / τ i) α := by
  have heq_prod : ∀ i j : ι, τ i * deriv (g i) (α i) = τ j * deriv (g j) (α j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      let γ : ℝ → (ι → ℝ) := fun δ ↦ Function.update (Function.update α i (α i + δ)) j (α j - δ)
      have hγ0 : γ 0 = α := by
        ext k; by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [γ, hkj, hki]
      have hγ_sum : ∀ δ : ℝ, ∑ k : ι, γ δ k = C Finset.univ := fun δ ↦ by
        simp only [γ, sum_univ_update_eq, Function.update_of_ne hji, hα_mem.2]; ring
      have hγ_cont : Continuous γ := by
        refine continuous_pi fun k ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simp only [γ, Function.update_self]; fun_prop
        · by_cases hki : k = i
          · subst hki; simp only [γ, Function.update_of_ne hkj, Function.update_self]; fun_prop
          · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]
            exact continuous_const
      have hnn_ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k : ι, 0 ≤ γ δ k := by
        refine Filter.eventually_all.mpr fun k ↦ ?_
        have hc : ContinuousAt (fun δ ↦ γ δ k) 0 :=
          ((continuous_apply k).comp hγ_cont).continuousAt
        exact (hc.eventually (Ioi_mem_nhds (by simpa only [hγ0] using hα_pos k))).mono
          fun _ hlt ↦ hlt.le
      have hcap_ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ Ω : Finset ι, Ω.Nonempty → ∑ k ∈ Ω, γ δ k ≤ C Ω := by
        refine Filter.eventually_all.mpr fun Ω ↦ ?_
        by_cases hΩ_ne : Ω.Nonempty
        · by_cases hΩ_univ : Ω = Finset.univ
          · exact Filter.Eventually.of_forall fun δ _ ↦ by rw [hΩ_univ, hγ_sum δ]
          · have hsc : Continuous (fun δ : ℝ ↦ ∑ k ∈ Ω, γ δ k) := by
              have hkc : ∀ k : ι, Continuous (fun δ : ℝ ↦ γ δ k) :=
                fun k ↦ (continuous_apply k).comp hγ_cont
              fun_prop
            exact (hsc.continuousAt.eventually
              (Iio_mem_nhds (by simpa only [hγ0] using hslack Ω hΩ_ne hΩ_univ))).mono
              fun _ hlt _ ↦ hlt.le
        · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hΩ_ne hne)
      have hloc : IsLocalMax (fun δ ↦ weightedSocialWelfare τ g (γ δ)) 0 := by
        filter_upwards [hnn_ev, hcap_ev] with δ hnn hcap
        simpa only [hγ0] using isMaxOn_iff.mp hmax (γ δ) ⟨⟨hnn, hcap⟩, hγ_sum δ⟩
      have hj_erase : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hwsw_eq : (fun δ ↦ weightedSocialWelfare τ g (γ δ)) = fun δ ↦
          (∑ k ∈ (Finset.univ.erase i).erase j, τ k * g k (α k)) +
            τ j * g j (α j - δ) + τ i * g i (α i + δ) := by
        ext δ
        rw [weightedSocialWelfare_def, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add (Finset.univ.erase i) _ hj_erase]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, τ k * g k (γ δ k) =
            ∑ k ∈ (Finset.univ.erase i).erase j, τ k * g k (α k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [γ, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        simp only [γ, Function.update_self, Function.update_of_ne hij, hrest]
      have hdi : HasDerivAt (fun δ : ℝ ↦ τ i * g i (α i + δ))
          (τ i * (deriv (g i) (α i) * 1)) 0 := by
        have h1 : HasDerivAt (fun δ : ℝ ↦ α i + δ) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (α i)
        exact ((by simpa using (hg_diff i).hasDerivAt :
          HasDerivAt (g i) _ (α i + 0)).comp 0 h1).const_mul (τ i)
      have hdj : HasDerivAt (fun δ : ℝ ↦ τ j * g j (α j - δ))
          (τ j * (deriv (g j) (α j) * (0 - 1))) 0 := by
        have h1 : HasDerivAt (fun δ : ℝ ↦ α j - δ) (0 - 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (α j)).sub (hasDerivAt_id (0 : ℝ))
        exact ((by simpa using (hg_diff j).hasDerivAt :
          HasDerivAt (g j) _ (α j - 0)).comp 0 h1).const_mul (τ j)
      have hderiv : HasDerivAt (fun δ ↦ weightedSocialWelfare τ g (γ δ))
          ((0 + τ j * (deriv (g j) (α j) * (0 - 1))) + τ i * (deriv (g i) (α i) * 1)) 0 := by
        rw [hwsw_eq]; exact ((hasDerivAt_const (0 : ℝ) _).add hdj).add hdi
      linarith [hloc.hasDerivAt_eq_zero hderiv]
  let i₀ : ι := Classical.arbitrary ι
  let c : ℝ := τ i₀ * deriv (g i₀) (α i₀)
  have hc_pos : 0 < c := mul_pos (hτ i₀)
    (pos_deriv_of_monotoneOn_strictConcaveOn (hg_mono i₀) (hg_conc i₀) (hα_pos i₀).le
      (hg_diff i₀).hasDerivAt)
  have hnorm : IsNormalizedMultiplier (fun i ↦ c / τ i) c τ := ⟨hc_pos, hτ, fun _ ↦ rfl⟩
  have hkkt : IsKKTNormalizedPoint C g (fun i ↦ c / τ i) α :=
    ⟨hα_mem, hg_diff, fun i ↦ (eq_div_iff (hτ i).ne').mpr (by linarith [heq_prod i i₀])⟩
  have hnash : IsLagrangianGameNash C g (fun i ↦ c / τ i) α :=
    isLagrangianGameNash_of_isKKTNormalizedPoint hkkt fun i ↦
      (hg_conc i).concaveOn.subset Set.Icc_subset_Ici_self (convex_Icc 0 (C {i}))
  exact ⟨c, hc_pos, hnorm, hkkt, hnash⟩

/-- Symmetric AWGN MAC specialization: when $P_i = P > 0$, $h_i = h > 0$, $\sigma_0^2 > 0$,
$\tau_i = \tau_0 > 0$, and $g_i = g$ is non-decreasing, strictly concave on $[0, \infty)$, and
differentiable at the equal-split rate $r = C_{\mathcal{N}} / |\iota|$, the symmetric profile
$\alpha = (r, \dots, r)$ lies on $\mathrm{Face}_{\max}(\mathcal{C})$ with all proper-coalition
constraints strictly slack, maximizes weighted social welfare on
$\mathrm{Face}_{\max}(\mathcal{C})$, and forms a KKT normalized equilibrium of $\Gamma(\zeta^*)$
with $c = \tau_0 \mathrm{deriv}\,g(r) > 0$ and $\zeta^*_i = c / \tau_0 = \mathrm{deriv}\,g(r)$. -/
theorem exists_normalizedMultiplier_symmetric_awgn
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P h σ₀sq τ₀ : ℝ} {g : ℝ → ℝ}
    (hP : 0 < P) (hh : 0 < h) (hσ : 0 < σ₀sq) (hτ : 0 < τ₀)
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_conc : StrictConcaveOn ℝ (Set.Ici 0) g)
    (hg_diff : DifferentiableAt ℝ g
      (subsetCapacity (fun _ : ι ↦ P) (fun _ : ι ↦ h) σ₀sq Finset.univ / (Fintype.card ι : ℝ))) :
    let C := subsetCapacity (fun _ : ι ↦ P) (fun _ : ι ↦ h) σ₀sq
    let r := C Finset.univ / (Fintype.card ι : ℝ)
    let c := τ₀ * deriv g r
    (fun _ : ι ↦ r) ∈ maxFace C ∧
      (∀ Ω : Finset ι, Ω.Nonempty → Ω ≠ Finset.univ → ∑ _k ∈ Ω, r < C Ω) ∧
      IsMaxOn (weightedSocialWelfare (fun _ : ι ↦ τ₀) (fun _ : ι ↦ g))
        (maxFace C) (fun _ : ι ↦ r) ∧
      0 < c ∧
      IsNormalizedMultiplier (fun _ : ι ↦ c / τ₀) c (fun _ : ι ↦ τ₀) ∧
      IsKKTNormalizedPoint C (fun _ ↦ g) (fun _ : ι ↦ c / τ₀) (fun _ : ι ↦ r) ∧
      IsLagrangianGameNash C (fun _ ↦ g) (fun _ : ι ↦ c / τ₀) (fun _ : ι ↦ r) := by
  dsimp only
  set C := subsetCapacity (fun _ : ι ↦ P) (fun _ : ι ↦ h) σ₀sq
  set N : ℝ := (Fintype.card ι : ℝ); set r : ℝ := C Finset.univ / N
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : 0 < r :=
    div_pos (subsetCapacity_pos hσ (fun _ _ ↦ hP) (fun _ _ ↦ hh) Finset.univ_nonempty) hN_pos
  have hsum_univ : ∑ _k : ι, r = C Finset.univ := by simp [r, N, mul_div_cancel₀ _ hN_pos.ne']
  have hslack : ∀ Ω : Finset ι, Ω.Nonempty → Ω ≠ Finset.univ → ∑ _k ∈ Ω, r < C Ω := by
    intro Ω hΩ_ne hΩ_univ
    set m : ℝ := (Ω.card : ℝ); set s : ℝ := P * h / σ₀sq
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ_ne)
    have hm_lt : m < N := Nat.cast_lt.mpr
      (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Ω, hΩ_univ⟩))
    have hNs_pos : 0 < N * s := mul_pos hN_pos (div_pos (mul_pos hP hh) hσ)
    let t : ℝ := m / N
    have hlog := strictConcaveOn_log_Ioi.2 (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
      (show 1 + N * s ∈ Set.Ioi 0 by change 0 < 1 + N * s; linarith) (by linarith)
      (sub_pos.mpr ((div_lt_one hN_pos).mpr hm_lt)) (div_pos hm_pos hN_pos) (sub_add_cancel 1 t)
    simp only [Real.log_one, smul_eq_mul, mul_zero, zero_add] at hlog
    rw [show (1 - t) * 1 + t * (1 + N * s) = 1 + m * s by
      have htN : t * N = m := div_mul_cancel₀ m hN_pos.ne'; linear_combination s * htN] at hlog
    have hCN_eq : C Finset.univ = Real.log (1 + N * s) := by simp [C, N, s, subsetCapacity_const]
    have hCΩ_eq : C Ω = Real.log (1 + m * s) := by simp [C, m, s, subsetCapacity_const]
    rwa [show ∑ _k ∈ Ω, r = t * Real.log (1 + N * s) by
      simp only [Finset.sum_const, nsmul_eq_mul, r, t, m, hCN_eq]; ring, hCΩ_eq]
  have hmem : (fun _ : ι ↦ r) ∈ maxFace C :=
    ⟨⟨fun _ ↦ hr_pos.le, fun Ω hΩ_ne ↦
      if hΩ_univ : Ω = Finset.univ then by rw [hΩ_univ, hsum_univ]
      else (hslack Ω hΩ_ne hΩ_univ).le⟩, hsum_univ⟩
  have hmax : IsMaxOn (weightedSocialWelfare (fun _ : ι ↦ τ₀) (fun _ : ι ↦ g))
      (maxFace C) (fun _ : ι ↦ r) := by
    rw [isMaxOn_iff]; intro β hβ
    have hjensen := (hg_conc.concaveOn).le_map_sum
      (t := Finset.univ) (w := fun _ : ι ↦ (1 : ℝ) / N) (p := β)
      (fun _ _ ↦ div_nonneg zero_le_one hN_pos.le) (by simp [N]) (fun i _ ↦ hβ.1.1 i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hβ.2] at hjensen
    rw [show (1 : ℝ) / N * C Finset.univ = r by dsimp [r]; ring] at hjensen
    have hsum_le : ∑ i : ι, g (β i) ≤ N * g r :=
      (div_le_iff₀' hN_pos).mp (by simpa [div_eq_inv_mul] using hjensen)
    rw [weightedSocialWelfare_def, weightedSocialWelfare_def, ← Finset.mul_sum,
      show (∑ _i : ι, τ₀ * g r) = τ₀ * (N * g r) by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring]
    exact mul_le_mul_of_nonneg_left hsum_le hτ.le
  obtain ⟨c', hc'_pos, hnorm', hkkt', hnash'⟩ :=
    exists_normalizedMultiplier_lagrangianGameNash_of_slack
      hmem hmax (fun _ ↦ hτ) (fun _ ↦ hr_pos) hslack
      (fun _ ↦ hg_mono) (fun _ ↦ hg_conc) (fun _ ↦ hg_diff)
  have hc_eq : c' = τ₀ * deriv g r := by
    linarith [(eq_div_iff hτ.ne').mp (hkkt'.2.2 (Classical.arbitrary ι))]
  subst hc_eq
  exact ⟨hmem, hslack, hmax, hc'_pos, hnorm', hkkt', hnash'⟩

private lemma strictConcaveOn_sqrt_add_one :
    StrictConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.sqrt (x + 1)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
  simp only [smul_eq_mul]
  set u := Real.sqrt (x + 1); set v := Real.sqrt (y + 1)
  have hu_sq : u ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
  have huv_ne : u ≠ v := fun heq ↦ hxy (by
    have hsq : u ^ 2 = v ^ 2 := by rw [heq]
    linarith)
  have hdiff : (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    linear_combination (a * u ^ 2 + b * v ^ 2) * hab.symm
  have hpos : 0 < a * b * (u - v) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne))
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [show a * x + b * y + 1 = a * u ^ 2 + b * v ^ 2 by rw [hu_sq, hv_sq]; linarith,
          Real.sq_sqrt (by positivity)]; linarith)

private lemma example1_log_bounds :
    Real.log 251 < 8 ∧ Real.log 751 - Real.log 251 < 2 ∧ 5 < Real.log 501 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp8 : (251 : ℝ) < Real.exp 8 := by
    have hpow := pow_le_pow_left₀ (by norm_num) hexp1 8
    linarith [show Real.exp 8 = (Real.exp 1) ^ 8 by simp, show (251 : ℝ) < 2 ^ 8 by norm_num]
  have hexp2 : (751 : ℝ) / 251 < Real.exp 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num) hexp1 2
    linarith [show Real.exp 2 = (Real.exp 1) ^ 2 by simp,
      show (751 : ℝ) / 251 < 2 ^ 2 by norm_num]
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    rw [Real.exp_neg] at h1
    have hp := Real.exp_pos (1 / 3 : ℝ)
    have hmul := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hmul; linarith
  have hexp5 : Real.exp 5 < 501 := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 15
    have heq : Real.exp 5 = (Real.exp (1 / 3 : ℝ)) ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show ((3 / 2 : ℝ) ^ 15) < 501 by norm_num]
  refine ⟨by simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp8, ?_,
    by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) hexp5⟩
  rw [← Real.log_div (by norm_num) (by norm_num)]
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp2

/-- Skewed-weight counterexample for the single-sum Lagrangian game $\Gamma(\zeta^*)$: for three
users ($\iota = \mathrm{Fin}\,3$) with transmit powers $P_i = 25$, channel gains $h_i = 1$, noise
variance $\sigma_0^2 = 1/10$, smooth non-decreasing strictly concave utilities
$g_i(x) = \sqrt{x + 1}$, and positive normalization weights $\tau = (1, 100, 100)$, there do not
exist $\zeta : \mathrm{Fin}\,3 \to \mathbb{R}$, $c \in \mathbb{R}$, and
$\alpha : \mathrm{Fin}\,3 \to \mathbb{R}$ satisfying `IsNormalizedMultiplier ζ c τ` and
`IsLagrangianGameNash (subsetCapacity P h σ₀sq) g ζ α`. -/
theorem counterexample_skewed_weights_no_singleSum_lagrangianNash :
    let P : Fin 3 → ℝ := fun _ ↦ 25
    let h : Fin 3 → ℝ := fun _ ↦ 1
    let σ₀sq : ℝ := 1 / 10
    let g : Fin 3 → ℝ → ℝ := fun _ x ↦ Real.sqrt (x + 1)
    let τ : Fin 3 → ℝ := ![1, 100, 100]
    (∀ i, MonotoneOn (g i) (Set.Ici 0)) ∧
      (∀ i, StrictConcaveOn ℝ (Set.Ici 0) (g i)) ∧
      (∀ i, 0 < τ i) ∧
      ¬ ∃ (ζ : Fin 3 → ℝ) (c : ℝ) (α : Fin 3 → ℝ),
        IsNormalizedMultiplier ζ c τ ∧
          IsLagrangianGameNash (subsetCapacity P h σ₀sq) g ζ α := by
  dsimp only
  set P : Fin 3 → ℝ := fun _ ↦ 25; set h : Fin 3 → ℝ := fun _ ↦ 1; set σ₀sq : ℝ := 1 / 10
  set g : Fin 3 → ℝ → ℝ := fun _ x ↦ Real.sqrt (x + 1); set τ : Fin 3 → ℝ := ![1, 100, 100]
  set C := subsetCapacity P h σ₀sq
  refine ⟨fun _ _ _ _ _ hxy ↦ Real.sqrt_le_sqrt (by linarith),
    fun _ ↦ strictConcaveOn_sqrt_add_one, fun i ↦ by fin_cases i <;> norm_num [τ], ?_⟩
  rintro ⟨ζ, c, α, hζ, hnash⟩
  obtain ⟨hlog251_lt8, hlog_diff_lt2, h5_lt_log501⟩ := example1_log_bounds
  have hC_single : ∀ i : Fin 3, C {i} = Real.log 251 := example1_subsetCapacity_singleton
  have hC12 : C {1, 2} = Real.log 501 := example1_subsetCapacity_pair (by decide)
  have hC_univ : C Finset.univ = Real.log 751 := example1_subsetCapacity_univ
  have hmax := isMaxOn_weightedSocialWelfare_of_isLagrangianGameNash hζ hnash
  have hα_pos : ∀ i : Fin 3, 0 < α i := fun i ↦
    lt_of_lt_of_le
      (minGuaranteedRate_pos (by norm_num : (0 : ℝ) < σ₀sq) (by norm_num : 0 < P i)
        (by norm_num : 0 < h i) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (Finset.mem_univ i))
      (minGuaranteedRate_le_of_mem_maxFace (by norm_num) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) hnash.1 i)
  have hα_le_single : ∀ i : Fin 3, α i ≤ Real.log 251 := fun i ↦ by
    rw [← hC_single i]; exact le_singleton_of_mem_capacityRegion hnash.1.1 i
  let β : Fin 3 → ℝ := fun i ↦
    if i = 0 then Real.log 751 - Real.log 501 else Real.log 501 / 2
  have hlog501_lt_2log251 : Real.log 501 < 2 * Real.log 251 := by
    rw [show 2 * Real.log 251 = Real.log (251 * 251) by
      rw [Real.log_mul (by norm_num) (by norm_num)]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hβ_mem : β ∈ maxFace C := by
    have h751 : Real.log 751 ≤ Real.log 251 + Real.log 501 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have h23 : 2 * Real.log 751 ≤ 3 * Real.log 501 := by
      rw [show 2 * Real.log 751 = Real.log ((751 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        show 3 * Real.log 501 = Real.log ((501 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    refine ⟨?_, by
      simp only [Fin.sum_univ_three, β, ↓reduceIte, Fin.isValue, hC_univ]
      norm_num; ring⟩
    rw [mem_capacityRegion_iff]
    refine ⟨fun i ↦ by
      fin_cases i <;> dsimp [β] <;>
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 501) (by norm_num : (501 : ℝ) ≤ 751)],
      fun Ω hΩ ↦ ?_⟩
    have hC0 := hC_single 0; have hC1 := hC_single 1; have hC2 := hC_single 2
    have hC01 : C {0, 1} = Real.log 501 := example1_subsetCapacity_pair (by decide)
    have hC02 : C {0, 2} = Real.log 501 := example1_subsetCapacity_pair (by decide)
    have hC012 : C {0, 1, 2} = Real.log 751 := by
      rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide, hC_univ]
    by_cases hm0 : (0 : Fin 3) ∈ Ω <;> by_cases hm1 : (1 : Fin 3) ∈ Ω <;>
      by_cases hm2 : (2 : Fin 3) ∈ Ω
    · rw [show Ω = {0, 1, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), hC012]; dsimp [β]; linarith
    · rw [show Ω = {0, 1} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide), hC01]; dsimp [β]; linarith
    · rw [show Ω = {0, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide), hC02]; dsimp [β]; linarith
    · rw [show Ω = {0} by ext x; fin_cases x <;> simp [hm0, hm1, hm2], Finset.sum_singleton, hC0]
      dsimp [β]; linarith
    · rw [show Ω = {1, 2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2],
        Finset.sum_pair (by decide), hC12]; dsimp [β]; linarith
    · rw [show Ω = {1} by ext x; fin_cases x <;> simp [hm0, hm1, hm2], Finset.sum_singleton, hC1]
      dsimp [β]; linarith
    · rw [show Ω = {2} by ext x; fin_cases x <;> simp [hm0, hm1, hm2], Finset.sum_singleton, hC2]
      dsimp [β]; linarith
    · obtain ⟨x, hx⟩ := hΩ; fin_cases x <;> contradiction
  have hτ0 : τ 0 = 1 := rfl; have hτ1 : τ 1 = 100 := rfl; have hτ2 : τ 2 = 100 := rfl
  have hα0_lt : α 0 < C {0} := by
    rw [hC_single 0]
    refine lt_of_le_of_ne (hα_le_single 0) fun hα0_eq ↦ ?_
    have hsum_α : α 0 + α 1 + α 2 = Real.log 751 := by
      simpa only [Fin.sum_univ_three, hC_univ] using hnash.1.2
    have hsqrt0 : Real.sqrt (α 0 + 1) < 3 := by
      rw [hα0_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 251)])
        (by linarith)
    have hsqrt1 : Real.sqrt (α 1 + 1) < 7 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by linarith [hα_pos 1]) (by linarith [hα_pos 2])
    have hsqrt2 : Real.sqrt (α 2 + 1) < 7 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by linarith [hα_pos 2]) (by linarith [hα_pos 1])
    have hw_α : weightedSocialWelfare τ g α < 353 := by
      rw [weightedSocialWelfare_def, Fin.sum_univ_three, hτ0, hτ1, hτ2]; dsimp [g]; linarith
    have hsqrt_β : (18 : ℝ) / 10 < Real.sqrt (Real.log 501 / 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hw_β : 360 < weightedSocialWelfare τ g β := by
      rw [weightedSocialWelfare_def, Fin.sum_univ_three, hτ0, hτ1, hτ2]; dsimp [g, β]
      linarith [Real.sqrt_nonneg (Real.log 751 - Real.log 501 + 1)]
    linarith [isMaxOn_iff.mp hmax β hβ_mem]
  have hex_j : ∃ j : Fin 3, τ j = 100 ∧ α j < C {j} := by
    have h12_sum : α 1 + α 2 ≤ Real.log 501 := by
      have h := hnash.1.1.2 {1, 2} (by simp); rwa [Finset.sum_pair (by decide), hC12] at h
    by_cases h1 : α 1 < Real.log 251
    · exact ⟨1, rfl, by rwa [hC_single 1]⟩
    · exact ⟨2, rfl, by rw [hC_single 2]; linarith⟩
  obtain ⟨j, hτj, hαj_lt⟩ := hex_j
  have hfermat : ∀ i : Fin 3, α i < C {i} → ζ i = 1 / (2 * Real.sqrt (α i + 1)) := fun i hlt ↦ by
    have hnhds : Set.Icc 0 (C {i}) ∈ 𝓝 (α i) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hα_pos i, hlt⟩) Set.Ioo_subset_Icc_self
    have hloc : IsLocalMax (fun x ↦ userLagrangian (C Finset.univ) g ζ i (Function.update α i x))
        (α i) := by
      filter_upwards [hnhds] with x hx; simpa only [Function.update_eq_self] using hnash.2 i x hx
    have hg_deriv : HasDerivAt (g i) (1 / (2 * Real.sqrt (α i + 1))) (α i) :=
      ((hasDerivAt_id (α i)).add_const 1).sqrt (by dsimp; linarith [hα_pos i])
    linarith [hloc.hasDerivAt_eq_zero
      (hasDerivAt_userLagrangian_update (C_univ := C Finset.univ) (ζ := ζ) hg_deriv)]
  have hc0 : ζ 0 = c := by rw [hζ.2.2 0, hτ0, div_one]
  have hcj : ζ j = c / 100 := by rw [hζ.2.2 j, hτj]
  have hs0_pos : 0 < Real.sqrt (α 0 + 1) := Real.sqrt_pos.mpr (by linarith [hα_pos 0])
  have hsj_pos : 0 < Real.sqrt (α j + 1) := Real.sqrt_pos.mpr (by linarith [hα_pos j])
  have hrel : 1 / (2 * Real.sqrt (α j + 1)) = 1 / (2 * Real.sqrt (α 0 + 1)) / 100 := by
    rw [← hfermat j hαj_lt, ← hfermat 0 hα0_lt, hc0, hcj]
  have hsqrt_eq : Real.sqrt (α j + 1) = 100 * Real.sqrt (α 0 + 1) := by
    have := hs0_pos.ne'; have := hsj_pos.ne'; field_simp at hrel; linarith
  have hsq : Real.sqrt (α j + 1) ^ 2 = (100 * Real.sqrt (α 0 + 1)) ^ 2 := by rw [hsqrt_eq]
  rw [Real.sq_sqrt (by linarith [hα_pos j]), mul_pow,
    Real.sq_sqrt (by linarith [hα_pos 0])] at hsq
  rw [hC_single j] at hαj_lt; linarith [hα_pos 0]

/-- Unconditional non-degenerate witness for Goodman's strict negative-definiteness theorem
(`thm_goodman_symm_jacobian_negDef`) with asymmetric positive weights $\zeta = (1, 2)$ and
coupled $C^2$ payoffs $u_i(\beta) = -\beta_i^2 + \frac{1}{4}\beta_{1-i}^2$. -/
theorem witness_thm_goodman_symm_jacobian_negDef :
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i β ↦ -(β i) ^ 2 + (1 / 4 : ℝ) * (β (1 - i)) ^ 2
    let ζ : Fin 2 → ℝ := ![1, 2]
    let α : Fin 2 → ℝ := ![1, 1]
    (∀ i, ContDiff ℝ 2 (u i)) ∧
      (∀ i, 0 < ζ i) ∧
      (∀ i, deriv (deriv fun x ↦ u i (Function.update α i x)) (α i) < 0) ∧
      (∀ i, ConvexOn ℝ {β : Fin 2 → ℝ | β i = α i} (u i)) ∧
      ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : Fin 2, ζ i * u i β) ∧
      ∀ v : Fin 2 → ℝ, v ≠ 0 →
        ∑ i : Fin 2, ∑ j : Fin 2,
          v i * (goodmanJacobian ζ u α + (goodmanJacobian ζ u α).transpose) i j * v j < 0 := by
  dsimp only
  set u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i β ↦ -(β i) ^ 2 + (1 / 4 : ℝ) * (β (1 - i)) ^ 2
  set ζ : Fin 2 → ℝ := ![1, 2]
  set α : Fin 2 → ℝ := ![1, 1]
  have h_smooth : ∀ i, ContDiff ℝ 2 (u i) := fun i ↦ by dsimp [u]; fun_prop
  have hζ_pos : ∀ i, 0 < ζ i := fun i ↦ by fin_cases i <;> norm_num [ζ]
  have h_neg_self : ∀ i, deriv (deriv fun x ↦ u i (Function.update α i x)) (α i) < 0 := by
    intro i
    have hfn : (fun x : ℝ ↦ u i (Function.update α i x)) = fun x : ℝ ↦ -x ^ 2 + 1 / 4 := by
      ext x
      fin_cases i <;> simp [u, α]
    have hd1 : deriv (fun x : ℝ ↦ u i (Function.update α i x)) = fun x : ℝ ↦ -(2 * x) := by
      rw [hfn]; ext x; simp
    have hd2 : deriv (deriv fun x : ℝ ↦ u i (Function.update α i x)) (α i) = -2 := by
      rw [hd1]; simp
    linarith
  have h_convex_others : ∀ i, ConvexOn ℝ {β : Fin 2 → ℝ | β i = α i} (u i) := by
    intro i
    have hcomb : ∀ {x y : Fin 2 → ℝ} {a b : ℝ}, x i = α i → y i = α i → a + b = 1 →
        (a • x + b • y) i = α i := fun hx hy hab ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
      linear_combination (α i) * hab
    refine ⟨fun x hx y hy a b _ _ hab ↦ by
      rw [Set.mem_ofPred] at hx hy ⊢; exact hcomb hx hy hab, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [Set.mem_ofPred] at hx hy
    have hsq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
      have h0 : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))
      calc
        (a * u + b * v) ^ 2
          ≤ (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 := le_add_of_nonneg_right h0
        _ = (a + b) * (a * u ^ 2 + b * v ^ 2) := by ring
        _ = a * u ^ 2 + b * v ^ 2 := by rw [hab, one_mul]
    have hsq12 := hsq (x (1 - i)) (y (1 - i))
    simp only [u, hcomb hx hy hab, hx, hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have h_weighted_concave : ConcaveOn ℝ Set.univ (fun β ↦ ∑ i : Fin 2, ζ i * u i β) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
      have h0 : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))
      calc
        (a * u + b * v) ^ 2
          ≤ (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 := le_add_of_nonneg_right h0
        _ = (a + b) * (a * u ^ 2 + b * v ^ 2) := by ring
        _ = a * u ^ 2 + b * v ^ 2 := by rw [hab, one_mul]
    have hsq0 := hsq (x 0) (y 0)
    have hsq1 := hsq (x 1) (y 1)
    simp only [Fin.sum_univ_two, Fin.isValue, ζ, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
    nlinarith
  exact ⟨h_smooth, hζ_pos, h_neg_self, h_convex_others, h_weighted_concave,
    fun v hv ↦ thm_goodman_symm_jacobian_negDef h_smooth hζ_pos h_neg_self h_convex_others
      h_weighted_concave hv⟩

end EquilibriumSelection

end Papers.arxiv_1103_2496
