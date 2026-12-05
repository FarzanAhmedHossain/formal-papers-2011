module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer M. Ikhdair, "Approximated l-states
   of the Manning-Rosen potential by Nikiforov-Uvarov method", arXiv:1110.3153 (v1),
   https://arxiv.org/abs/1110.3153v1, DOI: https://doi.org/10.5402/2012/201525. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NikiforovUvarov
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1110_3153.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nikiforov–Uvarov Solution of the Manning–Rosen Radial Schrödinger Equation

Nikiforov–Uvarov method and arbitrary $l$-state bound solutions for the Manning–Rosen potential
under the Greene–Aldrich approximation, reusing `PaperLib.Analysis.ODE.NikiforovUvarov`.

## Main declarations

* General NU: `nu_pi_quadratic_root_satisfies_riccati`, `nu_gauge_reduction_iff`,
  `nu_poly_quantization_eq`, `nu_rodrigues_solves_hypergeomOp`,
  `nu_rodrigues_pearsonWeight_eq_jacobi`, `nu_rodrigues_pearsonWeight_solves_hypergeomOp`.
* Transform & discriminant: `tendsto_expCoord_atTop`, `tendsto_expCoord_zero_right`,
  `approxRadialSchrodingerOp_eq_transformedRadialOp`,
  `transformedRadialOp_eq_generalizedHypergeomOp`, `nu_discriminant_eq_zero_iff`,
  `nu_selected_riccati`, `deriv_nuTauPoly_neg`.
* Spectrum: `nuParamA_nonneg`, `nuLambda_ge_neg_half`, `nuLambda_add_one_pos`,
  `nat_add_one_add_nuLambda_pos`, `nu_quantization_iff`, `nuEnergyParamLit_counterexample`,
  `energyLevel_eq_neg_sq_nuEnergyParam`, `nuLambda_one_sub_alpha`, `energyLevel_one_sub_alpha`,
  `criticalCoupling_eq`, `nuEnergyParam_pos_iff_gt_criticalCoupling`, `energyLevel_eq_zero_iff`.
* Wavefunctions: `nu_gauge_factor_ode`, `nu_pearson_weight_ode`, `nu_rodrigues_y_eq_jacobi`,
  `nuZSol_ode`, `radialWavefunction_solves_approxSchrodinger`,
  `tendsto_radialWavefunction_zero_right`, `tendsto_radialWavefunction_atTop`,
  `memLp_radialWavefunction`, `manningRosen_boundState_nonvacuity`.

## Source correspondence & formalization notes

* `mr-rev.tex` (`arXiv:1110.3153v1`): Sec. 2 Eqs. (4)–(10); Sec. 3
  Eqs. (12)–(31).
* Formalization Note 3 (Eq. (25) sign discrepancy): `nuEnergyParamLit` has opposite sign to
  `nuEnergyParam`; see `nuEnergyParamLit_counterexample` and
  `Papers/arxiv_1110_3153/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
open Filter MeasureTheory Polynomial Set
open scoped Nat Topology
namespace Papers.arxiv_1110_3153

section GeneralNUMethod

private lemma contDiff_eval_poly (P : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simpa using hp.add hq
  | monomial n _ => simpa using contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) :
    ∀ (k : ℕ) (z : ℝ), iteratedDeriv k (fun t : ℝ ↦ P.eval t) z = (derivative^[k] P).eval z
  | 0, _ => by simp
  | k + 1, z => by
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ P.eval t) = fun t ↦ P.derivative.eval t from
      funext fun t ↦ (P.hasDerivAt t).deriv, iteratedDeriv_eval_poly P.derivative k z,
      Function.iterate_succ_apply]

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ n k : ℕ, ContDiffAt ℝ (n + k : ℕ) f x → ContDiffAt ℝ (k : ℕ) (iteratedDeriv n f) x
  | 0, _, hf => by simpa using hf
  | n + 1, k, hf => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv n k
      (hf.derivWithin (by exact_mod_cast (by omega : n + k + 1 ≤ n + 1 + k)))

private lemma poly_eq_zero_of_forall_eval_zero_open {U : Set ℝ} (hU : IsOpen U)
    (hUne : U.Nonempty) {Q : ℝ[X]} (hQ : ∀ z ∈ U, Q.eval z = 0) : Q = 0 := by
  obtain ⟨x, hx⟩ := hUne; obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hinf : U.Infinite := (Set.Ioo_infinite (by linarith : x - δ < x + δ)).mono fun t ht ↦
    hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1],
      by linarith [ht.2]⟩)
  by_contra hne; exact hinf (Q.roots.toFinset.finite_toSet.subset fun z hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]; exact hQ z hz)

private lemma nat_choose_two_mul_two (k : ℕ) :
    (k.choose 2 : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with | zero => simp | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma iterate_derivative_eq_zero_of_le {P : ℝ[X]} {m i : ℕ}
    (hm : derivative^[m] P = 0) (hmi : m ≤ i) : derivative^[i] P = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmi
  rw [Function.iterate_add_apply, hm]; clear hm hmi
  induction d with | zero => rfl | succ d ih =>
    rw [Function.iterate_succ_apply', ih, derivative_zero]

private lemma poly_deg1_deriv (a b : ℝ) : (C a * X + C b).derivative = C a := by
  rw [derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X, mul_one]

private lemma poly_deg2_deriv (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c).derivative = C (2 * a) * X + C b := by
  rw [derivative_add, derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_C_mul,
    derivative_X, mul_one, derivative_X_pow]; norm_num; ring

private lemma iteratedDeriv_deg2_mul {P : ℝ[X]} (hP3 : derivative^[3] P = 0) {g : ℝ → ℝ}
    {n : ℕ} {z : ℝ} (hg : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g z) :
    iteratedDeriv (n + 1) (fun t ↦ P.eval t * g t) z = P.eval z * iteratedDeriv (n + 1) g z +
      ((n : ℝ) + 1) * P.derivative.eval z * iteratedDeriv n g z +
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * (derivative^[2] P).eval z * iteratedDeriv (n - 1) g z := by
  rw [show (fun t ↦ P.eval t * g t) = (fun t ↦ P.eval t) * g from rfl,
    iteratedDeriv_mul (contDiff_eval_poly P _).contDiffAt hg]
  cases n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero,
      iteratedDeriv_eval_poly, Function.iterate_zero_apply, Function.iterate_one]; push_cast; ring
  | succ m =>
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 3 ≤ m + 1 + 2)) fun i _ hni ↦ by
      rw [iteratedDeriv_eval_poly, iterate_derivative_eq_zero_of_le hP3
        (by rw [Finset.mem_range, not_lt] at hni; exact hni)]; simp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_eval_poly,
      Function.iterate_zero_apply, Function.iterate_one]
    rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
      show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega]
    have hch := nat_choose_two_mul_two (m + 2); push_cast at hch ⊢
    linear_combination ((derivative^[2] P).eval z * iteratedDeriv m g z / 2) * hch

/-- Square-root branch polynomials `π` with `s ^ 2 = 1` satisfy the Riccati equation when the
radicand equals `Q ^ 2`. -/
theorem nu_pi_quadratic_root_satisfies_riccati {σ tauTilde sigmaTilde Q : ℝ[X]} {k s : ℝ}
    (hs : s ^ 2 = 1)
    (hΔ : (C (1 / 2 : ℝ) * (σ.derivative - tauTilde)) ^ 2 - sigmaTilde + C k * σ = Q ^ 2) :
    let piPoly : ℝ[X] := C (1 / 2 : ℝ) * (σ.derivative - tauTilde) + C s * Q
    piPoly ^ 2 + piPoly * (tauTilde - σ.derivative) + sigmaTilde = C k * σ := by
  intro piPoly; refine Polynomial.funext fun z ↦ ?_; have hd := congrArg (eval z) hΔ
  dsimp only [piPoly]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C] at hd ⊢
  linear_combination (Q.eval z) ^ 2 * hs - hd

/-- Exact Nikiforov–Uvarov gauge reduction equivalence for the square-root branch polynomial `π`
on an open set `U`. -/
theorem nu_gauge_reduction_iff {σ tauTilde sigmaTilde Q : ℝ[X]} {k s : ℝ} {U : Set ℝ}
    {phi y : ℝ → ℝ} {z : ℝ} (hU : IsOpen U) (hz : z ∈ U) (hs : s ^ 2 = 1)
    (hΔ : (C (1 / 2 : ℝ) * (σ.derivative - tauTilde)) ^ 2 - sigmaTilde + C k * σ = Q ^ 2)
    (hphi1 : DifferentiableOn ℝ phi U) (hphi2 : DifferentiableOn ℝ (deriv phi) U)
    (hy1 : DifferentiableOn ℝ y U) (hy2 : DifferentiableOn ℝ (deriv y) U)
    (hgauge : ∀ w ∈ U, σ.eval w * deriv phi w =
      (C (1 / 2 : ℝ) * (σ.derivative - tauTilde) + C s * Q).eval w * phi w)
    (hσz : σ.eval z ≠ 0) (hphiz : phi z ≠ 0) :
    let piPoly : ℝ[X] := C (1 / 2 : ℝ) * (σ.derivative - tauTilde) + C s * Q
    NikiforovUvarov.generalizedHypergeomOp σ tauTilde sigmaTilde (fun w ↦ phi w * y w) z = 0 ↔
      NikiforovUvarov.hypergeomOp σ (tauTilde + C 2 * piPoly)
        (k + piPoly.derivative.eval z) y z = 0 :=
  NikiforovUvarov.generalizedHypergeomOp_eq_zero_iff hU hz
    (nu_pi_quadratic_root_satisfies_riccati hs hΔ) hphi1 hphi2 hy1 hy2 hgauge hσz hphiz

/-- Polynomial quantization eigenvalue formula on a nonempty open set `U`. -/
theorem nu_poly_quantization_eq {s₂ s₁ s₀ t₁ t₀ lam : ℝ} {P : ℝ[X]} {n : ℕ}
    {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty) (hdeg : P.natDegree = n) (hP : P ≠ 0)
    (hode : ∀ z ∈ U, NikiforovUvarov.hypergeomOp (C s₂ * X ^ 2 + C s₁ * X + C s₀)
      (C t₁ * X + C t₀) lam (fun t ↦ P.eval t) z = 0) :
    lam = -(n : ℝ) * t₁ - (n : ℝ) * ((n : ℝ) - 1) * s₂ ∧
      ∀ z : ℝ, lam = -(n : ℝ) * (C t₁ * X + C t₀).derivative.eval z -
        ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (C s₂ * X ^ 2 + C s₁ * X + C s₀).derivative.derivative.eval z := by
  let σ : ℝ[X] := C s₂ * X ^ 2 + C s₁ * X + C s₀; let τ : ℝ[X] := C t₁ * X + C t₀
  have hQ : σ * P.derivative.derivative + τ * P.derivative + C lam * P = 0 := by
    refine poly_eq_zero_of_forall_eval_zero_open hU hUne fun z hz ↦ ?_
    have hzode := hode z hz
    have hd1 : deriv (fun t : ℝ ↦ P.eval t) = fun t ↦ P.derivative.eval t :=
      funext fun t ↦ (P.hasDerivAt t).deriv
    rw [NikiforovUvarov.hypergeomOp_def, hd1, (P.derivative.hasDerivAt z).deriv] at hzode
    simpa [σ, τ, eval_add, eval_mul, eval_C] using hzode
  refine ⟨NikiforovUvarov.eigenvalue_eq_of_poly_hypergeom hdeg hP hQ, fun z ↦ ?_⟩
  rw [poly_deg2_deriv, poly_deg1_deriv, poly_deg1_deriv, eval_C, eval_C,
    NikiforovUvarov.eigenvalue_eq_of_poly_hypergeom hdeg hP hQ]; ring

/-- General Rodrigues theorem: for quadratic `σ`, linear `τ`, and smooth nonvanishing `ρ`
satisfying `(σ · ρ)' = τ · ρ` on `U`, the Rodrigues function solves the hypergeometric ODE
with eigenvalue `-n * t₁ - n * (n - 1) * s₂`. -/
theorem nu_rodrigues_solves_hypergeomOp {s₂ s₁ s₀ t₁ t₀ B : ℝ} {n : ℕ} {U : Set ℝ}
    {ρ : ℝ → ℝ} (hU : IsOpen U) (hρ_cd : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) ρ U)
    (hρ_ne : ∀ w ∈ U, ρ w ≠ 0)
    (hpearson : ∀ w ∈ U, HasDerivAt (fun t ↦ (C s₂ * X ^ 2 + C s₁ * X + C s₀).eval t * ρ t)
      ((C t₁ * X + C t₀).eval w * ρ w) w) {z : ℝ} (hz : z ∈ U) :
    let σ : ℝ[X] := C s₂ * X ^ 2 + C s₁ * X + C s₀; let τ : ℝ[X] := C t₁ * X + C t₀
    NikiforovUvarov.hypergeomOp σ τ (-(n : ℝ) * t₁ - (n : ℝ) * ((n : ℝ) - 1) * s₂)
      (fun t ↦ B * (ρ t)⁻¹ * iteratedDeriv n (fun s ↦ (σ.eval s) ^ n * ρ s) t) z = 0 := by
  intro σ τ; let u : ℝ → ℝ := fun t ↦ (σ.eval t) ^ n * ρ t
  let v : ℝ → ℝ := iteratedDeriv n u; let y₀ : ℝ → ℝ := fun t ↦ (ρ t)⁻¹ * v t
  let A : ℝ[X] := τ + C ((n : ℝ) - 1) * σ.derivative
  have hσ_d2 : σ.derivative.derivative = C (2 * s₂) := by
    rw [show σ = C s₂ * X ^ 2 + C s₁ * X + C s₀ from rfl, poly_deg2_deriv, poly_deg1_deriv]
  have hσ_d3 : derivative^[3] σ = 0 := by
    change σ.derivative.derivative.derivative = 0; rw [hσ_d2, derivative_C]
  have hA_d1 : A.derivative = C (t₁ + ((n : ℝ) - 1) * (2 * s₂)) := by
    dsimp only [A]; rw [derivative_add, show τ = C t₁ * X + C t₀ from rfl, poly_deg1_deriv,
      derivative_C_mul, hσ_d2, ← map_mul, ← map_add]
  have hA_d2 : derivative^[2] A = 0 := by
    change A.derivative.derivative = 0; rw [hA_d1, derivative_C]
  have hρ_at : ∀ w ∈ U, ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) ρ w :=
    fun w hw ↦ hρ_cd.contDiffAt (hU.mem_nhds hw)
  have hu_at : ∀ w ∈ U, ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) u w := fun w hw ↦
    ((contDiff_eval_poly σ _).pow n).contDiffAt.mul (hρ_at w hw)
  have hρ_d1 : ∀ w ∈ U, DifferentiableAt ℝ ρ w :=
    fun w hw ↦ (hρ_at w hw).differentiableAt (by norm_cast)
  have hρ_d2 : DifferentiableAt ℝ (deriv ρ) z := ((hρ_at z hz).derivWithin (m := (1 : ℕ))
    (by exact_mod_cast (by omega : 2 ≤ n + 2))).differentiableAt one_ne_zero
  have hρ_ode : ∀ w ∈ U, σ.eval w * deriv ρ w = (τ.eval w - σ.derivative.eval w) * ρ w :=
    fun w hw ↦ by
      linear_combination ((σ.hasDerivAt w).mul (hρ_d1 w hw).hasDerivAt).unique (hpearson w hw)
  have hu_ode : ∀ w ∈ U, σ.eval w * deriv u w = A.eval w * u w := fun w hw ↦ by
    have hpm : (n : ℝ) * (σ.eval w * (σ.eval w) ^ (n - 1)) = (n : ℝ) * (σ.eval w) ^ n := by
      cases n with | zero => simp | succ m => simp [pow_succ']
    rw [(((σ.hasDerivAt w).fun_pow n).fun_mul (hρ_d1 w hw).hasDerivAt).deriv]
    simp only [A, u, eval_add, eval_mul, eval_C]
    linear_combination (σ.derivative.eval w * ρ w) * hpm + (σ.eval w) ^ n * hρ_ode w hw
  have hLR0 := Filter.EventuallyEq.iteratedDeriv_eq (n + 1)
    (Filter.eventually_of_mem (hU.mem_nhds hz) hu_ode)
  have hdu_sub : ((n : ℝ) * ((n : ℝ) + 1) / 2) * (2 * s₂) *
      iteratedDeriv (n - 1) (deriv u) z = (n : ℝ) * ((n : ℝ) + 1) * s₂ * v z := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, ← iteratedDeriv_succ']; push_cast; ring
  have hσ2 : (derivative^[2] σ).eval z = 2 * s₂ := by
    change σ.derivative.derivative.eval z = 2 * s₂; rw [hσ_d2, eval_C]
  rw [iteratedDeriv_deg2_mul hσ_d3 ((hu_at z hz).derivWithin (m := ((n + 1 : ℕ) : WithTop ℕ∞))
      (by exact_mod_cast (by omega : n + 1 + 1 ≤ n + 2))),
    iteratedDeriv_deg2_mul (iterate_derivative_eq_zero_of_le hA_d2 (by omega))
      ((hu_at z hz).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))), hσ2,
    show (derivative^[2] A).eval z = 0 by rw [hA_d2, eval_zero],
    show iteratedDeriv n (deriv u) z = deriv v z by
      rw [← iteratedDeriv_succ', iteratedDeriv_succ],
    show iteratedDeriv (n + 1) (deriv u) z = deriv (deriv v) z by
      rw [← iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_succ],
    hdu_sub, iteratedDeriv_succ,
    show A.derivative.eval z = t₁ + ((n : ℝ) - 1) * (2 * s₂) by rw [hA_d1, eval_C]] at hLR0
  have hρ_d2_eq : σ.derivative.eval z * deriv ρ z + σ.eval z * deriv (deriv ρ) z =
      (t₁ - 2 * s₂) * ρ z + (τ.eval z - σ.derivative.eval z) * deriv ρ z := by
    have hτd : τ.derivative.eval z = t₁ := by
      rw [show τ = C t₁ * X + C t₀ from rfl, poly_deg1_deriv, eval_C]
    have hσd2z : σ.derivative.derivative.eval z = 2 * s₂ := by rw [hσ_d2, eval_C]
    exact ((σ.hasDerivAt z).mul hρ_d2.hasDerivAt).unique (((by
      simpa [hτd, hσd2z] using (τ.hasDerivAt z).fun_sub (σ.derivative.hasDerivAt z) :
      HasDerivAt (fun t ↦ τ.eval t - σ.derivative.eval t) (t₁ - 2 * s₂) z).mul
      (hρ_d1 z hz).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) hρ_ode))
  have hy0_at : ∀ w ∈ U, ContDiffAt ℝ 2 y₀ w := fun w hw ↦
    (((hρ_at w hw).of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))).inv (hρ_ne w hw)).mul
      (contDiffAt_iteratedDeriv n 2 (hu_at w hw))
  have hy0_d1 : ∀ w ∈ U, DifferentiableAt ℝ y₀ w :=
    fun w hw ↦ (hy0_at w hw).differentiableAt (by simp)
  have hy0_d2 : DifferentiableAt ℝ (deriv y₀) z := ((hy0_at z hz).derivWithin (m := (1 : ℕ))
    (by exact_mod_cast (by omega : 1 + 1 ≤ 2))).differentiableAt one_ne_zero
  have hv_ev : v =ᶠ[𝓝 z] fun t ↦ ρ t * y₀ t := Filter.eventually_of_mem (hU.mem_nhds hz)
    fun t ht ↦ by simp only [y₀]; rw [← mul_assoc, mul_inv_cancel₀ (hρ_ne t ht), one_mul]
  have hv_prod : deriv v =ᶠ[𝓝 z] fun t ↦ deriv ρ t * y₀ t + ρ t * deriv y₀ t := by
    filter_upwards [hU.mem_nhds hz, eventually_eventually_nhds.mpr hv_ev] with t ht hvt
    rw [Filter.EventuallyEq.deriv_eq hvt]
    exact ((hρ_d1 t ht).hasDerivAt.mul (hy0_d1 t ht).hasDerivAt).deriv
  have hv2' : deriv (deriv v) z =
      deriv (deriv ρ) z * y₀ z + 2 * deriv ρ z * deriv y₀ z + ρ z * deriv (deriv y₀) z := by
    rw [Filter.EventuallyEq.deriv_eq hv_prod, ((hρ_d2.hasDerivAt.fun_mul
      (hy0_d1 z hz).hasDerivAt).fun_add
      ((hρ_d1 z hz).hasDerivAt.fun_mul hy0_d2.hasDerivAt)).deriv]; ring
  have hy0_zero : NikiforovUvarov.hypergeomOp σ τ
      (-(n : ℝ) * t₁ - (n : ℝ) * ((n : ℝ) - 1) * s₂) y₀ z = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (hρ_ne z hz)
    rw [show A.eval z = τ.eval z + ((n : ℝ) - 1) * σ.derivative.eval z by
        simp only [A, eval_add, eval_mul, eval_C], show iteratedDeriv n u z = v z from rfl,
      hv2', hv_prod.self_of_nhds, hv_ev.self_of_nhds] at hLR0
    rw [NikiforovUvarov.hypergeomOp_def]
    linear_combination hLR0 - y₀ z * hρ_d2_eq - (2 * deriv y₀ z) * hρ_ode z hz
  rw [show (fun t ↦ B * (ρ t)⁻¹ * iteratedDeriv n (fun s ↦ (σ.eval s) ^ n * ρ s) t) =
      fun t ↦ B * y₀ t by ext t; simp only [y₀, v, u]; ring, NikiforovUvarov.hypergeomOp_def,
    show deriv (fun t ↦ B * y₀ t) = fun t ↦ B * deriv y₀ t from
      funext fun _ ↦ deriv_const_mul_field B, deriv_const_mul_field]
  rw [NikiforovUvarov.hypergeomOp_def] at hy0_zero; dsimp only; linear_combination B * hy0_zero

/-- Connection between the Rodrigues expression for `nuSigmaPoly` / `pearsonWeight` and
`NikiforovUvarov.rodrigues_eq_factorial_mul_jacobiPoly` on `(0, 1)`. -/
theorem nu_rodrigues_pearsonWeight_eq_jacobi (α β B : ℝ) (n : ℕ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    B * (NikiforovUvarov.pearsonWeight α β z)⁻¹ * iteratedDeriv n
        (fun t : ℝ ↦ (nuSigmaPoly.eval t) ^ n * NikiforovUvarov.pearsonWeight α β t) z =
      B * (n ! : ℝ) * (jacobiPoly ℝ α β n).eval (1 - 2 * z) := by
  have hev : (fun t : ℝ ↦ (nuSigmaPoly.eval t) ^ n * NikiforovUvarov.pearsonWeight α β t) =ᶠ[𝓝 z]
      (fun t : ℝ ↦ t ^ ((n : ℝ) + α) * (1 - t) ^ ((n : ℝ) + β)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hz0 hz1) fun t ht ↦ ?_; dsimp only
    rw [nuSigmaPoly_eval, NikiforovUvarov.pearsonWeight_def, show t - t ^ 2 = t * (1 - t) by ring,
      mul_pow, Real.rpow_add ht.1, Real.rpow_add (sub_pos.mpr ht.2), Real.rpow_natCast,
      Real.rpow_natCast]; ring
  rw [hev.iteratedDeriv_eq n, mul_assoc,
    NikiforovUvarov.rodrigues_eq_factorial_mul_jacobiPoly α β n hz0 hz1]; ring

/-- The Pearson–Rodrigues function solves the Jacobi hypergeometric-type ODE on `(0, 1)`. -/
theorem nu_rodrigues_pearsonWeight_solves_hypergeomOp (α β B : ℝ) (n : ℕ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    NikiforovUvarov.hypergeomOp nuSigmaPoly (C (α + 1) - C (α + β + 2) * X)
      ((n : ℝ) * ((n : ℝ) + α + β + 1))
      (fun t : ℝ ↦ B * (NikiforovUvarov.pearsonWeight α β t)⁻¹ * iteratedDeriv n
        (fun s : ℝ ↦ (nuSigmaPoly.eval s) ^ n * NikiforovUvarov.pearsonWeight α β s) t)
      z = 0 := by
  let g : ℝ → ℝ := fun t ↦ (jacobiPoly ℝ α β n).eval (1 - 2 * t)
  have hev : (fun t : ℝ ↦ B * (NikiforovUvarov.pearsonWeight α β t)⁻¹ * iteratedDeriv n
      (fun s : ℝ ↦ (nuSigmaPoly.eval s) ^ n * NikiforovUvarov.pearsonWeight α β s) t) =ᶠ[𝓝 z]
      fun t ↦ (B * (n ! : ℝ)) * g t := Filter.eventually_of_mem (Ioo_mem_nhds hz0 hz1)
    fun t ht ↦ nu_rodrigues_pearsonWeight_eq_jacobi α β B n ht.1 ht.2
  have hd1 : deriv (fun t : ℝ ↦ B * (NikiforovUvarov.pearsonWeight α β t)⁻¹ * iteratedDeriv n
      (fun s : ℝ ↦ (nuSigmaPoly.eval s) ^ n * NikiforovUvarov.pearsonWeight α β s) t) =ᶠ[𝓝 z]
      fun t ↦ (B * (n ! : ℝ)) * deriv g t := by
    filter_upwards [eventually_eventually_nhds.mpr hev] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht, deriv_const_mul_field]
  have hσ : nuSigmaPoly.eval z = (X * ((1 : ℝ[X]) - X)).eval z := by
    simp only [nuSigmaPoly_eval, eval_mul, eval_sub, eval_X, eval_one]; ring
  have hode := NikiforovUvarov.jacobiPoly_one_sub_two_mul_hypergeomOp α β n z
  rw [NikiforovUvarov.hypergeomOp_def] at hode ⊢
  rw [Filter.EventuallyEq.deriv_eq hd1, deriv_const_mul_field, hd1.self_of_nhds,
    nu_rodrigues_pearsonWeight_eq_jacobi α β B n hz0 hz1, hσ]
  linear_combination (B * (n ! : ℝ)) * hode

end GeneralNUMethod

section RadialTransformAndDiscriminant

/-- Limit of `z(r) = exp (-r / b)` as `r → ∞` for `b > 0`. -/
theorem tendsto_expCoord_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (NikiforovUvarov.expCoord 1 b⁻¹) atTop (𝓝 0) := by
  rw [show NikiforovUvarov.expCoord 1 b⁻¹ = fun r ↦ Real.exp (-b⁻¹ * r) from
    _root_.funext fun r ↦ by rw [NikiforovUvarov.expCoord_def, one_mul]]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hb)) tendsto_id)

/-- Right-hand limit of `z(r) = exp (-r / b)` as `r → 0⁺`. -/
theorem tendsto_expCoord_zero_right (b : ℝ) :
    Tendsto (NikiforovUvarov.expCoord 1 b⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (NikiforovUvarov.expCoord 1 b⁻¹) := by
    rw [show NikiforovUvarov.expCoord 1 b⁻¹ = fun r ↦ Real.exp (-b⁻¹ * r) from
      _root_.funext fun r ↦ by rw [NikiforovUvarov.expCoord_def, one_mul]]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  simpa [NikiforovUvarov.expCoord_zero] using
    (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

/-- Exact transformation between `approxRadialSchrodingerOp` and `transformedRadialOp`. -/
theorem approxRadialSchrodingerOp_eq_transformedRadialOp {hbar μ b α A E ε : ℝ} {l : ℕ}
    {Y R : ℝ → ℝ} {r : ℝ} (hhbar : 0 < hbar) (hμ : 0 < μ) (hb : 0 < b) (hr : 0 < r)
    (hε : ε ^ 2 = -(2 * μ * b ^ 2 * E / hbar ^ 2))
    (hY1 : ∀ᶠ w in 𝓝 (NikiforovUvarov.expCoord 1 b⁻¹ r), DifferentiableAt ℝ Y w)
    (hY2 : DifferentiableAt ℝ (deriv Y) (NikiforovUvarov.expCoord 1 b⁻¹ r))
    (hR : ∀ t, 0 < t → R t = Y (NikiforovUvarov.expCoord 1 b⁻¹ t)) :
    approxRadialSchrodingerOp hbar μ b α A l E R r =
      b⁻¹ ^ 2 * (NikiforovUvarov.expCoord 1 b⁻¹ r) ^ 2 *
        transformedRadialOp A ε α l Y (NikiforovUvarov.expCoord 1 b⁻¹ r) := by
  set z : ℝ := NikiforovUvarov.expCoord 1 b⁻¹ r
  have hz0 : 0 < z := NikiforovUvarov.expCoord_pos one_pos b⁻¹ r
  have hz1 : z < 1 := NikiforovUvarov.expCoord_lt_one le_rfl (inv_pos.mpr hb) hr
  have hevR : R =ᶠ[𝓝 r] fun t ↦ Y (NikiforovUvarov.expCoord 1 b⁻¹ t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ hR t ht
  have hd2 : deriv (deriv R) r = b⁻¹ ^ 2 * z ^ 2 * (deriv (deriv Y) z + z⁻¹ * deriv Y z) := by
    rw [Filter.EventuallyEq.deriv_eq hevR.deriv]
    exact (NikiforovUvarov.hasDerivAt_deriv_comp_expCoord one_pos hY1 hY2).deriv
  have hexp1 : Real.exp (-r / b) = z := by
    dsimp only [z]; rw [NikiforovUvarov.expCoord_def, one_mul]; congr 1; ring
  have hexp2 : Real.exp (-2 * r / b) = z ^ 2 := by
    rw [show -2 * r / b = -r / b + -r / b by ring, Real.exp_add, hexp1]; ring
  have hE : E = -(hbar ^ 2 * ε ^ 2 / (2 * μ * b ^ 2)) := by
    rw [hε]; field_simp [hhbar.ne', hμ.ne', hb.ne']
  rw [approxRadialSchrodingerOp_def, transformedRadialOp_def, hd2, hR r hr,
    show NikiforovUvarov.expCoord 1 b⁻¹ r = z from rfl, manningRosenPotential_def,
    greeneAldrichInvSq_def, hexp1, hexp2, hE]
  field_simp [hhbar.ne', hμ.ne', hb.ne', hz0.ne', (sub_pos.mpr hz1).ne']; ring

/-- Zero equivalence between `approxRadialSchrodingerOp` and `transformedRadialOp`. -/
theorem approxRadialSchrodingerOp_eq_zero_iff_transformedRadialOp {hbar μ b α A E ε : ℝ} {l : ℕ}
    {Y R : ℝ → ℝ} {r : ℝ} (hhbar : 0 < hbar) (hμ : 0 < μ) (hb : 0 < b) (hr : 0 < r)
    (hε : ε ^ 2 = -(2 * μ * b ^ 2 * E / hbar ^ 2))
    (hY1 : ∀ᶠ w in 𝓝 (NikiforovUvarov.expCoord 1 b⁻¹ r), DifferentiableAt ℝ Y w)
    (hY2 : DifferentiableAt ℝ (deriv Y) (NikiforovUvarov.expCoord 1 b⁻¹ r))
    (hR : ∀ t, 0 < t → R t = Y (NikiforovUvarov.expCoord 1 b⁻¹ t)) :
    approxRadialSchrodingerOp hbar μ b α A l E R r = 0 ↔
      transformedRadialOp A ε α l Y (NikiforovUvarov.expCoord 1 b⁻¹ r) = 0 := by
  rw [approxRadialSchrodingerOp_eq_transformedRadialOp hhbar hμ hb hr hε hY1 hY2 hR, mul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero 2 (inv_pos.mpr hb).ne')
      (pow_ne_zero 2 (NikiforovUvarov.expCoord_pos one_pos b⁻¹ r).ne'))]

/-- Exact scaling identity between `transformedRadialOp` and
`NikiforovUvarov.generalizedHypergeomOp` for `z ∉ {0, 1}`. -/
theorem transformedRadialOp_eq_generalizedHypergeomOp (A ε α : ℝ) (l : ℕ) (Y : ℝ → ℝ)
    {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (nuSigmaPoly.eval z) ^ 2 * transformedRadialOp A ε α l Y z =
      NikiforovUvarov.generalizedHypergeomOp nuSigmaPoly nuTauTildePoly
        (nuSigmaTildePoly A ε α l) Y z := by
  rw [transformedRadialOp_def, NikiforovUvarov.generalizedHypergeomOp_def, nuSigmaPoly_eval,
    nuTauTildePoly_eval, nuSigmaTildePoly_eval]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  field_simp [hz0, h1z, mul_ne_zero hz0 h1z]; ring

/-- Zero equivalence between `transformedRadialOp` and `generalizedHypergeomOp`. -/
theorem transformedRadialOp_eq_zero_iff_generalizedHypergeomOp (A ε α : ℝ) (l : ℕ)
    (Y : ℝ → ℝ) {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    transformedRadialOp A ε α l Y z = 0 ↔
      NikiforovUvarov.generalizedHypergeomOp nuSigmaPoly nuTauTildePoly
        (nuSigmaTildePoly A ε α l) Y z = 0 := by
  rw [← transformedRadialOp_eq_generalizedHypergeomOp A ε α l Y hz0 hz1, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (by
      rw [nuSigmaPoly_eval, show z - z ^ 2 = z * (1 - z) by ring]
      exact mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm)))]

/-- Squared parameter identity `a ^ 2 = (1 - 2 α) ^ 2 + 4 l (l + 1)`. -/
theorem nuParamA_sq (α : ℝ) (l : ℕ) :
    (nuParamA α l) ^ 2 = (1 - 2 * α) ^ 2 + 4 * (l : ℝ) * ((l : ℝ) + 1) := by
  rw [nuParamA_def, Real.sq_sqrt (by positivity)]

private lemma nuSigmaPoly_deriv_eq : nuSigmaPoly.derivative = 1 - C 2 * X := by
  rw [nuSigmaPoly_def, derivative_sub, derivative_X, derivative_X_pow]; norm_num

/-- Explicit quadratic expansion of the Nikiforov–Uvarov square-root radicand. -/
theorem nu_discriminant_radicand_eq (A ε α k : ℝ) (l : ℕ) :
    (C (1 / 2 : ℝ) * (nuSigmaPoly.derivative - nuTauTildePoly)) ^ 2 -
        nuSigmaTildePoly A ε α l + C k * nuSigmaPoly =
      C (1 / 4 : ℝ) * (C (1 + 4 * (A + ε ^ 2 + α * (α - 1) - k)) * X ^ 2 +
        C (4 * (k - (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)))) * X + C (4 * ε ^ 2)) := by
  refine Polynomial.funext fun z ↦ ?_; rw [nuSigmaPoly_deriv_eq]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    nuTauTildePoly_eval, nuSigmaTildePoly_eval, nuSigmaPoly_eval]; ring

/-- Zero-discriminant condition `a₂ ^ 2 - 4 a₁ a₃ = 0` determining `k = A - l (l + 1) ± a ε`. -/
theorem nu_discriminant_eq_zero_iff (A ε α k : ℝ) (l : ℕ) :
    (4 * (k - (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)))) ^ 2 -
        4 * (1 + 4 * (A + ε ^ 2 + α * (α - 1) - k)) * (4 * ε ^ 2) = 0 ↔
      k = A - (l : ℝ) * ((l : ℝ) + 1) + nuParamA α l * ε ∨
        k = A - (l : ℝ) * ((l : ℝ) + 1) - nuParamA α l * ε := by
  have hfac :
      (4 * (k - (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)))) ^ 2 -
          4 * (1 + 4 * (A + ε ^ 2 + α * (α - 1) - k)) * (4 * ε ^ 2) =
        16 * (k - (A - (l : ℝ) * ((l : ℝ) + 1) + nuParamA α l * ε)) *
          (k - (A - (l : ℝ) * ((l : ℝ) + 1) - nuParamA α l * ε)) := by
    linear_combination 16 * ε ^ 2 * nuParamA_sq α l
  rw [hfac]; exact ⟨fun h ↦ (mul_eq_zero.mp h).imp
    (fun h1 ↦ sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))) sub_eq_zero.mp,
    fun h ↦ by rcases h with rfl | rfl <;> ring⟩

/-- Exact square factorization of the radicand for `k = A - l(l+1) - aε`. -/
theorem nu_radicand_factor_neg (A ε α : ℝ) (l : ℕ) :
    (C (1 / 2 : ℝ) * (nuSigmaPoly.derivative - nuTauTildePoly)) ^ 2 -
        nuSigmaTildePoly A ε α l +
        C (A - (l : ℝ) * ((l : ℝ) + 1) - nuParamA α l * ε) * nuSigmaPoly =
      (C ε - C (ε + nuParamA α l / 2) * X) ^ 2 := by
  rw [nu_discriminant_radicand_eq]; refine Polynomial.funext fun z ↦ ?_
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
  linear_combination -(1 / 4 : ℝ) * z ^ 2 * nuParamA_sq α l

/-- Selected `nuPiPoly ε α l` satisfies the Riccati identity with `k = A - l(l+1) - aε`. -/
theorem nu_selected_riccati (A ε α : ℝ) (l : ℕ) :
    (nuPiPoly ε α l) ^ 2 + nuPiPoly ε α l * (nuTauTildePoly - nuSigmaPoly.derivative) +
        nuSigmaTildePoly A ε α l =
      C (A - (l : ℝ) * ((l : ℝ) + 1) - nuParamA α l * ε) * nuSigmaPoly := by
  have hpi : nuPiPoly ε α l = C (1 / 2 : ℝ) * (nuSigmaPoly.derivative - nuTauTildePoly) +
      C 1 * (C ε - C (ε + nuParamA α l / 2) * X) := Polynomial.funext fun z ↦ by
    rw [nuSigmaPoly_deriv_eq]; simp only [nuPiPoly_eval, eval_add, eval_sub, eval_mul, eval_C,
      eval_X, eval_one, nuTauTildePoly_eval]; ring
  rw [hpi]
  exact nu_pi_quadratic_root_satisfies_riccati (by norm_num) (nu_radicand_factor_neg A ε α l)

/-- Relation `τ(X) = τ̃(X) + 2 π(X)` for the selected gauge polynomial. -/
theorem nuTauTildePoly_add_two_mul_nuPiPoly (ε α : ℝ) (l : ℕ) :
    nuTauTildePoly + C 2 * nuPiPoly ε α l = nuTauPoly ε α l :=
  Polynomial.funext fun z ↦ by
    simp only [eval_add, eval_mul, eval_C, nuTauTildePoly_eval, nuPiPoly_eval, nuTauPoly_eval]
    ring

/-- Constant derivative `τ'(z) = -(2 + 2 ε + a)`. -/
theorem deriv_nuTauPoly (ε α : ℝ) (l : ℕ) (z : ℝ) :
    deriv (fun t ↦ (nuTauPoly ε α l).eval t) z = -(2 + 2 * ε + nuParamA α l) := by
  rw [((nuTauPoly ε α l).hasDerivAt z).deriv, nuTauPoly_def]
  simp only [derivative_sub, derivative_C, derivative_mul, zero_mul, zero_add, derivative_X,
    mul_one, eval_sub, eval_zero, eval_C]; ring

/-- Nonnegativity `0 ≤ a`. -/
theorem nuParamA_nonneg (α : ℝ) (l : ℕ) : 0 ≤ nuParamA α l := by
  rw [nuParamA_def]; exact Real.sqrt_nonneg _

/-- Strict negativity `τ'(z) < 0` when `0 ≤ ε`. -/
theorem deriv_nuTauPoly_neg {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) (l : ℕ) (z : ℝ) :
    deriv (fun t ↦ (nuTauPoly ε α l).eval t) z < 0 := by
  rw [deriv_nuTauPoly]; linarith [nuParamA_nonneg α l]

end RadialTransformAndDiscriminant

section SpectrumAndCriticalCoupling

/-- Lower bound `-1 / 2 ≤ Λ`. -/
theorem nuLambda_ge_neg_half (α : ℝ) (l : ℕ) : -(1 / 2 : ℝ) ≤ nuLambda α l := by
  rw [nuLambda_def]; linarith [nuParamA_nonneg α l]

/-- Lower bound `1 / 2 ≤ Λ + 1`. -/
theorem nuLambda_add_one_ge_half (α : ℝ) (l : ℕ) : (1 / 2 : ℝ) ≤ nuLambda α l + 1 := by
  linarith [nuLambda_ge_neg_half α l]

/-- Positivity `0 < Λ + 1`. -/
theorem nuLambda_add_one_pos (α : ℝ) (l : ℕ) : 0 < nuLambda α l + 1 := by
  linarith [nuLambda_add_one_ge_half α l]

/-- Positivity `0 < n + 1 + Λ` for all `n : ℕ`. -/
theorem nat_add_one_add_nuLambda_pos (α : ℝ) (n l : ℕ) : 0 < (n : ℝ) + 1 + nuLambda α l := by
  linarith [nuLambda_add_one_pos α l, Nat.cast_nonneg (α := ℝ) n]

/-- Evaluation of `λ = k + π'(z)` for the selected branch. -/
theorem nu_lambda_eq (A ε α : ℝ) (l : ℕ) (z : ℝ) :
    (A - (l : ℝ) * ((l : ℝ) + 1) - nuParamA α l * ε) + (nuPiPoly ε α l).derivative.eval z =
      A - (l : ℝ) * ((l : ℝ) + 1) - (1 + nuParamA α l) * (1 / 2 + ε) := by
  have hpi : nuPiPoly ε α l = C (-(1 / 2 + ε + nuParamA α l / 2)) * X + C ε :=
    Polynomial.funext fun t ↦ by
      simp only [nuPiPoly_eval, eval_add, eval_mul, eval_C, eval_X]; ring
  rw [hpi, poly_deg1_deriv, eval_C]; ring

/-- Evaluation of `-n τ'(z) - n(n-1)/2 · σ''(z)`. -/
theorem nu_lambda_n_eq (ε α : ℝ) (n l : ℕ) (z : ℝ) :
    -(n : ℝ) * (nuTauPoly ε α l).derivative.eval z -
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * nuSigmaPoly.derivative.derivative.eval z =
      (n : ℝ) * (1 + (n : ℝ) + nuParamA α l + 2 * ε) := by
  have hσd : nuSigmaPoly.derivative.derivative.eval z = -2 := by
    rw [nuSigmaPoly_deriv_eq, derivative_sub, derivative_one, zero_sub, derivative_C_mul,
      derivative_X, mul_one, eval_neg, eval_C]
  rw [hσd, nuTauPoly_def]
  simp only [derivative_sub, derivative_C, derivative_mul, zero_mul, zero_add, derivative_X,
    mul_one, eval_sub, eval_zero, eval_C]; ring

/-- Quantization equivalence `λ = λ_n ↔ ε = nuEnergyParam α A n l`. -/
theorem nu_quantization_iff (α A ε : ℝ) (n l : ℕ) :
    A - (l : ℝ) * ((l : ℝ) + 1) - (1 + nuParamA α l) * (1 / 2 + ε) =
        (n : ℝ) * (1 + (n : ℝ) + nuParamA α l + 2 * ε) ↔
      ε = nuEnergyParam α A n l := by
  rw [nuEnergyParam_def, show nuParamA α l = 2 * nuLambda α l + 1 by rw [nuLambda_def]; ring,
    eq_div_iff (mul_ne_zero two_ne_zero (nat_add_one_add_nuLambda_pos α n l).ne')]
  constructor <;> intro h <;> linarith

/-- Counterexample showing that at `α = 0, A = 10, n = 0, l = 1`, `nuEnergyParamLit = -3 / 2 < 0`
and fails the quantization equation even though `A > A_c`. -/
theorem nuEnergyParamLit_counterexample :
    nuEnergyParamLit 0 10 0 1 = -(3 / 2 : ℝ) ∧ nuEnergyParamLit 0 10 0 1 < 0 ∧
      criticalCoupling 0 0 1 = 4 ∧ criticalCoupling 0 0 1 < (10 : ℝ) ∧
      (10 : ℝ) - ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) -
          (1 + nuParamA 0 1) * (1 / 2 + nuEnergyParamLit 0 10 0 1) ≠
        ((0 : ℕ) : ℝ) * (1 + ((0 : ℕ) : ℝ) + nuParamA 0 1 + 2 * nuEnergyParamLit 0 10 0 1) := by
  have ha : nuParamA 0 1 = 3 := by
    rw [nuParamA_def, show (1 - 2 * (0 : ℝ)) ^ 2 + 4 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) =
      3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam : nuLambda 0 1 = 1 := by rw [nuLambda_def, ha]; norm_num
  have hcrit : criticalCoupling 0 0 1 = 4 := by rw [criticalCoupling_def, hlam]; norm_num
  have hlit : nuEnergyParamLit 0 10 0 1 = -(3 / 2 : ℝ) := by
    rw [nuEnergyParamLit_def, hlam]; norm_num
  refine ⟨hlit, by rw [hlit]; norm_num, hcrit, by rw [hcrit]; norm_num, ?_⟩
  rw [ha, hlit]; norm_num

/-- Discrete bound-state energy `E_{nl} = -(hbar ^ 2 / (2 μ b ^ 2)) * ε ^ 2`. -/
theorem energyLevel_eq_neg_sq_nuEnergyParam (hbar μ b α A : ℝ) (n l : ℕ) :
    -(hbar ^ 2 / (2 * μ * b ^ 2)) * (nuEnergyParam α A n l) ^ 2 =
      energyLevel hbar μ b α A n l := by
  rw [energyLevel_def, nuEnergyParam_def]; congr 1; rw [← neg_sq]; congr 2; ring

/-- Parameter `a` is invariant under `α ↦ 1 - α`. -/
theorem nuParamA_one_sub_alpha (α : ℝ) (l : ℕ) : nuParamA (1 - α) l = nuParamA α l := by
  rw [nuParamA_def, nuParamA_def]; congr 1; ring

/-- Effective angular momentum `Λ` is invariant under `α ↦ 1 - α`. -/
theorem nuLambda_one_sub_alpha (α : ℝ) (l : ℕ) : nuLambda (1 - α) l = nuLambda α l := by
  rw [nuLambda_def, nuLambda_def, nuParamA_one_sub_alpha]

/-- Energy eigenvalue `E_{nl}` is invariant under `α ↦ 1 - α`. -/
theorem energyLevel_one_sub_alpha (hbar μ b α A : ℝ) (n l : ℕ) :
    energyLevel hbar μ b (1 - α) A n l = energyLevel hbar μ b α A n l := by
  rw [energyLevel_def, energyLevel_def, nuLambda_one_sub_alpha]

/-- Expanded algebraic form of the critical coupling `A_c`. -/
theorem criticalCoupling_eq (α : ℝ) (n l : ℕ) :
    criticalCoupling α n l =
      ((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l := by
  rw [criticalCoupling_def]; ring

/-- Representation `ε = (A - A_c) / (2 (n + 1 + Λ))`. -/
theorem nuEnergyParam_eq_sub_criticalCoupling (α A : ℝ) (n l : ℕ) :
    nuEnergyParam α A n l =
      (A - criticalCoupling α n l) / (2 * ((n : ℝ) + 1 + nuLambda α l)) := by
  rw [nuEnergyParam_def, criticalCoupling_eq]

/-- Positivity of `ε` characterizes couplings strictly above `A_c`. -/
theorem nuEnergyParam_pos_iff_gt_criticalCoupling (α A : ℝ) (n l : ℕ) :
    0 < nuEnergyParam α A n l ↔ criticalCoupling α n l < A := by
  rw [nuEnergyParam_eq_sub_criticalCoupling,
    div_pos_iff_of_pos_right (mul_pos two_pos (nat_add_one_add_nuLambda_pos α n l)), sub_pos]

/-- Zero-energy characterization `E_{nl} = 0 ↔ A = A_c`. -/
theorem energyLevel_eq_zero_iff {hbar μ b : ℝ} (hhbar : 0 < hbar) (hμ : 0 < μ) (hb : 0 < b)
    (α A : ℝ) (n l : ℕ) : energyLevel hbar μ b α A n l = 0 ↔ A = criticalCoupling α n l := by
  have hfac : -(hbar ^ 2 / (2 * μ * b ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (by positivity : 0 < hbar ^ 2 / (2 * μ * b ^ 2)).ne'
  rw [← energyLevel_eq_neg_sq_nuEnergyParam, mul_eq_zero,
    or_iff_right_of_imp (fun h ↦ absurd h hfac), sq_eq_zero_iff,
    nuEnergyParam_eq_sub_criticalCoupling, div_eq_zero_iff,
    or_iff_left (mul_pos two_pos (nat_add_one_add_nuLambda_pos α n l)).ne', sub_eq_zero]

/-- Strict bound-state negativity `E_{nl} < 0` when `A > A_c`. -/
theorem energyLevel_neg_of_gt_criticalCoupling {hbar μ b : ℝ} (hhbar : 0 < hbar) (hμ : 0 < μ)
    (hb : 0 < b) {α A : ℝ} {n l : ℕ} (hA : criticalCoupling α n l < A) :
    energyLevel hbar μ b α A n l < 0 := by
  rw [← energyLevel_eq_neg_sq_nuEnergyParam]
  have hfac : 0 < hbar ^ 2 / (2 * μ * b ^ 2) := by positivity
  nlinarith [sq_pos_of_pos ((nuEnergyParam_pos_iff_gt_criticalCoupling α A n l).mpr hA)]

end SpectrumAndCriticalCoupling

section WavefunctionProperties

private lemma nu_canonical_params (α A : ℝ) (n l : ℕ) :
    let ε : ℝ := nuEnergyParam α A n l; let q : ℝ := nuLambda α l + 1
    q * (q - 1) = ε ^ 2 + (-(A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1))) +
        (A + ε ^ 2 + α * (α - 1)) ∧ ((n : ℝ) + ε + q) ^ 2 = A + ε ^ 2 + α * (α - 1) := by
  intro ε q; have hlam : nuLambda α l = (-1 + nuParamA α l) / 2 := nuLambda_def α l
  have hq : q * (q - 1) = (l : ℝ) * ((l : ℝ) + 1) + α * (α - 1) := by
    dsimp only [q]; rw [hlam]; linear_combination (1 / 4 : ℝ) * nuParamA_sq α l
  have hquant := (nu_quantization_iff α A ε n l).mpr rfl
  rw [show nuParamA α l = 2 * nuLambda α l + 1 by rw [hlam]; ring] at hquant
  exact ⟨by dsimp only [q] at hq ⊢; linarith, by dsimp only [q]; linear_combination -hquant + hq⟩

/-- Gauge-factor differential equation `σ(z) · φ'(z) = π(z) · φ(z)` on `(0, 1)`. -/
theorem nu_gauge_factor_ode (ε α : ℝ) (l : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    nuSigmaPoly.eval z * deriv (fun t : ℝ ↦ t ^ ε * (1 - t) ^ (nuLambda α l + 1)) z =
      (nuPiPoly ε α l).eval z * (z ^ ε * (1 - z) ^ (nuLambda α l + 1)) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (nuLambda α l + 1))
      (-(nuLambda α l + 1) * (1 - z) ^ (nuLambda α l + 1 - 1)) z :=
    ((Real.hasDerivAt_rpow_const (p := nuLambda α l + 1) (Or.inl h1z.ne')).comp z
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))).congr_deriv (by ring)
  rw [((Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).fun_mul hd2).deriv,
    nuSigmaPoly_eval, nuPiPoly_eval]
  have hz_id : z * z ^ (ε - 1) = z ^ ε := by
    rw [Real.rpow_sub hz0, Real.rpow_one, mul_div_cancel₀ _ hz0.ne']
  have h1z_id : (1 - z) * (1 - z) ^ (nuLambda α l + 1 - 1) = (1 - z) ^ (nuLambda α l + 1) := by
    rw [Real.rpow_sub h1z, Real.rpow_one, mul_div_cancel₀ _ h1z.ne']
  calc (z - z ^ 2) * (ε * z ^ (ε - 1) * (1 - z) ^ (nuLambda α l + 1) +
        z ^ ε * (-(nuLambda α l + 1) * (1 - z) ^ (nuLambda α l + 1 - 1)))
      = ε * (z * z ^ (ε - 1)) * (1 - z) * (1 - z) ^ (nuLambda α l + 1) - (nuLambda α l + 1) *
          z * z ^ ε * ((1 - z) * (1 - z) ^ (nuLambda α l + 1 - 1)) := by ring
    _ = _ := by rw [hz_id, h1z_id, nuLambda_def]; ring

/-- Pearson weight ODE `(σ · ρ)'(z) = τ(z) · ρ(z)` on `(0, 1)`. -/
theorem nu_pearson_weight_ode (ε α : ℝ) (l : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t ↦ nuSigmaPoly.eval t *
        NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) t)
      ((nuTauPoly ε α l).eval z *
        NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) z) z := by
  rw [show (fun t ↦ nuSigmaPoly.eval t *
        NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) t) =
      fun t ↦ t * (1 - t) * NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) t from
    funext fun t ↦ by rw [nuSigmaPoly_eval]; ring]
  exact (NikiforovUvarov.hasDerivAt_sigma_mul_pearsonWeight (2 * ε) (2 * nuLambda α l + 1)
    hz0 hz1).congr_deriv (by rw [nuTauPoly_eval, nuLambda_def]; ring)

/-- Rodrigues polynomial representation `y_{nl}(z) = B * n! * P_n^{(2 ε, 2 Λ + 1)}(1 - 2 z)`. -/
theorem nu_rodrigues_y_eq_jacobi (ε α B : ℝ) (n l : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    B * (NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) z)⁻¹ *
        iteratedDeriv n (fun t : ℝ ↦ (nuSigmaPoly.eval t) ^ n *
          NikiforovUvarov.pearsonWeight (2 * ε) (2 * nuLambda α l + 1) t) z =
      B * (n ! : ℝ) * (jacobiPoly ℝ (2 * ε) (2 * nuLambda α l + 1) n).eval (1 - 2 * z) :=
  nu_rodrigues_pearsonWeight_eq_jacobi (2 * ε) (2 * nuLambda α l + 1) B n hz0 hz1

/-- Explicit gauge-times-Jacobi factorization of `nuZSol`. -/
theorem nuZSol_eq_explicit (N α A : ℝ) (n l : ℕ) (z : ℝ) :
    nuZSol N α A n l z = N * (z ^ (nuEnergyParam α A n l) * (1 - z) ^ (nuLambda α l + 1)) *
      (jacobiPoly ℝ (2 * nuEnergyParam α A n l) (2 * nuLambda α l + 1) n).eval (1 - 2 * z) := by
  rw [nuZSol_def, NikiforovUvarov.canonicalSol_def,
    show 2 * (nuLambda α l + 1) - 1 = 2 * nuLambda α l + 1 by ring]; ring

/-- The Jacobi-coordinate eigenfunction `nuZSol` solves `transformedRadialOp` on `(0, 1)`. -/
theorem nuZSol_ode (N α A : ℝ) (n l : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    transformedRadialOp A (nuEnergyParam α A n l) α l (nuZSol N α A n l) z = 0 := by
  obtain ⟨hq, hquant⟩ := nu_canonical_params α A n l
  have hode := NikiforovUvarov.canonicalSol_ode hz0 hz1 rfl hq hquant
  have hd1 : deriv (nuZSol N α A n l) = fun t ↦ N * deriv
      (NikiforovUvarov.canonicalSol (nuEnergyParam α A n l) (nuLambda α l + 1) n) t := by
    rw [funext (nuZSol_def N α A n l)]; ext t; rw [deriv_const_mul_field]
  rw [transformedRadialOp_def, hd1, deriv_const_mul_field, nuZSol_def,
    show (1 - z) / (z * (1 - z)) = z⁻¹ by field_simp [hz0.ne', (sub_pos.mpr hz1).ne']]
  linear_combination N * hode

/-- Main radial eigenfunction theorem: `radialWavefunction` solves `approxRadialSchrodingerOp`
for all `hbar, μ, b, r > 0` at energy `E_{nl}`. -/
theorem radialWavefunction_solves_approxSchrodinger {hbar μ b : ℝ} (hhbar : 0 < hbar)
    (hμ : 0 < μ) (hb : 0 < b) (N α A : ℝ) (n l : ℕ) {r : ℝ} (hr : 0 < r) :
    approxRadialSchrodingerOp hbar μ b α A l (energyLevel hbar μ b α A n l)
      (radialWavefunction N b α A n l) r = 0 := by
  obtain ⟨hq, hquant⟩ := nu_canonical_params α A n l
  have hode := NikiforovUvarov.radialCanonicalSol_ode (c := 1) (β := b⁻¹) one_pos le_rfl
    (inv_pos.mpr hb) hr rfl hq hquant
  set z : ℝ := NikiforovUvarov.expCoord 1 b⁻¹ r
  have hz1 : z < 1 := NikiforovUvarov.expCoord_lt_one le_rfl (inv_pos.mpr hb) hr
  have hexp1 : Real.exp (-r / b) = z := by
    dsimp only [z]; rw [NikiforovUvarov.expCoord_def, one_mul]; congr 1; ring
  have hexp2 : Real.exp (-2 * r / b) = z ^ 2 := by
    rw [show -2 * r / b = -r / b + -r / b by ring, Real.exp_add, hexp1]; ring
  have hE : energyLevel hbar μ b α A n l =
      -(hbar ^ 2 * (nuEnergyParam α A n l) ^ 2 / (2 * μ * b ^ 2)) := by
    rw [← energyLevel_eq_neg_sq_nuEnergyParam]; ring
  have hd1 : deriv (radialWavefunction N b α A n l) = fun t ↦ N * deriv
      (NikiforovUvarov.radialCanonicalSol 1 b⁻¹ (nuEnergyParam α A n l) (nuLambda α l + 1) n)
      t := by
    rw [funext (radialWavefunction_def N b α A n l)]; ext t; rw [deriv_const_mul_field]
  have hd2 : deriv (deriv (radialWavefunction N b α A n l)) r = N * deriv (deriv
      (NikiforovUvarov.radialCanonicalSol 1 b⁻¹ (nuEnergyParam α A n l)
        (nuLambda α l + 1) n)) r := by rw [hd1, deriv_const_mul_field]
  have hpot : 2 * μ * (-(hbar ^ 2 * (nuEnergyParam α A n l) ^ 2 / (2 * μ * b ^ 2)) -
        hbar ^ 2 / (2 * μ * b ^ 2) *
          (α * (α - 1) * z ^ 2 / (1 - z) ^ 2 - A * z / (1 - z))) / hbar ^ 2 -
        (l : ℝ) * ((l : ℝ) + 1) * (1 / b ^ 2 * (z / (1 - z) ^ 2)) =
      b⁻¹ ^ 2 * (-(nuEnergyParam α A n l) ^ 2 -
        (-(A + 2 * (nuEnergyParam α A n l) ^ 2 - (l : ℝ) * ((l : ℝ) + 1))) * z -
        (A + (nuEnergyParam α A n l) ^ 2 + α * (α - 1)) * z ^ 2) / (1 - z) ^ 2 := by
    field_simp [hhbar.ne', hμ.ne', hb.ne', (sub_pos.mpr hz1).ne']; ring
  rw [approxRadialSchrodingerOp_def, hd2, radialWavefunction_def, manningRosenPotential_def,
    greeneAldrichInvSq_def, hexp1, hexp2, hE, hpot]
  linear_combination N * hode

/-- Boundary vanishing of `radialWavefunction` as `r → 0⁺`. -/
theorem tendsto_radialWavefunction_zero_right (N b α A : ℝ) (n l : ℕ) :
    Tendsto (radialWavefunction N b α A n l) (𝓝[>] 0) (𝓝 0) := by
  rw [funext (radialWavefunction_def N b α A n l)]
  simpa [mul_zero] using (NikiforovUvarov.tendsto_radialCanonicalSol_zero_right
    (β := b⁻¹) (p := nuEnergyParam α A n l) n (nuLambda_add_one_pos α l)).const_mul N

/-- Exponential decay of `radialWavefunction` as `r → ∞` when `b > 0` and `A > A_c`. -/
theorem tendsto_radialWavefunction_atTop {b α A : ℝ} {n l : ℕ} (hb : 0 < b)
    (hA : criticalCoupling α n l < A) (N : ℝ) :
    Tendsto (radialWavefunction N b α A n l) atTop (𝓝 0) := by
  rw [funext (radialWavefunction_def N b α A n l)]
  simpa [mul_zero] using (NikiforovUvarov.tendsto_radialCanonicalSol_atTop n one_pos le_rfl
    (inv_pos.mpr hb) ((nuEnergyParam_pos_iff_gt_criticalCoupling α A n l).mpr hA)
    (Or.inl (nuLambda_add_one_pos α l).le)).const_mul N

/-- Square-integrability `radialWavefunction ∈ L²((0, ∞))` when `b > 0` and `A > A_c`. -/
theorem memLp_radialWavefunction {b α A : ℝ} {n l : ℕ} (hb : 0 < b)
    (hA : criticalCoupling α n l < A) (N : ℝ) :
    MemLp (radialWavefunction N b α A n l) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [show radialWavefunction N b α A n l =
    N • NikiforovUvarov.radialCanonicalSol 1 b⁻¹ (nuEnergyParam α A n l) (nuLambda α l + 1) n
    from funext (radialWavefunction_def N b α A n l)]
  exact (NikiforovUvarov.memLp_radialCanonicalSol n one_pos le_rfl (inv_pos.mpr hb)
    ((nuEnergyParam_pos_iff_gt_criticalCoupling α A n l).mpr hA)
    (Or.inl (nuLambda_add_one_pos α l).le)).const_smul N

/-- Non-vacuity witness (`2p` state) satisfying all bound-state hypotheses with `E < 0`, `ε > 0`,
ODE vanishing, `L²` membership, and nontrivial wavefunction at `r = 1`. -/
theorem manningRosen_boundState_nonvacuity :
    criticalCoupling (3 / 4 : ℝ) 0 1 < (80 : ℝ) ∧ 0 < nuEnergyParam (3 / 4 : ℝ) 80 0 1 ∧
      energyLevel 1 1 40 (3 / 4 : ℝ) 80 0 1 < 0 ∧
      (∀ r : ℝ, 0 < r → approxRadialSchrodingerOp 1 1 40 (3 / 4 : ℝ) 80 1
        (energyLevel 1 1 40 (3 / 4 : ℝ) 80 0 1)
        (radialWavefunction 1 40 (3 / 4 : ℝ) 80 0 1) r = 0) ∧
      MemLp (radialWavefunction 1 40 (3 / 4 : ℝ) 80 0 1) 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      radialWavefunction 1 40 (3 / 4 : ℝ) 80 0 1 1 ≠ 0 := by
  have ha_lt : nuParamA (3 / 4 : ℝ) 1 < 6 := by
    rw [nuParamA_def, show (6 : ℝ) = Real.sqrt (6 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcrit : criticalCoupling (3 / 4 : ℝ) 0 1 < 80 := by
    rw [criticalCoupling_eq, nuLambda_def]; norm_num; linarith
  have hne : radialWavefunction 1 40 (3 / 4 : ℝ) 80 0 1 1 ≠ 0 := by
    rw [radialWavefunction_def, NikiforovUvarov.radialCanonicalSol_zero, one_mul]
    exact (mul_pos (Real.rpow_pos_of_pos (NikiforovUvarov.expCoord_pos one_pos _ 1) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr
        (NikiforovUvarov.expCoord_lt_one le_rfl (by norm_num : (0 : ℝ) < 40⁻¹) one_pos)) _)).ne'
  exact ⟨hcrit, (nuEnergyParam_pos_iff_gt_criticalCoupling (3 / 4) 80 0 1).mpr hcrit,
    energyLevel_neg_of_gt_criticalCoupling one_pos one_pos (by norm_num : (0 : ℝ) < 40) hcrit,
    fun r hr ↦ radialWavefunction_solves_approxSchrodinger
      one_pos one_pos (by norm_num : (0 : ℝ) < 40) 1 (3 / 4) 80 0 1 hr,
    memLp_radialWavefunction (by norm_num : (0 : ℝ) < 40) hcrit 1, hne⟩

end WavefunctionProperties
end Papers.arxiv_1110_3153
