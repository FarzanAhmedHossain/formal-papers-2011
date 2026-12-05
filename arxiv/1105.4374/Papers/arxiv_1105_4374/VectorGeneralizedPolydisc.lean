/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v1, https://arxiv.org/abs/1105.4374v1. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1105_4374.BremermannPoincare
public import Papers.arxiv_1105_4374.MainTheorem

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Vector-Valued Hardy Inequalities on Polydiscs and Generalized Polydiscs (Theorem 2.7)

Formalizes the vector-valued Hardy/Smirnov spaces and sharp inequality parts of Remark 2.6 and
Theorem 2.7 (`main.tex`, lines 799–830) from Marković's
`arXiv:1105.4374v1`:

1. **Vector-Valued Hardy Spaces and Burbea Inequality on $\mathbf{U}^n$ (`main.tex:799-818`)**:
   `burbea_polydisc_vec_integrable_and_le` and `burbea_polydisc_euclideanVec_le`, with torus
   product helper `integral_polydiscTorusMeasure_prod_gp` and indicator helper
   `measurable_indicator_of_continuousOn`.
2. **Conformal Volume–Poincaré Change of Variables (`lintegral_genPolydisc_poincare_pullback`)**:
   pulls back `((m - 1)^n / π^n) λ_{Ω^n}(z)^{2 - m} dV_n(z)` on `genPolydisc Ω` to
   `∏_k ‖ψ'_k(w_k)‖^m dμ_{m - 2}(w)` on `unitPolydisc n` via
   `TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`.
3. **Theorem 2.7 Inequality (`main.tex:824-830`)**:
   `genPolydisc_burbea_vec_integral_eq`, `genPolydisc_burbea_vec_le`,
   `genPolydisc_burbea_euclideanVec_le`, unweighted growth equivalence
   `memGenPolydiscHardyVec_iff_unweighted`, and distinguished-boundary norm identity
   `genPolydiscHardyVecNorm_scalar_eq_boundary_integral` (with inverse-map helper
   `invFunOn_warschawski_invMap_eq`).

## Source correspondence

* `main.tex` lines 799–830 (Remark 2.6, Theorem 2.7 inequality).

## Formalization notes

None for Theorem 2.7 (under the distinguished-boundary norm fixed in `main.tex:783-785`; see
`DomainSmirnov.lean` for Remark 2.6 lines 775–780).
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

private instance instFactPosOneRealGP : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma measurable_coord_gp {d : ℕ} (k : Fin d) :
    Measurable (fun x : Fin d → ℂ ↦ x k) :=
  (continuous_apply k).measurable

theorem real_finset_prod_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (r : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (ha i (Finset.mem_insert_self i t))
        (Finset.prod_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

theorem measurable_indicator_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Zero Y] {U : Set X} (hU : IsOpen U) {g : X → Y}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 := (hg.isOpen_inter_preimage hU hV).measurableSet
  by_cases h0 : (0 : Y) ∈ V
  · rw [show U.indicator g ⁻¹' V = Uᶜ ∪ (U ∩ g ⁻¹' V) by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0]]
    exact hU.measurableSet.compl.union h1
  · rw [show U.indicator g ⁻¹' V = U ∩ g ⁻¹' V by
      ext x; by_cases hx : x ∈ U <;> simp [hx, h0]]
    exact h1

theorem integral_polydiscTorusMeasure_prod_gp :
    ∀ {n : ℕ} (g : Fin n → AddCircle (1 : ℝ) → ℝ), (∀ k, Continuous (g k)) →
      (∫ θ : Fin n → AddCircle (1 : ℝ), (∏ k : Fin n, g k (θ k)) ∂polydiscTorusMeasure n) =
        ∏ k : Fin n, ∫ θ₀ : AddCircle (1 : ℝ), g k θ₀ ∂unitCircleMeasure
  | 0, _, _ => by rw [integral_polydiscTorusMeasure_zero]; simp
  | d + 1, g, hg => by
    have hc : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦ ∏ k, g k (θ k) :=
      continuous_finsetProd _ fun k _ ↦ (hg k).comp (continuous_apply k)
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hc, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, integral_const_mul,
      integral_polydiscTorusMeasure_prod_gp (fun k ↦ g k.succ) (fun k ↦ hg k.succ),
      integral_mul_const]

/-! ### Section 1: Vector-Valued Hardy Spaces and Sharp Inequality on $\mathbf{U}^n$ -/

section VectorUnitPolydisc

/-- Poly-radial $L^p$ mean $\int_{\mathbf{T}^n} \|f(r\omega)\|^p \, dm_n(\omega)$ of a
normed-space-valued function on `Fin n → ℂ` (`main.tex:814-817`). -/
def polydiscVecRadialMean (p : ℝ) {n : ℕ} {G : Type*} [SeminormedAddCommGroup G]
    (f : (Fin n → ℂ) → G) (r : Fin n → ℝ) : ℝ :=
  ∫ θ : Fin n → AddCircle (1 : ℝ), ‖f (polydiscRadialPoint r θ)‖ ^ p ∂polydiscTorusMeasure n

theorem polydiscVecRadialMean_def (p : ℝ) {n : ℕ} {G : Type*} [SeminormedAddCommGroup G]
    (f : (Fin n → ℂ) → G) (r : Fin n → ℝ) :
    polydiscVecRadialMean p f r =
      ∫ θ : Fin n → AddCircle (1 : ℝ), ‖f (polydiscRadialPoint r θ)‖ ^ p
        ∂polydiscTorusMeasure n := by
  rfl

theorem polydiscVecRadialMean_nonneg (p : ℝ) {n : ℕ} {G : Type*} [SeminormedAddCommGroup G]
    (f : (Fin n → ℂ) → G) (r : Fin n → ℝ) : 0 ≤ polydiscVecRadialMean p f r :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- Vector-valued Hardy class $H^p(\mathbf{U}^n; G)$ (`main.tex:814-817`): `f` is holomorphic on
`unitPolydisc n` and satisfies the poly-radial growth bound Eq. (1.1) with `‖·‖`. -/
@[expose]
def MemPolydiscHardyVec (p : ℝ) (n : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) : Prop :=
  DifferentiableOn ℂ f (unitPolydisc n) ∧
    ∃ M : ℝ, ∀ r : Fin n → ℝ, (∀ i, r i ∈ Ico (0 : ℝ) 1) → polydiscVecRadialMean p f r ≤ M

theorem memPolydiscHardyVec_def (p : ℝ) (n : ℕ) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (f : (Fin n → ℂ) → G) :
    MemPolydiscHardyVec p n f ↔ DifferentiableOn ℂ f (unitPolydisc n) ∧
      ∃ M : ℝ, ∀ r : Fin n → ℝ, (∀ i, r i ∈ Ico (0 : ℝ) 1) → polydiscVecRadialMean p f r ≤ M :=
  Iff.rfl

/-- Vector-valued Hardy norm
$\|f\|_{H^p(\mathbf{U}^n)} = (\sup_{r \in [0,1)^n} M_p^p(r, f))^{1/p}$. -/
def polydiscHardyVecNorm (p : ℝ) {n : ℕ} {G : Type*} [SeminormedAddCommGroup G]
    (f : (Fin n → ℂ) → G) : ℝ :=
  (⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1}, polydiscVecRadialMean p f r.1) ^ (1 / p)

theorem polydiscHardyVecNorm_def (p : ℝ) {n : ℕ} {G : Type*} [SeminormedAddCommGroup G]
    (f : (Fin n → ℂ) → G) :
    polydiscHardyVecNorm p f =
      (⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p f r.1) ^ (1 / p) := by
  rfl

theorem polydiscVecRadialMean_le_norm_rpow {p : ℝ} (hp : 0 < p) {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : (Fin n → ℂ) → G}
    (hf : MemPolydiscHardyVec p n f) {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Ico (0 : ℝ) 1) :
    polydiscVecRadialMean p f r ≤ polydiscHardyVecNorm p f ^ p := by
  have _ : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  obtain ⟨_, M, hM⟩ := hf
  have hbdd : BddAbove (range fun s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
      polydiscVecRadialMean p f s.1) := by
    refine ⟨M, ?_⟩; rintro _ ⟨s, rfl⟩; exact hM s.1 s.2
  have hsup_nn : 0 ≤ ⨆ s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
      polydiscVecRadialMean p f s.1 :=
    (polydiscVecRadialMean_nonneg p f r).trans (le_ciSup hbdd ⟨r, hr⟩)
  rw [polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact le_ciSup hbdd ⟨r, hr⟩

private lemma privalovBoundaryValue_of_continuousOn_closedBall {u : ℂ → ℝ}
    (hu_log : IsLogSubharmonicOn u (ball (0 : ℂ) 1))
    (hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1)) :
    IsPrivalov 1 u ∧ ∀ θ : AddCircle (1 : ℝ), privalovBoundaryValue u θ = u (circleChar θ) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu_cont
  have hpriv : IsPrivalov 1 u := by
    rw [isPrivalov_def]
    refine ⟨hu_log, max M 0, fun r hr ↦ ?_⟩
    have hc : Continuous (fun θ : AddCircle (1 : ℝ) ↦ |u ((r : ℂ) * circleChar θ)| ^ (1 : ℝ)) :=
      ((hu_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
        simp only [Pi.mul_apply, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
        exact hr.2.le).abs).rpow_const fun _ ↦ Or.inr zero_le_one
    calc ∫ θ, |u ((r : ℂ) * circleChar θ)| ^ (1 : ℝ) ∂unitCircleMeasure
        ≤ ∫ _, max M 0 ∂unitCircleMeasure :=
          integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun θ ↦ by
              dsimp only; rw [Real.rpow_one, ← Real.norm_eq_abs]
              exact (hM _ (by
                rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                  norm_circleChar, mul_one]; exact hr.2.le)).trans (le_max_left _ _)
      _ = max M 0 := by rw [integral_const, probReal_univ, one_smul]
  refine ⟨hpriv, fun θ ↦ ?_⟩
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn_mem : ∀ n : ℕ, 0 ≤ rn n ∧ rn n < 1 := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rn]; linarith [inv_lt_one_of_one_lt₀ h2],
      by dsimp [rn]; linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  have hrn_lim : Tendsto rn atTop (𝓝 1) := by
    simpa [rn] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hcc_cl : circleChar θ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_circleChar]
  have hpt_lim : Tendsto (fun n : ℕ ↦ ((rn n : ℂ) * circleChar θ)) atTop (𝓝 (circleChar θ)) := by
    simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 1).comp hrn_lim).mul
      (tendsto_const_nhds (x := circleChar θ))
  have hu_lim : Tendsto (fun n : ℕ ↦ u ((rn n : ℂ) * circleChar θ)) atTop
      (𝓝 (u (circleChar θ))) := by
    simpa only [Function.comp_def] using (hu_cont.continuousWithinAt hcc_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpt_lim, Eventually.of_forall fun n ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hrn_mem n).1, norm_circleChar, mul_one]; exact (hrn_mem n).2.le⟩)
  have hu_nn : 0 ≤ u (circleChar θ) :=
    ge_of_tendsto hu_lim (Eventually.of_forall fun n ↦ hu_log.nonneg (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_mem n).1,
        norm_circleChar, mul_one]; exact (hrn_mem n).2))
  have henn_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u ((rn n : ℂ) * circleChar θ))) atTop
      (𝓝 (ENNReal.ofReal (u (circleChar θ)))) := by
    simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hu_lim
  rw [privalovBoundaryValue_apply, henn_lim.liminf_eq, ENNReal.toReal_ofReal hu_nn]

/-- Vector-valued Burbea inequality on `unitPolydisc n` for functions holomorphic on an enlarged
polydisc `(ball 0 R)^n` (`1 < R`), proved by induction on `n` (`main.tex:799-817`). -/
theorem burbea_polydisc_vec_holo_gt_one_le :
    ∀ (n : ℕ) {m : ℕ} (_hm : 2 ≤ m) {p : Fin m → ℝ} (_hp : ∀ j, 0 < p j)
      {G : Fin m → Type*} [∀ j, NormedAddCommGroup (G j)]
      [∀ j, InnerProductSpace ℂ (G j)] [∀ j, FiniteDimensional ℂ (G j)]
      {R : ℝ} (_hR : 1 < R) {f : (j : Fin m) → (Fin n → ℂ) → G j}
      (_hf : ∀ j, DifferentiableOn ℂ (f j) (Set.univ.pi fun _ : Fin n ↦ ball (0 : ℂ) R)),
      Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
        (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ∧
      (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ≤
        ∏ j : Fin m, ∫ θ : Fin n → AddCircle (1 : ℝ),
          ‖f j (torusPoint θ)‖ ^ p j ∂polydiscTorusMeasure n
  | 0, m, _, p, _, _, _, _, _, _, _, f, _ => by
    have hq0 : ∀ k : Fin 0, -1 < ((m : ℝ) - 2) := fun k ↦ k.elim0
    let _ : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin 0 ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq0
    have hconst : (fun z : Fin 0 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) =
        fun _ ↦ ∏ j : Fin m, ‖f j 0‖ ^ p j := funext fun z ↦ by rw [Subsingleton.elim z 0]
    refine ⟨hconst ▸ integrable_const _, ?_⟩
    rw [hconst, integral_const, probReal_univ, one_smul]
    refine le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [integral_polydiscTorusMeasure_zero, Subsingleton.elim (torusPoint 0) 0]
  | d + 1, m, hm, p, hp, _, _, _, _, R, hR, f, hf => by
    have hq_one : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
    have hq_succ : ∀ _ : Fin (d + 1), -1 < ((m : ℝ) - 2) := fun _ ↦ hq_one
    let _ : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq_succ
    let P_R : Set (Fin (d + 1) → ℂ) := Set.univ.pi fun _ ↦ ball (0 : ℂ) R
    let P_cl : Set (Fin (d + 1) → ℂ) := Set.univ.pi fun _ ↦ closedBall (0 : ℂ) 1
    have hcl_sub_R : P_cl ⊆ P_R := fun z hz ↦ mem_univ_pi.mpr fun i ↦
      closedBall_subset_ball hR (mem_univ_pi.mp hz i)
    have hunit_sub_cl : unitPolydisc (d + 1) ⊆ P_cl := fun z hz ↦ mem_univ_pi.mpr fun i ↦
      mem_closedBall_zero_iff.mpr (mem_unitPolydisc_iff.mp hz i).le
    have hprod_cont_R : ContinuousOn (fun z : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) P_R :=
      continuousOn_finset_prod Finset.univ fun j _ ↦
        ((hf j).continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin (d + 1) ↦ isCompact_closedBall (0 : ℂ) 1)
      |>.exists_bound_of_continuousOn (hprod_cont_R.mono hcl_sub_R)
    have hprod_int : Integrable (fun z : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
        (polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2)) := by
      have hm_ind := measurable_indicator_of_continuousOn (isOpen_unitPolydisc (d + 1))
        (hprod_cont_R.mono (hunit_sub_cl.trans hcl_sub_R))
      refine (integrable_const (max B 0)).mono'
        (hm_ind.aestronglyMeasurable.congr
          ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq_succ).mono fun z hz ↦
            indicator_of_mem hz _))
        ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq_succ).mono fun z hz ↦
          (hB z (hunit_sub_cl hz)).trans (le_max_left _ _))
    refine ⟨hprod_int, ?_⟩
    let consTorus : ℂ × (Fin d → AddCircle (1 : ℝ)) → (Fin (d + 1) → ℂ) :=
      fun q ↦ Fin.cons q.1 (torusPoint q.2)
    have hcons_cont : Continuous consTorus :=
      continuous_pi fun i ↦ Fin.cases continuous_fst
        (fun k ↦ (continuous_apply k).comp ((continuous_torusPoint d).comp continuous_snd)) i
    have hcons_maps : MapsTo consTorus (ball (0 : ℂ) R ×ˢ (univ : Set (Fin d → AddCircle (1 : ℝ))))
        P_R := fun q hq ↦ mem_univ_pi.mpr fun i ↦ Fin.cases hq.1
          (fun k ↦ by
            dsimp [consTorus]
            rw [mem_ball_zero_iff, Fin.cons_succ, torusPoint_apply, norm_circleChar]; exact hR) i
    let u : Fin m → ℂ → ℝ := fun j z₁ ↦
      ∫ θ' : Fin d → AddCircle (1 : ℝ), ‖f j (Fin.cons z₁ (torusPoint θ'))‖ ^ p j
        ∂polydiscTorusMeasure d
    have hu_props : ∀ j : Fin m, IsPrivalov 1 (u j) ∧
        ∀ θ₁ : AddCircle (1 : ℝ), privalovBoundaryValue (u j) θ₁ = u j (circleChar θ₁) := fun j ↦ by
      let K : ℂ × (Fin d → AddCircle (1 : ℝ)) → ℝ := fun q ↦ ‖f j (consTorus q)‖ ^ p j
      have hK_cont : ContinuousOn K (ball (0 : ℂ) R ×ˢ univ) :=
        (((hf j).continuousOn.comp hcons_cont.continuousOn hcons_maps).norm).rpow_const
          fun _ _ ↦ Or.inr (hp j).le
      have hd_emb : ∀ θ' : Fin d → AddCircle (1 : ℝ),
          Differentiable ℂ (fun z₁ : ℂ ↦
            Fin.cons (α := fun _ ↦ ℂ) z₁ (torusPoint θ')) := fun θ' ↦ by
        rw [differentiable_pi]; intro i
        refine Fin.cases
          (motive := fun i ↦ Differentiable ℂ
            (fun z₁ : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) z₁ (torusPoint θ') i))
          ?_ (fun k ↦ ?_) i
        · exact (differentiable_id : Differentiable ℂ fun z₁ : ℂ ↦ z₁)
        · simpa only [Fin.cons_succ] using differentiable_const (torusPoint θ' k)
      have hu_log_R : IsLogSubharmonicOn (fun z₁ ↦ ∫ θ' in univ, K (z₁, θ')
          ∂polydiscTorusMeasure d) (ball (0 : ℂ) R) :=
        ronkin_parametric_logSubharmonic_of_isCompact isOpen_ball Subset.rfl isCompact_univ
          MeasurableSet.univ (by simp) hK_cont.upperSemicontinuousOn
          (fun θ' _ ↦ isLogSubharmonicOn_norm_rpow_holomorphic_vec isOpen_ball
            ((hf j).comp (hd_emb θ').differentiableOn fun z₁ hz₁ ↦
              hcons_maps (mk_mem_prod hz₁ (mem_univ θ')))
            (hp j))
          fun z₁ hz₁ ↦
            (hK_cont.comp_continuous (continuous_const.prodMk continuous_id)
              fun θ' ↦ mk_mem_prod hz₁ (mem_univ θ')).aestronglyMeasurable.restrict
      have hu_log : IsLogSubharmonicOn (u j) (ball (0 : ℂ) 1) :=
        (hu_log_R.mono (ball_subset_ball hR.le)).congr fun _ _ ↦ by
          dsimp [u, K, consTorus]; rw [Measure.restrict_univ]
      have hu_cont : ContinuousOn (u j) (closedBall (0 : ℂ) 1) := by
        have hsub_prod : closedBall (0 : ℂ) 1 ×ˢ (univ : Set (Fin d → AddCircle (1 : ℝ))) ⊆
            ball (0 : ℂ) R ×ˢ univ := prod_mono (closedBall_subset_ball hR) Subset.rfl
        have huc := (isCompact_closedBall (0 : ℂ) 1 |>.prod isCompact_univ)
          |>.uniformContinuousOn_of_continuous (hK_cont.mono hsub_prod)
        rw [Metric.uniformContinuousOn_iff] at huc
        intro z₀ hz₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
        refine ⟨δ, hδ, fun z₁ hz₁ hdz ↦ ?_⟩
        have hc1 : Continuous (fun θ' ↦ K (z₁, θ')) :=
          hK_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun θ' ↦ mk_mem_prod (closedBall_subset_ball hR hz₁) (mem_univ θ')
        have hc0 : Continuous (fun θ' ↦ K (z₀, θ')) :=
          hK_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun θ' ↦ mk_mem_prod (closedBall_subset_ball hR hz₀) (mem_univ θ')
        rw [Real.dist_eq]
        calc |u j z₁ - u j z₀|
            = |∫ θ', (K (z₁, θ') - K (z₀, θ')) ∂polydiscTorusMeasure d| := by
              dsimp [u, K, consTorus]
              rw [integral_sub
                (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
          _ ≤ ∫ θ', |K (z₁, θ') - K (z₀, θ')| ∂polydiscTorusMeasure d :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _, (ε / 2) ∂polydiscTorusMeasure d :=
              integral_mono
                (((hc1.sub hc0).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun θ' ↦ by
                  dsimp only; rw [← Real.dist_eq]
                  exact (hdist (z₁, θ') ⟨hz₁, trivial⟩ (z₀, θ') ⟨hz₀, trivial⟩
                    (by simp [Prod.dist_eq, hdz])).le
          _ < ε := by rw [integral_const, probReal_univ, one_smul]; linarith
      exact privalovBoundaryValue_of_continuousOn_closedBall hu_log hu_cont
    rw [integral_polydiscBergmanMeasure_succ_left hq_succ hprod_int]
    have hslice_le : ∀ z₁ ∈ ball (0 : ℂ) 1,
        (∫ z' : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ z')‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) ≤ ∏ j : Fin m, u j z₁ :=
      fun z₁ hz₁ ↦ by
        have hslice_diff : ∀ j : Fin m, DifferentiableOn ℂ (fun z' : Fin d → ℂ ↦
            f j (Fin.cons z₁ z')) (Set.univ.pi fun _ : Fin d ↦ ball (0 : ℂ) R) := fun j ↦ by
          have hd_emb : Differentiable ℂ
              (fun z' : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) z₁ z') := by
            rw [differentiable_pi]; intro i
            refine Fin.cases
              (motive := fun i ↦ Differentiable ℂ
                (fun z' : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) z₁ z' i))
              ?_ (fun k ↦ ?_) i
            · simpa only [Fin.cons_zero] using differentiable_const z₁
            · simpa only [Fin.cons_succ] using differentiable_apply k
          exact (hf j).comp hd_emb.differentiableOn fun z' hz' ↦ mem_univ_pi.mpr fun i ↦
            Fin.cases (ball_subset_ball hR.le hz₁) (fun k ↦ mem_univ_pi.mp hz' k) i
        exact (burbea_polydisc_vec_holo_gt_one_le d hm hp hR hslice_diff).2
    have hslice_int : Integrable (fun w : ℂ ↦ ∫ z' : Fin d → ℂ,
        (∏ j : Fin m, ‖f j (Fin.cons w z')‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))
        (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      let μd := polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)
      let _ : IsProbabilityMeasure μd := isProbabilityMeasure_polydiscBergmanMeasure fun _ ↦ hq_one
      let _ : IsProbabilityMeasure (normWeightedDiskMeasure ((m : ℝ) - 2)) :=
        ⟨normWeightedDiskMeasure_univ hq_one⟩
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ normWeightedDiskMeasure ((m : ℝ) - 2)) 0).symm
      have hcast : ∀ q : ℂ × (Fin d → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm q =
            Fin.cons q.1 q.2 := fun q ↦ by
        ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hprod_p : Integrable (fun q : ℂ × (Fin d → ℂ) ↦
          ∏ j : Fin m, ‖f j (Fin.cons q.1 q.2)‖ ^ p j)
          ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod μd) :=
        (hmp.integrable_comp_of_integrable
          (by simpa [polydiscBergmanMeasure_def] using hprod_int)).congr
          (Eventually.of_forall fun q ↦ by dsimp only [Function.comp_def]; rw [hcast])
      exact hprod_p.integral_prod_left
    have hu_prod_int : Integrable (fun z₁ : ℂ ↦ ∏ j : Fin m, u j z₁)
        (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      have h := integrable_prod_rpow_privalov_disc hm (p := fun _ : Fin m ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (u := u) (fun j ↦ (hu_props j).1)
      simpa only [Real.rpow_one] using h
    calc ∫ z₁ : ℂ, (∫ z' : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ z')‖ ^ p j)
            ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))
            ∂normWeightedDiskMeasure ((m : ℝ) - 2)
        ≤ ∫ z₁ : ℂ, (∏ j : Fin m, u j z₁) ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
          integral_mono_ae hslice_int hu_prod_int
            ((ae_mem_ball_normWeightedDiskMeasure _).mono hslice_le)
      _ ≤ ∏ j : Fin m, ∫ θ₁ : AddCircle (1 : ℝ),
            privalovBoundaryValue (u j) θ₁ ^ (1 : ℝ) ∂unitCircleMeasure := by
          have h := burbea_privalov_disc_le hm (p := fun _ : Fin m ↦ (1 : ℝ))
            (fun _ ↦ zero_lt_one) (u := u) (fun j ↦ (hu_props j).1)
          simpa only [Real.rpow_one] using h
      _ = ∏ j : Fin m, ∫ θ : Fin (d + 1) → AddCircle (1 : ℝ),
            ‖f j (torusPoint θ)‖ ^ p j ∂polydiscTorusMeasure (d + 1) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp_rw [Real.rpow_one, (hu_props j).2]
          have hc_tor : Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
              ‖f j (torusPoint θ)‖ ^ p j) :=
            (((hf j).continuousOn.comp_continuous (continuous_torusPoint (d + 1)) fun θ ↦
              mem_univ_pi.mpr fun i ↦ by
                rw [mem_ball_zero_iff, torusPoint_apply, norm_circleChar]; exact hR).norm)
              |>.rpow_const fun _ ↦ Or.inr (hp j).le
          rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hc_tor]
          refine integral_congr_ae (Eventually.of_forall fun θ₁ ↦ ?_)
          dsimp [u]
          refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
          have htp_cons : Fin.cons (circleChar θ₁) (torusPoint θ') =
              torusPoint (Fin.cons θ₁ θ') := by
            ext i; refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [torusPoint_apply]
          dsimp only; rw [htp_cons]

/-- **Sharp Vector-Valued Polydisc Inequality** (`main.tex:811-817`): for all `n : ℕ`, `2 ≤ m`,
`0 < p j`, finite-dimensional complex Hilbert spaces `G j`, and `f j` in
`MemPolydiscHardyVec (p j) n (f j)`, the weighted Bergman product is Bochner integrable and
bounded by `∏ j, polydiscHardyVecNorm (p j) (f j) ^ p j`. -/
theorem burbea_polydisc_vec_integrable_and_le {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) {G : Fin m → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] [∀ j, FiniteDimensional ℂ (G j)]
    {f : (j : Fin m) → (Fin n → ℂ) → G j}
    (hf : ∀ j, MemPolydiscHardyVec (p j) n (f j)) :
    Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
      (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ∧
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ≤
      ∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := fun _ ↦ by linarith [hm2]
  let μ := polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_polydiscBergmanMeasure hq
  let sk : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hsk_pos : ∀ k, 0 < sk k := fun k ↦ by
    have h2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp [sk]; linarith [inv_lt_one_of_one_lt₀ h2]
  have hsk_lt1 : ∀ k, sk k < 1 := fun k ↦ by
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    dsimp [sk]; linarith [inv_pos.mpr h2]
  have hsk_lim : Tendsto sk atTop (𝓝 1) := by
    simpa [sk] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  let gk : ℕ → (j : Fin m) → (Fin n → ℂ) → G j :=
    fun k j z ↦ f j (fun i ↦ (sk k : ℂ) * z i)
  have hgk_diff : ∀ k j, DifferentiableOn ℂ (gk k j)
      (Set.univ.pi fun _ : Fin n ↦ ball (0 : ℂ) (sk k)⁻¹) := fun k j ↦ by
    have hd_lin : Differentiable ℂ (fun z : Fin n → ℂ ↦ fun i ↦ (sk k : ℂ) * z i) :=
      differentiable_pi.mpr fun i ↦ (differentiable_apply i).const_mul (sk k : ℂ)
    exact (hf j).1.comp hd_lin.differentiableOn fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsk_pos k).le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (mem_univ_pi.mp hz i))
        (hsk_pos k)).trans_eq (mul_inv_cancel₀ (hsk_pos k).ne')
  have hgk_le : ∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j) ∂μ ≤
      ENNReal.ofReal (∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j) := fun k ↦ by
    have hRk : 1 < (sk k)⁻¹ := one_lt_inv₀ (hsk_pos k) |>.mpr (hsk_lt1 k)
    obtain ⟨hint_k, hle_k⟩ := burbea_polydisc_vec_holo_gt_one_le n hm hp hRk (hgk_diff k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (norm_nonneg _) (p j))]
    refine ENNReal.ofReal_le_ofReal (hle_k.trans ?_)
    refine finset_prod_le_prod_of_nonneg (fun j _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)) fun j _ ↦ ?_
    have heq_mean : (∫ θ : Fin n → AddCircle (1 : ℝ),
          ‖gk k j (torusPoint θ)‖ ^ p j ∂polydiscTorusMeasure n) =
        polydiscVecRadialMean (p j) (f j) (fun _ ↦ sk k) := by
      rw [polydiscVecRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      have harg : (fun i ↦ (sk k : ℂ) * torusPoint θ i) =
          polydiscRadialPoint (fun _ ↦ sk k) θ := by
        ext i; rw [torusPoint_apply, polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      dsimp only [gk]; rw [harg]
    rw [heq_mean]
    exact polydiscVecRadialMean_le_norm_rpow (hp j) (hf j)
      fun _ ↦ ⟨(hsk_pos k).le, hsk_lt1 k⟩
  have hm_prod : Measurable ((unitPolydisc n).indicator fun z : Fin n → ℂ ↦
      ∏ j : Fin m, ‖f j z‖ ^ p j) :=
    measurable_indicator_of_continuousOn (isOpen_unitPolydisc n)
      (continuousOn_finset_prod Finset.univ fun j _ ↦
        ((hf j).1.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le)
  have hm_gk : ∀ k, AEMeasurable (fun z : Fin n → ℂ ↦
      ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j)) μ := fun k ↦ by
    have hRk : 1 < (sk k)⁻¹ := one_lt_inv₀ (hsk_pos k) |>.mpr (hsk_lt1 k)
    have hsub : unitPolydisc n ⊆ Set.univ.pi fun _ : Fin n ↦ ball (0 : ℂ) (sk k)⁻¹ :=
      fun z hz ↦ mem_univ_pi.mpr fun i ↦
        ball_subset_ball hRk.le (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz i))
    have hm_ind := ENNReal.measurable_ofReal.comp <|
      measurable_indicator_of_continuousOn (isOpen_unitPolydisc n)
        ((continuousOn_finset_prod Finset.univ fun j _ ↦
          (((hgk_diff k j).continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le)).mono hsub)
    exact hm_ind.aemeasurable.congr
      ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
        dsimp only [Function.comp_apply]; rw [indicator_of_mem hz])
  have hfatou : ∫⁻ z, ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j) ∂μ ≤
      ENNReal.ofReal (∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j) := by
    have hae_lim : ∀ᵐ z ∂μ, ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j) ≤
        liminf (fun k ↦ ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j)) atTop := by
      filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq] with z hz
      have hsz : Tendsto (fun k : ℕ ↦ fun i : Fin n ↦ (sk k : ℂ) * z i) atTop (𝓝 z) :=
        tendsto_pi_nhds.mpr fun i ↦ by
          simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 1).comp hsk_lim).mul
            (tendsto_const_nhds (x := z i))
      have hcont_z : ContinuousAt (fun w : Fin n → ℂ ↦
          ENNReal.ofReal (∏ j : Fin m, ‖f j w‖ ^ p j)) z :=
        ENNReal.continuous_ofReal.continuousAt.comp <|
          (continuousOn_finset_prod Finset.univ fun j _ ↦
            ((hf j).1.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le).continuousAt
            ((isOpen_unitPolydisc n).mem_nhds hz)
      have hlim_z : Tendsto (fun k ↦ ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j)) atTop
          (𝓝 (ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j))) :=
        (hcont_z.tendsto.comp hsz).congr' (Eventually.of_forall fun _ ↦ rfl)
      exact hlim_z.liminf_eq.ge
    calc ∫⁻ z, ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j) ∂μ
        ≤ ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j)) atTop ∂μ :=
          lintegral_mono_ae hae_lim
      _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (∏ j : Fin m, ‖gk k j z‖ ^ p j) ∂μ) atTop :=
          lintegral_liminf_le' hm_gk
      _ ≤ ENNReal.ofReal (∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hgk_le)
  have haesm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) μ :=
    hm_prod.aestronglyMeasurable.congr
      ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ indicator_of_mem hz _)
  have hint : Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) μ := by
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_def]
    have hcongr_en : (fun z : Fin n → ℂ ↦ ‖∏ j : Fin m, ‖f j z‖ ^ p j‖ₑ) =
        fun z ↦ ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j) := funext fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j))]
    rw [hcongr_en]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hrhs_nn : 0 ≤ ∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j :=
    Finset.prod_nonneg fun j _ ↦ (polydiscVecRadialMean_nonneg (p j) (f j) 0).trans
      (polydiscVecRadialMean_le_norm_rpow (hp j) (hf j) fun _ ↦ ⟨le_rfl, zero_lt_one⟩)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (norm_nonneg _) (p j)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)),
    ENNReal.toReal_ofReal hrhs_nn] at h1

/-- Explicit $\mathbb{C}^l$-valued (`EuclideanSpace ℂ (Fin (l j))`) specialization of
`burbea_polydisc_vec_integrable_and_le` (`main.tex:813-817`). -/
theorem burbea_polydisc_euclideanVec_le {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) {l : Fin m → ℕ}
    {f : (j : Fin m) → (Fin n → ℂ) → EuclideanSpace ℂ (Fin (l j))}
    (hf : ∀ j, MemPolydiscHardyVec (p j) n (f j)) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ≤
      ∏ j : Fin m, polydiscHardyVecNorm (p j) (f j) ^ p j :=
  (burbea_polydisc_vec_integrable_and_le hm hp hf).2

end VectorUnitPolydisc

/-! ### Section 2: Conformal Volume–Poincaré Change of Variables on $\Omega^n$ -/

section ConformalVolumePullback

private lemma lintegral_normWeightedDiskMeasure_eq {q : ℝ} (hq : -1 < q)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂normWeightedDiskMeasure q =
      ∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (((q + 1) / Real.pi) * (1 - ‖w‖ ^ 2) ^ q) * g w := by
  have hm_w : Measurable (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ q)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const q).ennreal_ofReal
  rw [normWeightedDiskMeasure_def, lintegral_smul_measure, Complex.weightedDiskAreaMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hm_w.aemeasurable hg.aemeasurable,
    Complex.diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ (hm_w.mul hg),
    ← lintegral_const_mul _ ((hm_w.mul hg).const_mul _)]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have h1 : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr (mem_ball_zero_iff.mp hw))
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ q + 1), ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (inv_nonneg.mpr Real.pi_pos.le)),
    ← div_eq_mul_inv]

private lemma lintegral_poincare_pullback_one {m : ℕ} (hm : 2 ≤ m) {D : Set ℂ} (hD : IsOpen D)
    {φ : ℂ → ℂ} (hφ : IsConformalDiskMap D φ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    let ψ : ℂ → ℂ := Function.invFunOn φ D
    ∫⁻ z in D,
        ENNReal.ofReal ((((m : ℝ) - 1) / Real.pi) *
          ((1 - ‖φ z‖ ^ 2)⁻¹ * ‖deriv φ z‖) ^ (2 - (m : ℝ))) * g z =
      ∫⁻ w, ENNReal.ofReal (‖deriv ψ w‖ ^ m) * g (ψ w)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) := by
  intro ψ
  obtain ⟨_, hφb⟩ := isConformalDiskMap_iff.mp hφ
  have hψd := hφ.differentiableOn_invFunOn hD
  have hψb := hφ.bijOn_invFunOn
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hm_ψ : Measurable (ball (0 : ℂ) 1 |>.indicator ψ) :=
    measurable_indicator_of_continuousOn isOpen_ball hψd.continuousOn
  have hm_dψ : Measurable (ball (0 : ℂ) 1 |>.indicator (deriv ψ)) :=
    measurable_indicator_of_continuousOn isOpen_ball
      (hψd.analyticOnNhd isOpen_ball).deriv.differentiableOn.continuousOn
  have hmeas_rhs : Measurable (fun w : ℂ ↦
      ENNReal.ofReal (‖(ball (0 : ℂ) 1).indicator (deriv ψ) w‖ ^ m) *
        g ((ball (0 : ℂ) 1).indicator ψ w)) :=
    (ENNReal.measurable_ofReal.comp ((hm_dψ.norm).pow_const m)).mul (hg.comp hm_ψ)
  have hrhs_ind : (∫⁻ w, ENNReal.ofReal (‖deriv ψ w‖ ^ m) * g (ψ w)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2)) =
      ∫⁻ w, ENNReal.ofReal (‖(ball (0 : ℂ) 1).indicator (deriv ψ) w‖ ^ m) *
        g ((ball (0 : ℂ) 1).indicator ψ w) ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
    lintegral_congr_ae ((ae_mem_ball_normWeightedDiskMeasure _).mono fun w hw ↦ by
      dsimp only; rw [indicator_of_mem hw, indicator_of_mem hw])
  rw [hrhs_ind, lintegral_normWeightedDiskMeasure_eq hq hmeas_rhs]
  nth_rw 1 [← hψb.image_eq]
  rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun w hw ↦ hψd.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hψb.injOn]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [indicator_of_mem hw, indicator_of_mem hw, hφb.surjOn.rightInvOn_invFunOn hw]
  have hd_inv : deriv ψ w = (deriv φ (ψ w))⁻¹ := hφ.deriv_invFunOn hD hw
  have hdφ_pos : 0 < ‖deriv φ (ψ w)‖ :=
    norm_pos_iff.mpr (hφ.deriv_ne_zero hD (hψb.mapsTo hw))
  have hdψ_pos : 0 < ‖deriv ψ w‖ := by rw [hd_inv, norm_inv]; exact inv_pos.mpr hdφ_pos
  have h1w : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr (mem_ball_zero_iff.mp hw))
  have hdφ_eq : ‖deriv φ (ψ w)‖ = ‖deriv ψ w‖⁻¹ := by rw [hd_inv, norm_inv, inv_inv]
  have hrpow_id : ((1 - ‖w‖ ^ 2)⁻¹ * ‖deriv φ (ψ w)‖) ^ (2 - (m : ℝ)) =
      (1 - ‖w‖ ^ 2) ^ ((m : ℝ) - 2) * ‖deriv ψ w‖ ^ ((m : ℝ) - 2) := by
    rw [hdφ_eq, ← mul_inv, show 2 - (m : ℝ) = -((m : ℝ) - 2) by ring,
      Real.rpow_neg (inv_nonneg.mpr (mul_pos h1w hdψ_pos).le),
      Real.inv_rpow (mul_pos h1w hdψ_pos).le, inv_inv,
      Real.mul_rpow h1w.le hdψ_pos.le]
  have hm_pow : ‖deriv ψ w‖ ^ 2 * ‖deriv ψ w‖ ^ ((m : ℝ) - 2) = ‖deriv ψ w‖ ^ m := by
    rw [← Real.rpow_natCast ‖deriv ψ w‖ 2, ← Real.rpow_add hdψ_pos,
      show ((2 : ℕ) : ℝ) + ((m : ℝ) - 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hen_sq : ‖deriv ψ w‖ₑ ^ 2 = ENNReal.ofReal (‖deriv ψ w‖ ^ 2) := by
    rw [← ofReal_norm, sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hen_sq, hrpow_id, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    show ((m : ℝ) - 2 + 1) = (m : ℝ) - 1 by ring,
    ← mul_assoc (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
      (Real.rpow_nonneg h1w.le _))]
  congr 2
  calc ‖deriv ψ w‖ ^ 2 * (((m : ℝ) - 1) / Real.pi *
          ((1 - ‖w‖ ^ 2) ^ ((m : ℝ) - 2) * ‖deriv ψ w‖ ^ ((m : ℝ) - 2)))
      = ((m : ℝ) - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ ((m : ℝ) - 2) *
          (‖deriv ψ w‖ ^ 2 * ‖deriv ψ w‖ ^ ((m : ℝ) - 2)) := by ring
    _ = ((m : ℝ) - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ ((m : ℝ) - 2) * ‖deriv ψ w‖ ^ m := by
          rw [hm_pow]

/-- **$n$-Dimensional Conformal Volume–Poincaré Change of Variables** (`main.tex:820-829`). -/
theorem lintegral_genPolydisc_poincare_pullback :
    ∀ (n : ℕ) {m : ℕ} (_hm : 2 ≤ m) {Ω : Fin n → Set ℂ} (_hΩ : ∀ k, IsOpen (Ω k))
      {φ : Fin n → ℂ → ℂ} (_hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
      {H : (Fin n → ℂ) → ℝ≥0∞} (_hH : Measurable H),
      let ψ : Fin n → ℂ → ℂ := fun k ↦ Function.invFunOn (φ k) (Ω k)
      ∫⁻ z in genPolydisc Ω,
          ENNReal.ofReal ((((m : ℝ) - 1) ^ n / Real.pi ^ n) *
            genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) * H z =
        ∫⁻ w, ENNReal.ofReal (∏ k : Fin n, ‖deriv (ψ k) (w k)‖ ^ m) *
          H (prodConformalMap ψ w) ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)
  | 0, m, _, Ω, _, φ, _, H, _ => by
    intro ψ
    have hq0 : ∀ k : Fin 0, -1 < ((m : ℝ) - 2) := fun k ↦ k.elim0
    let _ : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin 0 ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq0
    have hgen0 : genPolydisc Ω = univ := by ext z; simp [genPolydisc_def]
    have hvol0 : (volume : Measure (Fin 0 → ℂ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℂ)) univ = 1; simp
    have hlhs : (fun z : Fin 0 → ℂ ↦ ENNReal.ofReal ((((m : ℝ) - 1) ^ 0 / Real.pi ^ 0) *
          genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) * H z) = fun _ ↦ H 0 :=
      funext fun z ↦ by
        rw [Subsingleton.elim z 0, genPolydiscPoincareMetric_eq_prod]; simp
    have hrhs : (fun w : Fin 0 → ℂ ↦ ENNReal.ofReal (∏ k : Fin 0, ‖deriv (ψ k) (w k)‖ ^ m) *
          H (prodConformalMap ψ w)) = fun _ ↦ H 0 :=
      funext fun w ↦ by simp [Subsingleton.elim (prodConformalMap ψ w) 0]
    rw [hgen0, Measure.restrict_univ, hlhs, hrhs, lintegral_const, lintegral_const,
      hvol0, measure_univ]
  | d + 1, m, hm, Ω, hΩ, φ, hφ, H, hH => by
    intro ψ
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hq_one : -1 < (m : ℝ) - 2 := by linarith [hm2]
    let _ : IsProbabilityMeasure (normWeightedDiskMeasure ((m : ℝ) - 2)) :=
      ⟨normWeightedDiskMeasure_univ hq_one⟩
    let _ : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure fun _ ↦ hq_one
    have hcast : ∀ q : ℂ × (Fin d → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm q =
          Fin.cons q.1 q.2 := fun q ↦ by
      ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hmpV := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ (volume : Measure ℂ)) 0).symm
    let wgt0 : ℂ → ℝ≥0∞ := fun z₀ ↦
      ENNReal.ofReal ((((m : ℝ) - 1) / Real.pi) *
        ((1 - ‖φ 0 z₀‖ ^ 2)⁻¹ * ‖deriv (φ 0) z₀‖) ^ (2 - (m : ℝ)))
    let wgtt : (Fin d → ℂ) → ℝ≥0∞ := fun z' ↦
      ENNReal.ofReal ((((m : ℝ) - 1) ^ d / Real.pi ^ d) *
        genPolydiscPoincareMetric (Fin.tail φ) z' ^ (2 - (m : ℝ)))
    have hm_wgt0 : Measurable ((Ω 0).indicator wgt0) := by
      obtain ⟨hφ0d, hφ0b⟩ := isConformalDiskMap_iff.mp (hφ 0)
      have hc0 : ContinuousOn (fun z₀ ↦ (((m : ℝ) - 1) / Real.pi) *
          ((1 - ‖φ 0 z₀‖ ^ 2)⁻¹ * ‖deriv (φ 0) z₀‖) ^ (2 - (m : ℝ))) (Ω 0) :=
        continuousOn_const.mul (((((continuousOn_const.sub (hφ0d.continuousOn.norm.pow 2)).inv₀
          fun z₀ hz₀ ↦ (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr
            (mem_ball_zero_iff.mp (hφ0b.mapsTo hz₀)))).ne').mul
          (hφ0d.analyticOnNhd (hΩ 0)).deriv.differentiableOn.continuousOn.norm)).rpow_const
          fun z₀ hz₀ ↦ Or.inl (mul_pos (inv_pos.mpr (sub_pos.mpr
            ((sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp (hφ0b.mapsTo hz₀)))))
            (norm_pos_iff.mpr ((hφ 0).deriv_ne_zero (hΩ 0) hz₀))).ne')
      exact measurable_indicator_of_continuousOn (hΩ 0)
        (ENNReal.continuous_ofReal.comp_continuousOn hc0)
    have hm_wgtt : Measurable ((genPolydisc (Fin.tail Ω)).indicator wgtt) := by
      have hc_pm : ContinuousOn (genPolydiscPoincareMetric (Fin.tail φ))
          (genPolydisc (Fin.tail Ω)) := by
        rw [funext (genPolydiscPoincareMetric_eq_prod (Fin.tail φ))]
        exact continuousOn_finset_prod Finset.univ fun k _ ↦ by
          obtain ⟨hdk, hbk⟩ := isConformalDiskMap_iff.mp (hφ k.succ)
          exact (((continuousOn_const.sub (((hdk.continuousOn.comp (continuous_apply k).continuousOn
            fun z' hz' ↦ mem_genPolydisc_iff.mp hz' k).norm).pow 2)).inv₀ fun z' hz' ↦
              (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr
                (mem_ball_zero_iff.mp (hbk.mapsTo (mem_genPolydisc_iff.mp hz' k))))).ne').mul
            (((hdk.analyticOnNhd (hΩ k.succ)).deriv.differentiableOn.continuousOn.comp
              (continuous_apply k).continuousOn fun z' hz' ↦ mem_genPolydisc_iff.mp hz' k).norm))
      exact measurable_indicator_of_continuousOn (isOpen_genPolydisc fun k ↦ hΩ k.succ)
        (ENNReal.continuous_ofReal.comp_continuousOn <| continuousOn_const.mul <|
          hc_pm.rpow_const fun z' hz' ↦ Or.inl
            (genPolydiscPoincareMetric_pos (fun k ↦ hΩ k.succ) (fun k ↦ hφ k.succ) hz').ne')
    rw [← lintegral_indicator (isOpen_genPolydisc hΩ).measurableSet]
    change ∫⁻ z, _ ∂Measure.pi (fun _ : Fin (d + 1) ↦ (volume : Measure ℂ)) = _
    rw [← hmpV.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurableEmbedding]
    have hlhs_prod : (fun q : ℂ × (Fin d → ℂ) ↦
          (genPolydisc Ω).indicator (fun z ↦
            ENNReal.ofReal ((((m : ℝ) - 1) ^ (d + 1) / Real.pi ^ (d + 1)) *
              genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) * H z)
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm q)) =
        fun q ↦ (Ω 0).indicator wgt0 q.1 *
          ((genPolydisc (Fin.tail Ω)).indicator wgtt q.2 * H (Fin.cons q.1 q.2)) := by
      funext ⟨z₀, z'⟩
      have hmem_iff : Fin.cons z₀ z' ∈ genPolydisc Ω ↔
          z₀ ∈ Ω 0 ∧ z' ∈ genPolydisc (Fin.tail Ω) := by
        simp only [mem_genPolydisc_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.tail]
      rw [hcast]
      by_cases h0 : z₀ ∈ Ω 0 <;> by_cases ht : z' ∈ genPolydisc (Fin.tail Ω)
      · rw [indicator_of_mem (hmem_iff.mpr ⟨h0, ht⟩), indicator_of_mem h0, indicator_of_mem ht]
        dsimp only [wgt0, wgtt]
        have hp_pos0 : 0 < (1 - ‖φ 0 z₀‖ ^ 2)⁻¹ * ‖deriv (φ 0) z₀‖ :=
          mul_pos (inv_pos.mpr <| sub_pos.mpr <| (sq_lt_one_iff₀ (norm_nonneg _)).mpr <|
            mem_ball_zero_iff.mp ((isConformalDiskMap_iff.mp (hφ 0)).2.mapsTo h0))
            (norm_pos_iff.mpr ((hφ 0).deriv_ne_zero (hΩ 0) h0))
        have hp_post : 0 < genPolydiscPoincareMetric (Fin.tail φ) z' :=
          genPolydiscPoincareMetric_pos (fun k ↦ hΩ k.succ) (fun k ↦ hφ k.succ) ht
        have hp_split : genPolydiscPoincareMetric φ (Fin.cons z₀ z') =
            ((1 - ‖φ 0 z₀‖ ^ 2)⁻¹ * ‖deriv (φ 0) z₀‖) *
              genPolydiscPoincareMetric (Fin.tail φ) z' := by
          rw [genPolydiscPoincareMetric_eq_prod, genPolydiscPoincareMetric_eq_prod,
            Fin.prod_univ_succ]; rfl
        have hw0_nn : 0 ≤ ((m : ℝ) - 1) / Real.pi *
            ((1 - ‖φ 0 z₀‖ ^ 2)⁻¹ * ‖deriv (φ 0) z₀‖) ^ (2 - (m : ℝ)) :=
          mul_nonneg (div_nonneg (by linarith [hm2]) Real.pi_pos.le)
            (Real.rpow_nonneg hp_pos0.le _)
        symm
        rw [← mul_assoc, ← ENNReal.ofReal_mul hw0_nn]
        congr 2
        rw [hp_split, Real.mul_rpow hp_pos0.le hp_post.le, pow_succ', pow_succ']
        ring
      · simp [hmem_iff.not.mpr (not_and.mpr fun _ ↦ ht), ht]
      · simp [hmem_iff.not.mpr (not_and_of_not_left _ h0), h0]
      · simp [hmem_iff.not.mpr (not_and_of_not_left _ h0), h0]
    simp_rw [hlhs_prod]
    have hm_pair : Measurable (fun q : ℂ × (Fin d → ℂ) ↦
        (Ω 0).indicator wgt0 q.1 *
          ((genPolydisc (Fin.tail Ω)).indicator wgtt q.2 * H (Fin.cons q.1 q.2))) :=
      (hm_wgt0.comp measurable_fst).mul ((hm_wgtt.comp measurable_snd).mul
        (hH.comp (by
          rw [measurable_pi_iff]; intro i
          refine Fin.cases
            (motive := fun i ↦ Measurable
              (fun q : ℂ × (Fin d → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) q.1 q.2 i))
            ?_ (fun k ↦ ?_) i
          · simpa only [Fin.cons_zero] using measurable_fst
          · simpa only [Fin.cons_succ, Function.comp_def] using
              (measurable_coord_gp k).comp measurable_snd)))
    rw [lintegral_prod _ hm_pair.aemeasurable]
    -- Define the measurable inner integral `G0 : ℂ → ℝ≥0∞`:
    let ψt_ind : Fin d → ℂ → ℂ := fun k ↦ (ball (0 : ℂ) 1).indicator (ψ k.succ)
    let dψt_ind : Fin d → ℂ → ℂ := fun k ↦ (ball (0 : ℂ) 1).indicator (deriv (ψ k.succ))
    have hm_ψt : ∀ k : Fin d, Measurable (ψt_ind k) := fun k ↦
      measurable_indicator_of_continuousOn isOpen_ball
        ((hφ k.succ).differentiableOn_invFunOn (hΩ k.succ)).continuousOn
    have hm_dψt : ∀ k : Fin d, Measurable (dψt_ind k) := fun k ↦
      measurable_indicator_of_continuousOn isOpen_ball
        (((hφ k.succ).differentiableOn_invFunOn (hΩ k.succ)).analyticOnNhd
          isOpen_ball).deriv.differentiableOn.continuousOn
    let G0 : ℂ → ℝ≥0∞ := fun z₀ ↦
      ∫⁻ w', ENNReal.ofReal (∏ k : Fin d, ‖dψt_ind k (w' k)‖ ^ m) *
        H (Fin.cons z₀ (fun k ↦ ψt_ind k (w' k)))
        ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)
    have hG0_meas : Measurable G0 := by
      have hm_prod_G0 : Measurable (fun q : ℂ × (Fin d → ℂ) ↦
          ENNReal.ofReal (∏ k : Fin d, ‖dψt_ind k (q.2 k)‖ ^ m) *
            H (Fin.cons q.1 (fun k ↦ ψt_ind k (q.2 k)))) :=
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun k _ ↦
          (((hm_dψt k).comp ((measurable_coord_gp k).comp measurable_snd)).norm).pow_const m)).mul
          (hH.comp (by
            rw [measurable_pi_iff]; intro i
            refine Fin.cases
              (motive := fun i ↦ Measurable (fun q : ℂ × (Fin d → ℂ) ↦
                Fin.cons (α := fun _ ↦ ℂ) q.1 (fun k ↦ ψt_ind k (q.2 k)) i))
              ?_ (fun k ↦ ?_) i
            · simpa only [Fin.cons_zero] using measurable_fst
            · simpa only [Fin.cons_succ, Function.comp_def] using
                (hm_ψt k).comp ((measurable_coord_gp k).comp measurable_snd)))
      exact hm_prod_G0.lintegral_prod_right'
    have hG0_eq : ∀ z₀ : ℂ, G0 z₀ =
        ∫⁻ w', ENNReal.ofReal (∏ k : Fin d, ‖deriv (ψ k.succ) (w' k)‖ ^ m) *
          H (Fin.cons z₀ (prodConformalMap (Fin.tail ψ) w'))
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) := fun z₀ ↦
      lintegral_congr_ae
        ((ae_mem_unitPolydisc_polydiscBergmanMeasure (fun _ ↦ hq_one)).mono fun w' hw' ↦ by
          simp only [prodConformalMap_def]
          dsimp only [ψt_ind, dψt_ind, Fin.tail]
          have hmem : ∀ k : Fin d, w' k ∈ ball (0 : ℂ) 1 := fun k ↦
            mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw' k)
          have h1 : (∏ k : Fin d, ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k.succ)) (w' k)‖ ^ m) =
              ∏ k : Fin d, ‖deriv (ψ k.succ) (w' k)‖ ^ m :=
            Finset.prod_congr rfl fun k _ ↦ by rw [indicator_of_mem (hmem k)]
          have h2 : (fun k : Fin d ↦ (ball (0 : ℂ) 1).indicator (ψ k.succ) (w' k)) =
              fun k ↦ ψ k.succ (w' k) := funext fun k ↦ indicator_of_mem (hmem k) _
          rw [h1, h2])
    have hlhs_step : (∫⁻ z₀ : ℂ,
          (∫⁻ z' : Fin d → ℂ, (Ω 0).indicator wgt0 z₀ *
            ((genPolydisc (Fin.tail Ω)).indicator wgtt z' * H (Fin.cons z₀ z'))
            ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℂ)))) =
        ∫⁻ z₀ in Ω 0, wgt0 z₀ * G0 z₀ := by
      rw [← lintegral_indicator (hΩ 0).measurableSet]
      refine lintegral_congr fun z₀ ↦ ?_
      by_cases h0 : z₀ ∈ Ω 0
      · rw [indicator_of_mem h0, indicator_of_mem h0]
        have hmHz₀ : Measurable (fun z' : Fin d → ℂ ↦ H (Fin.cons z₀ z')) :=
          hH.comp (by
            rw [measurable_pi_iff]; intro i
            refine Fin.cases
              (motive := fun i ↦ Measurable
                (fun z' : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) z₀ z' i))
              ?_ (fun k ↦ ?_) i
            · simpa only [Fin.cons_zero] using measurable_const
            · simpa only [Fin.cons_succ] using measurable_coord_gp k)
        rw [lintegral_const_mul (wgt0 z₀)
          (show Measurable (fun z' ↦ (genPolydisc (Fin.tail Ω)).indicator wgtt z' *
            H (Fin.cons z₀ z')) from hm_wgtt.mul hmHz₀)]
        congr 1
        have hcongr_ind : (fun z' : Fin d → ℂ ↦
              (genPolydisc (Fin.tail Ω)).indicator wgtt z' * H (Fin.cons z₀ z')) =
            (genPolydisc (Fin.tail Ω)).indicator (fun z' ↦ wgtt z' * H (Fin.cons z₀ z')) := by
          ext z'; by_cases ht : z' ∈ genPolydisc (Fin.tail Ω) <;> simp [ht]
        change (∫⁻ z', _ ∂(volume : Measure (Fin d → ℂ))) = G0 z₀
        rw [hcongr_ind,
          lintegral_indicator (isOpen_genPolydisc (Ω := Fin.tail Ω)
            (fun k ↦ hΩ k.succ)).measurableSet,
          hG0_eq z₀]
        exact lintegral_genPolydisc_poincare_pullback d hm (fun k ↦ hΩ k.succ)
          (fun k ↦ hφ k.succ) hmHz₀
      · simp [h0]
    rw [hlhs_step, lintegral_poincare_pullback_one hm (hΩ 0) (hφ 0) hG0_meas]
    -- Reassemble `polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ m - 2)` on the RHS:
    have hmpB := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ normWeightedDiskMeasure ((m : ℝ) - 2)) 0).symm
    have hrhs_meas : Measurable (fun w : Fin (d + 1) → ℂ ↦
        ENNReal.ofReal (∏ k : Fin (d + 1),
          ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k)) (w k)‖ ^ m) *
          H (fun k ↦ (ball (0 : ℂ) 1).indicator (ψ k) (w k))) := by
      have hm_ψall : ∀ k : Fin (d + 1), Measurable ((ball (0 : ℂ) 1).indicator (ψ k)) := fun k ↦
        measurable_indicator_of_continuousOn isOpen_ball
          ((hφ k).differentiableOn_invFunOn (hΩ k)).continuousOn
      have hm_dψall : ∀ k : Fin (d + 1),
          Measurable ((ball (0 : ℂ) 1).indicator (deriv (ψ k))) := fun k ↦
        measurable_indicator_of_continuousOn isOpen_ball
          (((hφ k).differentiableOn_invFunOn (hΩ k)).analyticOnNhd
            isOpen_ball).deriv.differentiableOn.continuousOn
      exact (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun k _ ↦
        (((hm_dψall k).comp (continuous_apply k).measurable).norm).pow_const m)).mul
        (hH.comp (measurable_pi_iff.mpr fun k ↦
          (hm_ψall k).comp (continuous_apply k).measurable))
    have hrhs_ind : (∫⁻ w, ENNReal.ofReal (∏ k : Fin (d + 1), ‖deriv (ψ k) (w k)‖ ^ m) *
          H (prodConformalMap ψ w)
          ∂polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2)) =
        ∫⁻ w, ENNReal.ofReal (∏ k : Fin (d + 1),
          ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k)) (w k)‖ ^ m) *
          H (fun k ↦ (ball (0 : ℂ) 1).indicator (ψ k) (w k))
          ∂polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2) :=
      lintegral_congr_ae
        ((ae_mem_unitPolydisc_polydiscBergmanMeasure (fun _ ↦ hq_one)).mono fun w hw ↦ by
          dsimp only; rw [prodConformalMap_def]
          have hmem : ∀ k : Fin (d + 1), w k ∈ ball (0 : ℂ) 1 := fun k ↦
            mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)
          have h1 : (∏ k : Fin (d + 1),
              ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k)) (w k)‖ ^ m) =
              ∏ k : Fin (d + 1), ‖deriv (ψ k) (w k)‖ ^ m :=
            Finset.prod_congr rfl fun k _ ↦ by rw [indicator_of_mem (hmem k)]
          have h2 : (fun k : Fin (d + 1) ↦ (ball (0 : ℂ) 1).indicator (ψ k) (w k)) =
              fun k ↦ ψ k (w k) := funext fun k ↦ indicator_of_mem (hmem k) _
          rw [h1, h2])
    have hrhs_pair_meas : AEMeasurable (fun a : ℂ × (Fin d → ℂ) ↦
        ENNReal.ofReal (∏ k : Fin (d + 1),
          ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm a k)‖ ^ m) *
          H (fun k ↦ (ball (0 : ℂ) 1).indicator (ψ k)
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm a k)))
        ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod
          (Measure.pi fun _ : Fin d ↦ normWeightedDiskMeasure ((m : ℝ) - 2))) :=
      (hrhs_meas.comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurable).aemeasurable
    rw [hrhs_ind, polydiscBergmanMeasure_def,
      ← hmpB.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurableEmbedding,
      lintegral_prod _ hrhs_pair_meas]
    refine lintegral_congr_ae ((ae_mem_ball_normWeightedDiskMeasure _).mono fun w₀ hw₀ ↦ ?_)
    dsimp only
    rw [hG0_eq (ψ 0 w₀)]
    have hpi_tail : (Measure.pi fun j : Fin d ↦
          normWeightedDiskMeasure (((fun _ : Fin (d + 1) ↦ (m : ℝ) - 2) (Fin.succAbove 0 j)))) =
        polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) := by
      rw [polydiscBergmanMeasure_def]
    rw [hpi_tail]
    have hm_in_w₀ : AEMeasurable (fun w' : Fin d → ℂ ↦
        ENNReal.ofReal (∏ k : Fin d, ‖deriv (ψ k.succ) (w' k)‖ ^ m) *
          H (Fin.cons (ψ 0 w₀) (prodConformalMap (Fin.tail ψ) w')))
        (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) := by
      have hm1 : Measurable (fun w' : Fin d → ℂ ↦
          ENNReal.ofReal (∏ k : Fin d, ‖dψt_ind k (w' k)‖ ^ m) *
            H (Fin.cons (ψ 0 w₀) (fun k ↦ ψt_ind k (w' k)))) :=
        (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun k _ ↦
          (((hm_dψt k).comp (measurable_coord_gp k)).norm).pow_const m)).mul
          (hH.comp (by
            rw [measurable_pi_iff]; intro i
            refine Fin.cases
              (motive := fun i ↦ Measurable (fun w' : Fin d → ℂ ↦
                Fin.cons (α := fun _ ↦ ℂ) (ψ 0 w₀) (fun k ↦ ψt_ind k (w' k)) i))
              ?_ (fun k ↦ ?_) i
            · simpa only [Fin.cons_zero] using measurable_const
            · simpa only [Fin.cons_succ, Function.comp_def] using
                (hm_ψt k).comp (measurable_coord_gp k)))
      exact hm1.aemeasurable.congr
        ((ae_mem_unitPolydisc_polydiscBergmanMeasure (fun _ ↦ hq_one)).mono fun w' hw' ↦ by
          simp only [prodConformalMap_def]
          dsimp only [ψt_ind, dψt_ind, Fin.tail]
          have hmem : ∀ k : Fin d, w' k ∈ ball (0 : ℂ) 1 := fun k ↦
            mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw' k)
          have h1 : (∏ k : Fin d, ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k.succ)) (w' k)‖ ^ m) =
              ∏ k : Fin d, ‖deriv (ψ k.succ) (w' k)‖ ^ m :=
            Finset.prod_congr rfl fun k _ ↦ by rw [indicator_of_mem (hmem k)]
          have h2 : (fun k : Fin d ↦ (ball (0 : ℂ) 1).indicator (ψ k.succ) (w' k)) =
              fun k ↦ ψ k.succ (w' k) := funext fun k ↦ indicator_of_mem (hmem k) _
          rw [h1, h2])
    rw [← lintegral_const_mul'' _ hm_in_w₀]
    refine lintegral_congr_ae
      ((ae_mem_unitPolydisc_polydiscBergmanMeasure (fun _ ↦ hq_one)).mono fun w' hw' ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hcast (w₀, w'), ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) m)]
    have hmem : ∀ k : Fin d, w' k ∈ ball (0 : ℂ) 1 := fun k ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw' k)
    have hpr_eq : ‖deriv (ψ 0) w₀‖ ^ m * (∏ k : Fin d, ‖deriv (ψ k.succ) (w' k)‖ ^ m) =
        ∏ k : Fin (d + 1),
          ‖(ball (0 : ℂ) 1).indicator (deriv (ψ k)) (Fin.cons (α := fun _ ↦ ℂ) w₀ w' k)‖ ^ m := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, indicator_of_mem hw₀]
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.cons_succ, indicator_of_mem (hmem k)]
    have harg_eq : Fin.cons (ψ 0 w₀) (prodConformalMap (Fin.tail ψ) w') =
        fun k : Fin (d + 1) ↦ (ball (0 : ℂ) 1).indicator (ψ k)
          (Fin.cons (α := fun _ ↦ ℂ) w₀ w' k) := by
      ext i
      refine Fin.cases
        (motive := fun i ↦ Fin.cons (α := fun _ ↦ ℂ) (ψ 0 w₀) (prodConformalMap (Fin.tail ψ) w') i =
          (ball (0 : ℂ) 1).indicator (ψ i) (Fin.cons (α := fun _ ↦ ℂ) w₀ w' i))
        ?_ (fun k ↦ ?_) i
      · simp [indicator_of_mem hw₀]
      · simp [prodConformalMap_apply, Fin.tail, indicator_of_mem (hmem k)]
    rw [hpr_eq, harg_eq]

end ConformalVolumePullback

/-! ### Section 3: Theorem 2.7 — Vector-Valued Inequality and Scalar Equality on $\Omega^n$ -/

section Theorem27

/-- Weighted conformal pullback of a $G$-valued function on `genPolydisc Ω` via
`M : ∀ k, WarschawskiRiemannMap (Ω k)`. -/
def warschawskiVecPullback (p : ℝ) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) (w : Fin n → ℂ) : G :=
  (∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) • f (prodConformalMap (fun k ↦ (M k).map) w)

@[simp]
theorem warschawskiVecPullback_apply (p : ℝ) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) (w : Fin n → ℂ) :
    warschawskiVecPullback p M f w =
      (∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) •
        f (prodConformalMap (fun k ↦ (M k).map) w) := by
  rfl

/-- Vector-valued Hardy/Smirnov space $H^p(\Omega^n; G)$ on a smooth generalized polydisc
(`main.tex:780-787, 814-817, 824-825`). -/
@[expose] def MemGenPolydiscHardyVec (p : ℝ) {n : ℕ} (Ω : Fin n → Set ℂ)
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) : Prop :=
  DifferentiableOn ℂ f (genPolydisc Ω) ∧ MemPolydiscHardyVec p n (warschawskiVecPullback p M f)

/-- Norm $\|f\|_{H^p(\Omega^n)}$ on a smooth generalized polydisc (`main.tex:783-785, 829`). -/
def genPolydiscHardyVecNorm (p : ℝ) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) : ℝ :=
  polydiscHardyVecNorm p (warschawskiVecPullback p M f)

theorem genPolydiscHardyVecNorm_def (p : ℝ) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : (Fin n → ℂ) → G) :
    genPolydiscHardyVecNorm p M f = polydiscHardyVecNorm p (warschawskiVecPullback p M f) := by
  rfl

/-- On a smooth generalized polydisc (`M : ∀ k, WarschawskiRiemannMap (Ω k)`), membership in
`MemGenPolydiscHardyVec p Ω M f` is equivalent to the unweighted growth condition
Eq. (1.1)
with `‖·‖` (`main.tex:815-817`). -/
theorem memGenPolydiscHardyVec_iff_unweighted {p : ℝ} (hp : 0 < p) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : (Fin n → ℂ) → G} :
    MemGenPolydiscHardyVec p Ω M f ↔
      DifferentiableOn ℂ f (genPolydisc Ω) ∧
        ∃ C : ℝ, ∀ r : Fin n → ℝ, (∀ i, r i ∈ Ico (0 : ℝ) 1) →
          (∫ θ : Fin n → AddCircle (1 : ℝ),
            ‖f (prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ))‖ ^ p
              ∂polydiscTorusMeasure n) ≤ C := by
  have hlo_hi : ∀ k : Fin n, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, c ≤ ‖(M k).derivExt w‖ ∧ ‖(M k).derivExt w‖ ≤ C := fun k ↦ by
    have hne : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
    have hc_norm : ContinuousOn (fun w ↦ ‖(M k).derivExt w‖) (closedBall (0 : ℂ) 1) :=
      (M k).continuousOn_derivExt.norm
    obtain ⟨w_min, hw_min, hmin⟩ := (isCompact_closedBall 0 1).exists_isMinOn hne hc_norm
    obtain ⟨w_max, hw_max, hmax⟩ := (isCompact_closedBall 0 1).exists_isMaxOn hne hc_norm
    have hc_pos : 0 < ‖(M k).derivExt w_min‖ :=
      norm_pos_iff.mpr ((M k).derivExt_ne_zero hw_min)
    exact ⟨‖(M k).derivExt w_min‖, ‖(M k).derivExt w_max‖, hc_pos,
      hc_pos.trans_le (isMinOn_iff.mp hmin w_max hw_max),
      fun w hw ↦ ⟨isMinOn_iff.mp hmin w hw, isMaxOn_iff.mp hmax w hw⟩⟩
  choose c C hc_pos hC_pos hbd using hlo_hi
  have hc_pc : ∀ (r : Fin n → ℝ), (∀ i, r i ∈ Ico (0 : ℝ) 1) →
      Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ)) := fun r hr ↦ by
    have heq : (fun θ ↦ prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ)) =
        fun θ k ↦ (M k).map (polydiscRadialPoint r θ k) :=
      funext fun _ ↦ funext fun k ↦ prodConformalMap_apply _ _ k
    rw [heq]
    exact continuous_pi fun k ↦ (M k).continuousOn_map.comp_continuous
      ((continuous_apply k).comp (continuous_polydiscRadialPoint r)) fun θ ↦
        ball_subset_closedBall (mem_ball_zero_iff.mpr
          (mem_unitPolydisc_iff.mp (polydiscRadialPoint_mem_unitPolydisc hr θ) k))
  constructor
  · rintro ⟨hf, _, B, hB⟩
    refine ⟨hf, (∏ k : Fin n, c k)⁻¹ * max B 0, fun r hr ↦ ?_⟩
    have hc_prod : 0 < ∏ k : Fin n, c k := Finset.prod_pos fun k _ ↦ hc_pos k
    rw [le_inv_mul_iff₀ hc_prod]
    have hcont_unw : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ‖f (prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ))‖ ^ p) :=
      ((hf.continuousOn.comp_continuous (hc_pc r hr) fun θ ↦
        (genPolydisc_ball_zero_one n ▸ bijOn_prodConformalMap fun k ↦ (M k).bijOn_ball).mapsTo
          (polydiscRadialPoint_mem_unitPolydisc hr θ)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hcont_w : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ‖warschawskiVecPullback p M f (polydiscRadialPoint r θ)‖ ^ p) := by
      have hd_pb : DifferentiableOn ℂ (warschawskiVecPullback p M f) (unitPolydisc n) :=
        (differentiableOn_finset_prod fun k _ ↦
          ((M k).differentiableOn_derivRpow (1 / p)).comp (differentiable_apply k).differentiableOn
            fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
          (hf.comp (genPolydisc_ball_zero_one n ▸
              differentiableOn_prodConformalMap fun k ↦ (M k).differentiableOn_map)
            (genPolydisc_ball_zero_one n ▸
              (bijOn_prodConformalMap fun k ↦ (M k).bijOn_ball).mapsTo))
      exact ((hd_pb.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le
    rw [← integral_const_mul]
    refine (integral_mono
      ((hcont_unw.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _)
      (hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun θ ↦ ?_).trans ((hB r hr).trans (le_max_left _ _))
    dsimp only [warschawskiVecPullback]
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_prod,
      real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
    refine mul_le_mul_of_nonneg_right
      (finset_prod_le_prod_of_nonneg (fun k _ ↦ (hc_pos k).le) fun k _ ↦ ?_)
      (Real.rpow_nonneg (norm_nonneg _) p)
    have hcl_k : polydiscRadialPoint r θ k ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr
        (mem_unitPolydisc_iff.mp (polydiscRadialPoint_mem_unitPolydisc hr θ) k).le
    rw [(M k).norm_derivRpow_rpow hp hcl_k]; exact (hbd k _ hcl_k).1
  · rintro ⟨hf, B, hB⟩
    have hd_pb : DifferentiableOn ℂ (warschawskiVecPullback p M f) (unitPolydisc n) :=
      (differentiableOn_finset_prod fun k _ ↦
        ((M k).differentiableOn_derivRpow (1 / p)).comp (differentiable_apply k).differentiableOn
          fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
        (hf.comp (genPolydisc_ball_zero_one n ▸
            differentiableOn_prodConformalMap fun k ↦ (M k).differentiableOn_map)
          (genPolydisc_ball_zero_one n ▸
            (bijOn_prodConformalMap fun k ↦ (M k).bijOn_ball).mapsTo))
    refine ⟨hf, hd_pb, (∏ k : Fin n, C k) * max B 0, fun r hr ↦ ?_⟩
    have hcont_unw : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ‖f (prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ))‖ ^ p) :=
      ((hf.continuousOn.comp_continuous (hc_pc r hr) fun θ ↦
        (genPolydisc_ball_zero_one n ▸ bijOn_prodConformalMap fun k ↦ (M k).bijOn_ball).mapsTo
          (polydiscRadialPoint_mem_unitPolydisc hr θ)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hcont_w : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ‖warschawskiVecPullback p M f (polydiscRadialPoint r θ)‖ ^ p) :=
      ((hd_pb.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
        (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦ Or.inr hp.le
    calc polydiscVecRadialMean p (warschawskiVecPullback p M f) r
        ≤ ∫ θ, (∏ k : Fin n, C k) *
            ‖f (prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint r θ))‖ ^ p
            ∂polydiscTorusMeasure n :=
          integral_mono
            (hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hcont_unw.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).const_mul _)
            fun θ ↦ by
              dsimp only [warschawskiVecPullback]
              rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_prod,
                real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
              refine mul_le_mul_of_nonneg_right
                (finset_prod_le_prod_of_nonneg
                  (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun k _ ↦ ?_)
                (Real.rpow_nonneg (norm_nonneg _) p)
              have hcl_k : polydiscRadialPoint r θ k ∈ closedBall (0 : ℂ) 1 :=
                mem_closedBall_zero_iff.mpr
                  (mem_unitPolydisc_iff.mp (polydiscRadialPoint_mem_unitPolydisc hr θ) k).le
              rw [(M k).norm_derivRpow_rpow hp hcl_k]; exact (hbd k _ hcl_k).2
      _ ≤ (∏ k : Fin n, C k) * max B 0 := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((hB r hr).trans (le_max_left _ _))
            (Finset.prod_nonneg fun k _ ↦ (hC_pos k).le)

/-- Distinguished-boundary arc-length integral representation of `genPolydiscHardyVecNorm p M f ^ p`
for scalar functions (`main.tex:783-787`):
$$\|f\|_{H^p(\Omega^n)}^p = \frac{1}{(2\pi)^n} \int_{\partial\Omega^n} |f^*(z)|^p \,
  |dz_1| \cdots |dz_n|.$$ -/
theorem genPolydiscHardyVecNorm_scalar_eq_boundary_integral {p α : ℝ} [Fact (0 < p)]
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} {Ω : Fin n → Set ℂ}
    (hΩ : ∀ k, Complex.IsCkHolderJordanDomain 1 α (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {f : (Fin n → ℂ) → ℂ}
    (hf : MemGenPolydiscHardyVec p Ω M f) :
    let fStar : (Fin n → ℂ) → ℂ := fun z ↦
      limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦
        f (fun k ↦ (M k).map ((r : ℂ) * (M k).invMap (z k))))
    genPolydiscHardyVecNorm p M f ^ p =
      ∫ z, ‖fStar z‖ ^ p ∂genPolydiscBoundaryMeasure hα0 hα1 hΩ := by
  intro fStar
  have hp : 0 < p := Fact.out
  obtain ⟨hd, M_bd, hM_bd⟩ := hf.2
  have hb : SatisfiesPolydiscHardyBound p n (warschawskiVecPullback p M f) := by
    rw [satisfiesPolydiscHardyBound_iff]
    exact ⟨M_bd, fun r hr ↦ by
      rw [polydiscRadialMean_def, ← polydiscVecRadialMean_def]; exact hM_bd r hr⟩
  let g : PolydiscHardy p n := PolydiscHardy.mkOfDifferentiableOn _ hd hb
  have hnorm_eq : genPolydiscHardyVecNorm p M f ^ p = ‖g‖ ^ p := by
    have _ : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    have hbdd : BddAbove (range fun s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
        polydiscVecRadialMean p (warschawskiVecPullback p M f) s.1) := by
      refine ⟨M_bd, ?_⟩; rintro _ ⟨s, rfl⟩; exact hM_bd s.1 s.2
    have hsup_nn : 0 ≤ ⨆ s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p (warschawskiVecPullback p M f) s.1 :=
      (polydiscVecRadialMean_nonneg p _ 0).trans
        (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
    rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
      one_div_mul_cancel hp.ne', Real.rpow_one, PolydiscHardy.norm_rpow_eq_iSup g]
    refine iSup_congr fun r ↦ ?_
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [g]; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd hb
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ)])
  rw [hnorm_eq, ← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow g]
  let F : (Fin n → AddCircle (1 : ℝ)) → (Fin n → ℂ) := fun θ k ↦ (M k).map (circleChar (θ k))
  have hFc : Continuous F :=
    continuous_pi fun k ↦ (M k).continuousOn_map.comp_continuous
      (continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleChar]
  have hFinj : Function.Injective F := fun θ₁ θ₂ h ↦ funext fun k ↦
    AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
      rw [← circleChar_eq_toCircle, ← circleChar_eq_toCircle]
      exact (M k).injOn_closedBall (by rw [mem_closedBall_zero_iff, norm_circleChar])
        (by rw [mem_closedBall_zero_iff, norm_circleChar]) (congrFun h k)
  have hemb : MeasurableEmbedding F :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hFc hFinj
      fun s hs ↦ (hs.isCompact.image hFc).isClosed).measurableEmbedding
  rw [genPolydiscBoundaryMeasure_eq_map_torus hα0 hα1 hΩ M, hemb.integral_map]
  let wNN : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0 :=
    fun θ ↦ ∏ k : Fin n, ‖(M k).derivExt (circleChar (θ k))‖₊
  have hw_meas : Measurable wNN := Finset.measurable_prod Finset.univ fun k _ ↦
    (((M k).continuousOn_derivExt.comp_continuous
      (continuous_circleChar.comp (continuous_apply k)) fun _ ↦ by
        rw [mem_closedBall_zero_iff]; dsimp only [Function.comp_apply]
        rw [norm_circleChar]).nnNorm).measurable
  have hcoe : (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        ∏ k : Fin n, ‖(M k).derivExt (circleChar (θ k))‖ₑ) =
      fun θ ↦ (wNN θ : ℝ≥0∞) := funext fun _ ↦ (map_prod ENNReal.ofNNRealHom _ Finset.univ).symm
  rw [hcoe, integral_withDensity_eq_integral_smul hw_meas]
  refine integral_congr_ae ?_
  filter_upwards [ae_hasRadialLimit g] with θ hθ
  have hcc : ∀ k, circleChar (θ k) ∈ closedBall (0 : ℂ) 1 := fun k ↦ by
    rw [mem_closedBall_zero_iff, norm_circleChar]
  have hs_lim : Tendsto (fun r : ℝ ↦ ∏ k : Fin n,
      (M k).derivRpow (1 / p) ((r : ℂ) * circleChar (θ k)))
      (𝓝[<] (1 : ℝ)) (𝓝 (∏ k : Fin n, (M k).derivRpow (1 / p) (circleChar (θ k)))) := by
    have hc : ContinuousOn (fun r : ℝ ↦ ∏ k : Fin n,
        (M k).derivRpow (1 / p) ((r : ℂ) * circleChar (θ k))) (Icc 0 1) :=
      continuousOn_finset_prod Finset.univ fun k _ ↦ ((M k).continuousOn_derivRpow (1 / p)).comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
    simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using
      (hc.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self⟩)
  have hp_nz : (∏ k : Fin n, (M k).derivRpow (1 / p) (circleChar (θ k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _
  have hf_lim : Tendsto (fun r : ℝ ↦ f (fun k ↦ (M k).map ((r : ℂ) * circleChar (θ k))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (radialBoundaryValue g θ /
        ∏ k : Fin n, (M k).derivRpow (1 / p) (circleChar (θ k)))) := by
    refine (hθ.div hs_lim hp_nz).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    dsimp only [Pi.div_apply, g]
    rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd hb
      (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ),
      warschawskiVecPullback_apply, smul_eq_mul]
    have harg : prodConformalMap (fun k ↦ (M k).map) (polydiscRadialPoint (fun _ ↦ r) θ) =
        fun k ↦ (M k).map ((r : ℂ) * circleChar (θ k)) := by
      ext k; rw [prodConformalMap_apply, polydiscRadialPoint_apply,
        ← PolydiscHardyCore.circleChar_def]
    have hpr : (∏ k : Fin n, (M k).derivRpow (1 / p) (polydiscRadialPoint (fun _ ↦ r) θ k)) =
        ∏ k : Fin n, (M k).derivRpow (1 / p) ((r : ℂ) * circleChar (θ k)) :=
      Finset.prod_congr rfl fun k _ ↦ by
        rw [polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def]
    have hp_r_nz : (∏ k : Fin n, (M k).derivRpow (1 / p) ((r : ℂ) * circleChar (θ k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _
    rw [harg, hpr, mul_comm, mul_div_cancel_right₀ _ hp_r_nz]
  have hfStar_val : fStar (F θ) =
      radialBoundaryValue g θ /
        ∏ k : Fin n, (M k).derivRpow (1 / p) (circleChar (θ k)) := by
    dsimp [fStar, F]
    simp_rw [fun k ↦ (M k).leftInvOn_invMap (hcc k)]
    exact hf_lim.limUnder_eq
  rw [NNReal.smul_def, smul_eq_mul, hfStar_val, norm_div,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _), norm_prod,
    real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
  have hw_eq : (wNN θ : ℝ) = ∏ k : Fin n, ‖(M k).derivRpow (1 / p) (circleChar (θ k))‖ ^ p := by
    simp only [wNN, NNReal.coe_prod, coe_nnNorm]
    exact Finset.prod_congr rfl fun k _ ↦ ((M k).norm_derivRpow_rpow hp (hcc k)).symm
  have hw_nz : (∏ k : Fin n, ‖(M k).derivRpow (1 / p) (circleChar (θ k))‖ ^ p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr ((M k).derivRpow_ne_zero _ _)) p).ne'
  rw [hw_eq, mul_div_cancel₀ _ hw_nz]

theorem invFunOn_warschawski_invMap_eq {D : Set ℂ} (M : WarschawskiRiemannMap D)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Function.invFunOn M.invMap D w = M.map w ∧
      deriv (Function.invFunOn M.invMap D) w = deriv M.map w := by
  obtain ⟨hinvd, hinvb⟩ := isConformalDiskMap_iff.mp M.isConformalDiskMap_invMap
  have hpt : ∀ ζ ∈ ball (0 : ℂ) 1, Function.invFunOn M.invMap D ζ = M.map ζ := fun ζ hζ ↦ by
    have h1 : M.invMap (M.map ζ) = ζ := M.leftInvOn_invMap (ball_subset_closedBall hζ)
    calc Function.invFunOn M.invMap D ζ = Function.invFunOn M.invMap D (M.invMap (M.map ζ)) := by
          rw [h1]
      _ = M.map ζ := hinvb.injOn.leftInvOn_invFunOn (M.bijOn_ball.mapsTo hζ)
  refine ⟨hpt w hw, ?_⟩
  exact Filter.EventuallyEq.deriv_eq (by
    filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ; exact hpt ζ hζ)

/-- Exact Bochner-integral pullback identity reducing the Poincaré-weighted integral on
`genPolydisc Ω` to the weighted Bergman integral on `unitPolydisc n`. -/
theorem genPolydisc_burbea_vec_integral_eq {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    {G : Fin m → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] [∀ j, FiniteDimensional ℂ (G j)]
    {f : (j : Fin m) → (Fin n → ℂ) → G j}
    (hf : ∀ j, MemGenPolydiscHardyVec (p j) Ω M (f j)) :
    IntegrableOn (fun z : Fin n → ℂ ↦ (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∏ j : Fin m, ‖f j z‖ ^ p j) * genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ)))
      (genPolydisc Ω) volume ∧
    (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
      ∫ w, (∏ j : Fin m, ‖warschawskiVecPullback (p j) M (f j) w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := fun _ ↦ by linarith [hm2]
  obtain ⟨hpb_int, hpb_le⟩ := burbea_polydisc_vec_integrable_and_le hm hp fun j ↦ (hf j).2
  -- Measurable indicator of `∏ j, ‖f j z‖ ^ p j` on `genPolydisc Ω`:
  let H : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((genPolydisc Ω).indicator (fun x ↦ ∏ j : Fin m, ‖f j x‖ ^ p j) z)
  have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp <|
    measurable_indicator_of_continuousOn (isOpen_genPolydisc hΩ)
      (continuousOn_finset_prod Finset.univ fun j _ ↦
        ((hf j).1.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le)
  have hpull := lintegral_genPolydisc_poincare_pullback n hm hΩ
    (fun k ↦ (M k).isConformalDiskMap_invMap) hH_meas
  let ψM : Fin n → ℂ → ℂ := fun k ↦ Function.invFunOn (M k).invMap (Ω k)
  -- Identify the RHS of `hpull` with the weighted Bergman integral on `unitPolydisc n`:
  have hrhs_pull : (∫⁻ w, ENNReal.ofReal (∏ k : Fin n, ‖deriv (ψM k) (w k)‖ ^ m) *
        H (prodConformalMap ψM w) ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
      ∫⁻ w, ENNReal.ofReal (∏ j : Fin m,
        ‖warschawskiVecPullback (p j) M (f j) w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) := by
    refine lintegral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun w hw ↦ ?_)
    dsimp only [H, warschawskiVecPullback]
    have hwk : ∀ k : Fin n, w k ∈ ball (0 : ℂ) 1 := fun k ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)
    have hψM_map : prodConformalMap ψM w = prodConformalMap (fun k ↦ (M k).map) w := by
      ext k; rw [prodConformalMap_apply, prodConformalMap_apply]
      exact (invFunOn_warschawski_invMap_eq (M k) (hwk k)).1
    have hmap_in : prodConformalMap (fun k ↦ (M k).map) w ∈ genPolydisc Ω :=
      mem_genPolydisc_iff.mpr fun k ↦ by
        rw [prodConformalMap_apply]; exact (M k).bijOn_ball.mapsTo (hwk k)
    rw [hψM_map, indicator_of_mem hmap_in,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ pow_nonneg (norm_nonneg _) m)]
    congr 1
    have hder_eq : (∏ k : Fin n, ‖deriv (ψM k) (w k)‖ ^ m) =
        ∏ j : Fin m, ∏ k : Fin n, ‖(M k).derivExt (w k)‖ := by
      rw [Finset.prod_const, Finset.card_fin, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [(invFunOn_warschawski_invMap_eq (M k) (hwk k)).2,
        ← (M k).derivExt_eq_deriv (w k) (hwk k)]
    rw [hder_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_prod,
      real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [(M k).norm_derivRpow_rpow (hp j) (ball_subset_closedBall (hwk k))]
  -- Identify the LHS integrand using conformal invariance `genPolydiscPoincareMetric_congr`:
  let G_int : (Fin n → ℂ) → ℝ := fun z ↦
    (((m : ℝ) - 1) ^ n / Real.pi ^ n) * (∏ j : Fin m, ‖f j z‖ ^ p j) *
      genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))
  have hG_nn : ∀ z ∈ genPolydisc Ω, 0 ≤ G_int z := fun z hz ↦
    mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hm2]) n)
      (pow_nonneg Real.pi_pos.le n))
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)))
      (Real.rpow_nonneg (genPolydiscPoincareMetric_pos hΩ hφ hz).le _)
  have hlhs_pull : (∫⁻ z in genPolydisc Ω, ENNReal.ofReal (G_int z)) =
      ∫⁻ z in genPolydisc Ω,
        ENNReal.ofReal ((((m : ℝ) - 1) ^ n / Real.pi ^ n) *
          genPolydiscPoincareMetric (fun k ↦ (M k).invMap) z ^ (2 - (m : ℝ))) * H z := by
    refine setLIntegral_congr_fun (isOpen_genPolydisc hΩ).measurableSet fun z hz ↦ ?_
    dsimp only [G_int, H]
    rw [indicator_of_mem hz,
      genPolydiscPoincareMetric_congr hΩ hφ (fun k ↦ (M k).isConformalDiskMap_invMap) hz,
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hm2]) n)
        (pow_nonneg Real.pi_pos.le n))
        (Real.rpow_nonneg
          (genPolydiscPoincareMetric_pos hΩ (fun k ↦ (M k).isConformalDiskMap_invMap) hz).le _))]
    congr 1; ring
  have hlint_eq : (∫⁻ z in genPolydisc Ω, ENNReal.ofReal (G_int z)) =
      ENNReal.ofReal (∫ w, (∏ j : Fin m, ‖warschawskiVecPullback (p j) M (f j) w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) := by
    rw [hlhs_pull, hpull, hrhs_pull,
      ← ofReal_integral_eq_lintegral_ofReal hpb_int
        (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦
          Real.rpow_nonneg (norm_nonneg _) (p j))]
  -- Deduce `IntegrableOn G_int (genPolydisc Ω) volume`:
  have hG_cont : ContinuousOn G_int (genPolydisc Ω) := by
    have hc_pm : ContinuousOn (genPolydiscPoincareMetric φ) (genPolydisc Ω) := by
      rw [funext (genPolydiscPoincareMetric_eq_prod φ)]
      exact continuousOn_finset_prod Finset.univ fun k _ ↦ by
        obtain ⟨hdk, hbk⟩ := isConformalDiskMap_iff.mp (hφ k)
        exact (((continuousOn_const.sub (((hdk.continuousOn.comp (continuous_apply k).continuousOn
          fun z hz ↦ mem_genPolydisc_iff.mp hz k).norm).pow 2)).inv₀ fun z hz ↦
            (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr
              (mem_ball_zero_iff.mp (hbk.mapsTo (mem_genPolydisc_iff.mp hz k))))).ne').mul
          (((hdk.analyticOnNhd (hΩ k)).deriv.differentiableOn.continuousOn.comp
            (continuous_apply k).continuousOn fun z hz ↦ mem_genPolydisc_iff.mp hz k).norm))
    exact (continuousOn_const.mul (continuousOn_finset_prod Finset.univ fun j _ ↦
      ((hf j).1.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le)).mul
      (hc_pm.rpow_const fun z hz ↦ Or.inl (genPolydiscPoincareMetric_pos hΩ hφ hz).ne')
  have hG_int_on : IntegrableOn G_int (genPolydisc Ω) volume := by
    have hm_ind := measurable_indicator_of_continuousOn (isOpen_genPolydisc hΩ) hG_cont
    refine ⟨hm_ind.aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem (isOpen_genPolydisc hΩ).measurableSet fun z hz ↦
        indicator_of_mem hz _), ?_⟩
    rw [hasFiniteIntegral_def]
    have hcongr_en : ∀ᵐ z ∂volume.restrict (genPolydisc Ω),
        ‖G_int z‖ₑ = ENNReal.ofReal (G_int z) :=
      ae_restrict_of_forall_mem (isOpen_genPolydisc hΩ).measurableSet fun z hz ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nn z hz)]
    rw [lintegral_congr_ae hcongr_en, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hG_int_on, ?_⟩
  have hreal_eq : (∫ z in genPolydisc Ω, G_int z) =
      ∫ w, (∏ j : Fin m, ‖warschawskiVecPullback (p j) M (f j) w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) := by
    have h1 := congrArg ENNReal.toReal hlint_eq
    rwa [← ofReal_integral_eq_lintegral_ofReal hG_int_on
        (ae_restrict_of_forall_mem (isOpen_genPolydisc hΩ).measurableSet hG_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg (isOpen_genPolydisc hΩ).measurableSet hG_nn),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j))] at h1
  have hconst_out : (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
      ∫ z in genPolydisc Ω, G_int z := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (isOpen_genPolydisc hΩ).measurableSet fun z _ ↦ by
      dsimp [G_int]; ring
  rw [hconst_out, hreal_eq]

/-- **Theorem 2.7 (`main.tex:824-830`, Vector-Valued Inequality on Generalized Polydiscs)**:
for `m ≥ 2`, `p_j > 0`, smooth Jordan domains `Ω_k` with Warschawski Riemann maps `M k`, any
conformal maps `φ_k : Ω_k → U` defining the Poincaré metric `λ_{Ω^n}`, and vector-valued Hardy
functions `f_j ∈ H^{p_j}(Ω^n; G_j)`, the Poincaré-weighted product integral is Bochner integrable
on `Ω^n` and bounded by `∏_{j=1}^m ‖f_j‖_{H^{p_j}(Ω^n)}^{p_j}`. -/
theorem genPolydisc_burbea_vec_le {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    {G : Fin m → Type*} [∀ j, NormedAddCommGroup (G j)]
    [∀ j, InnerProductSpace ℂ (G j)] [∀ j, FiniteDimensional ℂ (G j)]
    {f : (j : Fin m) → (Fin n → ℂ) → G j}
    (hf : ∀ j, MemGenPolydiscHardyVec (p j) Ω M (f j)) :
    IntegrableOn (fun z : Fin n → ℂ ↦ (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∏ j : Fin m, ‖f j z‖ ^ p j) * genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ)))
      (genPolydisc Ω) volume ∧
    (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) ≤
      ∏ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j := by
  obtain ⟨hint, heq⟩ := genPolydisc_burbea_vec_integral_eq hm hp hΩ M hφ hf
  exact ⟨hint, heq.le.trans (burbea_polydisc_vec_integrable_and_le hm hp fun j ↦ (hf j).2).2⟩

/-- Explicit $\mathbb{C}^l$-valued (`EuclideanSpace ℂ (Fin (l j))`) specialization of Theorem 2.7
(`main.tex:813-830`). -/
theorem genPolydisc_burbea_euclideanVec_le {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k)) {l : Fin m → ℕ}
    {f : (j : Fin m) → (Fin n → ℂ) → EuclideanSpace ℂ (Fin (l j))}
    (hf : ∀ j, MemGenPolydiscHardyVec (p j) Ω M (f j)) :
    (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) ≤
      ∏ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j :=
  (genPolydisc_burbea_vec_le hm hp hΩ M hφ hf).2


end Theorem27

end Papers.arxiv_1105_4374
end
