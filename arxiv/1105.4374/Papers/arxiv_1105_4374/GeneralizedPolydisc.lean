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

public import Papers.arxiv_1105_4374.VectorGeneralizedPolydisc

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Scalar Equality Characterization in Theorem 2.7 and Mateljević–Pavlović Specialization

Completes Theorem 2.7 (`main.tex`, lines 831–845) and the
Mateljević–Pavlović specialization (Eq. (1.4), lines 453–460 and 842–844) from Marković's
`arXiv:1105.4374v1`:

1. **Scalar Equality Characterization in Theorem 2.7 (`main.tex:831-840`)**:
   - Bremermann reproducing-kernel form $f_j = C_j K_{\Omega^n}^{2 / p_j}(\cdot, \zeta)$
     (`genPolydisc_burbea_scalar_eq_iff`);
   - Conformal-derivative form $f_j = C'_j (\prod_{k=1}^n \psi'_k)^{1 / p_j}$ for conformal maps
     $\psi_k : \Omega_k \to \mathbf{U}$ (`genPolydisc_burbea_scalar_eq_conformal_iff`).
2. **Mateljević–Pavlović Specialization (`n = 1, m = 2`, Eq. (1.4), `main.tex:453-460`)**:
   `mateljevic_pavlovic_le` and `mateljevic_pavlovic_eq_iff`, plus non-vacuity witness
   `theorem_2_7_nonvacuous`.

## Source correspondence

* `main.tex` lines 453–460 and 831–845 (Theorem 2.7 equality,
  Mateljević–Pavlović).

## Formalization notes

None for Theorem 2.7 or the Mateljević–Pavlović specialization (under the distinguished-boundary
norm fixed in `main.tex:783-785`; see `DomainSmirnov.lean` for Remark 2.6 lines 775–780).
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

section Theorem27Equality

/-! ### Section 4: Scalar Equality Characterization in Theorem 2.7 and Mateljević–Pavlović -/

private lemma conj_ne_zero_gp {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 := by
  simpa using hz

private lemma tendsto_finset_prod_gp {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Canonical holomorphic $(2 / p)$-th power $K_{\Omega^n}^{2 / p}(z, \zeta)$ of Bremermann's
reproducing kernel (`main.tex:835-838`). When `p = 2`, this coincides with
`warschawskiSzegoKernel M z ζ`. -/
def warschawskiSzegoKernelPower (p : ℝ) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) (z ζ : Fin n → ℂ) : ℂ :=
  polydiscSzegoPower p n (prodConformalMap (fun k ↦ (M k).invMap) z)
      (prodConformalMap (fun k ↦ (M k).invMap) ζ) *
    ∏ k : Fin n, (M k).derivRpow (-1 / p) ((M k).invMap (z k)) *
      starRingEnd ℂ ((M k).derivRpow (-1 / p) ((M k).invMap (ζ k)))

theorem warschawskiSzegoKernelPower_norm_rpow {p : ℝ} (hp : 0 < p) {n : ℕ} {Ω : Fin n → Set ℂ}
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {z ζ : Fin n → ℂ}
    (hz : z ∈ genPolydisc Ω) (hζ : ζ ∈ genPolydisc Ω) :
    ‖warschawskiSzegoKernelPower p M z ζ‖ ^ p = ‖warschawskiSzegoKernel M z ζ‖ ^ 2 := by
  simp only [warschawskiSzegoKernelPower, warschawskiSzegoKernel_def,
    genPolydiscSzegoKernel_def, polydiscSzegoPower_def, polydiscSzegoKernel_def, norm_mul,
    norm_prod]
  rw [Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _,
    real_finset_prod_rpow _ _ _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _),
    ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show -(2 / (p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
      show -(2 / p) * p = -2 by field_simp [hp.ne'],
      Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, inv_pow]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hzk : (M k).invMap (z k) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall <|
      (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
        (mem_genPolydisc_iff.mp hz k)
    have hζk : (M k).invMap (ζ k) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall <|
      (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
        (mem_genPolydisc_iff.mp hζ k)
    rw [Complex.norm_conj, Complex.norm_conj,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_pow,
      (M k).norm_derivRpow (-1 / p) hzk, (M k).norm_derivRpow (-1 / p) hζk,
      (M k).norm_derivRpow (-1 / 2) hzk, (M k).norm_derivRpow (-1 / 2) hζk,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hp.ne'] <;> ring

theorem memGenPolydiscHardyVec_warschawskiSzegoKernelPower {p : ℝ} (hp : 0 < p) {n : ℕ}
    {Ω : Fin n → Set ℂ} (M : ∀ k, WarschawskiRiemannMap (Ω k)) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ genPolydisc Ω) :
    MemGenPolydiscHardyVec p Ω M (fun z ↦ warschawskiSzegoKernelPower p M z ζ) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  let η : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).invMap) ζ
  have hη : η ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun k ↦ by
    dsimp [η]; rw [prodConformalMap_apply]
    exact mem_ball_zero_iff.mp ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
      (mem_genPolydisc_iff.mp hζ k))
  have hd_dom : DifferentiableOn ℂ (fun z ↦ warschawskiSzegoKernelPower p M z ζ)
      (genPolydisc Ω) := by
    have hd_sz : DifferentiableOn ℂ (fun w ↦ polydiscSzegoPower p n w η) (unitPolydisc n) :=
      ((polydiscSzegoPowerVec p n hη).differentiableOn).congr fun w hw ↦
        (polydiscSzegoPowerVec_apply_of_mem p n hη hw).symm
    refine (hd_sz.comp (differentiableOn_prodConformalMap fun k ↦
        (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).1)
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun k ↦ by
        rw [prodConformalMap_apply]
        exact mem_ball_zero_iff.mp
          ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_genPolydisc_iff.mp hz k))).mul ?_
    exact differentiableOn_finset_prod fun k _ ↦
      (((M k).differentiableOn_derivRpow (-1 / p)).comp
        ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).1.comp
          (differentiable_apply k).differentiableOn fun z hz ↦ mem_genPolydisc_iff.mp hz k)
        fun z hz ↦ (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
          (mem_genPolydisc_iff.mp hz k)).mul (differentiableOn_const _)
  let c₀ : ℂ := ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p) (η k))
  have hpb_eq : ∀ w ∈ unitPolydisc n,
      warschawskiVecPullback p M (fun z ↦ warschawskiSzegoKernelPower p M z ζ) w =
        c₀ * polydiscSzegoPowerVec p n hη w := fun w hw ↦ by
    rw [warschawskiVecPullback_apply]
    dsimp only [warschawskiSzegoKernelPower, c₀]
    rw [smul_eq_mul, polydiscSzegoPowerVec_apply_of_mem p n hη hw]
    have hinv_w : prodConformalMap (fun k ↦ (M k).invMap)
        (prodConformalMap (fun k ↦ (M k).map) w) = w := by
      ext k; simp only [prodConformalMap_apply]; exact (M k).leftInvOn_invMap
        (ball_subset_closedBall (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)))
    have hmw : ∀ k, (M k).invMap (prodConformalMap (fun k ↦ (M k).map) w k) = w k := fun k ↦ by
      rw [prodConformalMap_apply]
      exact (M k).leftInvOn_invMap
        (ball_subset_closedBall (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)))
    have hmζ : ∀ k, (M k).invMap (ζ k) = η k := fun k ↦
      (prodConformalMap_apply (fun i ↦ (M i).invMap) ζ k).symm
    rw [hinv_w, Finset.prod_mul_distrib]
    simp_rw [hmw, hmζ]
    have hcancel : (∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) *
        (∏ k : Fin n, (M k).derivRpow (-1 / p) (w k)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [(M k).derivRpow_def, (M k).derivRpow_def, ← Complex.exp_add]
      have h0 : ((1 / p : ℝ) : ℂ) * (M k).logDeriv (w k) +
          ((-1 / p : ℝ) : ℂ) * (M k).logDeriv (w k) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    change (∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) *
      (polydiscSzegoPower p n w η *
        ((∏ k : Fin n, (M k).derivRpow (-1 / p) (w k)) *
          ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p) (η k)))) = _
    calc (∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) *
          (polydiscSzegoPower p n w η *
            ((∏ k : Fin n, (M k).derivRpow (-1 / p) (w k)) *
              ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p) (η k))))
        = ((∏ k : Fin n, (M k).derivRpow (1 / p) (w k)) *
            (∏ k : Fin n, (M k).derivRpow (-1 / p) (w k))) *
          ((∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p) (η k))) *
            polydiscSzegoPower p n w η) := by ring
      _ = _ := by rw [hcancel, one_mul]
  let g₀ : PolydiscHardy p n := c₀ • polydiscSzegoPowerVec p n hη
  refine ⟨hd_dom, g₀.differentiableOn.congr (fun w hw ↦ by
      rw [hpb_eq w hw, PolydiscHardy.smul_apply]),
    ‖g₀‖ ^ p, fun r hr ↦ ?_⟩
  have hcongr : polydiscVecRadialMean p
      (warschawskiVecPullback p M (fun z ↦ warschawskiSzegoKernelPower p M z ζ)) r =
      polydiscRadialMean p g₀ r := by
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [hpb_eq _ (polydiscRadialPoint_mem_unitPolydisc hr θ), PolydiscHardy.smul_apply])
  rw [hcongr]; exact g₀.polydiscRadialMean_le_norm_rpow hr

/-- **Theorem 2.7 (`main.tex:831-838`, Scalar Equality Characterization via Bremermann's Kernel)**:
for complex-valued Hardy functions $f_j \in H^{p_j}(\Omega^n)$, equality holds in Theorem 2.7 if
and only if either some $f_j$ vanishes identically on $\Omega^n$ or there exist a point
$\zeta \in \Omega^n$ and nonzero constants $C_j \ne 0$ such that
$f_j(z) = C_j K_{\Omega^n}^{2 / p_j}(z, \zeta)$ for all $z \in \Omega^n$. -/
theorem genPolydisc_burbea_scalar_eq_iff {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [inst : ∀ j, Fact (0 < p j)] {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    {f : (j : Fin m) → (Fin n → ℂ) → ℂ}
    (hf : ∀ j, MemGenPolydiscHardyVec (p j) Ω M (f j)) :
    ((((m : ℝ) - 1) ^ n / Real.pi ^ n) *
        (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
          genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
      ∏ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j) ↔
    (∃ j : Fin m, ∀ z ∈ genPolydisc Ω, f j z = 0) ∨
      ∃ (ζ : Fin n → ℂ), ζ ∈ genPolydisc Ω ∧
        ∃ C : Fin m → ℂ, (∀ j, C j ≠ 0) ∧
          ∀ j : Fin m, ∀ z ∈ genPolydisc Ω,
            f j z = C j * warschawskiSzegoKernelPower (p j) M z ζ := by
  have hp : ∀ j, 0 < p j := fun j ↦ (inst j).out
  have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := fun _ ↦ by
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hb : ∀ j, SatisfiesPolydiscHardyBound (p j) n
      (warschawskiVecPullback (p j) M (f j)) := fun j ↦ by
    obtain ⟨_, B, hB⟩ := (hf j).2
    rw [satisfiesPolydiscHardyBound_iff]
    exact ⟨B, fun r hr ↦ by rw [polydiscRadialMean_def, ← polydiscVecRadialMean_def]; exact hB r hr⟩
  let g : (j : Fin m) → PolydiscHardy (p j) n := fun j ↦
    PolydiscHardy.mkOfDifferentiableOn _ (hf j).2.1 (hb j)
  -- Identify both sides of Theorem 2.7 with `burbea_polydisc_eq_norm_iff` on `g`:
  have hnorm_g : ∀ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j = ‖g j‖ ^ p j :=
    fun j ↦ by
      have _ : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
        ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
      obtain ⟨_, B, hB⟩ := (hf j).2
      have hbdd : BddAbove (range fun s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
          polydiscVecRadialMean (p j) (warschawskiVecPullback (p j) M (f j)) s.1) := by
        refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact hB s.1 s.2
      have hsup_nn : 0 ≤ ⨆ s : {s : Fin n → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
          polydiscVecRadialMean (p j) (warschawskiVecPullback (p j) M (f j)) s.1 :=
        (polydiscVecRadialMean_nonneg (p j) _ 0).trans
          (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
      rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
        one_div_mul_cancel (hp j).ne', Real.rpow_one, PolydiscHardy.norm_rpow_eq_iSup (g j)]
      refine iSup_congr fun r ↦ ?_
      rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only [g]; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j)
          (polydiscRadialPoint_mem_unitPolydisc r.2 θ)])
  have hlhs_eq : (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
      (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
      ∫ w, (∏ j : Fin m, ‖g j w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) := by
    rw [(genPolydisc_burbea_vec_integral_eq hm hp hΩ M hφ hf).2]
    refine integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun w hw ↦ ?_)
    dsimp only [g]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j) hw]
  rw [hlhs_eq, show (∏ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j) =
      ∏ j : Fin m, ‖g j‖ ^ p j from Finset.prod_congr rfl fun j _ ↦ hnorm_g j,
    burbea_polydisc_eq_norm_iff hm g]
  constructor
  · rintro (⟨j, hj0⟩ | ⟨η, hη, c, hc_nz, hg_eq⟩)
    · refine Or.inl ⟨j, fun z hz ↦ ?_⟩
      let w : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).invMap) z
      have hw : w ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun k ↦ by
        dsimp [w]; rw [prodConformalMap_apply]
        exact mem_ball_zero_iff.mp
          ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_genPolydisc_iff.mp hz k))
      have h0 : g j w = 0 := by rw [hj0]; rfl
      dsimp only [g] at h0
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j) hw,
        warschawskiVecPullback_apply, smul_eq_mul] at h0
      have hmap_w : prodConformalMap (fun k ↦ (M k).map) w = z := by
        ext k; dsimp [w]; simp only [prodConformalMap_apply]
        exact (M k).rightInvOn_invMap (subset_closure (mem_genPolydisc_iff.mp hz k))
      rw [hmap_w] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _)
    · let ζ : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).map) η
      have hζ : ζ ∈ genPolydisc Ω := mem_genPolydisc_iff.mpr fun k ↦ by
        dsimp [ζ]; rw [prodConformalMap_apply]
        exact (M k).bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hη k))
      have hinv_ζ : prodConformalMap (fun k ↦ (M k).invMap) ζ = η := by
        ext k; dsimp [ζ]; simp only [prodConformalMap_apply]; exact (M k).leftInvOn_invMap
          (ball_subset_closedBall (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hη k)))
      let dζ : Fin m → ℂ := fun j ↦
        ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p j) (η k))
      have hdζ_nz : ∀ j, dζ j ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          conj_ne_zero_gp ((M k).derivRpow_ne_zero _ _)
      refine Or.inr ⟨ζ, hζ, fun j ↦ c j / dζ j, fun j ↦ div_ne_zero (hc_nz j) (hdζ_nz j),
        fun j z hz ↦ ?_⟩
      let w : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).invMap) z
      have hw : w ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun k ↦ by
        dsimp [w]; rw [prodConformalMap_apply]
        exact mem_ball_zero_iff.mp
          ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_genPolydisc_iff.mp hz k))
      have hgw := congrArg (fun h : PolydiscHardy (p j) n ↦ h w) (hg_eq j)
      dsimp only [g] at hgw
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j) hw,
        warschawskiVecPullback_apply,
        PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) n hη hw,
        smul_eq_mul] at hgw
      have hmap_w : prodConformalMap (fun k ↦ (M k).map) w = z := by
        ext k; dsimp [w]; simp only [prodConformalMap_apply]
        exact (M k).rightInvOn_invMap (subset_closure (mem_genPolydisc_iff.mp hz k))
      rw [hmap_w] at hgw
      have hcancel : (∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) *
          (∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        rw [(M k).derivRpow_def, (M k).derivRpow_def, ← Complex.exp_add]
        have h0 : ((1 / p j : ℝ) : ℂ) * (M k).logDeriv (w k) +
            ((-1 / p j : ℝ) : ℂ) * (M k).logDeriv (w k) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      have hf_val : f j z = c j * polydiscSzegoPower (p j) n w η *
          ∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k) := by
        calc f j z = f j z * ((∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) *
              (∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k))) := by rw [hcancel, mul_one]
          _ = ((∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) * f j z) *
              (∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k)) := by ring
          _ = _ := by rw [hgw]
      have hmw : ∀ x, (M x).invMap (z x) = w x := fun x ↦
        (prodConformalMap_apply (fun i ↦ (M i).invMap) z x).symm
      have hmζ : ∀ x, (M x).invMap (ζ x) = η x := fun x ↦ by
        rw [← hinv_ζ, prodConformalMap_apply]
      rw [hf_val, warschawskiSzegoKernelPower, hinv_ζ, Finset.prod_mul_distrib]
      simp_rw [hmw, hmζ]
      change _ = (c j / dζ j) * (polydiscSzegoPower (p j) n w η *
        ((∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k)) * dζ j))
      field_simp [hdζ_nz j]
  · rintro (⟨j, hj0⟩ | ⟨ζ, hζ, C, hC_nz, hf_eq⟩)
    · refine Or.inl ⟨j, PolydiscHardy.ext fun w hw ↦ ?_⟩
      dsimp only [g]
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j) hw,
        warschawskiVecPullback_apply, hj0 _ (mem_genPolydisc_iff.mpr fun k ↦ by
          rw [prodConformalMap_apply]
          exact (M k).bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k))),
        smul_zero]
      rfl
    · let η : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).invMap) ζ
      have hη : η ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun k ↦ by
        dsimp [η]; rw [prodConformalMap_apply]
        exact mem_ball_zero_iff.mp
          ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_genPolydisc_iff.mp hζ k))
      let dζ : Fin m → ℂ := fun j ↦
        ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p j) (η k))
      have hdζ_nz : ∀ j, dζ j ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          conj_ne_zero_gp ((M k).derivRpow_ne_zero _ _)
      refine Or.inr ⟨η, hη, fun j ↦ C j * dζ j, fun j ↦ mul_ne_zero (hC_nz j) (hdζ_nz j),
        fun j ↦ PolydiscHardy.ext fun w hw ↦ ?_⟩
      dsimp only [g]
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 (hb j) hw,
        warschawskiVecPullback_apply, PolydiscHardy.smul_apply,
        polydiscSzegoPowerVec_apply_of_mem (p j) n hη hw,
        smul_eq_mul,
        hf_eq j _ (mem_genPolydisc_iff.mpr fun k ↦ by
          rw [prodConformalMap_apply]
          exact (M k).bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k))),
        warschawskiSzegoKernelPower]
      have hinv_w : prodConformalMap (fun k ↦ (M k).invMap)
          (prodConformalMap (fun k ↦ (M k).map) w) = w := by
        ext k; simp only [prodConformalMap_apply]; exact (M k).leftInvOn_invMap
          (ball_subset_closedBall (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)))
      have hmw : ∀ x, (M x).invMap (prodConformalMap (fun k ↦ (M k).map) w x) = w x := fun x ↦ by
        rw [prodConformalMap_apply]
        exact (M x).leftInvOn_invMap
          (ball_subset_closedBall (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw x)))
      have hmζ : ∀ x, (M x).invMap (ζ x) = η x := fun x ↦
        (prodConformalMap_apply (fun i ↦ (M i).invMap) ζ x).symm
      rw [hinv_w, Finset.prod_mul_distrib]
      simp_rw [hmw, hmζ]
      have hcancel : (∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) *
          (∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        rw [(M k).derivRpow_def, (M k).derivRpow_def, ← Complex.exp_add]
        have h0 : ((1 / p j : ℝ) : ℂ) * (M k).logDeriv (w k) +
            ((-1 / p j : ℝ) : ℂ) * (M k).logDeriv (w k) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      change (∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) *
          (C j * (polydiscSzegoPower (p j) n w η *
            ((∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k)) * dζ j))) =
        (C j * dζ j) * polydiscSzegoPower (p j) n w η
      calc _ = ((∏ k : Fin n, (M k).derivRpow (1 / p j) (w k)) *
            (∏ k : Fin n, (M k).derivRpow (-1 / p j) (w k))) *
          ((C j * dζ j) * polydiscSzegoPower (p j) n w η) := by ring
        _ = _ := by rw [hcancel, one_mul]

/-- **Theorem 2.7 (`main.tex:835-840`, Conformal-Map Equality Characterization)**:
equality holds in Theorem 2.7 if and only if either some $f_j$ vanishes identically on $\Omega^n$
or there exist conformal maps $\psi_k : \Omega_k \to \mathbf{U}$ (`IsConformalDiskMap (Ω k) (ψ k)`),
nonzero constants $C'_j \ne 0$, and holomorphic $(1 / p_j)$-powers $r_{j,k}$ of $\psi_k'$ on
$\Omega_k$ such that $f_j(z) = C'_j \prod_{k=1}^n r_{j,k}(z_k)$ for all $z \in \Omega^n$. -/
theorem genPolydisc_burbea_scalar_eq_conformal_iff {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [inst : ∀ j, Fact (0 < p j)] {Ω : Fin n → Set ℂ} (hΩ : ∀ k, IsOpen (Ω k))
    (M : ∀ k, WarschawskiRiemannMap (Ω k)) {φ : Fin n → ℂ → ℂ}
    (hφ : ∀ k, IsConformalDiskMap (Ω k) (φ k))
    {f : (j : Fin m) → (Fin n → ℂ) → ℂ}
    (hf : ∀ j, MemGenPolydiscHardyVec (p j) Ω M (f j)) :
    ((((m : ℝ) - 1) ^ n / Real.pi ^ n) *
        (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
          genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
      ∏ j : Fin m, genPolydiscHardyVecNorm (p j) M (f j) ^ p j) ↔
    (∃ j : Fin m, ∀ z ∈ genPolydisc Ω, f j z = 0) ∨
      ∃ (ψ : Fin n → ℂ → ℂ), (∀ k, IsConformalDiskMap (Ω k) (ψ k)) ∧
        ∃ (C' : Fin m → ℂ), (∀ j, C' j ≠ 0) ∧
          ∃ (r : Fin m → Fin n → ℂ → ℂ),
            (∀ j k, DifferentiableOn ℂ (r j k) (Ω k)) ∧
            (∀ j k, ∀ x ∈ Ω k, ‖r j k x‖ ^ p j = ‖deriv (ψ k) x‖) ∧
            ∀ j : Fin m, ∀ z ∈ genPolydisc Ω, f j z = C' j * ∏ k : Fin n, r j k (z k) := by
  have hp : ∀ j, 0 < p j := fun j ↦ (inst j).out
  constructor
  · intro heq
    rcases (genPolydisc_burbea_scalar_eq_iff hm hΩ M hφ hf).mp heq with
      hzero | ⟨ζ, hζ, C, hC_nz, hf_eq⟩
    · exact Or.inl hzero
    · refine Or.inr ?_
      let η : Fin n → ℂ := prodConformalMap (fun k ↦ (M k).invMap) ζ
      have hη : ∀ k, ‖η k‖ < 1 := fun k ↦ by
        dsimp [η]; rw [prodConformalMap_apply]
        exact mem_ball_zero_iff.mp <|
          (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_genPolydisc_iff.mp hζ k)
      let a : ∀ k, Complex.UnitDisc := fun k ↦ Complex.UnitDisc.mk (η k) (hη k)
      let T : Fin n → ℂ → ℂ := fun k w ↦
        (1 : Circle) * ((w - η k) / (1 - starRingEnd ℂ (η k) * w))
      let ψ : Fin n → ℂ → ℂ := fun k x ↦ T k ((M k).invMap x)
      have hψ : ∀ k, IsConformalDiskMap (Ω k) (ψ k) := fun k ↦ by
        obtain ⟨hinvd, hinvb⟩ := isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap
        have hTb : BijOn (T k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
          TauCeti.bijOn_ball_of_unitDiscEquiv
            (TauCeti.unitDiscStandardAutomorphismEquiv 1 (a k)) fun z ↦
              TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply 1 (a k) z
        have hTd : DifferentiableOn ℂ (T k) (ball (0 : ℂ) 1) :=
          TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula 1 (a k)
        exact isConformalDiskMap_iff.mpr ⟨hTd.comp hinvd hinvb.mapsTo, hTb.comp hinvb⟩
      let r : Fin m → Fin n → ℂ → ℂ := fun j k x ↦
        (((1 - ‖η k‖ ^ 2) ^ (1 / p j) : ℝ) : ℂ) *
          (1 - (M k).invMap x * starRingEnd ℂ (η k)) ^ (-(2 / (p j : ℂ))) *
          (M k).derivRpow (-1 / p j) ((M k).invMap x)
      have hr_diff : ∀ j k, DifferentiableOn ℂ (r j k) (Ω k) := fun j k ↦ by
        obtain ⟨hinvd, hinvb⟩ := isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap
        have hre_pos : ∀ x ∈ Ω k, 0 < (1 - (M k).invMap x * starRingEnd ℂ (η k)).re :=
          fun x hx ↦ by
            have hmul : ‖(M k).invMap x * starRingEnd ℂ (η k)‖ < 1 := by
              rw [norm_mul, Complex.norm_conj]
              nlinarith [norm_nonneg ((M k).invMap x), norm_nonneg (η k),
                mem_ball_zero_iff.mp (hinvb.mapsTo hx), hη k]
            have hre_lt : ((M k).invMap x * starRingEnd ℂ (η k)).re < 1 :=
              (Complex.re_le_norm _).trans_lt hmul
            simp only [Complex.sub_re, Complex.one_re]; linarith
        have hsub_d : DifferentiableOn ℂ (fun x ↦ 1 - (M k).invMap x * starRingEnd ℂ (η k)) (Ω k) :=
          (differentiableOn_const 1).sub (hinvd.mul (differentiableOn_const _))
        have hcpow_d : DifferentiableOn ℂ
            (fun x ↦ (1 - (M k).invMap x * starRingEnd ℂ (η k)) ^ (-(2 / (p j : ℂ)))) (Ω k) :=
          fun x hx ↦ (hsub_d x hx).cpow (differentiableWithinAt_const _)
            (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos x hx)))
        exact ((differentiableOn_const _).mul hcpow_d).mul
          (((M k).differentiableOn_derivRpow (-1 / p j)).comp hinvd hinvb.mapsTo)
      have hr_norm : ∀ j k, ∀ x ∈ Ω k, ‖r j k x‖ ^ p j = ‖deriv (ψ k) x‖ := fun j k x hx ↦ by
        obtain ⟨hinvd, hinvb⟩ := isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap
        have hw : (M k).invMap x ∈ ball (0 : ℂ) 1 := hinvb.mapsTo hx
        have hden : 1 - starRingEnd ℂ (η k) * (M k).invMap x ≠ 0 := fun h0 ↦ by
          have h1 : ‖starRingEnd ℂ (η k) * (M k).invMap x‖ = 1 := by
            rw [← sub_eq_zero.mp h0, norm_one]
          rw [norm_mul, Complex.norm_conj] at h1
          nlinarith [norm_nonneg (η k), norm_nonneg ((M k).invMap x),
            hη k, mem_ball_zero_iff.mp hw]
        have hdψ : deriv (ψ k) x =
            ((1 - starRingEnd ℂ (η k) * η k) /
              (1 - starRingEnd ℂ (η k) * (M k).invMap x) ^ 2) * deriv (M k).invMap x := by
          have hdT := (TauCeti.hasDerivAt_unitDiscMoebiusFormula (η k) ((M k).invMap x) hden)
            |>.const_mul (1 : ℂ)
          have hc : HasDerivAt (ψ k)
              (((1 : ℂ) * ((1 - starRingEnd ℂ (η k) * η k) /
                (1 - starRingEnd ℂ (η k) * (M k).invMap x) ^ 2)) * deriv (M k).invMap x) x :=
            (hdT.comp x (hinvd.differentiableAt ((hΩ k).mem_nhds hx)).hasDerivAt)
              |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [ψ, T])
          simpa only [one_mul] using hc.deriv
        have hnum : ‖1 - starRingEnd ℂ (η k) * η k‖ = 1 - ‖η k‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
            ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by nlinarith [norm_nonneg (η k), hη k])]
        have hden_symm : ‖1 - (M k).invMap x * starRingEnd ℂ (η k)‖ =
            ‖1 - starRingEnd ℂ (η k) * (M k).invMap x‖ := by rw [mul_comm]
        have hd_inv_norm : ‖deriv (M k).invMap x‖ = ‖(M k).derivExt ((M k).invMap x)‖⁻¹ := by
          have hmap_inv := (M k).isConformalDiskMap_invMap.deriv_invFunOn (hΩ k) hw
          rw [(invFunOn_warschawski_invMap_eq (M k) hw).2,
            (invFunOn_warschawski_invMap_eq (M k) hw).1,
            (M k).rightInvOn_invMap (subset_closure hx),
            ← (M k).derivExt_eq_deriv _ hw] at hmap_inv
          rw [hmap_inv, norm_inv, inv_inv]
        dsimp only [r]
        rw [norm_mul, norm_mul,
          Real.mul_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          Complex.norm_real, Real.norm_of_nonneg
            (Real.rpow_nonneg (by nlinarith [norm_nonneg (η k), hη k]) _),
          ← Real.rpow_mul (by nlinarith [norm_nonneg (η k), hη k]),
          one_div_mul_cancel (hp j).ne', Real.rpow_one,
          show -(2 / (p j : ℂ)) = ((-(2 / p j) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
          show -(2 / p j) * p j = -2 by field_simp [(hp j).ne'],
          Real.rpow_neg (norm_nonneg _), Real.rpow_two, hden_symm,
          (M k).norm_derivRpow (-1 / p j) (ball_subset_closedBall hw),
          ← Real.rpow_mul (norm_nonneg _),
          show (-1 / p j) * p j = -1 by field_simp [(hp j).ne'],
          Real.rpow_neg_one, hdψ, norm_mul, norm_div, hnum, norm_pow, hd_inv_norm, div_eq_mul_inv]
      let κ : Fin m → ℂ := fun j ↦
        ∏ k : Fin n, (((1 - ‖η k‖ ^ 2) ^ (1 / p j) : ℝ) : ℂ)
      have hκ_nz : ∀ j, κ j ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg (η k), hη k]) _).ne'
      let dζ : Fin m → ℂ := fun j ↦
        ∏ k : Fin n, starRingEnd ℂ ((M k).derivRpow (-1 / p j) (η k))
      have hdζ_nz : ∀ j, dζ j ≠ 0 := fun j ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          conj_ne_zero_gp ((M k).derivRpow_ne_zero _ _)
      refine ⟨ψ, hψ, fun j ↦ C j * dζ j / κ j,
        fun j ↦ div_ne_zero (mul_ne_zero (hC_nz j) (hdζ_nz j)) (hκ_nz j),
        r, hr_diff, hr_norm, fun j z hz ↦ ?_⟩
      have hmz : ∀ x, prodConformalMap (fun k ↦ (M k).invMap) z x = (M x).invMap (z x) :=
        fun x ↦ prodConformalMap_apply (fun i ↦ (M i).invMap) z x
      have hmζ : ∀ x, (M x).invMap (ζ x) = η x := fun x ↦
        (prodConformalMap_apply (fun i ↦ (M i).invMap) ζ x).symm
      rw [hf_eq j z hz, warschawskiSzegoKernelPower, polydiscSzegoPower_def]
      dsimp only [r]
      simp_rw [hmz, hmζ]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      change C j * ((∏ k, (1 - (M k).invMap (z k) * starRingEnd ℂ (η k)) ^ (-(2 / (p j : ℂ)))) *
          ((∏ k, (M k).derivRpow (-1 / p j) ((M k).invMap (z k))) * dζ j)) =
        (C j * dζ j / κ j) *
          ((κ j * ∏ k, (1 - (M k).invMap (z k) * starRingEnd ℂ (η k)) ^ (-(2 / (p j : ℂ)))) *
            ∏ k, (M k).derivRpow (-1 / p j) ((M k).invMap (z k)))
      symm
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hκ_nz j)]
      ring
  · rintro (hzero | ⟨ψ, hψ, C', hC'_nz, r, hr_diff, hr_norm, hf_eq⟩)
    · exact (genPolydisc_burbea_scalar_eq_iff hm hΩ M hφ hf).mpr (Or.inl hzero)
    · -- Compute both sides directly via conformal invariance (`ψ` on LHS, Möbius isometry on RHS):
      have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := fun _ ↦ by
        linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
      let _ : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) :=
        isProbabilityMeasure_polydiscBergmanMeasure hq
      -- 1. LHS equals `∏ j, ‖C' j‖ ^ p j`:
      have hlhs_val : (((m : ℝ) - 1) ^ n / Real.pi ^ n) *
          (∫ z in genPolydisc Ω, (∏ j : Fin m, ‖f j z‖ ^ p j) *
            genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))) =
          ∏ j : Fin m, ‖C' j‖ ^ p j := by
        have hG_int_on := (genPolydisc_burbea_vec_le hm hp hΩ M hφ hf).1
        let G_int : (Fin n → ℂ) → ℝ := fun z ↦
          (((m : ℝ) - 1) ^ n / Real.pi ^ n) * (∏ j : Fin m, ‖f j z‖ ^ p j) *
            genPolydiscPoincareMetric φ z ^ (2 - (m : ℝ))
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hG_nn : ∀ z ∈ genPolydisc Ω, 0 ≤ G_int z := fun z hz ↦
          mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hm2]) n)
            (pow_nonneg Real.pi_pos.le n))
            (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)))
            (Real.rpow_nonneg (genPolydiscPoincareMetric_pos hΩ hφ hz).le _)
        let H : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦
          ENNReal.ofReal ((genPolydisc Ω).indicator (fun x ↦ ∏ j : Fin m, ‖f j x‖ ^ p j) z)
        have hH_meas : Measurable H := ENNReal.measurable_ofReal.comp <|
          measurable_indicator_of_continuousOn (isOpen_genPolydisc hΩ)
            (continuousOn_finset_prod Finset.univ fun j _ ↦
              ((hf j).1.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr (hp j).le)
        have hpull := lintegral_genPolydisc_poincare_pullback n hm hΩ hψ hH_meas
        let ψinv : Fin n → ℂ → ℂ := fun k ↦ Function.invFunOn (ψ k) (Ω k)
        have hlhs_l : (∫⁻ z in genPolydisc Ω, ENNReal.ofReal (G_int z)) =
            ∫⁻ z in genPolydisc Ω,
              ENNReal.ofReal ((((m : ℝ) - 1) ^ n / Real.pi ^ n) *
                genPolydiscPoincareMetric ψ z ^ (2 - (m : ℝ))) * H z :=
          setLIntegral_congr_fun (isOpen_genPolydisc hΩ).measurableSet fun z hz ↦ by
            dsimp only [G_int, H]
            rw [indicator_of_mem hz, genPolydiscPoincareMetric_congr hΩ hφ hψ hz,
              ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hm2]) n)
                (pow_nonneg Real.pi_pos.le n))
                (Real.rpow_nonneg (genPolydiscPoincareMetric_pos hΩ hψ hz).le _))]
            congr 1; ring
        have hrhs_l : (∫⁻ w, ENNReal.ofReal (∏ k : Fin n, ‖deriv (ψinv k) (w k)‖ ^ m) *
              H (prodConformalMap ψinv w) ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
            ENNReal.ofReal (∏ j : Fin m, ‖C' j‖ ^ p j) := by
          have hcongr : ∀ᵐ w ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2),
              ENNReal.ofReal (∏ k : Fin n, ‖deriv (ψinv k) (w k)‖ ^ m) *
                H (prodConformalMap ψinv w) =
              ENNReal.ofReal (∏ j : Fin m, ‖C' j‖ ^ p j) :=
            (ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun w hw ↦ by
              dsimp only [H]
              have hwk : ∀ k : Fin n, w k ∈ ball (0 : ℂ) 1 := fun k ↦
                mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)
              have hz_in : prodConformalMap ψinv w ∈ genPolydisc Ω :=
                mem_genPolydisc_iff.mpr fun k ↦ by
                  rw [prodConformalMap_apply]; exact (hψ k).bijOn_invFunOn.mapsTo (hwk k)
              rw [indicator_of_mem hz_in,
                ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) m)]
              congr 1
              have hf_prod : (∏ j : Fin m, ‖f j (prodConformalMap ψinv w)‖ ^ p j) =
                  (∏ j : Fin m, ‖C' j‖ ^ p j) *
                    ∏ k : Fin n, ‖deriv (ψ k) (ψinv k (w k))‖ ^ m := by
                have h1 : (∏ j : Fin m, ‖f j (prodConformalMap ψinv w)‖ ^ p j) =
                    ∏ j : Fin m, (‖C' j‖ ^ p j *
                      ∏ k : Fin n, ‖deriv (ψ k) (ψinv k (w k))‖) :=
                  Finset.prod_congr rfl fun j _ ↦ by
                    rw [hf_eq j _ hz_in, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
                      norm_prod, real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
                    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
                    rw [prodConformalMap_apply]
                    exact hr_norm j k _ ((hψ k).bijOn_invFunOn.mapsTo (hwk k))
                rw [h1, Finset.prod_mul_distrib]
                congr 1
                rw [Finset.prod_const, Finset.card_fin, Finset.prod_pow]
              have hd_cancel : (∏ k : Fin n, ‖deriv (ψinv k) (w k)‖ ^ m) *
                  (∏ k : Fin n, ‖deriv (ψ k) (ψinv k (w k))‖ ^ m) = 1 := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_eq_one fun k _ ↦ ?_
                rw [(hψ k).deriv_invFunOn (hΩ k) (hwk k), norm_inv, ← mul_pow,
                  inv_mul_cancel₀ (norm_ne_zero_iff.mpr
                    ((hψ k).deriv_ne_zero (hΩ k) ((hψ k).bijOn_invFunOn.mapsTo (hwk k)))),
                  one_pow]
              rw [hf_prod, ← mul_assoc,
                mul_comm (∏ k : Fin n, ‖deriv (ψinv k) (w k)‖ ^ m) (∏ j : Fin m, ‖C' j‖ ^ p j),
                mul_assoc, hd_cancel, mul_one]
          rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
        have h1 := congrArg ENNReal.toReal (hlhs_l.trans (hpull.trans hrhs_l))
        rw [← ofReal_integral_eq_lintegral_ofReal hG_int_on
            (ae_restrict_of_forall_mem (isOpen_genPolydisc hΩ).measurableSet hG_nn),
          ENNReal.toReal_ofReal (setIntegral_nonneg (isOpen_genPolydisc hΩ).measurableSet hG_nn),
          ENNReal.toReal_ofReal
            (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j))] at h1
        rw [← integral_const_mul]
        exact (setIntegral_congr_fun (isOpen_genPolydisc hΩ).measurableSet fun z _ ↦ by
          dsimp [G_int]; ring).trans h1
      -- 2. RHS norm power `genPolydiscHardyVecNorm (p j) M (f j) ^ p j` equals `‖C' j‖ ^ p j`:
      have hrhs_val : ∀ j : Fin m,
          genPolydiscHardyVecNorm (p j) M (f j) ^ p j = ‖C' j‖ ^ p j := fun j ↦ by
        -- Each 1D factor `s k w := r j k ((M k).map w) * (M k).derivRpow (1 / p j) w` has
        -- `PolydiscHardy (p j) 1` norm `1` by `norm_polydiscHardy_comp_moebius_eq`:
        let s : Fin n → ℂ → ℂ := fun k w ↦
          r j k ((M k).map w) * (M k).derivRpow (1 / p j) w
        have h1d_unit : ∀ k : Fin n,
            ∃ g1 : PolydiscHardy (p j) 1, ‖g1‖ = 1 ∧
              ∀ w ∈ ball (0 : ℂ) 1, g1 (fun _ ↦ w) = s k w := fun k ↦ by
          obtain ⟨hψkd, hψkb⟩ := isConformalDiskMap_iff.mp (hψ k)
          let ψinv_k := Function.invFunOn (ψ k) (Ω k)
          have hψinv_d := (hψ k).differentiableOn_invFunOn (hΩ k)
          have hψinv_b := (hψ k).bijOn_invFunOn
          obtain ⟨u₀, a₀, -, hTeq⟩ :=
            TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
              (hψkd.comp (M k).differentiableOn_map (M k).bijOn_ball.mapsTo)
              ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).1.comp hψinv_d
                hψinv_b.mapsTo)
              (hψkb.mapsTo.comp (M k).bijOn_ball.mapsTo)
              ((isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo.comp
                hψinv_b.mapsTo)
              (fun w hw ↦ by
                simp only [Function.comp_apply]
                rw [hψkb.injOn.leftInvOn_invFunOn ((M k).bijOn_ball.mapsTo hw),
                  (M k).leftInvOn_invMap (ball_subset_closedBall hw)])
              (fun w hw ↦ by
                simp only [Function.comp_apply]
                rw [(M k).rightInvOn_invMap (subset_closure (hψinv_b.mapsTo hw)),
                  hψkb.surjOn.rightInvOn_invFunOn hw])
          let u_k : ℂ := u₀; let a_k : ℂ := a₀
          have hu_k : ‖u_k‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
          have ha_k : ‖a_k‖ < 1 := a₀.norm_lt_one
          have hT_eq : ∀ w ∈ ball (0 : ℂ) 1,
              ψ k ((M k).map w) = u_k * ((w - a_k) / (1 - starRingEnd ℂ a_k * w)) :=
            fun w hw ↦ by
              have h := hTeq (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
              rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h
              simpa only [Function.comp_apply, Complex.UnitDisc.coe_mk] using h
          have hsd : DifferentiableOn ℂ (s k) (ball (0 : ℂ) 1) :=
            ((hr_diff j k).comp (M k).differentiableOn_map (M k).bijOn_ball.mapsTo).mul
              ((M k).differentiableOn_derivRpow (1 / p j))
          have hsn : ∀ w ∈ ball (0 : ℂ) 1, ‖s k w‖ ^ p j =
              ‖deriv (fun ζ ↦ u_k * ((ζ - a_k) / (1 - starRingEnd ℂ a_k * ζ))) w‖ :=
            fun w hw ↦ by
              have hd_comp : deriv (fun ζ ↦ u_k * ((ζ - a_k) / (1 - starRingEnd ℂ a_k * ζ))) w =
                  deriv (ψ k) ((M k).map w) * deriv (M k).map w := by
                have hc := ((hψkd.differentiableAt
                  ((hΩ k).mem_nhds ((M k).bijOn_ball.mapsTo hw))).hasDerivAt.comp w
                    ((M k).differentiableOn_map.differentiableAt
                      (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_of_eventuallyEq
                  (by filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ; exact (hT_eq ζ hζ).symm)
                exact hc.deriv
              dsimp only [s]
              rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
                hr_norm j k _ ((M k).bijOn_ball.mapsTo hw),
                (M k).norm_derivRpow_rpow (hp j) (ball_subset_closedBall hw),
                (M k).derivExt_eq_deriv w hw, hd_comp, norm_mul]
          obtain ⟨hd1, hb1, hnorm1⟩ := norm_polydiscHardy_comp_moebius_eq
            (PolydiscHardy.monomial (p j) 1 0) hu_k ha_k hsd hsn
          refine ⟨PolydiscHardy.mkOfDifferentiableOn _ hd1 hb1,
            hnorm1.trans (PolydiscHardy.norm_monomial (p j) 1 0), fun w hw ↦ ?_⟩
          have hw_poly : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
            mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
          have hTw_poly : (fun _ : Fin 1 ↦
              u_k * ((w - a_k) / (1 - starRingEnd ℂ a_k * w))) ∈ unitPolydisc 1 := by
            rw [← hT_eq w hw]
            exact mem_unitPolydisc_iff.mpr fun _ ↦
              mem_ball_zero_iff.mp (hψkb.mapsTo ((M k).bijOn_ball.mapsTo hw))
          rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd1 hb1 hw_poly,
            PolydiscHardy.monomial_apply_of_mem 0 hTw_poly]
          simp
        choose g1 hg1_norm hg1_val using h1d_unit
        obtain ⟨_, B, hB⟩ := (hf j).2
        have hb_j : SatisfiesPolydiscHardyBound (p j) n
            (warschawskiVecPullback (p j) M (f j)) := by
          rw [satisfiesPolydiscHardyBound_iff]
          exact ⟨B, fun r hr ↦ by
            rw [polydiscRadialMean_def, ← polydiscVecRadialMean_def]; exact hB r hr⟩
        let gj : PolydiscHardy (p j) n :=
          PolydiscHardy.mkOfDifferentiableOn _ (hf j).2.1 hb_j
        have hgj_norm : genPolydiscHardyVecNorm (p j) M (f j) ^ p j = ‖gj‖ ^ p j := by
          have _ : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
            ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
          have hbdd : BddAbove (range fun t : {t : Fin n → ℝ // ∀ i, t i ∈ Ico (0 : ℝ) 1} ↦
              polydiscVecRadialMean (p j) (warschawskiVecPullback (p j) M (f j)) t.1) := by
            refine ⟨B, ?_⟩; rintro _ ⟨t, rfl⟩; exact hB t.1 t.2
          have hsup_nn : 0 ≤ ⨆ t : {t : Fin n → ℝ // ∀ i, t i ∈ Ico (0 : ℝ) 1},
              polydiscVecRadialMean (p j) (warschawskiVecPullback (p j) M (f j)) t.1 :=
            (polydiscVecRadialMean_nonneg (p j) _ 0).trans
              (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
          rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
            one_div_mul_cancel (hp j).ne', Real.rpow_one, PolydiscHardy.norm_rpow_eq_iSup gj]
          refine iSup_congr fun t ↦ ?_
          rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
          exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
            dsimp only [gj]; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 hb_j
              (polydiscRadialPoint_mem_unitPolydisc t.2 θ)])
        rw [hgj_norm]
        -- Compute `polydiscRadialMean (p j) gj (fun _ ↦ ρ)` as `ρ → 1⁻`:
        have hdiag_eq : ∀ ρ ∈ Ico (0 : ℝ) 1,
            polydiscRadialMean (p j) gj (fun _ ↦ ρ) =
              ‖C' j‖ ^ p j *
                ∏ k : Fin n, polydiscRadialMean (p j) (g1 k) (fun _ ↦ ρ) := fun ρ hρ ↦ by
          rw [polydiscRadialMean_def]
          have hcongr_θ : ∀ θ : Fin n → AddCircle (1 : ℝ),
              ‖gj (polydiscRadialPoint (fun _ ↦ ρ) θ)‖ ^ p j =
                ‖C' j‖ ^ p j *
                  ∏ k : Fin n, ‖g1 k (fun _ ↦ (ρ : ℂ) * circleChar (θ k))‖ ^ p j := fun θ ↦ by
            have hm_ρ := polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hρ) θ
            have hz_ρ : prodConformalMap (fun k ↦ (M k).map)
                (polydiscRadialPoint (fun _ ↦ ρ) θ) ∈ genPolydisc Ω :=
              mem_genPolydisc_iff.mpr fun k ↦ by
                rw [prodConformalMap_apply]
                exact (M k).bijOn_ball.mapsTo
                  (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hm_ρ k))
            dsimp only [gj]
            rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem (hf j).2.1 hb_j hm_ρ,
              warschawskiVecPullback_apply, smul_eq_mul, hf_eq j _ hz_ρ, ← mul_assoc,
              mul_comm (∏ k : Fin n, (M k).derivRpow (1 / p j) _) (C' j), mul_assoc,
              ← Finset.prod_mul_distrib, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
              norm_prod, real_finset_prod_rpow _ _ _ fun _ _ ↦ norm_nonneg _]
            congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
            have hwk_in : (ρ : ℂ) * circleChar (θ k) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1,
                norm_circleChar, mul_one]; exact hρ.2
            rw [hg1_val k _ hwk_in]; dsimp only [s]
            rw [mul_comm (r j k _), prodConformalMap_apply, polydiscRadialPoint_apply,
              PolydiscHardyCore.circleChar_def]
          simp_rw [hcongr_θ, integral_const_mul]
          congr 1
          have hc_1d : ∀ k : Fin n, Continuous (fun θ₀ : AddCircle (1 : ℝ) ↦
              ‖g1 k (fun _ ↦ (ρ : ℂ) * circleChar θ₀)‖ ^ p j) := fun k ↦
            (((g1 k).continuousOn.comp_continuous
              (continuous_pi fun _ ↦ continuous_const.mul continuous_circleChar) fun θ₀ ↦
                mem_unitPolydisc_iff.mpr fun _ ↦ by
                  simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1,
                    norm_circleChar, mul_one]
                  exact hρ.2).norm).rpow_const
              fun _ ↦ Or.inr (hp j).le
          rw [integral_polydiscTorusMeasure_prod_gp _ hc_1d]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
          refine integral_congr_ae (Eventually.of_forall fun θ₀ ↦ ?_)
          have harg : (fun _ : Fin 1 ↦ (ρ : ℂ) * circleChar θ₀) =
              polydiscRadialPoint (fun _ ↦ ρ) (fun _ ↦ θ₀) := by
            ext i; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
          dsimp only; rw [harg]
        have hlim_lhs := PolydiscHardy.tendsto_polydiscRadialMean_diag gj
        have hlim_rhs : Tendsto (fun ρ : ℝ ↦ ‖C' j‖ ^ p j *
            ∏ k : Fin n, polydiscRadialMean (p j) (g1 k) (fun _ ↦ ρ))
            (𝓝[<] (1 : ℝ)) (𝓝 (‖C' j‖ ^ p j)) := by
          have hprod1 : Tendsto (fun ρ : ℝ ↦
              ∏ k : Fin n, polydiscRadialMean (p j) (g1 k) (fun _ ↦ ρ))
              (𝓝[<] (1 : ℝ)) (𝓝 (∏ _ : Fin n, (1 : ℝ))) :=
            tendsto_finset_prod_gp Finset.univ fun k _ ↦ by
              have h := PolydiscHardy.tendsto_polydiscRadialMean_diag (g1 k)
              rwa [hg1_norm k, Real.one_rpow] at h
          simpa using hprod1.const_mul (‖C' j‖ ^ p j)
        exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' <| by
          filter_upwards [Ico_mem_nhdsLT zero_lt_one] with ρ hρ; exact (hdiag_eq ρ hρ).symm)
      rw [hlhs_val, Finset.prod_congr rfl fun j _ ↦ hrhs_val j]

/-- **Mateljević–Pavlović Isoperimetric Inequality (`n = 1, m = 2`, Eq. (1.4),
`main.tex:453-457, 842-844`)**: on any $C^{1,\alpha}$ Jordan domain $D \subset \mathbb{C}$,
$$\frac{1}{\pi} \int_D |f_1(z)|^{p_1} |f_2(z)|^{p_2} \, dx\,dy
  \le \left(\frac{1}{2\pi} \int_{\partial D} |f_1^*|^{p_1} \, |dz|\right)
      \left(\frac{1}{2\pi} \int_{\partial D} |f_2^*|^{p_2} \, |dz|\right).$$ -/
theorem mateljevic_pavlovic_le {p₁ p₂ α : ℝ} [Fact (0 < p₁)] [Fact (0 < p₂)]
    (_hα0 : 0 < α) (_hα1 : α < 1) {D : Set ℂ} (hD_open : IsOpen D)
    (M : WarschawskiRiemannMap D) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : MemDomainSmirnov p₁ D f₁) (hf₂ : MemDomainSmirnov p₂ D f₂) :
    (1 / Real.pi) * (∫ z in D, ‖f₁ z‖ ^ p₁ * ‖f₂ z‖ ^ p₂) ≤
      (∫ z, ‖warschawskiBoundaryValue M f₁ z‖ ^ p₁ ∂warschawskiBoundaryMeasure M) *
        (∫ z, ‖warschawskiBoundaryValue M f₂ z‖ ^ p₂ ∂warschawskiBoundaryMeasure M) := by
  have hp₁ : 0 < p₁ := Fact.out
  have hp₂ : 0 < p₂ := Fact.out
  let p : Fin 2 → ℝ := ![p₁, p₂]
  have hp : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> dsimp [p] <;> assumption
  let Ω : Fin 1 → Set ℂ := fun _ ↦ D
  let M1 : ∀ k : Fin 1, WarschawskiRiemannMap (Ω k) := fun _ ↦ M
  let F : Fin 2 → (Fin 1 → ℂ) → ℂ := ![fun z ↦ f₁ (z 0), fun z ↦ f₂ (z 0)]
  have hF_mem : ∀ j : Fin 2, MemGenPolydiscHardyVec (p j) Ω M1 (F j) := fun j ↦ by
    fin_cases j
    · obtain ⟨hf₁d, _⟩ := memDomainSmirnov_iff.mp hf₁
      have hsn₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₁) w‖ ^ p₁ = ‖deriv M.map w‖ :=
        fun w hw ↦ by
          rw [M.norm_derivRpow_rpow hp₁ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
      have hb₁ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₁ hD_open hf₁d
        M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₁)) hsn₁).mp hf₁
      rw [satisfiesPolydiscHardyBound_iff] at hb₁
      obtain ⟨B₁, hB₁⟩ := hb₁
      have hd₁ : DifferentiableOn ℂ (warschawskiVecPullback p₁ M1 (F 0)) (unitPolydisc 1) := by
        rw [funext (warschawskiVecPullback_apply p₁ M1 (F 0))]
        exact (differentiableOn_finset_prod fun k _ ↦
          (M.differentiableOn_derivRpow (1 / p₁)).comp (differentiable_apply k).differentiableOn
            fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
          ((hf₁d.comp (differentiable_apply 0).differentiableOn
            fun z hz ↦ mem_genPolydisc_iff.mp hz 0).comp
            (genPolydisc_ball_zero_one 1 ▸
              differentiableOn_prodConformalMap fun _ ↦ M.differentiableOn_map)
            (genPolydisc_ball_zero_one 1 ▸
              (bijOn_prodConformalMap fun _ ↦ M.bijOn_ball).mapsTo))
      refine ⟨hf₁d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_genPolydisc_iff.mp hz 0, hd₁, B₁, fun r hr ↦ ?_⟩
      refine (le_of_eq ?_).trans (hB₁ r hr)
      rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖warschawskiVecPullback p₁ (fun _ ↦ M) (fun z ↦ f₁ (z 0))
          (polydiscRadialPoint r θ)‖ ^ p₁ =
        ‖f₁ (M.map (polydiscRadialPoint r θ 0)) *
          M.derivRpow (1 / p₁) (polydiscRadialPoint r θ 0)‖ ^ p₁
      rw [warschawskiVecPullback_apply, Fin.prod_univ_one, prodConformalMap_apply,
        smul_eq_mul, mul_comm]
    · obtain ⟨hf₂d, _⟩ := memDomainSmirnov_iff.mp hf₂
      have hsn₂ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₂) w‖ ^ p₂ = ‖deriv M.map w‖ :=
        fun w hw ↦ by
          rw [M.norm_derivRpow_rpow hp₂ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
      have hb₂ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₂ hD_open hf₂d
        M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₂)) hsn₂).mp hf₂
      rw [satisfiesPolydiscHardyBound_iff] at hb₂
      obtain ⟨B₂, hB₂⟩ := hb₂
      have hd₂ : DifferentiableOn ℂ (warschawskiVecPullback p₂ M1 (F 1)) (unitPolydisc 1) := by
        rw [funext (warschawskiVecPullback_apply p₂ M1 (F 1))]
        exact (differentiableOn_finset_prod fun k _ ↦
          (M.differentiableOn_derivRpow (1 / p₂)).comp (differentiable_apply k).differentiableOn
            fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
          ((hf₂d.comp (differentiable_apply 0).differentiableOn
            fun z hz ↦ mem_genPolydisc_iff.mp hz 0).comp
            (genPolydisc_ball_zero_one 1 ▸
              differentiableOn_prodConformalMap fun _ ↦ M.differentiableOn_map)
            (genPolydisc_ball_zero_one 1 ▸
              (bijOn_prodConformalMap fun _ ↦ M.bijOn_ball).mapsTo))
      refine ⟨hf₂d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_genPolydisc_iff.mp hz 0, hd₂, B₂, fun r hr ↦ ?_⟩
      refine (le_of_eq ?_).trans (hB₂ r hr)
      rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖warschawskiVecPullback p₂ (fun _ ↦ M) (fun z ↦ f₂ (z 0))
          (polydiscRadialPoint r θ)‖ ^ p₂ =
        ‖f₂ (M.map (polydiscRadialPoint r θ 0)) *
          M.derivRpow (1 / p₂) (polydiscRadialPoint r θ 0)‖ ^ p₂
      rw [warschawskiVecPullback_apply, Fin.prod_univ_one, prodConformalMap_apply,
        smul_eq_mul, mul_comm]
  have hmain := (genPolydisc_burbea_vec_le (n := 1) (m := 2) le_rfl hp (fun _ ↦ hD_open) M1
    (fun _ ↦ M.isConformalDiskMap_invMap) hF_mem).2
  -- Identify the 1D volume integral via `MeasurableEquiv.funUnique (Fin 1) ℂ`:
  have hmpV : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
      (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    MeasureTheory.measurePreserving_funUnique (volume : Measure ℂ) (Fin 1)
  have hlhs_eq : (((2 : ℝ) - 1) ^ 1 / Real.pi ^ 1) *
      (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
        genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
      (1 / Real.pi) * (∫ z in D, ‖f₁ z‖ ^ p₁ * ‖f₂ z‖ ^ p₂) := by
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' D = genPolydisc Ω := by
      ext z; simp [genPolydisc_def, Ω, MeasurableEquiv.funUnique]
    have hint_eq : (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
          genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
        ∫ w in D, ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂ := by
      have hcongr1 : (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
            genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
          ∫ z in genPolydisc Ω,
            (fun w : ℂ ↦ ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂) (MeasurableEquiv.funUnique (Fin 1) ℂ z) :=
        setIntegral_congr_fun (isOpen_genPolydisc fun _ ↦ hD_open).measurableSet fun z _ ↦ by
          rw [Fin.prod_univ_two, sub_self, Real.rpow_zero, mul_one]
          simp only [p, F, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [hcongr1, ← hpre]
      exact hmpV.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
        (fun w : ℂ ↦ ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂) D
    rw [hint_eq]; ring
  -- Identify the RHS boundary integrals:
  have hrhs0 : genPolydiscHardyVecNorm p₁ M1 (F 0) ^ p₁ =
      ∫ z, ‖warschawskiBoundaryValue M f₁ z‖ ^ p₁ ∂warschawskiBoundaryMeasure M := by
    rw [integral_warschawskiBoundaryMeasure_norm_rpow_eq hD_open M hf₁]
    obtain ⟨hf₁d, _⟩ := memDomainSmirnov_iff.mp hf₁
    have hsn₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₁) w‖ ^ p₁ = ‖deriv M.map w‖ :=
      fun w hw ↦ by
        rw [M.norm_derivRpow_rpow hp₁ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
    have hb₁ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₁ hD_open hf₁d
      M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₁)) hsn₁).mp hf₁
    have hd₁ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f₁ (M.map (z 0)) *
        M.derivRpow (1 / p₁) (z 0)) (unitPolydisc 1) :=
      (hf₁d.comp (M.differentiableOn_map.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        fun z hz ↦ M.bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
        ((M.differentiableOn_derivRpow (1 / p₁)).comp (differentiable_apply 0).differentiableOn
          fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    rw [domainSmirnovNorm_eq_polydiscHardy_norm hD_open hf₁d M.differentiableOn_map M.bijOn_ball
      (M.differentiableOn_derivRpow (1 / p₁)) hsn₁ hd₁ hb₁,
      PolydiscHardy.norm_rpow_eq_iSup]
    have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    obtain ⟨_, B, hB⟩ := (hF_mem 0).2
    have hbdd : BddAbove (range fun s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
        polydiscVecRadialMean p₁ (warschawskiVecPullback p₁ M1 (F 0)) s.1) := by
      refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact hB s.1 s.2
    have hsup_nn : 0 ≤ ⨆ s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p₁ (warschawskiVecPullback p₁ M1 (F 0)) s.1 :=
      (polydiscVecRadialMean_nonneg p₁ _ 0).trans
        (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
    rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
      one_div_mul_cancel hp₁.ne', Real.rpow_one]
    refine iSup_congr fun r ↦ ?_
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, M1]
    simp only [Matrix.cons_val_zero]
    rw [warschawskiVecPullback_apply,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd₁ hb₁
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ),
      Fin.prod_univ_one, prodConformalMap_apply, smul_eq_mul, mul_comm]
  have hrhs1 : genPolydiscHardyVecNorm p₂ M1 (F 1) ^ p₂ =
      ∫ z, ‖warschawskiBoundaryValue M f₂ z‖ ^ p₂ ∂warschawskiBoundaryMeasure M := by
    rw [integral_warschawskiBoundaryMeasure_norm_rpow_eq hD_open M hf₂]
    obtain ⟨hf₂d, _⟩ := memDomainSmirnov_iff.mp hf₂
    have hsn₂ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₂) w‖ ^ p₂ = ‖deriv M.map w‖ :=
      fun w hw ↦ by
        rw [M.norm_derivRpow_rpow hp₂ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
    have hb₂ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₂ hD_open hf₂d
      M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₂)) hsn₂).mp hf₂
    have hd₂ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f₂ (M.map (z 0)) *
        M.derivRpow (1 / p₂) (z 0)) (unitPolydisc 1) :=
      (hf₂d.comp (M.differentiableOn_map.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        fun z hz ↦ M.bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
        ((M.differentiableOn_derivRpow (1 / p₂)).comp (differentiable_apply 0).differentiableOn
          fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    rw [domainSmirnovNorm_eq_polydiscHardy_norm hD_open hf₂d M.differentiableOn_map M.bijOn_ball
      (M.differentiableOn_derivRpow (1 / p₂)) hsn₂ hd₂ hb₂,
      PolydiscHardy.norm_rpow_eq_iSup]
    have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    obtain ⟨_, B, hB⟩ := (hF_mem 1).2
    have hbdd : BddAbove (range fun s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
        polydiscVecRadialMean p₂ (warschawskiVecPullback p₂ M1 (F 1)) s.1) := by
      refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact hB s.1 s.2
    have hsup_nn : 0 ≤ ⨆ s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p₂ (warschawskiVecPullback p₂ M1 (F 1)) s.1 :=
      (polydiscVecRadialMean_nonneg p₂ _ 0).trans
        (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
    rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
      one_div_mul_cancel hp₂.ne', Real.rpow_one]
    refine iSup_congr fun r ↦ ?_
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, M1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [warschawskiVecPullback_apply,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd₂ hb₂
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ),
      Fin.prod_univ_one, prodConformalMap_apply, smul_eq_mul, mul_comm]
  push_cast at hmain
  change (((2 : ℝ) - 1) ^ 1 / Real.pi ^ 1) *
    (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
      genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) ≤ _ at hmain
  rw [hlhs_eq, Fin.prod_univ_two] at hmain
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  rwa [hrhs0, hrhs1] at hmain

/-- **Mateljević–Pavlović Complete Equality Characterization (Eq. (1.4),
`main.tex:458-460, 842-844`)**: equality holds in `mateljevic_pavlovic_le` if and only if either
$f_1 \equiv 0$ on $D$, $f_2 \equiv 0$ on $D$, or there exist a conformal mapping
$\psi : D \to \mathbf{U}$ (`IsConformalDiskMap D ψ`), nonzero constants $C_1, C_2 \ne 0$, and
holomorphic $(1 / p_j)$-powers $r_j$ of $\psi'$ on $D$ such that $f_j = C_j r_j$ on $D$. -/
theorem mateljevic_pavlovic_eq_iff {p₁ p₂ α : ℝ} [Fact (0 < p₁)] [Fact (0 < p₂)]
    (_hα0 : 0 < α) (_hα1 : α < 1) {D : Set ℂ} (hD_open : IsOpen D)
    (M : WarschawskiRiemannMap D) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : MemDomainSmirnov p₁ D f₁) (hf₂ : MemDomainSmirnov p₂ D f₂) :
    ((1 / Real.pi) * (∫ z in D, ‖f₁ z‖ ^ p₁ * ‖f₂ z‖ ^ p₂) =
      (∫ z, ‖warschawskiBoundaryValue M f₁ z‖ ^ p₁ ∂warschawskiBoundaryMeasure M) *
        (∫ z, ‖warschawskiBoundaryValue M f₂ z‖ ^ p₂ ∂warschawskiBoundaryMeasure M)) ↔
    (∀ z ∈ D, f₁ z = 0) ∨ (∀ z ∈ D, f₂ z = 0) ∨
      ∃ (ψ : ℂ → ℂ), IsConformalDiskMap D ψ ∧
        ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
          ∃ r₁ r₂ : ℂ → ℂ, DifferentiableOn ℂ r₁ D ∧ DifferentiableOn ℂ r₂ D ∧
            (∀ x ∈ D, ‖r₁ x‖ ^ p₁ = ‖deriv ψ x‖) ∧
            (∀ x ∈ D, ‖r₂ x‖ ^ p₂ = ‖deriv ψ x‖) ∧
            (∀ z ∈ D, f₁ z = C₁ * r₁ z) ∧ (∀ z ∈ D, f₂ z = C₂ * r₂ z) := by
  have hp₁ : 0 < p₁ := Fact.out
  have hp₂ : 0 < p₂ := Fact.out
  let p : Fin 2 → ℝ := ![p₁, p₂]
  have : ∀ j : Fin 2, Fact (0 < p j) := fun j ↦ by fin_cases j <;> dsimp [p] <;> infer_instance
  let Ω : Fin 1 → Set ℂ := fun _ ↦ D
  let M1 : ∀ k : Fin 1, WarschawskiRiemannMap (Ω k) := fun _ ↦ M
  let F : Fin 2 → (Fin 1 → ℂ) → ℂ := ![fun z ↦ f₁ (z 0), fun z ↦ f₂ (z 0)]
  have hF_mem : ∀ j : Fin 2, MemGenPolydiscHardyVec (p j) Ω M1 (F j) := fun j ↦ by
    fin_cases j
    · obtain ⟨hf₁d, _⟩ := memDomainSmirnov_iff.mp hf₁
      have hsn₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₁) w‖ ^ p₁ = ‖deriv M.map w‖ :=
        fun w hw ↦ by
          rw [M.norm_derivRpow_rpow hp₁ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
      have hb₁ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₁ hD_open hf₁d
        M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₁)) hsn₁).mp hf₁
      rw [satisfiesPolydiscHardyBound_iff] at hb₁
      obtain ⟨B₁, hB₁⟩ := hb₁
      have hd₁ : DifferentiableOn ℂ (warschawskiVecPullback p₁ M1 (F 0)) (unitPolydisc 1) := by
        rw [funext (warschawskiVecPullback_apply p₁ M1 (F 0))]
        exact (differentiableOn_finset_prod fun k _ ↦
          (M.differentiableOn_derivRpow (1 / p₁)).comp (differentiable_apply k).differentiableOn
            fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
          ((hf₁d.comp (differentiable_apply 0).differentiableOn
            fun z hz ↦ mem_genPolydisc_iff.mp hz 0).comp
            (genPolydisc_ball_zero_one 1 ▸
              differentiableOn_prodConformalMap fun _ ↦ M.differentiableOn_map)
            (genPolydisc_ball_zero_one 1 ▸
              (bijOn_prodConformalMap fun _ ↦ M.bijOn_ball).mapsTo))
      refine ⟨hf₁d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_genPolydisc_iff.mp hz 0, hd₁, B₁, fun r hr ↦ ?_⟩
      refine (le_of_eq ?_).trans (hB₁ r hr)
      rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖warschawskiVecPullback p₁ (fun _ ↦ M) (fun z ↦ f₁ (z 0))
          (polydiscRadialPoint r θ)‖ ^ p₁ =
        ‖f₁ (M.map (polydiscRadialPoint r θ 0)) *
          M.derivRpow (1 / p₁) (polydiscRadialPoint r θ 0)‖ ^ p₁
      rw [warschawskiVecPullback_apply, Fin.prod_univ_one, prodConformalMap_apply,
        smul_eq_mul, mul_comm]
    · obtain ⟨hf₂d, _⟩ := memDomainSmirnov_iff.mp hf₂
      have hsn₂ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₂) w‖ ^ p₂ = ‖deriv M.map w‖ :=
        fun w hw ↦ by
          rw [M.norm_derivRpow_rpow hp₂ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
      have hb₂ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₂ hD_open hf₂d
        M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₂)) hsn₂).mp hf₂
      rw [satisfiesPolydiscHardyBound_iff] at hb₂
      obtain ⟨B₂, hB₂⟩ := hb₂
      have hd₂ : DifferentiableOn ℂ (warschawskiVecPullback p₂ M1 (F 1)) (unitPolydisc 1) := by
        rw [funext (warschawskiVecPullback_apply p₂ M1 (F 1))]
        exact (differentiableOn_finset_prod fun k _ ↦
          (M.differentiableOn_derivRpow (1 / p₂)).comp (differentiable_apply k).differentiableOn
            fun w hw ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw k)).smul
          ((hf₂d.comp (differentiable_apply 0).differentiableOn
            fun z hz ↦ mem_genPolydisc_iff.mp hz 0).comp
            (genPolydisc_ball_zero_one 1 ▸
              differentiableOn_prodConformalMap fun _ ↦ M.differentiableOn_map)
            (genPolydisc_ball_zero_one 1 ▸
              (bijOn_prodConformalMap fun _ ↦ M.bijOn_ball).mapsTo))
      refine ⟨hf₂d.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_genPolydisc_iff.mp hz 0, hd₂, B₂, fun r hr ↦ ?_⟩
      refine (le_of_eq ?_).trans (hB₂ r hr)
      rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖warschawskiVecPullback p₂ (fun _ ↦ M) (fun z ↦ f₂ (z 0))
          (polydiscRadialPoint r θ)‖ ^ p₂ =
        ‖f₂ (M.map (polydiscRadialPoint r θ 0)) *
          M.derivRpow (1 / p₂) (polydiscRadialPoint r θ 0)‖ ^ p₂
      rw [warschawskiVecPullback_apply, Fin.prod_univ_one, prodConformalMap_apply,
        smul_eq_mul, mul_comm]
  have hmpV : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
      (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    MeasureTheory.measurePreserving_funUnique (volume : Measure ℂ) (Fin 1)
  have hlhs_eq : (((2 : ℝ) - 1) ^ 1 / Real.pi ^ 1) *
      (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
        genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
      (1 / Real.pi) * (∫ z in D, ‖f₁ z‖ ^ p₁ * ‖f₂ z‖ ^ p₂) := by
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' D = genPolydisc Ω := by
      ext z; simp [genPolydisc_def, Ω, MeasurableEquiv.funUnique]
    have hint_eq : (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
          genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
        ∫ w in D, ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂ := by
      have hcongr1 : (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
            genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
          ∫ z in genPolydisc Ω,
            (fun w : ℂ ↦ ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂) (MeasurableEquiv.funUnique (Fin 1) ℂ z) :=
        setIntegral_congr_fun (isOpen_genPolydisc fun _ ↦ hD_open).measurableSet fun z _ ↦ by
          rw [Fin.prod_univ_two, sub_self, Real.rpow_zero, mul_one]
          simp only [p, F, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
      rw [hcongr1, ← hpre]
      exact hmpV.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
        (fun w : ℂ ↦ ‖f₁ w‖ ^ p₁ * ‖f₂ w‖ ^ p₂) D
    rw [hint_eq]; ring
  have hrhs0 : genPolydiscHardyVecNorm p₁ M1 (F 0) ^ p₁ =
      ∫ z, ‖warschawskiBoundaryValue M f₁ z‖ ^ p₁ ∂warschawskiBoundaryMeasure M := by
    rw [integral_warschawskiBoundaryMeasure_norm_rpow_eq hD_open M hf₁]
    obtain ⟨hf₁d, _⟩ := memDomainSmirnov_iff.mp hf₁
    have hsn₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₁) w‖ ^ p₁ = ‖deriv M.map w‖ :=
      fun w hw ↦ by
        rw [M.norm_derivRpow_rpow hp₁ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
    have hb₁ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₁ hD_open hf₁d
      M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₁)) hsn₁).mp hf₁
    have hd₁ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f₁ (M.map (z 0)) *
        M.derivRpow (1 / p₁) (z 0)) (unitPolydisc 1) :=
      (hf₁d.comp (M.differentiableOn_map.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        fun z hz ↦ M.bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
        ((M.differentiableOn_derivRpow (1 / p₁)).comp (differentiable_apply 0).differentiableOn
          fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    rw [domainSmirnovNorm_eq_polydiscHardy_norm hD_open hf₁d M.differentiableOn_map M.bijOn_ball
      (M.differentiableOn_derivRpow (1 / p₁)) hsn₁ hd₁ hb₁,
      PolydiscHardy.norm_rpow_eq_iSup]
    have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    obtain ⟨_, B, hB⟩ := (hF_mem 0).2
    have hbdd : BddAbove (range fun s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
        polydiscVecRadialMean p₁ (warschawskiVecPullback p₁ M1 (F 0)) s.1) := by
      refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact hB s.1 s.2
    have hsup_nn : 0 ≤ ⨆ s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p₁ (warschawskiVecPullback p₁ M1 (F 0)) s.1 :=
      (polydiscVecRadialMean_nonneg p₁ _ 0).trans
        (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
    rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
      one_div_mul_cancel hp₁.ne', Real.rpow_one]
    refine iSup_congr fun r ↦ ?_
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, M1]
    simp only [Matrix.cons_val_zero]
    rw [warschawskiVecPullback_apply,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd₁ hb₁
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ),
      Fin.prod_univ_one, prodConformalMap_apply, smul_eq_mul, mul_comm]
  have hrhs1 : genPolydiscHardyVecNorm p₂ M1 (F 1) ^ p₂ =
      ∫ z, ‖warschawskiBoundaryValue M f₂ z‖ ^ p₂ ∂warschawskiBoundaryMeasure M := by
    rw [integral_warschawskiBoundaryMeasure_norm_rpow_eq hD_open M hf₂]
    obtain ⟨hf₂d, _⟩ := memDomainSmirnov_iff.mp hf₂
    have hsn₂ : ∀ w ∈ ball (0 : ℂ) 1, ‖M.derivRpow (1 / p₂) w‖ ^ p₂ = ‖deriv M.map w‖ :=
      fun w hw ↦ by
        rw [M.norm_derivRpow_rpow hp₂ (ball_subset_closedBall hw), M.derivExt_eq_deriv w hw]
    have hb₂ := (memDomainSmirnov_iff_satisfiesPolydiscHardyBound hp₂ hD_open hf₂d
      M.differentiableOn_map M.bijOn_ball (M.differentiableOn_derivRpow (1 / p₂)) hsn₂).mp hf₂
    have hd₂ : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ f₂ (M.map (z 0)) *
        M.derivRpow (1 / p₂) (z 0)) (unitPolydisc 1) :=
      (hf₂d.comp (M.differentiableOn_map.comp (differentiable_apply 0).differentiableOn
        fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        fun z hz ↦ M.bijOn_ball.mapsTo (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))).mul
        ((M.differentiableOn_derivRpow (1 / p₂)).comp (differentiable_apply 0).differentiableOn
          fun z hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    rw [domainSmirnovNorm_eq_polydiscHardy_norm hD_open hf₂d M.differentiableOn_map M.bijOn_ball
      (M.differentiableOn_derivRpow (1 / p₂)) hsn₂ hd₂ hb₂,
      PolydiscHardy.norm_rpow_eq_iSup]
    have _ : Nonempty {r : Fin 1 → ℝ // ∀ i, r i ∈ Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    obtain ⟨_, B, hB⟩ := (hF_mem 1).2
    have hbdd : BddAbove (range fun s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1} ↦
        polydiscVecRadialMean p₂ (warschawskiVecPullback p₂ M1 (F 1)) s.1) := by
      refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact hB s.1 s.2
    have hsup_nn : 0 ≤ ⨆ s : {s : Fin 1 → ℝ // ∀ i, s i ∈ Ico (0 : ℝ) 1},
        polydiscVecRadialMean p₂ (warschawskiVecPullback p₂ M1 (F 1)) s.1 :=
      (polydiscVecRadialMean_nonneg p₂ _ 0).trans
        (le_ciSup hbdd ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩)
    rw [genPolydiscHardyVecNorm_def, polydiscHardyVecNorm_def, ← Real.rpow_mul hsup_nn,
      one_div_mul_cancel hp₂.ne', Real.rpow_one]
    refine iSup_congr fun r ↦ ?_
    rw [polydiscVecRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F, M1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [warschawskiVecPullback_apply,
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hd₂ hb₂
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ),
      Fin.prod_univ_one, prodConformalMap_apply, smul_eq_mul, mul_comm]
  have hiff := genPolydisc_burbea_scalar_eq_conformal_iff (n := 1) (m := 2) le_rfl
    (fun _ ↦ hD_open) M1 (fun _ ↦ M.isConformalDiskMap_invMap) hF_mem
  push_cast at hiff
  change ((((2 : ℝ) - 1) ^ 1 / Real.pi ^ 1) *
    (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖F j z‖ ^ p j) *
      genPolydiscPoincareMetric (fun _ ↦ M.invMap) z ^ (2 - (2 : ℝ))) =
    ∏ j : Fin 2, genPolydiscHardyVecNorm (p j) M1 (F j) ^ p j) ↔ _ at hiff
  rw [hlhs_eq, Fin.prod_univ_two] at hiff
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at hiff
  rw [hrhs0, hrhs1] at hiff
  rw [hiff]
  constructor
  · rintro (⟨j, hj0⟩ | ⟨ψ, hψ, C', hC', r, hrd, hrn, hFeq⟩)
    · fin_cases j
      · exact Or.inl fun z hz ↦ hj0 (fun _ ↦ z) (mem_genPolydisc_iff.mpr fun _ ↦ hz)
      · exact Or.inr (Or.inl fun z hz ↦ hj0 (fun _ ↦ z) (mem_genPolydisc_iff.mpr fun _ ↦ hz))
    · refine Or.inr (Or.inr ⟨ψ 0, hψ 0, C' 0, C' 1, hC' 0, hC' 1, r 0 0, r 1 0,
        hrd 0 0, hrd 1 0, hrn 0 0, hrn 1 0, ?_, ?_⟩)
      · intro z hz
        simpa [F, Fin.prod_univ_one] using hFeq 0 (fun _ ↦ z) (mem_genPolydisc_iff.mpr fun _ ↦ hz)
      · intro z hz
        simpa [F, Fin.prod_univ_one] using hFeq 1 (fun _ ↦ z) (mem_genPolydisc_iff.mpr fun _ ↦ hz)
  · rintro (h1 | h2 | ⟨ψ₀, hψ₀, C₁, C₂, hC₁, hC₂, r₁, r₂, hr₁d, hr₂d, hr₁n, hr₂n, hf₁eq, hf₂eq⟩)
    · exact Or.inl ⟨0, fun z hz ↦ by simpa [F] using h1 (z 0) (mem_genPolydisc_iff.mp hz 0)⟩
    · exact Or.inl ⟨1, fun z hz ↦ by simpa [F] using h2 (z 0) (mem_genPolydisc_iff.mp hz 0)⟩
    · refine Or.inr ⟨fun _ ↦ ψ₀, fun _ ↦ hψ₀, ![C₁, C₂],
        fun j ↦ by fin_cases j <;> assumption,
        ![fun _ ↦ r₁, fun _ ↦ r₂],
        fun j _ ↦ by fin_cases j <;> assumption,
        fun j _ x hx ↦ by fin_cases j <;> [exact hr₁n x hx; exact hr₂n x hx],
        fun j z hz ↦ ?_⟩
      fin_cases j
      · simpa [F, Fin.prod_univ_one] using hf₁eq (z 0) (mem_genPolydisc_iff.mp hz 0)
      · simpa [F, Fin.prod_univ_one] using hf₂eq (z 0) (mem_genPolydisc_iff.mp hz 0)

/-- Non-vacuity witness for Theorem 2.7 on the smooth generalized bidisc `D × D` where
`D = ball (0 : ℂ) 1` (`n = 2, m = 2, p = (1, 3)`), attaining strictly positive equality at the
Bremermann kernel powers centered at `0`. -/
theorem theorem_2_7_nonvacuous :
    let Ω : Fin 2 → Set ℂ := fun _ ↦ ball (0 : ℂ) 1
    let hΩck : ∀ k : Fin 2, Complex.IsCkHolderJordanDomain 1 (1 / 2) (Ω k) :=
      fun _ ↦ Complex.isCkHolderJordanDomain_ball 1 (by norm_num) (by norm_num)
    let M : ∀ k : Fin 2, WarschawskiRiemannMap (Ω k) :=
      fun k ↦ warschawskiRiemannMapOfCkHolder (by norm_num) (by norm_num) (hΩck k)
    ∃ (f₁ f₂ : (Fin 2 → ℂ) → ℂ),
      MemGenPolydiscHardyVec 1 Ω M f₁ ∧ MemGenPolydiscHardyVec 3 Ω M f₂ ∧
      0 < (((2 : ℝ) - 1) ^ 2 / Real.pi ^ 2) *
        (∫ z in genPolydisc Ω, (‖f₁ z‖ ^ (1 : ℝ) * ‖f₂ z‖ ^ (3 : ℝ)) *
          genPolydiscPoincareMetric (fun k ↦ (M k).invMap) z ^ (2 - (2 : ℝ))) ∧
      (((2 : ℝ) - 1) ^ 2 / Real.pi ^ 2) *
        (∫ z in genPolydisc Ω, (‖f₁ z‖ ^ (1 : ℝ) * ‖f₂ z‖ ^ (3 : ℝ)) *
          genPolydiscPoincareMetric (fun k ↦ (M k).invMap) z ^ (2 - (2 : ℝ))) =
        genPolydiscHardyVecNorm 1 M f₁ ^ (1 : ℝ) * genPolydiscHardyVecNorm 3 M f₂ ^ (3 : ℝ) := by
  intro Ω hΩck M
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let p : Fin 2 → ℝ := ![1, 3]
  have : ∀ j : Fin 2, Fact (0 < p j) := fun j ↦ by fin_cases j <;> dsimp [p] <;> infer_instance
  have h0_in : (0 : Fin 2 → ℂ) ∈ genPolydisc Ω :=
    mem_genPolydisc_iff.mpr fun _ ↦ mem_ball_self zero_lt_one
  let f : (j : Fin 2) → (Fin 2 → ℂ) → ℂ :=
    fun j z ↦ warschawskiSzegoKernelPower (p j) M z 0
  have hf_mem : ∀ j : Fin 2, MemGenPolydiscHardyVec (p j) Ω M (f j) :=
    fun j ↦ memGenPolydiscHardyVec_warschawskiSzegoKernelPower (Fact.out (p := 0 < p j)) M h0_in
  have heq := (genPolydisc_burbea_scalar_eq_iff (n := 2) (m := 2) le_rfl (fun _ ↦ isOpen_ball) M
      (fun k ↦ (M k).isConformalDiskMap_invMap) hf_mem).mpr
      (Or.inr ⟨0, h0_in, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ _ _ ↦ (one_mul _).symm⟩)
  push_cast at heq
  change (((2 : ℝ) - 1) ^ 2 / Real.pi ^ 2) *
      (∫ z in genPolydisc Ω, (∏ j : Fin 2, ‖f j z‖ ^ p j) *
        genPolydiscPoincareMetric (fun k ↦ (M k).invMap) z ^ (2 - (2 : ℝ))) =
      ∏ j : Fin 2, genPolydiscHardyVecNorm (p j) M (f j) ^ p j at heq
  -- Pointwise positivity of the RHS norms via radial evaluation at `0`:
  have hpos_rhs : ∀ j : Fin 2, 0 < genPolydiscHardyVecNorm (p j) M (f j) ^ p j := fun j ↦ by
    have hle := polydiscVecRadialMean_le_norm_rpow (Fact.out (p := 0 < p j)) (hf_mem j).2
      (r := 0) (fun _ ↦ ⟨le_rfl, zero_lt_one⟩)
    rw [← genPolydiscHardyVecNorm_def] at hle
    refine lt_of_lt_of_le ?_ hle
    rw [polydiscVecRadialMean_def]
    have hconst : (fun θ : Fin 2 → AddCircle (1 : ℝ) ↦
          ‖warschawskiVecPullback (p j) M (f j) (polydiscRadialPoint 0 θ)‖ ^ p j) =
        fun _ ↦ ‖warschawskiVecPullback (p j) M (f j) 0‖ ^ p j :=
      funext fun θ ↦ by
        have h0_pt : polydiscRadialPoint (0 : Fin 2 → ℝ) θ = 0 := by
          ext i; simp [polydiscRadialPoint_apply]
        rw [h0_pt]
    rw [hconst, integral_const, probReal_univ, one_smul]
    refine Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) (p j)
    rw [warschawskiVecPullback_apply, smul_eq_mul]
    dsimp only [f, warschawskiSzegoKernelPower]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (M k).derivRpow_ne_zero _ _) ?_
    refine mul_ne_zero ?_
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero ((M k).derivRpow_ne_zero _ _)
        (conj_ne_zero_gp ((M k).derivRpow_ne_zero _ _)))
    rw [polydiscSzegoPower_def]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    intro hc0
    simp only [prodConformalMap_apply, Pi.zero_apply] at hc0
    have hre : 0 < (1 - (M k).invMap ((M k).map 0) *
        starRingEnd ℂ ((M k).invMap 0)).re := by
      have hm1 : ‖(M k).invMap ((M k).map 0) * starRingEnd ℂ ((M k).invMap 0)‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        have ha : ‖(M k).invMap ((M k).map 0)‖ < 1 := mem_ball_zero_iff.mp <|
          (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            ((M k).bijOn_ball.mapsTo (mem_ball_self zero_lt_one))
        have hb : ‖(M k).invMap 0‖ < 1 := mem_ball_zero_iff.mp <|
          (isConformalDiskMap_iff.mp (M k).isConformalDiskMap_invMap).2.mapsTo
            (mem_ball_self zero_lt_one)
        nlinarith [norm_nonneg ((M k).invMap ((M k).map 0)), norm_nonneg ((M k).invMap 0)]
      have hre_lt := (Complex.re_le_norm _).trans_lt hm1
      simp only [Complex.sub_re, Complex.one_re]; linarith
    exact (Complex.cpow_eq_zero_iff _ _).mp hc0 |>.1 |> fun h0 ↦ by rw [h0] at hre; simp at hre
  refine ⟨f 0, f 1, hf_mem 0, hf_mem 1, ?_, ?_⟩
  · simp only [Fin.prod_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one] at heq hpos_rhs ⊢
    rw [heq]; exact mul_pos (hpos_rhs 0) (hpos_rhs 1)
  · simpa only [Fin.prod_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one] using heq

end Theorem27Equality

end Papers.arxiv_1105_4374
end
