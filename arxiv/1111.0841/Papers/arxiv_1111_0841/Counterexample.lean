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

public import Papers.arxiv_1111_0841.ScalingBound

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 3 Counterexample to Quasi-Normality (`arXiv:1111.0841`)

This module completes the Section 3 counterexample construction from `main.tex`
(`arXiv:1111.0841v1`, 2011-11-03) on top of the rescaled entire functions `nevoPangF` and family
`nevoPangFamily` developed in `Papers.arxiv_1111_0841.ScalingBound`, under standard Lean axioms:

1. Off the unit circle $\partial\Delta = \{z \in \mathbb{C} : \|z\| = 1\}$, the sequence
   $\{f_{k+1}\}_{k=0}^\infty$ diverges chordally locally uniformly to $\infty$.
2. Every subsequence of $\{f_{k+1}\}_{k=0}^\infty$ fails to be normal at every point $\zeta \in
   \partial\Delta$, by contrasting the exterior radial limit $\infty$ along $(1 + t_j) \zeta$ with
   the root-of-unity diagonal limit $0$ along $m_k$-th roots of unity $\omega_k \to \zeta$.
3. Because $\Delta(0, 2)$ contains the infinite unit circle $\partial\Delta$, neither the sequence
   $\{f_{k+1}\}_{k=0}^\infty$ nor its range family `nevoPangFamily` is quasi-normal on
   $\Delta(0, 2)$, even though $|f_{k+1}''(z)| / (1 + |f_{k+1}(z)|^3) \le 1$ throughout
   $\Delta(0, 2)$.

## Main declarations

* `Papers.arxiv_1111_0841.natCast_add_one_le_norm_nevoPangF`,
  `Papers.arxiv_1111_0841.tendstoChordallyOn_nevoPangF_infty_compl_unitCircle`: lower bound
  $n + 1 \le \|f_n(z)\|$ on $L_n$ and locally uniform chordal divergence to $\infty$ on
  $\mathbb{C} \setminus \partial\Delta$.
* `not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle`,
  `not_isQuasiNormalMeromorphicSeqOn_nevoPangF_of_infinite_inter_unitCircle`,
  `not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball`,
  `not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball`,
  `not_isNormalMeromorphicOn_nevoPangFamily_ball`: subsequence
  non-normality on $\partial\Delta$ and non-quasi-normality on $\Delta(0, 2)$.
* `Papers.arxiv_1111_0841.nevoPang_counterexample_seq`,
  `Papers.arxiv_1111_0841.nevoPang_counterexample_family`,
  `Papers.arxiv_1111_0841.exists_holomorphic_seq_higherQuot_two_le_one_not_quasiNormal`:
  sequential, family, and existential statements of the Section 3 counterexample.

## Source correspondence

* `main.tex` (`arXiv:1111.0841v1`): Abstract (lines 181–184) and Section 3 (lines 405–408 and
  463–481).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Function Metric OnePoint Polynomial Set
open scoped Manifold Topology

section NonQuasiNormality

/-- Lower bound `(n : ℝ) + 1 ≤ ‖nevoPangF n z‖` on `nevoPangExhaustionSet n` for `n ≥ 1`. -/
theorem natCast_add_one_le_norm_nevoPangF {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ nevoPangExhaustionSet n) :
    (n : ℝ) + 1 ≤ ‖nevoPangF n z‖ := by
  have hm_pos : 0 < nevoPangMinModulus n := nevoPangMinModulus_pos hn
  have hm_le : nevoPangMinModulus n ≤ ‖nevoPangH n (nevoPangP n) z‖ :=
    nevoPangMinModulus_le_norm hz
  have hscale_ge : ((n : ℝ) + 1) / nevoPangMinModulus n ≤ nevoPangScale n := by
    rw [nevoPangScale_def]
    exact le_max_right _ _
  rw [nevoPangF_def, norm_mul, norm_real, Real.norm_of_nonneg (nevoPangScale_pos n).le]
  calc
    (n : ℝ) + 1
      = (((n : ℝ) + 1) / nevoPangMinModulus n) * nevoPangMinModulus n :=
          (div_mul_cancel₀ _ hm_pos.ne').symm
    _ ≤ nevoPangScale n * ‖nevoPangH n (nevoPangP n) z‖ :=
          mul_le_mul hscale_ge hm_le hm_pos.le (nevoPangScale_pos n).le

private lemma tendstoChordallyOn_nevoPangF_nat_infty_compl_unitCircle :
    TendstoChordallyOn (fun n z ↦ (nevoPangF n z : OnePoint ℂ))
      (fun _ ↦ (∞ : OnePoint ℂ)) atTop (sphere (0 : ℂ) 1)ᶜ := by
  rw [tendstoChordallyOn_coe_infty_iff_forall_isCompact isClosed_sphere.isOpen_compl]
  intro M K hK_sub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Filter.Eventually.of_forall fun _ _ hz ↦ False.elim hz
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hφ_cont : Continuous (fun z : ℂ ↦ |‖z‖ - 1|) :=
    continuous_abs.comp (continuous_norm.sub continuous_const)
  obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne hφ_cont.continuousOn
  let δ : ℝ := |‖z_min‖ - 1|
  have hδ_pos : 0 < δ := by
    have hz_ne : z_min ∉ sphere (0 : ℂ) 1 := hK_sub hz_min
    rw [mem_sphere_zero_iff_norm] at hz_ne
    exact abs_sub_pos.mpr hz_ne
  let N : ℕ := max 1 (max (Nat.ceil R) (max (Nat.ceil δ⁻¹) (Nat.ceil M)))
  refine eventually_atTop.mpr ⟨N, fun n hn z hzK ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hNR : Nat.ceil R ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hNδ : Nat.ceil δ⁻¹ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hNM : Nat.ceil M ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hz_exh : z ∈ nevoPangExhaustionSet n := by
    rw [mem_nevoPangExhaustionSet_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ‖z‖ ≤ (n : ℝ) := (hR z hzK).trans ((Nat.le_ceil R).trans (Nat.cast_le.mpr hNR))
      linarith
    · have hδ_inv : δ⁻¹ ≤ (n : ℝ) + 2 := by
        have h1 : δ⁻¹ ≤ (n : ℝ) := (Nat.le_ceil δ⁻¹).trans (Nat.cast_le.mpr hNδ)
        linarith
      have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ δ := by
        simpa using inv_anti₀ (inv_pos.mpr hδ_pos) hδ_inv
      exact hinv_le.trans (hmin hzK)
  have hM_le : M ≤ (n : ℝ) + 1 := by
    have h1 : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr hNM)
    linarith
  exact hM_le.trans (natCast_add_one_le_norm_nevoPangF hn1 hz_exh)

/-- Locally uniform chordal divergence off the unit circle: `k ↦ nevoPangF (k + 1)` converges
chordally locally uniformly to `∞` on `ℂ \ sphere (0 : ℂ) 1`. -/
theorem tendstoChordallyOn_nevoPangF_infty_compl_unitCircle :
    TendstoChordallyOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ))
      (fun _ ↦ (∞ : OnePoint ℂ)) atTop (sphere (0 : ℂ) 1)ᶜ := by
  exact tendstoChordallyOn_nevoPangF_nat_infty_compl_unitCircle.comp_tendsto_index
    (tendsto_add_atTop_nat 1)

private lemma exists_root_of_unity_seq_tendsto {m : ℕ → ℕ} (hm : StrictMono m)
    (hm_pos : ∀ k, 1 ≤ m k) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ ω : ℕ → ℂ, (∀ k, ω k ^ m k = 1) ∧ Tendsto ω atTop (𝓝 ζ) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let θ : ℝ := Complex.arg ζ
  have hζ_eq : Complex.exp ((θ : ℂ) * I) = ζ := by
    simpa [θ, hζ_norm] using Complex.norm_mul_exp_arg_mul_I ζ
  let ℓ : ℕ → ℤ := fun k ↦ Int.floor ((m k : ℝ) * θ / (2 * Real.pi))
  let θ_seq : ℕ → ℝ := fun k ↦ 2 * Real.pi * (ℓ k : ℝ) / (m k : ℝ)
  let ω : ℕ → ℂ := fun k ↦ Complex.exp ((θ_seq k : ℂ) * I)
  refine ⟨ω, fun k ↦ ?_, ?_⟩
  · dsimp only [ω, θ_seq]; rw [← Complex.exp_nat_mul]
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm_pos k; omega)
    have harg : (m k : ℂ) * (((2 * Real.pi * (ℓ k : ℝ) / (m k : ℝ) : ℝ) : ℂ) * I) =
        (ℓ k : ℂ) * (2 * Real.pi * I) := by push_cast; field_simp [hm0]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  · have hθ_lim : Tendsto θ_seq atTop (𝓝 θ) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨Nat.ceil (2 * Real.pi / ε) + 1, fun k hk ↦ ?_⟩
      have hm_pos_real : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hfactor_pos : (0 : ℝ) < 2 * Real.pi / (m k : ℝ) := div_pos h2pi_pos hm_pos_real
      have hup : θ_seq k ≤ θ := by
        have hmul := mul_le_mul_of_nonneg_left
          (Int.floor_le ((m k : ℝ) * θ / (2 * Real.pi))) hfactor_pos.le
        have hlhs : (2 * Real.pi / (m k : ℝ)) * (ℓ k : ℝ) = θ_seq k := by dsimp [θ_seq]; ring
        have hrhs : (2 * Real.pi / (m k : ℝ)) * ((m k : ℝ) * θ / (2 * Real.pi)) = θ := by
          field_simp [hm_pos_real.ne', h2pi_pos.ne']
        rwa [hlhs, hrhs] at hmul
      have hlow : θ - 2 * Real.pi / (m k : ℝ) < θ_seq k := by
        have hlt_fl : (m k : ℝ) * θ / (2 * Real.pi) - 1 < (ℓ k : ℝ) := by
          linarith [Int.lt_floor_add_one ((m k : ℝ) * θ / (2 * Real.pi))]
        have hmul := mul_lt_mul_of_pos_left hlt_fl hfactor_pos
        have hlhs : (2 * Real.pi / (m k : ℝ)) * ((m k : ℝ) * θ / (2 * Real.pi) - 1) =
            θ - 2 * Real.pi / (m k : ℝ) := by field_simp [hm_pos_real.ne', h2pi_pos.ne']
        have hrhs : (2 * Real.pi / (m k : ℝ)) * (ℓ k : ℝ) = θ_seq k := by dsimp [θ_seq]; ring
        rwa [hlhs, hrhs] at hmul
      have hdist_lt : dist (θ_seq k) θ < 2 * Real.pi / (m k : ℝ) :=
        (Real.dist_eq _ _).trans_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hk_gt : Nat.ceil (2 * Real.pi / ε) < k := by omega
      have hmk_ge : 2 * Real.pi / ε < (m k : ℝ) :=
        ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hk_gt)).trans_le (Nat.cast_le.mpr (hm.id_le k))
      exact hdist_lt.trans
        ((div_lt_iff₀ hm_pos_real).mpr ((div_lt_iff₀ hε).mp hmk_ge |>.trans_eq (mul_comm _ _)))
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) :=
      Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)
    simpa only [ω, Function.comp_def, hζ_eq] using (hcont.tendsto θ).comp hθ_lim

/-- Subsequence non-normality on the unit circle: for every strictly monotone `σ : ℕ → ℕ`, every
set `D ⊆ ℂ`, and every point `ζ ∈ sphere (0 : ℂ) 1`, the subsequence
`k ↦ (nevoPangF (σ k + 1) · : ℂ → OnePoint ℂ)` is not normal at `ζ` in `D`. -/
theorem not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle {σ : ℕ → ℕ}
    (hσ : StrictMono σ) {D : Set ℂ} {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ¬ IsNormalMeromorphicSeqAt (fun k z ↦ (nevoPangF (σ k + 1) z : OnePoint ℂ)) D ζ := by
  intro hnorm
  obtain ⟨r, hr, -, hseq⟩ := isNormalMeromorphicSeqAt_iff.mp hnorm
  obtain ⟨φ, g, hφ, hg, hconv⟩ := hseq.exists_subseq
  let m : ℕ → ℕ := fun k ↦ σ (φ k) + 1
  have hm : StrictMono m := fun a b hab ↦ Nat.succ_lt_succ (hσ (hφ hab))
  have hm_pos : ∀ k, 1 ≤ m k := fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ball : ζ ∈ ball ζ r := mem_ball_self hr
  have hg_cont : ContinuousAt g ζ :=
    ((hg ζ hζ_ball).mdifferentiableAt (isOpen_ball.mem_nhds hζ_ball)).continuousAt
  let t : ℕ → ℝ := fun j ↦ r / (2 * ((j : ℝ) + 1))
  let u : ℕ → ℂ := fun j ↦ ((1 + t j : ℝ) : ℂ) * ζ
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun j : ℕ ↦ (r / 2) * ((j : ℝ) + 1)⁻¹) atTop (𝓝 ((r / 2) * 0)) :=
      tendsto_const_nhds.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr fun j ↦ ?_
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    dsimp [t]; field_simp [hj]
  have hu_lim : Tendsto u atTop (𝓝 ζ) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + t j) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add ht_lim
    rw [add_zero] at h1
    have h2 : Tendsto (fun j : ℕ ↦ (((1 : ℝ) + t j : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (continuous_ofReal.tendsto (1 : ℝ)).comp h1
    simpa only [u, one_mul] using h2.mul_const ζ
  have hconv_inf_m : TendstoChordallyOn (fun k z ↦ (nevoPangF (m k) z : OnePoint ℂ))
      (fun _ ↦ (∞ : OnePoint ℂ)) atTop (sphere (0 : ℂ) 1)ᶜ :=
    tendstoChordallyOn_nevoPangF_nat_infty_compl_unitCircle.comp_tendsto_index hm.tendsto_atTop
  have hgu_inf : ∀ j : ℕ, g (u j) = ∞ := fun j ↦ by
    have ht_pos : 0 < t j := by dsimp [t]; positivity
    have ht_lt : t j < r := by
      have hden : (2 : ℝ) ≤ 2 * ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact (div_le_div_of_nonneg_left hr.le (by norm_num) hden).trans_lt (half_lt_self hr)
    have hu_ball : u j ∈ ball ζ r := by
      rw [mem_ball, dist_eq_norm]
      have hsub : u j - ζ = (t j : ℂ) * ζ := by dsimp [u]; push_cast; ring
      rw [hsub, norm_mul, norm_real, Real.norm_of_nonneg ht_pos.le, hζ_norm, mul_one]
      exact ht_lt
    have hu_compl : u j ∈ (sphere (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm]
      change ‖((1 + t j : ℝ) : ℂ) * ζ‖ ≠ 1
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hζ_norm, mul_one]
      linarith
    exact tendsto_nhds_unique (hconv.tendsto_at hu_ball) (hconv_inf_m.tendsto_at hu_compl)
  have hg_zeta_inf : g ζ = ∞ := by
    have hlim1 : Tendsto (g ∘ u) atTop (𝓝 (g ζ)) := hg_cont.tendsto.comp hu_lim
    have hlim2 : Tendsto (g ∘ u) atTop (𝓝 (∞ : OnePoint ℂ)) :=
      (tendsto_const_nhds (x := (∞ : OnePoint ℂ))).congr fun j ↦ (hgu_inf j).symm
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨ω, hω_pow, hω_lim⟩ := exists_root_of_unity_seq_tendsto hm hm_pos hζ
  have hdiag : Tendsto (fun k ↦ (nevoPangF (m k) (ω k) : OnePoint ℂ)) atTop (𝓝 (g ζ)) :=
    hconv.tendsto_comp isOpen_ball hζ_ball hg_cont.continuousWithinAt hω_lim
  have hzero_seq : ∀ k, (nevoPangF (m k) (ω k) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    fun k ↦ by rw [nevoPangF_eq_zero_iff.mpr (hω_pow k)]
  have hlim0 : Tendsto (fun k ↦ (nevoPangF (m k) (ω k) : OnePoint ℂ)) atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
    (tendsto_const_nhds (x := ((0 : ℂ) : OnePoint ℂ))).congr fun k ↦ (hzero_seq k).symm
  have hg_zeta_zero : g ζ = ((0 : ℂ) : OnePoint ℂ) := tendsto_nhds_unique hdiag hlim0
  exact OnePoint.infty_ne_coe 0 (hg_zeta_inf.symm.trans hg_zeta_zero)

private lemma infinite_sphere_zero_one : (sphere (0 : ℂ) 1).Infinite := by
  let t : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2)⁻¹
  let γ : ℕ → ℂ := fun j ↦ (t j : ℂ) + (Real.sqrt (1 - t j ^ 2) : ℂ) * I
  refine Set.infinite_of_injective_forall_mem (f := γ) (fun a b hab ↦ ?_) (fun j ↦ ?_)
  · have hre : (γ a).re = (γ b).re := congrArg Complex.re hab
    simp only [γ, t, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero] at hre
    have hinv := inv_injective hre
    exact_mod_cast add_right_cancel hinv
  · rw [mem_sphere_zero_iff_norm]
    have ht_pos : 0 < t j := by dsimp [t]; positivity
    have ht_le : t j ≤ 1 := by
      dsimp [t]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h1_nonneg : 0 ≤ 1 - t j ^ 2 := by nlinarith
    have hnsq : Complex.normSq (γ j) = 1 := by
      simp only [γ, Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
      have hsq : Real.sqrt (1 - t j ^ 2) * Real.sqrt (1 - t j ^ 2) = 1 - t j ^ 2 :=
        Real.mul_self_sqrt h1_nonneg
      linarith
    rw [Complex.norm_def, hnsq, Real.sqrt_one]

private lemma sphere_zero_one_subset_ball_zero_two :
    sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := fun z hz ↦ by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
  exact one_lt_two

/-- Non-quasi-normality of `k ↦ nevoPangF (k + 1)` on any open set `D` whose intersection with
the unit circle is infinite. -/
theorem not_isQuasiNormalMeromorphicSeqOn_nevoPangF_of_infinite_inter_unitCircle {D : Set ℂ}
    (hD : IsOpen D) (hinf : (D ∩ sphere (0 : ℂ) 1).Infinite) :
    ¬ IsQuasiNormalMeromorphicSeqOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ)) D := by
  obtain ⟨ζ, hzD, hzSph⟩ := hinf.nonempty
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hzSph
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD ζ hzD
  let r : ℝ := min (R / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hR) one_pos
  have hr_le_one : r ≤ 1 := min_le_right _ _
  have hcb_D : closedBall ζ r ⊆ D :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR))).trans hball
  let K : Set ℂ := closedBall ζ r ∩ sphere (0 : ℂ) 1
  have hKD : K ⊆ D := inter_subset_left.trans hcb_D
  have hK_cpt : IsCompact K := (isCompact_closedBall ζ r).inter_right isClosed_sphere
  let t : ℕ → ℝ := fun j ↦ r / (2 * ((j : ℝ) + 2))
  let u : ℕ → ℂ := fun j ↦ (Real.sqrt (1 - t j ^ 2) : ℂ) + (t j : ℂ) * I
  let γ : ℕ → ℂ := fun j ↦ ζ * u j
  have ht_pos : ∀ j, 0 < t j := fun j ↦ by dsimp [t]; positivity
  have ht_bound : ∀ j, 4 * t j ≤ r := fun j ↦ by
    dsimp [t]
    have hj : (4 : ℝ) ≤ 2 * ((j : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hden_pos : (0 : ℝ) < 2 * ((j : ℝ) + 2) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden_pos]
    nlinarith [hr_pos]
  have ht_le_one : ∀ j, t j ≤ 1 := fun j ↦ by linarith [ht_bound j, ht_pos j, hr_le_one]
  have hγ_mem : ∀ j, γ j ∈ (D ∩ sphere (0 : ℂ) 1) ∩ K := fun j ↦ by
    have h1_nonneg : 0 ≤ 1 - t j ^ 2 := by nlinarith [ht_pos j, ht_le_one j]
    have hsq : Real.sqrt (1 - t j ^ 2) * Real.sqrt (1 - t j ^ 2) = 1 - t j ^ 2 :=
      Real.mul_self_sqrt h1_nonneg
    have hu_nsq : Complex.normSq (u j) = 1 := by
      simp only [u, Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
      linarith
    have hu_norm : ‖u j‖ = 1 := by rw [Complex.norm_def, hu_nsq, Real.sqrt_one]
    have hγ_sph : γ j ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hζ_norm, hu_norm, mul_one]
    have h_sub_sq : ‖γ j - ζ‖ ^ 2 ≤ r ^ 2 := by
      have hdiff : γ j - ζ = ζ * (u j - 1) := by dsimp [γ]; ring
      rw [hdiff, norm_mul, hζ_norm, one_mul, ← Complex.normSq_eq_norm_sq]
      have hsub_nsq : Complex.normSq (u j - 1) = 2 - 2 * Real.sqrt (1 - t j ^ 2) := by
        simp only [u, Complex.normSq_apply, sub_re, one_re, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, sub_im, one_im, add_im, mul_im,
          zero_add]
        linarith
      have hle_sqrt : 1 - t j ^ 2 ≤ Real.sqrt (1 - t j ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (t j)])
      have h2t : 2 * t j ^ 2 ≤ r ^ 2 := by nlinarith [ht_pos j, ht_bound j]
      linarith
    have hγ_cb : γ j ∈ closedBall ζ r := by
      rw [mem_closedBall, dist_eq_norm]
      nlinarith [norm_nonneg (γ j - ζ), hr_pos]
    exact ⟨⟨hcb_D hγ_cb, hγ_sph⟩, hγ_cb, hγ_sph⟩
  have hγ_inj : Injective γ := fun a b hab ↦ by
    have hu_eq : u a = u b := mul_left_cancel₀ hζ_ne hab
    have him := congrArg Complex.im hu_eq
    simp only [u, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      add_zero, zero_add] at him
    dsimp [t] at him
    field_simp at him
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hSK_inf : ((D ∩ sphere (0 : ℂ) 1) ∩ K).Infinite :=
    Set.infinite_of_injective_forall_mem hγ_inj hγ_mem
  exact not_isQuasiNormalMeromorphicSeqOn_of_infinite_nonNormal hD inter_subset_left hKD hK_cpt
    hSK_inf fun _ hσ _ hz ↦ not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle hσ hz.2

/-- Non-quasi-normality of the sequence `k ↦ nevoPangF (k + 1)` on `ball (0 : ℂ) 2`. -/
theorem not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball :
    ¬ IsQuasiNormalMeromorphicSeqOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ))
      (ball (0 : ℂ) 2) :=
  not_isQuasiNormalMeromorphicSeqOn_of_infinite_nonNormal isOpen_ball
    sphere_zero_one_subset_ball_zero_two sphere_zero_one_subset_ball_zero_two
    (isCompact_sphere 0 1) (by simpa only [inter_self] using infinite_sphere_zero_one)
    fun _ hσ _ hz ↦ not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle hσ hz

/-- Non-quasi-normality of `nevoPangFamily` on `ball (0 : ℂ) 2`. -/
theorem not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball :
    ¬ IsQuasiNormalMeromorphicOn nevoPangFamily (ball (0 : ℂ) 2) := by
  rw [nevoPangFamily_def]
  exact not_isQuasiNormalMeromorphicOn_range_of_infinite_nonNormal isOpen_ball
    sphere_zero_one_subset_ball_zero_two sphere_zero_one_subset_ball_zero_two
    (isCompact_sphere 0 1) (by simpa only [inter_self] using infinite_sphere_zero_one)
    fun _ hσ _ hz ↦ not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle hσ hz

/-- Non-normality of `nevoPangFamily` on `ball (0 : ℂ) 2`. -/
theorem not_isNormalMeromorphicOn_nevoPangFamily_ball :
    ¬ IsNormalMeromorphicOn nevoPangFamily (ball (0 : ℂ) 2) := fun hnorm ↦
  not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball hnorm.isQuasiNormalMeromorphicOn

/-- Sequential form of the Nevo–Pang counterexample: the sequence `k ↦ nevoPangF (k + 1)` consists
of entire holomorphic functions satisfying `‖f_{k+1}''(z)‖ / (1 + ‖f_{k+1}(z)‖^3) ≤ 1` for all
`z ∈ ball (0 : ℂ) 2`, diverges chordally locally uniformly to `∞` on `ℂ \ sphere (0 : ℂ) 1`, has
every subsequence non-normal at every point of `sphere (0 : ℂ) 1`, and fails to be quasi-normal on
`ball (0 : ℂ) 2`. -/
theorem nevoPang_counterexample_seq :
    (∀ k : ℕ, Differentiable ℂ (nevoPangF (k + 1))) ∧
      (∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 2,
        ‖iteratedDeriv 2 (nevoPangF (k + 1)) z‖ / (1 + ‖nevoPangF (k + 1) z‖ ^ 3) ≤ 1) ∧
      TendstoChordallyOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ))
        (fun _ ↦ (∞ : OnePoint ℂ)) atTop (sphere (0 : ℂ) 1)ᶜ ∧
      (∀ σ : ℕ → ℕ, StrictMono σ → ∀ ζ ∈ sphere (0 : ℂ) 1,
        ¬ IsNormalMeromorphicSeqAt (fun k z ↦ (nevoPangF (σ k + 1) z : OnePoint ℂ))
          (ball (0 : ℂ) 2) ζ) ∧
      ¬ IsQuasiNormalMeromorphicSeqOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ))
        (ball (0 : ℂ) 2) :=
  ⟨fun k ↦ nevoPangF_differentiable (k + 1),
    fun _ _ hz ↦ norm_iteratedDeriv_two_nevoPangF_div_one_add_pow_three_le_one
      (Nat.succ_le_succ (Nat.zero_le _)) (ball_subset_closedBall hz),
    tendstoChordallyOn_nevoPangF_infty_compl_unitCircle,
    fun _ hσ _ hζ ↦ not_isNormalMeromorphicSeqAt_subseq_nevoPangF_of_mem_unitCircle hσ hζ,
    not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball⟩

/-- Family form of the Nevo–Pang counterexample: every member `F ∈ nevoPangFamily` is finite and
holomorphic on `ball (0 : ℂ) 2` with
`‖iteratedDeriv 2 (OnePoint.affineChart ∘ F) z‖ / (1 + ‖OnePoint.affineChart (F z)‖^3) ≤ 1` for
all `z ∈ ball (0 : ℂ) 2`, yet `nevoPangFamily` is not quasi-normal on `ball (0 : ℂ) 2`. -/
theorem nevoPang_counterexample_family :
    (∀ F ∈ nevoPangFamily, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (ball (0 : ℂ) 2)) ∧
      (∀ F ∈ nevoPangFamily, ∀ z ∈ ball (0 : ℂ) 2, F z ≠ ∞) ∧
      (∀ F ∈ nevoPangFamily, ∀ z ∈ ball (0 : ℂ) 2,
        ‖iteratedDeriv 2 (fun w ↦ OnePoint.affineChart (F w)) z‖ /
          (1 + ‖OnePoint.affineChart (F z)‖ ^ 3) ≤ 1) ∧
      ¬ IsQuasiNormalMeromorphicOn nevoPangFamily (ball (0 : ℂ) 2) := by
  refine ⟨?_, ?_, ?_, not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball⟩
  · intro F hF
    obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
    exact mdifferentiableOn_coe_nevoPangF (k + 1) (ball (0 : ℂ) 2)
  · intro F hF _ _
    obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
    exact OnePoint.coe_ne_infty _
  · intro F hF z hz
    obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
    simpa only [OnePoint.affineChart_coe] using
      norm_iteratedDeriv_two_nevoPangF_div_one_add_pow_three_le_one
        (Nat.succ_le_succ (Nat.zero_le k)) (ball_subset_closedBall hz)

/-- Existential counterexample to the `k = 2` zero-multiplicity omission problem: there exists a
sequence of entire holomorphic functions `f : ℕ → ℂ → ℂ` satisfying
`‖f_n''(z)‖ / (1 + ‖f_n(z)‖^3) ≤ 1` on `ball (0 : ℂ) 2` that fails to be quasi-normal on
`ball (0 : ℂ) 2` (both as a sequence and as a family). -/
theorem exists_holomorphic_seq_higherQuot_two_le_one_not_quasiNormal :
    ∃ f : ℕ → ℂ → ℂ,
      (∀ n, Differentiable ℂ (f n)) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 2,
        ‖iteratedDeriv 2 (f n) z‖ / (1 + ‖f n z‖ ^ 3) ≤ 1) ∧
      ¬ IsQuasiNormalMeromorphicSeqOn (fun n z ↦ (f n z : OnePoint ℂ)) (ball (0 : ℂ) 2) ∧
      ¬ IsQuasiNormalMeromorphicOn (Set.range fun n z ↦ (f n z : OnePoint ℂ))
        (ball (0 : ℂ) 2) :=
  ⟨fun k ↦ nevoPangF (k + 1),
    fun k ↦ nevoPangF_differentiable (k + 1),
    fun k _ hz ↦ norm_iteratedDeriv_two_nevoPangF_div_one_add_pow_three_le_one
      (Nat.succ_le_succ (Nat.zero_le k)) (ball_subset_closedBall hz),
    not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball,
    by simpa [nevoPangFamily_def] using not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball⟩

end NonQuasiNormality

end Papers.arxiv_1111_0841
