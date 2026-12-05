
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Vuorinen, Xiaohui Zhang, "On exterior
   moduli of quadrilaterals and special functions", arXiv:1111.3812v4,
   https://arxiv.org/abs/1111.3812. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_1111_3812.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_1111_3812.EllipticBounds
import Papers.arxiv_1111_3812.MonotoneLHopital
import Papers.arxiv_1111_3812.PsiIdentities
import Papers.arxiv_1111_3812.QuotientCombinations
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Monotonicity, Convexity, and Functional Inequalities for $\psi$

Formalization of Theorems 1.8, 1.9, 1.11, 3.1, and 3.8, the derivative formula (3.2),
Corollaries 3.5 and 3.6, the hyperbolic cosine functional inequality (1.10), and Remark 3.7 from
Sections 1 and 3 of Matti Vuorinen and Xiaohui Zhang, *On exterior moduli of quadrilaterals and
special functions* (`arXiv:1111.3812v4`, `vz20130411.tex`). Formalization note: see `README.md`
(`## Formalization Notes`) regarding the exact image $(\pi, \infty)$ of $\psi(r)/r$ on $(0, 1)$
in Theorem 3.1.
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

/-! ### 1. Generic Calculus and Möbius Helpers -/

private lemma strictMonoOn_Ioo_of_deriv_pos {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f' x) : StrictMonoOn f (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : x ∈ Ioo (0 : ℝ) 1 := interior_Ioo (a := (0 : ℝ)) (b := 1) ▸ hx
  rw [(hd x hx').deriv]; exact hp x hx'

private lemma strictMonoOn_Ioi_of_deriv_pos {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioi (0 : ℝ), 0 < f' x) : StrictMonoOn f (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : x ∈ Ioi (0 : ℝ) := interior_Ioi (a := (0 : ℝ)) ▸ hx
  rw [(hd x hx').deriv]; exact hp x hx'

private lemma mobius_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) / (1 + r) ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < 1 + r := by linarith [hr.1]
  exact ⟨div_pos (by linarith [hr.2]) hp, (div_lt_one hp).2 (by linarith [hr.1])⟩

private lemma mobius_involutive {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - (1 - r) / (1 + r)) / (1 + (1 - r) / (1 + r)) = r := by
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  field_simp [hp]; ring

private lemma complModulus_mobius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    complModulus ((1 - t) / (1 + t)) = 2 * √t / (1 + t) := by
  have hp : 0 < 1 + t := by linarith [ht.1]
  rw [complModulus_def]
  have hid : 1 - ((1 - t) / (1 + t)) ^ 2 = (2 * √t / (1 + t)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, sq_sqrt ht.1.le]; field_simp [hp.ne']; ring
  rw [hid, sqrt_sq (div_nonneg (by positivity) hp.le)]

private lemma legendreKCompl_mobius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    legendreKCompl ((1 - t) / (1 + t)) = (1 + t) * legendreK t := by
  rw [legendreKCompl_def, complModulus_mobius ht,
    legendreK_two_mul_sqrt_div_one_add ht.1.le ht.2]

private lemma legendreEcCompl_mobius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl ((1 - t) / (1 + t)) =
      (2 * legendreEc t - (1 - t ^ 2) * legendreK t) / (1 + t) := by
  rw [legendreEcCompl_def, complModulus_mobius ht,
    legendreEc_two_mul_sqrt_div_one_add ht.1.le ht.2]

private lemma psiDen_mobius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl ((1 - t) / (1 + t)) -
        ((1 - t) / (1 + t)) * legendreKCompl ((1 - t) / (1 + t)) =
      2 * (legendreEc t - complModulus t ^ 2 * legendreK t) / (1 + t) := by
  have hp : 1 + t ≠ 0 := by linarith [ht.1]
  rw [legendreEcCompl_mobius ht, legendreKCompl_mobius ht, complModulus_sq_of_mem_Ioo ht]
  field_simp [hp]; ring

private lemma sub_complModulus_sq_mul_legendreK_ne_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    legendreEc t - complModulus t ^ 2 * legendreK t ≠ 0 := by
  have hb := (inv_sq_mul_legendreEc_sub_bounds ht).1
  rw [lt_div_iff₀ (sq_pos_of_pos ht.1)] at hb
  have hpos : 0 < π / 4 * t ^ 2 := mul_pos (by positivity) (sq_pos_of_pos ht.1)
  linarith

/-! ### 2. Derivative Formula ((3.2)), Theorem 3.1, and Inverse $\psi^{-1}$ -/

private noncomputable def psiDeriv (r : ℝ) : ℝ :=
  π / (1 - r ^ 2) * ((1 - r) / (legendreEcCompl r - r * legendreKCompl r)) ^ 2

/-- Derivative formula (3.2) for $\psi$ on $(0, 1)$:
$$\frac{d\psi}{dr} =
  \frac{\pi}{1 - r^2}\left(\frac{1 - r}{\mathcal{E}'(r) - r\mathcal{K}'(r)}\right)^2.$$ -/
theorem hasDerivAt_psi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt psi
      (π / (1 - r ^ 2) * ((1 - r) / (legendreEcCompl r - r * legendreKCompl r)) ^ 2) r := by
  have hden_ne : legendreEcCompl r - r * legendreKCompl r ≠ 0 := (psiDen_pos hr).ne'
  have hq : HasDerivAt (fun x : ℝ ↦
      (2 * (legendreEc x - (1 - x) * legendreK x)) / (legendreEcCompl x - x * legendreKCompl x))
      (((2 * (legendreEc r / (1 + r))) * (legendreEcCompl r - r * legendreKCompl r) -
          (2 * (legendreEc r - (1 - r) * legendreK r)) *
            (-(legendreKCompl r - legendreEcCompl r) / (1 + r))) /
        (legendreEcCompl r - r * legendreKCompl r) ^ 2) r :=
    ((hasDerivAt_psi_num hr).const_mul 2).div (hasDerivAt_psi_den hr) hden_ne
  rw [show psi = fun x : ℝ ↦
      (2 * (legendreEc x - (1 - x) * legendreK x)) / (legendreEcCompl x - x * legendreKCompl x)
    from funext psi_def]
  refine hq.congr_deriv ?_
  have hrel := legendre_relation hr.1 hr.2
  rw [← complModulus_def, ← legendreKCompl_def, ← legendreEcCompl_def] at hrel
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hm : 1 - r ≠ 0 := by linarith [hr.2]
  have hdiff : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [hdiff]
  field_simp [hp, hm, hden_ne]
  linear_combination 2 * (1 - r) * hrel

private lemma psiDeriv_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < psiDeriv r :=
  mul_pos (div_pos pi_pos (by nlinarith [hr.1, hr.2]))
    (sq_pos_of_pos (div_pos (by linarith [hr.2]) (psiDen_pos hr)))

private lemma strictMonoOn_psiDeriv : StrictMonoOn psiDeriv (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [psiDeriv, psiDeriv]
  have h1 : π / (1 - r ^ 2) < π / (1 - s ^ 2) :=
    div_lt_div_of_pos_left pi_pos (by nlinarith [hs.1, hs.2]) (by nlinarith [hr.1, hs.2])
  have hq_r : (1 - r) / (legendreEcCompl r - r * legendreKCompl r) =
      1 / ((legendreEcCompl r - r * legendreKCompl r) / (1 - r)) := by rw [one_div_div]
  have hq_s : (1 - s) / (legendreEcCompl s - s * legendreKCompl s) =
      1 / ((legendreEcCompl s - s * legendreKCompl s) / (1 - s)) := by rw [one_div_div]
  have h2 : ((1 - r) / (legendreEcCompl r - r * legendreKCompl r)) ^ 2 <
      ((1 - s) / (legendreEcCompl s - s * legendreKCompl s)) ^ 2 := by
    rw [hq_r, hq_s]
    have hinv : 1 / ((legendreEcCompl r - r * legendreKCompl r) / (1 - r)) <
        1 / ((legendreEcCompl s - s * legendreKCompl s) / (1 - s)) :=
      one_div_lt_one_div_of_lt (psiDen_div_one_sub_mem_Ioo hs).1
        (strictAntiOn_psiDen_div_one_sub hr hs hrs)
    exact (sq_lt_sq₀ (one_div_nonneg.2 (psiDen_div_one_sub_mem_Ioo hr).1.le)
      (one_div_nonneg.2 (psiDen_div_one_sub_mem_Ioo hs).1.le)).2 hinv
  exact mul_lt_mul'' h1 h2 (div_nonneg pi_pos.le (by nlinarith [hr.1, hr.2])) (sq_nonneg _)

/-- Theorem 3.1 (1): $\psi$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_psi : StrictMonoOn psi (Ioo 0 1) :=
  strictMonoOn_Ioo_of_deriv_pos (fun _ hr ↦ hasDerivAt_psi hr) (fun _ hr ↦ psiDeriv_pos hr)

/-- Theorem 3.1 (2): $\psi$ is strictly convex on $(0, 1)$. -/
theorem strictConvexOn_psi : StrictConvexOn ℝ (Ioo 0 1) psi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
    (fun r hr ↦ (hasDerivAt_psi hr).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  exact strictMonoOn_psiDeriv.congr fun r hr ↦ (hasDerivAt_psi hr).deriv.symm

/-- Theorem 3.1 (3): $\lim_{r \to 0^+} \psi(r) = 0$. -/
theorem tendsto_psi_nhdsGT_zero : Tendsto psi (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_psiNum_nhdsGT_zero.div tendsto_psiDen_nhdsGT_zero one_ne_zero).const_mul 2
  rw [zero_div, mul_zero] at h
  exact h.congr fun r ↦ by dsimp only [Pi.div_apply]; rw [psi_def, mul_div_assoc]

/-- Theorem 3.1 (4): $\lim_{r \to 1^-} \psi(r) = +\infty$. -/
theorem tendsto_psi_nhdsLT_one : Tendsto psi (𝓝[<] 1) atTop := by
  have hden : Tendsto (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_psiDen_nhdsLT_one, by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact psiDen_pos hr⟩
  have h := (tendsto_psiNum_nhdsLT_one.const_mul 2).pos_mul_atTop (by norm_num : (0 : ℝ) < 2 * 1)
    (tendsto_inv_nhdsGT_zero.comp hden)
  exact h.congr fun r ↦ by dsimp only [Function.comp_def]; rw [psi_def, div_eq_mul_inv]

/-- Theorem 3.1 (5): $\psi(r) / r$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_psi_div_self : StrictMonoOn (fun r : ℝ ↦ psi r / r) (Ioo 0 1) := by
  have h := mlr_strictMonoOn_left_Ioo zero_lt_one (fun r hr ↦ hasDerivAt_psi hr)
    (fun r _ ↦ hasDerivAt_id r) (fun _ _ ↦ one_ne_zero) tendsto_psi_nhdsGT_zero
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by simpa [div_one] using (show StrictMonoOn (fun r : ℝ ↦
      π / (1 - r ^ 2) * ((1 - r) / (legendreEcCompl r - r * legendreKCompl r)) ^ 2) (Ioo 0 1) from
      strictMonoOn_psiDeriv))
  simpa only [sub_zero, id_eq] using h

private lemma existsUnique_psi_eq {y : ℝ} (hy : 0 < y) :
    ∃! r ∈ Ioo (0 : ℝ) 1, psi r = y := by
  have ha_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), psi r < y :=
    (tendsto_order.1 tendsto_psi_nhdsGT_zero).2 y hy
  obtain ⟨a, ha_lt, ha_mem⟩ := (ha_ev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hb_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), y < psi r :=
    (tendsto_atTop.1 tendsto_psi_nhdsLT_one (y + 1)).mono fun _ h ↦ by linarith
  obtain ⟨b, hb_gt, hb_mem⟩ := (hb_ev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hab : a < b := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hba
    · linarith
    · linarith [strictMonoOn_psi hb_mem ha_mem hba]
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  obtain ⟨r, hr_cc, hr_eq⟩ := intermediate_value_Icc hab.le
    (fun x hx ↦ (hasDerivAt_psi (hsub hx)).continuousAt.continuousWithinAt) ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨r, ⟨hsub hr_cc, hr_eq⟩, fun s ⟨hs_ioo, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · linarith [strictMonoOn_psi hs_ioo (hsub hr_cc) hlt]
  · rfl
  · linarith [strictMonoOn_psi (hsub hr_cc) hs_ioo hgt]

/-- The inverse function $\psi^{-1} : (0, \infty) \to (0, 1)$ of $\psi$. -/
@[expose] noncomputable def psiInv (y : ℝ) : ℝ :=
  Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ psi r = y)

/-- Definitional expansion of `psiInv`. -/
theorem psiInv_def (y : ℝ) :
    psiInv y = Classical.epsilon (fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ psi r = y) := rfl

/-- Membership $\psi^{-1}(y) \in (0, 1)$ for every $y > 0$. -/
theorem psiInv_mem_Ioo {y : ℝ} (hy : 0 < y) : psiInv y ∈ Ioo (0 : ℝ) 1 :=
  (Classical.epsilon_spec (existsUnique_psi_eq hy).exists).1

/-- Right-inverse identity $\psi(\psi^{-1}(y)) = y$ for $y > 0$. -/
theorem psi_psiInv {y : ℝ} (hy : 0 < y) : psi (psiInv y) = y :=
  (Classical.epsilon_spec (existsUnique_psi_eq hy).exists).2

/-- Left-inverse identity $\psi^{-1}(\psi(r)) = r$ for $r \in (0, 1)$. -/
theorem psiInv_psi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : psiInv (psi r) = r := by
  have hy := psi_pos hr
  exact (existsUnique_psi_eq hy).unique ⟨psiInv_mem_Ioo hy, psi_psiInv hy⟩ ⟨hr, rfl⟩

/-- Strict monotonicity of $\psi^{-1}$ on $(0, \infty)$. -/
theorem strictMonoOn_psiInv : StrictMonoOn psiInv (Ioi 0) := by
  intro x hx y hy hxy
  by_contra h; push Not at h
  rcases eq_or_lt_of_le h with heq | hlt
  · have := congrArg psi heq; rw [psi_psiInv hy, psi_psiInv hx] at this; linarith
  · have := strictMonoOn_psi (psiInv_mem_Ioo hy) (psiInv_mem_Ioo hx) hlt
    rw [psi_psiInv hy, psi_psiInv hx] at this; linarith

/-- Continuity of $\psi^{-1}$ on $(0, \infty)$. -/
theorem continuousOn_psiInv : ContinuousOn psiInv (Ioi 0) := by
  intro y hy
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set r := psiInv y
  have hr := psiInv_mem_Ioo hy
  set a := (max 0 (r - ε) + r) / 2
  set b := (r + min 1 (r + ε)) / 2
  have ha : a ∈ Ioo (0 : ℝ) r := by
    dsimp [a]; exact ⟨by linarith [le_max_left 0 (r - ε), hr.1],
      by linarith [max_lt hr.1 (by linarith : r - ε < r)]⟩
  have hb : b ∈ Ioo r 1 := by
    dsimp [b]; exact ⟨by linarith [lt_min hr.2 (by linarith : r < r + ε)],
      by linarith [min_le_left (1 : ℝ) (r + ε), hr.2]⟩
  have ha_ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hr.2⟩
  have hb_ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hb.1, hb.2⟩
  have hpa : psi a < y := by rw [← psi_psiInv hy]; exact strictMonoOn_psi ha_ioo hr ha.2
  have hpb : y < psi b := by rw [← psi_psiInv hy]; exact strictMonoOn_psi hr hb_ioo hb.1
  refine ⟨min (y - psi a) (psi b - y), lt_min (sub_pos.2 hpa) (sub_pos.2 hpb), fun z hz hzy ↦ ?_⟩
  rw [Real.dist_eq] at hzy ⊢
  have hza : psi a < z := by linarith [(abs_lt.1 hzy).1, min_le_left (y - psi a) (psi b - y)]
  have hzb : z < psi b := by linarith [(abs_lt.1 hzy).2, min_le_right (y - psi a) (psi b - y)]
  have hlo : a < psiInv z := by
    rw [← psiInv_psi ha_ioo]; exact strictMonoOn_psiInv (psi_pos ha_ioo) hz hza
  have hhi : psiInv z < b := by
    rw [← psiInv_psi hb_ioo]; exact strictMonoOn_psiInv hz (psi_pos hb_ioo) hzb
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [le_max_right 0 (r - ε), ha.1, show a = (max 0 (r - ε) + r) / 2 from rfl]
  · linarith [min_le_right (1 : ℝ) (r + ε), hb.2, show b = (r + min 1 (r + ε)) / 2 from rfl]

/-- Right limit $\lim_{y \to 0^+} \psi^{-1}(y) = 0$. -/
theorem tendsto_psiInv_nhdsGT_zero : Tendsto psiInv (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases le_or_gt 1 ε with h1 | h1
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have hyr := psiInv_mem_Ioo hy
    rw [Real.dist_eq, sub_zero, abs_of_pos hyr.1]; linarith [hyr.2]
  · have hε_ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε, h1⟩
    refine ⟨psi ε, psi_pos hε_ioo, fun y hy hdist ↦ ?_⟩
    have hy_lt : y < psi ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy] at hdist; exact hdist
    have hlt : psiInv y < ε := by
      rw [← psiInv_psi hε_ioo]; exact strictMonoOn_psiInv hy (psi_pos hε_ioo) hy_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (psiInv_mem_Ioo hy).1]; exact hlt

/-- Limit at infinity $\lim_{y \to +\infty} \psi^{-1}(y) = 1$. -/
theorem tendsto_psiInv_atTop : Tendsto psiInv atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases le_or_gt 1 ε with h1 | h1
  · refine ⟨1, fun y hy ↦ ?_⟩
    have hyr := psiInv_mem_Ioo (by linarith : (0 : ℝ) < y)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hyr.2)]; linarith [hyr.1]
  · have hε_ioo : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨psi (1 - ε) + 1, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := by linarith [psi_pos hε_ioo]
    have hgt : 1 - ε < psiInv y := by
      rw [← psiInv_psi hε_ioo]
      exact strictMonoOn_psiInv (psi_pos hε_ioo) hy_pos (by linarith)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (psiInv_mem_Ioo hy_pos).2)]; linarith

/-- Derivative of $\psi^{-1}$ on $(0, \infty)$:
$(\psi^{-1})'(y) = (\psi'(\psi^{-1}(y)))^{-1}$. -/
theorem hasDerivAt_psiInv {y : ℝ} (hy : 0 < y) :
    HasDerivAt psiInv
      ((π / (1 - psiInv y ^ 2) *
        ((1 - psiInv y) /
          (legendreEcCompl (psiInv y) - psiInv y * legendreKCompl (psiInv y))) ^ 2)⁻¹)
      y := by
  have hr := psiInv_mem_Ioo hy
  have hcont : ContinuousAt psiInv y := continuousOn_psiInv.continuousAt (Ioi_mem_nhds hy)
  have hright : ∀ᶠ z in 𝓝 y, psi (psiInv z) = z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz; exact psi_psiInv hz
  exact HasDerivAt.of_local_left_inverse hcont (hasDerivAt_psi hr) (psiDeriv_pos hr).ne' hright

/-- Special value $\psi^{-1}(1) = 3 - 2\sqrt{2}$. -/
theorem psiInv_one : psiInv 1 = 3 - 2 * √2 := by
  have hsqrt2 : 1 < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hmem : 3 - 2 * √2 ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by linarith⟩
  rw [← psi_three_sub_two_mul_sqrt_two]
  exact psiInv_psi hmem

/-- Reciprocal identity for $\psi^{-1}$: for $y > 0$,
$\psi^{-1}(y^{-1}) = \left(\frac{1 - \sqrt{\psi^{-1}(y)}}{1 + \sqrt{\psi^{-1}(y)}}\right)^2$. -/
theorem psiInv_inv {y : ℝ} (hy : 0 < y) :
    psiInv y⁻¹ = ((1 - √(psiInv y)) / (1 + √(psiInv y))) ^ 2 := by
  set r := psiInv y
  have hr := psiInv_mem_Ioo hy
  have hs : √r ∈ Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.2 hr.1, (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])⟩
  have hmob : ((1 - √r) / (1 + √r)) ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    have hm := mobius_mem_Ioo hs
    exact ⟨sq_pos_of_pos hm.1, by nlinarith [hm.1, hm.2]⟩
  have hinv : psi (((1 - √r) / (1 + √r)) ^ 2) = y⁻¹ := by
    rw [← inv_psi_eq_psi_mobius_sqrt hr, psi_psiInv hy]
  rw [← hinv]
  exact psiInv_psi hmob

/-! ### 3. Theorem 1.8 and Corollaries 3.5 and 3.6 -/

private lemma one_sub_sqrt_sq_mul_psi_div_self_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - √r) ^ 2 * psi r / r =
      2 * ((legendreEc r - (1 - r) * legendreK r) / r) *
        ((1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r)) := by
  rw [psi_def]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hden : legendreEcCompl r - r * legendreKCompl r ≠ 0 := (psiDen_pos hr).ne'
  field_simp [hr_ne, hden]

/-- Theorem 1.8 (1): $(1 - \sqrt{r})^2 \psi(r) / r$ is strictly decreasing on
$(0, 1)$. -/
theorem strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self :
    StrictAntiOn (fun r : ℝ ↦ (1 - √r) ^ 2 * psi r / r) (Ioo 0 1) := by
  intro r hr s hs hrs
  dsimp only
  rw [one_sub_sqrt_sq_mul_psi_div_self_eq hr, one_sub_sqrt_sq_mul_psi_div_self_eq hs]
  have has_pos : 0 < (legendreEc s - (1 - s) * legendreK s) / s :=
    zero_lt_one.trans (psiNum_div_self_mem_Ioo hs).1
  have hbs_pos : 0 < (1 - √s) ^ 2 / (legendreEcCompl s - s * legendreKCompl s) :=
    lt_trans (by positivity) (one_sub_sqrt_sq_div_psiDen_mem_Ioo hs).1
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left (strictAntiOn_psiNum_div_self hr hs hrs) two_pos)
    (strictAntiOn_one_sub_sqrt_sq_div_psiDen hr hs hrs) (mul_pos two_pos has_pos).le hbs_pos.le

/-- Theorem 1.8 (2): $\lim_{r \to 0^+} (1 - \sqrt{r})^2 \psi(r) / r = \pi$. -/
theorem tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (1 - √r) ^ 2 * psi r / r) (𝓝[>] 0) (𝓝 π) := by
  have h := (tendsto_psiNum_div_self_nhdsGT_zero.const_mul 2).mul
    tendsto_one_sub_sqrt_sq_div_psiDen_nhdsGT_zero
  rw [show 2 * (π / 2) * 1 = π by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (one_sub_sqrt_sq_mul_psi_div_self_eq hr).symm

/-- Theorem 1.8 (3): $\lim_{r \to 1^-} (1 - \sqrt{r})^2 \psi(r) / r = 4 / \pi$. -/
theorem tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - √r) ^ 2 * psi r / r) (𝓝[<] 1) (𝓝 (4 / π)) := by
  have h := (tendsto_psiNum_div_self_nhdsLT_one.const_mul 2).mul
    tendsto_one_sub_sqrt_sq_div_psiDen_nhdsLT_one
  rw [show 2 * (1 : ℝ) * (2 / π) = 4 / π by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (one_sub_sqrt_sq_mul_psi_div_self_eq hr).symm

/-- Two-sided range $(1 - \sqrt{r})^2 \psi(r) / r \in (4/\pi, \pi)$ for $r \in (0, 1)$. -/
theorem one_sub_sqrt_sq_mul_psi_div_self_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - √r) ^ 2 * psi r / r ∈ Ioo (4 / π) π := by
  have hmid_hi : (r + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmid_lo : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  have hlt_hi : (1 - √((r + 1) / 2)) ^ 2 * psi ((r + 1) / 2) / ((r + 1) / 2) <
      (1 - √r) ^ 2 * psi r / r :=
    strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self hr hmid_hi (by linarith [hr.2])
  have hlt_lo : (1 - √r) ^ 2 * psi r / r <
      (1 - √(r / 2)) ^ 2 * psi (r / 2) / (r / 2) :=
    strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self hmid_lo hr (by linarith [hr.1])
  have hge : 4 / π ≤ (1 - √((r + 1) / 2)) ^ 2 * psi ((r + 1) / 2) / ((r + 1) / 2) := by
    refine le_of_tendsto tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsLT_one ?_
    filter_upwards [Ioo_mem_nhdsLT hmid_hi.2] with t ht
    exact (strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self
      hmid_hi ⟨by linarith [hmid_hi.1, ht.1], ht.2⟩ ht.1).le
  have hle : (1 - √(r / 2)) ^ 2 * psi (r / 2) / (r / 2) ≤ π := by
    refine ge_of_tendsto tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hmid_lo.1] with t ht
    exact (strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self
      ⟨ht.1, ht.2.trans hmid_lo.2⟩ hmid_lo ht.2).le
  exact ⟨lt_of_le_of_lt hge hlt_hi, lt_of_lt_of_le hlt_lo hle⟩

/-- Lower bound of Theorem 1.8: for $r \in (0, 1)$,
$\frac{4 r}{\pi (1 - \sqrt{r})^2} < \psi(r)$. -/
theorem four_mul_div_pi_mul_one_sub_sqrt_sq_lt_psi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    4 * r / (π * (1 - √r) ^ 2) < psi r := by
  have hb := (one_sub_sqrt_sq_mul_psi_div_self_mem_Ioo hr).1
  have hsqrt : √r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])
  have h1s : 0 < (1 - √r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_lt_div_iff₀ pi_pos hr.1] at hb; rw [div_lt_iff₀ (mul_pos pi_pos h1s)]; nlinarith

/-- Upper bound of Theorem 1.8: for $r \in (0, 1)$,
$\psi(r) < \frac{\pi r}{(1 - \sqrt{r})^2}$. -/
theorem psi_lt_pi_mul_div_one_sub_sqrt_sq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi r < π * r / (1 - √r) ^ 2 := by
  have hb := (one_sub_sqrt_sq_mul_psi_div_self_mem_Ioo hr).2
  have hsqrt : √r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])
  rw [div_lt_iff₀ hr.1] at hb; rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]; linarith

/-- Lower range bound for $\psi(r) / r$ on $(0, 1)$: $\pi < \psi(r) / r$ for all $r \in (0, 1)$
(sharp repair of the image claim in Theorem 3.1). -/
theorem pi_lt_psi_div_self {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : π < psi r / r := by
  have hadv := pi_mul_div_one_sub_sq_lt_psi hr
  have h1r_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith [hr.2])
  have h1r_lt : (1 - r) ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  rw [div_lt_iff₀ h1r_pos] at hadv
  rw [lt_div_iff₀ hr.1]
  nlinarith [psi_pos hr]

/-- Right endpoint limit of $\psi(r) / r$ at $0^+$: $\lim_{r \to 0^+} \psi(r) / r = \pi$. -/
theorem tendsto_psi_div_self_nhdsGT_zero : Tendsto (fun r : ℝ ↦ psi r / r) (𝓝[>] 0) (𝓝 π) := by
  have hlo : Tendsto (fun r : ℝ ↦ π / (1 - r) ^ 2) (𝓝[>] 0) (𝓝 π) := by
    have hc : ContinuousAt (fun r : ℝ ↦ π / (1 - r) ^ 2) 0 :=
      continuousAt_const.div ((continuous_const.sub continuous_id).pow 2).continuousAt
        (by norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hhi : Tendsto (fun r : ℝ ↦ π / (1 - √r) ^ 2) (𝓝[>] 0) (𝓝 π) := by
    have hc : ContinuousAt (fun r : ℝ ↦ π / (1 - √r) ^ 2) 0 :=
      continuousAt_const.div ((continuous_const.sub continuous_sqrt).pow 2).continuousAt
        (by norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hadv := pi_mul_div_one_sub_sq_lt_psi hr
    have h1r_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith [hr.2])
    rw [div_le_div_iff₀ h1r_pos hr.1]
    rw [div_lt_iff₀ h1r_pos] at hadv
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hub := psi_lt_pi_mul_div_one_sub_sqrt_sq hr
    have hsqrt : √r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])
    have h1s_pos : 0 < (1 - √r) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_div_iff₀ hr.1 h1s_pos]
    rw [lt_div_iff₀ h1s_pos] at hub
    linarith

/-- Left endpoint limit of $\psi(r) / r$ at $1^-$: $\lim_{r \to 1^-} \psi(r) / r = +\infty$. -/
theorem tendsto_psi_div_self_nhdsLT_one : Tendsto (fun r : ℝ ↦ psi r / r) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ tendsto_psi_nhdsLT_one
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (le_div_iff₀ hr.1).2 (mul_le_of_le_one_right (psi_pos hr).le hr.2.le)

/-- Exact image characterization for Theorem 3.1: $\psi(r)/r$ maps $(0, 1)$ onto
$(\pi, \infty)$. -/
theorem surjOn_psi_div_self_Ioi_pi : Set.SurjOn (fun r : ℝ ↦ psi r / r) (Ioo 0 1) (Ioi π) := by
  intro y hy
  have ha_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), psi r / r < y :=
    (tendsto_order.1 tendsto_psi_div_self_nhdsGT_zero).2 y hy
  obtain ⟨a, ha_lt, ha_mem⟩ := (ha_ev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hb_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), y < psi r / r :=
    (tendsto_atTop.1 tendsto_psi_div_self_nhdsLT_one (y + 1)).mono fun _ h ↦ by linarith
  obtain ⟨b, hb_gt, hb_mem⟩ := (hb_ev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hab : a < b := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hba
    · linarith
    · linarith [strictMonoOn_psi_div_self hb_mem ha_mem hba]
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ psi r / r) (Icc a b) := fun x hx ↦
    ((hasDerivAt_psi (hsub hx)).continuousAt.div continuousAt_id
      (hsub hx).1.ne').continuousWithinAt
  obtain ⟨r, hr_cc, hr_eq⟩ := intermediate_value_Icc hab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨r, hsub hr_cc, hr_eq⟩

/-- Counterexample witness at $y = 1 \in (0, \infty)$ disproving surjectivity of $\psi(r) / r$ from
$(0, 1)$ onto $(0, \infty)$: $\psi(r) / r \neq 1$ for every $r \in (0, 1)$. -/
theorem counterexample_psi_div_self_ne_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : psi r / r ≠ 1 := by
  have hpi : π < psi r / r := pi_lt_psi_div_self hr
  have hpi2 : (2 : ℝ) ≤ π := Real.two_le_pi
  linarith

/-- Non-surjectivity of $\psi(r)/r$ from $(0, 1)$ onto $(0, \infty)$, refuting the stated codomain
$(0, \infty)$ in Theorem 3.1. -/
theorem not_surjOn_psi_div_self_Ioi_zero :
    ¬ Set.SurjOn (fun r : ℝ ↦ psi r / r) (Ioo 0 1) (Ioi 0) := by
  intro hsurj
  obtain ⟨r, hr, hr_eq⟩ := hsurj (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
  exact counterexample_psi_div_self_ne_one hr hr_eq

private lemma hasDerivAt_artanh_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh ((1 - u ^ 2)⁻¹) u := by
  have heq : Real.artanh =ᶠ[𝓝 u] fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id' u).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by simpa using (hasDerivAt_id' u).const_sub 1
  have hq : (1 + u) / (1 - u) ≠ 0 := (div_pos (by linarith [hu.1]) (by linarith [hu.2])).ne'
  refine (((h1.div h2 (by linarith [hu.2])).log hq).const_mul (1 / 2)
    |>.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Pi.div_apply]
  have hp : 1 + u ≠ 0 := by linarith [hu.1]
  have hm : 1 - u ≠ 0 := by linarith [hu.2]
  have h1u : 1 - u ^ 2 ≠ 0 := by
    have : 0 < (1 - u) * (1 + u) := mul_pos (by linarith [hu.2]) (by linarith [hu.1])
    linarith
  field_simp [hp, hm, h1u]; ring

private lemma strictMonoOn_artanh_div_self :
    StrictMonoOn (fun u : ℝ ↦ Real.artanh u / u) (Ioo 0 1) := by
  have hart0 : Tendsto Real.artanh (𝓝[>] 0) (𝓝 0) := by
    have h :=
      (hasDerivAt_artanh_of_mem_Ioo ⟨by norm_num, zero_lt_one⟩).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.artanh_zero] at h
  have h := mlr_strictMonoOn_left_Ioo zero_lt_one
    (fun u hu ↦ hasDerivAt_artanh_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩)
    (fun u _ ↦ hasDerivAt_id u) (fun _ _ ↦ one_ne_zero) hart0
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    (fun u hu v hv huv ↦ by
      simp only [div_one]
      have hu1 : 0 < 1 - u ^ 2 := by
        have := mul_pos (sub_pos.2 hu.2) (add_pos zero_lt_one hu.1); linarith
      have hv1 : 0 < 1 - v ^ 2 := by
        have := mul_pos (sub_pos.2 hv.2) (add_pos zero_lt_one hv.1); linarith
      have huv1 : 1 - v ^ 2 < 1 - u ^ 2 := by
        have := mul_pos (sub_pos.2 huv) (add_pos hv.1 hu.1); linarith
      exact (inv_lt_inv₀ hu1 hv1).2 huv1)
  simpa only [sub_zero, id_eq] using h

private lemma tendsto_artanh_div_self_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ Real.artanh u / u) (𝓝[>] 0) (𝓝 1) := by
  have hd0 : HasDerivAt Real.artanh 1 0 := by
    simpa using hasDerivAt_artanh_of_mem_Ioo ⟨by norm_num, zero_lt_one⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
    (nhdsWithin_mono _ (fun (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hu))).congr fun u ↦ ?_
  rw [slope_def_field]; simp [Real.artanh_zero]

private lemma tendsto_artanh_div_self_nhdsLT_one :
    Tendsto (fun u : ℝ ↦ Real.artanh u / u) (𝓝[<] 1) atTop := by
  have h1m0 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 1) (𝓝 0) := by
    simpa only [id_eq, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
  have h1m : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1m0.mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu; exact sub_pos.2 hu.2⟩
  have h1p0 : Tendsto (fun u : ℝ ↦ 1 + u) (𝓝 1) (𝓝 2) := by
    simpa only [id_eq, one_add_one_eq_two] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (1 : ℝ)))
  have hq : Tendsto (fun u : ℝ ↦ (1 + u) / (1 - u)) (𝓝[<] 1) atTop :=
    ((h1p0.mono_left nhdsWithin_le_nhds).pos_mul_atTop two_pos
      (tendsto_inv_nhdsGT_zero.comp h1m)).congr fun u ↦ by
      dsimp only [Function.comp_def]; rw [div_eq_mul_inv]
  have hart : Tendsto Real.artanh (𝓝[<] 1) atTop := by
    refine (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp hq)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (Real.artanh_eq_half_log ⟨by linarith [hu.1], hu.2.le⟩).symm
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[<] 1) (𝓝 1) := by
    simpa using
      ((continuous_id (X := ℝ)).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)) |>.inv₀
        one_ne_zero
  exact (Filter.Tendsto.pos_mul_atTop one_pos hinv hart).congr fun u ↦ by
    rw [div_eq_mul_inv, mul_comm]

private lemma artanh_div_self_gt_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    1 < Real.artanh u / u := by
  have hmid : u / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩
  have hlt : Real.artanh (u / 2) / (u / 2) < Real.artanh u / u :=
    strictMonoOn_artanh_div_self hmid hu (by linarith [hu.1])
  have hge : 1 ≤ Real.artanh (u / 2) / (u / 2) := by
    refine le_of_tendsto tendsto_artanh_div_self_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hmid.1] with t ht
    exact (strictMonoOn_artanh_div_self ⟨ht.1, ht.2.trans hmid.2⟩ hmid ht.2).le
  exact lt_of_le_of_lt hge hlt

private lemma one_sub_sqrt_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 - √r ∈ Ioo (0 : ℝ) 1 := by
  have hs : √r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])
  exact ⟨by linarith, by linarith [sqrt_pos.2 hr.1]⟩

/-- Corollary 3.5 (1): $(1 - \sqrt{r})\mathrm{artanh}(1 - \sqrt{r})\psi(r)/r$ is strictly
decreasing on $(0, 1)$. -/
theorem strictAntiOn_one_sub_sqrt_mul_artanh_mul_psi_div_self :
    StrictAntiOn (fun r : ℝ ↦ (1 - √r) * Real.artanh (1 - √r) * psi r / r) (Ioo 0 1) := by
  intro r hr s hs hrs
  have h1r := one_sub_sqrt_mem_Ioo hr
  have h1s := one_sub_sqrt_mem_Ioo hs
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (1 - √t) * Real.artanh (1 - √t) * psi t / t =
        ((1 - √t) ^ 2 * psi t / t) * (Real.artanh (1 - √t) / (1 - √t)) := by
    field_simp [ht.1.ne', (one_sub_sqrt_mem_Ioo ht).1.ne']
  dsimp only; rw [heq r hr, heq s hs]
  exact mul_lt_mul'' (strictAntiOn_one_sub_sqrt_sq_mul_psi_div_self hr hs hrs)
    (strictMonoOn_artanh_div_self h1s h1r (sub_lt_sub_left (Real.sqrt_lt_sqrt hr.1.le hrs) 1))
    (lt_trans (by positivity) (one_sub_sqrt_sq_mul_psi_div_self_mem_Ioo hs).1).le
    (zero_lt_one.trans (artanh_div_self_gt_one h1s)).le

/-- Corollary 3.5 (2):
$\lim_{r \to 0^+} (1 - \sqrt{r})\mathrm{artanh}(1 - \sqrt{r})\psi(r)/r = +\infty$. -/
theorem tendsto_one_sub_sqrt_mul_artanh_mul_psi_div_self_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (1 - √r) * Real.artanh (1 - √r) * psi r / r) (𝓝[>] 0) atTop := by
  have h1s0 : Tendsto (fun r : ℝ ↦ 1 - √r) (𝓝 0) (𝓝 1) := by
    simpa only [Real.sqrt_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (continuous_sqrt.tendsto 0)
  have h1s : Tendsto (fun r : ℝ ↦ 1 - √r) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨h1s0.mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr; exact (one_sub_sqrt_mem_Ioo hr).2⟩
  refine (Filter.Tendsto.pos_mul_atTop pi_pos tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsGT_zero
    (tendsto_artanh_div_self_nhdsLT_one.comp h1s)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  dsimp only [Function.comp_def]; field_simp [hr.1.ne', (one_sub_sqrt_mem_Ioo hr).1.ne']

/-- Corollary 3.5 (3):
$\lim_{r \to 1^-} (1 - \sqrt{r})\mathrm{artanh}(1 - \sqrt{r})\psi(r)/r = 4 / \pi$. -/
theorem tendsto_one_sub_sqrt_mul_artanh_mul_psi_div_self_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - √r) * Real.artanh (1 - √r) * psi r / r) (𝓝[<] 1) (𝓝 (4 / π)) := by
  have h1s0 : Tendsto (fun r : ℝ ↦ 1 - √r) (𝓝 1) (𝓝 0) := by
    simpa only [Real.sqrt_one, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (continuous_sqrt.tendsto 1)
  have h1s : Tendsto (fun r : ℝ ↦ 1 - √r) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1s0.mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (one_sub_sqrt_mem_Ioo hr).1⟩
  have hprod := tendsto_one_sub_sqrt_sq_mul_psi_div_self_nhdsLT_one.mul
    (tendsto_artanh_div_self_nhdsGT_zero.comp h1s)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [Function.comp_def]; field_simp [hr.1.ne', (one_sub_sqrt_mem_Ioo hr).1.ne']

/-- Corollary 3.6 (1): lower bound combining (1.6) and Theorem 1.8 on
$(0, 1)$. -/
theorem max_lower_bounds_lt_psi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    max (π * r / (1 - r) ^ 2) (4 * r / (π * (1 - √r) ^ 2)) < psi r :=
  max_lt (pi_mul_div_one_sub_sq_lt_psi hr) (four_mul_div_pi_mul_one_sub_sqrt_sq_lt_psi hr)

/-- Corollary 3.6 (2): upper bound combining (1.6) and Theorem 1.8 on
$(0, 1)$. -/
theorem psi_lt_min_upper_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi r < min (16 * r / (π * (1 - r) ^ 2)) (π * r / (1 - √r) ^ 2) :=
  lt_min (psi_lt_sixteen_mul_div_pi_mul_one_sub_sq hr) (psi_lt_pi_mul_div_one_sub_sqrt_sq hr)

/-! ### 4. Theorem 1.9, Display (1.10), and Remark 3.7 -/

private lemma inv_cosh_mem_Ioo {x : ℝ} (hx : 0 < x) : 1 / Real.cosh x ∈ Ioo (0 : ℝ) 1 := by
  have hc : 1 < Real.cosh x := Real.one_lt_cosh.mpr hx.ne'
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).2 hc⟩

private lemma complModulus_inv_cosh {x : ℝ} (hx : 0 < x) :
    complModulus (1 / Real.cosh x) = Real.sinh x / Real.cosh x := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hs : 0 ≤ Real.sinh x := (Real.sinh_nonneg_iff).2 hx.le
  rw [complModulus_def]
  have hid : 1 - (1 / Real.cosh x) ^ 2 = (Real.sinh x / Real.cosh x) ^ 2 := by
    have hch := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc.ne']
    linear_combination hch
  rw [hid, sqrt_sq (div_nonneg hs hc.le)]

private noncomputable def mythm3Aux (r : ℝ) : ℝ :=
  r * complModulus r * (1 - r) / ((1 + r) * (legendreEcCompl r - r * legendreKCompl r) ^ 2)

private lemma mythm3Aux_mobius {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mythm3Aux ((1 - t) / (1 + t)) =
      ((1 - t) / 2) * (t ^ (-5 / 2 : ℝ) /
        ((legendreEc t - complModulus t ^ 2 * legendreK t) / t ^ 2) ^ 2) := by
  have hp_t : 0 < 1 + t := by linarith [ht.1]
  have h1m : 1 - (1 - t) / (1 + t) = 2 * t / (1 + t) := by field_simp [hp_t.ne']; ring
  have h1p : 1 + (1 - t) / (1 + t) = 2 / (1 + t) := by field_simp [hp_t.ne']; ring
  have hsub_ne := sub_complModulus_sq_mul_legendreK_ne_zero ht
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hrpow : t ^ (-5 / 2 : ℝ) = t * √t / t ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 ht_ne)]
    have h4 : (t : ℝ) ^ 4 = t ^ (4 : ℝ) := by norm_cast
    rw [h4, ← rpow_add ht.1, show (-5 / 2 : ℝ) + 4 = 1 + 1 / 2 by norm_num, rpow_add ht.1,
      rpow_one, ← sqrt_eq_rpow]
  rw [mythm3Aux, h1m, h1p, complModulus_mobius ht, psiDen_mobius ht, hrpow]
  field_simp [hp_t.ne', hsub_ne, ht_ne]

private lemma strictMonoOn_mythm3Aux : StrictMonoOn mythm3Aux (Ioo 0 1) := by
  intro r hr s hs hrs
  set tr := (1 - r) / (1 + r)
  set ts := (1 - s) / (1 + s)
  have htr : tr ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hts : ts ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hs
  have hts_lt : ts < tr := by
    dsimp [ts, tr]; rw [div_lt_div_iff₀ (by linarith [hs.1]) (by linarith [hr.1])]; nlinarith
  have hrr : (1 - tr) / (1 + tr) = r := mobius_involutive hr
  have hss : (1 - ts) / (1 + ts) = s := mobius_involutive hs
  rw [← hrr, ← hss, mythm3Aux_mobius htr, mythm3Aux_mobius hts]
  have hp1 : 0 ≤ (legendreEc ts - complModulus ts ^ 2 * legendreK ts) / ts ^ 2 :=
    le_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hts).1.le
  have hp2 : 0 ≤ (legendreEc tr - complModulus tr ^ 2 * legendreK tr) / tr ^ 2 :=
    le_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds htr).1.le
  have hD := (sq_lt_sq₀ hp1 hp2).2 (strictMonoOn_inv_sq_mul_legendreEc_sub hts htr hts_lt)
  have hD_pos : 0 < ((legendreEc ts - complModulus ts ^ 2 * legendreK ts) / ts ^ 2) ^ 2 :=
    sq_pos_of_pos (lt_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hts).1)
  have hfrac := div_lt_div₀ (rpow_lt_rpow_of_neg hts.1 hts_lt (show (-5 / 2 : ℝ) < 0 by norm_num))
    hD.le (rpow_nonneg hts.1.le _) hD_pos
  have hA : (1 - tr) / 2 < (1 - ts) / 2 := by dsimp [tr, ts] at hts_lt ⊢; linarith
  exact mul_lt_mul'' hA hfrac (div_nonneg (by linarith [htr.2]) zero_le_two)
    (div_nonneg (rpow_nonneg htr.1.le (-5 / 2 : ℝ)) (sq_nonneg _))

private lemma hasDerivAt_psi_inv_cosh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ psi (1 / Real.cosh t)) (-π * mythm3Aux (1 / Real.cosh x)) x := by
  have hr := inv_cosh_mem_Ioo hx
  have hc_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh t) (-Real.sinh x / Real.cosh x ^ 2) x := by
    rw [show (fun t : ℝ ↦ 1 / Real.cosh t) = (Real.cosh)⁻¹ from funext fun _ ↦ one_div _]
    exact (Real.hasDerivAt_cosh x).inv hc_ne
  have hd := (hasDerivAt_psi hr).comp x hinv
  dsimp only [Function.comp_def] at hd
  refine hd.congr_deriv ?_
  have hcomp := complModulus_inv_cosh hx
  have hcsq : complModulus (1 / Real.cosh x) ^ 2 = 1 - (1 / Real.cosh x) ^ 2 :=
    complModulus_sq_of_mem_Ioo hr
  have h1r2 : 1 - (1 / Real.cosh x) ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have h1pr : 1 + 1 / Real.cosh x ≠ 0 := by linarith [hr.1]
  have hden : legendreEcCompl (1 / Real.cosh x) -
      1 / Real.cosh x * legendreKCompl (1 / Real.cosh x) ≠ 0 := (psiDen_pos hr).ne'
  have hcr_ne : complModulus (1 / Real.cosh x) ≠ 0 := (complModulus_pos_of_mem_Ioo hr).ne'
  rw [mythm3Aux, ← hcsq]
  have hsinh : Real.sinh x / Real.cosh x ^ 2 =
      (1 / Real.cosh x) * complModulus (1 / Real.cosh x) := by
    rw [hcomp]; field_simp [hc_ne]
  rw [show -Real.sinh x / Real.cosh x ^ 2 = -(Real.sinh x / Real.cosh x ^ 2) by ring, hsinh]
  set r := 1 / Real.cosh x
  clear_value r
  field_simp [h1r2, h1pr, hden, hcr_ne]
  have hfac : complModulus r ^ 2 = (1 - r) * (1 + r) := by rw [hcsq]; ring
  rw [hfac]; ring

/-- Theorem 1.9 (1): $x \mapsto \psi(1 / \cosh x)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_psi_inv_cosh :
    StrictAntiOn (fun x : ℝ ↦ psi (1 / Real.cosh x)) (Ioi 0) := by
  intro x hx y hy hxy
  have hc : Real.cosh x < Real.cosh y :=
    Real.cosh_lt_cosh.2 (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy)
  exact strictMonoOn_psi (inv_cosh_mem_Ioo hy) (inv_cosh_mem_Ioo hx)
    (one_div_lt_one_div_of_lt (Real.cosh_pos x) hc)

/-- Theorem 1.9 (2): $x \mapsto \psi(1 / \cosh x)$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_psi_inv_cosh :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ psi (1 / Real.cosh x)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_psi_inv_cosh hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_psi_inv_cosh hx).deriv, (hasDerivAt_psi_inv_cosh hy).deriv]
  have hc : Real.cosh x < Real.cosh y :=
    Real.cosh_lt_cosh.2 (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy)
  have haux := strictMonoOn_mythm3Aux (inv_cosh_mem_Ioo hy) (inv_cosh_mem_Ioo hx)
    (one_div_lt_one_div_of_lt (Real.cosh_pos x) hc)
  nlinarith [pi_pos]

/-- Theorem 1.9 (3): $\lim_{x \to 0^+} \psi(1 / \cosh x) = +\infty$. -/
theorem tendsto_psi_inv_cosh_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ psi (1 / Real.cosh x)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.cosh x) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [one_div] using
        (Real.continuous_cosh.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).inv₀
          (by simp [Real.cosh_zero] : Real.cosh 0 ≠ 0),
      by filter_upwards [self_mem_nhdsWithin] with x hx; exact (inv_cosh_mem_Ioo hx).2⟩
  exact tendsto_psi_nhdsLT_one.comp h1

/-- Theorem 1.9 (4): $\lim_{x \to +\infty} \psi(1 / \cosh x) = 0$. -/
theorem tendsto_psi_inv_cosh_atTop :
    Tendsto (fun x : ℝ ↦ psi (1 / Real.cosh x)) atTop (𝓝 0) := by
  have hcosh : Tendsto Real.cosh atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (2 * max B 0)] with x hx
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
    rw [Real.cosh_eq]; linarith
  have h1 : Tendsto (fun x : ℝ ↦ 1 / Real.cosh x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hcosh,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (inv_cosh_mem_Ioo hx).1⟩
  exact tendsto_psi_nhdsGT_zero.comp h1

private lemma sinh_arcosh_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.sinh (Real.arcosh (1 / r)) = complModulus r / r := by
  rw [Real.sinh_arcosh ((one_lt_div hr.1).2 hr.2).le, complModulus_def]
  have hdiv : (1 / r) ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 := by field_simp [hr.1.ne']
  rw [hdiv, sqrt_div (by nlinarith [hr.1, hr.2]), sqrt_sq hr.1.le]

private lemma inv_cosh_arcosh_add_half {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / Real.cosh ((Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2) =
      √(2 * r * s) / √(1 + r * s + complModulus r * complModulus s) := by
  set u := (Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2
  have hcosh2u : Real.cosh (2 * u) = (1 + complModulus r * complModulus s) / (r * s) := by
    rw [show 2 * u = Real.arcosh (1 / r) + Real.arcosh (1 / s) by dsimp [u]; ring,
      Real.cosh_add, Real.cosh_arcosh ((one_lt_div hr.1).2 hr.2).le,
      Real.cosh_arcosh ((one_lt_div hs.1).2 hs.2).le, sinh_arcosh_inv hr, sinh_arcosh_inv hs]
    field_simp [hr.1.ne', hs.1.ne']
  have hch_sq : Real.cosh u ^ 2 = (1 + r * s + complModulus r * complModulus s) / (2 * r * s) := by
    have hdouble : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
      have h1 := Real.cosh_add u u
      have h2 := Real.cosh_sq_sub_sinh_sq u
      rw [← two_mul] at h1; linarith
    rw [hcosh2u] at hdouble
    field_simp [hr.1.ne', hs.1.ne'] at hdouble ⊢; linarith
  have hden_pos : 0 < 1 + r * s + complModulus r * complModulus s := by
    linarith [mul_pos hr.1 hs.1,
      mul_pos (complModulus_pos_of_mem_Ioo hr) (complModulus_pos_of_mem_Ioo hs)]
  have hcu : Real.cosh u = √(1 + r * s + complModulus r * complModulus s) / √(2 * r * s) := by
    rw [← sqrt_sq (Real.cosh_pos u).le, hch_sq, sqrt_div hden_pos.le]
  rw [hcu, one_div_div]

private lemma inv_cosh_arcosh_add {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 / Real.cosh (Real.arcosh (1 / r) + Real.arcosh (1 / s)) =
      r * s / (1 + complModulus r * complModulus s) := by
  rw [Real.cosh_add, Real.cosh_arcosh ((one_lt_div hr.1).2 hr.2).le,
    Real.cosh_arcosh ((one_lt_div hs.1).2 hs.2).le, sinh_arcosh_inv hr, sinh_arcosh_inv hs]
  have hden_ne : 1 + complModulus r * complModulus s ≠ 0 := by
    linarith [mul_pos (complModulus_pos_of_mem_Ioo hr) (complModulus_pos_of_mem_Ioo hs)]
  field_simp [hr.1.ne', hs.1.ne', hden_ne]

private lemma psi_inv_cosh_arcosh {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.arcosh (1 / r) ∧ psi (1 / Real.cosh (Real.arcosh (1 / r))) = psi r :=
  ⟨Real.arcosh_pos ((one_lt_div hr.1).2 hr.2), by
    rw [Real.cosh_arcosh ((one_lt_div hr.1).2 hr.2).le, one_div_one_div]⟩

/-- Functional inequality (1.10) of Theorem 1.9: for $r, s \in (0, 1)$,
$$2\psi\left(\frac{\sqrt{2rs}}{\sqrt{1 + rs + r's'}}\right) \leq \psi(r) + \psi(s).$$ -/
theorem two_mul_psi_cosh_mean_le {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 * psi (√(2 * r * s) / √(1 + r * s + complModulus r * complModulus s)) ≤ psi r + psi s := by
  have hconv := strictConvexOn_psi_inv_cosh.convexOn.2
    (psi_inv_cosh_arcosh hr).1 (psi_inv_cosh_arcosh hs).1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * Real.arcosh (1 / r) + (1 / 2 : ℝ) * Real.arcosh (1 / s) =
      (Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2 by ring,
    inv_cosh_arcosh_add_half hr hs, (psi_inv_cosh_arcosh hr).2, (psi_inv_cosh_arcosh hs).2] at hconv
  linarith

/-- Equality condition in (1.10) of Theorem 1.9: equality holds if and
only if $r = s$. -/
theorem two_mul_psi_cosh_mean_eq_iff {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 * psi (√(2 * r * s) / √(1 + r * s + complModulus r * complModulus s)) = psi r + psi s ↔
      r = s := by
  constructor
  · intro heq; by_contra hne
    have hxy : Real.arcosh (1 / r) ≠ Real.arcosh (1 / s) := by
      intro hxy
      have := congrArg Real.cosh hxy
      rw [Real.cosh_arcosh ((one_lt_div hr.1).2 hr.2).le,
        Real.cosh_arcosh ((one_lt_div hs.1).2 hs.2).le, one_div, one_div, inv_inj] at this
      exact hne this
    have hlt := strictConvexOn_psi_inv_cosh.2
      (psi_inv_cosh_arcosh hr).1 (psi_inv_cosh_arcosh hs).1 hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * Real.arcosh (1 / r) + (1 / 2 : ℝ) * Real.arcosh (1 / s) =
        (Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2 by ring,
      inv_cosh_arcosh_add_half hr hs, (psi_inv_cosh_arcosh hr).2, (psi_inv_cosh_arcosh hs).2] at hlt
    linarith
  · rintro rfl
    have hcsq : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
    have hden : 1 + r * r + complModulus r * complModulus r = 2 := by nlinarith [hcsq]
    have hnum : √(2 * r * r) = √2 * r := by
      rw [show 2 * r * r = 2 * r ^ 2 by ring, sqrt_mul (by norm_num), sqrt_sq hr.1.le]
    rw [hden, hnum, mul_div_cancel_left₀ _ (sqrt_pos.2 two_pos).ne']; ring

/-- Comparison inequality of Remark 3.7: for $r, s \in (0, 1)$,
$$\psi\left(\frac{rs}{1 + r's'}\right) \leq
  \psi\left(\frac{\sqrt{2rs}}{\sqrt{1 + rs + r's'}}\right).$$ -/
theorem psi_add_cosh_le_psi_cosh_mean {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    psi (r * s / (1 + complModulus r * complModulus s)) ≤
      psi (√(2 * r * s) / √(1 + r * s + complModulus r * complModulus s)) := by
  have hx := (psi_inv_cosh_arcosh hr).1
  have hy := (psi_inv_cosh_arcosh hs).1
  have h1 : (Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2 ∈ Ioi (0 : ℝ) :=
    div_pos (add_pos hx hy) two_pos
  have h2 : Real.arcosh (1 / r) + Real.arcosh (1 / s) ∈ Ioi (0 : ℝ) := add_pos hx hy
  have hlt : (Real.arcosh (1 / r) + Real.arcosh (1 / s)) / 2 <
      Real.arcosh (1 / r) + Real.arcosh (1 / s) := half_lt_self (add_pos hx hy)
  rw [← inv_cosh_arcosh_add hr hs, ← inv_cosh_arcosh_add_half hr hs]
  exact (strictAntiOn_psi_inv_cosh h1 h2 hlt).le

/-- Remark 3.7 inequality: for $r, s \in (0, 1)$,
$$2\psi\left(\frac{rs}{1 + r's'}\right) \leq \psi(r) + \psi(s).$$ -/
theorem two_mul_psi_add_cosh_le {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    2 * psi (r * s / (1 + complModulus r * complModulus s)) ≤ psi r + psi s := by
  linarith [psi_add_cosh_le_psi_cosh_mean hr hs, two_mul_psi_cosh_mean_le hr hs]

/-! ### 5. Theorem 3.8 -/

private lemma exp_neg_mem_Ioo {x : ℝ} (hx : 0 < x) : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩

private lemma exp_neg_half_add_log {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Real.exp (-((-Real.log r + -Real.log s) / 2)) = √(r * s) := by
  rw [← sq_eq_sq₀ (Real.exp_nonneg _) (sqrt_nonneg _), ← Real.exp_nat_mul,
    sq_sqrt (mul_pos hr hs).le,
    show (2 : ℕ) * -((-Real.log r + -Real.log s) / 2) = Real.log r + Real.log s by push_cast; ring,
    Real.exp_add, Real.exp_log hr, Real.exp_log hs]

private lemma self_mul_psiDeriv_div_psi_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    r * psiDeriv r / psi r =
      (π / 2) * (1 / ((legendreEc r - (1 - r) * legendreK r) / r)) *
        (1 / ((1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r))) := by
  rw [psiDeriv, psi_def]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hm : 1 - r ≠ 0 := by linarith [hr.2]
  have hdiff : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hnum : legendreEc r - (1 - r) * legendreK r ≠ 0 := (psiNum_pos hr).ne'
  have hden : legendreEcCompl r - r * legendreKCompl r ≠ 0 := (psiDen_pos hr).ne'
  rw [hdiff]
  field_simp [hr_ne, hp, hm, hnum, hden]

private lemma self_mul_psiDeriv_div_psi_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < r * psiDeriv r / psi r :=
  div_pos (mul_pos hr.1 (psiDeriv_pos hr)) (psi_pos hr)

private lemma strictMonoOn_self_mul_psiDeriv_div_psi :
    StrictMonoOn (fun r : ℝ ↦ r * psiDeriv r / psi r) (Ioo 0 1) := by
  intro r hr s hs hrs
  dsimp only
  rw [self_mul_psiDeriv_div_psi_eq hr, self_mul_psiDeriv_div_psi_eq hs]
  have hA : 1 / ((legendreEc r - (1 - r) * legendreK r) / r) <
      1 / ((legendreEc s - (1 - s) * legendreK s) / s) :=
    one_div_lt_one_div_of_lt (zero_lt_one.trans (psiNum_div_self_mem_Ioo hs).1)
      (strictAntiOn_psiNum_div_self hr hs hrs)
  have hB : 1 / ((1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r)) <
      1 / ((1 + s) * (legendreEcCompl s - s * legendreKCompl s) / (1 - s)) :=
    one_div_lt_one_div_of_lt (mylemma7_mem_Ioo hs).1 (strictAntiOn_mylemma7 hr hs hrs)
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left hA pi_div_two_pos) hB
    (mul_pos pi_div_two_pos (one_div_pos.2 (zero_lt_one.trans (psiNum_div_self_mem_Ioo hr).1))).le
    (one_div_nonneg.2 (mylemma7_mem_Ioo hr).1.le)

private lemma hasDerivAt_log_inv_psi_exp_neg {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 / psi (Real.exp (-t))))
      (Real.exp (-x) * psiDeriv (Real.exp (-x)) / psi (Real.exp (-x))) x := by
  have hr := exp_neg_mem_Ioo hx
  have hpsi_ne : psi (Real.exp (-x)) ≠ 0 := (psi_pos hr).ne'
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
    ((hasDerivAt_neg x).exp).congr_deriv (by ring : Real.exp (-x) * -1 = -Real.exp (-x))
  have hcomp := (hasDerivAt_psi hr).comp x hexp
  dsimp only [Function.comp_def] at hcomp
  change HasDerivAt (fun t : ℝ ↦ psi (Real.exp (-t)))
    (psiDeriv (Real.exp (-x)) * (-Real.exp (-x))) x at hcomp
  have hinv := hcomp.inv hpsi_ne
  rw [show (fun t : ℝ ↦ Real.log (1 / psi (Real.exp (-t)))) =
      fun t : ℝ ↦ Real.log ((psi (Real.exp (-t)))⁻¹) from funext fun _ ↦ by rw [one_div]]
  refine (hinv.log (inv_ne_zero hpsi_ne)).congr_deriv ?_
  rw [Pi.inv_apply]
  field_simp [hpsi_ne]

/-- Theorem 3.8 (1): $x \mapsto \log(1 / \psi(e^{-x}))$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_log_inv_psi_exp_neg :
    StrictMonoOn (fun x : ℝ ↦ Real.log (1 / psi (Real.exp (-x)))) (Ioi 0) :=
  strictMonoOn_Ioi_of_deriv_pos (fun _ hx ↦ hasDerivAt_log_inv_psi_exp_neg hx)
    fun _ hx ↦ self_mul_psiDeriv_div_psi_pos (exp_neg_mem_Ioo hx)

/-- Theorem 3.8 (2): $x \mapsto \log(1 / \psi(e^{-x}))$ is strictly concave on
$(0, \infty)$. -/
theorem strictConcaveOn_log_inv_psi_exp_neg :
    StrictConcaveOn ℝ (Ioi 0) (fun x : ℝ ↦ Real.log (1 / psi (Real.exp (-x)))) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_log_inv_psi_exp_neg hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_log_inv_psi_exp_neg hx).deriv, (hasDerivAt_log_inv_psi_exp_neg hy).deriv]
  exact strictMonoOn_self_mul_psiDeriv_div_psi (exp_neg_mem_Ioo hy) (exp_neg_mem_Ioo hx)
    (Real.exp_lt_exp.2 (by linarith))

/-- Theorem 3.8 (3): $\lim_{x \to 0^+} \log(1 / \psi(e^{-x})) = -\infty$. -/
theorem tendsto_log_inv_psi_exp_neg_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.log (1 / psi (Real.exp (-x)))) (𝓝[>] 0) atBot := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [Function.comp_def] using
        ((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x hx; exact (exp_neg_mem_Ioo hx).2⟩
  have hinv : Tendsto (fun x : ℝ ↦ 1 / psi (Real.exp (-x))) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_psi_nhdsLT_one.comp hexp),
      by filter_upwards [self_mem_nhdsWithin] with x hx
         exact div_pos zero_lt_one (psi_pos (exp_neg_mem_Ioo hx))⟩
  exact Real.tendsto_log_nhdsGT_zero.comp hinv

/-- Theorem 3.8 (4): $\lim_{x \to +\infty} \log(1 / \psi(e^{-x})) = +\infty$. -/
theorem tendsto_log_inv_psi_exp_neg_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (1 / psi (Real.exp (-x)))) atTop atTop := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact (exp_neg_mem_Ioo hx).1⟩
  have hpsi : Tendsto (fun x : ℝ ↦ psi (Real.exp (-x))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_psi_nhdsGT_zero.comp hexp,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
         exact psi_pos (exp_neg_mem_Ioo hx)⟩
  have hinv : Tendsto (fun x : ℝ ↦ 1 / psi (Real.exp (-x))) atTop atTop := by
    simpa [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hpsi
  exact Real.tendsto_log_atTop.comp hinv

private lemma half_add_log_inv_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * Real.log (1 / a) + (1 / 2 : ℝ) * Real.log (1 / b) =
      Real.log (1 / √(a * b)) := by
  rw [Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hb.ne',
    Real.log_div one_ne_zero (sqrt_pos.2 (mul_pos ha hb)).ne',
    Real.log_sqrt (mul_pos ha hb).le, Real.log_mul ha.ne' hb.ne']; ring

private lemma neg_log_mem_Ioi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < -Real.log r ∧ Real.exp (-(-Real.log r)) = r :=
  ⟨neg_pos.2 (Real.log_neg hr.1 hr.2), by rw [neg_neg, Real.exp_log hr.1]⟩

/-- Geometric-mean inequality of Theorem 3.8: for $r, s \in (0, 1)$,
$$\psi(\sqrt{rs}) \leq \sqrt{\psi(r)\psi(s)}.$$ -/
theorem psi_sqrt_mul_le_sqrt_mul {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    psi (√(r * s)) ≤ √(psi r * psi s) := by
  have hconc := strictConcaveOn_log_inv_psi_exp_neg.concaveOn.2
    (neg_log_mem_Ioi hr).1 (neg_log_mem_Ioi hs).1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * -Real.log r + (1 / 2 : ℝ) * -Real.log s =
      (-Real.log r + -Real.log s) / 2 by ring,
    exp_neg_half_add_log hr.1 hs.1, (neg_log_mem_Ioi hr).2, (neg_log_mem_Ioi hs).2,
    half_add_log_inv_eq (psi_pos hr) (psi_pos hs)] at hconc
  have hrs : √(r * s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.2 (mul_pos hr.1 hs.1),
      (Real.sqrt_lt' zero_lt_one).2 (by nlinarith [hr.1, hr.2, hs.2])⟩
  rw [Real.log_le_log_iff (div_pos zero_lt_one (sqrt_pos.2 (mul_pos (psi_pos hr) (psi_pos hs))))
    (div_pos zero_lt_one (psi_pos hrs))] at hconc
  exact (one_div_le_one_div (sqrt_pos.2 (mul_pos (psi_pos hr) (psi_pos hs))) (psi_pos hrs)).1 hconc

/-- Equality condition in Theorem 3.8: $\psi(\sqrt{rs}) = \sqrt{\psi(r)\psi(s)}$ if and
only if $r = s$. -/
theorem psi_sqrt_mul_eq_iff {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    psi (√(r * s)) = √(psi r * psi s) ↔ r = s := by
  constructor
  · intro heq; by_contra hne
    have hxy : -Real.log r ≠ -Real.log s := fun h ↦
      hne ((Real.log_injOn_pos hr.1 hs.1) (neg_inj.1 h))
    have hlt := strictConcaveOn_log_inv_psi_exp_neg.2
      (neg_log_mem_Ioi hr).1 (neg_log_mem_Ioi hs).1 hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * -Real.log r + (1 / 2 : ℝ) * -Real.log s =
        (-Real.log r + -Real.log s) / 2 by ring,
      exp_neg_half_add_log hr.1 hs.1, (neg_log_mem_Ioi hr).2, (neg_log_mem_Ioi hs).2, heq,
      half_add_log_inv_eq (psi_pos hr) (psi_pos hs)] at hlt
    linarith
  · rintro rfl; rw [← sq, sqrt_sq hr.1.le, ← sq, sqrt_sq (psi_pos hr).le]

/-! ### 6. Theorem 1.11 -/

private lemma psi_mobius_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi r =
      (legendreEcCompl ((1 - r) / (1 + r)) -
          ((1 - r) / (1 + r)) ^ 2 * legendreKCompl ((1 - r) / (1 + r))) /
        (legendreEc ((1 - r) / (1 + r)) -
          complModulus ((1 - r) / (1 + r)) ^ 2 * legendreK ((1 - r) / (1 + r))) := by
  set v := (1 - r) / (1 + r)
  have hv : v ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hr_eq : r = (1 - v) / (1 + v) := (mobius_involutive hr).symm
  have hKr : legendreK r = (1 + v) / 2 * legendreKCompl v := by rw [hr_eq, legendreK_mobius hv]
  have hEr : legendreEc r = (legendreEcCompl v + v * legendreKCompl v) / (1 + v) := by
    rw [hr_eq, legendreEc_mobius hv]
  have hKcr : legendreKCompl r = (1 + v) * legendreK v := by rw [hr_eq, legendreKCompl_mobius hv]
  have hEcr : legendreEcCompl r = (2 * legendreEc v - (1 - v ^ 2) * legendreK v) / (1 + v) := by
    rw [hr_eq, legendreEcCompl_mobius hv]
  have hden_v : legendreEc v - (1 - v ^ 2) * legendreK v ≠ 0 := by
    have h := sub_complModulus_sq_mul_legendreK_ne_zero hv
    rwa [complModulus_sq_of_mem_Ioo hv] at h
  have hp_v : 1 + v ≠ 0 := by linarith [hv.1]
  have hden_simpl : (2 * legendreEc v - (1 - v ^ 2) * legendreK v) / (1 + v) -
      (1 - v) / (1 + v) * ((1 + v) * legendreK v) =
      2 * (legendreEc v - (1 - v ^ 2) * legendreK v) / (1 + v) := by
    field_simp [hp_v]; ring
  rw [psi_def, hKr, hEr, hKcr, hEcr, hr_eq, complModulus_sq_of_mem_Ioo hv, hden_simpl]
  clear_value v
  field_simp [hp_v, hden_v]
  ring

private lemma self_div_psi_sq_mul_psiDeriv_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (r / psi r) ^ 2 * psiDeriv r =
      (π / 4) *
        ((1 / ((legendreEc (complModulus ((1 - r) / (1 + r))) -
            complModulus (complModulus ((1 - r) / (1 + r))) ^ 2 *
              legendreK (complModulus ((1 - r) / (1 + r)))) /
          complModulus ((1 - r) / (1 + r)) ^ 2)) *
        (√((1 - r) / (1 + r)) / (1 + (1 - r) / (1 + r)))) ^ 2 := by
  have hpsi_m := psi_mobius_eq hr
  set v := (1 - r) / (1 + r)
  have hv : v ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hr_eq : r = (1 - v) / (1 + v) := (mobius_involutive hr).symm
  have hden_r : legendreEcCompl r - r * legendreKCompl r =
      2 * (legendreEc v - complModulus v ^ 2 * legendreK v) / (1 + v) := by
    rw [hr_eq, psiDen_mobius hv]
  have hsub_v : legendreEc v - (1 - v ^ 2) * legendreK v ≠ 0 := by
    have h := sub_complModulus_sq_mul_legendreK_ne_zero hv
    rwa [complModulus_sq_of_mem_Ioo hv] at h
  have hsub_cv : legendreEcCompl v - v ^ 2 * legendreKCompl v ≠ 0 := by
    have h := sub_complModulus_sq_mul_legendreK_ne_zero (complModulus_mem_Ioo hv)
    rwa [complModulus_complModulus hv.1.le hv.2.le, ← legendreEcCompl_def,
      ← legendreKCompl_def] at h
  rw [psiDeriv, hpsi_m, hden_r,
    complModulus_complModulus hv.1.le hv.2.le, ← legendreEcCompl_def, ← legendreKCompl_def,
    hr_eq, complModulus_sq_of_mem_Ioo hv, mul_pow, div_pow (√v), sq_sqrt hv.1.le]
  have hp_v : 1 + v ≠ 0 := by linarith [hv.1]
  have hv_ne : v ≠ 0 := hv.1.ne'
  have h1mv : 1 - v ≠ 0 := by linarith [hv.2]
  have h1v2 : 1 - v ^ 2 ≠ 0 := by
    have := mul_pos (sub_pos.2 hv.2) (add_pos zero_lt_one hv.1); linarith
  have hdiff : (1 + v) ^ 2 - (1 - v) ^ 2 ≠ 0 := by
    have : 0 < 4 * v := by linarith [hv.1]
    linarith
  clear_value v
  field_simp [hp_v, hv_ne, h1mv, h1v2, hdiff, hsub_v, hsub_cv]
  ring

private lemma strictMonoOn_sqrt_div_one_add :
    StrictMonoOn (fun v : ℝ ↦ √v / (1 + v)) (Ioo 0 1) := by
  refine strictMonoOn_Ioo_of_deriv_pos
    (f' := fun v : ℝ ↦ (1 - v) / (2 * √v * (1 + v) ^ 2)) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := by simpa using (hasDerivAt_id' v).const_add 1
    refine ((Real.hasDerivAt_sqrt hv.1.ne').div h1 (by linarith [hv.1])).congr_deriv ?_
    have hs_ne : √v ≠ 0 := (sqrt_pos.2 hv.1).ne'
    have hp : 1 + v ≠ 0 := by linarith [hv.1]
    field_simp [hs_ne, hp]; rw [sq_sqrt hv.1.le]; ring
  · exact div_pos (by linarith [hv.2])
      (mul_pos (mul_pos two_pos (sqrt_pos.2 hv.1)) (sq_pos_of_pos (by linarith [hv.1])))

private lemma strictAntiOn_self_div_psi_sq_mul_psiDeriv :
    StrictAntiOn (fun r : ℝ ↦ (r / psi r) ^ 2 * psiDeriv r) (Ioo 0 1) := by
  intro r hr s hs hrs
  dsimp only
  rw [self_div_psi_sq_mul_psiDeriv_eq hr, self_div_psi_sq_mul_psiDeriv_eq hs]
  set vr := (1 - r) / (1 + r)
  set vs := (1 - s) / (1 + s)
  have hvr : vr ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hvs : vs ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hs
  have hvs_lt_vr : vs < vr := by
    dsimp [vs, vr]; rw [div_lt_div_iff₀ (by linarith [hs.1]) (by linarith [hr.1])]; nlinarith
  have hcvr : complModulus vr ∈ Ioo (0 : ℝ) 1 := complModulus_mem_Ioo hvr
  have hcvs : complModulus vs ∈ Ioo (0 : ℝ) 1 := complModulus_mem_Ioo hvs
  have hcvr_lt_cvs : complModulus vr < complModulus vs := by
    rw [complModulus_def, complModulus_def]
    exact sqrt_lt_sqrt (by nlinarith [hvr.1, hvr.2]) (by nlinarith [hvs.1, hvs_lt_vr])
  have h1 : 1 / ((legendreEc (complModulus vs) -
        complModulus (complModulus vs) ^ 2 * legendreK (complModulus vs)) /
      complModulus vs ^ 2) <
      1 / ((legendreEc (complModulus vr) -
        complModulus (complModulus vr) ^ 2 * legendreK (complModulus vr)) /
      complModulus vr ^ 2) :=
    one_div_lt_one_div_of_lt (lt_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hcvr).1)
      (strictMonoOn_inv_sq_mul_legendreEc_sub hcvr hcvs hcvr_lt_cvs)
  have h2 : √vs / (1 + vs) < √vr / (1 + vr) := strictMonoOn_sqrt_div_one_add hvs hvr hvs_lt_vr
  have h1s_nn : 0 ≤ 1 / ((legendreEc (complModulus vs) -
      complModulus (complModulus vs) ^ 2 * legendreK (complModulus vs)) / complModulus vs ^ 2) :=
    one_div_nonneg.2 (le_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hcvs).1.le)
  have h1r_nn : 0 ≤ 1 / ((legendreEc (complModulus vr) -
      complModulus (complModulus vr) ^ 2 * legendreK (complModulus vr)) / complModulus vr ^ 2) :=
    one_div_nonneg.2 (le_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hcvr).1.le)
  have hprod := mul_lt_mul'' h1 h2 h1s_nn (div_nonneg (sqrt_nonneg _) (by linarith [hvs.1]))
  have hsq := (sq_lt_sq₀ (mul_nonneg h1s_nn (div_nonneg (sqrt_nonneg _) (by linarith [hvs.1])))
    (mul_nonneg h1r_nn (div_nonneg (sqrt_nonneg _) (by linarith [hvr.1])))).2 hprod
  exact mul_lt_mul_of_pos_left hsq (by positivity)

private lemma hasDerivAt_powerMean_left {p y u : ℝ} (hp : p ≠ 0) (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ powerMean p x y)
      ((1 / 2) * (u / powerMean p u y) ^ (p - 1)) u := by
  have hsum_pos : 0 < (u ^ p + y ^ p) / 2 :=
    div_pos (add_pos (rpow_pos_of_pos hu p) (rpow_pos_of_pos hy p)) two_pos
  have hbase : HasDerivAt (fun x : ℝ ↦ (x ^ p + y ^ p) / 2) ((p * u ^ (p - 1)) / 2) u := by
    simpa using
      (((hasDerivAt_id' u).rpow_const (p := p) (Or.inl hu.ne')).add_const (y ^ p)).div_const 2
  have hrpow := hbase.rpow_const (p := 1 / p) (Or.inl hsum_pos.ne')
  rw [show (fun x : ℝ ↦ powerMean p x y) = fun x : ℝ ↦ ((x ^ p + y ^ p) / 2) ^ (1 / p) from
    funext fun x ↦ powerMean_of_ne_zero hp x y]
  refine hrpow.congr_deriv ?_
  rw [powerMean_of_ne_zero hp]
  set t := ((u ^ p + y ^ p) / 2) ^ (1 / p)
  have ht_pos : 0 < t := rpow_pos_of_pos hsum_pos _
  have htp : t ^ p = (u ^ p + y ^ p) / 2 := by
    dsimp [t]; rw [← rpow_mul hsum_pos.le, one_div_mul_eq_div, div_self hp, rpow_one]
  have h1p : ((u ^ p + y ^ p) / 2) ^ (1 / p - 1) = t / t ^ p := by
    rw [rpow_sub hsum_pos, rpow_one, htp]
  rw [h1p, div_rpow hu.le ht_pos.le, show t ^ (p - 1) = t ^ p / t by rw [rpow_sub ht_pos, rpow_one]]
  field_simp [hp, ht_pos.ne', (rpow_pos_of_pos ht_pos p).ne']

private lemma hasDerivAt_mythm5Aux {p y u : ℝ} (hp : p ≠ 0) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) y) :
    HasDerivAt (fun x : ℝ ↦ psi (powerMean p x y) ^ p - (psi x ^ p + psi y ^ p) / 2)
      ((p / 2) * u ^ (p - 1) *
        ((psi (powerMean p u y) / powerMean p u y) ^ (p - 1) * psiDeriv (powerMean p u y) -
          (psi u / u) ^ (p - 1) * psiDeriv u)) u := by
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hy.2⟩
  set t := powerMean p u y
  have ht_mem : t ∈ Ioo u y := powerMean_mem_Ioo hu.1 hu.2
  have ht_pos : 0 < t := hu.1.trans ht_mem.1
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_mem.2.trans hy.2⟩
  have hpt_pos : 0 < psi t := psi_pos ht_ioo
  have hcomp := (hasDerivAt_psi ht_ioo).comp u (hasDerivAt_powerMean_left hp hy.1 hu.1)
  dsimp only [Function.comp_def] at hcomp
  change HasDerivAt (fun x : ℝ ↦ psi (powerMean p x y))
    (psiDeriv t * ((1 / 2) * (u / t) ^ (p - 1))) u at hcomp
  have hd1 := hcomp.rpow_const (p := p) (Or.inl hpt_pos.ne')
  have hd2 := (((hasDerivAt_psi hu_ioo).rpow_const (p := p)
    (Or.inl (psi_pos hu_ioo).ne')).add_const (psi y ^ p)).div_const 2
  change HasDerivAt (fun x : ℝ ↦ (psi x ^ p + psi y ^ p) / 2)
    (psiDeriv u * p * psi u ^ (p - 1) / 2) u at hd2
  refine (hd1.sub hd2).congr_deriv ?_
  change (psiDeriv t * (1 / 2 * (u / t) ^ (p - 1)) * p * psi t ^ (p - 1) -
      psiDeriv u * p * psi u ^ (p - 1) / 2) =
    p / 2 * u ^ (p - 1) *
      ((psi t / t) ^ (p - 1) * psiDeriv t - (psi u / u) ^ (p - 1) * psiDeriv u)
  rw [div_rpow hpt_pos.le ht_pos.le, div_rpow (psi_pos hu_ioo).le hu.1.le,
    div_rpow hu.1.le ht_pos.le, rpow_sub ht_pos, rpow_one]
  field_simp [ht_pos.ne', (rpow_pos_of_pos ht_pos p).ne', (rpow_pos_of_pos hu.1 (p - 1)).ne']

private lemma tendsto_mythm5Aux_nhdsLT {p y : ℝ} (hp : p ≠ 0) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ psi (powerMean p x y) ^ p - (psi x ^ p + psi y ^ p) / 2)
      (𝓝[<] y) (𝓝 0) := by
  have hcont_psi : ContinuousAt psi y := (hasDerivAt_psi hy).continuousAt
  have hcont_pm : ContinuousAt (fun x : ℝ ↦ powerMean p x y) y := by
    have hsum_pos : 0 < (y ^ p + y ^ p) / 2 := by positivity [rpow_pos_of_pos hy.1 p]
    have hc : ContinuousAt (fun x : ℝ ↦ ((x ^ p + y ^ p) / 2) ^ (1 / p)) y :=
      (((continuousAt_id.rpow_const (Or.inl hy.1.ne')).add
        continuousAt_const).div_const 2).rpow_const (Or.inl hsum_pos.ne')
    exact hc.congr (Eventually.of_forall fun x ↦ (powerMean_of_ne_zero hp x y).symm)
  have hcomp : ContinuousAt (fun x : ℝ ↦ psi (powerMean p x y)) y :=
    ContinuousAt.comp (g := psi) (f := fun x : ℝ ↦ powerMean p x y) (x := y)
      (by rwa [powerMean_self p hy.1]) hcont_pm
  have h1 : ContinuousAt (fun x : ℝ ↦ psi (powerMean p x y) ^ p) y :=
    hcomp.rpow_const (Or.inl (by rw [powerMean_self p hy.1]; exact (psi_pos hy).ne'))
  have h2 : ContinuousAt (fun x : ℝ ↦ (psi x ^ p + psi y ^ p) / 2) y :=
    ((hcont_psi.rpow_const (Or.inl (psi_pos hy).ne')).add continuousAt_const).div_const 2
  have hsub := (h1.sub h2).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio y))
  dsimp only [Pi.sub_apply] at hsub
  rw [powerMean_self p hy.1, add_self_div_two, sub_self] at hsub
  exact hsub.congr fun _ ↦ rfl

private lemma strictMonoOn_mythm5Aux_of_pos {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun x : ℝ ↦ psi (powerMean p x y) ^ p - (psi x ^ p + psi y ^ p) / 2)
      (Ioo 0 y) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 y)
    (fun u hu ↦ (hasDerivAt_mythm5Aux hp.ne' hy hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  have hu' : u ∈ Ioo (0 : ℝ) y := interior_Ioo (a := (0 : ℝ)) (b := y) ▸ hu
  rw [(hasDerivAt_mythm5Aux hp.ne' hy hu').deriv]
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu'.1, hu'.2.trans hy.2⟩
  set t := powerMean p u y
  have ht_mem : t ∈ Ioo u y := powerMean_mem_Ioo hu'.1 hu'.2
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨hu'.1.trans ht_mem.1, ht_mem.2.trans hy.2⟩
  have hfac (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (psi r / r) ^ (p - 1) * psiDeriv r = (r * psiDeriv r / psi r) * (psi r / r) ^ p := by
    have hq : 0 < psi r / r := div_pos (psi_pos hr) hr.1
    rw [rpow_sub hq, rpow_one]; field_simp [hr.1.ne', (psi_pos hr).ne']
  rw [hfac t ht_ioo, hfac u hu_ioo]
  have hA := strictMonoOn_self_mul_psiDeriv_div_psi hu_ioo ht_ioo ht_mem.1
  have hB := rpow_lt_rpow (div_pos (psi_pos hu_ioo) hu_ioo.1).le
    (strictMonoOn_psi_div_self hu_ioo ht_ioo ht_mem.1) hp
  exact mul_pos (mul_pos (by positivity) (rpow_pos_of_pos hu'.1 _))
    (sub_pos.2 (mul_lt_mul'' hA hB (self_mul_psiDeriv_div_psi_pos hu_ioo).le
      (rpow_nonneg (div_pos (psi_pos hu_ioo) hu_ioo.1).le p)))

private lemma strictMonoOn_mythm5Aux_of_le_neg_one {p y : ℝ}
    (hp : p ≤ -1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun x : ℝ ↦ psi (powerMean p x y) ^ p - (psi x ^ p + psi y ^ p) / 2)
      (Ioo 0 y) := by
  have hp_neg : p < 0 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 y)
    (fun u hu ↦ (hasDerivAt_mythm5Aux hp_neg.ne hy hu).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  have hu' : u ∈ Ioo (0 : ℝ) y := interior_Ioo (a := (0 : ℝ)) (b := y) ▸ hu
  rw [(hasDerivAt_mythm5Aux hp_neg.ne hy hu').deriv]
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu'.1, hu'.2.trans hy.2⟩
  set t := powerMean p u y
  have ht_mem : t ∈ Ioo u y := powerMean_mem_Ioo hu'.1 hu'.2
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨hu'.1.trans ht_mem.1, ht_mem.2.trans hy.2⟩
  have hfac (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (psi r / r) ^ (p - 1) * psiDeriv r =
        ((r / psi r) ^ 2 * psiDeriv r) * (psi r / r) ^ (p + 1) := by
    have hq : 0 < psi r / r := div_pos (psi_pos hr) hr.1
    rw [show p - 1 = (-2 : ℝ) + (p + 1) by ring, rpow_add hq, rpow_neg hq.le, rpow_two,
      div_pow, inv_div]; ring
  rw [hfac t ht_ioo, hfac u hu_ioo]
  have hA := strictAntiOn_self_div_psi_sq_mul_psiDeriv hu_ioo ht_ioo ht_mem.1
  have hB : (psi t / t) ^ (p + 1) ≤ (psi u / u) ^ (p + 1) := by
    rcases eq_or_lt_of_le hp with rfl | hlt
    · norm_num
    · exact (rpow_lt_rpow_of_neg (div_pos (psi_pos hu_ioo) hu_ioo.1)
        (strictMonoOn_psi_div_self hu_ioo ht_ioo ht_mem.1) (by linarith)).le
  have hprod_lt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hA hB
    (mul_pos (sq_pos_of_pos (div_pos ht_ioo.1 (psi_pos ht_ioo))) (psiDeriv_pos ht_ioo)).le
    (rpow_pos_of_pos (div_pos (psi_pos hu_ioo) hu_ioo.1) _)
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (rpow_pos_of_pos hu'.1 _))
    (sub_neg.2 hprod_lt)

private lemma mythm5Aux_neg_of_strictMonoOn {p x y : ℝ} (hp : p ≠ 0) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) y)
    (hmono : StrictMonoOn (fun u : ℝ ↦ psi (powerMean p u y) ^ p - (psi u ^ p + psi y ^ p) / 2)
      (Ioo 0 y)) :
    psi (powerMean p x y) ^ p < (psi x ^ p + psi y ^ p) / 2 := by
  have hmid : (x + y) / 2 ∈ Ioo (0 : ℝ) y := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hlt := hmono hx hmid (by linarith [hx.2])
  have hle : psi (powerMean p ((x + y) / 2) y) ^ p -
      (psi ((x + y) / 2) ^ p + psi y ^ p) / 2 ≤ 0 := by
    refine ge_of_tendsto (tendsto_mythm5Aux_nhdsLT hp hy) ?_
    filter_upwards [Ioo_mem_nhdsLT hmid.2] with u hu
    exact (hmono hmid ⟨by linarith [hmid.1, hu.1], hu.2⟩ hu.1).le
  linarith

private lemma psi_powerMean_lt_of_pos {p x y : ℝ} (hp : 0 < p)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    psi (powerMean p x y) < powerMean p (psi x) (psi y) := by
  have haux := mythm5Aux_neg_of_strictMonoOn hp.ne' hy ⟨hx.1, hxy⟩
    (strictMonoOn_mythm5Aux_of_pos hp hy)
  have hm := powerMean_mem_Ioo (p := p) hx.1 hxy
  have hpm : powerMean p x y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hm.1, hm.2.trans hy.2⟩
  rw [powerMean_of_ne_zero hp.ne' (psi x) (psi y),
    show psi (powerMean p x y) = (psi (powerMean p x y) ^ p) ^ (1 / p) by
      rw [← rpow_mul (psi_pos hpm).le, mul_one_div_cancel hp.ne', rpow_one]]
  exact rpow_lt_rpow (rpow_pos_of_pos (psi_pos hpm) p).le haux (div_pos zero_lt_one hp)

private lemma powerMean_lt_psi_powerMean_of_le_neg_one {p x y : ℝ} (hp : p ≤ -1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    powerMean p (psi x) (psi y) < psi (powerMean p x y) := by
  have hp_neg : p < 0 := by linarith
  have haux := mythm5Aux_neg_of_strictMonoOn hp_neg.ne hy ⟨hx.1, hxy⟩
    (strictMonoOn_mythm5Aux_of_le_neg_one hp hy)
  have hm := powerMean_mem_Ioo (p := p) hx.1 hxy
  have hpm : powerMean p x y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hm.1, hm.2.trans hy.2⟩
  rw [powerMean_of_ne_zero hp_neg.ne (psi x) (psi y),
    show psi (powerMean p x y) = (psi (powerMean p x y) ^ p) ^ (1 / p) by
      rw [← rpow_mul (psi_pos hpm).le, mul_one_div_cancel hp_neg.ne, rpow_one]]
  exact rpow_lt_rpow_of_neg (rpow_pos_of_pos (psi_pos hpm) p) haux
    (div_neg_of_pos_of_neg zero_lt_one hp_neg)

/-- Theorem 1.11 (1): for $p \geq 0$ and $x, y \in (0, 1)$,
$\psi(H_p(x, y)) \leq H_p(\psi(x), \psi(y))$. -/
theorem psi_powerMean_le_of_nonneg {p x y : ℝ} (hp : 0 ≤ p)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    psi (powerMean p x y) ≤ powerMean p (psi x) (psi y) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [powerMean_zero]; exact psi_sqrt_mul_le_sqrt_mul hx hy
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (psi_powerMean_lt_of_pos hp_pos hx hy hxy).le
    · rw [powerMean_self p hx.1, powerMean_self p (psi_pos hx)]
    · rw [powerMean_comm p x y, powerMean_comm p (psi x) (psi y)]
      exact (psi_powerMean_lt_of_pos hp_pos hy hx hyx).le

/-- Equality condition in Theorem 1.11 for $p \geq 0$: equality holds if and only if
$x = y$. -/
theorem psi_powerMean_eq_iff_of_nonneg {p x y : ℝ} (hp : 0 ≤ p)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    psi (powerMean p x y) = powerMean p (psi x) (psi y) ↔ x = y := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [powerMean_zero]; exact psi_sqrt_mul_eq_iff hx hy
  · constructor
    · intro heq; by_contra hne
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · linarith [psi_powerMean_lt_of_pos hp_pos hx hy hxy]
      · rw [powerMean_comm p x y, powerMean_comm p (psi x) (psi y)] at heq
        linarith [psi_powerMean_lt_of_pos hp_pos hy hx hyx]
    · rintro rfl; rw [powerMean_self p hx.1, powerMean_self p (psi_pos hx)]

/-- Theorem 1.11 (2): for $p \leq -1$ and $x, y \in (0, 1)$,
$H_p(\psi(x), \psi(y)) \leq \psi(H_p(x, y))$. -/
theorem powerMean_le_psi_powerMean_of_le_neg_one {p x y : ℝ} (hp : p ≤ -1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    powerMean p (psi x) (psi y) ≤ psi (powerMean p x y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact (powerMean_lt_psi_powerMean_of_le_neg_one hp hx hy hxy).le
  · rw [powerMean_self p hx.1, powerMean_self p (psi_pos hx)]
  · rw [powerMean_comm p x y, powerMean_comm p (psi x) (psi y)]
    exact (powerMean_lt_psi_powerMean_of_le_neg_one hp hy hx hyx).le

/-- Equality condition in Theorem 1.11 for $p \leq -1$: equality holds if and only if
$x = y$. -/
theorem psi_powerMean_eq_iff_of_le_neg_one {p x y : ℝ} (hp : p ≤ -1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    psi (powerMean p x y) = powerMean p (psi x) (psi y) ↔ x = y := by
  constructor
  · intro heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · linarith [powerMean_lt_psi_powerMean_of_le_neg_one hp hx hy hxy]
    · rw [powerMean_comm p x y, powerMean_comm p (psi x) (psi y)] at heq
      linarith [powerMean_lt_psi_powerMean_of_le_neg_one hp hy hx hyx]
  · rintro rfl; rw [powerMean_self p hx.1, powerMean_self p (psi_pos hx)]

end Papers.arxiv_1111_3812
