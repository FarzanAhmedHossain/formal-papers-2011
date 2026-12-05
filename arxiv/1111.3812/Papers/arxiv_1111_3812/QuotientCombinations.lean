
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
public import Papers.arxiv_1111_3812.Preliminaries

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_1111_3812.EllipticBounds
import Papers.arxiv_1111_3812.MonotoneLHopital
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Elliptic-Integral Combinations

Formalization of Lemma 2.19 `(1)`--`(8)` and Lemma 2.21 from Section 2
of Matti Vuorinen and Xiaohui Zhang, *On exterior moduli of quadrilaterals and special functions*
(`arXiv:1111.3812v4`, `vz20130411.tex`).
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

/-! ### 1. Generic Interval Bounds and Complementary-Modulus Endpoint Helpers -/

private lemma continuous_one_add : Continuous (fun x : ℝ ↦ 1 + x) := by fun_prop
private lemma continuous_one_sub : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
private lemma continuous_three_sub : Continuous (fun x : ℝ ↦ 3 - x) := by fun_prop

private lemma nhds_sq_lt_one : {k : ℝ | k ^ 2 < 1} ∈ 𝓝 (0 : ℝ) :=
  (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (by norm_num)

private lemma strictMonoOn_Ioo_of_deriv_pos {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f' x) : StrictMonoOn f (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : x ∈ Ioo (0 : ℝ) 1 := interior_Ioo (a := (0 : ℝ)) (b := 1) ▸ hx
  rw [(hd x hx').deriv]; exact hp x hx'

private lemma strictAntiOn_Ioo_of_deriv_neg {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, f' x < 0) : StrictAntiOn f (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : x ∈ Ioo (0 : ℝ) 1 := interior_Ioo (a := (0 : ℝ)) (b := 1) ▸ hx
  rw [(hd x hx').deriv]; exact hn x hx'

private lemma pos_of_strictMonoOn_nhdsGT {f : ℝ → ℝ} {a b : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hla : Tendsto f (𝓝[>] a) (𝓝 0))
    {x : ℝ} (hx : x ∈ Ioo a b) : 0 < f x := by
  by_contra h; push Not at h
  have hmid : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hlt := hmono hmid hx (by linarith [hx.1])
  have hge : 0 ≤ f ((a + x) / 2) := le_of_tendsto hla (by
    filter_upwards [Ioo_mem_nhdsGT hmid.1] with t ht
    exact (hmono ⟨ht.1, ht.2.trans hmid.2⟩ hmid ht.2).le)
  linarith

private lemma neg_of_strictMonoOn_nhdsLT {f : ℝ → ℝ} {a b : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hlb : Tendsto f (𝓝[<] b) (𝓝 0))
    {x : ℝ} (hx : x ∈ Ioo a b) : f x < 0 := by
  have hflip : ∀ {u : ℝ}, u ∈ Ioo (-b) (-a) → -u ∈ Ioo a b :=
    fun hu ↦ ⟨lt_neg.2 hu.2, neg_lt.2 hu.1⟩
  simpa using pos_of_strictMonoOn_nhdsGT (a := -b) (b := -a) (f := fun u ↦ -f (-u))
    (fun _ hu _ hv huv ↦ neg_lt_neg (hmono (hflip hv) (hflip hu) (neg_lt_neg huv)))
    (by simpa using (hlb.comp tendsto_neg_nhdsGT_neg).neg) ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩

private lemma mem_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b la lb : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hla : Tendsto f (𝓝[>] a) (𝓝 la))
    (hlb : Tendsto f (𝓝[<] b) (𝓝 lb)) {x : ℝ} (hx : x ∈ Ioo a b) : f x ∈ Ioo la lb :=
  ⟨sub_pos.1 <| pos_of_strictMonoOn_nhdsGT
      (fun _ hu _ hv huv ↦ sub_lt_sub_right (hmono hu hv huv) _)
      (by simpa using hla.sub_const la) hx,
   sub_neg.1 <| neg_of_strictMonoOn_nhdsLT
      (fun _ hu _ hv huv ↦ sub_lt_sub_right (hmono hu hv huv) _)
      (by simpa using hlb.sub_const lb) hx⟩

private lemma mem_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b la lb : ℝ}
    (hanti : StrictAntiOn f (Ioo a b)) (hla : Tendsto f (𝓝[>] a) (𝓝 la))
    (hlb : Tendsto f (𝓝[<] b) (𝓝 lb)) {x : ℝ} (hx : x ∈ Ioo a b) : f x ∈ Ioo lb la := by
  have h := mem_Ioo_of_strictMonoOn (fun _ hu _ hv huv ↦ neg_lt_neg (hanti hu hv huv))
    hla.neg hlb.neg hx
  exact ⟨neg_lt_neg_iff.1 h.2, neg_lt_neg_iff.1 h.1⟩

private lemma strictAntiOn_complModulus_Icc : StrictAntiOn complModulus (Icc 0 1) := by
  intro r hr s hs hrs
  rw [complModulus_def, complModulus_def]
  exact sqrt_lt_sqrt (sub_nonneg.2 (by nlinarith [hs.1, hs.2])) (by nlinarith [hr.1, hs.1])

private lemma tendsto_complModulus_nhdsGT_zero : Tendsto complModulus (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((by fun_prop : Continuous fun x : ℝ ↦ √(1 - x ^ 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [show √(1 - (0 : ℝ) ^ 2) = 1 by norm_num] at h
    rwa [show complModulus = fun x : ℝ ↦ √(1 - x ^ 2) from funext complModulus_def]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact complModulus_lt_one_of_mem_Ioo hr

private lemma tendsto_complModulus_nhdsLT_one : Tendsto complModulus (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((by fun_prop : Continuous fun x : ℝ ↦ √(1 - x ^ 2)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [show √(1 - (1 : ℝ) ^ 2) = 0 by norm_num] at h
    rwa [show complModulus = fun x : ℝ ↦ √(1 - x ^ 2) from funext complModulus_def]
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact complModulus_pos_of_mem_Ioo hr

private lemma tendsto_legendreEcCompl_nhdsGT_zero : Tendsto legendreEcCompl (𝓝[>] 0) (𝓝 1) :=
  (tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds).comp tendsto_complModulus_nhdsGT_zero

private lemma tendsto_legendreEcCompl_nhdsLT_one :
    Tendsto legendreEcCompl (𝓝[<] 1) (𝓝 (π / 2)) := by
  have h := (continuous_legendreEc.tendsto 0).comp
    (tendsto_complModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)
  rw [legendreEc_zero] at h
  rwa [show legendreEcCompl = legendreEc ∘ complModulus from funext legendreEcCompl_def]

private lemma tendsto_legendreKCompl_nhdsLT_one :
    Tendsto legendreKCompl (𝓝[<] 1) (𝓝 (π / 2)) := by
  have h := (continuousOn_legendreK.continuousAt nhds_sq_lt_one).tendsto.comp
    (tendsto_complModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)
  rw [legendreK_zero] at h
  rwa [show legendreKCompl = legendreK ∘ complModulus from funext legendreKCompl_def]

private lemma tendsto_legendreKCompl_nhdsGT_zero : Tendsto legendreKCompl (𝓝[>] 0) atTop :=
  tendsto_legendreK_nhdsLT_one.comp tendsto_complModulus_nhdsGT_zero

private lemma strictAntiOn_legendreEc_div_one_add :
    StrictAntiOn (fun r : ℝ ↦ legendreEc r / (1 + r)) (Ioo 0 1) := fun r hr s hs hrs ↦
  calc legendreEc s / (1 + s)
      < legendreEc r / (1 + s) :=
        div_lt_div_of_pos_right (strictAntiOn_legendreEc hr.1.le hs.1.le hrs) (by linarith [hs.1])
    _ < legendreEc r / (1 + r) :=
        div_lt_div_of_pos_left (legendreEc_pos r) (by linarith [hr.1]) (by linarith)

private lemma strictAntiOn_legendreKCompl_sub_div_one_add :
    StrictAntiOn (fun r : ℝ ↦ (legendreKCompl r - legendreEcCompl r) / (1 + r)) (Ioo 0 1) := by
  intro r hr s hs hrs
  have hcs_lt : complModulus s < complModulus r :=
    strictAntiOn_complModulus_Icc ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hrs
  have hcr_ico : complModulus r ∈ Ico (0 : ℝ) 1 :=
    ⟨(complModulus_pos_of_mem_Ioo hr).le, complModulus_lt_one_of_mem_Ioo hr⟩
  have hcs_ico : complModulus s ∈ Ico (0 : ℝ) 1 :=
    ⟨(complModulus_pos_of_mem_Ioo hs).le, complModulus_lt_one_of_mem_Ioo hs⟩
  have hnum_lt := sub_lt_sub (strictMonoOn_legendreK hcs_ico hcr_ico hcs_lt)
    (strictAntiOn_legendreEc hcs_ico.1 hcr_ico.1 hcs_lt)
  calc (legendreKCompl s - legendreEcCompl s) / (1 + s)
      < (legendreKCompl r - legendreEcCompl r) / (1 + s) :=
        div_lt_div_of_pos_right hnum_lt (by linarith [hs.1])
    _ < (legendreKCompl r - legendreEcCompl r) / (1 + r) :=
        div_lt_div_of_pos_left (sub_pos.2 (legendreEcCompl_lt_legendreKCompl hr))
          (by linarith [hr.1]) (by linarith)

/-! ### 2. Lemma 2.19 (1) and (2) -/

/-- Lemma 2.19 `(1)`: $\mathcal{E}(r) - (1 - r)\mathcal{K}(r)$ increases on $(0, 1)$. -/
theorem strictMonoOn_psiNum :
    StrictMonoOn (fun r : ℝ ↦ legendreEc r - (1 - r) * legendreK r) (Ioo 0 1) :=
  strictMonoOn_Ioo_of_deriv_pos (fun _ hr ↦ hasDerivAt_psi_num hr)
    fun r hr ↦ div_pos (legendreEc_pos r) (by linarith [hr.1])

/-- Lemma 2.19 `(1)`: $\mathcal{E}(r) - (1 - r)\mathcal{K}(r)$ is concave on $(0, 1)$. -/
theorem strictConcaveOn_psiNum :
    StrictConcaveOn ℝ (Ioo 0 1) (fun r : ℝ ↦ legendreEc r - (1 - r) * legendreK r) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun r hr ↦ (hasDerivAt_psi_num hr).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  exact strictAntiOn_legendreEc_div_one_add.congr fun r hr ↦ (hasDerivAt_psi_num hr).deriv.symm

/-- Lemma 2.19 `(1)`: $\lim_{r \to 0^+} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) = 0$. -/
theorem tendsto_psiNum_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ legendreEc r - (1 - r) * legendreK r) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ ↦ legendreEc r - (1 - r) * legendreK r) 0 :=
    continuous_legendreEc.continuousAt.sub
      (continuous_one_sub.continuousAt.mul (continuousOn_legendreK.continuousAt nhds_sq_lt_one))
  simpa [legendreEc_zero, legendreK_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Lemma 2.19 `(1)`: $\lim_{r \to 1^-} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) = 1$. -/
theorem tendsto_psiNum_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ legendreEc r - (1 - r) * legendreK r) (𝓝[<] 1) (𝓝 1) := by
  have hprod : Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) * legendreK r) / (1 + r)) (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_one_sub_sq_mul_legendreK_nhdsLT_one.div
      ((continuous_one_add.tendsto 1).mono_left nhdsWithin_le_nhds) (by norm_num)
    rw [zero_div] at h; exact h.congr fun _ ↦ rfl
  have hlim := (tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds).sub hprod
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  rw [show (1 - r) * legendreK r = ((1 - r ^ 2) * legendreK r) / (1 + r) by field_simp [hp]; ring]

/-- Lemma 2.19 `(1)`: $\mathcal{E}(r) - (1 - r)\mathcal{K}(r) \in (0, 1)$ on $(0, 1)$. -/
theorem psiNum_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc r - (1 - r) * legendreK r ∈ Ioo 0 1 :=
  mem_Ioo_of_strictMonoOn strictMonoOn_psiNum tendsto_psiNum_nhdsGT_zero
    tendsto_psiNum_nhdsLT_one hr

/-- Positivity of $\mathcal{E}(r) - (1 - r)\mathcal{K}(r)$ on $(0, 1)$. -/
theorem psiNum_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < legendreEc r - (1 - r) * legendreK r := (psiNum_mem_Ioo hr).1

/-- Upper bound $\mathcal{E}(r) - (1 - r)\mathcal{K}(r) < 1$ on $(0, 1)$. -/
theorem psiNum_lt_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc r - (1 - r) * legendreK r < 1 := (psiNum_mem_Ioo hr).2

/-- Lemma 2.19 `(2)`: $(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / r$ decreases on
$(0, 1)$. -/
theorem strictAntiOn_psiNum_div_self :
    StrictAntiOn (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) / r) (Ioo 0 1) := by
  have h := mlr_strictAntiOn_left_Ioo zero_lt_one (fun r hr ↦ hasDerivAt_psi_num hr)
    (fun r _ ↦ hasDerivAt_id r) (fun _ _ ↦ one_ne_zero) tendsto_psiNum_nhdsGT_zero
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by simpa [div_one] using strictAntiOn_legendreEc_div_one_add)
  simpa only [sub_zero, id_eq] using h

/-- Lemma 2.19 `(2)`:
$\lim_{r \to 0^+} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / r = \pi / 2$. -/
theorem tendsto_psiNum_div_self_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) / r) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have hd0 : HasDerivAt (fun x : ℝ ↦ legendreEc x - (1 - x) * legendreK x) (π / 2) 0 :=
    (hasDerivAt_legendreEc_zero.sub (h1.mul hasDerivAt_legendreK_zero)).congr_deriv
      (by simp [legendreK_zero])
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
    (nhdsWithin_mono _ (fun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hr))
  refine hsl.congr fun r ↦ ?_
  rw [slope_def_field]; simp [legendreEc_zero, legendreK_zero]

/-- Lemma 2.19 `(2)`:
$\lim_{r \to 1^-} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / r = 1$. -/
theorem tendsto_psiNum_div_self_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) / r) (𝓝[<] 1) (𝓝 1) := by
  have h := tendsto_psiNum_nhdsLT_one.div
    ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds) one_ne_zero
  rw [id_eq, div_one] at h; exact h.congr fun _ ↦ rfl

/-- Lemma 2.19 `(2)`:
$(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / r \in (1, \pi/2)$ on $(0, 1)$. -/
theorem psiNum_div_self_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (legendreEc r - (1 - r) * legendreK r) / r ∈ Ioo 1 (π / 2) :=
  mem_Ioo_of_strictAntiOn strictAntiOn_psiNum_div_self
    tendsto_psiNum_div_self_nhdsGT_zero tendsto_psiNum_div_self_nhdsLT_one hr

/-! ### 3. Lemma 2.19 (3) and (4) -/

/-- Lemma 2.19 `(3)`: $\mathcal{E}'(r) - r\mathcal{K}'(r)$ decreases on $(0, 1)$. -/
theorem strictAntiOn_psiDen :
    StrictAntiOn (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) (Ioo 0 1) :=
  strictAntiOn_Ioo_of_deriv_neg (fun _ hr ↦ hasDerivAt_psi_den hr) fun _ hr ↦
    div_neg_of_neg_of_pos (neg_lt_zero.2 (sub_pos.2 (legendreEcCompl_lt_legendreKCompl hr)))
      (by linarith [hr.1])

/-- Lemma 2.19 `(3)`: $\mathcal{E}'(r) - r\mathcal{K}'(r)$ is convex on $(0, 1)$. -/
theorem strictConvexOn_psiDen :
    StrictConvexOn ℝ (Ioo 0 1) (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
    (fun r hr ↦ (hasDerivAt_psi_den hr).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  have hanti : StrictMonoOn (fun r : ℝ ↦ -(legendreKCompl r - legendreEcCompl r) / (1 + r))
      (Ioo 0 1) := fun r hr s hs hrs ↦ by
    have h := strictAntiOn_legendreKCompl_sub_div_one_add hr hs hrs
    linarith [show -(legendreKCompl r - legendreEcCompl r) / (1 + r) =
        -((legendreKCompl r - legendreEcCompl r) / (1 + r)) by ring,
      show -(legendreKCompl s - legendreEcCompl s) / (1 + s) =
        -((legendreKCompl s - legendreEcCompl s) / (1 + s)) by ring]
  exact hanti.congr fun r hr ↦ (hasDerivAt_psi_den hr).deriv.symm

/-- Lemma 2.19 `(3)`: $\lim_{r \to 0^+} (\mathcal{E}'(r) - r\mathcal{K}'(r)) = 1$. -/
theorem tendsto_psiDen_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ √r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 :=
    (tendsto_complModulus_rpow_mul_legendreK_nhdsLT_one (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_complModulus_nhdsGT_zero
  have hprod : Tendsto (fun r : ℝ ↦ r * legendreKCompl r) (𝓝[>] 0) (𝓝 0) := by
    have h := h1.mul h2; rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    dsimp only [Function.comp_def]
    rw [complModulus_complModulus hr.1.le hr.2.le, ← sqrt_eq_rpow, ← legendreKCompl_def,
      ← mul_assoc, mul_self_sqrt hr.1.le]
  simpa using tendsto_legendreEcCompl_nhdsGT_zero.sub hprod

/-- Lemma 2.19 `(3)`: $\lim_{r \to 1^-} (\mathcal{E}'(r) - r\mathcal{K}'(r)) = 0$. -/
theorem tendsto_psiDen_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) (𝓝[<] 1) (𝓝 0) := by
  simpa using tendsto_legendreEcCompl_nhdsLT_one.sub
    (((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_legendreKCompl_nhdsLT_one)

/-- Lemma 2.19 `(3)`: $\mathcal{E}'(r) - r\mathcal{K}'(r) \in (0, 1)$ on $(0, 1)$. -/
theorem psiDen_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl r - r * legendreKCompl r ∈ Ioo 0 1 :=
  mem_Ioo_of_strictAntiOn strictAntiOn_psiDen tendsto_psiDen_nhdsGT_zero
    tendsto_psiDen_nhdsLT_one hr

/-- Positivity of $\mathcal{E}'(r) - r\mathcal{K}'(r)$ on $(0, 1)$. -/
theorem psiDen_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < legendreEcCompl r - r * legendreKCompl r := (psiDen_mem_Ioo hr).1

/-- Upper bound $\mathcal{E}'(r) - r\mathcal{K}'(r) < 1$ on $(0, 1)$. -/
theorem psiDen_lt_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl r - r * legendreKCompl r < 1 := (psiDen_mem_Ioo hr).2

/-- Lemma 2.19 `(4)`: $(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r)$ decreases on
$(0, 1)$. -/
theorem strictAntiOn_psiDen_div_one_sub :
    StrictAntiOn (fun r : ℝ ↦ (legendreEcCompl r - r * legendreKCompl r) / (1 - r)) (Ioo 0 1) := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := fun r ↦ by
    simpa using (hasDerivAt_id' r).const_sub 1
  have h := mlr_strictAntiOn_right_Ioo zero_lt_one (fun r hr ↦ hasDerivAt_psi_den hr)
    (fun r _ ↦ h1 r) (fun _ _ ↦ by norm_num) tendsto_psiDen_nhdsLT_one
    (by simpa using (continuous_one_sub.tendsto 1).mono_left nhdsWithin_le_nhds)
    (strictAntiOn_legendreKCompl_sub_div_one_add.congr fun r _ ↦ by ring)
  simpa only [sub_zero] using h

/-- Lemma 2.19 `(4)`:
$\lim_{r \to 0^+} (\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) = 1$. -/
theorem tendsto_psiDen_div_one_sub_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEcCompl r - r * legendreKCompl r) / (1 - r)) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_psiDen_nhdsGT_zero.div
    ((continuous_one_sub.tendsto 0).mono_left nhdsWithin_le_nhds) (by norm_num)
  rw [sub_zero, div_one] at h; exact h.congr fun _ ↦ rfl

/-- Lemma 2.19 `(4)`:
$\lim_{r \to 1^-} (\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) = 0$. -/
theorem tendsto_psiDen_div_one_sub_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (legendreEcCompl r - r * legendreKCompl r) / (1 - r)) (𝓝[<] 1) (𝓝 0) := by
  have hupper : Tendsto (fun r : ℝ ↦ (legendreKCompl r - legendreEcCompl r) / (1 + r))
      (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_legendreKCompl_nhdsLT_one.sub tendsto_legendreEcCompl_nhdsLT_one).div
      ((continuous_one_add.tendsto 1).mono_left nhdsWithin_le_nhds) (by norm_num)
    rw [sub_self, zero_div] at h; exact h.congr fun _ ↦ rfl
  refine tendsto_const_nhds.squeeze' hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact div_nonneg (psiDen_pos hr).le (by linarith [hr.2])
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hslope : Tendsto (fun y : ℝ ↦
        ((legendreEcCompl y - y * legendreKCompl y) - (legendreEcCompl r - r * legendreKCompl r)) /
          (y - r)) (𝓝[<] 1) (𝓝 ((0 - (legendreEcCompl r - r * legendreKCompl r)) / (1 - r))) :=
      (tendsto_psiDen_nhdsLT_one.sub_const _).div
        (((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).sub_const r)
        (sub_ne_zero.2 hr.2.ne')
    have hge : -(legendreKCompl r - legendreEcCompl r) / (1 + r) ≤
        (0 - (legendreEcCompl r - r * legendreKCompl r)) / (1 - r) := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT hr.2] with y hy
      have hsl := strictConvexOn_psiDen.lt_slope_of_hasDerivAt hr
        ⟨hr.1.trans hy.1, hy.2⟩ hy.1 (hasDerivAt_psi_den hr)
      rw [slope_def_field] at hsl; exact hsl.le
    rw [zero_sub, neg_div, neg_div] at hge; linarith

/-- Lemma 2.19 `(4)`:
$(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) \in (0, 1)$ on $(0, 1)$. -/
theorem psiDen_div_one_sub_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (legendreEcCompl r - r * legendreKCompl r) / (1 - r) ∈ Ioo 0 1 :=
  mem_Ioo_of_strictAntiOn strictAntiOn_psiDen_div_one_sub
    tendsto_psiDen_div_one_sub_nhdsGT_zero tendsto_psiDen_div_one_sub_nhdsLT_one hr

/-! ### 4. Lemma 2.19 (5) and Dual Factor -/

private noncomputable def mylemma5Aux (x : ℝ) : ℝ :=
  (legendreEc x - complModulus x ^ 2 * legendreK x) / (1 - complModulus x)

private lemma mylemma5_comp_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (legendreEc (2 * √x / (1 + x)) - complModulus (2 * √x / (1 + x)) *
        legendreK (2 * √x / (1 + x))) /
      (1 - √(complModulus (2 * √x / (1 + x)))) ^ 2 = mylemma5Aux x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hc_x : 0 < complModulus x := complModulus_pos_of_mem_Ioo hx
  have hc_x1 : complModulus x < 1 := complModulus_lt_one_of_mem_Ioo hx
  have hc_arg : complModulus (2 * √x / (1 + x)) = (1 - x) / (1 + x) := by
    rw [complModulus_def]
    have hsq : 1 - (2 * √x / (1 + x)) ^ 2 = ((1 - x) / (1 + x)) ^ 2 := by
      have hsx : √x ^ 2 = x := sq_sqrt hx.1.le; field_simp [hp.ne']; nlinarith [hsx]
    rw [hsq, sqrt_sq (div_nonneg (by linarith [hx.2]) hp.le)]
  have hsqrt_arg : √(complModulus (2 * √x / (1 + x))) = complModulus x / (1 + x) := by
    rw [hc_arg, complModulus_def]
    have hdiv : (1 - x) / (1 + x) = (1 - x ^ 2) / (1 + x) ^ 2 := by field_simp [hp.ne']; ring
    rw [hdiv, sqrt_div (by nlinarith [hx.1, hx.2]), sqrt_sq hp.le]
  rw [hsqrt_arg, hc_arg, legendreK_two_mul_sqrt_div_one_add hx.1.le hx.2,
    legendreEc_two_mul_sqrt_div_one_add hx.1.le hx.2, mylemma5Aux]
  have hcsq : complModulus x ^ 2 = 1 - x ^ 2 := complModulus_sq_of_mem_Ioo hx
  have hden : (1 - complModulus x / (1 + x)) ^ 2 = 2 * (1 - complModulus x) / (1 + x) := by
    have h1 : 1 - complModulus x / (1 + x) = (1 + x - complModulus x) / (1 + x) := by
      field_simp [hp.ne']
    rw [h1]; field_simp [hp.ne']; nlinarith [hcsq]
  rw [hden, hcsq]; have h1c : 1 - complModulus x ≠ 0 := by linarith
  field_simp [hp.ne', h1c]; ring

private lemma strictAntiOn_mylemma5Aux : StrictAntiOn mylemma5Aux (Ioo 0 1) := by
  have hlim1 : Tendsto (fun t : ℝ ↦ legendreEc t - complModulus t ^ 2 * legendreK t)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ legendreEc t - complModulus t ^ 2 * legendreK t) 0 :=
      continuous_legendreEc.continuousAt.sub
        ((((continuous_one_sub.comp (continuous_pow 2)).sqrt.pow 2).continuousAt).mul
          (continuousOn_legendreK.continuousAt nhds_sq_lt_one))
    simpa [complModulus_zero, legendreEc_zero, legendreK_zero] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ ↦ 1 - complModulus t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_complModulus_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
  have hratio : StrictAntiOn (fun x : ℝ ↦ (x * legendreK x) / (x / complModulus x)) (Ioo 0 1) := by
    refine ((strictAntiOn_complModulus_rpow_mul_legendreK (c := 1) (by norm_num)).mono
      Ioo_subset_Ico_self).congr fun x hx ↦ ?_
    dsimp only; rw [rpow_one]; field_simp [hx.1.ne']
  have hmlr := mlr_strictAntiOn_left_Ioo zero_lt_one
    (fun x hx ↦ hasDerivAt_legendreEc_sub_complModulus_sq_mul_legendreK hx)
    (fun x hx ↦ ((hasDerivAt_complModulus (by nlinarith [hx.1, hx.2])).const_sub 1).congr_deriv
      (by ring))
    (fun x hx ↦ div_ne_zero hx.1.ne' (complModulus_pos_of_mem_Ioo hx).ne') hlim1 hlim2 hratio
  rw [show mylemma5Aux = fun x : ℝ ↦
      (legendreEc x - complModulus x ^ 2 * legendreK x) / (1 - complModulus x) from rfl]
  simpa only [sub_zero] using hmlr

private noncomputable def mylemma5Param (r : ℝ) : ℝ :=
  (1 - complModulus r) / (1 + complModulus r)

private lemma mylemma5Param_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    mylemma5Param r ∈ Ioo (0 : ℝ) 1 := by
  have hc0 : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
  have hc1 : complModulus r < 1 := complModulus_lt_one_of_mem_Ioo hr
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma mylemma5Param_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    2 * √(mylemma5Param r) / (1 + mylemma5Param r) = r := by
  have hc0 : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
  have hc1 : complModulus r < 1 := complModulus_lt_one_of_mem_Ioo hr
  have hcsq : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
  have hsqrt : √(mylemma5Param r) = (1 - complModulus r) / r := by
    rw [mylemma5Param]
    have hdiv : (1 - complModulus r) / (1 + complModulus r) = (1 - complModulus r) ^ 2 / r ^ 2 := by
      field_simp [hr.1.ne']; nlinarith [hcsq]
    rw [hdiv, sqrt_div (sq_nonneg _), sqrt_sq (by linarith), sqrt_sq hr.1.le]
  have h1p : 1 + mylemma5Param r = 2 / (1 + complModulus r) := by
    rw [mylemma5Param]; field_simp; ring
  rw [hsqrt, h1p]; field_simp [hr.1.ne']; nlinarith [hcsq]

private lemma strictMonoOn_mylemma5Param : StrictMonoOn mylemma5Param (Ioo 0 1) := by
  intro r hr s hs hrs
  have hcr0 : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
  have hcs0 : 0 < complModulus s := complModulus_pos_of_mem_Ioo hs
  have hcs_lt : complModulus s < complModulus r :=
    strictAntiOn_complModulus_Icc ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hrs
  rw [mylemma5Param, mylemma5Param, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Lemma 2.19 `(5)`: $(\mathcal{E}(r) - r'\mathcal{K}(r)) / (1 - \sqrt{r'})^2$
decreases on $(0, 1)$. -/
theorem strictAntiOn_mylemma5 :
    StrictAntiOn (fun r : ℝ ↦ (legendreEc r - complModulus r * legendreK r) /
      (1 - √(complModulus r)) ^ 2) (Ioo 0 1) := by
  intro r hr s hs hrs
  have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (legendreEc t - complModulus t * legendreK t) / (1 - √(complModulus t)) ^ 2 =
        mylemma5Aux (mylemma5Param t) := by
    have h := mylemma5_comp_eq (mylemma5Param_mem_Ioo ht); rwa [mylemma5Param_inv ht] at h
  dsimp only; rw [heq r hr, heq s hs]
  exact strictAntiOn_mylemma5Aux (mylemma5Param_mem_Ioo hr) (mylemma5Param_mem_Ioo hs)
    (strictMonoOn_mylemma5Param hr hs hrs)

/-- Lemma 2.19 `(5)`:
$\lim_{r \to 0^+} (\mathcal{E}(r) - r'\mathcal{K}(r)) / (1 - \sqrt{r'})^2 = \pi / 2$. -/
theorem tendsto_mylemma5_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEc r - complModulus r * legendreK r) /
      (1 - √(complModulus r)) ^ 2) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hparam : Tendsto mylemma5Param (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [show mylemma5Param = fun x : ℝ ↦
        (1 - complModulus x) / (1 + complModulus x) from rfl]
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_complModulus_nhdsGT_zero.mono_right nhdsWithin_le_nhds)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_complModulus_nhdsGT_zero.mono_right nhdsWithin_le_nhds)) (by norm_num)
      rw [sub_self, zero_div] at h; exact h.congr fun _ ↦ rfl
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr; exact (mylemma5Param_mem_Ioo hr).1
  have haux : Tendsto mylemma5Aux (𝓝[>] 0) (𝓝 (π / 2)) := by
    have hprod := tendsto_inv_sq_mul_legendreEc_sub_nhdsGT_zero.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_complModulus_nhdsGT_zero.mono_right nhdsWithin_le_nhds))
    rw [show (π / 4) * (1 + 1) = π / 2 by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hcsq : complModulus x ^ 2 = 1 - x ^ 2 := complModulus_sq_of_mem_Ioo hx
    have h1c : 1 - complModulus x ≠ 0 := by linarith [complModulus_lt_one_of_mem_Ioo hx]
    rw [mylemma5Aux]; field_simp [hx.1.ne', h1c]
    linear_combination -(legendreEc x - complModulus x ^ 2 * legendreK x) * hcsq
  refine (haux.comp hparam).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  dsimp only [Function.comp_def]
  have h := mylemma5_comp_eq (mylemma5Param_mem_Ioo hr)
  rw [mylemma5Param_inv hr] at h; exact h.symm

/-- Lemma 2.19 `(5)`:
$\lim_{r \to 1^-} (\mathcal{E}(r) - r'\mathcal{K}(r)) / (1 - \sqrt{r'})^2 = 1$. -/
theorem tendsto_mylemma5_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (legendreEc r - complModulus r * legendreK r) /
      (1 - √(complModulus r)) ^ 2) (𝓝[<] 1) (𝓝 1) := by
  have hparam : Tendsto mylemma5Param (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [show mylemma5Param = fun x : ℝ ↦
        (1 - complModulus x) / (1 + complModulus x) from rfl]
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_complModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_complModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)) (by norm_num)
      rw [sub_zero, add_zero, div_one] at h; exact h.congr fun _ ↦ rfl
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (mylemma5Param_mem_Ioo hr).2
  have haux : Tendsto mylemma5Aux (𝓝[<] 1) (𝓝 1) := by
    have hnum : Tendsto (fun x : ℝ ↦ legendreEc x - complModulus x ^ 2 * legendreK x)
        (𝓝[<] 1) (𝓝 1) := by
      have h := (tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds).sub
        tendsto_one_sub_sq_mul_legendreK_nhdsLT_one
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; rw [complModulus_sq_of_mem_Ioo hx]
    have hden : Tendsto (fun x : ℝ ↦ 1 - complModulus x) (𝓝[<] 1) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_complModulus_nhdsLT_one.mono_right nhdsWithin_le_nhds)
    rw [show mylemma5Aux = fun x : ℝ ↦
      (legendreEc x - complModulus x ^ 2 * legendreK x) / (1 - complModulus x) from rfl]
    have hdiv := hnum.div hden one_ne_zero; rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl
  refine (haux.comp hparam).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [Function.comp_def]
  have h := mylemma5_comp_eq (mylemma5Param_mem_Ioo hr)
  rw [mylemma5Param_inv hr] at h; exact h.symm

/-- Lemma 2.19 `(5)`:
$(\mathcal{E}(r) - r'\mathcal{K}(r)) / (1 - \sqrt{r'})^2 \in (1, \pi/2)$ on $(0, 1)$. -/
theorem mylemma5_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (legendreEc r - complModulus r * legendreK r) / (1 - √(complModulus r)) ^ 2 ∈
      Ioo 1 (π / 2) :=
  mem_Ioo_of_strictAntiOn strictAntiOn_mylemma5 tendsto_mylemma5_nhdsGT_zero
    tendsto_mylemma5_nhdsLT_one hr

/-- Dual involution identity relating $(1 - \sqrt{r})^2 / (\mathcal{E}'(r) - r\mathcal{K}'(r))$
to $1 / f_5(r')$ on $(0, 1)$. -/
theorem one_sub_sqrt_sq_div_psiDen_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r) =
      1 / ((legendreEc (complModulus r) - complModulus (complModulus r) *
        legendreK (complModulus r)) / (1 - √(complModulus (complModulus r))) ^ 2) := by
  rw [complModulus_complModulus hr.1.le hr.2.le, ← legendreEcCompl_def, ← legendreKCompl_def,
    one_div_div]

/-- Strict antitonicity of $(1 - \sqrt{r})^2 / (\mathcal{E}'(r) - r\mathcal{K}'(r))$ on $(0, 1)$.
-/
theorem strictAntiOn_one_sub_sqrt_sq_div_psiDen :
    StrictAntiOn (fun r : ℝ ↦ (1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r))
      (Ioo 0 1) := by
  intro r hr s hs hrs
  have hcr := complModulus_mem_Ioo hr; have hcs := complModulus_mem_Ioo hs
  have hcs_lt : complModulus s < complModulus r :=
    strictAntiOn_complModulus_Icc ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hrs
  dsimp only; rw [one_sub_sqrt_sq_div_psiDen_eq hr, one_sub_sqrt_sq_div_psiDen_eq hs]
  exact one_div_lt_one_div_of_lt (zero_lt_one.trans (mylemma5_mem_Ioo hcr).1)
    (strictAntiOn_mylemma5 hcs hcr hcs_lt)

/-- Right limit at $0^+$ of $(1 - \sqrt{r})^2 / (\mathcal{E}'(r) - r\mathcal{K}'(r))$ equals $1$.
-/
theorem tendsto_one_sub_sqrt_sq_div_psiDen_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r))
      (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_mylemma5_nhdsLT_one.comp tendsto_complModulus_nhdsGT_zero).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  dsimp only [Function.comp_def]; rw [one_sub_sqrt_sq_div_psiDen_eq hr, one_div]

/-- Left limit at $1^-$ of $(1 - \sqrt{r})^2 / (\mathcal{E}'(r) - r\mathcal{K}'(r))$ equals
$2 / \pi$. -/
theorem tendsto_one_sub_sqrt_sq_div_psiDen_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r))
      (𝓝[<] 1) (𝓝 (2 / π)) := by
  have h := (tendsto_mylemma5_nhdsGT_zero.comp tendsto_complModulus_nhdsLT_one).inv₀
    (div_ne_zero pi_ne_zero two_ne_zero)
  rw [inv_div] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  dsimp only [Function.comp_def]; rw [one_sub_sqrt_sq_div_psiDen_eq hr, one_div]

/-- Two-sided bounds $(1 - \sqrt{r})^2 / (\mathcal{E}'(r) - r\mathcal{K}'(r)) \in (2/\pi, 1)$ on
$(0, 1)$. -/
theorem one_sub_sqrt_sq_div_psiDen_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - √r) ^ 2 / (legendreEcCompl r - r * legendreKCompl r) ∈ Ioo (2 / π) 1 :=
  mem_Ioo_of_strictAntiOn strictAntiOn_one_sub_sqrt_sq_div_psiDen
    tendsto_one_sub_sqrt_sq_div_psiDen_nhdsGT_zero
    tendsto_one_sub_sqrt_sq_div_psiDen_nhdsLT_one hr

/-! ### 5. Lemma 2.19 (6) and (7) -/

/-- Derivative formula for $(3 - r)\mathcal{E}'(r) - (1 + r)\mathcal{K}'(r)$ on $(0, 1)$. -/
theorem hasDerivAt_mylemma6 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (3 - x) * legendreEcCompl x - (1 + x) * legendreKCompl x)
      ((1 - r) * (2 * r * legendreEcCompl r + (legendreEcCompl r - r * legendreKCompl r)) /
        (r * (1 + r))) r := by
  have h3 : HasDerivAt (fun x : ℝ ↦ 3 - x) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub 3
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id' r).const_add 1
  refine ((h3.mul (hasDerivAt_legendreEcCompl hr)).sub
    (h1.mul (hasDerivAt_legendreKCompl hr))).congr_deriv ?_
  have hs := complModulus_sq_of_mem_Ioo hr
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  rw [hs]; field_simp [hr.1.ne', h1r, hp]; ring

/-- Lemma 2.19 `(6)`: $(3 - r)\mathcal{E}'(r) - (1 + r)\mathcal{K}'(r)$ increases on
$(0, 1)$. -/
theorem strictMonoOn_mylemma6 :
    StrictMonoOn (fun r : ℝ ↦ (3 - r) * legendreEcCompl r - (1 + r) * legendreKCompl r)
      (Ioo 0 1) :=
  strictMonoOn_Ioo_of_deriv_pos (fun _ hr ↦ hasDerivAt_mylemma6 hr) fun r hr ↦
    div_pos (mul_pos (by linarith [hr.2])
      (add_pos (mul_pos (mul_pos two_pos hr.1) (legendreEcCompl_pos_of_mem_Ioo hr))
        (psiDen_pos hr)))
      (mul_pos hr.1 (by linarith [hr.1]))

/-- Lemma 2.19 `(6)`:
$\lim_{r \to 1^-} ((3 - r)\mathcal{E}'(r) - (1 + r)\mathcal{K}'(r)) = 0$. -/
theorem tendsto_mylemma6_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (3 - r) * legendreEcCompl r - (1 + r) * legendreKCompl r)
      (𝓝[<] 1) (𝓝 0) := by
  have h := (((continuous_three_sub.tendsto 1).mono_left nhdsWithin_le_nhds).mul
      tendsto_legendreEcCompl_nhdsLT_one).sub
    (((continuous_one_add.tendsto 1).mono_left nhdsWithin_le_nhds).mul
      tendsto_legendreKCompl_nhdsLT_one)
  rwa [show (3 - (1 : ℝ)) * (π / 2) - (1 + (1 : ℝ)) * (π / 2) = 0 by ring] at h

/-- Lemma 2.19 `(6)`:
$\lim_{r \to 0^+} ((3 - r)\mathcal{E}'(r) - (1 + r)\mathcal{K}'(r)) = -\infty$. -/
theorem tendsto_mylemma6_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (3 - r) * legendreEcCompl r - (1 + r) * legendreKCompl r)
      (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun r : ℝ ↦ (3 - r) * legendreEcCompl r) (𝓝[>] 0) (𝓝 3) := by
    simpa using ((continuous_three_sub.tendsto 0).mono_left nhdsWithin_le_nhds).mul
      tendsto_legendreEcCompl_nhdsGT_zero
  have h2 : Tendsto (fun r : ℝ ↦ (1 + r) * legendreKCompl r) (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one
      (by simpa using (continuous_one_add.tendsto 0).mono_left nhdsWithin_le_nhds)
      tendsto_legendreKCompl_nhdsGT_zero
  simpa [sub_eq_add_neg] using h1.add_atBot (tendsto_neg_atTop_atBot.comp h2)

/-- Lemma 2.19 `(6)`: $(3 - r)\mathcal{E}'(r) - (1 + r)\mathcal{K}'(r) < 0$ on
$(0, 1)$. -/
theorem mylemma6_neg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (3 - r) * legendreEcCompl r - (1 + r) * legendreKCompl r < 0 :=
  neg_of_strictMonoOn_nhdsLT strictMonoOn_mylemma6 tendsto_mylemma6_nhdsLT_one hr

/-- Derivative formula for $(1 + r)(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r)$ on $(0, 1)$.
-/
theorem hasDerivAt_mylemma7 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) * (legendreEcCompl x - x * legendreKCompl x) / (1 - x))
      (((3 - r) * legendreEcCompl r - (1 + r) * legendreKCompl r) / (1 - r) ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id' r).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub 1
  refine ((h1.mul (hasDerivAt_psi_den hr)).div h2 (by linarith [hr.2])).congr_deriv ?_
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hm : 1 - r ≠ 0 := by linarith [hr.2]
  field_simp [hp, hm]; dsimp only [Pi.mul_apply]; ring

/-- Lemma 2.19 `(7)`: $(1 + r)(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r)$ decreases
on $(0, 1)$. -/
theorem strictAntiOn_mylemma7 :
    StrictAntiOn (fun r : ℝ ↦ (1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r))
      (Ioo 0 1) :=
  strictAntiOn_Ioo_of_deriv_neg (fun _ hr ↦ hasDerivAt_mylemma7 hr) fun _ hr ↦
    div_neg_of_neg_of_pos (mylemma6_neg hr) (sq_pos_of_pos (by linarith [hr.2]))

/-- Lemma 2.19 `(7)`:
$\lim_{r \to 0^+} (1 + r)(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) = 1$. -/
theorem tendsto_mylemma7_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r))
      (𝓝[>] 0) (𝓝 1) := by
  have h := ((continuous_one_add.tendsto 0).mono_left nhdsWithin_le_nhds).mul
    tendsto_psiDen_div_one_sub_nhdsGT_zero
  rw [add_zero, one_mul] at h; exact h.congr fun _ ↦ by ring

/-- Lemma 2.19 `(7)`:
$\lim_{r \to 1^-} (1 + r)(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) = 0$. -/
theorem tendsto_mylemma7_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r))
      (𝓝[<] 1) (𝓝 0) := by
  have h := ((continuous_one_add.tendsto 1).mono_left nhdsWithin_le_nhds).mul
    tendsto_psiDen_div_one_sub_nhdsLT_one
  rw [mul_zero] at h; exact h.congr fun _ ↦ by ring

/-- Lemma 2.19 `(7)`:
$(1 + r)(\mathcal{E}'(r) - r\mathcal{K}'(r)) / (1 - r) \in (0, 1)$ on $(0, 1)$. -/
theorem mylemma7_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 + r) * (legendreEcCompl r - r * legendreKCompl r) / (1 - r) ∈ Ioo 0 1 :=
  mem_Ioo_of_strictAntiOn strictAntiOn_mylemma7 tendsto_mylemma7_nhdsGT_zero
    tendsto_mylemma7_nhdsLT_one hr

/-! ### 6. Lemma 2.19 (8) and Lemma 2.21 -/

/-- Derivative formula for
$(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / (\sqrt{r}(1 - r)\mathcal{K}(r))$ on $(0, 1)$. -/
theorem hasDerivAt_mylemma8 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (legendreEc x - (1 - x) * legendreK x) /
        (√x * (1 - x) * legendreK x))
      ((((1 + r) * legendreK r - legendreEc r) *
          (2 * legendreEc r - complModulus r ^ 2 * legendreK r)) /
        (2 * r ^ (3 / 2 : ℝ) * (1 + r) * (1 - r) ^ 2 * legendreK r ^ 2)) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub 1
  have hden : HasDerivAt (fun x : ℝ ↦ √x * (1 - x) * legendreK x)
      (((1 / (2 * √r)) * (1 - r) + √r * (-1)) * legendreK r +
        √r * (1 - r) * ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2)))) r :=
    (((Real.hasDerivAt_sqrt hr.1.ne').mul h1).mul (hasDerivAt_legendreK hk))
  have hden_ne : √r * (1 - r) * legendreK r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sqrt_pos.2 hr.1).ne' (by linarith [hr.2]))
      (legendreK_pos_of_mem_Ioo hr).ne'
  refine ((hasDerivAt_psi_num hr).div hden hden_ne).congr_deriv ?_
  have hs_r_ne : √r ≠ 0 := (sqrt_pos.2 hr.1).ne'
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hm : 1 - r ≠ 0 := by linarith [hr.2]
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hK_ne : legendreK r ≠ 0 := (legendreK_pos_of_mem_Ioo hr).ne'
  have hr32 : r ^ (3 / 2 : ℝ) = r * √r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hr.1, rpow_one, ← sqrt_eq_rpow]
  rw [hr32, complModulus_sq_of_mem_Ioo hr]
  field_simp [hr.1.ne', hs_r_ne, hp, hm, h1r, hK_ne]; rw [sq_sqrt hr.1.le]; ring

/-- Lemma 2.19 `(8)`:
$(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / (\sqrt{r}(1 - r)\mathcal{K}(r))$ increases on
$(0, 1)$. -/
theorem strictMonoOn_mylemma8 :
    StrictMonoOn (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) /
      (√r * (1 - r) * legendreK r)) (Ioo 0 1) := by
  refine strictMonoOn_Ioo_of_deriv_pos (fun _ hr ↦ hasDerivAt_mylemma8 hr) fun r hr ↦ ?_
  have hf1 : 0 < (1 + r) * legendreK r - legendreEc r := by
    have := legendreEc_lt_legendreK hr; have := legendreK_pos_of_mem_Ioo hr; nlinarith [hr.1]
  have hf2 : 0 < 2 * legendreEc r - complModulus r ^ 2 * legendreK r := by
    rw [complModulus_sq_of_mem_Ioo hr]
    linarith [one_sub_sq_mul_legendreK_le_legendreEc (by nlinarith [hr.1, hr.2] : r ^ 2 < 1),
      legendreEc_pos r]
  exact div_pos (mul_pos hf1 hf2)
    (mul_pos (mul_pos (mul_pos (mul_pos two_pos (rpow_pos_of_pos hr.1 _)) (by linarith [hr.1]))
      (sq_pos_of_pos (by linarith [hr.2]))) (sq_pos_of_pos (legendreK_pos_of_mem_Ioo hr)))

/-- Lemma 2.19 `(8)`:
$\lim_{r \to 0^+} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / (\sqrt{r}(1 - r)\mathcal{K}(r)) = 0$.
-/
theorem tendsto_mylemma8_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) /
      (√r * (1 - r) * legendreK r)) (𝓝[>] 0) (𝓝 0) := by
  have hfac2 : Tendsto (fun r : ℝ ↦ √r / ((1 - r) * legendreK r)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div
      (((continuous_one_sub.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
        ((continuousOn_legendreK.continuousAt nhds_sq_lt_one).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))))
      (by simp [legendreK_zero, pi_ne_zero])
    rw [sqrt_zero, sub_zero, legendreK_zero, one_mul, zero_div] at h; exact h.congr fun _ ↦ rfl
  have hprod := tendsto_psiNum_div_self_nhdsGT_zero.mul hfac2; rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hs_ne : √r ≠ 0 := (sqrt_pos.2 hr.1).ne'; have hm : 1 - r ≠ 0 := by linarith [hr.2]
  have hK : legendreK r ≠ 0 := (legendreK_pos_of_mem_Ioo hr).ne'
  field_simp [hr.1.ne', hs_ne, hm, hK]; rw [sq_sqrt hr.1.le]; ring

/-- Lemma 2.19 `(8)`:
$\lim_{r \to 1^-} (\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / (\sqrt{r}(1 - r)\mathcal{K}(r)) =
+\infty$. -/
theorem tendsto_mylemma8_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) /
      (√r * (1 - r) * legendreK r)) (𝓝[<] 1) atTop := by
  have hden : Tendsto (fun r : ℝ ↦ √r * (1 - r) * legendreK r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1mK : Tendsto (fun r : ℝ ↦ (1 - r) * legendreK r) (𝓝[<] 1) (𝓝 0) := by
        have h := tendsto_one_sub_sq_mul_legendreK_nhdsLT_one.div
          ((continuous_one_add.tendsto 1).mono_left nhdsWithin_le_nhds) (by norm_num)
        rw [zero_div] at h
        refine h.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hp : 1 + r ≠ 0 := by linarith [hr.1]
        dsimp only [Pi.div_apply]; field_simp [hp]; ring
      simpa [mul_assoc] using ((continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds).mul h1mK
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact mul_pos (mul_pos (sqrt_pos.2 hr.1) (by linarith [hr.2])) (legendreK_pos_of_mem_Ioo hr)
  have h := tendsto_psiNum_nhdsLT_one.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)
  refine h.congr fun r ↦ ?_
  dsimp only [Function.comp_def]; rw [div_eq_mul_inv]

/-- Positivity of $(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) / (\sqrt{r}(1 - r)\mathcal{K}(r))$ on
$(0, 1)$. -/
theorem mylemma8_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < (legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r) :=
  pos_of_strictMonoOn_nhdsGT strictMonoOn_mylemma8 tendsto_mylemma8_nhdsGT_zero hr

/-- Lemma 2.19 `(8)`: there exists a unique $s_0 \in (0, 1)$ where the ratio equals
$1$. -/
theorem existsUnique_mylemma8_eq_one :
    ∃! s₀ ∈ Ioo (0 : ℝ) 1,
      (legendreEc s₀ - (1 - s₀) * legendreK s₀) / (√s₀ * (1 - s₀) * legendreK s₀) = 1 := by
  set f8 := fun r : ℝ ↦ (legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r)
  have ha_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), f8 r < 1 :=
    (tendsto_order.1 tendsto_mylemma8_nhdsGT_zero).2 1 zero_lt_one
  obtain ⟨a, ha_lt, ha_mem⟩ := (ha_ev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hb_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 < f8 r :=
    (tendsto_atTop.1 tendsto_mylemma8_nhdsLT_one 2).mono fun _ h ↦ by linarith
  obtain ⟨b, hb_gt, hb_mem⟩ := (hb_ev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hab : a < b := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hba
    · linarith
    · linarith [strictMonoOn_mylemma8 hb_mem ha_mem hba]
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  obtain ⟨s₀, hs₀_cc, hs₀_eq⟩ := intermediate_value_Icc hab.le
    (fun x hx ↦ (hasDerivAt_mylemma8 (hsub hx)).continuousAt.continuousWithinAt)
    ⟨ha_lt.le, hb_gt.le⟩
  refine ⟨s₀, ⟨hsub hs₀_cc, hs₀_eq⟩, fun s ⟨hs_ioo, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · linarith [strictMonoOn_mylemma8 hs_ioo (hsub hs₀_cc) hlt]
  · rfl
  · linarith [strictMonoOn_mylemma8 (hsub hs₀_cc) hs_ioo hgt]

/-- Strict upper bound $f_8(r) < 1$ for $r \in (0, s_0)$ when $f_8(s_0) = 1$. -/
theorem mylemma8_lt_one_of_lt {s₀ r : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hs₀_eq : (legendreEc s₀ - (1 - s₀) * legendreK s₀) / (√s₀ * (1 - s₀) * legendreK s₀) = 1)
    (hr : r ∈ Ioo (0 : ℝ) s₀) :
    (legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r) < 1 := by
  linarith [hs₀_eq, strictMonoOn_mylemma8 ⟨hr.1, hr.2.trans hs₀.2⟩ hs₀ hr.2]

/-- Strict lower bound $1 < f_8(r)$ for $r \in (s_0, 1)$ when $f_8(s_0) = 1$. -/
theorem one_lt_mylemma8_of_gt {s₀ r : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hs₀_eq : (legendreEc s₀ - (1 - s₀) * legendreK s₀) / (√s₀ * (1 - s₀) * legendreK s₀) = 1)
    (hr : r ∈ Ioo s₀ 1) :
    1 < (legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r) := by
  linarith [hs₀_eq, strictMonoOn_mylemma8 hs₀ ⟨hs₀.1.trans hr.1, hr.2⟩ hr.1]

private lemma strictMonoOn_sqrt_mul_legendreKCompl :
    StrictMonoOn (fun r : ℝ ↦ √r * legendreKCompl r) (Ioo 0 1) := by
  have heq : ∀ r ∈ Ioo (0 : ℝ) 1,
      √r * legendreKCompl r = complModulus (complModulus r) ^ (1 / 2 : ℝ) *
        legendreK (complModulus r) := fun r hr ↦ by
    rw [complModulus_complModulus hr.1.le hr.2.le, sqrt_eq_rpow, legendreKCompl_def]
  intro r hr s hs hrs
  dsimp only; rw [heq r hr, heq s hs]
  exact strictAntiOn_complModulus_rpow_mul_legendreK le_rfl
    ⟨(complModulus_pos_of_mem_Ioo hs).le, complModulus_lt_one_of_mem_Ioo hs⟩
    ⟨(complModulus_pos_of_mem_Ioo hr).le, complModulus_lt_one_of_mem_Ioo hr⟩
    (strictAntiOn_complModulus_Icc ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hrs)

private lemma tendsto_sqrt_mul_legendreKCompl_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ √r * legendreKCompl r) (𝓝[>] 0) (𝓝 0) := by
  have h :=
    (tendsto_complModulus_rpow_mul_legendreK_nhdsLT_one (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_complModulus_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  dsimp only [Function.comp_def]
  rw [complModulus_complModulus hr.1.le hr.2.le, sqrt_eq_rpow, legendreKCompl_def]

private lemma tendsto_sqrt_mul_legendreKCompl_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ √r * legendreKCompl r) (𝓝[<] 1) (𝓝 (π / 2)) := by
  simpa using ((continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds).mul
    tendsto_legendreKCompl_nhdsLT_one

/-- Factorization of $\mu(r)\psi(r)$ in Lemma 2.21 on $(0, 1)$. -/
theorem grotzschModulus_mul_psi_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschModulus r * psi r =
      π * (√r * legendreKCompl r) *
        ((legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r)) *
        (1 / ((legendreEcCompl r - r * legendreKCompl r) / (1 - r))) := by
  rw [grotzschModulus_def, psi_def]
  have hs_ne : √r ≠ 0 := (sqrt_pos.2 hr.1).ne'; have hm : 1 - r ≠ 0 := by linarith [hr.2]
  have hK : legendreK r ≠ 0 := (legendreK_pos_of_mem_Ioo hr).ne'
  have hden : legendreEcCompl r - r * legendreKCompl r ≠ 0 := (psiDen_pos hr).ne'
  field_simp [hs_ne, hm, hK, hden]

/-- Lemma 2.21: $r \mapsto \mu(r)\psi(r)$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_grotzschModulus_mul_psi :
    StrictMonoOn (fun r : ℝ ↦ grotzschModulus r * psi r) (Ioo 0 1) := by
  intro r hr s hs hrs
  dsimp only; rw [grotzschModulus_mul_psi_eq hr, grotzschModulus_mul_psi_eq hs]
  have ha1 := mul_pos (sqrt_pos.2 hr.1) (legendreKCompl_pos_of_mem_Ioo hr)
  have hc1 : 0 < 1 / ((legendreEcCompl r - r * legendreKCompl r) / (1 - r)) :=
    one_div_pos.2 (psiDen_div_one_sub_mem_Ioo hr).1
  exact mul_lt_mul''
    (mul_lt_mul'' (mul_lt_mul_of_pos_left (strictMonoOn_sqrt_mul_legendreKCompl hr hs hrs) pi_pos)
      (strictMonoOn_mylemma8 hr hs hrs) (mul_pos pi_pos ha1).le (mylemma8_pos hr).le)
    (one_div_lt_one_div_of_lt (psiDen_div_one_sub_mem_Ioo hs).1
      (strictAntiOn_psiDen_div_one_sub hr hs hrs))
    (mul_pos (mul_pos pi_pos ha1) (mylemma8_pos hr)).le hc1.le

/-- Lemma 2.21: $\lim_{r \to 0^+} \mu(r)\psi(r) = 0$. -/
theorem tendsto_grotzschModulus_mul_psi_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ grotzschModulus r * psi r) (𝓝[>] 0) (𝓝 0) := by
  have h := (((tendsto_sqrt_mul_legendreKCompl_nhdsGT_zero.const_mul π).mul
      tendsto_mylemma8_nhdsGT_zero).mul
    (tendsto_psiDen_div_one_sub_nhdsGT_zero.inv₀ one_ne_zero))
  simp only [mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [grotzschModulus_mul_psi_eq hr, one_div]

/-- Lemma 2.21: $\lim_{r \to 1^-} \mu(r)\psi(r) = +\infty$. -/
theorem tendsto_grotzschModulus_mul_psi_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ grotzschModulus r * psi r) (𝓝[<] 1) atTop := by
  have h12 : Tendsto (fun r : ℝ ↦ π * (√r * legendreKCompl r) *
      ((legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r)))
      (𝓝[<] 1) atTop :=
    Filter.Tendsto.pos_mul_atTop (mul_pos pi_pos pi_div_two_pos)
      (tendsto_sqrt_mul_legendreKCompl_nhdsLT_one.const_mul π) tendsto_mylemma8_nhdsLT_one
  have hf4_pos : Tendsto (fun r : ℝ ↦ (legendreEcCompl r - r * legendreKCompl r) / (1 - r))
      (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_psiDen_div_one_sub_nhdsLT_one, by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (psiDen_div_one_sub_mem_Ioo hr).1⟩
  have h3 := tendsto_inv_nhdsGT_zero.comp hf4_pos
  have hprod : Tendsto (fun r : ℝ ↦ π * (√r * legendreKCompl r) *
      ((legendreEc r - (1 - r) * legendreK r) / (√r * (1 - r) * legendreK r)) *
      ((legendreEcCompl r - r * legendreKCompl r) / (1 - r))⁻¹) (𝓝[<] 1) atTop := by
    rw [tendsto_atTop] at h12 h3 ⊢
    intro B
    filter_upwards [h12 (max B 1), h3 1] with r hr1 hr2
    dsimp only [Function.comp_def] at hr2
    have hB : B ≤ max B 1 := le_max_left B 1
    have h1 : 1 ≤ max B 1 := le_max_right B 1
    nlinarith
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [grotzschModulus_mul_psi_eq hr, one_div]

/-- Positivity of $\mu(r)\psi(r)$ on $(0, 1)$. -/
theorem grotzschModulus_mul_psi_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < grotzschModulus r * psi r :=
  pos_of_strictMonoOn_nhdsGT strictMonoOn_grotzschModulus_mul_psi
    tendsto_grotzschModulus_mul_psi_nhdsGT_zero hr

end Papers.arxiv_1111_3812
