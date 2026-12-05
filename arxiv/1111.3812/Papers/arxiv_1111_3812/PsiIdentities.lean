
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

public import Papers.arxiv_1111_3812.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_1111_3812.EllipticBounds
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Functional Identities, Special Values, and ADV Bounds for $\psi$

This module formalizes the functional identities, special value, Grötzsch-ring remark, and
Anderson--Duren--Vamanamurthy (ADV) two-sided bounds for the Vuorinen--Zhang quotient function
$\psi(r) = \frac{2(\mathcal{E}(r) - (1 - r)\mathcal{K}(r))}{\mathcal{E}'(r) - r\mathcal{K}'(r)}$
from Matti Vuorinen and Xiaohui Zhang, *On exterior moduli of quadrilaterals and special
functions* (`arXiv:1111.3812v4`):

1. Positivity of $\psi$ on $(0, 1)$ (`psi_pos`).
2. Theorem 1.7: the functional identities
   $$\psi(r^2)\psi\left(\left(\frac{1 - r}{1 + r}\right)^2\right) = 1, \qquad
     \psi\left(\frac{1 - r}{1 + r}\right)\psi\left(\frac{1 - r'}{1 + r'}\right) = 1, \qquad
     \psi(r)\psi\left(\left(\frac{1 - \sqrt{r}}{1 + \sqrt{r}}\right)^2\right) = 1$$
   for $r \in (0, 1)$.
3. Corollary 3.3: $\psi(3 - 2\sqrt{2}) = 1$.
4. Remark 3.4: $\mu(r^2)\mu(((1 - r)/(1 + r))^2) = \pi^2$ and
   $\psi(r)^{-1} = \psi(((1 - \sqrt{r})/(1 + \sqrt{r}))^2)$ for $r \in (0, 1)$.
5. The Anderson--Duren--Vamanamurthy inequality (1.6):
   $$\frac{\pi r}{(1 - r)^2} < \psi(r) < \frac{16 r}{\pi (1 - r)^2}$$
   for $r \in (0, 1)$, deduced from strict monotonicity of $(1 - r)^2\psi(r)/r$ on $(0, 1)$.

## Main declarations

* `psi_pos`: positivity of $\psi(r)$ on $(0, 1)$.
* `psi_sq_mul_psi_mobius_sq`, `psi_mobius_mul_psi_mobius_compl`, `psi_mul_psi_mobius_sqrt`:
  functional identities of Theorem 1.7.
* `psi_three_sub_two_mul_sqrt_two`: special value $\psi(3 - 2\sqrt{2}) = 1$
  (Corollary 3.3).
* `grotzschModulus_sq_mul_grotzschModulus_mobius_sq`, `inv_psi_eq_psi_mobius_sqrt`:
  identities of Remark 3.4.
* `strictMonoOn_one_sub_sq_mul_psi_div_self`, `pi_mul_div_one_sub_sq_lt_psi`,
  `psi_lt_sixteen_mul_div_pi_mul_one_sub_sq`: strict monotonicity of $(1 - r)^2\psi(r)/r$ and the
  two-sided Anderson--Duren--Vamanamurthy inequality (1.6).

## Source correspondence

* `vz20130411.tex` (`arXiv:1111.3812v4`):
  - Display (1.6): `strictMonoOn_one_sub_sq_mul_psi_div_self`,
    `pi_mul_div_one_sub_sq_lt_psi`, `psi_lt_sixteen_mul_div_pi_mul_one_sub_sq`.
  - Theorem 1.7: `psi_sq_mul_psi_mobius_sq`, `psi_mobius_mul_psi_mobius_compl`,
    `psi_mul_psi_mobius_sqrt`.
  - Corollary 3.3: `psi_three_sub_two_mul_sqrt_two`.
  - Remark 3.4: `grotzschModulus_sq_mul_grotzschModulus_mobius_sq`, `inv_psi_eq_psi_mobius_sqrt`.
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

/-! ### 1. Positivity of $\psi$ on $(0, 1)$ -/

private lemma strictAntiOn_psi_den :
    StrictAntiOn (fun r : ℝ ↦ legendreEcCompl r - r * legendreKCompl r) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
  · intro r hr
    have hcomp : ContinuousAt (fun x : ℝ ↦ √(1 - x ^ 2)) r :=
      ((continuous_const.sub (continuous_pow 2)).sqrt).continuousAt
    have hsq : √(1 - r ^ 2) ^ 2 < 1 := by
      rw [sq_sqrt (by nlinarith [hr.1, hr.2])]
      nlinarith [hr.1, hr.2]
    have hK : ContinuousAt legendreKCompl r :=
      (continuousOn_legendreK.continuousAt (mem_nhds_iff.2
        ⟨{k : ℝ | k ^ 2 < 1}, Subset.rfl, isOpen_lt (continuous_pow 2) continuous_const,
          hsq⟩)).comp (f := fun x : ℝ ↦ √(1 - x ^ 2)) hcomp
    have hE : ContinuousAt legendreEcCompl r :=
      (continuous_legendreEc.continuousAt).comp (f := fun x : ℝ ↦ √(1 - x ^ 2)) hcomp
    exact (hE.sub (continuousAt_id.mul hK)).continuousWithinAt
  · intro r hr
    have hx : r ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ioc] at hr
    rw [(hasDerivAt_psi_den hx).deriv]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (sub_pos.2 (legendreEcCompl_lt_legendreKCompl hx)))
      (by linarith [hx.1])

private lemma psi_den_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < legendreEcCompl r - r * legendreKCompl r := by
  have h1 : legendreEcCompl 1 - 1 * legendreKCompl 1 = 0 := by
    simp [legendreEcCompl_def, legendreKCompl_def, legendreEc_zero, legendreK_zero]
  rw [← h1]
  exact strictAntiOn_psi_den ⟨hr.1, hr.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hr.2

/-- Positivity of $\psi$: $\psi(r) > 0$ for all $r \in (0, 1)$. -/
theorem psi_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < psi r := by
  rw [psi_def]
  exact div_pos (mul_pos two_pos (sub_pos.2 (one_sub_mul_legendreK_lt_legendreEc hr)))
    (psi_den_pos hr)

/-! ### 2. Functional Identities (Theorem 1.7) -/

private lemma mobius_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) / (1 + r) ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < 1 + r := by linarith [hr.1]
  exact ⟨div_pos (by linarith [hr.2]) hp, (div_lt_one hp).2 (by linarith [hr.1])⟩

/-- First functional identity of Theorem 1.7: for $r \in (0, 1)$,
$\psi(r^2)\psi(((1 - r)/(1 + r))^2) = 1$. -/
theorem psi_sq_mul_psi_mobius_sq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi (r ^ 2) * psi (((1 - r) / (1 + r)) ^ 2) = 1 := by
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hden1 : legendreEcCompl (r ^ 2) - r ^ 2 * legendreKCompl (r ^ 2) ≠ 0 :=
    (psi_den_pos hr2).ne'
  have hnum1 : legendreEc (r ^ 2) - (1 - r ^ 2) * legendreK (r ^ 2) ≠ 0 :=
    (sub_pos.2 (one_sub_mul_legendreK_lt_legendreEc hr2)).ne'
  have hpsi_mob : psi (((1 - r) / (1 + r)) ^ 2) =
      (legendreEcCompl (r ^ 2) - r ^ 2 * legendreKCompl (r ^ 2)) /
        (2 * (legendreEc (r ^ 2) - (1 - r ^ 2) * legendreK (r ^ 2))) := by
    rw [psi_def, mytransf_legendreK hr, mytransf_legendreKCompl hr,
      mytransf_legendreEc hr, mytransf_legendreEcCompl hr]
    have hnum_eq :
        2 * ((legendreEcCompl (r ^ 2) + (r + r ^ 2 + r ^ 3) * legendreKCompl (r ^ 2)) /
            (1 + r) ^ 2 -
          (1 - ((1 - r) / (1 + r)) ^ 2) * ((1 + r) ^ 2 / 4 * legendreKCompl (r ^ 2))) =
        2 * (legendreEcCompl (r ^ 2) - r ^ 2 * legendreKCompl (r ^ 2)) / (1 + r) ^ 2 := by
      field_simp [hp]
      ring
    have hden_eq :
        (4 * legendreEc (r ^ 2) - (3 - 2 * r ^ 2 - r ^ 4) * legendreK (r ^ 2)) / (1 + r) ^ 2 -
          ((1 - r) / (1 + r)) ^ 2 * ((1 + r) ^ 2 * legendreK (r ^ 2)) =
        4 * (legendreEc (r ^ 2) - (1 - r ^ 2) * legendreK (r ^ 2)) / (1 + r) ^ 2 := by
      field_simp [hp]
      ring
    rw [hnum_eq, hden_eq]
    field_simp [hp, hnum1]
    norm_num
  rw [psi_def, hpsi_mob]
  field_simp [hden1, hnum1]

/-- Second functional identity of Theorem 1.7: for $r \in (0, 1)$,
$\psi\left(\frac{1 - r}{1 + r}\right)\psi\left(\frac{1 - r'}{1 + r'}\right) = 1$. -/
theorem psi_mobius_mul_psi_mobius_compl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi ((1 - r) / (1 + r)) * psi ((1 - complModulus r) / (1 + complModulus r)) = 1 := by
  have hm := mobius_mem_Ioo hr
  set s : ℝ := √((1 - r) / (1 + r))
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.2 hm.1, (Real.sqrt_lt' zero_lt_one).2 (by linarith [hm.2])⟩
  have hs2 : s ^ 2 = (1 - r) / (1 + r) := sq_sqrt hm.1.le
  have hp : 0 < 1 + r := by linarith [hr.1]
  have hprod : (1 + r) * s = complModulus r := by
    rw [show 1 + r = √((1 + r) ^ 2) from (sqrt_sq hp.le).symm, ← sqrt_mul (sq_nonneg _),
      complModulus_def]
    congr 1
    field_simp [hp.ne']
    ring
  have hcompl : ((1 - s) / (1 + s)) ^ 2 = (1 - complModulus r) / (1 + complModulus r) := by
    have hs_pos : 1 + s ≠ 0 := by linarith [hs.1]
    have hc_pos : 1 + complModulus r ≠ 0 := by linarith [complModulus_pos_of_mem_Ioo hr]
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hs_pos) hc_pos]
    have hsub : (1 - s) ^ 2 = 1 + s ^ 2 - 2 * s := by ring
    have hadd : (1 + s) ^ 2 = 1 + s ^ 2 + 2 * s := by ring
    rw [hsub, hadd, hs2, ← hprod]
    field_simp [hp.ne']
    ring
  have hid := psi_sq_mul_psi_mobius_sq hs
  rwa [hs2, hcompl] at hid

/-- Square-root involution identity from Theorem 1.7: for $r \in (0, 1)$,
$\psi(r)\psi\left(\left(\frac{1 - \sqrt{r}}{1 + \sqrt{r}}\right)^2\right) = 1$. -/
theorem psi_mul_psi_mobius_sqrt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi r * psi (((1 - √r) / (1 + √r)) ^ 2) = 1 := by
  have hs : √r ∈ Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.2 hr.1, (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])⟩
  have hid := psi_sq_mul_psi_mobius_sq hs
  rwa [sq_sqrt hr.1.le] at hid

/-! ### 3. Special Value (Corollary 3.3) and Remark 3.4 -/

/-- Corollary 3.3: $\psi(3 - 2\sqrt{2}) = 1$. -/
theorem psi_three_sub_two_mul_sqrt_two : psi (3 - 2 * √2) = 1 := by
  set r : ℝ := 1 / √2
  have hsqrt2 : 1 < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 hsqrt2⟩
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hcompl : complModulus r = r := by
    rw [complModulus_def]
    have hsub : 1 - r ^ 2 = r ^ 2 := by
      dsimp [r]
      rw [div_pow, one_pow, hsq2]
      norm_num
    rw [hsub, sqrt_sq hr.1.le]
  have hmob : (1 - r) / (1 + r) = 3 - 2 * √2 := by
    have hs2_ne : √2 ≠ 0 := by positivity
    have hp_ne : 1 + r ≠ 0 := by linarith [hr.1]
    dsimp [r]
    field_simp [hs2_ne, hp_ne]
    nlinarith
  have hmem : 3 - 2 * √2 ∈ Ioo (0 : ℝ) 1 := by
    rw [← hmob]
    exact mobius_mem_Ioo hr
  have hpos : 0 < psi (3 - 2 * √2) := psi_pos hmem
  have hid := psi_mobius_mul_psi_mobius_compl hr
  rw [hcompl, hmob] at hid
  nlinarith

/-- Grötzsch-ring modular identity from Remark 3.4 (Anderson--Vamanamurthy--Vuorinen 1997,
Exercise 5.68(2)): $\mu(r^2)\mu(((1 - r)/(1 + r))^2) = \pi^2$ for $r \in (0, 1)$. -/
theorem grotzschModulus_sq_mul_grotzschModulus_mobius_sq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschModulus (r ^ 2) * grotzschModulus (((1 - r) / (1 + r)) ^ 2) = π ^ 2 := by
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hK : legendreK (r ^ 2) ≠ 0 := (legendreK_pos_of_mem_Ioo hr2).ne'
  have hKc : legendreKCompl (r ^ 2) ≠ 0 := (legendreKCompl_pos_of_mem_Ioo hr2).ne'
  rw [grotzschModulus_def, grotzschModulus_def, mytransf_legendreK hr, mytransf_legendreKCompl hr]
  field_simp [hp, hK, hKc]
  ring

/-- Reciprocal identity from Remark 3.4: for $r \in (0, 1)$,
$\psi(r)^{-1} = \psi\left(\left(\frac{1 - \sqrt{r}}{1 + \sqrt{r}}\right)^2\right)$. -/
theorem inv_psi_eq_psi_mobius_sqrt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (psi r)⁻¹ = psi (((1 - √r) / (1 + √r)) ^ 2) :=
  inv_eq_of_mul_eq_one_right (psi_mul_psi_mobius_sqrt hr)

/-! ### 4. Anderson--Duren--Vamanamurthy Inequality ((1.6)) -/

private lemma one_sub_sq_mul_psi_div_self_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) ^ 2 * psi r / r =
      4 * ((legendreEc (complModulus ((1 - r) / (1 + r))) -
            complModulus (complModulus ((1 - r) / (1 + r))) ^ 2 *
              legendreK (complModulus ((1 - r) / (1 + r)))) /
          complModulus ((1 - r) / (1 + r)) ^ 2) /
        ((legendreEc ((1 - r) / (1 + r)) -
            complModulus ((1 - r) / (1 + r)) ^ 2 * legendreK ((1 - r) / (1 + r))) /
          ((1 - r) / (1 + r)) ^ 2) := by
  let x : ℝ := (1 - r) / (1 + r)
  have hx : x ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hp_r : 1 + r ≠ 0 := by linarith [hr.1]
  have hp_x : 1 + x ≠ 0 := by linarith [hx.1]
  have hr_eq : (1 - x) / (1 + x) = r := by
    dsimp [x]
    field_simp [hp_r]
    ring
  have hcompl_r : complModulus r = 2 * √x / (1 + x) := by
    rw [complModulus_def]
    have hsqx : √x ^ 2 = x := sq_sqrt hx.1.le
    have hid : 1 - r ^ 2 = (2 * √x / (1 + x)) ^ 2 := by
      rw [div_pow, mul_pow, hsqx]
      dsimp [x]
      field_simp [hp_r]
      ring
    rw [hid, sqrt_sq (div_nonneg (by positivity) (by linarith [hx.1]))]
  have hK_r : legendreK r = (1 + x) / 2 * legendreKCompl x := by
    rw [← hr_eq, legendreK_mobius hx]
  have hE_r : legendreEc r = (legendreEcCompl x + x * legendreKCompl x) / (1 + x) := by
    rw [← hr_eq, legendreEc_mobius hx]
  have hKc_r : legendreKCompl r = (1 + x) * legendreK x := by
    rw [legendreKCompl_def, hcompl_r, legendreK_two_mul_sqrt_div_one_add hx.1.le hx.2]
  have hEc_r : legendreEcCompl r = (2 * legendreEc x - (1 - x ^ 2) * legendreK x) / (1 + x) := by
    rw [legendreEcCompl_def, hcompl_r, legendreEc_two_mul_sqrt_div_one_add hx.1.le hx.2]
  have hden_x : legendreEc x - (1 - x ^ 2) * legendreK x ≠ 0 := by
    have hb := (inv_sq_mul_legendreEc_sub_bounds hx).1
    rw [complModulus_sq_of_mem_Ioo hx, lt_div_iff₀ (sq_pos_of_pos hx.1)] at hb
    have hpos : 0 < π / 4 * x ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hx.1)
    linarith
  have hψ : psi r =
      (legendreEcCompl x - x ^ 2 * legendreKCompl x) /
        (legendreEc x - (1 - x ^ 2) * legendreK x) := by
    rw [psi_def, hK_r, hE_r, hKc_r, hEc_r, ← hr_eq]
    have hnum_eq :
        2 * ((legendreEcCompl x + x * legendreKCompl x) / (1 + x) -
          (1 - (1 - x) / (1 + x)) * ((1 + x) / 2 * legendreKCompl x)) =
        2 * (legendreEcCompl x - x ^ 2 * legendreKCompl x) / (1 + x) := by
      field_simp [hp_x]
      ring
    have hden_eq :
        (2 * legendreEc x - (1 - x ^ 2) * legendreK x) / (1 + x) -
          (1 - x) / (1 + x) * ((1 + x) * legendreK x) =
        2 * (legendreEc x - (1 - x ^ 2) * legendreK x) / (1 + x) := by
      field_simp [hp_x]
      ring
    rw [hnum_eq, hden_eq]
    field_simp [hp_x, hden_x]
  change (1 - r) ^ 2 * psi r / r =
    4 * ((legendreEc (complModulus x) -
          complModulus (complModulus x) ^ 2 * legendreK (complModulus x)) /
        complModulus x ^ 2) /
      ((legendreEc x - complModulus x ^ 2 * legendreK x) / x ^ 2)
  rw [hψ, ← hr_eq, ← legendreEcCompl_def, ← legendreKCompl_def,
    complModulus_complModulus hx.1.le hx.2.le, complModulus_sq_of_mem_Ioo hx]
  have hx_ne : x ≠ 0 := hx.1.ne'
  have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  field_simp [hp_x, hx_ne, h1mx, h1x2, hden_x]
  ring

/-- Strict monotonicity of $(1 - r)^2\psi(r)/r$ on $(0, 1)$. -/
theorem strictMonoOn_one_sub_sq_mul_psi_div_self :
    StrictMonoOn (fun r : ℝ ↦ (1 - r) ^ 2 * psi r / r) (Ioo 0 1) := by
  intro r hr s hs hrs
  dsimp only
  rw [one_sub_sq_mul_psi_div_self_eq hr, one_sub_sq_mul_psi_div_self_eq hs]
  set xr : ℝ := (1 - r) / (1 + r)
  set xs : ℝ := (1 - s) / (1 + s)
  have hxr : xr ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hxs : xs ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hs
  have hxs_lt_xr : xs < xr := by
    dsimp [xs, xr]
    rw [div_lt_div_iff₀ (by linarith [hs.1]) (by linarith [hr.1])]
    nlinarith
  have hcxr : complModulus xr ∈ Ioo (0 : ℝ) 1 := complModulus_mem_Ioo hxr
  have hcxs : complModulus xs ∈ Ioo (0 : ℝ) 1 := complModulus_mem_Ioo hxs
  have hcxr_lt_cxs : complModulus xr < complModulus xs := by
    rw [complModulus_def, complModulus_def]
    have hxr_sq : xr ^ 2 < 1 := by nlinarith [hxr.1, hxr.2]
    have hxs_sq : xs ^ 2 < xr ^ 2 := by nlinarith [hxs.1, hxs_lt_xr]
    exact sqrt_lt_sqrt (by linarith) (by linarith)
  have hA := strictMonoOn_inv_sq_mul_legendreEc_sub hcxr hcxs hcxr_lt_cxs
  have hB := strictMonoOn_inv_sq_mul_legendreEc_sub hxs hxr hxs_lt_xr
  dsimp only at hA hB
  have hAs_pos : 0 < (legendreEc (complModulus xs) -
      complModulus (complModulus xs) ^ 2 * legendreK (complModulus xs)) /
      complModulus xs ^ 2 :=
    lt_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hcxs).1
  have hBs_pos : 0 < (legendreEc xs - complModulus xs ^ 2 * legendreK xs) / xs ^ 2 :=
    lt_trans (by positivity) (inv_sq_mul_legendreEc_sub_bounds hxs).1
  exact div_lt_div₀ (mul_lt_mul_of_pos_left hA (by norm_num)) hB.le
    (mul_nonneg (by norm_num) hAs_pos.le) hBs_pos

/-- Lower Anderson--Duren--Vamanamurthy inequality (1.6): for $r \in (0, 1)$,
$\frac{\pi r}{(1 - r)^2} < \psi(r)$. -/
theorem pi_mul_div_one_sub_sq_lt_psi {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    π * r / (1 - r) ^ 2 < psi r := by
  have hx : (1 - r) / (1 + r) ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hA := inv_sq_mul_legendreEc_sub_bounds (complModulus_mem_Ioo hx)
  have hB := inv_sq_mul_legendreEc_sub_bounds hx
  have hB_pos : 0 < (legendreEc ((1 - r) / (1 + r)) -
      complModulus ((1 - r) / (1 + r)) ^ 2 * legendreK ((1 - r) / (1 + r))) /
      ((1 - r) / (1 + r)) ^ 2 :=
    lt_trans (by positivity) hB.1
  have hquot : π < (1 - r) ^ 2 * psi r / r := by
    rw [one_sub_sq_mul_psi_div_self_eq hr, lt_div_iff₀ hB_pos]
    nlinarith [pi_pos, hA.1, hB.2]
  have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith [hr.2])
  rw [div_lt_iff₀ h1r]
  rw [lt_div_iff₀ hr.1] at hquot
  linarith

/-- Upper Anderson--Duren--Vamanamurthy inequality (1.6): for $r \in (0, 1)$,
$\psi(r) < \frac{16 r}{\pi (1 - r)^2}$. -/
theorem psi_lt_sixteen_mul_div_pi_mul_one_sub_sq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    psi r < 16 * r / (π * (1 - r) ^ 2) := by
  have hx : (1 - r) / (1 + r) ∈ Ioo (0 : ℝ) 1 := mobius_mem_Ioo hr
  have hA := inv_sq_mul_legendreEc_sub_bounds (complModulus_mem_Ioo hx)
  have hB := inv_sq_mul_legendreEc_sub_bounds hx
  have hB_pos : 0 < (legendreEc ((1 - r) / (1 + r)) -
      complModulus ((1 - r) / (1 + r)) ^ 2 * legendreK ((1 - r) / (1 + r))) /
      ((1 - r) / (1 + r)) ^ 2 :=
    lt_trans (by positivity) hB.1
  have hquot : (1 - r) ^ 2 * psi r / r < 16 / π := by
    rw [one_sub_sq_mul_psi_div_self_eq hr, div_lt_div_iff₀ hB_pos pi_pos]
    nlinarith [pi_pos, hA.2, hB.1]
  have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith [hr.2])
  rw [lt_div_iff₀ (mul_pos pi_pos h1r)]
  rw [div_lt_div_iff₀ hr.1 pi_pos] at hquot
  linarith

end Papers.arxiv_1111_3812
