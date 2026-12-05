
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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Preliminaries on Complete Elliptic Integrals, Derivatives, and Landen Transformations

This module defines the special functions and establishes the derivative and Landen
transformation identities from Sections 1 and 2 of Matti Vuorinen and Xiaohui Zhang, *On exterior
moduli of quadrilaterals and special functions* (`arXiv:1111.3812v4`):

- The complementary modulus $r' = \sqrt{1 - r^2}$ (`complModulus`), complementary complete
  elliptic integrals $\mathcal{K}'(r) = \mathcal{K}(r')$ (`legendreKCompl`) and
  $\mathcal{E}'(r) = \mathcal{E}(r')$ (`legendreEcCompl`), the Vuorinen--Zhang quotient
  $\psi(r) = \frac{2(\mathcal{E}(r) - (1 - r)\mathcal{K}(r))}{\mathcal{E}'(r) - r\mathcal{K}'(r)}$
  (`psi`), the Grötzsch ring modulus $\mu(r) = \frac{\pi}{2}\frac{\mathcal{K}'(r)}{\mathcal{K}(r)}$
  (`grotzschModulus`), and the binary power mean $H_p(x, y)$ (`powerMean`).
- Basic positivity, involution, and betweenness APIs for these functions on $(0, 1)$.
- Derivative formulas for $\mathcal{K}'$, $\mathcal{E}'$, $\mathcal{E}(r) - r'^2\mathcal{K}(r)$,
  $\mathcal{K}(r) - \mathcal{E}(r)$, $\mathcal{E}(r) - (1 - r)\mathcal{K}(r)$,
  $\mathcal{E}'(r) - r\mathcal{K}'(r)$, and $\mu(r)$ on $(0, 1)$.
- Descending Landen transformations for $\mathcal{K}((1 - r)/(1 + r))$ and
  $\mathcal{E}((1 - r)/(1 + r))$, and the four quadratic-argument Landen identities at
  $t^2 = ((1 - r)/(1 + r))^2$.

## Main declarations

* `complModulus`, `legendreKCompl`, `legendreEcCompl`, `psi`, `grotzschModulus`, `powerMean`:
  core definitions and basic algebraic/positivity/betweenness APIs.
* `hasDerivAt_legendreKCompl`, `hasDerivAt_legendreEcCompl`,
  `hasDerivAt_legendreEc_sub_complModulus_sq_mul_legendreK`, `hasDerivAt_legendreK_sub_legendreEc`,
  `hasDerivAt_psi_num`, `hasDerivAt_psi_den`, `hasDerivAt_grotzschModulus`: modulus derivatives.
* `legendreK_mobius`, `legendreEc_mobius`, `mytransf_legendreK`, `mytransf_legendreKCompl`,
  `mytransf_legendreEc`, `mytransf_legendreEcCompl`: Landen transformation identities.

## Source correspondence

* `vz20130411.tex` (`arXiv:1111.3812v4`):
  - Display (1.3): `psi`, `psi_def`.
  - Theorem 1.11: `powerMean`, `powerMean_def`.
  - Displays (2.1)--(2.3): `complModulus`, `legendreKCompl`, `legendreEcCompl`,
    `hasDerivAt_legendreEc_sub_complModulus_sq_mul_legendreK`,
    `hasDerivAt_legendreK_sub_legendreEc`.
  - Displays (2.5) and (2.7): `legendreK_mobius`, `legendreEc_mobius`.
  - Lemma 2.8 ((2.9)--(2.12)): `mytransf_legendreK`,
    `mytransf_legendreKCompl`, `mytransf_legendreEc`, `mytransf_legendreEcCompl`.
  - Display (2.20): `grotzschModulus`, `grotzschModulus_def`.
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

/-! ### 1. Core Definitions -/

/-- The complementary modulus $r' = \sqrt{1 - r^2}$. -/
@[expose] noncomputable def complModulus (r : ℝ) : ℝ := √(1 - r ^ 2)

/-- Definitional expansion of `complModulus`. -/
theorem complModulus_def (r : ℝ) : complModulus r = √(1 - r ^ 2) := rfl

/-- The complementary complete elliptic integral of the first kind
$\mathcal{K}'(r) = \mathcal{K}(r')$. -/
@[expose] noncomputable def legendreKCompl (r : ℝ) : ℝ := legendreK (complModulus r)

/-- Definitional expansion of `legendreKCompl`. -/
theorem legendreKCompl_def (r : ℝ) : legendreKCompl r = legendreK (complModulus r) := rfl

/-- The complementary complete elliptic integral of the second kind
$\mathcal{E}'(r) = \mathcal{E}(r')$. -/
@[expose] noncomputable def legendreEcCompl (r : ℝ) : ℝ := legendreEc (complModulus r)

/-- Definitional expansion of `legendreEcCompl`. -/
theorem legendreEcCompl_def (r : ℝ) : legendreEcCompl r = legendreEc (complModulus r) := rfl

/-- The Vuorinen--Zhang quotient function
$\psi(r) = \frac{2(\mathcal{E}(r) - (1 - r)\mathcal{K}(r))}{\mathcal{E}'(r) - r\mathcal{K}'(r)}$. -/
@[expose] noncomputable def psi (r : ℝ) : ℝ :=
  2 * (legendreEc r - (1 - r) * legendreK r) / (legendreEcCompl r - r * legendreKCompl r)

/-- Definitional expansion of `psi`. -/
theorem psi_def (r : ℝ) :
    psi r = 2 * (legendreEc r - (1 - r) * legendreK r) /
      (legendreEcCompl r - r * legendreKCompl r) := rfl

/-- The modulus of the Grötzsch ring $\mathbb{B}^2 \setminus [0, r]$,
$\mu(r) = \frac{\pi}{2}\frac{\mathcal{K}'(r)}{\mathcal{K}(r)}$. -/
@[expose] noncomputable def grotzschModulus (r : ℝ) : ℝ :=
  (π / 2) * (legendreKCompl r / legendreK r)

/-- Definitional expansion of `grotzschModulus`. -/
theorem grotzschModulus_def (r : ℝ) :
    grotzschModulus r = (π / 2) * (legendreKCompl r / legendreK r) := rfl

/-- The binary power (Hölder) mean $H_p(x, y)$, equal to $\sqrt{xy}$ for $p = 0$ and
$((x^p + y^p)/2)^{1/p}$ for $p \neq 0$. -/
@[expose] noncomputable def powerMean (p x y : ℝ) : ℝ :=
  if p = 0 then √(x * y) else ((x ^ p + y ^ p) / 2) ^ (1 / p)

/-- Definitional expansion of `powerMean`. -/
theorem powerMean_def (p x y : ℝ) :
    powerMean p x y = if p = 0 then √(x * y) else ((x ^ p + y ^ p) / 2) ^ (1 / p) := rfl

/-! ### 2. Basic Properties of Complementary Moduli and Elliptic Integrals -/

@[simp]
theorem complModulus_zero : complModulus 0 = 1 := by
  simp [complModulus_def]

@[simp]
theorem complModulus_one : complModulus 1 = 0 := by
  simp [complModulus_def]

theorem complModulus_nonneg (r : ℝ) : 0 ≤ complModulus r :=
  sqrt_nonneg _

theorem complModulus_pos {r : ℝ} (hr : r ^ 2 < 1) : 0 < complModulus r :=
  sqrt_pos.2 (sub_pos.2 hr)

theorem complModulus_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < complModulus r :=
  complModulus_pos (by nlinarith [hr.1, hr.2])

theorem complModulus_lt_one {r : ℝ} (hr0 : r ≠ 0) (_hr1 : r ^ 2 ≤ 1) : complModulus r < 1 := by
  rw [complModulus_def, Real.sqrt_lt' zero_lt_one]
  nlinarith [sq_pos_of_ne_zero hr0]

theorem complModulus_lt_one_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : complModulus r < 1 :=
  complModulus_lt_one hr.1.ne' (by nlinarith [hr.1, hr.2])

theorem complModulus_sq {r : ℝ} (hr : r ^ 2 ≤ 1) : complModulus r ^ 2 = 1 - r ^ 2 :=
  sq_sqrt (sub_nonneg.2 hr)

theorem complModulus_sq_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    complModulus r ^ 2 = 1 - r ^ 2 :=
  complModulus_sq (by nlinarith [hr.1, hr.2])

theorem complModulus_sq_lt_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : complModulus r ^ 2 < 1 := by
  rw [complModulus_sq_of_mem_Ioo hr]
  nlinarith [hr.1]

theorem complModulus_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : complModulus r ∈ Ioo (0 : ℝ) 1 :=
  ⟨complModulus_pos_of_mem_Ioo hr, complModulus_lt_one_of_mem_Ioo hr⟩

@[simp]
theorem complModulus_complModulus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    complModulus (complModulus r) = r := by
  have hsq : r ^ 2 ≤ 1 := by nlinarith
  rw [complModulus_def, complModulus_sq hsq, sub_sub_cancel, sqrt_sq hr0]

theorem legendreKCompl_complModulus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    legendreKCompl (complModulus r) = legendreK r := by
  rw [legendreKCompl_def, complModulus_complModulus hr0 hr1]

theorem legendreEcCompl_complModulus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    legendreEcCompl (complModulus r) = legendreEc r := by
  rw [legendreEcCompl_def, complModulus_complModulus hr0 hr1]

theorem legendreK_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < legendreK r :=
  legendreK_pos (by nlinarith [hr.1, hr.2])

theorem legendreKCompl_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < legendreKCompl r :=
  legendreK_pos (complModulus_sq_lt_one hr)

theorem legendreEc_pos_of_mem_Ioo {r : ℝ} (_hr : r ∈ Ioo (0 : ℝ) 1) : 0 < legendreEc r :=
  legendreEc_pos r

theorem legendreEcCompl_pos_of_mem_Ioo {r : ℝ} (_hr : r ∈ Ioo (0 : ℝ) 1) : 0 < legendreEcCompl r :=
  legendreEc_pos (complModulus r)

theorem grotzschModulus_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < grotzschModulus r := by
  rw [grotzschModulus_def]
  exact mul_pos pi_div_two_pos
    (div_pos (legendreKCompl_pos_of_mem_Ioo hr) (legendreK_pos_of_mem_Ioo hr))

theorem one_sub_mul_legendreK_lt_legendreEc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) * legendreK r < legendreEc r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1 : (1 - r ^ 2) * legendreK r ≤ legendreEc r := one_sub_sq_mul_legendreK_le_legendreEc hk
  have h2 : (1 - r) * legendreK r < (1 - r ^ 2) * legendreK r := by
    apply mul_lt_mul_of_pos_right _ (legendreK_pos hk)
    nlinarith [hr.1, hr.2]
  exact h2.trans_le h1

theorem legendreEc_lt_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc r < legendreK r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  calc legendreEc r < π / 2 := by
        by_contra h
        push Not at h
        have heq : legendreEc r = π / 2 := le_antisymm (legendreEc_le_pi_div_two r) h
        rw [legendreEc_eq_pi_div_two_iff] at heq
        linarith [hr.1]
    _ < legendreK r := by
        by_contra h
        push Not at h
        have heq : legendreK r = π / 2 := le_antisymm h (pi_div_two_le_legendreK hk)
        rw [legendreK_eq_pi_div_two_iff hk] at heq
        linarith [hr.1]

theorem legendreEcCompl_lt_legendreKCompl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl r < legendreKCompl r :=
  legendreEc_lt_legendreK (complModulus_mem_Ioo hr)

/-! ### 3. Power Mean API -/

@[simp]
theorem powerMean_zero (x y : ℝ) : powerMean 0 x y = √(x * y) := by
  simp [powerMean_def]

theorem powerMean_of_ne_zero {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    powerMean p x y = ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  simp [powerMean_def, hp]

theorem powerMean_comm (p x y : ℝ) : powerMean p x y = powerMean p y x := by
  rw [powerMean_def, powerMean_def, mul_comm x y, add_comm (x ^ p) (y ^ p)]

@[simp]
theorem powerMean_self (p : ℝ) {x : ℝ} (hx : 0 < x) : powerMean p x x = x := by
  rw [powerMean_def]
  split_ifs with hp
  · rw [← sq, sqrt_sq hx.le]
  · rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero, ← rpow_mul hx.le,
      mul_one_div_cancel hp, rpow_one]

theorem powerMean_pos {p x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < powerMean p x y := by
  rw [powerMean_def]
  split_ifs with hp
  · exact sqrt_pos.2 (mul_pos hx hy)
  · have hsum : 0 < (x ^ p + y ^ p) / 2 :=
      div_pos (add_pos (rpow_pos_of_pos hx p) (rpow_pos_of_pos hy p)) two_pos
    exact rpow_pos_of_pos hsum _

theorem powerMean_one (x y : ℝ) : powerMean 1 x y = (x + y) / 2 := by
  simp [powerMean_of_ne_zero one_ne_zero]

theorem powerMean_neg_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean (-1) x y = 2 * x * y / (x + y) := by
  rw [powerMean_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0), rpow_neg_one, rpow_neg_one,
    show (1 : ℝ) / (-1) = -1 by norm_num, rpow_neg_one]
  field_simp [hx.ne', hy.ne', (add_pos hx hy).ne']
  ring

theorem powerMean_lt_right {p x y : ℝ} (hx : 0 < x) (hxy : x < y) : powerMean p x y < y := by
  have hy : 0 < y := hx.trans hxy
  rw [powerMean_def]
  split_ifs with hp
  · rw [Real.sqrt_lt' hy]
    nlinarith
  · rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · have hpow : y ^ p < x ^ p := rpow_lt_rpow_of_neg hx hxy hp_neg
      have havg : (x ^ p + y ^ p) / 2 > y ^ p := by linarith
      have h1p : 1 / p < 0 := div_neg_of_pos_of_neg zero_lt_one hp_neg
      calc ((x ^ p + y ^ p) / 2) ^ (1 / p) < (y ^ p) ^ (1 / p) :=
            rpow_lt_rpow_of_neg (rpow_pos_of_pos hy p) havg h1p
        _ = y := by rw [← rpow_mul hy.le, mul_one_div_cancel hp, rpow_one]
    · have hpow : x ^ p < y ^ p := rpow_lt_rpow hx.le hxy hp_pos
      have havg : (x ^ p + y ^ p) / 2 < y ^ p := by linarith
      have h1p : 0 < 1 / p := div_pos zero_lt_one hp_pos
      calc ((x ^ p + y ^ p) / 2) ^ (1 / p) < (y ^ p) ^ (1 / p) :=
            rpow_lt_rpow (div_nonneg (add_nonneg (rpow_nonneg hx.le p) (rpow_nonneg hy.le p))
              two_pos.le) havg h1p
        _ = y := by rw [← rpow_mul hy.le, mul_one_div_cancel hp, rpow_one]

theorem left_lt_powerMean {p x y : ℝ} (hx : 0 < x) (hxy : x < y) : x < powerMean p x y := by
  have hy : 0 < y := hx.trans hxy
  rw [powerMean_def]
  split_ifs with hp
  · rw [lt_sqrt hx.le]
    nlinarith
  · rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · have hpow : y ^ p < x ^ p := rpow_lt_rpow_of_neg hx hxy hp_neg
      have havg : (x ^ p + y ^ p) / 2 < x ^ p := by linarith
      have hpos : 0 < (x ^ p + y ^ p) / 2 :=
        div_pos (add_pos (rpow_pos_of_pos hx p) (rpow_pos_of_pos hy p)) two_pos
      have h1p : 1 / p < 0 := div_neg_of_pos_of_neg zero_lt_one hp_neg
      calc x = (x ^ p) ^ (1 / p) := by rw [← rpow_mul hx.le, mul_one_div_cancel hp, rpow_one]
        _ < ((x ^ p + y ^ p) / 2) ^ (1 / p) := rpow_lt_rpow_of_neg hpos havg h1p
    · have hpow : x ^ p < y ^ p := rpow_lt_rpow hx.le hxy hp_pos
      have havg : x ^ p < (x ^ p + y ^ p) / 2 := by linarith
      have h1p : 0 < 1 / p := div_pos zero_lt_one hp_pos
      calc x = (x ^ p) ^ (1 / p) := by rw [← rpow_mul hx.le, mul_one_div_cancel hp, rpow_one]
        _ < ((x ^ p + y ^ p) / 2) ^ (1 / p) := rpow_lt_rpow (rpow_nonneg hx.le p) havg h1p

theorem powerMean_mem_Ioo {p x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    powerMean p x y ∈ Ioo x y :=
  ⟨left_lt_powerMean hx hxy, powerMean_lt_right hx hxy⟩

/-! ### 4. Derivatives in the Modulus ((2.3)) -/

theorem hasDerivAt_complModulus {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt complModulus (-r / complModulus r) r := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
    simpa [sub_eq_add_neg, neg_mul] using ((hasDerivAt_id' r).pow 2).const_sub 1
  refine (hd.sqrt (sub_pos.2 hr).ne').congr_deriv ?_
  rw [complModulus_def]
  field_simp

theorem hasDerivAt_legendreKCompl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreKCompl
      (-(legendreEcCompl r - r ^ 2 * legendreKCompl r) / (r * complModulus r ^ 2)) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs1 : complModulus r ^ 2 < 1 := complModulus_sq_lt_one hr
  have h1 : 1 - complModulus r ^ 2 = r ^ 2 := by linarith [complModulus_sq_of_mem_Ioo hr]
  have hK := (hasDerivAt_legendreK hs1).comp r (hasDerivAt_complModulus hk)
  refine hK.congr_deriv ?_
  simp only [← legendreKCompl_def, ← legendreEcCompl_def, h1]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hc_ne : complModulus r ≠ 0 := (complModulus_pos_of_mem_Ioo hr).ne'
  have hs_ne : complModulus r ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  field_simp [hr_ne, hc_ne, hs_ne]

theorem hasDerivAt_legendreEcCompl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt legendreEcCompl
      (r * (legendreKCompl r - legendreEcCompl r) / complModulus r ^ 2) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs1 : complModulus r ^ 2 < 1 := complModulus_sq_lt_one hr
  have hE := (hasDerivAt_legendreEc hs1).comp r (hasDerivAt_complModulus hk)
  refine hE.congr_deriv ?_
  simp only [← legendreKCompl_def, ← legendreEcCompl_def]
  have hc_ne : complModulus r ≠ 0 := (complModulus_pos_of_mem_Ioo hr).ne'
  have hs_ne : complModulus r ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  field_simp [hc_ne, hs_ne]
  ring

/-- Derivative identity $\frac{d}{dr}(\mathcal{E}(r) - r'^2\mathcal{K}(r)) = r\mathcal{K}(r)$
((2.3)). -/
theorem hasDerivAt_legendreEc_sub_complModulus_sq_mul_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ legendreEc x - complModulus x ^ 2 * legendreK x)
      (r * legendreK r) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have heq : (fun x : ℝ ↦ legendreEc x - complModulus x ^ 2 * legendreK x) =ᶠ[𝓝 r]
      (fun x : ℝ ↦ legendreEc x - (1 - x ^ 2) * legendreK x) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [complModulus_sq_of_mem_Ioo hx]
  have hd : HasDerivAt (fun x : ℝ ↦ legendreEc x - (1 - x ^ 2) * legendreK x)
      ((legendreEc r - legendreK r) / r -
        ((-2 * r) * legendreK r + (1 - r ^ 2) *
          ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))))) r := by
    have h1 := ((hasDerivAt_id' r).pow 2).const_sub 1
    exact (hasDerivAt_legendreEc hk).sub ((h1.congr_deriv (by simp)).mul
      (hasDerivAt_legendreK hk))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.1.ne'
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  field_simp [hr_ne, h1r]
  ring

/-- Derivative identity
$\frac{d}{dr}(\mathcal{K}(r) - \mathcal{E}(r)) = \frac{r\mathcal{E}(r)}{r'^2}$
((2.3)). -/
theorem hasDerivAt_legendreK_sub_legendreEc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ legendreK x - legendreEc x)
      (r * legendreEc r / complModulus r ^ 2) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
  refine ((hasDerivAt_legendreK hk).sub (hasDerivAt_legendreEc hk)).congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.1.ne'
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [hs]
  field_simp [hr_ne, h1r]
  ring

/-- Derivative of the numerator of $\psi$:
$\frac{d}{dr}(\mathcal{E}(r) - (1 - r)\mathcal{K}(r)) = \frac{\mathcal{E}(r)}{1 + r}$. -/
theorem hasDerivAt_psi_num {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ legendreEc x - (1 - x) * legendreK x)
      (legendreEc r / (1 + r)) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub 1
  refine ((hasDerivAt_legendreEc hk).sub (h1.mul (hasDerivAt_legendreK hk))).congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.1.ne'
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  field_simp [hr_ne, h1r, hp]
  ring

/-- Derivative of the denominator of $\psi$:
$\frac{d}{dr}(\mathcal{E}'(r) - r\mathcal{K}'(r)) =
-\frac{\mathcal{K}'(r) - \mathcal{E}'(r)}{1 + r}$. -/
theorem hasDerivAt_psi_den {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ legendreEcCompl x - x * legendreKCompl x)
      (-(legendreKCompl r - legendreEcCompl r) / (1 + r)) r := by
  have h := (hasDerivAt_legendreEcCompl hr).sub
    ((hasDerivAt_id' r).mul (hasDerivAt_legendreKCompl hr))
  refine h.congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hs : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
  have hs_ne : complModulus r ^ 2 ≠ 0 := (pow_pos (complModulus_pos_of_mem_Ioo hr) 2).ne'
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  field_simp [hr_ne, hs_ne, hp]
  rw [hs]
  field_simp [h1r]
  ring

/-- Derivative of the Grötzsch ring modulus:
$\mu'(r) = -\frac{\pi^2}{4 r r'^2 \mathcal{K}(r)^2}$. -/
theorem hasDerivAt_grotzschModulus {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt grotzschModulus
      (-π ^ 2 / (4 * r * complModulus r ^ 2 * legendreK r ^ 2)) r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hK_ne : legendreK r ≠ 0 := (legendreK_pos_of_mem_Ioo hr).ne'
  have hdiv :=
    ((hasDerivAt_legendreKCompl hr).div (hasDerivAt_legendreK hk) hK_ne).const_mul (π / 2)
  have hrel := legendre_relation hr.1 hr.2
  rw [← complModulus_def, ← legendreKCompl_def, ← legendreEcCompl_def] at hrel
  refine hdiv.congr_deriv ?_
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hs : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  rw [hs]
  field_simp [hr_ne, hK_ne, h1r]
  linear_combination -4 * hrel

/-! ### 5. Landen Transformations (Lemma 2.8) -/

/-- Descending Landen transformation (2.5):
$\mathcal{K}\left(\frac{1 - r}{1 + r}\right) = \frac{1 + r}{2}\mathcal{K}'(r)$
for $r \in (0, 1)$. -/
theorem legendreK_mobius {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreK ((1 - r) / (1 + r)) = (1 + r) / 2 * legendreKCompl r := by
  have h := legendreK_eq_one_add_mul_legendreK (complModulus_sq_lt_one hr)
  rw [← complModulus_def, complModulus_complModulus hr.1.le hr.2.le, ← legendreKCompl_def] at h
  have hp : 0 < 1 + r := by linarith [hr.1]
  have h1 : 1 + (1 - r) / (1 + r) = 2 / (1 + r) := by field_simp [hp.ne']; ring
  rw [h1] at h
  field_simp [hp.ne'] at h ⊢
  linarith

/-- Descending Landen transformation (2.7):
$\mathcal{E}\left(\frac{1 - r}{1 + r}\right) = \frac{\mathcal{E}'(r) + r\mathcal{K}'(r)}{1 + r}$
for $r \in (0, 1)$. -/
theorem legendreEc_mobius {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc ((1 - r) / (1 + r)) = (legendreEcCompl r + r * legendreKCompl r) / (1 + r) := by
  have h := legendreEc_eq_one_add_mul_legendreEc (complModulus_sq_lt_one hr)
  rw [← complModulus_def, complModulus_complModulus hr.1.le hr.2.le,
    ← legendreEcCompl_def, ← legendreKCompl_def] at h
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  field_simp [hp] at h ⊢
  linarith

private lemma mobius_sq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ((1 - r) / (1 + r)) ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < 1 + r := by linarith [hr.1]
  have h0 : 0 < (1 - r) / (1 + r) := div_pos (by linarith [hr.2]) hp
  have h1 : (1 - r) / (1 + r) < 1 := (div_lt_one hp).2 (by linarith [hr.1])
  exact ⟨sq_pos_of_pos h0, by nlinarith⟩

/-- Lemma 2.8 ((2.9)): for $r \in (0, 1)$ and $t = (1 - r)/(1 + r)$,
$\mathcal{K}(t^2) = \frac{(1 + r)^2}{4}\mathcal{K}'(r^2)$. -/
theorem mytransf_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreK (((1 - r) / (1 + r)) ^ 2) = (1 + r) ^ 2 / 4 * legendreKCompl (r ^ 2) := by
  set t := (1 - r) / (1 + r)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hr.2]) (by linarith [hr.1])
  have ht1 : t < 1 := (div_lt_one (by linarith [hr.1])).2 (by linarith [hr.1])
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht0, ht1]
  have h1 := legendreK_two_mul_sqrt_div_one_add (sq_nonneg t) ht2_lt
  rw [sqrt_sq ht0] at h1
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hp2 : 1 + r ^ 2 ≠ 0 := by positivity
  have harg : 2 * t / (1 + t ^ 2) = (1 - r ^ 2) / (1 + r ^ 2) := by
    dsimp [t]
    field_simp [hp, hp2]
    ring
  rw [harg, legendreK_mobius hr2] at h1
  have h1t : 1 + t ^ 2 = 2 * (1 + r ^ 2) / (1 + r) ^ 2 := by
    dsimp [t]
    rw [div_pow, one_add_div (pow_ne_zero 2 hp)]
    ring
  rw [h1t] at h1
  field_simp [hp, hp2] at h1 ⊢
  linarith

/-- Lemma 2.8 ((2.10)): for $r \in (0, 1)$ and $t = (1 - r)/(1 + r)$,
$\mathcal{K}'(t^2) = (1 + r)^2 \mathcal{K}(r^2)$. -/
theorem mytransf_legendreKCompl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreKCompl (((1 - r) / (1 + r)) ^ 2) = (1 + r) ^ 2 * legendreK (r ^ 2) := by
  set t := (1 - r) / (1 + r)
  have ht2 : t ^ 2 ∈ Ioo (0 : ℝ) 1 := mobius_sq_mem_Ioo hr
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have h1 := legendreK_mobius ht2
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hp2 : 1 + r ^ 2 ≠ 0 := by positivity
  have harg : (1 - t ^ 2) / (1 + t ^ 2) = 2 * √(r ^ 2) / (1 + r ^ 2) := by
    rw [sqrt_sq hr.1.le]
    dsimp [t]
    field_simp [hp, hp2]
    ring
  rw [harg, legendreK_two_mul_sqrt_div_one_add hr2.1.le hr2.2] at h1
  have h1t : 1 + t ^ 2 = 2 * (1 + r ^ 2) / (1 + r) ^ 2 := by
    dsimp [t]
    rw [div_pow, one_add_div (pow_ne_zero 2 hp)]
    ring
  rw [h1t] at h1
  field_simp [hp, hp2] at h1 ⊢
  linarith

/-- Lemma 2.8 ((2.11)): for $r \in (0, 1)$ and $t = (1 - r)/(1 + r)$,
$\mathcal{E}(t^2) = \frac{\mathcal{E}'(r^2) + (r + r^2 + r^3)\mathcal{K}'(r^2)}{(1 + r)^2}$. -/
theorem mytransf_legendreEc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc (((1 - r) / (1 + r)) ^ 2) =
      (legendreEcCompl (r ^ 2) + (r + r ^ 2 + r ^ 3) * legendreKCompl (r ^ 2)) / (1 + r) ^ 2 := by
  set t := (1 - r) / (1 + r)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hr.2]) (by linarith [hr.1])
  have ht1 : t < 1 := (div_lt_one (by linarith [hr.1])).2 (by linarith [hr.1])
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht0, ht1]
  have h1 := legendreEc_two_mul_sqrt_div_one_add (sq_nonneg t) ht2_lt
  rw [sqrt_sq ht0, mytransf_legendreK hr] at h1
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hp2 : 1 + r ^ 2 ≠ 0 := by positivity
  have harg : 2 * t / (1 + t ^ 2) = (1 - r ^ 2) / (1 + r ^ 2) := by
    dsimp [t]
    field_simp [hp, hp2]
    ring
  rw [harg, legendreEc_mobius hr2] at h1
  have h1t : 1 + t ^ 2 = 2 * (1 + r ^ 2) / (1 + r) ^ 2 := by
    dsimp [t]
    rw [div_pow, one_add_div (pow_ne_zero 2 hp)]
    ring
  have h1t4 : 1 - (t ^ 2) ^ 2 = 8 * r * (1 + r ^ 2) / (1 + r) ^ 4 := by
    dsimp [t]
    field_simp [hp]
    ring
  rw [h1t, h1t4] at h1
  field_simp [hp, hp2] at h1 ⊢
  linarith

/-- Lemma 2.8 ((2.12)): for $r \in (0, 1)$ and $t = (1 - r)/(1 + r)$,
$\mathcal{E}'(t^2) = \frac{4\mathcal{E}(r^2) - (3 - 2r^2 - r^4)\mathcal{K}(r^2)}{(1 + r)^2}$. -/
theorem mytransf_legendreEcCompl {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEcCompl (((1 - r) / (1 + r)) ^ 2) =
      (4 * legendreEc (r ^ 2) - (3 - 2 * r ^ 2 - r ^ 4) * legendreK (r ^ 2)) / (1 + r) ^ 2 := by
  set t := (1 - r) / (1 + r)
  have ht2 : t ^ 2 ∈ Ioo (0 : ℝ) 1 := mobius_sq_mem_Ioo hr
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have h1 := legendreEc_mobius ht2
  rw [mytransf_legendreKCompl hr] at h1
  have hp : 1 + r ≠ 0 := by linarith [hr.1]
  have hp2 : 1 + r ^ 2 ≠ 0 := by positivity
  have harg : (1 - t ^ 2) / (1 + t ^ 2) = 2 * √(r ^ 2) / (1 + r ^ 2) := by
    rw [sqrt_sq hr.1.le]
    dsimp [t]
    field_simp [hp, hp2]
    ring
  rw [harg, legendreEc_two_mul_sqrt_div_one_add hr2.1.le hr2.2] at h1
  have h1t : 1 + t ^ 2 = 2 * (1 + r ^ 2) / (1 + r) ^ 2 := by
    dsimp [t]
    rw [div_pow, one_add_div (pow_ne_zero 2 hp)]
    ring
  rw [h1t] at h1
  dsimp [t] at h1 ⊢
  field_simp [hp, hp2] at h1 ⊢
  linarith

end Papers.arxiv_1111_3812
