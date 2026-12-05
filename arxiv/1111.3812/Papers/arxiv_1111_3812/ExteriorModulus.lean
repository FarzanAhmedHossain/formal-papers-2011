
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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1111_3812.Preliminaries
public import Papers.arxiv_1111_3812.PsiProperties

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_1111_3812.EllipticBounds
import Papers.arxiv_1111_3812.PsiIdentities
import Papers.arxiv_1111_3812.QuotientCombinations
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Exterior Moduli of Rectangles and Growth Applications

Formalization of the Duren--Pfaltzgraff exterior modulus formula (1.5) and Section 4
(*Applications*) of Matti Vuorinen and Xiaohui Zhang, *On exterior moduli of quadrilaterals and
special functions* (`arXiv:1111.3812v4`):

1. **Duren--Pfaltzgraff formula (1.5)**: the exterior modulus
   $\mathcal{M}(\Gamma) = \frac{1}{\pi}\mu(\psi^{-1}(a/b)) =
   \frac{\mathcal{K}'(r)}{2\mathcal{K}(r)}$ (`rectExteriorModulus`), unit-base exterior and
   interior moduli (`rectUnitExteriorModulus`, `rectUnitInteriorModulus`), swap reciprocity
   $\mathcal{M}(a,b)\mathcal{M}(b,a) = 1$, and the special values
   $\mathcal{K}'(3 - 2\sqrt{2}) = 2\mathcal{K}(3 - 2\sqrt{2})$ and
   $\mathcal{M}(\Gamma_1) = 1 = \mathcal{M}(\Delta_1)$.
2. **Comparison between exterior and interior moduli (Theorem 4.2, Display (4.1))**:
   derivative formula, unique unimodal peak $r_0 > 1$ of
   $\frac{1}{\pi}\mu(\psi^{-1}(r)) - \frac{1}{r}$, vanishing limit at $+\infty$, and comparison
   $\mathcal{M}(\Gamma_b) > \mathcal{M}(\Delta_b)$ for $0 < b < 1$ versus
   $\mathcal{M}(\Gamma_b) < \mathcal{M}(\Delta_b)$ for $b > 1$.
3. **Logarithmic two-sided bounds (Theorem 4.3, (4.4)--(4.6))**:
   bounds on $\psi^{-1}(r)$, Grötzsch modulus bounds
   $\sqrt{s'}\log(4/s) < \mu(s) < \log(2(1 + s')/s)$, and two-sided bounds
   $L(b) < \mathcal{M}(\Gamma_b) < U(b)$ together with elementary logarithmic comparisons.
4. **Power-mean inequalities for $\mathcal{M}(\Gamma_b)$ (Theorem 4.7)**:
   harmonic--geometric--arithmetic mean chain and general $H_p$-inequalities for $p \le -1$ and
   $p \ge 1$ with sharp equality conditions $a = b$.

## Source correspondence

* `vz20130411.tex` (`arXiv:1111.3812v4`):
  - Display (1.5): `rectExteriorModulus`, `rectExteriorModulus_eq_legendreKCompl_div`.
  - Section 4 setup & special values: `rectUnitExteriorModulus`, `rectUnitInteriorModulus`,
    `legendreKCompl_three_sub_two_mul_sqrt_two`, `rectUnitExteriorModulus_one`,
    `rectUnitExteriorModulus_one_eq_interior`.
  - Theorem 4.2 & Display (4.1): `hasDerivAt_grotzschModulus_comp_psiInv_sub_inv`,
    `existsUnique_modcomp_peak`, `grotzschModulus_comp_psiInv_div_pi_lt_inv`,
    `inv_lt_grotzschModulus_comp_psiInv_div_pi`,
    `rectUnitInteriorModulus_lt_rectUnitExteriorModulus`,
    `rectUnitExteriorModulus_lt_rectUnitInteriorModulus`.
  - Theorem 4.3 ((4.4)--(4.6)): `psiInv_bounds`,
    `sqrt_complModulus_mul_log_lt_grotzschModulus`,
    `grotzschModulus_lt_log_two_mul_one_add_complModulus_div`, `one_sub_rpow_gt`,
    `rectModulusLowerBound`, `rectModulusUpperBound`,
    `rectModulusLowerBound_lt_rectUnitExteriorModulus`,
    `rectUnitExteriorModulus_lt_rectModulusUpperBound`,
    `elem_lt_rectModulusLowerBound`, `rectModulusUpperBound_lt_elem`.
  - Theorem 4.7 (1)--(2): `rectUnitExteriorModulus_harmonic_le_geom`,
    `rectUnitExteriorModulus_harmonic_eq_geom_iff`, `sqrt_rectUnitExteriorModulus_mul_le_arith`,
    `sqrt_rectUnitExteriorModulus_mul_eq_arith_iff`, `rectUnitExteriorModulus_arith_le_arith`,
    `rectUnitExteriorModulus_arith_eq_arith_iff`,
    `rectUnitExteriorModulus_powerMean_le_of_le_neg_one`,
    `rectUnitExteriorModulus_powerMean_eq_iff_of_le_neg_one`,
    `powerMean_le_rectUnitExteriorModulus_powerMean_of_one_le`,
    `rectUnitExteriorModulus_powerMean_eq_iff_of_one_le`.
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter Set TauCeti.Real
open scoped Topology

/-! ### 0. Private Interval Calculus Helpers -/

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

private lemma pos_of_strictAntiOn_nhdsLT {f : ℝ → ℝ} {a b : ℝ}
    (hanti : StrictAntiOn f (Ioo a b)) (hlb : Tendsto f (𝓝[<] b) (𝓝 0))
    {x : ℝ} (hx : x ∈ Ioo a b) : 0 < f x := by
  by_contra h; push Not at h
  have hmid : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hlt := hanti hx hmid (by linarith [hx.2])
  have hge : 0 ≤ f ((x + b) / 2) := le_of_tendsto hlb (by
    filter_upwards [Ioo_mem_nhdsLT hmid.2] with t ht
    exact (hanti hmid ⟨hmid.1.trans ht.1, ht.2⟩ ht.1).le)
  linarith

/-! ### 1. Duren--Pfaltzgraff Exterior Modulus ((1.5) & Section 4 Setup) -/

/-- Exterior modulus $\mathcal{M}(\Gamma) = \frac{1}{\pi}\mu(\psi^{-1}(a/b))$ of the family of
curves joining opposite sides of length $b$ in the exterior of a rectangle of sides $a, b > 0$
((1.5)). -/
@[expose] noncomputable def rectExteriorModulus (a b : ℝ) : ℝ :=
  grotzschModulus (psiInv (a / b)) / π

/-- Definitional expansion of `rectExteriorModulus`. -/
theorem rectExteriorModulus_def (a b : ℝ) :
    rectExteriorModulus a b = grotzschModulus (psiInv (a / b)) / π := rfl

/-- Exterior modulus $\mathcal{M}(\Gamma_b) = \mathcal{M}(1, b)$ of the unit-base rectangle
$R = [0, 1] \times [0, b]$. -/
@[expose] noncomputable def rectUnitExteriorModulus (b : ℝ) : ℝ :=
  rectExteriorModulus 1 b

/-- Definitional expansion of `rectUnitExteriorModulus`. -/
theorem rectUnitExteriorModulus_def (b : ℝ) :
    rectUnitExteriorModulus b = rectExteriorModulus 1 b := rfl

/-- Direct formula $\mathcal{M}(\Gamma_b) = \frac{1}{\pi}\mu(\psi^{-1}(1/b))$. -/
theorem rectUnitExteriorModulus_eq (b : ℝ) :
    rectUnitExteriorModulus b = grotzschModulus (psiInv (1 / b)) / π := rfl

/-- Interior modulus $\mathcal{M}(\Delta_b) = b$ of the unit-base rectangle
$R = [0, 1] \times [0, b]$. -/
@[expose] def rectUnitInteriorModulus (b : ℝ) : ℝ := b

/-- Definitional expansion of `rectUnitInteriorModulus`. -/
theorem rectUnitInteriorModulus_def (b : ℝ) :
    rectUnitInteriorModulus b = b := rfl

/-- Duren--Pfaltzgraff formula (1.5) in terms of complete elliptic integrals:
$\mathcal{M}(\Gamma) = \frac{\mathcal{K}'(r)}{2\mathcal{K}(r)}$ for $r = \psi^{-1}(a/b)$. -/
theorem rectExteriorModulus_eq_legendreKCompl_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectExteriorModulus a b =
      legendreKCompl (psiInv (a / b)) / (2 * legendreK (psiInv (a / b))) := by
  have hr := psiInv_mem_Ioo (div_pos ha hb)
  have hK := (legendreK_pos_of_mem_Ioo hr).ne'
  rw [rectExteriorModulus_def, grotzschModulus_def]
  field_simp [pi_ne_zero, hK]

/-- Positivity of the exterior modulus $\mathcal{M}(a, b) > 0$ for $a, b > 0$. -/
theorem rectExteriorModulus_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < rectExteriorModulus a b := by
  rw [rectExteriorModulus_def]
  exact div_pos (grotzschModulus_pos (psiInv_mem_Ioo (div_pos ha hb))) pi_pos

/-- Positivity of $\mathcal{M}(\Gamma_b) > 0$ for $b > 0$. -/
theorem rectUnitExteriorModulus_pos {b : ℝ} (hb : 0 < b) :
    0 < rectUnitExteriorModulus b :=
  rectExteriorModulus_pos zero_lt_one hb

/-- Reciprocal swap identity $\mathcal{M}(a, b)\mathcal{M}(b, a) = 1$ for $a, b > 0$. -/
theorem rectExteriorModulus_mul_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectExteriorModulus a b * rectExteriorModulus b a = 1 := by
  have hy : 0 < a / b := div_pos ha hb
  have hr := psiInv_mem_Ioo hy
  set t : ℝ := √(psiInv (a / b))
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨sqrt_pos.2 hr.1, (Real.sqrt_lt' zero_lt_one).2 (by linarith [hr.2])⟩
  have hswap : psiInv (b / a) = ((1 - t) / (1 + t)) ^ 2 := by
    rw [← inv_div a b, psiInv_inv hy]
  have hid := grotzschModulus_sq_mul_grotzschModulus_mobius_sq ht
  rw [sq_sqrt hr.1.le, ← hswap] at hid
  rw [rectExteriorModulus_def, rectExteriorModulus_def]
  calc (grotzschModulus (psiInv (a / b)) / π) * (grotzschModulus (psiInv (b / a)) / π)
      = (grotzschModulus (psiInv (a / b)) * grotzschModulus (psiInv (b / a))) / π ^ 2 := by ring
    _ = π ^ 2 / π ^ 2 := by rw [hid]
    _ = 1 := div_self (pow_ne_zero 2 pi_ne_zero)

/-- Elliptic integral special value $\mathcal{K}'(3 - 2\sqrt{2}) = 2\mathcal{K}(3 - 2\sqrt{2})$.
-/
theorem legendreKCompl_three_sub_two_mul_sqrt_two :
    legendreKCompl (3 - 2 * √2) = 2 * legendreK (3 - 2 * √2) := by
  set r : ℝ := √2 - 1
  have hsqrt2_gt : 1 < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr2 : r ^ 2 = 3 - 2 * √2 := by dsimp [r]; nlinarith
  have hmob : (1 - r) / (1 + r) = r := by
    have hp : 1 + r ≠ 0 := by linarith [hr.1]
    dsimp [r]; field_simp [hp]; nlinarith
  have hmem : 3 - 2 * √2 ∈ Ioo (0 : ℝ) 1 := by
    rw [← hr2]; exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hid := grotzschModulus_sq_mul_grotzschModulus_mobius_sq hr
  rw [hmob, hr2, ← sq] at hid
  have hmu : grotzschModulus (3 - 2 * √2) = π := by
    have hpos1 := grotzschModulus_pos hmem; have hpos2 := pi_pos; nlinarith
  have hK : legendreK (3 - 2 * √2) ≠ 0 := (legendreK_pos_of_mem_Ioo hmem).ne'
  rw [grotzschModulus_def] at hmu
  field_simp [pi_ne_zero, hK] at hmu ⊢; linarith

/-- Unit square exterior modulus: $\mathcal{M}(\Gamma_1) = 1$. -/
theorem rectUnitExteriorModulus_one : rectUnitExteriorModulus 1 = 1 := by
  have hmem : 3 - 2 * √2 ∈ Ioo (0 : ℝ) 1 := by
    rw [← psiInv_one]; exact psiInv_mem_Ioo zero_lt_one
  have hK : legendreK (3 - 2 * √2) ≠ 0 := (legendreK_pos_of_mem_Ioo hmem).ne'
  rw [rectUnitExteriorModulus_eq, div_one, psiInv_one, grotzschModulus_def,
    legendreKCompl_three_sub_two_mul_sqrt_two]
  field_simp [pi_ne_zero, hK]

/-- Equality of unit-square exterior and interior moduli:
$\mathcal{M}(\Gamma_1) = \mathcal{M}(\Delta_1)$. -/
theorem rectUnitExteriorModulus_one_eq_interior :
    rectUnitExteriorModulus 1 = rectUnitInteriorModulus 1 := by
  rw [rectUnitExteriorModulus_one, rectUnitInteriorModulus_def]

/-! ### 2. Theorem 4.2 and Display (4.1) -/

/-- Derivative formula in the proof of Theorem 4.2: for $r > 0$,
$$\frac{d}{dr}\left(\frac{\mu(\psi^{-1}(r))}{\pi} - \frac{1}{r}\right) =
  \frac{1}{r^2}\left(1 -
    \left(\frac{\mathcal{E}(s) - (1 - s)\mathcal{K}(s)}{\sqrt{s}(1 - s)\mathcal{K}(s)}\right)^2
  \right), \quad s = \psi^{-1}(r).$$ -/
theorem hasDerivAt_grotzschModulus_comp_psiInv_sub_inv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ grotzschModulus (psiInv x) / π - 1 / x)
      ((1 - ((legendreEc (psiInv r) - (1 - psiInv r) * legendreK (psiInv r)) /
        (√(psiInv r) * (1 - psiInv r) * legendreK (psiInv r))) ^ 2) / r ^ 2) r := by
  set s := psiInv r
  have hs : s ∈ Ioo (0 : ℝ) 1 := psiInv_mem_Ioo hr
  have hcomp := (hasDerivAt_grotzschModulus hs).comp r (hasDerivAt_psiInv hr)
  dsimp only [Function.comp_def] at hcomp
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / r ^ 2) r := by
    simpa [one_div, neg_div] using hasDerivAt_inv hr.ne'
  refine ((hcomp.div_const π).sub hinv).congr_deriv ?_
  have hpsi_s : psi s = r := psi_psiInv hr
  have hcsq : complModulus s ^ 2 = 1 - s ^ 2 := complModulus_sq_of_mem_Ioo hs
  have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have h1s : 1 - s ≠ 0 := by linarith [hs.2]
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hsr_ne : √s ≠ 0 := (sqrt_pos.2 hs.1).ne'
  have hK : legendreK s ≠ 0 := (legendreK_pos_of_mem_Ioo hs).ne'
  have hnum : legendreEc s - (1 - s) * legendreK s ≠ 0 := (psiNum_pos hs).ne'
  have hden : legendreEcCompl s - s * legendreKCompl s ≠ 0 := (psiDen_pos hs).ne'
  have hr_eq : r = 2 * (legendreEc s - (1 - s) * legendreK s) /
      (legendreEcCompl s - s * legendreKCompl s) := by rw [← hpsi_s, psi_def]
  rw [hcsq]
  calc (-π ^ 2 / (4 * s * (1 - s ^ 2) * legendreK s ^ 2) *
          (π / (1 - s ^ 2) *
            ((1 - s) / (legendreEcCompl s - s * legendreKCompl s)) ^ 2)⁻¹) / π -
        (-1 / r ^ 2)
      = 1 / r ^ 2 -
          ((legendreEcCompl s - s * legendreKCompl s) / (1 - s)) ^ 2 /
            (4 * s * legendreK s ^ 2) := by
          field_simp [pi_ne_zero, hr.ne', hs_ne, h1s2, h1s, hK, hden]; ring
    _ = 1 / r ^ 2 -
          (2 * (legendreEc s - (1 - s) * legendreK s) / (r * (1 - s))) ^ 2 /
            (4 * s * legendreK s ^ 2) := by
          congr 2; rw [hr_eq]; field_simp [h1s, hnum, hden]
    _ = (1 - ((legendreEc s - (1 - s) * legendreK s) /
          (√s * (1 - s) * legendreK s)) ^ 2) / r ^ 2 := by
          field_simp [hr.ne', hs_ne, hsr_ne, h1s, hK]; rw [sq_sqrt hs.1.le]; ring

private lemma mylemma8_at_specvalu_lt_one :
    (legendreEc (3 - 2 * √2) - (1 - (3 - 2 * √2)) * legendreK (3 - 2 * √2)) /
      (√(3 - 2 * √2) * (1 - (3 - 2 * √2)) * legendreK (3 - 2 * √2)) < 1 := by
  set c := 3 - 2 * √2
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsqrt2_gt : 1 < √2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
  have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hc_eq : c = (√2 - 1) ^ 2 := by dsimp [c]; nlinarith
  have hc_mem : c ∈ Ioo (0 : ℝ) 1 := by
    rw [hc_eq]; exact ⟨sq_pos_of_pos (by linarith), by nlinarith⟩
  have hsqrt_c : √c = √2 - 1 := by rw [hc_eq, sqrt_sq (by linarith)]
  have hpsi_c : psi c = 1 := psi_three_sub_two_mul_sqrt_two
  rw [psi_def] at hpsi_c
  have hE_rel : legendreEcCompl c = 2 * legendreEc c - (2 - 4 * c) * legendreK c := by
    have h1 := (div_eq_one_iff_eq (psiDen_pos hc_mem).ne').1 hpsi_c
    have hKc : legendreKCompl c = 2 * legendreK c := legendreKCompl_three_sub_two_mul_sqrt_two
    change 2 * (legendreEc c - (1 - c) * legendreK c) =
      legendreEcCompl c - c * legendreKCompl c at h1
    rw [hKc] at h1; linarith
  have hrel := legendre_relation hc_mem.1 hc_mem.2
  rw [← complModulus_def, ← legendreKCompl_def, ← legendreEcCompl_def,
    legendreKCompl_three_sub_two_mul_sqrt_two, hE_rel] at hrel
  have hK_gt : π / 2 < legendreK c := by
    have hk : c ^ 2 < 1 := by nlinarith [hc_mem.1, hc_mem.2]
    by_contra h; push Not at h
    have heq := le_antisymm h (pi_div_two_le_legendreK hk)
    rw [legendreK_eq_pi_div_two_iff hk] at heq; linarith [hc_mem.1]
  have hK_pos : 0 < legendreK c := legendreK_pos_of_mem_Ioo hc_mem
  have hnum_eq : legendreEc c - (1 - c) * legendreK c = π / (8 * legendreK c) := by
    field_simp [hK_pos.ne']; linarith
  have hden_val : √c * (1 - c) = 6 - 4 * √2 := by rw [hsqrt_c]; dsimp [c]; nlinarith
  have hdenom_pos : 0 < √c * (1 - c) * legendreK c := mul_pos (by nlinarith) hK_pos
  rw [hnum_eq, div_div, div_lt_one (mul_pos (mul_pos (by norm_num) hK_pos) hdenom_pos)]
  have hsqrt2_ub : √2 < 17 / 6 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpi3 : 3 < π := Real.pi_gt_three
  have hK2 : (π / 2) ^ 2 < legendreK c ^ 2 := by nlinarith
  calc π < 4 * (3 - 2 * √2) * π ^ 2 := by nlinarith
    _ = 8 * (6 - 4 * √2) * (π / 2) ^ 2 := by ring
    _ < 8 * (6 - 4 * √2) * legendreK c ^ 2 := by nlinarith
    _ = 8 * legendreK c * (√c * (1 - c) * legendreK c) := by rw [hden_val]; ring

private lemma tendsto_grotzschModulus_comp_psiInv_div_pi_sub_inv_atTop :
    Tendsto (fun r : ℝ ↦ grotzschModulus (psiInv r) / π - 1 / r) atTop (𝓝 0) := by
  have hpsi_lt : Tendsto psiInv atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.2 ⟨tendsto_psiInv_atTop,
    by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact (psiInv_mem_Ioo hr).2⟩
  have hK_top : Tendsto (fun r : ℝ ↦ legendreK (psiInv r)) atTop atTop :=
    tendsto_legendreK_nhdsLT_one.comp hpsi_lt
  have hKc_lim : Tendsto (fun r : ℝ ↦ legendreKCompl (psiInv r)) atTop (𝓝 (π / 2)) := by
    have hc_tend : Tendsto complModulus (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) := by fun_prop
      have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rw [show √(1 - (1 : ℝ) ^ 2) = 0 by norm_num] at h
      exact h.congr fun x ↦ by simp [complModulus_def]
    have h := ((continuousOn_legendreK.continuousAt
      ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (by norm_num : (0 : ℝ) ^ 2 < 1))).tendsto.comp hc_tend).comp hpsi_lt
    rw [legendreK_zero] at h
    exact h.congr fun x ↦ by simp [legendreKCompl_def]
  have hmu : Tendsto (fun r : ℝ ↦ grotzschModulus (psiInv r) / π) atTop (𝓝 0) := by
    have hmul := ((hKc_lim.div_atTop hK_top).const_mul (π / 2)).div_const π
    rw [mul_zero, zero_div] at hmul
    exact hmul.congr fun r ↦ by rw [grotzschModulus_def]
  simpa [one_div] using hmu.sub tendsto_inv_atTop_zero

/-- Theorem 4.2: there exists a unique $r_0 > 0$ (satisfying $r_0 > 1$) such that
$f(r) = \frac{1}{\pi}\mu(\psi^{-1}(r)) - \frac{1}{r}$ is strictly increasing on $(0, r_0]$,
strictly decreasing on $[r_0, \infty)$, and tends to $0$ as $r \to +\infty$; in particular
$f(r) < 0$ on $(0, 1)$ and $f(r) > 0$ on $(1, \infty)$. -/
theorem existsUnique_modcomp_peak :
    ∃! r₀ ∈ Ioi (0 : ℝ), 1 < r₀ ∧
      StrictMonoOn (fun r : ℝ ↦ grotzschModulus (psiInv r) / π - 1 / r) (Ioc 0 r₀) ∧
      StrictAntiOn (fun r : ℝ ↦ grotzschModulus (psiInv r) / π - 1 / r) (Ici r₀) ∧
      Tendsto (fun r : ℝ ↦ grotzschModulus (psiInv r) / π - 1 / r) atTop (𝓝 0) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, grotzschModulus (psiInv r) / π < 1 / r) ∧
      (∀ r ∈ Ioi (1 : ℝ), 1 / r < grotzschModulus (psiInv r) / π) := by
  obtain ⟨s₀, ⟨hs₀, hs₀_eq⟩, _⟩ := existsUnique_mylemma8_eq_one
  set r₀ := psi s₀
  have hr₀_pos : 0 < r₀ := psi_pos hs₀
  have hpsiInv_r₀ : psiInv r₀ = s₀ := psiInv_psi hs₀
  have hc_mem : 3 - 2 * √2 ∈ Ioo (0 : ℝ) 1 := by
    rw [← psiInv_one]; exact psiInv_mem_Ioo zero_lt_one
  have hs₀_gt : 3 - 2 * √2 < s₀ := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hspec := mylemma8_at_specvalu_lt_one; rw [← heq] at hspec; linarith
    · have hlt2 := strictMonoOn_mylemma8 hs₀ hc_mem hlt; linarith [mylemma8_at_specvalu_lt_one]
  have hr₀_gt_one : 1 < r₀ := by
    rw [← psi_three_sub_two_mul_sqrt_two]; exact strictMonoOn_psi hc_mem hs₀ hs₀_gt
  set f := fun r : ℝ ↦ grotzschModulus (psiInv r) / π - 1 / r
  have hmono : StrictMonoOn f (Ioc 0 r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 r₀)
      (fun r hr ↦ HasDerivAt.continuousAt
        (hasDerivAt_grotzschModulus_comp_psiInv_sub_inv hr.1) |>.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioc] at hr
    rw [(hasDerivAt_grotzschModulus_comp_psiInv_sub_inv hr.1).deriv]
    have hsr : psiInv r ∈ Ioo 0 s₀ :=
      ⟨(psiInv_mem_Ioo hr.1).1, hpsiInv_r₀ ▸ strictMonoOn_psiInv hr.1 hr₀_pos hr.2⟩
    have hf8 := mylemma8_lt_one_of_lt hs₀ hs₀_eq hsr
    have hf8_pos := mylemma8_pos (psiInv_mem_Ioo hr.1)
    exact div_pos (by nlinarith) (sq_pos_of_pos hr.1)
  have hanti : StrictAntiOn f (Ici r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r₀)
      (fun r hr ↦ HasDerivAt.continuousAt
        (hasDerivAt_grotzschModulus_comp_psiInv_sub_inv (hr₀_pos.trans_le hr))
        |>.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := hr₀_pos.trans hr
    rw [(hasDerivAt_grotzschModulus_comp_psiInv_sub_inv hr_pos).deriv]
    have hsr : psiInv r ∈ Ioo s₀ 1 :=
      ⟨hpsiInv_r₀ ▸ strictMonoOn_psiInv hr₀_pos hr_pos hr, (psiInv_mem_Ioo hr_pos).2⟩
    have hf8 := one_lt_mylemma8_of_gt hs₀ hs₀_eq hsr
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hr_pos)
  have htend := tendsto_grotzschModulus_comp_psiInv_div_pi_sub_inv_atTop
  have hf1 : f 1 = 0 := by
    have h1 := rectUnitExteriorModulus_one; rw [rectUnitExteriorModulus_eq] at h1
    dsimp [f]; linarith
  have hlt1 : ∀ r ∈ Ioo (0 : ℝ) 1, grotzschModulus (psiInv r) / π < 1 / r := fun r hr ↦ by
    have h := hmono ⟨hr.1, hr.2.le.trans hr₀_gt_one.le⟩ ⟨zero_lt_one, hr₀_gt_one.le⟩ hr.2
    dsimp [f] at h hf1; linarith
  have hgt1 : ∀ r ∈ Ioi (1 : ℝ), 1 / r < grotzschModulus (psiInv r) / π := fun r hr ↦ by
    have hr1 : 1 < r := hr
    rcases le_or_gt r r₀ with hle | hgt
    · have h := hmono ⟨zero_lt_one, hr₀_gt_one.le⟩ ⟨zero_lt_one.trans hr1, hle⟩ hr1
      dsimp [f] at h hf1; linarith
    · have hr0_le_r1 : r₀ ≤ r + 1 := (hgt.trans (lt_add_one r)).le
      have h1 : f (r + 1) < f r := hanti hgt.le hr0_le_r1 (lt_add_one r)
      have h2 : 0 ≤ f (r + 1) := le_of_tendsto htend (by
        filter_upwards [eventually_gt_atTop (r + 1)] with t ht
        exact (hanti hr0_le_r1 (hr0_le_r1.trans ht.le) ht).le)
      have hf_pos : 0 < f r := by linarith
      dsimp [f] at hf_pos; linarith
  refine ⟨r₀, ⟨hr₀_pos, hr₀_gt_one, hmono, hanti, htend, hlt1, hgt1⟩, ?_⟩
  rintro r₁ ⟨hr₁_pos, _, hmono₁, hanti₁, _, _, _⟩
  have hr₁_gt0 : 0 < r₁ := hr₁_pos
  rcases lt_trichotomy r₁ r₀ with hlt | rfl | hgt
  · have hm1 : r₁ < (r₁ + r₀) / 2 := by linarith
    have hm2 : (r₁ + r₀) / 2 ≤ r₀ := by linarith
    have h1 := hmono ⟨hr₁_gt0, hlt.le⟩ ⟨hr₁_gt0.trans hm1, hm2⟩ hm1
    have h2 := hanti₁ le_rfl hm1.le hm1
    linarith
  · rfl
  · have hm1 : r₀ < (r₀ + r₁) / 2 := by linarith
    have hm2 : (r₀ + r₁) / 2 ≤ r₁ := by linarith
    have h1 := hmono₁ ⟨hr₀_pos, hgt.le⟩ ⟨hr₀_pos.trans hm1, hm2⟩ hm1
    have h2 := hanti le_rfl hm1.le hm1
    linarith

/-- Corollary of Theorem 4.2: $\frac{1}{\pi}\mu(\psi^{-1}(r)) < \frac{1}{r}$ for
$r \in (0, 1)$. -/
theorem grotzschModulus_comp_psiInv_div_pi_lt_inv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    grotzschModulus (psiInv r) / π < 1 / r := by
  obtain ⟨_, ⟨_, _, _, _, _, hlt, _⟩, _⟩ := existsUnique_modcomp_peak; exact hlt r hr

/-- Corollary of Theorem 4.2: $\frac{1}{r} < \frac{1}{\pi}\mu(\psi^{-1}(r))$ for
$r > 1$. -/
theorem inv_lt_grotzschModulus_comp_psiInv_div_pi {r : ℝ} (hr : 1 < r) :
    1 / r < grotzschModulus (psiInv r) / π := by
  obtain ⟨_, ⟨_, _, _, _, _, _, hgt⟩, _⟩ := existsUnique_modcomp_peak; exact hgt r hr

/-- Display (4.1), first inequality: $\mathcal{M}(\Delta_b) < \mathcal{M}(\Gamma_b)$ for
$b \in (0, 1)$. -/
theorem rectUnitInteriorModulus_lt_rectUnitExteriorModulus {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    rectUnitInteriorModulus b < rectUnitExteriorModulus b := by
  have h := inv_lt_grotzschModulus_comp_psiInv_div_pi ((one_lt_div hb.1).2 hb.2)
  rwa [one_div_one_div] at h

/-- Display (4.1), second inequality: $\mathcal{M}(\Gamma_b) < \mathcal{M}(\Delta_b)$ for
$b > 1$. -/
theorem rectUnitExteriorModulus_lt_rectUnitInteriorModulus {b : ℝ} (hb : 1 < b) :
    rectUnitExteriorModulus b < rectUnitInteriorModulus b := by
  have h := grotzschModulus_comp_psiInv_div_pi_lt_inv ⟨one_div_pos.2 (zero_lt_one.trans hb),
    (div_lt_one (zero_lt_one.trans hb)).2 hb⟩
  rwa [one_div_one_div] at h

/-! ### 3. Logarithmic Two-Sided Bounds for $\mathcal{M}(\Gamma_b)$ (Theorem 4.3) -/

/-- Two-sided bounds for $\psi^{-1}(r)$ from Theorem 1.8: for $r > 0$,
$$\left(\frac{\sqrt{r}}{\sqrt{\pi} + \sqrt{r}}\right)^2 < \psi^{-1}(r) <
  \left(\frac{\sqrt{r}}{\sqrt{4/\pi} + \sqrt{r}}\right)^2.$$ -/
theorem psiInv_bounds {r : ℝ} (hr : 0 < r) :
    (√r / (√π + √r)) ^ 2 < psiInv r ∧ psiInv r < (√r / (√(4 / π) + √r)) ^ 2 := by
  set s := psiInv r
  have hs : s ∈ Ioo 0 1 := psiInv_mem_Ioo hr
  have hpsi_s : psi s = r := psi_psiInv hr
  have hsqrt_s_pos : 0 < √s := sqrt_pos.2 hs.1
  have hsqrt_s_lt : √s < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith [hs.2])
  have h1s_pos : 0 < 1 - √s := by linarith
  have hsqrt_r_pos : 0 < √r := sqrt_pos.2 hr
  refine ⟨?_, ?_⟩
  · have hub := psi_lt_pi_mul_div_one_sub_sqrt_sq hs
    rw [hpsi_s, lt_div_iff₀ (sq_pos_of_pos h1s_pos)] at hub
    have hsqrt_ineq : √r * (1 - √s) < √π * √s := by
      have h1 : √(r * (1 - √s) ^ 2) < √(π * s) := sqrt_lt_sqrt (by positivity) hub
      rwa [sqrt_mul hr.le, sqrt_sq h1s_pos.le, sqrt_mul pi_pos.le] at h1
    have hden_pos : 0 < √π + √r := add_pos (sqrt_pos.2 pi_pos) hsqrt_r_pos
    have hlo : √r / (√π + √r) < √s := by rw [div_lt_iff₀ hden_pos]; nlinarith
    have hsq := (sq_lt_sq₀ (div_nonneg hsqrt_r_pos.le hden_pos.le) hsqrt_s_pos.le).2 hlo
    rwa [sq_sqrt hs.1.le] at hsq
  · have hlb := four_mul_div_pi_mul_one_sub_sqrt_sq_lt_psi hs
    rw [hpsi_s, div_lt_iff₀ (mul_pos pi_pos (sq_pos_of_pos h1s_pos))] at hlb
    have h4pi_pos : 0 < 4 / π := div_pos (by norm_num) pi_pos
    have h4pi_lt : (4 / π) * s < r * (1 - √s) ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]; linarith
    have hsqrt_ineq : √(4 / π) * √s < √r * (1 - √s) := by
      have h1 : √((4 / π) * s) < √(r * (1 - √s) ^ 2) :=
        sqrt_lt_sqrt (mul_nonneg h4pi_pos.le hs.1.le) h4pi_lt
      rwa [sqrt_mul h4pi_pos.le, sqrt_mul hr.le, sqrt_sq h1s_pos.le] at h1
    have hden_pos : 0 < √(4 / π) + √r := add_pos (sqrt_pos.2 h4pi_pos) hsqrt_r_pos
    have hhi : √s < √r / (√(4 / π) + √r) := by rw [lt_div_iff₀ hden_pos]; nlinarith
    have hsq := (sq_lt_sq₀ hsqrt_s_pos.le (div_nonneg hsqrt_r_pos.le hden_pos.le)).2 hhi
    rwa [sq_sqrt hs.1.le] at hsq

private lemma log_four_div_complModulus_lt_legendreK {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    log (4 / complModulus u) < legendreK u := by
  have hanti : StrictAntiOn (fun x : ℝ ↦ legendreK x - log (4 / complModulus x)) (Ioo 0 1) := by
    refine strictAntiOn_Ioo_of_deriv_neg
      (f' := fun x : ℝ ↦
        ((legendreEc x - (1 - x ^ 2) * legendreK x) - x ^ 2) / (x * (1 - x ^ 2)))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hk : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have hc_pos : 0 < complModulus x := complModulus_pos_of_mem_Ioo hx
      have harg_ne : 4 / complModulus x ≠ 0 := (div_pos (by norm_num) hc_pos).ne'
      have hc_deriv : HasDerivAt (fun t : ℝ ↦ 4 / complModulus t)
          (4 * (-(-x / complModulus x) / complModulus x ^ 2)) x :=
        ((hasDerivAt_complModulus hk).inv hc_pos.ne').const_mul 4
      refine ((hasDerivAt_legendreK hk).sub
        ((hc_deriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp only [Pi.inv_apply])).log harg_ne)).congr_deriv ?_
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hcsq : complModulus x ^ 2 = 1 - x ^ 2 := complModulus_sq_of_mem_Ioo hx
      field_simp [hx.1.ne', hc_pos.ne', h1x2]; linear_combination x ^ 2 * hcsq
    · have hb := (inv_sq_mul_legendreEc_sub_bounds hx).2
      rw [div_lt_one (sq_pos_of_pos hx.1), complModulus_sq_of_mem_Ioo hx] at hb
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx.1 (by nlinarith [hx.1, hx.2]))
  have htend : Tendsto (fun x : ℝ ↦ legendreK x - log (4 / complModulus x)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_legendreK_sub_log_nhdsLT_one.congr fun x ↦ by rw [complModulus_def]
  exact sub_pos.1 (pos_of_strictAntiOn_nhdsLT hanti htend hu)

/-- Anderson--Vamanamurthy--Vuorinen lower bound for the Grötzsch ring modulus
(AVV 1997, Theorem 5.13(4)): $\sqrt{s'}\log(4/s) < \mu(s)$ for $s \in (0, 1)$. -/
theorem sqrt_complModulus_mul_log_lt_grotzschModulus {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    √(complModulus s) * log (4 / s) < grotzschModulus s := by
  have hlog_lt : log (4 / s) < legendreKCompl s := by
    have h := log_four_div_complModulus_lt_legendreK (complModulus_mem_Ioo hs)
    rwa [complModulus_complModulus hs.1.le hs.2.le, ← legendreKCompl_def] at h
  have hlog_pos : 0 < log (4 / s) := log_pos ((one_lt_div hs.1).2 (by linarith [hs.2]))
  have hK_ub : √(complModulus s) * legendreK s < π / 2 := by
    have h := (complModulus_rpow_mul_legendreK_bounds (c := 1 / 2) le_rfl hs).2
    rwa [← sqrt_eq_rpow] at h
  have hK_pos : 0 < legendreK s := legendreK_pos_of_mem_Ioo hs
  rw [grotzschModulus_def]
  calc √(complModulus s) * log (4 / s)
      < (π / 2 / legendreK s) * log (4 / s) :=
        mul_lt_mul_of_pos_right ((lt_div_iff₀ hK_pos).2 hK_ub) hlog_pos
    _ < (π / 2 / legendreK s) * legendreKCompl s :=
        mul_lt_mul_of_pos_left hlog_lt (div_pos pi_div_two_pos hK_pos)
    _ = (π / 2) * (legendreKCompl s / legendreK s) := by ring

private lemma tendsto_log_two_mul_one_add_complModulus_div_sub_grotzschModulus_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ log (2 * (1 + complModulus x) / x) - grotzschModulus x)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ log ((1 + complModulus x) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ ↦ (1 + complModulus x) / 2) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ (1 + √(1 - x ^ 2)) / 2) := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [show (1 + √(1 - (0 : ℝ) ^ 2)) / 2 = 1 by norm_num] at h
      exact h.congr fun x ↦ by simp [complModulus_def]
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [log_one] at h; exact h.congr fun _ ↦ rfl
  have h2 : Tendsto (fun x : ℝ ↦ log (4 / x) - legendreKCompl x) (𝓝[>] 0) (𝓝 0) := by
    have hc_tend : Tendsto complModulus (𝓝[>] 0) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2 ⟨by
      have hc : Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [show √(1 - (0 : ℝ) ^ 2) = 1 by norm_num] at h
      exact h.congr fun x ↦ by simp [complModulus_def],
      by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        exact complModulus_lt_one_of_mem_Ioo hx⟩
    have h := (tendsto_legendreK_sub_log_nhdsLT_one.comp hc_tend).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    dsimp only [Function.comp_def]
    rw [← complModulus_def, complModulus_complModulus hx.1.le hx.2.le, ← legendreKCompl_def]; ring
  have h3 : Tendsto (fun x : ℝ ↦ ((legendreK x - π / 2) / legendreK x) * legendreKCompl x)
      (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ (π / 2) * x) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ (π / 2) * x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.tendsto (0 : ℝ)).const_mul (π / 2)
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_const_nhds.squeeze' hlin ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hk : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      exact mul_nonneg (div_nonneg (sub_nonneg.2 (pi_div_two_le_legendreK hk))
        (legendreK_pos_of_mem_Ioo hx).le) (legendreKCompl_pos_of_mem_Ioo hx).le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hk : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have hK_le : legendreK x ≤ (π / 2) / complModulus x := by
        simpa [complModulus_def] using legendreK_le_pi_div_two_div_sqrt hk
      have hKc_le : legendreKCompl x ≤ (π / 2) / x := by
        have h := legendreK_le_pi_div_two_div_sqrt (complModulus_sq_lt_one hx)
        rwa [← complModulus_def, complModulus_complModulus hx.1.le hx.2.le,
          ← legendreKCompl_def] at h
      have hc_pos : 0 < complModulus x := complModulus_pos_of_mem_Ioo hx
      have hratio : (legendreK x - π / 2) / legendreK x ≤ x ^ 2 := by
        have h1 : (legendreK x - π / 2) / legendreK x = 1 - (π / 2) / legendreK x := by
          field_simp [(legendreK_pos_of_mem_Ioo hx).ne']
        have h2 : complModulus x ≤ (π / 2) / legendreK x := by
          have hmul : complModulus x * legendreK x ≤ π / 2 := by
            rw [mul_comm]; exact (le_div_iff₀ hc_pos).1 hK_le
          exact (le_div_iff₀ (legendreK_pos_of_mem_Ioo hx)).2 hmul
        have hcsq : complModulus x ^ 2 = 1 - x ^ 2 := complModulus_sq_of_mem_Ioo hx
        nlinarith
      calc ((legendreK x - π / 2) / legendreK x) * legendreKCompl x
          ≤ x ^ 2 * ((π / 2) / x) := mul_le_mul hratio hKc_le
            (legendreKCompl_pos_of_mem_Ioo hx).le (sq_nonneg x)
        _ = (π / 2) * x := by field_simp [hx.1.ne']
  have hsum := (h1.add h2).add h3
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hc_pos : 0 < complModulus x := complModulus_pos_of_mem_Ioo hx
  have hK_ne : legendreK x ≠ 0 := (legendreK_pos_of_mem_Ioo hx).ne'
  have hlog_eq : log ((1 + complModulus x) / 2) + log (4 / x) =
      log (2 * (1 + complModulus x) / x) := by
    rw [← log_mul (div_pos (by linarith) two_pos).ne' (div_pos (by norm_num) hx.1).ne']
    congr 1; field_simp [hx.1.ne']; ring
  rw [grotzschModulus_def, ← hlog_eq]; field_simp [hK_ne]; ring

/-- Anderson--Vamanamurthy--Vuorinen upper bound for the Grötzsch ring modulus
(AVV 1997, Theorem 5.13(5)): $\mu(s) < \log\frac{2(1 + s')}{s}$ for $s \in (0, 1)$. -/
theorem grotzschModulus_lt_log_two_mul_one_add_complModulus_div {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    grotzschModulus s < log (2 * (1 + complModulus s) / s) := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ log (2 * (1 + complModulus x) / x) - grotzschModulus x)
      (Ioo 0 1) := by
    refine strictMonoOn_Ioo_of_deriv_pos
      (f' := fun x : ℝ ↦ (π ^ 2 - 4 * complModulus x * legendreK x ^ 2) /
        (4 * x * complModulus x ^ 2 * legendreK x ^ 2))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hk : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have hc_pos : 0 < complModulus x := complModulus_pos_of_mem_Ioo hx
      have harg_ne : 2 * (1 + complModulus x) / x ≠ 0 :=
        (div_pos (mul_pos two_pos (by linarith)) hx.1).ne'
      have hnum_d : HasDerivAt (fun t : ℝ ↦ 2 * (1 + complModulus t))
          (2 * (-x / complModulus x)) x := by
        simpa using ((hasDerivAt_complModulus hk).const_add 1).const_mul 2
      have harg_d := hnum_d.div (hasDerivAt_id' x) hx.1.ne'
      refine ((harg_d.log harg_ne).sub (hasDerivAt_grotzschModulus hx)).congr_deriv ?_
      rw [Pi.div_apply]
      have hcsq : complModulus x ^ 2 = 1 - x ^ 2 := complModulus_sq_of_mem_Ioo hx
      have h1p : 1 + complModulus x ≠ 0 := by linarith
      have hK_ne : legendreK x ≠ 0 := (legendreK_pos_of_mem_Ioo hx).ne'
      field_simp [hx.1.ne', hc_pos.ne', h1p, hK_ne]
      linear_combination -4 * complModulus x * legendreK x ^ 2 * hcsq
    · have hb := (complModulus_rpow_mul_legendreK_bounds (c := 1 / 2) le_rfl hx).2
      have hpos := (complModulus_rpow_mul_legendreK_bounds (c := 1 / 2) le_rfl hx).1
      have hsq : (complModulus x ^ (1 / 2 : ℝ) * legendreK x) ^ 2 < (π / 2) ^ 2 := by nlinarith
      have hnum_pos : 0 < π ^ 2 - 4 * complModulus x * legendreK x ^ 2 := by
        have hc_eq : complModulus x = (complModulus x ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← rpow_two, ← rpow_mul (complModulus_pos_of_mem_Ioo hx).le]; norm_num
        nlinarith
      exact div_pos hnum_pos (mul_pos (mul_pos (mul_pos (by norm_num) hx.1)
        (sq_pos_of_pos (complModulus_pos_of_mem_Ioo hx)))
        (sq_pos_of_pos (legendreK_pos_of_mem_Ioo hx)))
  exact sub_pos.1 (pos_of_strictMonoOn_nhdsGT hmono
    tendsto_log_two_mul_one_add_complModulus_div_sub_grotzschModulus_nhdsGT_zero hs)

/-- Elementary power inequality used in Theorem 4.3: $(1 - a)^x < 1 - a^x$ for $a \in (0, 1)$
and $x > 1$. -/
theorem one_sub_rpow_gt {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hx : 1 < x) :
    (1 - a) ^ x < 1 - a ^ x := by
  set f := fun t : ℝ ↦ 1 - t ^ x - (1 - t) ^ x
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (x * ((1 - t) ^ (x - 1) - t ^ (x - 1))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have h2 := ((hasDerivAt_id' t).rpow_const (p := x) (Or.inl ht.1.ne')).const_sub 1
    have h3 := h1.rpow_const (p := x) (Or.inl (sub_pos.2 ht.2).ne')
    refine (h2.sub h3).congr_deriv ?_; ring
  have hcont : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).sub
      ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith))).continuousOn
  have hmono : StrictMonoOn f (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (hcont.mono (Icc_subset_Icc_right (by norm_num))) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨ht.1, by linarith [ht.2]⟩).deriv]
    exact mul_pos (by linarith)
      (sub_pos.2 (rpow_lt_rpow ht.1.le (by linarith [ht.2]) (by linarith)))
  have hanti : StrictAntiOn f (Icc (1 / 2) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
      (hcont.mono (Icc_subset_Icc_left (by norm_num))) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ⟨by linarith [ht.1], ht.2⟩).deriv]
    exact mul_neg_of_pos_of_neg (by linarith)
      (sub_neg.2 (rpow_lt_rpow (sub_pos.2 ht.2).le (by linarith [ht.1]) (by linarith)))
  have hf0 : f 0 = 0 := by simp [f, zero_rpow (by linarith : x ≠ 0)]
  have hf1 : f 1 = 0 := by simp [f, zero_rpow (by linarith : x ≠ 0)]
  have hf_pos : 0 < f a := by
    rcases le_or_gt a (1 / 2) with hle | hgt
    · rw [← hf0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨ha.1.le, hle⟩ ha.1
    · rw [← hf1]; exact hanti ⟨hgt.le, ha.2.le⟩ ⟨by norm_num, le_rfl⟩ ha.2
  dsimp [f] at hf_pos; linarith

/-- Explicit logarithmic lower bound $L(b)$ for $\mathcal{M}(\Gamma_b)$ ((4.5)). -/
@[expose] noncomputable def rectModulusLowerBound (b : ℝ) : ℝ :=
  (2 / π) * (1 - (1 + √(4 * b / π)) ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) * log (2 * (1 + √(4 * b / π)))

/-- Definitional expansion of `rectModulusLowerBound`. -/
theorem rectModulusLowerBound_def (b : ℝ) :
    rectModulusLowerBound b =
      (2 / π) * (1 - (1 + √(4 * b / π)) ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) *
        log (2 * (1 + √(4 * b / π))) := rfl

/-- Explicit logarithmic upper bound $U(b)$ for $\mathcal{M}(\Gamma_b)$ ((4.6)). -/
@[expose] noncomputable def rectModulusUpperBound (b : ℝ) : ℝ :=
  (1 / π) * log (2 * (1 + √(π * b)) ^ 2 * (1 + √(1 - (1 + √(π * b)) ^ (-4 : ℝ))))

/-- Definitional expansion of `rectModulusUpperBound`. -/
theorem rectModulusUpperBound_def (b : ℝ) :
    rectModulusUpperBound b =
      (1 / π) * log (2 * (1 + √(π * b)) ^ 2 * (1 + √(1 - (1 + √(π * b)) ^ (-4 : ℝ)))) := rfl

private lemma strictAntiOn_grotzschModulus_aux : StrictAntiOn grotzschModulus (Ioo 0 1) :=
  strictAntiOn_Ioo_of_deriv_neg
    (f' := fun r : ℝ ↦ -π ^ 2 / (4 * r * complModulus r ^ 2 * legendreK r ^ 2))
    (fun _ hr ↦ hasDerivAt_grotzschModulus hr) fun r hr ↦
    div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos pi_pos 2))
      (mul_pos (mul_pos (mul_pos (by norm_num) hr.1)
        (sq_pos_of_pos (complModulus_pos_of_mem_Ioo hr)))
        (sq_pos_of_pos (legendreK_pos_of_mem_Ioo hr)))

/-- Theorem 4.3, lower bound ((4.4)): $L(b) < \mathcal{M}(\Gamma_b)$ for $b > 0$. -/
theorem rectModulusLowerBound_lt_rectUnitExteriorModulus {b : ℝ} (hb : 0 < b) :
    rectModulusLowerBound b < rectUnitExteriorModulus b := by
  have hr : 0 < 1 / b := one_div_pos.2 hb
  set u := (√(1 / b) / (√(4 / π) + √(1 / b))) ^ 2
  set t := 1 + √(4 * b / π)
  have ht_gt : 1 < t := by
    linarith [sqrt_pos.2 (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hb) pi_pos)]
  have hu_eq : u = (t ^ 2)⁻¹ := by
    have h1 : √(4 / π) / √(1 / b) = √(4 * b / π) := by
      rw [← sqrt_div (div_pos (by norm_num) pi_pos).le]; congr 1; field_simp [pi_ne_zero, hb.ne']
    have h2 : (√(4 / π) + √(1 / b)) / √(1 / b) = t := by
      rw [add_div, div_self (sqrt_pos.2 hr).ne', h1, add_comm]
    dsimp [u]; rw [← inv_div, h2, inv_pow]
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 := by
    rw [hu_eq]
    exact ⟨inv_pos.2 (sq_pos_of_pos (by linarith)), inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  have hlog_eq : log (4 / u) = 2 * log (2 * t) := by
    have h4u : 4 / u = (2 * t) ^ 2 := by rw [hu_eq]; field_simp; ring
    rw [h4u, log_pow]; norm_num
  have hcompl_eq : √(complModulus u) = (1 - t ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) := by
    have hu2 : u ^ 2 = t ^ (-4 : ℝ) := by
      rw [hu_eq, inv_pow, ← pow_mul, ← rpow_natCast, ← rpow_neg (by linarith : 0 ≤ t)]; norm_num
    have hu2_lt : u ^ 2 < 1 := by nlinarith [hu_mem.1, hu_mem.2]
    rw [complModulus_def, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (sub_nonneg.2 hu2_lt.le), hu2]
    norm_num
  rw [rectModulusLowerBound_def, rectUnitExteriorModulus_eq,
    show (2 / π) * (1 - t ^ (-4 : ℝ)) ^ (1 / 4 : ℝ) * log (2 * t) =
      (√(complModulus u) * log (4 / u)) / π by rw [hcompl_eq, hlog_eq]; ring]
  exact div_lt_div_of_pos_right ((sqrt_complModulus_mul_log_lt_grotzschModulus hu_mem).trans
    (strictAntiOn_grotzschModulus_aux (psiInv_mem_Ioo hr) hu_mem (psiInv_bounds hr).2)) pi_pos

/-- Theorem 4.3, upper bound ((4.4)): $\mathcal{M}(\Gamma_b) < U(b)$ for $b > 0$. -/
theorem rectUnitExteriorModulus_lt_rectModulusUpperBound {b : ℝ} (hb : 0 < b) :
    rectUnitExteriorModulus b < rectModulusUpperBound b := by
  have hr : 0 < 1 / b := one_div_pos.2 hb
  set l := (√(1 / b) / (√π + √(1 / b))) ^ 2
  set t := 1 + √(π * b)
  have ht_gt : 1 < t := by linarith [sqrt_pos.2 (mul_pos pi_pos hb)]
  have hl_eq : l = (t ^ 2)⁻¹ := by
    have h1 : √π / √(1 / b) = √(π * b) := by
      rw [← sqrt_div pi_pos.le]; congr 1; field_simp [hb.ne']
    have h2 : (√π + √(1 / b)) / √(1 / b) = t := by
      rw [add_div, div_self (sqrt_pos.2 hr).ne', h1, add_comm]
    dsimp [l]; rw [← inv_div, h2, inv_pow]
  have hl_mem : l ∈ Ioo (0 : ℝ) 1 := by
    rw [hl_eq]
    exact ⟨inv_pos.2 (sq_pos_of_pos (by linarith)), inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  have hcompl_eq : complModulus l = √(1 - t ^ (-4 : ℝ)) := by
    have hl2 : l ^ 2 = t ^ (-4 : ℝ) := by
      rw [hl_eq, inv_pow, ← pow_mul, ← rpow_natCast, ← rpow_neg (by linarith : 0 ≤ t)]; norm_num
    rw [complModulus_def, hl2]
  have harg_eq : 2 * (1 + complModulus l) / l = 2 * t ^ 2 * (1 + √(1 - t ^ (-4 : ℝ))) := by
    rw [hcompl_eq, hl_eq]; field_simp
  rw [rectUnitExteriorModulus_eq, rectModulusUpperBound_def, ← harg_eq, one_div_mul_eq_div]
  exact div_lt_div_of_pos_right
    ((strictAntiOn_grotzschModulus_aux hl_mem (psiInv_mem_Ioo hr) (psiInv_bounds hr).1).trans
      (grotzschModulus_lt_log_two_mul_one_add_complModulus_div hl_mem)) pi_pos

/-- Elementary lower comparison in (4.5): for $b > 0$,
$$\frac{2}{\pi}\left(1 - \left(1 + \sqrt{4b/\pi}\right)^{-1}\right)
  \log\left(2\left(1 + \sqrt{4b/\pi}\right)\right) < L(b).$$ -/
theorem elem_lt_rectModulusLowerBound {b : ℝ} (hb : 0 < b) :
    (2 / π) * (1 - (1 + √(4 * b / π)) ^ (-1 : ℝ)) * log (2 * (1 + √(4 * b / π))) <
      rectModulusLowerBound b := by
  set t := 1 + √(4 * b / π)
  have ht_gt : 1 < t := by
    linarith [sqrt_pos.2 (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hb) pi_pos)]
  have ha : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ ht_gt⟩
  have hpow := one_sub_rpow_gt ha (by norm_num : (1 : ℝ) < 4)
  have h1a_pos : 0 < 1 - t⁻¹ := sub_pos.2 ha.2
  rw [inv_rpow (by linarith : 0 ≤ t), ← rpow_neg (by linarith : 0 ≤ t)] at hpow
  have hquarter := rpow_lt_rpow (rpow_nonneg h1a_pos.le _) hpow (by norm_num : (0 : ℝ) < 1 / 4)
  rw [← rpow_mul h1a_pos.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, rpow_one,
    ← rpow_neg_one] at hquarter
  rw [rectModulusLowerBound_def]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hquarter
    (div_pos (by norm_num) pi_pos)) (log_pos (by linarith))

/-- Elementary upper comparison in (4.6): for $b > 0$,
$$U(b) < \frac{2}{\pi}\log\left(2\left(1 + \sqrt{\pi b}\right)\right).$$ -/
theorem rectModulusUpperBound_lt_elem {b : ℝ} (hb : 0 < b) :
    rectModulusUpperBound b < (2 / π) * log (2 * (1 + √(π * b))) := by
  set t := 1 + √(π * b)
  have ht_gt : 1 < t := by linarith [sqrt_pos.2 (mul_pos pi_pos hb)]
  have ht4_pos : 0 < t ^ (-4 : ℝ) := rpow_pos_of_pos (by linarith) _
  have hsqrt_lt : √(1 - t ^ (-4 : ℝ)) < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith)
  have harg_pos : 0 < 2 * t ^ 2 * (1 + √(1 - t ^ (-4 : ℝ))) :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos (by linarith)))
      (by linarith [sqrt_nonneg (1 - t ^ (-4 : ℝ))])
  have harg_lt : 2 * t ^ 2 * (1 + √(1 - t ^ (-4 : ℝ))) < (2 * t) ^ 2 := by
    have : 2 * t ^ 2 * (1 + √(1 - t ^ (-4 : ℝ))) < 2 * t ^ 2 * 2 :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos two_pos (sq_pos_of_pos (by linarith)))
    linarith [show 2 * t ^ 2 * 2 = (2 * t) ^ 2 by ring]
  have hlog := log_lt_log harg_pos harg_lt
  rw [log_pow] at hlog
  rw [rectModulusUpperBound_def]
  have hmul := mul_lt_mul_of_pos_left hlog (one_div_pos.2 pi_pos)
  linarith [show (1 / π) * ((2 : ℕ) * log (2 * t)) = (2 / π) * log (2 * t) by push_cast; ring]

/-! ### 4. Mean and Power-Mean Inequalities for $\mathcal{M}(\Gamma_b)$ (Theorem 4.7) -/

/-- Strict antitonicity of the Grötzsch ring modulus $\mu$ on $(0, 1)$. -/
theorem strictAntiOn_grotzschModulus : StrictAntiOn grotzschModulus (Ioo 0 1) :=
  strictAntiOn_grotzschModulus_aux

private lemma strictConvexOn_neg_grotzschModulus_exp_neg :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ -grotzschModulus (Real.exp (-x))) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -grotzschModulus (Real.exp (-t)))
        (-(π ^ 2 / (4 * (complModulus (Real.exp (-x)) * legendreK (Real.exp (-x))) ^ 2))) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hr : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    refine (((hasDerivAt_grotzschModulus hr).comp x hexp).neg).congr_deriv ?_
    have hr_ne : Real.exp (-x) ≠ 0 := hr.1.ne'
    have hc_ne : complModulus (Real.exp (-x)) ≠ 0 := (complModulus_pos_of_mem_Ioo hr).ne'
    have hK_ne : legendreK (Real.exp (-x)) ≠ 0 := (legendreK_pos_of_mem_Ioo hr).ne'
    field_simp [hr_ne, hc_ne, hK_ne]
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  have hx0 : 0 < x := hx; have hy0 : 0 < y := hy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have hrx : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hry : Real.exp (-y) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hanti := strictAntiOn_complModulus_rpow_mul_legendreK (c := 1) (by norm_num)
    ⟨hry.1.le, hry.2⟩ ⟨hrx.1.le, hrx.2⟩ (Real.exp_lt_exp.2 (by linarith))
  simp only [rpow_one] at hanti
  have hpos_y : 0 < complModulus (Real.exp (-y)) * legendreK (Real.exp (-y)) :=
    mul_pos (complModulus_pos_of_mem_Ioo hry) (legendreK_pos_of_mem_Ioo hry)
  have hpos_x : 0 < complModulus (Real.exp (-x)) * legendreK (Real.exp (-x)) :=
    mul_pos (complModulus_pos_of_mem_Ioo hrx) (legendreK_pos_of_mem_Ioo hrx)
  have hsq : (complModulus (Real.exp (-x)) * legendreK (Real.exp (-x))) ^ 2 <
      (complModulus (Real.exp (-y)) * legendreK (Real.exp (-y))) ^ 2 := by nlinarith
  exact neg_lt_neg (div_lt_div_of_pos_left (pow_pos pi_pos 2)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hpos_x)) (by linarith))

private lemma exp_neg_half_add_neg_log {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-((-Real.log s + -Real.log t) / 2)) = √(s * t) := by
  rw [← sq_eq_sq₀ (Real.exp_nonneg _) (sqrt_nonneg _), ← Real.exp_nat_mul,
    sq_sqrt (mul_pos hs ht).le,
    show (2 : ℕ) * -((-Real.log s + -Real.log t) / 2) = Real.log s + Real.log t by push_cast; ring,
    Real.exp_add, Real.exp_log hs, Real.exp_log ht]

/-- Geometric--arithmetic inequality for the Grötzsch ring modulus (AVV 1997, Theorem 5.12(1)):
$\frac{\mu(s) + \mu(t)}{2} \leq \mu(\sqrt{st})$ for $s, t \in (0, 1)$. -/
theorem grotzschModulus_add_div_two_le_grotzschModulus_sqrt
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (grotzschModulus s + grotzschModulus t) / 2 ≤ grotzschModulus (√(s * t)) := by
  have hconv := strictConvexOn_neg_grotzschModulus_exp_neg.convexOn.2
    (neg_pos.2 (Real.log_neg hs.1 hs.2)) (neg_pos.2 (Real.log_neg ht.1 ht.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * -Real.log s + (1 / 2 : ℝ) * -Real.log t =
      (-Real.log s + -Real.log t) / 2 by ring,
    exp_neg_half_add_neg_log hs.1 ht.1, neg_neg, neg_neg,
    Real.exp_log hs.1, Real.exp_log ht.1] at hconv
  linarith

/-- Equality condition in the Grötzsch geometric--arithmetic inequality:
$\frac{\mu(s) + \mu(t)}{2} = \mu(\sqrt{st})$ if and only if $s = t$. -/
theorem grotzschModulus_add_div_two_eq_grotzschModulus_sqrt_iff
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (grotzschModulus s + grotzschModulus t) / 2 = grotzschModulus (√(s * t)) ↔ s = t := by
  constructor
  · intro heq; by_contra hne
    have hxy : -Real.log s ≠ -Real.log t := fun h ↦
      hne ((Real.log_injOn_pos hs.1 ht.1) (neg_inj.1 h))
    have hlt := strictConvexOn_neg_grotzschModulus_exp_neg.2
      (neg_pos.2 (Real.log_neg hs.1 hs.2)) (neg_pos.2 (Real.log_neg ht.1 ht.2)) hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hlt
    rw [show (1 / 2 : ℝ) * -Real.log s + (1 / 2 : ℝ) * -Real.log t =
        (-Real.log s + -Real.log t) / 2 by ring,
      exp_neg_half_add_neg_log hs.1 ht.1, neg_neg, neg_neg,
      Real.exp_log hs.1, Real.exp_log ht.1] at hlt
    linarith
  · rintro rfl; rw [← sq, sqrt_sq hs.1.le]; ring

private lemma strictMonoOn_rectUnitExteriorModulus :
    StrictMonoOn rectUnitExteriorModulus (Ioi 0) := fun a ha b hb hab ↦ by
  rw [rectUnitExteriorModulus_eq, rectUnitExteriorModulus_eq]
  exact div_lt_div_of_pos_right (strictAntiOn_grotzschModulus
    (psiInv_mem_Ioo (one_div_pos.2 hb)) (psiInv_mem_Ioo (one_div_pos.2 ha))
    (strictMonoOn_psiInv (one_div_pos.2 hb) (one_div_pos.2 ha)
      (one_div_lt_one_div_of_lt ha hab))) pi_pos

private lemma rectUnitExteriorModulus_injOn : InjOn rectUnitExteriorModulus (Ioi 0) :=
  strictMonoOn_rectUnitExteriorModulus.injOn

private lemma hasDerivAt_grotzschModulus_comp_psiInv_div_pi {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ grotzschModulus (psiInv x) / π)
      (-((legendreEcCompl (psiInv a) - psiInv a * legendreKCompl (psiInv a)) /
          (1 - psiInv a)) ^ 2 /
        (4 * psiInv a * legendreK (psiInv a) ^ 2)) a := by
  have h := (hasDerivAt_grotzschModulus_comp_psiInv_sub_inv ha).add
    (by simpa [one_div] using hasDerivAt_inv ha.ne')
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.add_apply]; rw [one_div, sub_add_cancel])).congr_deriv ?_
  set u := psiInv a
  have hu : u ∈ Ioo 0 1 := psiInv_mem_Ioo ha
  have ha_eq : a = 2 * (legendreEc u - (1 - u) * legendreK u) /
      (legendreEcCompl u - u * legendreKCompl u) := by rw [← psi_psiInv ha, psi_def]
  have hu_ne : u ≠ 0 := hu.1.ne'; have hsu_ne : √u ≠ 0 := (sqrt_pos.2 hu.1).ne'
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have hK : legendreK u ≠ 0 := (legendreK_pos_of_mem_Ioo hu).ne'
  have hnum : legendreEc u - (1 - u) * legendreK u ≠ 0 := (psiNum_pos hu).ne'
  have hden : legendreEcCompl u - u * legendreKCompl u ≠ 0 := (psiDen_pos hu).ne'
  rw [ha_eq]; field_simp [hu_ne, hsu_ne, h1u, hK, hnum, hden]; rw [sq_sqrt hu.1.le]; ring

private lemma strictConvexOn_log_grotzschModulus_comp_psiInv_div_pi :
    StrictConvexOn ℝ (Ioi 0) (fun a : ℝ ↦ log (grotzschModulus (psiInv a) / π)) := by
  have hderiv : ∀ a ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ log (grotzschModulus (psiInv x) / π))
        (-((1 / 2) * (1 / (psiInv a * legendreKCompl (psiInv a))) *
          (1 / legendreK (psiInv a)) *
          ((legendreEcCompl (psiInv a) - psiInv a * legendreKCompl (psiInv a)) /
            (1 - psiInv a)) ^ 2)) a := by
    intro a ha
    have hu : psiInv a ∈ Ioo 0 1 := psiInv_mem_Ioo ha
    refine ((hasDerivAt_grotzschModulus_comp_psiInv_div_pi ha).log
      (div_pos (grotzschModulus_pos hu) pi_pos).ne').congr_deriv ?_
    rw [grotzschModulus_def]
    have hu_ne : psiInv a ≠ 0 := hu.1.ne'; have h1u : 1 - psiInv a ≠ 0 := by linarith [hu.2]
    have hK : legendreK (psiInv a) ≠ 0 := (legendreK_pos_of_mem_Ioo hu).ne'
    have hKc : legendreKCompl (psiInv a) ≠ 0 := (legendreKCompl_pos_of_mem_Ioo hu).ne'
    field_simp [pi_ne_zero, hu_ne, h1u, hK, hKc]; ring
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun a ha ↦ (hderiv a ha).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro a ha b hb hab
  rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
  set ua := psiInv a; set ub := psiInv b
  have hua : ua ∈ Ioo 0 1 := psiInv_mem_Ioo ha; have hub : ub ∈ Ioo 0 1 := psiInv_mem_Ioo hb
  have huab : ua < ub := strictMonoOn_psiInv ha hb hab
  have h1 : 1 / (ub * legendreKCompl ub) < 1 / (ua * legendreKCompl ua) := by
    have hcompl_lt : complModulus ub < complModulus ua := by
      rw [complModulus_def, complModulus_def]
      exact sqrt_lt_sqrt (by nlinarith [hub.1, hub.2]) (by nlinarith [hua.1, huab])
    have heq (r : ℝ) (hr : r ∈ Ioo 0 1) : r * legendreKCompl r =
        complModulus (complModulus r) ^ (1 : ℝ) * legendreK (complModulus r) := by
      rw [rpow_one, complModulus_complModulus hr.1.le hr.2.le, legendreKCompl_def]
    have hinc : ua * legendreKCompl ua < ub * legendreKCompl ub := by
      rw [heq ua hua, heq ub hub]
      exact strictAntiOn_complModulus_rpow_mul_legendreK (c := 1) (by norm_num)
        ⟨(complModulus_pos_of_mem_Ioo hub).le, complModulus_lt_one_of_mem_Ioo hub⟩
        ⟨(complModulus_pos_of_mem_Ioo hua).le, complModulus_lt_one_of_mem_Ioo hua⟩ hcompl_lt
    exact one_div_lt_one_div_of_lt (mul_pos hua.1 (legendreKCompl_pos_of_mem_Ioo hua)) hinc
  have h2 : 1 / legendreK ub < 1 / legendreK ua :=
    one_div_lt_one_div_of_lt (legendreK_pos_of_mem_Ioo hua)
      (strictMonoOn_legendreK ⟨hua.1.le, hua.2⟩ ⟨hub.1.le, hub.2⟩ huab)
  have h3 : ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2 <
      ((legendreEcCompl ua - ua * legendreKCompl ua) / (1 - ua)) ^ 2 :=
    (sq_lt_sq₀ (psiDen_div_one_sub_mem_Ioo hub).1.le (psiDen_div_one_sub_mem_Ioo hua).1.le).2
      (strictAntiOn_psiDen_div_one_sub hua hub huab)
  have h1_pos : 0 < 1 / (ub * legendreKCompl ub) :=
    one_div_pos.2 (mul_pos hub.1 (legendreKCompl_pos_of_mem_Ioo hub))
  have h2_pos : 0 < 1 / legendreK ub := one_div_pos.2 (legendreK_pos_of_mem_Ioo hub)
  have h3_pos : 0 < ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2 :=
    sq_pos_of_pos (psiDen_div_one_sub_mem_Ioo hub).1
  have hprod : (1 / 2) * (1 / (ub * legendreKCompl ub)) * (1 / legendreK ub) *
      ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2 <
      (1 / 2) * (1 / (ua * legendreKCompl ua)) * (1 / legendreK ua) *
      ((legendreEcCompl ua - ua * legendreKCompl ua) / (1 - ua)) ^ 2 :=
    calc (1 / 2) * (1 / (ub * legendreKCompl ub)) * (1 / legendreK ub) *
          ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2
        < (1 / 2) * (1 / (ua * legendreKCompl ua)) * (1 / legendreK ub) *
          ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left h1 (by norm_num)) h2_pos) h3_pos
      _ < (1 / 2) * (1 / (ua * legendreKCompl ua)) * (1 / legendreK ua) *
          ((legendreEcCompl ub - ub * legendreKCompl ub) / (1 - ub)) ^ 2 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2
            (mul_pos (by norm_num) (h1_pos.trans h1))) h3_pos
      _ < (1 / 2) * (1 / (ua * legendreKCompl ua)) * (1 / legendreK ua) *
          ((legendreEcCompl ua - ua * legendreKCompl ua) / (1 - ua)) ^ 2 :=
          mul_lt_mul_of_pos_left h3
            (mul_pos (mul_pos (by norm_num) (h1_pos.trans h1)) (h2_pos.trans h2))
  linarith

/-- Theorem 4.7 (1), first inequality:
$\mathcal{M}(\Gamma_{2ab/(a+b)}) \leq \sqrt{\mathcal{M}(\Gamma_a)\mathcal{M}(\Gamma_b)}$
for $a, b > 0$. -/
theorem rectUnitExteriorModulus_harmonic_le_geom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectUnitExteriorModulus (2 * a * b / (a + b)) ≤
      √(rectUnitExteriorModulus a * rectUnitExteriorModulus b) := by
  have hconv := strictConvexOn_log_grotzschModulus_comp_psiInv_div_pi.convexOn.2
    (one_div_pos.2 ha) (one_div_pos.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv
  have havg : (1 / 2 : ℝ) * (1 / a) + (1 / 2 : ℝ) * (1 / b) = 1 / (2 * a * b / (a + b)) := by
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring
  have hlog_rhs : (1 / 2 : ℝ) * log (rectUnitExteriorModulus a) +
      (1 / 2 : ℝ) * log (rectUnitExteriorModulus b) =
      log (√(rectUnitExteriorModulus a * rectUnitExteriorModulus b)) := by
    rw [log_sqrt (mul_pos (rectUnitExteriorModulus_pos ha) (rectUnitExteriorModulus_pos hb)).le,
      log_mul (rectUnitExteriorModulus_pos ha).ne' (rectUnitExteriorModulus_pos hb).ne']; ring
  rw [havg, ← rectUnitExteriorModulus_eq, ← rectUnitExteriorModulus_eq,
    ← rectUnitExteriorModulus_eq, hlog_rhs] at hconv
  exact (log_le_log_iff (rectUnitExteriorModulus_pos (div_pos (by positivity) (add_pos ha hb)))
    (sqrt_pos.2 (mul_pos (rectUnitExteriorModulus_pos ha) (rectUnitExteriorModulus_pos hb)))).1
    hconv

/-- Theorem 4.7 (1), equality in the first inequality holds if and only if $a = b$. -/
theorem rectUnitExteriorModulus_harmonic_eq_geom_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectUnitExteriorModulus (2 * a * b / (a + b)) =
      √(rectUnitExteriorModulus a * rectUnitExteriorModulus b) ↔ a = b := by
  constructor
  · intro heq; by_contra hne
    have hxy : (1 : ℝ) / a ≠ 1 / b := fun h ↦ hne (inv_inj.1 (by simpa [one_div] using h))
    have hlt := strictConvexOn_log_grotzschModulus_comp_psiInv_div_pi.2
      (one_div_pos.2 ha) (one_div_pos.2 hb) hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hlt
    have havg : (1 / 2 : ℝ) * (1 / a) + (1 / 2 : ℝ) * (1 / b) = 1 / (2 * a * b / (a + b)) := by
      field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring
    rw [havg, ← rectUnitExteriorModulus_eq, ← rectUnitExteriorModulus_eq,
      ← rectUnitExteriorModulus_eq, heq,
      log_sqrt (mul_pos (rectUnitExteriorModulus_pos ha) (rectUnitExteriorModulus_pos hb)).le,
      log_mul (rectUnitExteriorModulus_pos ha).ne' (rectUnitExteriorModulus_pos hb).ne'] at hlt
    linarith
  · rintro rfl
    have hab : 2 * a * a / (a + a) = a := by field_simp [ha.ne']; ring
    rw [hab, ← sq, sqrt_sq (rectUnitExteriorModulus_pos ha).le]

/-- Theorem 4.7 (1), second inequality:
$\sqrt{\mathcal{M}(\Gamma_a)\mathcal{M}(\Gamma_b)} \leq
  \frac{\mathcal{M}(\Gamma_a) + \mathcal{M}(\Gamma_b)}{2}$ for $a, b > 0$. -/
theorem sqrt_rectUnitExteriorModulus_mul_le_arith {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(rectUnitExteriorModulus a * rectUnitExteriorModulus b) ≤
      (rectUnitExteriorModulus a + rectUnitExteriorModulus b) / 2 := by
  have hMa := rectUnitExteriorModulus_pos ha; have hMb := rectUnitExteriorModulus_pos hb
  have hsq : 0 ≤ (√(rectUnitExteriorModulus a) - √(rectUnitExteriorModulus b)) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_sqrt hMa.le, sq_sqrt hMb.le, mul_assoc 2, ← sqrt_mul hMa.le] at hsq; linarith

/-- Theorem 4.7 (1), equality in the second inequality holds if and only if $a = b$. -/
theorem sqrt_rectUnitExteriorModulus_mul_eq_arith_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(rectUnitExteriorModulus a * rectUnitExteriorModulus b) =
      (rectUnitExteriorModulus a + rectUnitExteriorModulus b) / 2 ↔ a = b := by
  have hMa := rectUnitExteriorModulus_pos ha; have hMb := rectUnitExteriorModulus_pos hb
  constructor
  · intro heq
    have hsq : (√(rectUnitExteriorModulus a) - √(rectUnitExteriorModulus b)) ^ 2 = 0 := by
      rw [sub_sq, sq_sqrt hMa.le, sq_sqrt hMb.le, mul_assoc 2, ← sqrt_mul hMa.le]; linarith
    have hsub : √(rectUnitExteriorModulus a) = √(rectUnitExteriorModulus b) :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have hMeq : rectUnitExteriorModulus a = rectUnitExteriorModulus b := by
      have := congrArg (· ^ 2) hsub; rwa [sq_sqrt hMa.le, sq_sqrt hMb.le] at this
    exact rectUnitExteriorModulus_injOn ha hb hMeq
  · rintro rfl; rw [← sq, sqrt_sq hMa.le]; ring

private lemma grotzschModulus_arith_chain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (grotzschModulus (psiInv (1 / a)) + grotzschModulus (psiInv (1 / b))) / 2 ≤
      grotzschModulus (√(psiInv (1 / a) * psiInv (1 / b))) ∧
    grotzschModulus (√(psiInv (1 / a) * psiInv (1 / b))) ≤
      grotzschModulus (psiInv (1 / ((a + b) / 2))) := by
  set s := psiInv (1 / a); set t := psiInv (1 / b)
  have hs : s ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 ha)
  have ht : t ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hb)
  have hst_sqrt : √(s * t) ∈ Ioo 0 1 :=
    ⟨sqrt_pos.2 (mul_pos hs.1 ht.1),
      (Real.sqrt_lt' zero_lt_one).2 (by nlinarith [hs.1, hs.2, ht.2])⟩
  have hhm_le_gm : powerMean (-1) s t ≤ √(s * t) := by
    rw [powerMean_neg_one hs.1 ht.1, div_le_iff₀ (add_pos hs.1 ht.1)]
    have hsq : 0 ≤ (√s - √t) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_sqrt hs.1.le, sq_sqrt ht.1.le, mul_assoc 2, ← sqrt_mul hs.1.le] at hsq
    have hst_sq : √(s * t) ^ 2 = s * t := sq_sqrt (mul_pos hs.1 ht.1).le
    have hst_pos : 0 < √(s * t) := hst_sqrt.1
    nlinarith [sq_nonneg (√(s * t) - 1)]
  have hhm_mem : powerMean (-1) s t ∈ Ioo 0 1 :=
    ⟨powerMean_pos hs.1 ht.1, hhm_le_gm.trans_lt hst_sqrt.2⟩
  have h5 := powerMean_le_psi_powerMean_of_le_neg_one (p := -1) le_rfl hs ht
  rw [psi_psiInv (one_div_pos.2 ha), psi_psiInv (one_div_pos.2 hb),
    powerMean_neg_one (one_div_pos.2 ha) (one_div_pos.2 hb)] at h5
  have havg_eq : 2 * (1 / a) * (1 / b) / (1 / a + 1 / b) = 1 / ((a + b) / 2) := by
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring
  rw [havg_eq] at h5
  have hinv_le : psiInv (1 / ((a + b) / 2)) ≤ powerMean (-1) s t := by
    rw [← psiInv_psi hhm_mem]
    exact strictMonoOn_psiInv.monotoneOn (one_div_pos.2 (div_pos (add_pos ha hb) two_pos))
      (psi_pos hhm_mem) h5
  refine ⟨grotzschModulus_add_div_two_le_grotzschModulus_sqrt hs ht, ?_⟩
  exact (strictAntiOn_grotzschModulus.antitoneOn hhm_mem hst_sqrt hhm_le_gm).trans
    (strictAntiOn_grotzschModulus.antitoneOn
      (psiInv_mem_Ioo (one_div_pos.2 (div_pos (add_pos ha hb) two_pos))) hhm_mem hinv_le)

/-- Theorem 4.7 (1), third inequality:
$\frac{\mathcal{M}(\Gamma_a) + \mathcal{M}(\Gamma_b)}{2} \leq \mathcal{M}(\Gamma_{(a+b)/2})$
for $a, b > 0$. -/
theorem rectUnitExteriorModulus_arith_le_arith {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rectUnitExteriorModulus a + rectUnitExteriorModulus b) / 2 ≤
      rectUnitExteriorModulus ((a + b) / 2) := by
  obtain ⟨h1, h2⟩ := grotzschModulus_arith_chain ha hb
  rw [rectUnitExteriorModulus_eq, rectUnitExteriorModulus_eq, rectUnitExteriorModulus_eq]
  have hdiv := div_le_div_of_nonneg_right (h1.trans h2) pi_pos.le
  linarith [show (grotzschModulus (psiInv (1 / a)) + grotzschModulus (psiInv (1 / b))) / 2 / π =
    (grotzschModulus (psiInv (1 / a)) / π + grotzschModulus (psiInv (1 / b)) / π) / 2 by ring]

/-- Theorem 4.7 (1), equality in the third inequality holds if and only if $a = b$. -/
theorem rectUnitExteriorModulus_arith_eq_arith_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rectUnitExteriorModulus a + rectUnitExteriorModulus b) / 2 =
      rectUnitExteriorModulus ((a + b) / 2) ↔ a = b := by
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := grotzschModulus_arith_chain ha hb
    rw [rectUnitExteriorModulus_eq, rectUnitExteriorModulus_eq, rectUnitExteriorModulus_eq] at heq
    have hmu_eq : (grotzschModulus (psiInv (1 / a)) + grotzschModulus (psiInv (1 / b))) / 2 =
        grotzschModulus (√(psiInv (1 / a) * psiInv (1 / b))) := by
      have hdiv : (grotzschModulus (psiInv (1 / a)) + grotzschModulus (psiInv (1 / b))) / 2 =
          grotzschModulus (psiInv (1 / ((a + b) / 2))) := by
        have := congrArg (· * π) heq; field_simp [pi_ne_zero] at this ⊢; linarith
      linarith
    have hst : psiInv (1 / a) = psiInv (1 / b) :=
      (grotzschModulus_add_div_two_eq_grotzschModulus_sqrt_iff
        (psiInv_mem_Ioo (one_div_pos.2 ha)) (psiInv_mem_Ioo (one_div_pos.2 hb))).1 hmu_eq
    have hab_inv : (1 : ℝ) / a = 1 / b := by
      have := congrArg psi hst
      rwa [psi_psiInv (one_div_pos.2 ha), psi_psiInv (one_div_pos.2 hb)] at this
    exact inv_inj.1 (by simpa [one_div] using hab_inv)
  · rintro rfl; rw [add_self_div_two, add_self_div_two]

private noncomputable def rectUnitExteriorModulusDeriv (x : ℝ) : ℝ :=
  ((legendreEc (psiInv (1 / x)) - (1 - psiInv (1 / x)) * legendreK (psiInv (1 / x))) /
    (√(psiInv (1 / x)) * (1 - psiInv (1 / x)) * legendreK (psiInv (1 / x)))) ^ 2

private lemma hasDerivAt_rectUnitExteriorModulus' {x : ℝ} (hx : 0 < x) :
    HasDerivAt rectUnitExteriorModulus (rectUnitExteriorModulusDeriv x) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using hasDerivAt_inv hx.ne'
  have hcomp := (hasDerivAt_grotzschModulus_comp_psiInv_div_pi (one_div_pos.2 hx)).comp x hinv
  dsimp only [Function.comp_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [rectUnitExteriorModulusDeriv]
  set u := psiInv (1 / x)
  have hu : u ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hx)
  have hx_inv : 1 / x = 2 * (legendreEc u - (1 - u) * legendreK u) /
      (legendreEcCompl u - u * legendreKCompl u) := by
    rw [← psi_psiInv (one_div_pos.2 hx), psi_def]
  have hu_ne : u ≠ 0 := hu.1.ne'; have hsu_ne : √u ≠ 0 := (sqrt_pos.2 hu.1).ne'
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have hK : legendreK u ≠ 0 := (legendreK_pos_of_mem_Ioo hu).ne'
  have hnum : legendreEc u - (1 - u) * legendreK u ≠ 0 := (psiNum_pos hu).ne'
  have hden : legendreEcCompl u - u * legendreKCompl u ≠ 0 := (psiDen_pos hu).ne'
  have hx2 : x ^ 2 = ((legendreEcCompl u - u * legendreKCompl u) /
      (2 * (legendreEc u - (1 - u) * legendreK u))) ^ 2 := by
    rw [← one_div_one_div x, hx_inv, one_div_div]
  rw [hx2]
  field_simp [hu_ne, hsu_ne, h1u, hK, hnum, hden]; rw [sq_sqrt hu.1.le]; ring

private lemma hasDerivAt_powerMean_left_pos {p y u : ℝ} (hp : p ≠ 0) (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ powerMean p x y) ((1 / 2) * (u / powerMean p u y) ^ (p - 1)) u := by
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

private lemma hasDerivAt_thm44Aux {p y u : ℝ} (hp : p ≠ 0) (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) y) :
    HasDerivAt (fun x : ℝ ↦ rectUnitExteriorModulus (powerMean p x y) ^ p -
        (rectUnitExteriorModulus x ^ p + rectUnitExteriorModulus y ^ p) / 2)
      ((p / 2) * u ^ (p - 1) *
        ((rectUnitExteriorModulus (powerMean p u y) / powerMean p u y) ^ (p - 1) *
            rectUnitExteriorModulusDeriv (powerMean p u y) -
          (rectUnitExteriorModulus u / u) ^ (p - 1) * rectUnitExteriorModulusDeriv u)) u := by
  have ht_pos : 0 < powerMean p u y := powerMean_pos hu.1 hy
  have hMt_pos : 0 < rectUnitExteriorModulus (powerMean p u y) := rectUnitExteriorModulus_pos ht_pos
  have hMu_pos : 0 < rectUnitExteriorModulus u := rectUnitExteriorModulus_pos hu.1
  have hcomp := (hasDerivAt_rectUnitExteriorModulus' ht_pos).comp u
    (hasDerivAt_powerMean_left_pos hp hy hu.1)
  dsimp only [Function.comp_def] at hcomp
  have hd1 := hcomp.rpow_const (p := p) (Or.inl hMt_pos.ne')
  have hd2 := (((hasDerivAt_rectUnitExteriorModulus' hu.1).rpow_const (p := p)
    (Or.inl hMu_pos.ne')).add_const (rectUnitExteriorModulus y ^ p)).div_const 2
  refine (hd1.sub hd2).congr_deriv ?_
  rw [div_rpow hMt_pos.le ht_pos.le, div_rpow hMu_pos.le hu.1.le,
    div_rpow hu.1.le ht_pos.le, rpow_sub ht_pos, rpow_one]
  field_simp [ht_pos.ne', (rpow_pos_of_pos ht_pos p).ne', (rpow_pos_of_pos hu.1 (p - 1)).ne']

private lemma mod_div_self_mul_deriv_eq {x : ℝ} (hx : 0 < x) (p : ℝ) :
    (rectUnitExteriorModulus x / x) ^ (p - 1) * rectUnitExteriorModulusDeriv x =
      ((grotzschModulus (psiInv (1 / x)) * psi (psiInv (1 / x))) / π) ^ (p - 1) *
        ((legendreEc (psiInv (1 / x)) - (1 - psiInv (1 / x)) * legendreK (psiInv (1 / x))) /
          (√(psiInv (1 / x)) * (1 - psiInv (1 / x)) * legendreK (psiInv (1 / x)))) ^ 2 := by
  rw [rectUnitExteriorModulus_eq, rectUnitExteriorModulusDeriv, psi_psiInv (one_div_pos.2 hx)]
  congr 2; field_simp [pi_ne_zero, hx.ne']

private lemma strictAntiOn_mod_div_self_mul_deriv_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    StrictAntiOn (fun x : ℝ ↦
      (rectUnitExteriorModulus x / x) ^ (p - 1) * rectUnitExteriorModulusDeriv x) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only; rw [mod_div_self_mul_deriv_eq hx p, mod_div_self_mul_deriv_eq hy p]
  set ux := psiInv (1 / x); set uy := psiInv (1 / y)
  have hux : ux ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hx)
  have huy : uy ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hy)
  have huy_lt_ux : uy < ux :=
    strictMonoOn_psiInv (one_div_pos.2 hy) (one_div_pos.2 hx) (one_div_lt_one_div_of_lt hx hxy)
  have hA_pos : 0 < (grotzschModulus uy * psi uy) / π :=
    div_pos (grotzschModulus_mul_psi_pos huy) pi_pos
  have hA_lt : (grotzschModulus uy * psi uy) / π < (grotzschModulus ux * psi ux) / π :=
    div_lt_div_of_pos_right (strictMonoOn_grotzschModulus_mul_psi huy hux huy_lt_ux) pi_pos
  have hA_pow := rpow_le_rpow hA_pos.le hA_lt.le (sub_nonneg.2 hp)
  have hB_pos : 0 < ((legendreEc uy - (1 - uy) * legendreK uy) /
      (√uy * (1 - uy) * legendreK uy)) ^ 2 := sq_pos_of_pos (mylemma8_pos huy)
  have hB_lt : ((legendreEc uy - (1 - uy) * legendreK uy) /
      (√uy * (1 - uy) * legendreK uy)) ^ 2 <
      ((legendreEc ux - (1 - ux) * legendreK ux) /
      (√ux * (1 - ux) * legendreK ux)) ^ 2 :=
    (sq_lt_sq₀ (mylemma8_pos huy).le (mylemma8_pos hux).le).2
      (strictMonoOn_mylemma8 huy hux huy_lt_ux)
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hA_pow hB_lt hB_pos.le
    (rpow_pos_of_pos (div_pos (grotzschModulus_mul_psi_pos hux) pi_pos) _)

private lemma strictMonoOn_mod_div_self_mul_deriv_of_le_neg_one {p : ℝ} (hp : p ≤ -1) :
    StrictMonoOn (fun x : ℝ ↦
      (rectUnitExteriorModulus x / x) ^ (p - 1) * rectUnitExteriorModulusDeriv x) (Ioi 0) := by
  have fac (u : ℝ) (hu : u ∈ Ioo 0 1) :
      ((grotzschModulus u * psi u) / π) ^ (p - 1) *
        ((legendreEc u - (1 - u) * legendreK u) / (√u * (1 - u) * legendreK u)) ^ 2 =
      ((grotzschModulus u * psi u) / π) ^ (p + 1) *
        (((legendreEcCompl u - u * legendreKCompl u) / (1 - u)) /
          (√u * legendreKCompl u)) ^ 2 := by
    have hgp_pos : 0 < (grotzschModulus u * psi u) / π :=
      div_pos (grotzschModulus_mul_psi_pos hu) pi_pos
    rw [show p - 1 = (p + 1) + (-2 : ℝ) by ring, rpow_add hgp_pos,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hgp_pos.le, rpow_natCast, mul_assoc]
    congr 1
    rw [grotzschModulus_def, psi_def]
    set A := legendreEc u - (1 - u) * legendreK u
    set B := legendreEcCompl u - u * legendreKCompl u
    have hu_ne : u ≠ 0 := hu.1.ne'; have hsu_ne : √u ≠ 0 := (sqrt_pos.2 hu.1).ne'
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hK : legendreK u ≠ 0 := (legendreK_pos_of_mem_Ioo hu).ne'
    have hKc : legendreKCompl u ≠ 0 := (legendreKCompl_pos_of_mem_Ioo hu).ne'
    have hA : A ≠ 0 := (psiNum_pos hu).ne'
    have hB : B ≠ 0 := (psiDen_pos hu).ne'
    field_simp [pi_ne_zero, hu_ne, hsu_ne, h1u, hK, hKc, hA, hB]
  intro x hx y hy hxy
  dsimp only
  rw [mod_div_self_mul_deriv_eq hx p, mod_div_self_mul_deriv_eq hy p,
    fac _ (psiInv_mem_Ioo (one_div_pos.2 hx)), fac _ (psiInv_mem_Ioo (one_div_pos.2 hy))]
  set ux := psiInv (1 / x); set uy := psiInv (1 / y)
  have hux : ux ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hx)
  have huy : uy ∈ Ioo 0 1 := psiInv_mem_Ioo (one_div_pos.2 hy)
  have huy_lt_ux : uy < ux :=
    strictMonoOn_psiInv (one_div_pos.2 hy) (one_div_pos.2 hx) (one_div_lt_one_div_of_lt hx hxy)
  have hA_pos : 0 < (grotzschModulus uy * psi uy) / π :=
    div_pos (grotzschModulus_mul_psi_pos huy) pi_pos
  have hA_lt : (grotzschModulus uy * psi uy) / π < (grotzschModulus ux * psi ux) / π :=
    div_lt_div_of_pos_right (strictMonoOn_grotzschModulus_mul_psi huy hux huy_lt_ux) pi_pos
  have hA_pow : ((grotzschModulus ux * psi ux) / π) ^ (p + 1) ≤
      ((grotzschModulus uy * psi uy) / π) ^ (p + 1) := by
    rcases eq_or_lt_of_le hp with rfl | hlt
    · norm_num
    · exact (rpow_lt_rpow_of_neg hA_pos hA_lt (by linarith)).le
  have hcompl_lt : complModulus ux < complModulus uy := by
    rw [complModulus_def, complModulus_def]
    exact sqrt_lt_sqrt (by nlinarith [hux.1, hux.2]) (by nlinarith [huy.1, huy_lt_ux])
  have hsqrtK_inc : √uy * legendreKCompl uy < √ux * legendreKCompl ux := by
    have heq (r : ℝ) (hr : r ∈ Ioo 0 1) : √r * legendreKCompl r =
        complModulus (complModulus r) ^ (1 / 2 : ℝ) * legendreK (complModulus r) := by
      rw [sqrt_eq_rpow, complModulus_complModulus hr.1.le hr.2.le, legendreKCompl_def]
    rw [heq uy huy, heq ux hux]
    exact strictAntiOn_complModulus_rpow_mul_legendreK (c := 1 / 2) le_rfl
      ⟨(complModulus_pos_of_mem_Ioo hux).le, complModulus_lt_one_of_mem_Ioo hux⟩
      ⟨(complModulus_pos_of_mem_Ioo huy).le, complModulus_lt_one_of_mem_Ioo huy⟩ hcompl_lt
  have hq_lt : ((legendreEcCompl ux - ux * legendreKCompl ux) / (1 - ux)) /
      (√ux * legendreKCompl ux) <
      ((legendreEcCompl uy - uy * legendreKCompl uy) / (1 - uy)) /
      (√uy * legendreKCompl uy) :=
    calc ((legendreEcCompl ux - ux * legendreKCompl ux) / (1 - ux)) / (√ux * legendreKCompl ux)
        < ((legendreEcCompl uy - uy * legendreKCompl uy) / (1 - uy)) / (√ux * legendreKCompl ux) :=
          div_lt_div_of_pos_right (strictAntiOn_psiDen_div_one_sub huy hux huy_lt_ux)
            (mul_pos (sqrt_pos.2 hux.1) (legendreKCompl_pos_of_mem_Ioo hux))
      _ < ((legendreEcCompl uy - uy * legendreKCompl uy) / (1 - uy)) / (√uy * legendreKCompl uy) :=
          div_lt_div_of_pos_left (psiDen_div_one_sub_mem_Ioo huy).1
            (mul_pos (sqrt_pos.2 huy.1) (legendreKCompl_pos_of_mem_Ioo huy)) hsqrtK_inc
  have hB_pos : 0 < (((legendreEcCompl ux - ux * legendreKCompl ux) / (1 - ux)) /
      (√ux * legendreKCompl ux)) ^ 2 :=
    sq_pos_of_pos (div_pos (psiDen_div_one_sub_mem_Ioo hux).1
      (mul_pos (sqrt_pos.2 hux.1) (legendreKCompl_pos_of_mem_Ioo hux)))
  have hB_lt := (sq_lt_sq₀
    (div_nonneg (psiDen_div_one_sub_mem_Ioo hux).1.le
      (mul_pos (sqrt_pos.2 hux.1) (legendreKCompl_pos_of_mem_Ioo hux)).le)
    (div_nonneg (psiDen_div_one_sub_mem_Ioo huy).1.le
      (mul_pos (sqrt_pos.2 huy.1) (legendreKCompl_pos_of_mem_Ioo huy)).le)).2 hq_lt
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hA_pow hB_lt
    (sq_nonneg _) (rpow_pos_of_pos hA_pos _)

private lemma thm44Aux_pos_of_lt {p x y : ℝ} (hp : p ≠ 0) (hx : 0 < x) (hxy : x < y)
    (hanti : StrictAntiOn (fun u : ℝ ↦ rectUnitExteriorModulus (powerMean p u y) ^ p -
      (rectUnitExteriorModulus u ^ p + rectUnitExteriorModulus y ^ p) / 2) (Ioo 0 y)) :
    (rectUnitExteriorModulus x ^ p + rectUnitExteriorModulus y ^ p) / 2 <
      rectUnitExteriorModulus (powerMean p x y) ^ p := by
  have hy : 0 < y := hx.trans hxy
  have htend : Tendsto (fun u : ℝ ↦ rectUnitExteriorModulus (powerMean p u y) ^ p -
      (rectUnitExteriorModulus u ^ p + rectUnitExteriorModulus y ^ p) / 2) (𝓝[<] y) (𝓝 0) := by
    have hcont_M : ContinuousAt rectUnitExteriorModulus y :=
      (hasDerivAt_rectUnitExteriorModulus' hy).continuousAt
    have hcont_pm : ContinuousAt (fun u : ℝ ↦ powerMean p u y) y := by
      have hsum_pos : 0 < (y ^ p + y ^ p) / 2 := by positivity [rpow_pos_of_pos hy p]
      have hc : ContinuousAt (fun u : ℝ ↦ ((u ^ p + y ^ p) / 2) ^ (1 / p)) y :=
        ContinuousAt.rpow_const
          (((continuousAt_id.rpow_const (Or.inl hy.ne')).add continuousAt_const).div_const 2)
          (Or.inl hsum_pos.ne')
      exact hc.congr (Eventually.of_forall fun u ↦ (powerMean_of_ne_zero hp u y).symm)
    have hcomp : ContinuousAt (fun u : ℝ ↦ rectUnitExteriorModulus (powerMean p u y)) y :=
      ContinuousAt.comp (g := rectUnitExteriorModulus) (f := fun u : ℝ ↦ powerMean p u y) (x := y)
        (by rwa [powerMean_self p hy]) hcont_pm
    have h1 := ContinuousAt.rpow_const (p := p) hcomp (Or.inl (by
      rw [powerMean_self p hy]; exact (rectUnitExteriorModulus_pos hy).ne'))
    have h2 := ((ContinuousAt.rpow_const (p := p) hcont_M
      (Or.inl (rectUnitExteriorModulus_pos hy).ne')).add
      (continuousAt_const (y := rectUnitExteriorModulus y ^ p))).div_const 2
    have hsub := (h1.sub h2).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio y))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub
    rw [powerMean_self p hy, add_self_div_two, sub_self] at hsub
    exact hsub.congr fun _ ↦ rfl
  exact sub_pos.1 (pos_of_strictAntiOn_nhdsLT hanti htend ⟨hx, hxy⟩)

private lemma rectUnitExteriorModulus_powerMean_lt_of_le_neg_one {p a b : ℝ}
    (hp : p ≤ -1) (ha : 0 < a) (hab : a < b) :
    rectUnitExteriorModulus (powerMean p a b) <
      powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) := by
  have hp_neg : p < 0 := by linarith
  have hb : 0 < b := ha.trans hab
  have hanti : StrictAntiOn (fun u : ℝ ↦ rectUnitExteriorModulus (powerMean p u b) ^ p -
      (rectUnitExteriorModulus u ^ p + rectUnitExteriorModulus b ^ p) / 2) (Ioo 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 b)
      (fun u hu ↦ HasDerivAt.continuousAt
        (hasDerivAt_thm44Aux hp_neg.ne hb hu) |>.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_thm44Aux hp_neg.ne hb hu).deriv]
    have ht_mem := powerMean_mem_Ioo (p := p) hu.1 hu.2
    have hlt :=
      strictMonoOn_mod_div_self_mul_deriv_of_le_neg_one hp hu.1 (hu.1.trans ht_mem.1) ht_mem.1
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (rpow_pos_of_pos hu.1 _))
      (sub_pos.2 hlt)
  have haux := thm44Aux_pos_of_lt hp_neg.ne ha hab hanti
  have hMpm : 0 < rectUnitExteriorModulus (powerMean p a b) :=
    rectUnitExteriorModulus_pos (powerMean_pos (p := p) ha hb)
  have havg_pos : 0 < (rectUnitExteriorModulus a ^ p + rectUnitExteriorModulus b ^ p) / 2 :=
    div_pos (add_pos (rpow_pos_of_pos (rectUnitExteriorModulus_pos ha) p)
      (rpow_pos_of_pos (rectUnitExteriorModulus_pos hb) p)) two_pos
  conv_rhs => rw [powerMean_of_ne_zero hp_neg.ne]
  rw [show rectUnitExteriorModulus (powerMean p a b) =
      (rectUnitExteriorModulus (powerMean p a b) ^ p) ^ (1 / p) by
        rw [← rpow_mul hMpm.le, mul_one_div_cancel hp_neg.ne, rpow_one]]
  exact rpow_lt_rpow_of_neg havg_pos haux (div_neg_of_pos_of_neg zero_lt_one hp_neg)

private lemma powerMean_lt_rectUnitExteriorModulus_powerMean_of_one_le {p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hab : a < b) :
    powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) <
      rectUnitExteriorModulus (powerMean p a b) := by
  have hp_pos : 0 < p := by linarith
  have hb : 0 < b := ha.trans hab
  have hanti : StrictAntiOn (fun u : ℝ ↦ rectUnitExteriorModulus (powerMean p u b) ^ p -
      (rectUnitExteriorModulus u ^ p + rectUnitExteriorModulus b ^ p) / 2) (Ioo 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 b)
      (fun u hu ↦ HasDerivAt.continuousAt
        (hasDerivAt_thm44Aux hp_pos.ne' hb hu) |>.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_thm44Aux hp_pos.ne' hb hu).deriv]
    have ht_mem := powerMean_mem_Ioo (p := p) hu.1 hu.2
    have hlt := strictAntiOn_mod_div_self_mul_deriv_of_one_le hp hu.1 (hu.1.trans ht_mem.1) ht_mem.1
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (rpow_pos_of_pos hu.1 _)) (sub_neg.2 hlt)
  have haux := thm44Aux_pos_of_lt hp_pos.ne' ha hab hanti
  have hMpm : 0 < rectUnitExteriorModulus (powerMean p a b) :=
    rectUnitExteriorModulus_pos (powerMean_pos (p := p) ha hb)
  have havg_pos : 0 < (rectUnitExteriorModulus a ^ p + rectUnitExteriorModulus b ^ p) / 2 :=
    div_pos (add_pos (rpow_pos_of_pos (rectUnitExteriorModulus_pos ha) p)
      (rpow_pos_of_pos (rectUnitExteriorModulus_pos hb) p)) (by norm_num)
  conv_lhs => rw [powerMean_of_ne_zero hp_pos.ne']
  rw [show rectUnitExteriorModulus (powerMean p a b) =
      (rectUnitExteriorModulus (powerMean p a b) ^ p) ^ (1 / p) by
        rw [← rpow_mul hMpm.le, mul_one_div_cancel hp_pos.ne', rpow_one]]
  exact rpow_lt_rpow havg_pos.le haux (div_pos zero_lt_one hp_pos)

/-- Theorem 4.7 (2), first case: for $p \leq -1$ and $a, b > 0$,
$\mathcal{M}(\Gamma_{H_p(a,b)}) \leq H_p(\mathcal{M}(\Gamma_a), \mathcal{M}(\Gamma_b))$. -/
theorem rectUnitExteriorModulus_powerMean_le_of_le_neg_one {p a b : ℝ}
    (hp : p ≤ -1) (ha : 0 < a) (hb : 0 < b) :
    rectUnitExteriorModulus (powerMean p a b) ≤
      powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (rectUnitExteriorModulus_powerMean_lt_of_le_neg_one hp ha hab).le
  · rw [powerMean_self p ha, powerMean_self p (rectUnitExteriorModulus_pos ha)]
  · rw [powerMean_comm p a b, powerMean_comm p (rectUnitExteriorModulus a) _]
    exact (rectUnitExteriorModulus_powerMean_lt_of_le_neg_one hp hb hba).le

/-- Theorem 4.7 (2), equality for $p \leq -1$ holds if and only if $a = b$. -/
theorem rectUnitExteriorModulus_powerMean_eq_iff_of_le_neg_one {p a b : ℝ}
    (hp : p ≤ -1) (ha : 0 < a) (hb : 0 < b) :
    rectUnitExteriorModulus (powerMean p a b) =
      powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) ↔ a = b := by
  constructor
  · intro heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · linarith [rectUnitExteriorModulus_powerMean_lt_of_le_neg_one hp ha hab]
    · rw [powerMean_comm p a b, powerMean_comm p (rectUnitExteriorModulus a) _] at heq
      linarith [rectUnitExteriorModulus_powerMean_lt_of_le_neg_one hp hb hba]
  · rintro rfl; rw [powerMean_self p ha, powerMean_self p (rectUnitExteriorModulus_pos ha)]

/-- Theorem 4.7 (2), second case: for $p \geq 1$ and $a, b > 0$,
$H_p(\mathcal{M}(\Gamma_a), \mathcal{M}(\Gamma_b)) \leq \mathcal{M}(\Gamma_{H_p(a,b)})$. -/
theorem powerMean_le_rectUnitExteriorModulus_powerMean_of_one_le {p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) ≤
      rectUnitExteriorModulus (powerMean p a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (powerMean_lt_rectUnitExteriorModulus_powerMean_of_one_le hp ha hab).le
  · rw [powerMean_self p ha, powerMean_self p (rectUnitExteriorModulus_pos ha)]
  · rw [powerMean_comm p a b, powerMean_comm p (rectUnitExteriorModulus a) _]
    exact (powerMean_lt_rectUnitExteriorModulus_powerMean_of_one_le hp hb hba).le

/-- Theorem 4.7 (2), equality for $p \geq 1$ holds if and only if $a = b$. -/
theorem rectUnitExteriorModulus_powerMean_eq_iff_of_one_le {p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    rectUnitExteriorModulus (powerMean p a b) =
      powerMean p (rectUnitExteriorModulus a) (rectUnitExteriorModulus b) ↔ a = b := by
  constructor
  · intro heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · linarith [powerMean_lt_rectUnitExteriorModulus_powerMean_of_one_le hp ha hab]
    · rw [powerMean_comm p a b, powerMean_comm p (rectUnitExteriorModulus a) _] at heq
      linarith [powerMean_lt_rectUnitExteriorModulus_powerMean_of_one_le hp hb hba]
  · rintro rfl; rw [powerMean_self p ha, powerMean_self p (rectUnitExteriorModulus_pos ha)]

end Papers.arxiv_1111_3812
