module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.QHermite.ContinuousQHermite
public import Papers.arxiv_1112_4830.QHermite.CarlitzSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Mehler--Poisson Kernel and Carlitz Shift Polynomials

Poisson-kernel factors `contQHermitePoissonFactor`, Mehler--Poisson formula
`hasSum_contQHermite_poisson`, Carlitz shift polynomials `carlitzZeta` and `carlitzLambda`, and
the shifted Mehler--Carlitz generating series `hasSum_contQHermite_shift_mul` for
`arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.contQHermitePoissonFactor`,
  `Papers.arxiv_1112_4830.hasSum_contQHermite_poisson`,
  `Papers.arxiv_1112_4830.carlitzZeta`,
  `Papers.arxiv_1112_4830.hasSum_symQPoly_two_shift_mul_carlitzZeta`,
  `Papers.arxiv_1112_4830.carlitzLambda`,
  `Papers.arxiv_1112_4830.hasSum_contQHermite_shift_mul`.

## Source correspondence

Corresponds to Section 1.2 (lines 299--336), Section 2 (Corollary 1, Eq. (2.9), lines 596--606),
and Section 4 (lines 1099--1268) of `main.tex` (`arXiv:1112.4830v3`):

* Corollary 1, Eq. (2.9) (lines 596--606): `contQHermitePoissonFactor`,
  `contQHermitePoissonFactor_cos_eq`, `hasSum_contQHermite_poisson`.
* Eqs. (1.7)--(1.11) trigonometric shift evaluations for Section 4 proofs:
  `carlitzZeta`, `hasSum_symQPoly_two_shift_mul_carlitzZeta`, `carlitzLambda`,
  `hasSum_contQHermite_shift_mul`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

section MehlerPoisson

/-- Continuous $q$-Hermite Poisson-kernel factor at index $k \in \mathbb{N}$:
$(1 + t^2 q^{2 k})^2 - 4 t x y q^k (1 + t^2 q^{2 k}) + 4 t^2 (x^2 + y^2 - 1) q^{2 k}$,
which equals $\prod_{\varepsilon_1, \varepsilon_2 \in \{\pm 1\}}
(1 - e^{i(\varepsilon_1 \theta + \varepsilon_2 \varphi)} t q^k)$ when $x = \cos \theta$ and
$y = \cos \varphi$. -/
def contQHermitePoissonFactor {R : Type*} [CommRing R] (q t x y : R) (k : ℕ) : R :=
  (1 + t ^ 2 * q ^ (2 * k)) ^ 2 - 4 * t * x * y * q ^ k * (1 + t ^ 2 * q ^ (2 * k)) +
    4 * t ^ 2 * (x ^ 2 + y ^ 2 - 1) * q ^ (2 * k)

/-- Trigonometric factorization of the $k$-th Poisson-kernel factor on $[-1, 1]^2$: for
$x = \cos \theta$ and $y = \cos \varphi$, `contQHermitePoissonFactor q t x y k` equals the product
of the four linear factors $(1 - e^{\pm i \theta \pm i \varphi} t q^k)$. -/
theorem contQHermitePoissonFactor_cos_eq (q t θ φ : ℝ) (k : ℕ) :
    ((contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ) =
      (1 - Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) * t * (q : ℂ) ^ k) *
      (1 - Complex.exp (θ * Complex.I) * Complex.exp (-(φ * Complex.I)) * t * (q : ℂ) ^ k) *
      (1 - Complex.exp (-(θ * Complex.I)) * Complex.exp (φ * Complex.I) * t * (q : ℂ) ^ k) *
      (1 - Complex.exp (-(θ * Complex.I)) * Complex.exp (-(φ * Complex.I)) * t * (q : ℂ) ^ k) := by
  let u₁ : ℂ := Complex.exp (θ * Complex.I)
  let v₁ : ℂ := Complex.exp (-(θ * Complex.I))
  let u₂ : ℂ := Complex.exp (φ * Complex.I)
  let v₂ : ℂ := Complex.exp (-(φ * Complex.I))
  have hu₁ : u₁ + v₁ = 2 * (Real.cos θ : ℂ) := by
    dsimp only [u₁, v₁]
    have hneg : -(θ * Complex.I) = -(θ : ℂ) * Complex.I := by ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]; ring
  have hv₁ : u₁ * v₁ = 1 := by
    dsimp only [u₁, v₁]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hu₂ : u₂ + v₂ = 2 * (Real.cos φ : ℂ) := by
    dsimp only [u₂, v₂]
    have hneg : -(φ * Complex.I) = -(φ : ℂ) * Complex.I := by ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]; ring
  have hv₂ : u₂ * v₂ = 1 := by
    dsimp only [u₂, v₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  change ((contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ) =
    (1 - u₁ * u₂ * t * (q : ℂ) ^ k) * (1 - u₁ * v₂ * t * (q : ℂ) ^ k) *
      (1 - v₁ * u₂ * t * (q : ℂ) ^ k) * (1 - v₁ * v₂ * t * (q : ℂ) ^ k)
  let z : ℂ := (t : ℂ) * (q : ℂ) ^ k
  have hrhs :
      (1 - u₁ * u₂ * z) * (1 - u₁ * v₂ * z) * (1 - v₁ * u₂ * z) * (1 - v₁ * v₂ * z) =
        (1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2) *
          (1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2) := by
    have ha : (1 - u₁ * u₂ * z) * (1 - v₁ * u₂ * z) =
        1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2 := by
      calc
        (1 - u₁ * u₂ * z) * (1 - v₁ * u₂ * z)
            = 1 - (u₁ + v₁) * u₂ * z + (u₁ * v₁) * u₂ ^ 2 * z ^ 2 := by ring
        _ = 1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2 := by rw [hu₁, hv₁, one_mul]
    have hb : (1 - u₁ * v₂ * z) * (1 - v₁ * v₂ * z) =
        1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2 := by
      calc
        (1 - u₁ * v₂ * z) * (1 - v₁ * v₂ * z)
            = 1 - (u₁ + v₁) * v₂ * z + (u₁ * v₁) * v₂ ^ 2 * z ^ 2 := by ring
        _ = 1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2 := by rw [hu₁, hv₁, one_mul]
    calc
      (1 - u₁ * u₂ * z) * (1 - u₁ * v₂ * z) * (1 - v₁ * u₂ * z) * (1 - v₁ * v₂ * z)
          = ((1 - u₁ * u₂ * z) * (1 - v₁ * u₂ * z)) *
              ((1 - u₁ * v₂ * z) * (1 - v₁ * v₂ * z)) := by ring
      _ = (1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2) *
            (1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2) := by rw [ha, hb]
  have hsq2 : u₂ ^ 2 + v₂ ^ 2 = 4 * (Real.cos φ : ℂ) ^ 2 - 2 := by
    calc
      u₂ ^ 2 + v₂ ^ 2 = (u₂ + v₂) ^ 2 - 2 * (u₂ * v₂) := by ring
      _ = 4 * (Real.cos φ : ℂ) ^ 2 - 2 := by rw [hu₂, hv₂]; ring
  rw [show (1 - u₁ * u₂ * t * (q : ℂ) ^ k) * (1 - u₁ * v₂ * t * (q : ℂ) ^ k) *
        (1 - v₁ * u₂ * t * (q : ℂ) ^ k) * (1 - v₁ * v₂ * t * (q : ℂ) ^ k) =
      (1 - u₁ * u₂ * z) * (1 - u₁ * v₂ * z) * (1 - v₁ * u₂ * z) * (1 - v₁ * v₂ * z) by
        dsimp only [z]; ring,
    hrhs]
  have hmid :
      (1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2) *
          (1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2) =
        (1 + z ^ 2) ^ 2 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * z * (1 + z ^ 2) +
          4 * ((Real.cos θ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 - 1) * z ^ 2 := by
    calc
      (1 - 2 * (Real.cos θ : ℂ) * u₂ * z + u₂ ^ 2 * z ^ 2) *
          (1 - 2 * (Real.cos θ : ℂ) * v₂ * z + v₂ ^ 2 * z ^ 2)
          = 1 - 2 * (Real.cos θ : ℂ) * (u₂ + v₂) * z +
              (4 * (Real.cos θ : ℂ) ^ 2 * (u₂ * v₂) + (u₂ ^ 2 + v₂ ^ 2)) * z ^ 2 -
              2 * (Real.cos θ : ℂ) * (u₂ * v₂) * (u₂ + v₂) * z ^ 3 +
              (u₂ * v₂) ^ 2 * z ^ 4 := by ring
      _ = 1 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * z +
            (4 * (Real.cos θ : ℂ) ^ 2 + 4 * (Real.cos φ : ℂ) ^ 2 - 2) * z ^ 2 -
            4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * z ^ 3 + z ^ 4 := by
            rw [hu₂, hv₂, hsq2]; ring
      _ = (1 + z ^ 2) ^ 2 - 4 * (Real.cos θ : ℂ) * (Real.cos φ : ℂ) * z * (1 + z ^ 2) +
            4 * ((Real.cos θ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 - 1) * z ^ 2 := by ring
  rw [hmid]
  unfold contQHermitePoissonFactor
  push_cast
  dsimp only [z]
  rw [pow_mul (q : ℂ) 2 k]
  ring

private lemma hasProd_qPochhammerInf_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (TauCeti.qPochhammerInf a q) := by
  have hm := TauCeti.multipliable_one_sub_pow_mul hq a
  have h1 : HasProd (fun n : ℕ ↦ 1 - q ^ (n + 1) * a) (∏' n : ℕ, (1 - q ^ (n + 1) * a)) :=
    hm.hasProd
  have h2 : HasProd (fun n : ℕ ↦ 1 - a * q ^ (n + 1)) (∏' n : ℕ, (1 - q ^ (n + 1) * a)) :=
    h1.congr_fun fun n ↦ by rw [mul_comm]
  have hzero : HasProd (fun k : ℕ ↦ 1 - a * q ^ k)
      ((1 - a * q ^ 0) * ∏' n : ℕ, (1 - q ^ (n + 1) * a)) :=
    h2.zero_mul (f := fun k : ℕ ↦ 1 - a * q ^ k)
  rw [pow_zero, mul_one] at hzero
  rw [TauCeti.qPochhammerInf_def]
  exact hzero

/-- Mehler--Poisson generating series (`HasSum` form) for continuous $q$-Hermite polynomials on
$[-1, 1]^2$: for real $|q| < 1$, $|t| < 1$, $|x| \le 1$, and $|y| \le 1$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} h_k(x \mid q) h_k(y \mid q) =
\frac{(t^2; q)_\infty}{\prod_{k = 0}^\infty \mathrm{contQHermitePoissonFactor}(q, t, x, y, k)}$. -/
theorem hasSum_contQHermite_poisson {q t x y : ℝ} (hq : |q| < 1) (ht : |t| < 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    HasSum
      (fun k : ℕ ↦ t ^ k / TauCeti.qPochhammer q q k * contQHermite q x k * contQHermite q y k)
      (TauCeti.qPochhammerInf (t ^ 2) q /
        ∏' k : ℕ, contQHermitePoissonFactor q t x y k) := by
  let θ : ℝ := Real.arccos x
  let φ : ℝ := Real.arccos y
  have hcos_x : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hcos_y : Real.cos φ = y := Real.cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2
  let u₁ : ℂ := Complex.exp (θ * Complex.I)
  let v₁ : ℂ := Complex.exp (-(θ * Complex.I))
  let u₂ : ℂ := Complex.exp (φ * Complex.I)
  let v₂ : ℂ := Complex.exp (-(φ * Complex.I))
  have hnorm_u₁ : ‖u₁‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnorm_v₁ : ‖v₁‖ = 1 := by
    dsimp only [v₁]
    have hneg : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hnorm_u₂ : ‖u₂‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hnorm_v₂ : ‖v₂‖ = 1 := by
    dsimp only [v₂]
    have hneg : -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]; exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have htc : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  have h11 : ‖u₁ * u₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_u₁, hnorm_u₂] using htc
  have h12 : ‖u₁ * v₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_u₁, hnorm_v₂] using htc
  have h21 : ‖v₁ * u₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_v₁, hnorm_u₂] using htc
  have h22 : ‖v₁ * v₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_v₁, hnorm_v₂] using htc
  have hprod_unit : u₁ * v₁ * u₂ * v₂ * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
    have hv₁ : u₁ * v₁ = 1 := by
      dsimp only [u₁, v₁]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hv₂ : u₂ * v₂ = 1 := by
      dsimp only [u₂, v₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      u₁ * v₁ * u₂ * v₂ * (t : ℂ) ^ 2 = (u₁ * v₁) * (u₂ * v₂) * (t : ℂ) ^ 2 := by ring
      _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hv₁, hv₂]; push_cast; ring
  have hhasSum_c := hasSum_symQPoly_two_mul hqc h11 h12 h21 h22
  rw [hprod_unit] at hhasSum_c
  have hp1 := hasProd_qPochhammerInf_of_norm_lt_one (a := u₁ * u₂ * (t : ℂ)) hqc
  have hp2 := hasProd_qPochhammerInf_of_norm_lt_one (a := u₁ * v₂ * (t : ℂ)) hqc
  have hp3 := hasProd_qPochhammerInf_of_norm_lt_one (a := v₁ * u₂ * (t : ℂ)) hqc
  have hp4 := hasProd_qPochhammerInf_of_norm_lt_one (a := v₁ * v₂ * (t : ℂ)) hqc
  have hp_all := ((hp1.mul hp2).mul hp3).mul hp4
  have hp_c :
      HasProd (fun k : ℕ ↦ ((contQHermitePoissonFactor q t x y k : ℝ) : ℂ))
        (TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ)) :=
    hp_all.congr_fun fun k ↦ by
      rw [← hcos_x, ← hcos_y, contQHermitePoissonFactor_cos_eq]
  have hp_real :
      HasProd (fun k : ℕ ↦ contQHermitePoissonFactor q t x y k)
        (Complex.re
          (TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ))) := by
    unfold HasProd at hp_c ⊢
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hp_c
    refine hre.congr fun s ↦ ?_
    simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hden_eq :
      ((∏' k : ℕ, contQHermitePoissonFactor q t x y k : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ) := by
    have hp_ofReal :
        HasProd (fun k : ℕ ↦ ((contQHermitePoissonFactor q t x y k : ℝ) : ℂ))
          ((∏' k : ℕ, contQHermitePoissonFactor q t x y k : ℝ) : ℂ) := by
      unfold HasProd
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hp_real.multipliable.hasProd
      refine hc.congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod]
    exact hp_ofReal.unique hp_c
  have hnum_eq :
      TauCeti.qPochhammerInf ((t ^ 2 : ℝ) : ℂ) (q : ℂ) =
        ((TauCeti.qPochhammerInf (t ^ 2) q : ℝ) : ℂ) := by
    have hpr := hasProd_qPochhammerInf_of_norm_lt_one (a := t ^ 2)
      (by rwa [Real.norm_eq_abs] : ‖q‖ < 1)
    have hpc := hasProd_qPochhammerInf_of_norm_lt_one (a := ((t ^ 2 : ℝ) : ℂ)) hqc
    have hpr_c : HasProd (fun k : ℕ ↦ (1 - ((t ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ k))
        ((TauCeti.qPochhammerInf (t ^ 2) q : ℝ) : ℂ) := by
      unfold HasProd
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hpr
      refine hc.congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
    exact hpc.unique hpr_c
  have hreal_c :
      HasSum
        (fun k : ℕ ↦
          ((t ^ k / TauCeti.qPochhammer q q k * contQHermite q x k * contQHermite q y k : ℝ) : ℂ))
        (((TauCeti.qPochhammerInf (t ^ 2) q /
            ∏' k : ℕ, contQHermitePoissonFactor q t x y k : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, ← hnum_eq, hden_eq]
    refine hhasSum_c.congr_fun fun k ↦ ?_
    dsimp only [u₁, v₁, u₂, v₂]
    rw [symQPoly_two_exp_I_eq_contQHermite, symQPoly_two_exp_I_eq_contQHermite, hcos_x, hcos_y]
    have hpoch_map : ((TauCeti.qPochhammer q q k : ℝ) : ℂ) =
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) k :=
      TauCeti.map_qPochhammer Complex.ofRealHom q q k
    push_cast
    rw [hpoch_map]
  have hre_sum := hreal_c.map (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
    Complex.continuous_re
  have hre_rhs :
      (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
          (((TauCeti.qPochhammerInf (t ^ 2) q /
              ∏' k : ℕ, contQHermitePoissonFactor q t x y k : ℝ) : ℂ)) =
        TauCeti.qPochhammerInf (t ^ 2) q / ∏' k : ℕ, contQHermitePoissonFactor q t x y k :=
    Complex.ofReal_re _
  rw [hre_rhs] at hre_sum
  exact hre_sum.congr_fun fun k ↦ Complex.ofReal_re _

/-- Homogeneous division-free Carlitz shift polynomial $\zeta_{n, m}(a, b, c, d \mid t, q)$ over a
commutative ring `R`, defined as
$\sum_{r = 0}^n \sum_{s = 0}^m \binom{n}{r}_q \binom{m}{s}_q (b c t; q)_r (a d t; q)_s
(b d t; q)_{r + s} (a b c d t^2 q^{r + s}; q)_{n + m - (r + s)} a^r b^{n - r} c^s d^{m - s}$. -/
def carlitzZeta {R : Type*} [CommRing R] (q t a b c d : R) (n m : ℕ) : R :=
  ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
    QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
      TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
      TauCeti.qPochhammer (b * d * t) q (r + s) *
      TauCeti.qPochhammer (a * b * c * d * t ^ 2 * q ^ (r + s)) q (n + m - (r + s)) *
      a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)

/-- Explicit unfolding of `carlitzZeta`. -/
theorem carlitzZeta_def {R : Type*} [CommRing R] (q t a b c d : R) (n m : ℕ) :
    carlitzZeta q t a b c d n m =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
        QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
          TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
          TauCeti.qPochhammer (b * d * t) q (r + s) *
          TauCeti.qPochhammer (a * b * c * d * t ^ 2 * q ^ (r + s)) q (n + m - (r + s)) *
          a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s) :=
  rfl

/-- Base evaluation `carlitzZeta q t a b c d 0 0 = 1`. -/
@[simp, grind =]
theorem carlitzZeta_zero_zero {R : Type*} [CommRing R] (q t a b c d : R) :
    carlitzZeta q t a b c d 0 0 = 1 := by
  simp [carlitzZeta_def]

/-- Exact rational generating-series identity for shifted bivariate symmetric $q$-polynomials in
terms of `carlitzZeta`: clearing the finite denominator $(a b c d t^2; q)_{n + m}$ turns the
double-Carlitz numerator into the polynomial `carlitzZeta q t a b c d n m`. -/
theorem hasSum_symQPoly_two_shift_mul_carlitzZeta {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t a b c d : 𝕜} (hq : ‖q‖ < 1) (hac : ‖a * c * t‖ < 1) (had : ‖a * d * t‖ < 1)
    (hbc : ‖b * c * t‖ < 1) (hbd : ‖b * d * t‖ < 1) (n m : ℕ) :
    HasSum
      (fun k : ℕ ↦
        t ^ k / TauCeti.qPochhammer q q k *
          symQPoly q ![a, b] (n + k) * symQPoly q ![c, d] (m + k))
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2 * q ^ (n + m)) q *
        carlitzZeta q t a b c d n m /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) := by
  have habcd : ‖a * b * c * d * t ^ 2‖ < 1 := by
    rw [show a * b * c * d * t ^ 2 = (a * c * t) * (b * d * t) by ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hac.le).trans_lt hbd
  have habcd_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq habcd
  have hfac_nm := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * b * c * d * t ^ 2) (n + m)
  have hpoch_nm_ne : TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (n + m) ≠ 0 :=
    left_ne_zero_of_mul (hfac_nm ▸ habcd_inf)
  have hrem :
      TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (n + m) *
          (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
            QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
              (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
                TauCeti.qPochhammer (b * d * t) q (r + s) /
                TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
              a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
            TauCeti.qPochhammer (b * d * t) q (r + s) *
            TauCeti.qPochhammer (a * b * c * d * t ^ 2 * q ^ (r + s)) q (n + m - (r + s)) *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r + s ≤ n + m := by
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
    have hsplit : n + m = (r + s) + (n + m - (r + s)) := (Nat.add_sub_of_le hrs).symm
    have hpoch_split :
        TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (n + m) =
          TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s) *
            TauCeti.qPochhammer (a * b * c * d * t ^ 2 * q ^ (r + s)) q (n + m - (r + s)) := by
      conv_lhs => rw [hsplit]
      exact TauCeti.qPochhammer_add (a * b * c * d * t ^ 2) q (r + s) (n + m - (r + s))
    have hrs_ne : TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s) ≠ 0 :=
      left_ne_zero_of_mul (hpoch_split ▸ hpoch_nm_ne)
    rw [hpoch_split]
    let X := TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)
    let Y := TauCeti.qPochhammer (a * b * c * d * t ^ 2 * q ^ (r + s)) q (n + m - (r + s))
    let A := QAnalogue.qBinom q n r * QAnalogue.qBinom q m s
    let B := TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
      TauCeti.qPochhammer (b * d * t) q (r + s)
    let C := a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)
    change (X * Y) * (A * (B / X) * a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)) =
      A * TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
        TauCeti.qPochhammer (b * d * t) q (r + s) * Y * a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s)
    calc
      (X * Y) * (A * (B / X) * a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s))
          = ((B / X) * X) * Y * A * C := by dsimp only [C]; ring
      _ = B * Y * A * C := by rw [div_mul_cancel₀ B hrs_ne]
      _ = A * TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
            TauCeti.qPochhammer (b * d * t) q (r + s) * Y * a ^ r * b ^ (n - r) * c ^ s *
            d ^ (m - s) := by
          dsimp only [B, C]; ring
  have hrhs :
      (TauCeti.qPochhammerInf (a * b * c * d * t ^ 2) q /
          (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
            TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q)) *
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (m + 1),
          QAnalogue.qBinom q n r * QAnalogue.qBinom q m s *
            (TauCeti.qPochhammer (b * c * t) q r * TauCeti.qPochhammer (a * d * t) q s *
              TauCeti.qPochhammer (b * d * t) q (r + s) /
              TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (r + s)) *
            a ^ r * b ^ (n - r) * c ^ s * d ^ (m - s) =
      TauCeti.qPochhammerInf (a * b * c * d * t ^ 2 * q ^ (n + m)) q *
        carlitzZeta q t a b c d n m /
        (TauCeti.qPochhammerInf (a * c * t) q * TauCeti.qPochhammerInf (a * d * t) q *
          TauCeti.qPochhammerInf (b * c * t) q * TauCeti.qPochhammerInf (b * d * t) q) := by
    rw [carlitzZeta_def, hfac_nm,
      mul_comm (TauCeti.qPochhammer (a * b * c * d * t ^ 2) q (n + m)),
      div_mul_eq_mul_div, mul_assoc, hrem]
  exact (congrArg (HasSum _) hrhs).mp (hasSum_symQPoly_two_shift_mul hq hac had hbc hbd n m)

/-- Shifted continuous $q$-Hermite Carlitz polynomial $\lambda_{n, m}(\theta, \varphi \mid t, q)$,
defined as the real part of `carlitzZeta` specialized to the unit-circle variables
$(e^{i\theta}, e^{-i\theta})$ and $(e^{i\varphi}, e^{-i\varphi})$. -/
noncomputable def carlitzLambda (q t θ φ : ℝ) (n m : ℕ) : ℝ :=
  Complex.re
    (carlitzZeta (q : ℂ) (t : ℂ)
      (Complex.exp (θ * Complex.I)) (Complex.exp (-(θ * Complex.I)))
      (Complex.exp (φ * Complex.I)) (Complex.exp (-(φ * Complex.I))) n m)

/-- Base evaluation `carlitzLambda q t θ φ 0 0 = 1`. -/
@[simp, grind =]
theorem carlitzLambda_zero_zero (q t θ φ : ℝ) : carlitzLambda q t θ φ 0 0 = 1 := by
  simp [carlitzLambda]

/-- Shifted Mehler--Carlitz generating series (`HasSum` form) for continuous $q$-Hermite
polynomials: for real $|q| < 1$, $|t| < 1$, and all $\theta, \varphi \in \mathbb{R}$,
$\sum_{k = 0}^\infty \frac{t^k}{(q; q)_k} h_{n + k}(\cos\theta \mid q)
h_{m + k}(\cos\varphi \mid q) =
\frac{(t^2 q^{n + m}; q)_\infty \, \lambda_{n, m}(\theta, \varphi \mid t, q)}{\prod_{k = 0}^\infty
\mathrm{contQHermitePoissonFactor}(q, t, \cos\theta, \cos\varphi, k)}$. -/
theorem hasSum_contQHermite_shift_mul (θ φ : ℝ) {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1)
    (n m : ℕ) :
    HasSum
      (fun k : ℕ ↦
        t ^ k / TauCeti.qPochhammer q q k *
          contQHermite q (Real.cos θ) (n + k) * contQHermite q (Real.cos φ) (m + k))
      (TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q * carlitzLambda q t θ φ n m /
        ∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k) := by
  let u₁ : ℂ := Complex.exp (θ * Complex.I)
  let v₁ : ℂ := Complex.exp (-(θ * Complex.I))
  let u₂ : ℂ := Complex.exp (φ * Complex.I)
  let v₂ : ℂ := Complex.exp (-(φ * Complex.I))
  have hnorm_u₁ : ‖u₁‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnorm_v₁ : ‖v₁‖ = 1 := by
    dsimp only [v₁]
    have hneg : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hnorm_u₂ : ‖u₂‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hnorm_v₂ : ‖v₂‖ = 1 := by
    dsimp only [v₂]
    have hneg : -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]; exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have htc : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  have h11 : ‖u₁ * u₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_u₁, hnorm_u₂] using htc
  have h12 : ‖u₁ * v₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_u₁, hnorm_v₂] using htc
  have h21 : ‖v₁ * u₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_v₁, hnorm_u₂] using htc
  have h22 : ‖v₁ * v₂ * (t : ℂ)‖ < 1 := by simpa [hnorm_v₁, hnorm_v₂] using htc
  have hprod_unit : u₁ * v₁ * u₂ * v₂ * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
    have hv₁ : u₁ * v₁ = 1 := by
      dsimp only [u₁, v₁]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hv₂ : u₂ * v₂ = 1 := by
      dsimp only [u₂, v₂]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      u₁ * v₁ * u₂ * v₂ * (t : ℂ) ^ 2 = (u₁ * v₁) * (u₂ * v₂) * (t : ℂ) ^ 2 := by ring
      _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hv₁, hv₂]; push_cast; ring
  have hhasSum_c := hasSum_symQPoly_two_shift_mul_carlitzZeta hqc h11 h12 h21 h22 n m
  rw [hprod_unit] at hhasSum_c
  have hp1 := hasProd_qPochhammerInf_of_norm_lt_one (a := u₁ * u₂ * (t : ℂ)) hqc
  have hp2 := hasProd_qPochhammerInf_of_norm_lt_one (a := u₁ * v₂ * (t : ℂ)) hqc
  have hp3 := hasProd_qPochhammerInf_of_norm_lt_one (a := v₁ * u₂ * (t : ℂ)) hqc
  have hp4 := hasProd_qPochhammerInf_of_norm_lt_one (a := v₁ * v₂ * (t : ℂ)) hqc
  have hp_all := ((hp1.mul hp2).mul hp3).mul hp4
  have hp_c :
      HasProd (fun k : ℕ ↦ ((contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ))
        (TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ)) :=
    hp_all.congr_fun fun k ↦ by
      rw [contQHermitePoissonFactor_cos_eq]
  have hp_real :
      HasProd (fun k : ℕ ↦ contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k)
        (Complex.re
          (TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
            TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ))) := by
    unfold HasProd at hp_c ⊢
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hp_c
    refine hre.congr fun s ↦ ?_
    simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hden_eq :
      ((∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ) =
        TauCeti.qPochhammerInf (u₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (u₁ * v₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * u₂ * (t : ℂ)) (q : ℂ) *
          TauCeti.qPochhammerInf (v₁ * v₂ * (t : ℂ)) (q : ℂ) := by
    have hp_ofReal :
        HasProd (fun k : ℕ ↦ ((contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ))
          ((∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ) := by
      unfold HasProd
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hp_real.multipliable.hasProd).congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod]
    exact hp_ofReal.unique hp_c
  have hnum_eq :
      TauCeti.qPochhammerInf (((t ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ (n + m)) (q : ℂ) =
        ((TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q : ℝ) : ℂ) := by
    have hpr := hasProd_qPochhammerInf_of_norm_lt_one (a := t ^ 2 * q ^ (n + m))
      (by rwa [Real.norm_eq_abs] : ‖q‖ < 1)
    have harg : (((t ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ (n + m)) = ((t ^ 2 * q ^ (n + m) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg]
    have hpc := hasProd_qPochhammerInf_of_norm_lt_one (a := ((t ^ 2 * q ^ (n + m) : ℝ) : ℂ)) hqc
    have hpr_c :
        HasProd (fun k : ℕ ↦ (1 - ((t ^ 2 * q ^ (n + m) : ℝ) : ℂ) * (q : ℂ) ^ k))
          ((TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q : ℝ) : ℂ) := by
      unfold HasProd
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hpr).congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
    exact hpc.unique hpr_c
  rw [← hden_eq, hnum_eq] at hhasSum_c
  have hreal_c :
      HasSum
        (fun k : ℕ ↦
          ((t ^ k / TauCeti.qPochhammer q q k *
            contQHermite q (Real.cos θ) (n + k) *
            contQHermite q (Real.cos φ) (m + k) : ℝ) : ℂ))
        (((TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q : ℝ) : ℂ) *
          carlitzZeta (q : ℂ) (t : ℂ) u₁ v₁ u₂ v₂ n m /
          ((∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ)) := by
    refine hhasSum_c.congr_fun fun k ↦ ?_
    dsimp only [u₁, v₁, u₂, v₂]
    rw [symQPoly_two_exp_I_eq_contQHermite, symQPoly_two_exp_I_eq_contQHermite]
    have hpoch_map : ((TauCeti.qPochhammer q q k : ℝ) : ℂ) =
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) k :=
      TauCeti.map_qPochhammer Complex.ofRealHom q q k
    push_cast
    rw [hpoch_map]
  have hre_sum := hreal_c.map (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
    Complex.continuous_re
  have hre_rhs :
      (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
          (((TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q : ℝ) : ℂ) *
            carlitzZeta (q : ℂ) (t : ℂ) u₁ v₁ u₂ v₂ n m /
            ((∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k : ℝ) : ℂ)) =
        TauCeti.qPochhammerInf (t ^ 2 * q ^ (n + m)) q * carlitzLambda q t θ φ n m /
          ∏' k : ℕ, contQHermitePoissonFactor q t (Real.cos θ) (Real.cos φ) k := by
    change Complex.re _ = _
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_right_comm, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    dsimp only [carlitzLambda, u₁, v₁, u₂, v₂]
    ring
  rw [hre_rhs] at hre_sum
  exact hre_sum.congr_fun fun k ↦ Complex.ofReal_re _



end MehlerPoisson

end Papers.arxiv_1112_4830
