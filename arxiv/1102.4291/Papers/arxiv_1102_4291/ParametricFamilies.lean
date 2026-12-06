module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, Andrej Dujella,
   and Juan C. Peral, "On the high rank π/3 and 2π/3-congruent number elliptic curves",
   arXiv:1102.4291v2 (2014-12-15), https://arxiv.org/abs/1102.4291. Original paper copyright (c)
   2011–2014 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_1102_4291.TwoDescentBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction

/-!
# Parametric Twist Families of Ranks 1–3 for $\pi/3$- and $2\pi/3$-Congruent Number Curves

This module formalizes Sections 3.1 and 3.2 of Ali S. Janfada, Sajad Salami, Andrej Dujella, and
Juan C. Peral, *On the high rank $\pi/3$ and $2\pi/3$-congruent number elliptic curves*
(`arXiv:1102.4291v2`), completely under standard Lean axioms:

1. **Section 3.1 (Twists)**: `curve r s n` is the quadratic twist by $n$ of `curve r s 1`, and
   $E_{\pi/3} : y^2 = x^3 + 2x^2 - 3x$ and $E_{2\pi/3} : y^2 = x^3 - 2x^2 - 3x$ are quadratic
   twists of each other by $-1$.
2. **Section 3.2.1 (Rank $\ge 1$ family)**: the $3$-parameter twist family $E_1(b, u, w)$ over
   $\mathbb{Q}(b, u, w)$, its specialization at $(1, 1, 2)$ to $E_{10, 2\pi/3}$ (rank $\ge 1$),
   and an unconditional proof of generic rank $\ge 1$ over $\mathbb{Q}(b, u, w)$.
3. **Section 3.2.2 (Rank $\ge 2$ family)**: the $1$-parameter twist family $E_2(u)$ over
   $\mathbb{Q}(u)$, its specialization at $u = 3$ to $E_{14, 2\pi/3}$ (rank $\ge 2$), its
   specialization at $u = 4127/10004$ to the rank-$7$ parameter $n = 12748697412909916241$, and
   an unconditional proof of generic rank $\ge 2$ over $\mathbb{Q}(u)$.
4. **Section 3.2.3 (Rank $\ge 3$ family)**: the $1$-parameter twist family $E_3(w)$ over
   $\mathbb{Q}(w)$, its specialization at $w = 10$ to $E_{221, 2\pi/3}$ with the exact three
   independent points $P_1, P_2, P_3$, an unconditional proof of generic rank $\ge 3$ over
   $\mathbb{Q}(w)$ via specialization at $(w - 10)$, and sign changes yielding both $2\pi/3$ and
   $\pi/3$ twists for infinitely many $w \in \mathbb{Q}$.

Section 3.3 (the quartic Eq. (3.1), birational curve $E_Q$, and rank-$\ge 4$ subfamily) is
formalized in `Papers.arxiv_1102_4291.QuarticSubfamily`.

## Main declarations

* `Papers.arxiv_1102_4291.curve_eq_quadraticTwistOf`,
  `curve_piDivThree_eq_quadraticTwist_twoPiDivThree`,
  `curve_twoPiDivThree_eq_quadraticTwist_piDivThree`, `twistCurve`: Section 3.1 twist relations.
* `Papers.arxiv_1102_4291.family1Curve`, `family1_generic_rank_ge_one`: Section 3.2.1 rank $\ge 1$
  family over $\mathbb{Q}(b, u, w)$.
* `Papers.arxiv_1102_4291.family2Curve`, `family2_generic_rank_ge_two`,
  `family2Param_at_rank7`: Section 3.2.2 rank $\ge 2$ family over $\mathbb{Q}(u)$.
* `Papers.arxiv_1102_4291.family3Curve`, `rank_bound_family3_at_10`,
  `family3_generic_rank_ge_three`, `family3Param_pos_of_gt_five`,
  `family3Param_neg_of_Ioo`: Section 3.2.3 rank $\ge 3$ family over $\mathbb{Q}(w)$.

## Source correspondence

* `main.tex` (`arXiv:1102.4291v2`), Sections 3.1–3.2 (lines 299–383)
  and Section 4.3 (line 688, $u = 4127/10004$).
-/

public section

open WeierstrassCurve Polynomial IsDedekindDomain IsLocalRing

namespace Papers.arxiv_1102_4291

private local instance instFactPrime2PF : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private local instance instFactPrime3PF : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private local instance instFactPrime7PF : Fact (Nat.Prime 7) := ⟨by norm_num⟩
private local instance instFactPrime13PF : Fact (Nat.Prime 13) := ⟨by norm_num⟩
private local instance instFactPrime17PF : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### Section 3.1: Quadratic twists of $E_{1,\theta}$, $E_{\pi/3}$, and $E_{2\pi/3}$ -/

section Twists

/-- For every rational cosine parameter $(r, s)$ and integer $n$, `curve r s n` is the quadratic
twist of `curve r s 1` by $n$ (`quadraticTwistOf 0 (-n / 4)` with discriminant $D = n$). -/
theorem curve_eq_quadraticTwistOf (r : ℕ) (s : ℤ) (n : ℕ) :
    (curve r s 1).quadraticTwistOf 0 (-(n : ℚ) / 4) = curve r s n := by
  ext <;> simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] <;>
    push_cast <;> ring

/-- $E_{2\pi/3} : y^2 = x^3 - 2x^2 - 3x$ is the quadratic twist of
$E_{\pi/3} : y^2 = x^3 + 2x^2 - 3x$ by $-1$ (`D = -1`). -/
theorem curve_twoPiDivThree_eq_quadraticTwist_piDivThree :
    (curve 2 1 1).quadraticTwistOf 0 (1 / 4 : ℚ) = curve 2 (-1) 1 := by
  ext <;> simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] <;>
    norm_num

/-- $E_{\pi/3} : y^2 = x^3 + 2x^2 - 3x$ is the quadratic twist of
$E_{2\pi/3} : y^2 = x^3 - 2x^2 - 3x$ by $-1$ (`D = -1`). -/
theorem curve_piDivThree_eq_quadraticTwist_twoPiDivThree :
    (curve 2 (-1) 1).quadraticTwistOf 0 (1 / 4 : ℚ) = curve 2 1 1 := by
  ext <;> simp only [a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] <;>
    norm_num

/-- General twist model $y^2 = x^3 - 2 d x^2 - 3 d^2 x$ of $E_{2\pi/3}$ by parameter $d$ over
any commutative ring $K$. -/
@[expose]
def twistCurve {K : Type*} [CommRing K] (d : K) : WeierstrassCurve K :=
  ⟨0, -2 * d, 0, -3 * d ^ 2, 0⟩

/-- Unfolded formula for `twistCurve`. -/
theorem twistCurve_def {K : Type*} [CommRing K] (d : K) :
    twistCurve d = ⟨0, -2 * d, 0, -3 * d ^ 2, 0⟩ := rfl

/-- Discriminant of `twistCurve d` is $256 \cdot 9 d^6 = 2304 d^6$. -/
theorem Δ_twistCurve {K : Type*} [CommRing K] (d : K) :
    (twistCurve d).Δ = 2304 * d ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistCurve]
  ring

/-- Affine equation equivalence for `twistCurve d`. -/
theorem equation_twistCurve_iff {K : Type*} [CommRing K] (d x y : K) :
    (twistCurve d).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 2 * d * x ^ 2 - 3 * d ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twistCurve]
  constructor <;> intro h <;> linear_combination h

/-- Over $\mathbb{Q}$, `twistCurve (n : ℚ)` coincides with $E_{n, 2\pi/3}$. -/
theorem twistCurve_natCast_eq_twoPiDivThree (n : ℕ) :
    twistCurve (n : ℚ) = curve 2 (-1) n := by
  ext <;> simp only [twistCurve, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] <;>
    push_cast <;> ring

/-- Over $\mathbb{Q}$, `twistCurve (-(n : ℚ))` coincides with $E_{n, \pi/3}$. -/
theorem twistCurve_neg_natCast_eq_piDivThree (n : ℕ) :
    twistCurve (-(n : ℚ)) = curve 2 1 n := by
  ext <;> simp only [twistCurve, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] <;>
    push_cast <;> ring

/-- Over a field $K$ of characteristic $0$, `twistCurve d` is elliptic whenever $d \neq 0$. -/
theorem isElliptic_twistCurve {K : Type*} [Field K] [CharZero K] {d : K} (hd : d ≠ 0) :
    (twistCurve d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_twistCurve]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hd)

/-- Scaling change of variables `C = ⟨c⁻¹, 0, 0, 0⟩` carries `twistCurve d` to
`twistCurve (d * c ^ 2)`. -/
theorem variableChange_smul_twistCurve {K : Type*} [Field K] {d c : K} (hc : c ≠ 0) :
    VariableChange.mk (Units.mk0 c⁻¹ (inv_ne_zero hc)) 0 0 0 • twistCurve d =
      twistCurve (d * c ^ 2) := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, twistCurve, Units.val_inv_eq_inv_val,
    Units.val_mk0, inv_inv] <;> ring

/-- Group isomorphism `(twistCurve (d * c ^ 2)).Point ≃+ (twistCurve d).Point` sending
$(x, y) \mapsto (x / c^2, y / c^3)$. -/
noncomputable def twistCurveScaleEquiv {K : Type*} [Field K] [DecidableEq K] {d c : K}
    (hc : c ≠ 0) :
    (twistCurve (d * c ^ 2)).toAffine.Point ≃+ (twistCurve d).toAffine.Point :=
  (AddEquiv.cast (M := fun W : WeierstrassCurve K ↦ W.toAffine.Point)
      (variableChange_smul_twistCurve hc).symm).trans
    (WeierstrassCurve.Affine.Point.addEquivVariableChange (twistCurve d)
      (VariableChange.mk (Units.mk0 c⁻¹ (inv_ne_zero hc)) 0 0 0))

/-- Action of `twistCurveScaleEquiv` on an affine point `.some x y h`. -/
theorem twistCurveScaleEquiv_some {K : Type*} [Field K] [DecidableEq K] {d c : K} (hc : c ≠ 0)
    {x y : K} (h : (twistCurve (d * c ^ 2)).toAffine.Nonsingular x y)
    (h' : (twistCurve d).toAffine.Nonsingular (x / c ^ 2) (y / c ^ 3)) :
    twistCurveScaleEquiv hc (.some x y h) = .some (x / c ^ 2) (y / c ^ 3) h' := by
  rw [twistCurveScaleEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    WeierstrassCurve.Affine.Point.cast_some (variableChange_smul_twistCurve hc).symm h,
    WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
    WeierstrassCurve.Affine.Point.equivVariableChange_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_mk0]
  constructor <;> field_simp [hc] <;> ring

end Twists

/-! ### Generic specialization homomorphism over rational function fields `RatFunc F₀` -/

section GenericSpecialization

variable {F₀ : Type*} [Field F₀]

private noncomputable def evalPrimeSpectrum (w₀ : F₀) : HeightOneSpectrum F₀[X] where
  asIdeal := Ideal.span {X - C w₀}
  isPrime := (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero w₀)).mpr
    (Polynomial.irreducible_X_sub_C w₀).prime
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (Polynomial.X_sub_C_ne_zero w₀)

private lemma mem_evalPrimeSpectrum_iff (w₀ : F₀) (p : F₀[X]) :
    p ∈ (evalPrimeSpectrum w₀).asIdeal ↔ p.eval w₀ = 0 := by
  change p ∈ Ideal.span {X - C w₀} ↔ p.eval w₀ = 0
  rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private noncomputable local instance evalAlgebra (w₀ : F₀) :
    Algebra F₀[X] ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring :=
  RingHom.toAlgebra
    { toFun := fun p ↦ ⟨algebraMap F₀[X] (RatFunc F₀) p,
        (((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).mem_valuationSubring_iff _).mpr
          ((evalPrimeSpectrum w₀).valuation_le_one p)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

private local instance evalScalarTower (w₀ : F₀) :
    IsScalarTower F₀[X]
      ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring (RatFunc F₀) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private noncomputable def evalResidueEquiv (w₀ : F₀) :
    ResidueField ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring ≃+* F₀ := by
  let v := evalPrimeSpectrum w₀
  let O := (v.valuation (RatFunc F₀)).valuationSubring
  have : IsLocalization.AtPrime O v.asIdeal := v.isLocalization_valuationSubring
  let e1 : F₀[X] ⧸ v.asIdeal ≃+* ResidueField O :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal O).toRingEquiv
  let ev : F₀[X] →+* F₀ := Polynomial.evalRingHom w₀
  have hker : RingHom.ker ev = v.asIdeal := by
    ext p; exact (mem_evalPrimeSpectrum_iff w₀ p).symm
  have hsurj : Function.Surjective ev := fun a ↦ ⟨C a, Polynomial.eval_C⟩
  let e2 : F₀[X] ⧸ v.asIdeal ≃+* F₀ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact e1.symm.trans e2

private noncomputable local instance evalResidueAlgebra (w₀ : F₀) :
    Algebra (ResidueField ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring) F₀ :=
  (evalResidueEquiv w₀).toRingHom.toAlgebra

private lemma evalResidueEquiv_residue_algebraMap (w₀ : F₀) (p : F₀[X]) :
    evalResidueEquiv w₀
      (residue ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring
        (algebraMap F₀[X] ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring p)) =
      p.eval w₀ := by
  let v := evalPrimeSpectrum w₀
  let O := (v.valuation (RatFunc F₀)).valuationSubring
  have : IsLocalization.AtPrime O v.asIdeal := v.isLocalization_valuationSubring
  let e1 : F₀[X] ⧸ v.asIdeal ≃+* ResidueField O :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal O).toRingEquiv
  have h1 : e1 (Ideal.Quotient.mk v.asIdeal p) = residue O (algebraMap F₀[X] O p) := by
    change IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal O
      (Ideal.Quotient.mk v.asIdeal p) = residue O (algebraMap F₀[X] O p)
    rw [IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]
    rfl
  unfold evalResidueEquiv
  simp only [RingEquiv.trans_apply]
  change (Ideal.quotEquivOfEq _).trans (RingHom.quotientKerEquivOfSurjective
    (fun a ↦ ⟨C a, Polynomial.eval_C⟩)) (e1.symm (residue O (algebraMap F₀[X] O p))) = p.eval w₀
  rw [← h1, RingEquiv.symm_apply_apply]
  rfl

private lemma map_integralModel_eq_eval (E : WeierstrassCurve F₀[X]) (w₀ : F₀) :
    ((integralModel ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring
      (E.baseChange (RatFunc F₀))).map
        (residue ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring)).baseChange F₀ =
    E.map (Polynomial.evalRingHom w₀) := by
  change (((integralModel ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring
    (E.baseChange (RatFunc F₀))).map
      (residue ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring)).map
    (evalResidueEquiv w₀).toRingHom) = E.map (Polynomial.evalRingHom w₀)
  rw [integralModel_baseChange_eq_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext1
  · ext a
    simpa [Polynomial.evalRingHom] using evalResidueEquiv_residue_algebraMap w₀ (C a)
  · exact evalResidueEquiv_residue_algebraMap w₀ X

/-- Specialization group homomorphism `(E.baseChange (RatFunc F₀)).Point →+ (E.map (eval w₀)).Point`
at any point `w₀ : F₀` of good reduction (`E.Δ.eval w₀ ≠ 0`), constructed via
`WeierstrassCurve.Affine.Point.reductionHom` at the height-one prime `(X - C w₀)`. -/
noncomputable def ratFuncSpecializeHom [DecidableEq F₀] [DecidableEq (RatFunc F₀)]
    (E : WeierstrassCurve F₀[X]) (w₀ : F₀) (hΔ : E.Δ.eval w₀ ≠ 0) :
    (E.baseChange (RatFunc F₀)).toAffine.Point →+
      (E.map (Polynomial.evalRingHom w₀)).toAffine.Point := by
  classical
  let v := evalPrimeSpectrum w₀
  let val := v.valuation (RatFunc F₀)
  have hΔ_notMem : E.Δ ∉ v.asIdeal := by rwa [mem_evalPrimeSpectrum_iff]
  have : (integralModel val.valuationSubring (E.baseChange (RatFunc F₀))).IsElliptic :=
    WeierstrassCurve.isElliptic_integralModel_baseChange E v hΔ_notMem
  let Wk := (integralModel val.valuationSubring (E.baseChange (RatFunc F₀))).map
    (residue val.valuationSubring)
  let red : (E.baseChange (RatFunc F₀)).toAffine.Point →+ Wk.toAffine.Point :=
    WeierstrassCurve.Affine.Point.reductionHom val
  let mapEv : Wk.toAffine.Point →+ (Wk.baseChange F₀).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.map (W' := Wk.toAffine)
      (Algebra.ofId (ResidueField val.valuationSubring) F₀)).comp
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf Wk.toAffine).toAddMonoidHom
  let castEv : (Wk.baseChange F₀).toAffine.Point ≃+
      (E.map (Polynomial.evalRingHom w₀)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve F₀ ↦ W.toAffine.Point)
      (map_integralModel_eq_eval E w₀)
  exact castEv.toAddMonoidHom.comp (mapEv.comp red)

private lemma valuation_algebraMap_div_le_one (w₀ : F₀) (p q : F₀[X]) (hq : q.eval w₀ ≠ 0) :
    (evalPrimeSpectrum w₀).valuation (RatFunc F₀)
      (algebraMap F₀[X] (RatFunc F₀) p / algebraMap F₀[X] (RatFunc F₀) q) ≤ 1 := by
  let v := evalPrimeSpectrum w₀
  rw [map_div₀]
  have hp_le : v.valuation (RatFunc F₀) (algebraMap F₀[X] (RatFunc F₀) p) ≤ 1 :=
    v.valuation_le_one p
  have hq_notMem : q ∉ v.asIdeal := by rwa [mem_evalPrimeSpectrum_iff]
  have hq_eq : v.valuation (RatFunc F₀) (algebraMap F₀[X] (RatFunc F₀) q) = 1 :=
    le_antisymm (v.valuation_le_one q)
      (not_lt.mp ((v.valuation_lt_one_iff_mem q).not.mpr hq_notMem))
  rw [hq_eq, div_one]
  exact hp_le

private lemma evalResidueEquiv_residue_div (w₀ : F₀) (p q : F₀[X]) (hq : q.eval w₀ ≠ 0)
    (hmem : (algebraMap F₀[X] (RatFunc F₀) p / algebraMap F₀[X] (RatFunc F₀) q) ∈
      ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring) :
    evalResidueEquiv w₀
      (residue ((evalPrimeSpectrum w₀).valuation (RatFunc F₀)).valuationSubring ⟨_, hmem⟩) =
      p.eval w₀ / q.eval w₀ := by
  let v := evalPrimeSpectrum w₀
  let O := (v.valuation (RatFunc F₀)).valuationSubring
  have hq_ne : (algebraMap F₀[X] (RatFunc F₀) q) ≠ 0 := by
    intro h0
    have hq0 : q = 0 := FaithfulSMul.algebraMap_injective F₀[X] (RatFunc F₀) (by simpa using h0)
    exact hq (by simp [hq0])
  have hmul : (⟨_, hmem⟩ : O) * algebraMap F₀[X] O q = algebraMap F₀[X] O p := by
    apply Subtype.ext
    change (algebraMap F₀[X] (RatFunc F₀) p / algebraMap F₀[X] (RatFunc F₀) q) *
        algebraMap F₀[X] (RatFunc F₀) q = algebraMap F₀[X] (RatFunc F₀) p
    exact div_mul_cancel₀ _ hq_ne
  have hres := congrArg (fun z ↦ evalResidueEquiv w₀ (residue O z)) hmul
  simp only [map_mul] at hres
  dsimp only [O, v] at hres
  rw [evalResidueEquiv_residue_algebraMap w₀ q, evalResidueEquiv_residue_algebraMap w₀ p] at hres
  exact eq_div_of_mul_eq hq hres

/-- Specialization of a rational-function point `(p₁/q₁, p₂/q₂)` at `w₀` evaluates numerator and
denominator polynomials at `w₀` whenever `q₁(w₀) ≠ 0` and `q₂(w₀) ≠ 0`. -/
theorem ratFuncSpecializeHom_some_div [DecidableEq F₀] [DecidableEq (RatFunc F₀)]
    (E : WeierstrassCurve F₀[X]) (w₀ : F₀) (hΔ : E.Δ.eval w₀ ≠ 0) (p₁ q₁ p₂ q₂ : F₀[X])
    (hq₁ : q₁.eval w₀ ≠ 0) (hq₂ : q₂.eval w₀ ≠ 0)
    (h : (E.baseChange (RatFunc F₀)).toAffine.Nonsingular
      (algebraMap F₀[X] (RatFunc F₀) p₁ / algebraMap F₀[X] (RatFunc F₀) q₁)
      (algebraMap F₀[X] (RatFunc F₀) p₂ / algebraMap F₀[X] (RatFunc F₀) q₂))
    (h' : (E.map (Polynomial.evalRingHom w₀)).toAffine.Nonsingular
      (p₁.eval w₀ / q₁.eval w₀) (p₂.eval w₀ / q₂.eval w₀)) :
    ratFuncSpecializeHom E w₀ hΔ (WeierstrassCurve.Affine.Point.some _ _ h) =
      WeierstrassCurve.Affine.Point.some _ _ h' := by
  classical
  let v := evalPrimeSpectrum w₀
  let val := v.valuation (RatFunc F₀)
  have hΔ_notMem : E.Δ ∉ v.asIdeal := by rwa [mem_evalPrimeSpectrum_iff]
  have : (integralModel val.valuationSubring (E.baseChange (RatFunc F₀))).IsElliptic :=
    WeierstrassCurve.isElliptic_integralModel_baseChange E v hΔ_notMem
  let Wk := (integralModel val.valuationSubring (E.baseChange (RatFunc F₀))).map
    (residue val.valuationSubring)
  have hx_le : val (algebraMap F₀[X] (RatFunc F₀) p₁ / algebraMap F₀[X] (RatFunc F₀) q₁) ≤ 1 :=
    valuation_algebraMap_div_le_one w₀ p₁ q₁ hq₁
  have hy_le : val (algebraMap F₀[X] (RatFunc F₀) p₂ / algebraMap F₀[X] (RatFunc F₀) q₂) ≤ 1 :=
    valuation_algebraMap_div_le_one w₀ p₂ q₂ hq₂
  have hx_mem : _ ∈ val.valuationSubring := (val.mem_valuationSubring_iff _).mpr hx_le
  have hy_mem : _ ∈ val.valuationSubring := (val.mem_valuationSubring_iff _).mpr hy_le
  have hred_ns : Wk.toAffine.Nonsingular
      (residue val.valuationSubring ⟨_, hx_mem⟩) (residue val.valuationSubring ⟨_, hy_mem⟩) := by
    have h1 := WeierstrassCurve.Affine.map_nonsingular (f := (evalResidueEquiv w₀).toRingHom)
      Wk.toAffine (evalResidueEquiv w₀).injective
      (residue val.valuationSubring ⟨_, hx_mem⟩) (residue val.valuationSubring ⟨_, hy_mem⟩)
    rw [← h1]
    change (Wk.baseChange F₀).toAffine.Nonsingular
      (evalResidueEquiv w₀ (residue val.valuationSubring ⟨_, hx_mem⟩))
      (evalResidueEquiv w₀ (residue val.valuationSubring ⟨_, hy_mem⟩))
    rw [evalResidueEquiv_residue_div w₀ p₁ q₁ hq₁ hx_mem,
      evalResidueEquiv_residue_div w₀ p₂ q₂ hq₂ hy_mem]
    have hm := map_integralModel_eq_eval E w₀
    exact hm ▸ h'
  rw [ratFuncSpecializeHom]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one val h hx_le hred_ns]
  rw [WeierstrassCurve.Affine.Point.equivBaseChangeSelf_some]
  rw [WeierstrassCurve.Affine.Point.map_some]
  rw [AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.cast_some (map_integralModel_eq_eval E w₀)]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨evalResidueEquiv_residue_div w₀ p₁ q₁ hq₁ hx_mem,
    evalResidueEquiv_residue_div w₀ p₂ q₂ hq₂ hy_mem⟩

private lemma ratFunc_algebraMap_C {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (Polynomial.C a) = algebraMap K (RatFunc K) a :=
  (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) a).symm

private lemma addEquiv_cast_some {K : Type*} [Field K] [DecidableEq K]
    {V V' : WeierstrassCurve K} (h : V = V') {x y : K} (hns : V.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun W : WeierstrassCurve K ↦ W.toAffine.Point) h (.some x y hns) =
      .some x y (h ▸ hns) := by
  rw [AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.cast_some h hns]

/-- If an additive group homomorphism `f : G →+ H` sends a finite family `P : Fin k → G` to a
$\mathbb{Z}$-linearly independent family `f ∘ P : Fin k → H`, then `P` is $\mathbb{Z}$-linearly
independent and every `P j` has infinite order. -/
theorem linearIndependent_and_infiniteOrder_of_addMonoidHom
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}
    (f : G →+ H) (P : Fin k → G) (hlin : LinearIndependent ℤ (f ∘ P)) :
    LinearIndependent ℤ P ∧ (∀ j : Fin k, ¬ IsOfFinAddOrder (P j)) := by
  have hP : LinearIndependent ℤ P := LinearIndependent.of_comp f.toIntLinearMap hlin
  refine ⟨hP, fun j hj ↦ ?_⟩
  obtain ⟨a, ha, haP⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hj
  have hsum : ∑ j' : Fin k, ((Pi.single j a : Fin k → ℤ) j') • P j' = 0 := by simp [haP]
  have hzero := (Fintype.linearIndependent_iff.mp hP) (Pi.single j a) hsum j
  exact ha (by simpa using hzero)

end GenericSpecialization

/-! ### Helper macros for $2$-descent evaluations on Section 3 specializations -/

section Sec3Helpers

private noncomputable abbrev muPF {n : ℕ} (hn : 0 < n) :=
  @WeierstrassCurve.Affine.μ ℚ _ (curve 2 (-1) n).toAffine _
    instDecidableEqRat (isElliptic_curve isRationalCosine_twoPiDivThree hn)

private lemma matrix_mul_eq_one_pf {k : ℕ} (A B : Matrix (Fin k) (Fin k) (ZMod 2))
    (h : ∀ i j : Fin k, ∑ l : Fin k, A i l * B l j = if i = j then 1 else 0) : A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h i j

private lemma eval_tor0_zsign_pf {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muPF hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionOrigin isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_tor0_zp_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) ^ 2 - (-1 : ℤ) ^ 2).natAbs = 3 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_tor0_pp_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (torsionOrigin isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionOrigin p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * n = 3 * n := by simp
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_zsign_pf {n : ℕ} (hn : 0 < n) {v : ZMod 2}
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muPF hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v :=
  (toAdd_zeroSignChar_mu_torsionPos isRationalCosine_twoPiDivThree hn).trans hv

private lemma eval_torPos_zp_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 3 * n = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_zeroPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs * n = 3 * n := by simp
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_torPos_pp_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (e m : ℕ) {v : ZMod 2}
    (ha : 12 = p ^ e * m := by norm_num) (hm : m % p ≠ 0 := by norm_num)
    (hv : (e : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (torsionPos isRationalCosine_twoPiDivThree hn)))) = v := by
  rw [toAdd_posPrimeChar_mu_torsionPos p isRationalCosine_twoPiDivThree hn]
  have heq : 2 * 2 * (((2 : ℕ) : ℤ) - (-1 : ℤ)).natAbs = 12 := by decide
  rw [heq, padicValNat_eq_of_eq_pow_mul ha hm]; exact hv

private lemma eval_zsign_neg_pf {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num) (hv : (1 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muPF hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zsign_nonneg_pf {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) {v : ZMod 2}
    (hx : ¬ x < 0 := by norm_num) (hy : y ≠ 0 := by norm_num)
    (hv : (0 : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroSignChar 2 (-1) n
      (muPF hn (Multiplicative.ofAdd (.some x y hns)))) = v := by
  rw [toAdd_zeroSignChar_mu_some isRationalCosine_twoPiDivThree hn hns hy]
  simp [hx, hv]

private lemma eval_zp_div_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ)
    {v : ZMod 2} (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x = (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (zeroPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_zeroPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

private lemma eval_pp_div_pf {n p : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (hns : (curve 2 (-1) n).toAffine.Nonsingular x y) (ea : ℕ) (ma : ℤ) (eb : ℕ) (mb : ℤ)
    {v : ZMod 2} (hy : y ≠ 0 := by norm_num)
    (hma : ma % (p : ℤ) ≠ 0 := by norm_num) (hmb : mb % (p : ℤ) ≠ 0 := by norm_num)
    (hx : x - ((2 : ℚ) - (-1 : ℤ)) * (n : ℕ) =
      (((p : ℤ) ^ ea * ma : ℤ) : ℚ) / (((p : ℤ) ^ eb * mb : ℤ) : ℚ) := by norm_num)
    (hv : ((ea + eb : ℕ) : ZMod 2) = v := by decide) :
    Multiplicative.toAdd (posPrimeChar 2 (-1) n p
      (muPF hn (Multiplicative.ofAdd (.some x y hns)))) = v :=
  (toAdd_posPrimeChar_mu_some_div p isRationalCosine_twoPiDivThree hn hns hy
    rfl rfl hma hmb hx).trans hv

end Sec3Helpers

/-! ### Section 3.2.1: Parametric twist family of rank $\ge 1$ over $\mathbb{Q}(b, u, w)$ -/

section FamilyRankOne

/-- Twist parameter $n_1(b, u, w) = (b + u)(-3 + bw^2 + uw^2)(1 + bw^2 + uw^2)$ (Section 3.2.1). -/
@[expose]
def family1Param {K : Type*} [CommRing K] (b u w : K) : K :=
  (b + u) * (-3 + b * w ^ 2 + u * w ^ 2) * (1 + b * w ^ 2 + u * w ^ 2)

/-- Rank-$\ge 1$ twist family $E_1(b, u, w) : y^2 = x^3 + A_1 x^2 + B_1 x$ (Section 3.2.1). -/
@[expose]
def family1Curve {K : Type*} [CommRing K] (b u w : K) : WeierstrassCurve K :=
  twistCurve (family1Param b u w)

/-- Explicit $x$-coordinate $x_1(b, u, w) = -(b + u)(-3 + bw^2 + uw^2)^2$ (Section 3.2.1). -/
@[expose]
def family1PointX {K : Type*} [CommRing K] (b u w : K) : K :=
  -(b + u) * (-3 + b * w ^ 2 + u * w ^ 2) ^ 2

/-- Explicit $y$-coordinate $y_1(b, u, w) = 4 (b + u)^2 (-3 + bw^2 + uw^2)^2 w$. -/
@[expose]
def family1PointY {K : Type*} [CommRing K] (b u w : K) : K :=
  4 * (b + u) ^ 2 * (-3 + b * w ^ 2 + u * w ^ 2) ^ 2 * w

/-- The point `(family1PointX b u w, family1PointY b u w)` lies on `family1Curve b u w` identically
over any commutative ring $K$. -/
theorem family1_equation {K : Type*} [CommRing K] (b u w : K) :
    (family1Curve b u w).toAffine.Equation (family1PointX b u w) (family1PointY b u w) := by
  rw [family1Curve, equation_twistCurve_iff, family1Param, family1PointX, family1PointY]
  ring

/-- Verification of the Section 3.2.1 substitution
$c = \frac{-3a - 4u + abw^2 + auw^2}{1 + bw^2 + uw^2}$: clearing denominators yields
`family1Param b u w`. -/
theorem family1_substitution_identity {K : Type*} [Field K] (a b u w : K)
    (hd : 1 + b * w ^ 2 + u * w ^ 2 ≠ 0) :
    let c : K := (-3 * a - 4 * u + a * b * w ^ 2 + a * u * w ^ 2) / (1 + b * w ^ 2 + u * w ^ 2)
    (u + a) * (u + b) * (u + c) * (1 + b * w ^ 2 + u * w ^ 2) ^ 2 =
      (u + a) ^ 2 * family1Param b u w := by
  intro c
  dsimp only [c, family1Param]
  field_simp [hd]
  ring

/-- Specialization at $(b, u, w) = (1, 1, 2)$ scales to $E_{10, 2\pi/3}$ ($n_1 = 90 = 10 \cdot 3^2$)
with $(-50/9, 800/27)$ of infinite order and $1 \le r_{2\pi/3}(10) \le s_{2\pi/3}(10)$. -/
theorem rank_bound_family1_at_1_1_2 :
    family1Param (1 : ℚ) 1 2 = 10 * 3 ^ 2 ∧
      let P : (curve 2 (-1) 10).toAffine.Point :=
        .some (-50 / 9) (800 / 27) (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))
      LinearIndependent ℤ ![P] ∧ ¬ IsOfFinAddOrder P ∧
        1 ≤ mordellWeilRank 2 (-1) 10 ∧
        1 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 10) := by
  refine ⟨by simp [family1Param]; norm_num, ?_⟩
  have hn : 0 < 10 := by norm_num
  have hns : (curve 2 (-1) 10).toAffine.Nonsingular (-50 / 9) (800 / 27) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  let P : (curve 2 (-1) 10).toAffine.Point := .some (-50 / 9) (800 / 27) hns
  let φ : Fin 3 → ((curve 2 (-1) 10).toAffine.M →* Multiplicative (ZMod 2)) :=
    ![zeroSignChar 2 (-1) 10, zeroPrimeChar 2 (-1) 10 2, posPrimeChar 2 (-1) 10 2]
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 0; 1, 1, 0]
  let B : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 1; 0, 1, 0; 1, 1, 1]
  have h := rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn ![P]
    φ A B
    (fun l ↦ by fin_cases l <;> [exact eval_tor0_zsign_pf hn; exact eval_tor0_zp_pf hn 0 3;
      exact eval_tor0_pp_pf hn 1 15])
    (fun l ↦ by fin_cases l <;> [exact eval_torPos_zsign_pf hn; exact eval_torPos_zp_pf hn 1 15;
      exact eval_torPos_pp_pf hn 2 3])
    (fun j l ↦ by
      fin_cases j; fin_cases l <;>
        [exact eval_zsign_neg_pf hn hns; exact eval_zp_div_pf hn hns 1 (-25) 0 9;
         exact eval_pp_div_pf hn hns 6 (-5) 0 9])
    (matrix_mul_eq_one_pf A B (by decide))
  exact ⟨h.1, h.2.1 0, h.2.2.1, h.2.2.2⟩

/-- Generic rank $\ge 1$ over the $3$-variable rational function field $\mathbb{Q}(b)(u)(w)$:
the generic point of `family1Curve` has infinite order. -/
theorem family1_generic_rank_ge_one
    [DecidableEq (RatFunc (RatFunc (RatFunc ℚ)))] :
    let K₁ := RatFunc ℚ
    let K₂ := RatFunc K₁
    let K₃ := RatFunc K₂
    let b : K₃ := algebraMap K₂ K₃ (algebraMap K₁ K₂ RatFunc.X)
    let u : K₃ := algebraMap K₂ K₃ RatFunc.X
    let w : K₃ := RatFunc.X
    (family1Curve b u w).IsElliptic ∧
      ∃ P : (family1Curve b u w).toAffine.Point, ¬ IsOfFinAddOrder P := by
  classical
  let K₁ := RatFunc ℚ
  let K₂ := RatFunc K₁
  let K₃ := RatFunc K₂
  let b1 : K₁ := RatFunc.X
  let b2 : K₂ := algebraMap K₁ K₂ b1
  let u2 : K₂ := RatFunc.X
  let b3 : K₃ := algebraMap K₂ K₃ b2
  let u3 : K₃ := algebraMap K₂ K₃ u2
  let w3 : K₃ := RatFunc.X
  let E₃ : WeierstrassCurve K₂[X] := family1Curve (C b2) (C u2) X
  let E₂ : WeierstrassCurve K₁[X] := family1Curve (C b1) X (C 2)
  let E₁ : WeierstrassCurve ℚ[X] := family1Curve X (C 1) (C 2)
  have hΔ1 : E₁.Δ.eval (1 : ℚ) ≠ 0 := by
    simp only [E₁, family1Curve, Δ_twistCurve, family1Param, eval_mul, eval_add, eval_pow,
      eval_X, eval_C, eval_neg, eval_ofNat]
    norm_num
  have hΔ2 : E₂.Δ.eval (1 : K₁) ≠ 0 := by
    intro h0
    have hpoly : E₂.Δ.eval (1 : K₁) = algebraMap ℚ[X] K₁ E₁.Δ := by
      simp only [E₂, E₁, family1Curve, Δ_twistCurve, family1Param, eval_mul, eval_add, eval_pow,
        eval_X, eval_C, eval_neg, eval_ofNat, eval_one, map_mul, map_add, map_pow, map_neg,
        map_ofNat, map_one, K₁, b1, RatFunc.algebraMap_X]
    rw [hpoly] at h0
    have hE1_0 : E₁.Δ = 0 := FaithfulSMul.algebraMap_injective ℚ[X] K₁ (by simpa using h0)
    exact hΔ1 (by simp [hE1_0])
  have hΔ3 : E₃.Δ.eval (2 : K₂) ≠ 0 := by
    intro h0
    have hpoly : E₃.Δ.eval (2 : K₂) = algebraMap K₁[X] K₂ E₂.Δ := by
      simp only [E₃, E₂, family1Curve, Δ_twistCurve, family1Param, eval_mul, eval_add, eval_pow,
        eval_X, eval_C, eval_neg, eval_ofNat, eval_one, map_mul, map_add, map_pow, map_neg,
        map_ofNat, map_one, K₂, b2, u2, RatFunc.algebraMap_X, ratFunc_algebraMap_C]
    rw [hpoly] at h0
    have hE2_0 : E₂.Δ = 0 := FaithfulSMul.algebraMap_injective K₁[X] K₂ (by simpa using h0)
    exact hΔ2 (by simp [hE2_0])
  have hE3_base : E₃.baseChange K₃ = family1Curve b3 u3 w3 := by
    ext <;> simp only [E₃, family1Curve, twistCurve, family1Param, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_neg, map_pow,
      map_ofNat, map_one, K₃, b3, u3, w3, RatFunc.algebraMap_X, ratFunc_algebraMap_C]
  have hE3_ell : (family1Curve b3 u3 w3).IsElliptic := by
    apply isElliptic_twistCurve
    intro h0
    have hΔ0 : (family1Curve b3 u3 w3).Δ = 0 := by rw [family1Curve, Δ_twistCurve, h0]; ring
    rw [← hE3_base] at hΔ0
    have hΔ_alg : (E₃.baseChange K₃).Δ = algebraMap K₂[X] K₃ E₃.Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [hΔ_alg] at hΔ0
    have hE3_0 : E₃.Δ = 0 := FaithfulSMul.algebraMap_injective K₂[X] K₃ (by simpa using hΔ0)
    exact hΔ3 (by simp [hE3_0])
  have hP3_ns : (family1Curve b3 u3 w3).toAffine.Nonsingular
      (family1PointX b3 u3 w3) (family1PointY b3 u3 w3) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (family1_equation b3 u3 w3)
  let P3 : (family1Curve b3 u3 w3).toAffine.Point := .some _ _ hP3_ns
  refine ⟨hE3_ell, P3, ?_⟩
  let s3 := ratFuncSpecializeHom E₃ (2 : K₂) hΔ3
  let s2 := ratFuncSpecializeHom E₂ (1 : K₁) hΔ2
  let s1 := ratFuncSpecializeHom E₁ (1 : ℚ) hΔ1
  have hmap3 : E₃.map (Polynomial.evalRingHom (2 : K₂)) = E₂.baseChange K₂ := by
    ext <;> simp only [E₃, E₂, family1Curve, twistCurve, family1Param, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_neg, map_pow,
      map_ofNat, map_one, Polynomial.coe_evalRingHom, eval_X, eval_C, K₂, b2, u2,
      RatFunc.algebraMap_X, ratFunc_algebraMap_C]
  have hmap2 : E₂.map (Polynomial.evalRingHom (1 : K₁)) = E₁.baseChange K₁ := by
    ext <;> simp only [E₂, E₁, family1Curve, twistCurve, family1Param, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_neg, map_pow,
      map_ofNat, map_one, Polynomial.coe_evalRingHom, eval_X, eval_C, K₁, b1,
      RatFunc.algebraMap_X]
  have hmap1 : E₁.map (Polynomial.evalRingHom (1 : ℚ)) = twistCurve (10 * (3 : ℚ) ^ 2) := by
    ext <;> simp only [E₁, family1Curve, twistCurve, family1Param, map_a₁, map_a₂, map_a₃,
      map_a₄, map_a₆, Polynomial.coe_evalRingHom, eval_zero, eval_mul, eval_add, eval_neg,
      eval_pow, eval_X, eval_C, eval_ofNat, eval_one] <;> norm_num
  have htw10 : twistCurve (10 : ℚ) = curve 2 (-1) 10 := twistCurve_natCast_eq_twoPiDivThree 10
  let c3 : (family1Curve b3 u3 w3).toAffine.Point ≃+ (E₃.baseChange K₃).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve K₃ ↦ W.toAffine.Point) hE3_base.symm
  let c2 : (E₃.map (Polynomial.evalRingHom (2 : K₂))).toAffine.Point ≃+
      (E₂.baseChange K₂).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve K₂ ↦ W.toAffine.Point) hmap3
  let c1 : (E₂.map (Polynomial.evalRingHom (1 : K₁))).toAffine.Point ≃+
      (E₁.baseChange K₁).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve K₁ ↦ W.toAffine.Point) hmap2
  let c0 : (E₁.map (Polynomial.evalRingHom (1 : ℚ))).toAffine.Point ≃+
      (twistCurve (10 * (3 : ℚ) ^ 2)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) hmap1
  let cfin : (twistCurve (10 : ℚ)).toAffine.Point ≃+ (curve 2 (-1) 10).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) htw10
  let sc3 := (twistCurveScaleEquiv (d := (10 : ℚ)) (by norm_num : (3 : ℚ) ≠ 0)).toAddMonoidHom
  let F : (family1Curve b3 u3 w3).toAffine.Point →+ (curve 2 (-1) 10).toAffine.Point :=
    cfin.toAddMonoidHom.comp <| sc3.comp <|
      c0.toAddMonoidHom.comp <| s1.comp <| c1.toAddMonoidHom.comp <| s2.comp <|
        c2.toAddMonoidHom.comp <| s3.comp c3.toAddMonoidHom
  have hFP : F P3 = .some (-50 / 9) (800 / 27)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
        (by norm_num) (by norm_num)) := by
    have hP3_eq : c3 P3 = .some
        (algebraMap K₂[X] K₃ (family1PointX (C b2) (C u2) X) / algebraMap K₂[X] K₃ 1)
        (algebraMap K₂[X] K₃ (family1PointY (C b2) (C u2) X) / algebraMap K₂[X] K₃ 1)
        (by
          have h1 := hE3_base.symm ▸ hP3_ns
          convert h1 using 1 <;>
            simp only [family1PointX, family1PointY, map_one, div_one, map_mul, map_add, map_neg,
              map_pow, map_ofNat, K₃, b3, u3, w3, RatFunc.algebraMap_X,
              ratFunc_algebraMap_C]) := by
      dsimp only [c3, P3]
      rw [AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.cast_some hE3_base.symm hP3_ns]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> simp only [family1PointX, family1PointY, map_one, div_one, map_mul, map_add,
        map_neg, map_pow, map_ofNat, K₃, b3, u3, w3, RatFunc.algebraMap_X, ratFunc_algebraMap_C]
    have hE2_eq : E₂.baseChange K₂ = family1Curve b2 u2 2 := by
      ext <;> simp only [E₂, family1Curve, twistCurve, family1Param, WeierstrassCurve.baseChange,
        map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_neg, map_pow,
        map_ofNat, map_one, K₂, b2, u2, RatFunc.algebraMap_X, ratFunc_algebraMap_C]
    have hE2_ell : (E₂.baseChange K₂).IsElliptic := by
      rw [hE2_eq]
      apply isElliptic_twistCurve
      intro h0
      have hΔ0 : (E₂.baseChange K₂).Δ = 0 := by rw [hE2_eq, family1Curve, Δ_twistCurve, h0]; ring
      have hΔ_alg : (E₂.baseChange K₂).Δ = algebraMap K₁[X] K₂ E₂.Δ := by
        simp [WeierstrassCurve.baseChange]
      rw [hΔ_alg] at hΔ0
      exact hΔ2 (by simp [FaithfulSMul.algebraMap_injective K₁[X] K₂ (by simpa using hΔ0)])
    have hE1_eq : E₁.baseChange K₁ = family1Curve b1 1 2 := by
      ext <;> simp only [E₁, family1Curve, twistCurve, family1Param, WeierstrassCurve.baseChange,
        map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_neg, map_pow,
        map_ofNat, map_one, K₁, b1, RatFunc.algebraMap_X]
    have hE1_ell : (E₁.baseChange K₁).IsElliptic := by
      rw [hE1_eq]
      apply isElliptic_twistCurve
      intro h0
      have hΔ0 : (E₁.baseChange K₁).Δ = 0 := by rw [hE1_eq, family1Curve, Δ_twistCurve, h0]; ring
      have hΔ_alg : (E₁.baseChange K₁).Δ = algebraMap ℚ[X] K₁ E₁.Δ := by
        simp [WeierstrassCurve.baseChange]
      rw [hΔ_alg] at hΔ0
      exact hΔ1 (by simp [FaithfulSMul.algebraMap_injective ℚ[X] K₁ (by simpa using hΔ0)])
    have hns2_map : (E₃.map (Polynomial.evalRingHom (2 : K₂))).toAffine.Nonsingular
        ((family1PointX (C b2) (C u2) X).eval (2 : K₂) / (1 : K₂[X]).eval 2)
        ((family1PointY (C b2) (C u2) X).eval (2 : K₂) / (1 : K₂[X]).eval 2) := by
      rw [hmap3]
      refine WeierstrassCurve.Affine.equation_iff_nonsingular.mp ?_
      rw [hE2_eq]
      simpa [family1PointX, family1PointY] using family1_equation b2 u2 2
    have hns1_map : (E₂.map (Polynomial.evalRingHom (1 : K₁))).toAffine.Nonsingular
        ((family1PointX (C b1) X (C 2)).eval (1 : K₁) / (1 : K₁[X]).eval 1)
        ((family1PointY (C b1) X (C 2)).eval (1 : K₁) / (1 : K₁[X]).eval 1) := by
      rw [hmap2]
      refine WeierstrassCurve.Affine.equation_iff_nonsingular.mp ?_
      rw [hE1_eq]
      simpa [family1PointX, family1PointY] using family1_equation b1 1 2
    have : (twistCurve (10 * (3 : ℚ) ^ 2)).IsElliptic := isElliptic_twistCurve (by norm_num)
    have : (twistCurve (10 : ℚ)).IsElliptic := isElliptic_twistCurve (by norm_num)
    have hns0_map : (E₁.map (Polynomial.evalRingHom (1 : ℚ))).toAffine.Nonsingular
        ((family1PointX X (C 1) (C 2)).eval (1 : ℚ) / (1 : ℚ[X]).eval 1)
        ((family1PointY X (C 1) (C 2)).eval (1 : ℚ) / (1 : ℚ[X]).eval 1) := by
      rw [hmap1]
      refine WeierstrassCurve.Affine.equation_iff_nonsingular.mp ?_
      rw [equation_twistCurve_iff]
      simp [family1PointX, family1PointY]
      norm_num
    have hns0_tw : (twistCurve (10 * (3 : ℚ) ^ 2)).toAffine.Nonsingular (-50) 800 :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp
        (by rw [equation_twistCurve_iff]; norm_num)
    have hns10_tw : (twistCurve (10 : ℚ)).toAffine.Nonsingular (-50 / 3 ^ 2) (800 / 3 ^ 3) :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp
        (by rw [equation_twistCurve_iff]; norm_num)
    simp only [F, sc3, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hP3_eq, ratFuncSpecializeHom_some_div E₃ 2 hΔ3 _ 1 _ 1 (by simp) (by simp) _ hns2_map]
    dsimp only [c2]
    rw [addEquiv_cast_some hmap3 hns2_map]
    have h2eq : WeierstrassCurve.Affine.Point.some
        ((family1PointX (C b2) (C u2) X).eval 2 / (1 : K₂[X]).eval 2)
        ((family1PointY (C b2) (C u2) X).eval 2 / (1 : K₂[X]).eval 2) (hmap3 ▸ hns2_map) =
      .some (algebraMap K₁[X] K₂ (family1PointX (C b1) X (C 2)) / algebraMap K₁[X] K₂ 1)
        (algebraMap K₁[X] K₂ (family1PointY (C b1) X (C 2)) / algebraMap K₁[X] K₂ 1)
        (by
          convert hmap3 ▸ hns2_map using 1 <;>
            simp only [family1PointX, family1PointY, eval_one, div_one, map_one, eval_mul,
              eval_add, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat, map_mul, map_add, map_neg,
              map_pow, map_ofNat, K₂, b2, u2, RatFunc.algebraMap_X, ratFunc_algebraMap_C]) := by
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> simp only [family1PointX, family1PointY, eval_one, div_one, map_one,
        eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat, map_mul, map_add,
        map_neg, map_pow, map_ofNat, K₂, b2, u2, RatFunc.algebraMap_X, ratFunc_algebraMap_C]
    rw [h2eq, ratFuncSpecializeHom_some_div E₂ 1 hΔ2 _ 1 _ 1 (by simp) (by simp) _ hns1_map]
    dsimp only [c1]
    rw [addEquiv_cast_some hmap2 hns1_map]
    have h1eq : WeierstrassCurve.Affine.Point.some
        ((family1PointX (C b1) X (C 2)).eval 1 / (1 : K₁[X]).eval 1)
        ((family1PointY (C b1) X (C 2)).eval 1 / (1 : K₁[X]).eval 1) (hmap2 ▸ hns1_map) =
      .some (algebraMap ℚ[X] K₁ (family1PointX X (C 1) (C 2)) / algebraMap ℚ[X] K₁ 1)
        (algebraMap ℚ[X] K₁ (family1PointY X (C 1) (C 2)) / algebraMap ℚ[X] K₁ 1)
        (by
          convert hmap2 ▸ hns1_map using 1 <;>
            simp only [family1PointX, family1PointY, eval_one, div_one, map_one, eval_mul,
              eval_add, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat, map_mul, map_add, map_neg,
              map_pow, map_ofNat, K₁, b1, RatFunc.algebraMap_X]) := by
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> simp only [family1PointX, family1PointY, eval_one, div_one, map_one,
        eval_mul, eval_add, eval_neg, eval_pow, eval_X, eval_C, eval_ofNat, map_mul, map_add,
        map_neg, map_pow, map_ofNat, K₁, b1, RatFunc.algebraMap_X]
    rw [h1eq, ratFuncSpecializeHom_some_div E₁ 1 hΔ1 _ 1 _ 1 (by simp) (by simp) _ hns0_map]
    dsimp only [c0]
    rw [addEquiv_cast_some hmap1 hns0_map]
    have h0eq : WeierstrassCurve.Affine.Point.some
        ((family1PointX X (C 1) (C 2)).eval 1 / (1 : ℚ[X]).eval 1)
        ((family1PointY X (C 1) (C 2)).eval 1 / (1 : ℚ[X]).eval 1) (hmap1 ▸ hns0_map) =
      .some (-50) 800 hns0_tw := by
      simp only [WeierstrassCurve.Affine.Point.some.injEq, family1PointX, family1PointY]
      constructor <;> norm_num
    rw [h0eq, twistCurveScaleEquiv_some (by norm_num : (3 : ℚ) ≠ 0) hns0_tw hns10_tw]
    dsimp only [cfin]
    rw [addEquiv_cast_some htw10 hns10_tw]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;> norm_num
  intro hfin
  obtain ⟨_, _, hinf10, _, _⟩ := rank_bound_family1_at_1_1_2
  obtain ⟨m, hm, hmP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  exact hinf10 (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m, hm, by rw [← hFP, ← map_nsmul, hmP, map_zero]⟩)

end FamilyRankOne

/-! ### Section 3.2.2: Parametric twist family of rank $\ge 2$ over $\mathbb{Q}(u)$ -/

section FamilyRankTwo

/-- Twist parameter $n_2(u) = 5(u - 2)(u + 2)(2u - 1)(2u + 1)(1 + u^2)$ (Section 3.2.2). -/
@[expose]
def family2Param {K : Type*} [CommRing K] (u : K) : K :=
  5 * (u - 2) * (u + 2) * (2 * u - 1) * (2 * u + 1) * (1 + u ^ 2)

/-- Rank-$\ge 2$ twist family $E_2(u) : y^2 = x^3 + A_2 x^2 + B_2 x$ (Section 3.2.2). -/
@[expose]
def family2Curve {K : Type*} [CommRing K] (u : K) : WeierstrassCurve K :=
  twistCurve (family2Param u)

/-- First generator $x$-coordinate on `family2Curve u` (Section 3.2.2). -/
@[expose]
def family2Point1X {K : Type*} [CommRing K] (u : K) : K :=
  (u - 2) * (u + 2) * (2 * u - 1) ^ 2 * (2 * u + 1) ^ 2 * (1 + u ^ 2)

/-- First generator $y$-coordinate on `family2Curve u`. -/
@[expose]
def family2Point1Y {K : Type*} [CommRing K] (u : K) : K :=
  4 * (u - 2) ^ 2 * (u + 2) ^ 2 * (2 * u - 1) ^ 2 * (2 * u + 1) ^ 2 * (1 + u ^ 2) ^ 2

/-- Second generator $x$-coordinate on `family2Curve u` (Section 3.2.2). -/
@[expose]
def family2Point2X {K : Type*} [CommRing K] (u : K) : K :=
  -15 * (u - 2) * (u + 2) * (1 + u ^ 2) ^ 2

/-- Second generator $y$-coordinate on `family2Curve u`. -/
@[expose]
def family2Point2Y {K : Type*} [CommRing K] (u : K) : K :=
  75 * u * (u - 2) ^ 2 * (u + 2) ^ 2 * (1 + u ^ 2) ^ 2

/-- Both explicit points lie on `family2Curve u` identically over any commutative ring $K$. -/
theorem family2_equations {K : Type*} [CommRing K] (u : K) :
    (family2Curve u).toAffine.Equation (family2Point1X u) (family2Point1Y u) ∧
      (family2Curve u).toAffine.Equation (family2Point2X u) (family2Point2Y u) := by
  simp only [family2Curve, equation_twistCurve_iff, family2Param,
    family2Point1X, family2Point1Y, family2Point2X, family2Point2Y]
  constructor <;> ring

/-- Verification of the Section 3.2.2 substitution
$b = -\frac{-4 + u^2 + u w^2 + u^3 w^2}{(1 + u^2) w^2}$: clearing denominators recovers
`family2Param u`. -/
theorem family2_substitution_identity {K : Type*} [Field K] (u w : K)
    (hu : 1 + u ^ 2 ≠ 0) (hw : w ≠ 0) :
    let b : K := -((-4 + u ^ 2 + u * w ^ 2 + u ^ 3 * w ^ 2) / ((1 + u ^ 2) * w ^ 2))
    family1Param b u w * ((1 + u ^ 2) ^ 4 * w ^ 2) = family2Param u := by
  intro b
  dsimp only [b, family1Param, family2Param]
  field_simp [hu, hw]
  ring

/-- Section 4.3 link: specializing the rank-$2$ family at $u = 4127/10004$ recovers the rank-$7$
parameter $n = 12748697412909916241$ up to a rational square (`main.tex:688`). -/
theorem family2Param_at_rank7 :
    family2Param (4127 / 10004 : ℚ) =
      12748697412909916241 * (375 / 500600240032 : ℚ) ^ 2 := by
  simp only [family2Param]
  norm_num

/-- Specialization at $u = 3$ scales to $E_{14, 2\pi/3}$ ($n_2(3) = 8750 = 14 \cdot 25^2$) with
$(98, 784)$ and $(-12, 36)$ independent, proving $2 \le r_{2\pi/3}(14) \le s_{2\pi/3}(14)$. -/
theorem rank_bound_family2_at_3 :
    family2Param (3 : ℚ) = 14 * 25 ^ 2 ∧
      let P₁ : (curve 2 (-1) 14).toAffine.Point :=
        .some 98 784 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))
      let P₂ : (curve 2 (-1) 14).toAffine.Point :=
        .some (-12) 36 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
          (by norm_num) (by norm_num))
      LinearIndependent ℤ ![P₁, P₂] ∧
        (∀ j : Fin 2, ¬ IsOfFinAddOrder (![P₁, P₂] j)) ∧
        2 ≤ mordellWeilRank 2 (-1) 14 ∧
        2 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 14) := by
  refine ⟨by simp [family2Param]; norm_num, ?_⟩
  have hn : 0 < 14 := by norm_num
  have h1 : (curve 2 (-1) 14).toAffine.Nonsingular 98 784 :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h2 : (curve 2 (-1) 14).toAffine.Nonsingular (-12) 36 :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  let P : Fin 2 → (curve 2 (-1) 14).toAffine.Point := ![.some 98 784 h1, .some (-12) 36 h2]
  let φ : Fin 4 → ((curve 2 (-1) 14).toAffine.M →* Multiplicative (ZMod 2)) :=
    ![zeroSignChar 2 (-1) 14, zeroPrimeChar 2 (-1) 14 2,
      posPrimeChar 2 (-1) 14 2, posPrimeChar 2 (-1) 14 7]
  let A : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    !![1, 0, 1, 1; 0, 1, 0, 0; 0, 1, 1, 1; 1, 0, 1, 0]
  let B : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    !![1, 1, 1, 0; 0, 1, 0, 0; 1, 1, 1, 1; 1, 0, 0, 1]
  exact rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn P φ A B
    (fun l ↦ by fin_cases l <;> [exact eval_tor0_zsign_pf hn; exact eval_tor0_zp_pf hn 0 3;
      exact eval_tor0_pp_pf hn 1 21; exact eval_tor0_pp_pf hn 1 6])
    (fun l ↦ by fin_cases l <;> [exact eval_torPos_zsign_pf hn; exact eval_torPos_zp_pf hn 1 21;
      exact eval_torPos_pp_pf hn 2 3; exact eval_torPos_pp_pf hn 0 12])
    (fun j l ↦ by
      fin_cases j
      · fin_cases l <;> [exact eval_zsign_nonneg_pf hn h1; exact eval_zp_div_pf hn h1 1 49 0 1;
          exact eval_pp_div_pf hn h1 3 7 0 1; exact eval_pp_div_pf hn h1 1 8 0 1]
      · fin_cases l <;> [exact eval_zsign_neg_pf hn h2; exact eval_zp_div_pf hn h2 2 (-3) 0 1;
          exact eval_pp_div_pf hn h2 1 (-27) 0 1; exact eval_pp_div_pf hn h2 0 (-54) 0 1])
    (matrix_mul_eq_one_pf A B (by decide))

/-- Generic rank $\ge 2$ over $\mathbb{Q}(u)$ (`RatFunc ℚ`): the two explicit sections on
`family2Curve RatFunc.X` are $\mathbb{Z}$-linearly independent of infinite order. -/
theorem family2_generic_rank_ge_two [DecidableEq (RatFunc ℚ)] :
    (family2Curve (RatFunc.X : RatFunc ℚ)).IsElliptic ∧
      ∃ P : Fin 2 → (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point,
        LinearIndependent ℤ P ∧ ∀ j : Fin 2, ¬ IsOfFinAddOrder (P j) := by
  let E : WeierstrassCurve ℚ[X] := family2Curve X
  have hΔ : E.Δ.eval (3 : ℚ) ≠ 0 := by
    simp only [E, family2Curve, Δ_twistCurve, family2Param, eval_mul, eval_add, eval_sub,
      eval_pow, eval_X, eval_ofNat]
    norm_num
  have hE_base : E.baseChange (RatFunc ℚ) = family2Curve (RatFunc.X : RatFunc ℚ) := by
    ext <;> simp only [E, family2Curve, twistCurve, family2Param, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_sub, map_neg,
      map_pow, map_ofNat, map_one, RatFunc.algebraMap_X]
  have hEll : (family2Curve (RatFunc.X : RatFunc ℚ)).IsElliptic := by
    apply isElliptic_twistCurve
    intro h0
    have hΔ0 : (E.baseChange (RatFunc ℚ)).Δ = 0 := by
      rw [hE_base, family2Curve, Δ_twistCurve, h0]; ring
    have hΔ_alg : (E.baseChange (RatFunc ℚ)).Δ = algebraMap ℚ[X] (RatFunc ℚ) E.Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [hΔ_alg] at hΔ0
    have hE0 : E.Δ = 0 :=
      FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) (by simpa using hΔ0)
    exact hΔ (by simp [hE0])
  have hns1 : (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Nonsingular
      (family2Point1X RatFunc.X) (family2Point1Y RatFunc.X) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (family2_equations RatFunc.X).1
  have hns2 : (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Nonsingular
      (family2Point2X RatFunc.X) (family2Point2Y RatFunc.X) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (family2_equations RatFunc.X).2
  let P : Fin 2 → (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point :=
    ![.some _ _ hns1, .some _ _ hns2]
  refine ⟨hEll, P, ?_⟩
  have hmap : E.map (Polynomial.evalRingHom (3 : ℚ)) = twistCurve (14 * (25 : ℚ) ^ 2) := by
    ext <;> simp only [E, family2Curve, twistCurve, family2Param, map_a₁, map_a₂, map_a₃,
      map_a₄, map_a₆, Polynomial.coe_evalRingHom, eval_zero, eval_mul, eval_add, eval_sub,
      eval_neg, eval_pow, eval_X, eval_ofNat, eval_one] <;> norm_num
  have htw14 : twistCurve (14 : ℚ) = curve 2 (-1) 14 := twistCurve_natCast_eq_twoPiDivThree 14
  let cB : (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point ≃+
      (E.baseChange (RatFunc ℚ)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve (RatFunc ℚ) ↦ W.toAffine.Point) hE_base.symm
  let c0 : (E.map (Polynomial.evalRingHom (3 : ℚ))).toAffine.Point ≃+
      (twistCurve (14 * (25 : ℚ) ^ 2)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) hmap
  let cfin : (twistCurve (14 : ℚ)).toAffine.Point ≃+ (curve 2 (-1) 14).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) htw14
  let sc25 := (twistCurveScaleEquiv (d := (14 : ℚ)) (by norm_num : (25 : ℚ) ≠ 0)).toAddMonoidHom
  let F : (family2Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point →+
      (curve 2 (-1) 14).toAffine.Point :=
    cfin.toAddMonoidHom.comp <| sc25.comp <|
      c0.toAddMonoidHom.comp <| (ratFuncSpecializeHom E 3 hΔ).comp cB.toAddMonoidHom
  have hFP : F ∘ P = ![
      .some 98 784 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
        (by norm_num) (by norm_num)),
      .some (-12) 36 (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree
        (by norm_num) (by norm_num))] := by
    funext j
    have : (twistCurve (14 * (25 : ℚ) ^ 2)).IsElliptic := isElliptic_twistCurve (by norm_num)
    have : (twistCurve (14 : ℚ)).IsElliptic := isElliptic_twistCurve (by norm_num)
    fin_cases j
    · have hnsM : (E.map (Polynomial.evalRingHom (3 : ℚ))).toAffine.Nonsingular
          ((family2Point1X X).eval (3 : ℚ) / (1 : ℚ[X]).eval 3)
          ((family2Point1Y X).eval (3 : ℚ) / (1 : ℚ[X]).eval 3) := by
        rw [hmap]
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; simp [family2Point1X, family2Point1Y]; norm_num)
      have hnsTw : (twistCurve (14 * (25 : ℚ) ^ 2)).toAffine.Nonsingular 61250 12250000 :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      have hns14 :
          (twistCurve (14 : ℚ)).toAffine.Nonsingular (61250 / 25 ^ 2) (12250000 / 25 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      change F (.some (family2Point1X RatFunc.X) (family2Point1Y RatFunc.X) hns1) = .some 98 784 _
      simp only [F, sc25, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cB]
      rw [addEquiv_cast_some hE_base.symm hns1]
      have harg : WeierstrassCurve.Affine.Point.some (family2Point1X RatFunc.X)
          (family2Point1Y RatFunc.X) (hE_base.symm ▸ hns1) =
        .some (algebraMap ℚ[X] (RatFunc ℚ) (family2Point1X X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (algebraMap ℚ[X] (RatFunc ℚ) (family2Point1Y X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (by convert hE_base.symm ▸ hns1 using 1 <;>
            simp only [family2Point1X, family2Point1Y, map_one, div_one, map_mul, map_add, map_sub,
              map_pow, map_ofNat, RatFunc.algebraMap_X]) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor <;> simp only [family2Point1X, family2Point1Y, map_one, div_one, map_mul,
          map_add, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X]
      rw [harg, ratFuncSpecializeHom_some_div E 3 hΔ _ 1 _ 1 (by simp) (by simp) _ hnsM]
      dsimp only [c0]
      rw [addEquiv_cast_some hmap hnsM]
      have h0 : WeierstrassCurve.Affine.Point.some
          ((family2Point1X X).eval 3 / (1 : ℚ[X]).eval 3)
          ((family2Point1Y X).eval 3 / (1 : ℚ[X]).eval 3) (hmap ▸ hnsM) =
        .some 61250 12250000 hnsTw := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq, family2Point1X, family2Point1Y]
        constructor <;> norm_num
      rw [h0, twistCurveScaleEquiv_some (by norm_num : (25 : ℚ) ≠ 0) hnsTw hns14]
      dsimp only [cfin]
      rw [addEquiv_cast_some htw14 hns14]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num
    · have hnsM : (E.map (Polynomial.evalRingHom (3 : ℚ))).toAffine.Nonsingular
          ((family2Point2X X).eval (3 : ℚ) / (1 : ℚ[X]).eval 3)
          ((family2Point2Y X).eval (3 : ℚ) / (1 : ℚ[X]).eval 3) := by
        rw [hmap]
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; simp [family2Point2X, family2Point2Y]; norm_num)
      have hnsTw : (twistCurve (14 * (25 : ℚ) ^ 2)).toAffine.Nonsingular (-7500) 562500 :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      have hns14 :
          (twistCurve (14 : ℚ)).toAffine.Nonsingular (-7500 / 25 ^ 2) (562500 / 25 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      change F (.some (family2Point2X RatFunc.X) (family2Point2Y RatFunc.X) hns2) = .some (-12) 36 _
      simp only [F, sc25, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cB]
      rw [addEquiv_cast_some hE_base.symm hns2]
      have harg : WeierstrassCurve.Affine.Point.some (family2Point2X RatFunc.X)
          (family2Point2Y RatFunc.X) (hE_base.symm ▸ hns2) =
        .some (algebraMap ℚ[X] (RatFunc ℚ) (family2Point2X X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (algebraMap ℚ[X] (RatFunc ℚ) (family2Point2Y X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (by convert hE_base.symm ▸ hns2 using 1 <;>
            simp only [family2Point2X, family2Point2Y, map_one, div_one, map_mul, map_add, map_sub,
              map_neg, map_pow, map_ofNat, RatFunc.algebraMap_X]) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor <;> simp only [family2Point2X, family2Point2Y, map_one, div_one, map_mul,
          map_add, map_sub, map_neg, map_pow, map_ofNat, RatFunc.algebraMap_X]
      rw [harg, ratFuncSpecializeHom_some_div E 3 hΔ _ 1 _ 1 (by simp) (by simp) _ hnsM]
      dsimp only [c0]
      rw [addEquiv_cast_some hmap hnsM]
      have h0 : WeierstrassCurve.Affine.Point.some
          ((family2Point2X X).eval 3 / (1 : ℚ[X]).eval 3)
          ((family2Point2Y X).eval 3 / (1 : ℚ[X]).eval 3) (hmap ▸ hnsM) =
        .some (-7500) 562500 hnsTw := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq, family2Point2X, family2Point2Y]
        constructor <;> norm_num
      rw [h0, twistCurveScaleEquiv_some (by norm_num : (25 : ℚ) ≠ 0) hnsTw hns14]
      dsimp only [cfin]
      rw [addEquiv_cast_some htw14 hns14]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num
  exact linearIndependent_and_infiniteOrder_of_addMonoidHom F P
    (hFP ▸ rank_bound_family2_at_3.2.1)

end FamilyRankTwo

/-! ### Section 3.2.3: Parametric twist family of rank $\ge 3$ over $\mathbb{Q}(w)$ -/

section FamilyRankThree

/-- Twist parameter $n_3(w)$ of the Section 3.2.3 rank-$\ge 3$ family over $\mathbb{Q}(w)$. -/
@[expose]
def family3Param {K : Type*} [CommRing K] (w : K) : K :=
  (-5 + w) * (-2 + w) * (4 + w) * (25 + w) * (31 - 4 * w + w ^ 2) *
    (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4)

/-- Unfolding lemma for `family3Param`. -/
theorem family3Param_def {K : Type*} [CommRing K] (w : K) :
    family3Param w = (-5 + w) * (-2 + w) * (4 + w) * (25 + w) * (31 - 4 * w + w ^ 2) *
      (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) := rfl

/-- Rank-$\ge 3$ twist family $E_3(w) : y^2 = x^3 + A_3 x^2 + B_3 x$ (Section 3.2.3). -/
@[expose]
def family3Curve {K : Type*} [CommRing K] (w : K) : WeierstrassCurve K :=
  twistCurve (family3Param w)

/-- Unfolding lemma for `family3Curve`. -/
theorem family3Curve_def {K : Type*} [CommRing K] (w : K) :
    family3Curve w = twistCurve (family3Param w) := rfl

/-- First generator numerator polynomial (before dividing by $9(5 + w^2)^2$). -/
@[expose]
def family3Point1NumX {K : Type*} [CommRing K] (w : K) : K :=
  -((-5 + w) ^ 2 * (-2 + w) * (4 + w) * (25 + w) ^ 2 * (31 - 4 * w + w ^ 2) ^ 2 *
    (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4))

/-- First generator $y$-numerator polynomial (before dividing by $27(5 + w^2)^3$). -/
@[expose]
def family3Point1NumY {K : Type*} [CommRing K] (w : K) : K :=
  4 * (-5 + w) ^ 2 * (-2 + w) ^ 2 * (4 + w) ^ 2 * (25 + w) ^ 2 * (31 - 4 * w + w ^ 2) ^ 2 *
    (100 - 10 * w + 7 * w ^ 2) ^ 2 * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) ^ 2

/-- First generator $x$-coordinate $x_1(w)$ (Section 3.2.3). -/
@[expose]
def family3Point1X {K : Type*} [Field K] (w : K) : K :=
  family3Point1NumX w / (9 * (5 + w ^ 2) ^ 2)

/-- Expanded formula for `family3Point1X`. -/
theorem family3Point1X_def {K : Type*} [Field K] (w : K) :
    family3Point1X w =
      -((-5 + w) ^ 2 * (-2 + w) * (4 + w) * (25 + w) ^ 2 * (31 - 4 * w + w ^ 2) ^ 2 *
        (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4)) /
      (9 * (5 + w ^ 2) ^ 2) := rfl

/-- First generator $y$-coordinate $y_1(w)$. -/
@[expose]
def family3Point1Y {K : Type*} [Field K] (w : K) : K :=
  family3Point1NumY w / (27 * (5 + w ^ 2) ^ 3)

/-- Second generator $x$-coordinate $x_2(w)$ (Section 3.2.3). -/
@[expose]
def family3Point2X {K : Type*} [CommRing K] (w : K) : K :=
  3 * (-2 + w) * (4 + w) * (100 - 10 * w + 7 * w ^ 2) *
    (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) ^ 2

/-- Unfolding lemma for `family3Point2X`. -/
theorem family3Point2X_def {K : Type*} [CommRing K] (w : K) :
    family3Point2X w = 3 * (-2 + w) * (4 + w) * (100 - 10 * w + 7 * w ^ 2) *
      (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) ^ 2 := rfl

/-- Second generator $y$-coordinate $y_2(w)$. -/
@[expose]
def family3Point2Y {K : Type*} [CommRing K] (w : K) : K :=
  3 * (-2 + w) ^ 2 * (4 + w) ^ 2 * (100 - 10 * w + 7 * w ^ 2) ^ 2 *
    (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) ^ 2 * (70 - 10 * w + w ^ 2)

/-- Third generator $x$-coordinate $x_3(w)$ (Section 3.2.3). -/
@[expose]
def family3Point3X {K : Type*} [CommRing K] (w : K) : K :=
  (31 - 4 * w + w ^ 2) ^ 2 * (100 - 10 * w + 7 * w ^ 2) ^ 2 *
    (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4)

/-- Unfolding lemma for `family3Point3X`. -/
theorem family3Point3X_def {K : Type*} [CommRing K] (w : K) :
    family3Point3X w = (31 - 4 * w + w ^ 2) ^ 2 * (100 - 10 * w + 7 * w ^ 2) ^ 2 *
      (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) := rfl

/-- Third generator $y$-coordinate $y_3(w)$. -/
@[expose]
def family3Point3Y {K : Type*} [CommRing K] (w : K) : K :=
  4 * (31 - 4 * w + w ^ 2) ^ 2 * (100 - 10 * w + 7 * w ^ 2) ^ 2 *
    (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) ^ 2 * (5 + 13 * w - w ^ 2)

/-- All three explicit points lie on `family3Curve w` whenever $5 + w^2 \neq 0$
(over any field of characteristic $0$). -/
theorem family3_equations {K : Type*} [Field K] [CharZero K] (w : K) (hw : 5 + w ^ 2 ≠ 0) :
    (family3Curve w).toAffine.Equation (family3Point1X w) (family3Point1Y w) ∧
      (family3Curve w).toAffine.Equation (family3Point2X w) (family3Point2Y w) ∧
      (family3Curve w).toAffine.Equation (family3Point3X w) (family3Point3Y w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [family3Curve, equation_twistCurve_iff, family3Param, family3Point1X, family3Point1Y,
      family3Point1NumX, family3Point1NumY]
    have h3 : (3 : K) ≠ 0 := by norm_num
    field_simp [hw, h3]
    ring
  · rw [family3Curve, equation_twistCurve_iff, family3Param, family3Point2X, family3Point2Y]
    ring
  · rw [family3Curve, equation_twistCurve_iff, family3Param, family3Point3X, family3Point3Y]
    ring

/-- Verification of the Section 3.2.3 substitution $u = -\frac{70 - 10w + w^2}{3(5 + w^2)}$:
clearing denominators recovers `family3Param w` up to a square factor. -/
theorem family3_substitution_identity {K : Type*} [Field K] [CharZero K] (w : K)
    (hw : 5 + w ^ 2 ≠ 0) :
    let u : K := -(70 - 10 * w + w ^ 2) / (3 * (5 + w ^ 2))
    family2Param u * (9 * (5 + w ^ 2) ^ 2) ^ 3 = 625 * family3Param w := by
  intro u
  dsimp only [u, family2Param, family3Param]
  have h3 : (3 : K) ≠ 0 := by norm_num
  field_simp [hw, h3]
  ring

/-- The three quadratic/quartic factors of `family3Param w` are strictly positive for all
$w \in \mathbb{Q}$, so `family3Param w > 0` for every $w > 5$ (infinitely many $2\pi/3$ twists). -/
theorem family3Param_pos_of_gt_five {w : ℚ} (hw : 5 < w) : 0 < family3Param w := by
  rw [family3Param]
  have hq1 : 0 < 31 - 4 * w + w ^ 2 := by nlinarith [sq_nonneg (w - 2)]
  have hq2 : 0 < 100 - 10 * w + 7 * w ^ 2 := by nlinarith [sq_nonneg (7 * w - 5)]
  have hq4 : 0 < 1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4 := by
    have hcert : 1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4 =
        2 * (w ^ 2 - w + 11) ^ 2 + 20 * (w - 59 / 10) ^ 2 + 868 / 10 := by ring
    rw [hcert]
    positivity
  have h1 : 0 < -5 + w := by linarith
  have h2 : 0 < -2 + w := by linarith
  have h3 : 0 < 4 + w := by linarith
  have h4 : 0 < 25 + w := by linarith
  positivity

/-- For every rational $w$ with $2 < w < 5$, `family3Param w < 0`, yielding infinitely many
$\pi/3$-congruent number twists in the same Section 3.2.3 family (`main.tex:382`). -/
theorem family3Param_neg_of_Ioo {w : ℚ} (hw1 : 2 < w) (hw2 : w < 5) : family3Param w < 0 := by
  rw [family3Param]
  have hq1 : 0 < 31 - 4 * w + w ^ 2 := by nlinarith [sq_nonneg (w - 2)]
  have hq2 : 0 < 100 - 10 * w + 7 * w ^ 2 := by nlinarith [sq_nonneg (7 * w - 5)]
  have hq4 : 0 < 1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4 := by
    have hcert : 1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4 =
        2 * (w ^ 2 - w + 11) ^ 2 + 20 * (w - 59 / 10) ^ 2 + 868 / 10 := by ring
    rw [hcert]; positivity
  have h1 : -5 + w < 0 := by linarith
  have h2 : 0 < -2 + w := by linarith
  have h3 : 0 < 4 + w := by linarith
  have h4 : 0 < 25 + w := by linarith
  have hpos : 0 < (-2 + w) * (4 + w) * (25 + w) * (31 - 4 * w + w ^ 2) *
      (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4) := by
    positivity
  have hmul : (-5 + w) * ((-2 + w) * (4 + w) * (25 + w) * (31 - 4 * w + w ^ 2) *
      (100 - 10 * w + 7 * w ^ 2) * (1025 - 280 * w + 66 * w ^ 2 - 4 * w ^ 3 + 2 * w ^ 4)) < 0 :=
    mul_neg_of_neg_of_pos h1 hpos
  linarith

/-- The three specialized points $P_1 = (-2873/81, 1562912/729)$, $P_2 = (867, 13872)$,
$P_3 = (2873/4, 48841/8)$ on $E_{221, 2\pi/3}$ obtained at $w = 10$ (Section 3.2.3,
`main.tex:374–379`). -/
@[expose]
def family3PointsAt10 : Fin 3 → (curve 2 (-1) 221).toAffine.Point :=
  ![.some (-2873 / 81) (1562912 / 729)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some 867 13872
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num)),
    .some (2873 / 4) (48841 / 8)
      (nonsingular_curve_of_equation isRationalCosine_twoPiDivThree (by norm_num) (by norm_num))]

/-- Specialization at $w = 10$ scales to $E_{221, 2\pi/3}$ with the exact three listed points
`family3PointsAt10` $\mathbb{Z}$-linearly independent of infinite order and
$3 \le r_{2\pi/3}(221) \le s_{2\pi/3}(221)$. -/
theorem rank_bound_family3_at_10 :
    family3Param (10 : ℚ) = 221 * 343000 ^ 2 ∧
      LinearIndependent ℤ family3PointsAt10 ∧
      (∀ j : Fin 3, ¬ IsOfFinAddOrder (family3PointsAt10 j)) ∧
      3 ≤ mordellWeilRank 2 (-1) 221 ∧
      3 ≤ selmerRank isRationalCosine_twoPiDivThree (by norm_num : 0 < 221) := by
  refine ⟨by simp [family3Param]; norm_num, ?_⟩
  have hn : 0 < 221 := by norm_num
  have h1 : (curve 2 (-1) 221).toAffine.Nonsingular (-2873 / 81) (1562912 / 729) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h2 : (curve 2 (-1) 221).toAffine.Nonsingular 867 13872 :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  have h3 : (curve 2 (-1) 221).toAffine.Nonsingular (2873 / 4) (48841 / 8) :=
    nonsingular_curve_of_equation isRationalCosine_twoPiDivThree hn (by norm_num)
  let φ : Fin 5 → ((curve 2 (-1) 221).toAffine.M →* Multiplicative (ZMod 2)) :=
    ![zeroSignChar 2 (-1) 221, zeroPrimeChar 2 (-1) 221 3, zeroPrimeChar 2 (-1) 221 13,
      posPrimeChar 2 (-1) 221 13, zeroPrimeChar 2 (-1) 221 17]
  let A : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
    !![1, 1, 0, 1, 0; 0, 1, 1, 0, 1; 1, 0, 0, 1, 1; 0, 1, 0, 0, 0; 0, 0, 0, 1, 1]
  let B : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
    !![0, 0, 1, 0, 1; 0, 0, 0, 1, 0; 1, 1, 1, 0, 0; 1, 0, 1, 1, 1; 1, 0, 1, 1, 0]
  exact rank_and_linearIndependent_of_zmod2_matrix isRationalCosine_twoPiDivThree hn
    family3PointsAt10 φ A B
    (fun l ↦ by fin_cases l <;> [exact eval_tor0_zsign_pf hn; exact eval_tor0_zp_pf hn 1 1;
      exact eval_tor0_zp_pf hn 0 3; exact eval_tor0_pp_pf hn 1 51; exact eval_tor0_zp_pf hn 0 3])
    (fun l ↦ by fin_cases l <;> [exact eval_torPos_zsign_pf hn; exact eval_torPos_zp_pf hn 1 221;
      exact eval_torPos_zp_pf hn 1 51; exact eval_torPos_pp_pf hn 0 12;
      exact eval_torPos_zp_pf hn 1 39])
    (fun j l ↦ by
      fin_cases j
      · fin_cases l <;> [exact eval_zsign_neg_pf hn h1; exact eval_zp_div_pf hn h1 0 (-2873) 4 1;
          exact eval_zp_div_pf hn h1 2 (-17) 0 81; exact eval_pp_div_pf hn h1 1 (-4352) 0 81;
          exact eval_zp_div_pf hn h1 1 (-169) 0 81]
      · fin_cases l <;> [exact eval_zsign_nonneg_pf hn h2; exact eval_zp_div_pf hn h2 1 289 0 1;
          exact eval_zp_div_pf hn h2 0 867 0 1; exact eval_pp_div_pf hn h2 0 204 0 1;
          exact eval_zp_div_pf hn h2 2 3 0 1]
      · fin_cases l <;> [exact eval_zsign_nonneg_pf hn h3; exact eval_zp_div_pf hn h3 0 2873 0 4;
          exact eval_zp_div_pf hn h3 2 17 0 4; exact eval_pp_div_pf hn h3 1 17 0 4;
          exact eval_zp_div_pf hn h3 1 169 0 4])
    (matrix_mul_eq_one_pf A B (by decide))

/-- Generic rank $\ge 3$ over $\mathbb{Q}(w)$ (`RatFunc ℚ`): the three explicit sections of
`family3Curve RatFunc.X` are $\mathbb{Z}$-linearly independent of infinite order, proved
unconditionally by specialization at $(w - 10)$. -/
theorem family3_generic_rank_ge_three [DecidableEq (RatFunc ℚ)] :
    (family3Curve (RatFunc.X : RatFunc ℚ)).IsElliptic ∧
      ∃ P : Fin 3 → (family3Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point,
        LinearIndependent ℤ P ∧ ∀ j : Fin 3, ¬ IsOfFinAddOrder (P j) := by
  let E : WeierstrassCurve ℚ[X] := family3Curve X
  have hΔ : E.Δ.eval (10 : ℚ) ≠ 0 := by
    simp only [E, family3Curve, Δ_twistCurve, family3Param, eval_mul, eval_add, eval_sub,
      eval_pow, eval_X, eval_neg, eval_ofNat]
    norm_num
  have hE_base : E.baseChange (RatFunc ℚ) = family3Curve (RatFunc.X : RatFunc ℚ) := by
    ext <;> simp only [E, family3Curve, twistCurve, family3Param, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_add, map_sub, map_neg,
      map_pow, map_ofNat, RatFunc.algebraMap_X]
  have hEll : (family3Curve (RatFunc.X : RatFunc ℚ)).IsElliptic := by
    apply isElliptic_twistCurve
    intro h0
    have hΔ0 : (E.baseChange (RatFunc ℚ)).Δ = 0 := by
      rw [hE_base, family3Curve, Δ_twistCurve, h0]; ring
    have hΔ_alg : (E.baseChange (RatFunc ℚ)).Δ = algebraMap ℚ[X] (RatFunc ℚ) E.Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [hΔ_alg] at hΔ0
    have hE0 : E.Δ = 0 :=
      FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) (by simpa using hΔ0)
    exact hΔ (by simp [hE0])
  have hw5 : (5 : RatFunc ℚ) + RatFunc.X ^ 2 ≠ 0 := by
    intro h0
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (5 + X ^ 2) = 0 := by
      simpa only [map_add, map_ofNat, map_pow, RatFunc.algebraMap_X] using h0
    have h2 : (5 + X ^ 2 : ℚ[X]) = 0 :=
      FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) (by simpa using h1)
    have h3 := congrArg (Polynomial.eval (0 : ℚ)) h2
    norm_num at h3
  have heqs := family3_equations (RatFunc.X : RatFunc ℚ) hw5
  have hns1 := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heqs.1
  have hns2 := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heqs.2.1
  have hns3 := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heqs.2.2
  let P : Fin 3 → (family3Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point :=
    ![.some _ _ hns1, .some _ _ hns2, .some _ _ hns3]
  refine ⟨hEll, P, ?_⟩
  have hmap : E.map (Polynomial.evalRingHom (10 : ℚ)) = twistCurve (221 * (343000 : ℚ) ^ 2) := by
    ext <;> simp only [E, family3Curve, twistCurve, family3Param, map_a₁, map_a₂, map_a₃,
      map_a₄, map_a₆, Polynomial.coe_evalRingHom, eval_zero, eval_mul, eval_add, eval_sub,
      eval_neg, eval_pow, eval_X, eval_ofNat] <;> norm_num
  have htw221 : twistCurve (221 : ℚ) = curve 2 (-1) 221 := twistCurve_natCast_eq_twoPiDivThree 221
  let cB : (family3Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point ≃+
      (E.baseChange (RatFunc ℚ)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve (RatFunc ℚ) ↦ W.toAffine.Point) hE_base.symm
  let c0 : (E.map (Polynomial.evalRingHom (10 : ℚ))).toAffine.Point ≃+
      (twistCurve (221 * (343000 : ℚ) ^ 2)).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) hmap
  let cfin : (twistCurve (221 : ℚ)).toAffine.Point ≃+ (curve 2 (-1) 221).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve ℚ ↦ W.toAffine.Point) htw221
  let sc343 :=
    (twistCurveScaleEquiv (d := (221 : ℚ)) (by norm_num : (343000 : ℚ) ≠ 0)).toAddMonoidHom
  let F : (family3Curve (RatFunc.X : RatFunc ℚ)).toAffine.Point →+
      (curve 2 (-1) 221).toAffine.Point :=
    cfin.toAddMonoidHom.comp <| sc343.comp <|
      c0.toAddMonoidHom.comp <| (ratFuncSpecializeHom E 10 hΔ).comp cB.toAddMonoidHom
  have hFP : F ∘ P = family3PointsAt10 := by
    funext j
    have : (twistCurve (221 * (343000 : ℚ) ^ 2)).IsElliptic := isElliptic_twistCurve (by norm_num)
    have : (twistCurve (221 : ℚ)).IsElliptic := isElliptic_twistCurve (by norm_num)
    fin_cases j
    · let qx : ℚ[X] := 9 * (5 + X ^ 2) ^ 2
      let qy : ℚ[X] := 27 * (5 + X ^ 2) ^ 3
      have hqx : qx.eval (10 : ℚ) ≠ 0 := by simp [qx]; norm_num
      have hqy : qy.eval (10 : ℚ) ≠ 0 := by simp [qy]; norm_num
      have hnsM : (E.map (Polynomial.evalRingHom (10 : ℚ))).toAffine.Nonsingular
          ((family3Point1NumX X).eval (10 : ℚ) / qx.eval 10)
          ((family3Point1NumY X).eval (10 : ℚ) / qy.eval 10) := by
        rw [hmap]
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
          rw [equation_twistCurve_iff]
          simp [family3Point1NumX, family3Point1NumY, qx, qy]; norm_num)
      have hnsTw : (twistCurve (221 * (343000 : ℚ) ^ 2)).toAffine.Nonsingular
          ((-2873 / 81) * 343000 ^ 2) ((1562912 / 729) * 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      have hns221 : (twistCurve (221 : ℚ)).toAffine.Nonsingular
          (((-2873 / 81) * 343000 ^ 2) / 343000 ^ 2)
          (((1562912 / 729) * 343000 ^ 3) / 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      change F (.some (family3Point1X RatFunc.X) (family3Point1Y RatFunc.X) hns1) =
        .some (-2873 / 81) (1562912 / 729) _
      simp only [F, sc343, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cB]
      rw [addEquiv_cast_some hE_base.symm hns1]
      have harg : WeierstrassCurve.Affine.Point.some (family3Point1X RatFunc.X)
          (family3Point1Y RatFunc.X) (hE_base.symm ▸ hns1) =
        .some (algebraMap ℚ[X] (RatFunc ℚ) (family3Point1NumX X) / algebraMap ℚ[X] (RatFunc ℚ) qx)
          (algebraMap ℚ[X] (RatFunc ℚ) (family3Point1NumY X) / algebraMap ℚ[X] (RatFunc ℚ) qy)
          (by convert hE_base.symm ▸ hns1 using 1 <;>
            simp only [family3Point1X, family3Point1Y, family3Point1NumX, family3Point1NumY,
              qx, qy, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
              RatFunc.algebraMap_X]) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor <;> simp only [family3Point1X, family3Point1Y, family3Point1NumX,
          family3Point1NumY, qx, qy, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
          RatFunc.algebraMap_X]
      rw [harg, ratFuncSpecializeHom_some_div E 10 hΔ _ qx _ qy hqx hqy _ hnsM]
      dsimp only [c0]
      rw [addEquiv_cast_some hmap hnsM]
      have h0 : WeierstrassCurve.Affine.Point.some
          ((family3Point1NumX X).eval 10 / qx.eval 10)
          ((family3Point1NumY X).eval 10 / qy.eval 10) (hmap ▸ hnsM) =
        .some ((-2873 / 81) * 343000 ^ 2) ((1562912 / 729) * 343000 ^ 3) hnsTw := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq, family3Point1NumX,
          family3Point1NumY, qx, qy]
        constructor <;> norm_num
      rw [h0, twistCurveScaleEquiv_some (by norm_num : (343000 : ℚ) ≠ 0) hnsTw hns221]
      dsimp only [cfin]
      rw [addEquiv_cast_some htw221 hns221]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num
    · have hnsM : (E.map (Polynomial.evalRingHom (10 : ℚ))).toAffine.Nonsingular
          ((family3Point2X X).eval (10 : ℚ) / (1 : ℚ[X]).eval 10)
          ((family3Point2Y X).eval (10 : ℚ) / (1 : ℚ[X]).eval 10) := by
        rw [hmap]
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
          rw [equation_twistCurve_iff]; simp [family3Point2X, family3Point2Y]; norm_num)
      have hnsTw : (twistCurve (221 * (343000 : ℚ) ^ 2)).toAffine.Nonsingular
          (867 * 343000 ^ 2) (13872 * 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      have hns221 : (twistCurve (221 : ℚ)).toAffine.Nonsingular
          ((867 * 343000 ^ 2) / 343000 ^ 2) ((13872 * 343000 ^ 3) / 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      change F (.some (family3Point2X RatFunc.X) (family3Point2Y RatFunc.X) hns2) =
        .some 867 13872 _
      simp only [F, sc343, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cB]
      rw [addEquiv_cast_some hE_base.symm hns2]
      have harg : WeierstrassCurve.Affine.Point.some (family3Point2X RatFunc.X)
          (family3Point2Y RatFunc.X) (hE_base.symm ▸ hns2) =
        .some (algebraMap ℚ[X] (RatFunc ℚ) (family3Point2X X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (algebraMap ℚ[X] (RatFunc ℚ) (family3Point2Y X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (by convert hE_base.symm ▸ hns2 using 1 <;>
            simp only [family3Point2X, family3Point2Y, map_one, div_one, map_mul, map_add, map_sub,
              map_neg, map_pow, map_ofNat, RatFunc.algebraMap_X]) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor <;> simp only [family3Point2X, family3Point2Y, map_one, div_one, map_mul,
          map_add, map_sub, map_neg, map_pow, map_ofNat, RatFunc.algebraMap_X]
      rw [harg, ratFuncSpecializeHom_some_div E 10 hΔ _ 1 _ 1 (by simp) (by simp) _ hnsM]
      dsimp only [c0]
      rw [addEquiv_cast_some hmap hnsM]
      have h0 : WeierstrassCurve.Affine.Point.some
          ((family3Point2X X).eval 10 / (1 : ℚ[X]).eval 10)
          ((family3Point2Y X).eval 10 / (1 : ℚ[X]).eval 10) (hmap ▸ hnsM) =
        .some (867 * 343000 ^ 2) (13872 * 343000 ^ 3) hnsTw := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq, family3Point2X, family3Point2Y]
        constructor <;> norm_num
      rw [h0, twistCurveScaleEquiv_some (by norm_num : (343000 : ℚ) ≠ 0) hnsTw hns221]
      dsimp only [cfin]
      rw [addEquiv_cast_some htw221 hns221]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num
    · have hnsM : (E.map (Polynomial.evalRingHom (10 : ℚ))).toAffine.Nonsingular
          ((family3Point3X X).eval (10 : ℚ) / (1 : ℚ[X]).eval 10)
          ((family3Point3Y X).eval (10 : ℚ) / (1 : ℚ[X]).eval 10) := by
        rw [hmap]
        exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
          rw [equation_twistCurve_iff]; simp [family3Point3X, family3Point3Y]; norm_num)
      have hnsTw : (twistCurve (221 * (343000 : ℚ) ^ 2)).toAffine.Nonsingular
          ((2873 / 4) * 343000 ^ 2) ((48841 / 8) * 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      have hns221 : (twistCurve (221 : ℚ)).toAffine.Nonsingular
          (((2873 / 4) * 343000 ^ 2) / 343000 ^ 2)
          (((48841 / 8) * 343000 ^ 3) / 343000 ^ 3) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (by rw [equation_twistCurve_iff]; norm_num)
      change F (.some (family3Point3X RatFunc.X) (family3Point3Y RatFunc.X) hns3) =
        .some (2873 / 4) (48841 / 8) _
      simp only [F, sc343, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cB]
      rw [addEquiv_cast_some hE_base.symm hns3]
      have harg : WeierstrassCurve.Affine.Point.some (family3Point3X RatFunc.X)
          (family3Point3Y RatFunc.X) (hE_base.symm ▸ hns3) =
        .some (algebraMap ℚ[X] (RatFunc ℚ) (family3Point3X X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (algebraMap ℚ[X] (RatFunc ℚ) (family3Point3Y X) / algebraMap ℚ[X] (RatFunc ℚ) 1)
          (by convert hE_base.symm ▸ hns3 using 1 <;>
            simp only [family3Point3X, family3Point3Y, map_one, div_one, map_mul, map_add, map_sub,
              map_pow, map_ofNat, RatFunc.algebraMap_X]) := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        constructor <;> simp only [family3Point3X, family3Point3Y, map_one, div_one, map_mul,
          map_add, map_sub, map_pow, map_ofNat, RatFunc.algebraMap_X]
      rw [harg, ratFuncSpecializeHom_some_div E 10 hΔ _ 1 _ 1 (by simp) (by simp) _ hnsM]
      dsimp only [c0]
      rw [addEquiv_cast_some hmap hnsM]
      have h0 : WeierstrassCurve.Affine.Point.some
          ((family3Point3X X).eval 10 / (1 : ℚ[X]).eval 10)
          ((family3Point3Y X).eval 10 / (1 : ℚ[X]).eval 10) (hmap ▸ hnsM) =
        .some ((2873 / 4) * 343000 ^ 2) ((48841 / 8) * 343000 ^ 3) hnsTw := by
        simp only [WeierstrassCurve.Affine.Point.some.injEq, family3Point3X, family3Point3Y]
        constructor <;> norm_num
      rw [h0, twistCurveScaleEquiv_some (by norm_num : (343000 : ℚ) ≠ 0) hnsTw hns221]
      dsimp only [cfin]
      rw [addEquiv_cast_some htw221 hns221]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> norm_num
  exact linearIndependent_and_infiniteOrder_of_addMonoidHom F P
    (hFP ▸ rank_bound_family3_at_10.2.1)

end FamilyRankThree

end Papers.arxiv_1102_4291

end
