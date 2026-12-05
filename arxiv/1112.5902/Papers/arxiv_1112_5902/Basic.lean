module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Açikgöz, Feng Qi,
   Hassan Jolany, "A note on the modified q-Genocchi numbers and polynomials with weight
   (\alpha,\beta) and their interpolation function at negative integers", arXiv:1112.5902,
   https://arxiv.org/abs/1112.5902. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.QVolkenborn

/-!
# Modified $q$-Genocchi Numbers and Polynomials with Weight $(\alpha, \beta)$: Foundations

This module formalizes Sections 1–2 of Serkan Araci, Mehmet Açikgöz, Feng Qi, and Hassan Jolany,
*"A note on the modified $q$-Genocchi numbers and polynomials with weight $(\alpha, \beta)$ and
their interpolation function at negative integers"* (`arXiv:1112.5902`), in Lean with standard
axioms on top of Kim's fermionic $p$-adic $q$-integral and $p$-adic analytic $q$-powers and
$q$-brackets.

## Main declarations

- `Papers.arxiv_1112_5902.norm_pow_sub_one_lt_one`, `Papers.arxiv_1112_5902.padicWeightNegPow`,
  `Papers.arxiv_1112_5902.fermionicQIntegral_weight_eq`,
  `Papers.arxiv_1112_5902.fermionicQIntegral_weight_shift_add_natCast`: unit-ball power closure,
  $p$-adic weight $x \mapsto q^{-\beta x}$, reduction of $I_{-q^\beta}(q^{-\beta x} f(x))$ to
  $\frac{1 + q^\beta}{2} I_{-1}(f)$, and $n$-step alternating shift identities.
- `Papers.arxiv_1112_5902.padicModifiedQGenocchi`,
  `Papers.arxiv_1112_5902.modifiedQGenocchi`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchi_succ_div_eq`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchi_eq_modifiedQGenocchi`: $p$-adic Witt-type
  integral definition and closed-form binomial/Euler-specialization expressions for
  $g_{n,q}^{(\alpha,\beta)}$, plus $(\alpha,\beta) = (1,1)$ specialization to
  `Papers.arxiv_1112_5902.padicModifiedQEuler` and its umbral recurrence.
- `Papers.arxiv_1112_5902.padicModifiedQGenocchiPoly`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchiPolyInt`,
  `Papers.arxiv_1112_5902.realModifiedQGenocchiPoly`,
  `Papers.arxiv_1112_5902.padicModifiedQGenocchiPoly_succ_div_eq`: $p$-adic and real-valued
  modified $q$-Genocchi polynomials $g_{n,q}^{(\alpha,\beta)}(x)$ and closed-form formulas (with
  $\mathbb{Q}_3$ non-vacuity and sharpness witnesses).

## Source correspondence

- Section 1: `padicModifiedQEuler`, `padicModifiedQEuler_zero`, `padicModifiedQEuler_umbral`
  (corrected sign in the umbral recurrence).
- Section 2 (weight-reduction lemma and alternating shift identities):
  `fermionicQIntegral_weight_eq`, `fermionicQIntegral_weight_shift_add`,
  `fermionicQIntegral_weight_shift_add_natCast`,
  `fermionicQIntegral_weight_shift_add_natCast_of_one_le`.
- Section 2 (modified $q$-Genocchi numbers and polynomials and Witt formulas):
  `padicModifiedQGenocchi`, `modifiedQGenocchi`, `padicModifiedQGenocchi_succ_div_eq`,
  `padicModifiedQGenocchi_eq_modifiedQGenocchi`, `padicModifiedQGenocchiPoly`,
  `padicModifiedQGenocchiPolyInt`, `realModifiedQGenocchiPoly`,
  `padicModifiedQGenocchiPoly_succ_div_eq`.

## Formalization Notes

- **Umbral recurrence for modified $q$-Euler numbers**: the paper prints
  $(q\varepsilon + 1)^k - \varepsilon_{k,q} = \delta_{k,0} [2]_q$, whereas the integral
  $\varepsilon_{n,q} = \int_{\mathbb{Z}_p} q^{-t}[t]_q^n\,\mathrm{d}\mu_{-q}(t)$ satisfies
  $(q\varepsilon + 1)^k + \varepsilon_{k,q} = \delta_{k,0} [2]_q$ (proved in
  `padicModifiedQEuler_umbral`, with a $\mathbb{Q}_3$ counterexample in
  `padicModifiedQEuler_three_four_witness`).
- **Divergent alternating sums**: the infinite alternating sums
  $\sum_{m=0}^\infty (-1)^m [m]_{q^\alpha}^n$ diverge $p$-adically (since
  $\lVert [m]_{q^\alpha} \rVert \not\to 0$); the finite-binomial and Witt integral formulas hold
  cleanly and are used here.
-/

@[expose] public section

open Filter Topology Finset
open scoped Nat

namespace Papers.arxiv_1112_5902

section UltrametricHelpers

private lemma norm_padicQPow_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {u : K} (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]) : ‖PadicInt.padicQPow p u hu x‖ ≤ 1 := by
  rw [PadicInt.padicQPow_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hu.le)

/-- Norm bound `‖PadicInt.padicQBracket p u hu x‖ ≤ 1` for all `x : ℤ_[p]`. -/
theorem norm_padicQBracket_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {u : K} (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]) : ‖PadicInt.padicQBracket p u hu x‖ ≤ 1 := by
  rw [PadicInt.padicQBracket_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hu.le)

/-- Natural-power closure of the open unit ball around `1` in an ultrametric normed field. -/
theorem norm_pow_sub_one_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] {u : K}
    (hu : ‖u - 1‖ < 1) (m : ℕ) : ‖u ^ m - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu m

private lemma two_ne_zero_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] : (2 : K) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)

private lemma natCast_succ_ne_zero_of_padic {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℕ) : (m + 1 : K) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact_mod_cast Nat.succ_ne_zero m

end UltrametricHelpers

/-! ### 1. Continuous weight function and weight-reduction lemma -/

section WeightReduction

/-- Continuous $p$-adic exponential weight $x \mapsto q^{-\beta x} = (q^\beta)^{-x}$ in
`C(ℤ_[p], K)` for $\lVert q - 1 \rVert < 1$ and $\beta \in \mathbb{N}$. -/
noncomputable def padicWeightNegPow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β : ℕ) : C(ℤ_[p], K) :=
  PadicInt.padicQPow p (q ^ β)⁻¹ (PadicInt.norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq β))

/-- Definitional unfolding of `padicWeightNegPow`. -/
theorem padicWeightNegPow_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β : ℕ) :
    padicWeightNegPow p q hq β =
      PadicInt.padicQPow p (q ^ β)⁻¹
        (PadicInt.norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq β)) := rfl

/-- Evaluation of `padicWeightNegPow` at `0 : ℤ_[p]` is `1`. -/
@[simp, grind =]
theorem padicWeightNegPow_zero {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β : ℕ) : padicWeightNegPow p q hq β 0 = 1 :=
  PadicInt.padicQPow_zero _ _

/-- Evaluation of `padicWeightNegPow` at a natural number `n : ℕ` equals `((q ^ β)⁻¹) ^ n`. -/
@[simp, grind =]
theorem padicWeightNegPow_natCast {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β n : ℕ) : padicWeightNegPow p q hq β (n : ℤ_[p]) = ((q ^ β)⁻¹) ^ n :=
  PadicInt.padicQPow_natCast _ _ n

/-- Inversion law: `padicWeightNegPow p q hq β x = (PadicInt.padicQPow p (q ^ β) hqβ x)⁻¹`. -/
theorem padicWeightNegPow_eq_inv_padicQPow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1)
    (β : ℕ) {hqβ : ‖q ^ β - 1‖ < 1} (x : ℤ_[p]) :
    padicWeightNegPow p q hq β x = (PadicInt.padicQPow p (q ^ β) hqβ x)⁻¹ :=
  PadicInt.padicQPow_inv hqβ x

/-- Additive-to-multiplicative law for `padicWeightNegPow`. -/
theorem padicWeightNegPow_add {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β : ℕ) (x y : ℤ_[p]) :
    padicWeightNegPow p q hq β (x + y) =
      padicWeightNegPow p q hq β x * padicWeightNegPow p q hq β y :=
  PadicInt.padicQPow_add _ _ x y

/-- At `β = 0`, `padicWeightNegPow` is identically `1`. -/
@[simp, grind =]
theorem padicWeightNegPow_zero_beta {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (x : ℤ_[p]) : padicWeightNegPow p q hq 0 x = 1 := by
  simp [padicWeightNegPow_def]

/-- Norm bound `‖padicWeightNegPow p q hq β x‖ ≤ 1` for all `x : ℤ_[p]`. -/
theorem norm_padicWeightNegPow_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1)
    (β : ℕ) (x : ℤ_[p]) : ‖padicWeightNegPow p q hq β x‖ ≤ 1 :=
  norm_padicQPow_le_one _ x

/-- **Weight-reduction lemma**: for odd `p ≠ 2`, `‖q - 1‖ < 1`, `β : ℕ`, and `f : C(ℤ_[p], E)`,
`I_{-q^β}(q^{-β x} • f(x)) = ((1 + q ^ β) / 2) • I_{-1}(f)`. -/
theorem fermionicQIntegral_weight_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] {q : K}
    (hq : ‖q - 1‖ < 1) (β : ℕ)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β)
    (f : C(ℤ_[p], E)) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x • f x,
          (padicWeightNegPow p q hq β).continuous.smul f.continuous⟩ =
      ((1 + q ^ β) / 2) • PadicInt.fermionicIntegral p hp2 (K := K) f := by
  let wf : C(ℤ_[p], E) :=
    ⟨fun x ↦ padicWeightNegPow p q hq β x • f x,
      (padicWeightNegPow p q hq β).continuous.smul f.continuous⟩
  have hqβ_ne : q ^ β ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hqβ
  have h2 : (1 + 1 : K) ≠ 0 := by
    rw [one_add_one_eq_two]
    exact two_ne_zero_of_ne_two hp2
  have hlim_q := PadicInt.tendsto_fermionicQSum hp2 hqβ wf
  have hcoeff :
      Tendsto (fun N : ℕ ↦ (1 + q ^ β) / (1 + (q ^ β) ^ (p ^ N))) atTop
        (𝓝 ((1 + q ^ β) / (1 + 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (PadicInt.tendsto_pow_pow_prime hqβ)) h2
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦ ((1 + q ^ β) / (1 + (q ^ β) ^ (p ^ N))) •
          ∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]))
        atTop (𝓝 (((1 + q ^ β) / 2) • PadicInt.fermionicIntegral p hp2 (K := K) f)) := by
    rw [← one_add_one_eq_two]
    exact hcoeff.smul (PadicInt.tendsto_fermionicSum hp2 (K := K) f)
  have hcongr : ∀ N : ℕ, PadicInt.fermionicQSum p (q ^ β) wf N =
      ((1 + q ^ β) / (1 + (q ^ β) ^ (p ^ N))) •
        ∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]) := fun N ↦ by
    rw [PadicInt.fermionicQSum_def]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [wf, ContinuousMap.coe_mk, padicWeightNegPow_natCast, smul_smul]
    congr 1
    rw [neg_eq_neg_one_mul (q ^ β), mul_pow, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hqβ_ne, one_pow, mul_one]
  exact tendsto_nhds_unique hlim_q (hlim_rhs.congr fun N ↦ (hcongr N).symm)

/-- Scalar multiplication (`*`) specialization of `fermionicQIntegral_weight_eq` for `E = K`. -/
theorem fermionicQIntegral_weight_mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) (β : ℕ)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β)
    (f : C(ℤ_[p], K)) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x * f x,
          (padicWeightNegPow p q hq β).continuous.mul f.continuous⟩ =
      ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) f := by
  simpa only [smul_eq_mul] using fermionicQIntegral_weight_eq hp2 hq β hqβ f

end WeightReduction

/-! ### 2. Alternating shift identities for weighted fermionic integrals (Lemma 1 & eq. (34)) -/

section ShiftIdentities

private lemma qInt_two_eq_one_add {A : Type*} [Ring A] (u : A) :
    QAnalogue.qInt u 2 = 1 + u := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

/-- One-step weighted alternating shift identity:
`I_{-q^β}(q^{-β x} • f(x + 1)) + I_{-q^β}(q^{-β x} • f(x)) = [2]_{q^β} • f 0`. -/
theorem fermionicQIntegral_weight_shift_add {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] {q : K}
    (hq : ‖q - 1‖ < 1) (β : ℕ)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β)
    (f : C(ℤ_[p], E)) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x • f (x + 1),
            (padicWeightNegPow p q hq β).continuous.smul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ +
        PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x • f x,
            (padicWeightNegPow p q hq β).continuous.smul f.continuous⟩ =
      QAnalogue.qInt (q ^ β) 2 • f 0 := by
  let f₁ : C(ℤ_[p], E) := f.comp ⟨fun x ↦ x + 1, by fun_prop⟩
  have h1 : PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x • f (x + 1),
          (padicWeightNegPow p q hq β).continuous.smul
            (f.continuous.comp (continuous_id.add continuous_const))⟩ =
      ((1 + q ^ β) / 2) • PadicInt.fermionicIntegral p hp2 (K := K) f₁ :=
    (congrArg (PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ)
      (ContinuousMap.ext fun _ ↦ rfl)).trans (fermionicQIntegral_weight_eq hp2 hq β hqβ f₁)
  have h0 := fermionicQIntegral_weight_eq hp2 hq β hqβ f
  rw [h1, h0, ← smul_add, PadicInt.fermionicIntegral_shift_add hp2 f, smul_smul,
    div_mul_cancel₀ _ (two_ne_zero_of_ne_two hp2), qInt_two_eq_one_add]

/-- Iterated $n$-step weighted alternating shift identity (valid for all $n \in \mathbb{N}$ using
integer exponents):
`I_{-q^β}(q^{-β x} • f(x + n)) + (-1)^{(n : ℤ) - 1} • I_{-q^β}(q^{-β x} • f(x)) =`
`[2]_{q^β} • ∑ l ∈ Finset.range n, (-1)^{(n : ℤ) - l - 1} • f l`. -/
theorem fermionicQIntegral_weight_shift_add_natCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {q : K} (hq : ‖q - 1‖ < 1) (β : ℕ)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β)
    (f : C(ℤ_[p], E)) (n : ℕ) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x • f (x + (n : ℤ_[p])),
            (padicWeightNegPow p q hq β).continuous.smul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ +
        (-1 : K) ^ ((n : ℤ) - 1) •
          PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
            ⟨fun x ↦ padicWeightNegPow p q hq β x • f x,
              (padicWeightNegPow p q hq β).continuous.smul f.continuous⟩ =
      QAnalogue.qInt (q ^ β) 2 •
        ∑ l ∈ Finset.range n, (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) • f (l : ℤ_[p]) := by
  let fn : C(ℤ_[p], E) := f.comp ⟨fun x ↦ x + (n : ℤ_[p]), by fun_prop⟩
  have hn : PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x • f (x + (n : ℤ_[p])),
          (padicWeightNegPow p q hq β).continuous.smul
            (f.continuous.comp (continuous_id.add continuous_const))⟩ =
      ((1 + q ^ β) / 2) • PadicInt.fermionicIntegral p hp2 (K := K) fn :=
    (congrArg (PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ)
      (ContinuousMap.ext fun _ ↦ rfl)).trans (fermionicQIntegral_weight_eq hp2 hq β hqβ fn)
  have h0 := fermionicQIntegral_weight_eq hp2 hq β hqβ f
  rw [hn, h0, smul_comm ((-1 : K) ^ ((n : ℤ) - 1)), ← smul_add]
  have hneg := congrArg (((-1 : K) ^ n) • ·)
    (PadicInt.fermionicIntegral_add_natCast hp2 (K := K) f n)
  have hnn : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsub1 : -((-1 : K) ^ n) = (-1 : K) ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast (-1 : K) n, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; norm_num
  have hsum : ∑ l ∈ Finset.range n, (-1 : K) ^ n • ((-1 : K) ^ l • f (l : ℤ_[p])) =
      -(∑ l ∈ Finset.range n, (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) • f (l : ℤ_[p])) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, ← neg_smul]; congr 1
    have hinv : (-1 : K) ^ (l : ℤ) = ((-1 : K) ^ (l : ℤ))⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num)
    rw [← zpow_natCast (-1 : K) n, ← zpow_natCast (-1 : K) l, sub_eq_add_neg, sub_eq_add_neg,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg, ← hinv]; norm_num
  rw [smul_add, smul_smul, hnn, one_smul, smul_comm ((-1 : K) ^ n) (2 : K), Finset.smul_sum, hsum,
    smul_neg] at hneg
  have heq : PadicInt.fermionicIntegral p hp2 (K := K) fn +
      (-1 : K) ^ ((n : ℤ) - 1) • PadicInt.fermionicIntegral p hp2 (K := K) f =
      (2 : K) • ∑ l ∈ Finset.range n, (-1 : K) ^ ((n : ℤ) - (l : ℤ) - 1) • f (l : ℤ_[p]) := by
    rw [← hsub1, neg_smul]; exact eq_of_sub_eq_zero (by rw [← hneg]; abel)
  rw [heq, smul_smul, div_mul_cancel₀ _ (two_ne_zero_of_ne_two hp2), qInt_two_eq_one_add]

/-- Natural-exponent form of the iterated $n$-step weighted alternating shift identity for
$n \ge 1$. -/
theorem fermionicQIntegral_weight_shift_add_natCast_of_one_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {q : K} (hq : ‖q - 1‖ < 1) (β : ℕ)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : 1 ≤ n) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
          ⟨fun x ↦ padicWeightNegPow p q hq β x • f (x + (n : ℤ_[p])),
            (padicWeightNegPow p q hq β).continuous.smul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ +
        (-1 : K) ^ (n - 1) •
          PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
            ⟨fun x ↦ padicWeightNegPow p q hq β x • f x,
              (padicWeightNegPow p q hq β).continuous.smul f.continuous⟩ =
      QAnalogue.qInt (q ^ β) 2 •
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - l - 1) • f (l : ℤ_[p]) := by
  have h := fermionicQIntegral_weight_shift_add_natCast hp2 hq β hqβ f n
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  rw [show ((n : ℤ) - (l : ℤ) - 1) = ((n - l - 1 : ℕ) : ℤ) by omega, zpow_natCast]

end ShiftIdentities

/-! ### 3. Modified $q$-Genocchi numbers $g_{n,q}^{(\alpha,\beta)}$ and $q$-Euler numbers -/

section ModifiedQGenocchiNumbers

/-- The $p$-adic modified $q$-Genocchi numbers with weight $(\alpha, \beta)$, defined for odd
$p \neq 2$ and $\lVert q - 1 \rVert < 1$ via the Witt-type fermionic $p$-adic integral:
$g_{0,q}^{(\alpha,\beta)} = 0$ and
$g_{m+1,q}^{(\alpha,\beta)} = (m + 1) \int_{\mathbb{Z}_p} q^{-\beta x} [x]_{q^\alpha}^m\,
\mathrm{d}\mu_{-q^\beta}(x)$. -/
noncomputable def padicModifiedQGenocchi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℕ) : ℕ → K
  | 0 => 0
  | m + 1 =>
    (m + 1 : K) *
      PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
        ⟨fun x ↦ padicWeightNegPow p q hq β x *
            (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) x) ^ m,
          (padicWeightNegPow p q hq β).continuous.mul
            ((PadicInt.padicQBracket p (q ^ α)
              (norm_pow_sub_one_lt_one hq α)).continuous.pow m)⟩

/-- At $n = 0$, the modified $q$-Genocchi number vanishes: $g_{0,q}^{(\alpha,\beta)} = 0$. -/
@[simp, grind =]
theorem padicModifiedQGenocchi_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℕ) : padicModifiedQGenocchi p hp2 q hq α β 0 = 0 := by
  rw [padicModifiedQGenocchi]

/-- Successor formula for `padicModifiedQGenocchi` at $n = m + 1$. -/
theorem padicModifiedQGenocchi_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β m : ℕ) :
    padicModifiedQGenocchi p hp2 q hq α β (m + 1) =
      (m + 1 : K) *
        PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
          ⟨fun x ↦ padicWeightNegPow p q hq β x *
              (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) x) ^ m,
            (padicWeightNegPow p q hq β).continuous.mul
              ((PadicInt.padicQBracket p (q ^ α)
                (norm_pow_sub_one_lt_one hq α)).continuous.pow m)⟩ := by
  rw [padicModifiedQGenocchi]

/-- Definitional unfolding of `padicModifiedQGenocchi`. -/
theorem padicModifiedQGenocchi_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β n : ℕ) :
    padicModifiedQGenocchi p hp2 q hq α β n =
      match n with
      | 0 => 0
      | m + 1 =>
        (m + 1 : K) *
          PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
            ⟨fun x ↦ padicWeightNegPow p q hq β x *
                (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) x) ^ m,
              (padicWeightNegPow p q hq β).continuous.mul
                ((PadicInt.padicQBracket p (q ^ α)
                  (norm_pow_sub_one_lt_one hq α)).continuous.pow m)⟩ := by
  cases n with
  | zero => exact padicModifiedQGenocchi_zero hp2 q hq α β
  | succ m => exact padicModifiedQGenocchi_succ hp2 q hq α β m

/-- **Witt-type integral representation** of $g_{n+1,q}^{(\alpha,\beta)} / (n + 1)$. -/
theorem padicModifiedQGenocchi_div_succ_eq_integral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β n : ℕ)
    (hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β) :
    padicModifiedQGenocchi p hp2 q hq α β (n + 1) / (n + 1 : K) =
      PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun x ↦ padicWeightNegPow p q hq β x * (PadicInt.padicQBracket p (q ^ α) hqα x) ^ n,
          (padicWeightNegPow p q hq β).continuous.mul
            ((PadicInt.padicQBracket p (q ^ α) hqα).continuous.pow n)⟩ := by
  rw [padicModifiedQGenocchi_succ]
  exact mul_div_cancel_left₀ _ (natCast_succ_ne_zero_of_padic (p := p) (K := K) n)

/-- Field-level closed-form modified $q$-Genocchi numbers $g_{n,q}^{(\alpha,\beta)} \in K$ over
any field `K` with `[Algebra ℚ K]`, taking $0$ at $n = 0$, the Euler-polynomial value
$\frac{1 + q^\beta}{2} (m + 1) E_m(0)$ when $q^\alpha = 1$, and the binomial rational formula
when $q^\alpha \neq 1$. -/
noncomputable def modifiedQGenocchi {K : Type*} [Field K] [Algebra ℚ K] (q : K) (α β : ℕ) :
    ℕ → K
  | 0 => 0
  | m + 1 =>
    @ite K (q ^ α = 1) (Classical.propDecidable _)
      (((1 + q ^ β) / 2) * (m + 1 : K) * algebraMap ℚ K ((Polynomial.euler m).eval 0))
      ((m + 1 : K) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
        ∑ l ∈ Finset.range (m + 1), (m.choose l : K) * (-1) ^ l / (1 + q ^ (α * l)))

/-- Definitional unfolding of `modifiedQGenocchi`. -/
theorem modifiedQGenocchi_def {K : Type*} [Field K] [Algebra ℚ K] (q : K) (α β n : ℕ) :
    modifiedQGenocchi q α β n =
      match n with
      | 0 => 0
      | m + 1 =>
        @ite K (q ^ α = 1) (Classical.propDecidable _)
          (((1 + q ^ β) / 2) * (m + 1 : K) * algebraMap ℚ K ((Polynomial.euler m).eval 0))
          ((m + 1 : K) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
            ∑ l ∈ Finset.range (m + 1),
              (m.choose l : K) * (-1) ^ l / (1 + q ^ (α * l))) := by
  cases n <;> rfl

/-- At $n = 0$, `modifiedQGenocchi` vanishes: $g_{0,q}^{(\alpha,\beta)} = 0$. -/
@[simp, grind =]
theorem modifiedQGenocchi_zero {K : Type*} [Field K] [Algebra ℚ K] (q : K) (α β : ℕ) :
    modifiedQGenocchi q α β 0 = 0 := rfl

/-- Unfolding of `modifiedQGenocchi` at $n = m + 1$ when $q^\alpha = 1$. -/
theorem modifiedQGenocchi_succ_of_pow_eq_one {K : Type*} [Field K] [Algebra ℚ K] {q : K}
    {α : ℕ} (hqα : q ^ α = 1) (β m : ℕ) :
    modifiedQGenocchi q α β (m + 1) =
      ((1 + q ^ β) / 2) * (m + 1 : K) * algebraMap ℚ K ((Polynomial.euler m).eval 0) := by
  classical simp [modifiedQGenocchi, hqα]

/-- Unfolding of `modifiedQGenocchi` at $n = m + 1$ when $q^\alpha \neq 1$. -/
theorem modifiedQGenocchi_succ_of_pow_ne_one {K : Type*} [Field K] [Algebra ℚ K] {q : K}
    {α : ℕ} (hqα : q ^ α ≠ 1) (β m : ℕ) :
    modifiedQGenocchi q α β (m + 1) =
      (m + 1 : K) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
        ∑ l ∈ Finset.range (m + 1), (m.choose l : K) * (-1) ^ l / (1 + q ^ (α * l)) := by
  classical simp [modifiedQGenocchi, hqα]

private lemma fermionicQIntegral_weight_mul_binomial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq' : ‖q - 1‖ < 1) (α β n : ℕ) (hqβ : ‖q ^ β - 1‖ < 1) (c : ℕ → K)
    (f : C(ℤ_[p], K))
    (hf : f = ((1 - q ^ α) ^ n)⁻¹ • ∑ l ∈ Finset.range (n + 1),
      c l • PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq' (α * l))) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun t ↦ padicWeightNegPow p q hq' β t * f t,
          (padicWeightNegPow p q hq' β).continuous.mul f.continuous⟩ =
      QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ n *
        ∑ l ∈ Finset.range (n + 1), c l / (1 + q ^ (α * l)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ne_two hp2
  let g : C(ℤ_[p], K) := ((1 - q ^ α) ^ n)⁻¹ • ∑ l ∈ Finset.range (n + 1),
    c l • PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq' (α * l))
  have hcongr :
      (⟨fun t ↦ padicWeightNegPow p q hq' β t * f t,
          (padicWeightNegPow p q hq' β).continuous.mul f.continuous⟩ : C(ℤ_[p], K)) =
        ⟨fun t ↦ padicWeightNegPow p q hq' β t * g t,
          (padicWeightNegPow p q hq' β).continuous.mul g.continuous⟩ :=
    ContinuousMap.ext fun t ↦ by rw [hf]
  rw [hcongr, fermionicQIntegral_weight_mul_eq hp2 hq' β hqβ g]
  dsimp only [g]
  rw [map_smul, map_sum, smul_eq_mul]
  have hint : ∀ l ∈ Finset.range (n + 1),
      PadicInt.fermionicIntegral p hp2 (K := K)
          (PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq' (α * l))) =
        2 / (1 + q ^ (α * l)) := fun l _ ↦ by
    rw [PadicInt.fermionicIntegral_def, PadicInt.fermionicQIntegral_padicQPow]
    simp only [one_add_one_eq_two, one_mul]
  rw [Finset.sum_congr rfl fun l hl ↦ by rw [map_smul, smul_eq_mul, hint l hl],
    qInt_two_eq_one_add, div_eq_mul_inv (1 + q ^ β) 2,
    div_eq_mul_inv (1 + q ^ β) ((1 - q ^ α) ^ n), mul_assoc, mul_assoc]
  congr 1; rw [mul_left_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [h2]

/-- Closed-form binomial identity for $g_{n+1,q}^{(\alpha,\beta)} / (n + 1)$ over $K$ when
$q^\alpha \neq 1$. -/
theorem padicModifiedQGenocchi_succ_div_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖q - 1‖ < 1) {α : ℕ} (hqα1 : q ^ α ≠ 1) (β n : ℕ) :
    padicModifiedQGenocchi p hp2 q hq α β (n + 1) / (n + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ n *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1) ^ l / (1 + q ^ (α * l)) := by
  have hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α
  have hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β
  have h1qα : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqα1)
  rw [padicModifiedQGenocchi_div_succ_eq_integral hp2 q hq α β n hqα hqβ]
  let B : C(ℤ_[p], K) := PadicInt.padicQPow p (q ^ α) hqα
  have hBr : ∀ x : ℤ_[p], PadicInt.padicQBracket p (q ^ α) hqα x = (1 - B x) / (1 - q ^ α) :=
    fun x ↦ eq_div_of_mul_eq h1qα (by rw [mul_comm, PadicInt.one_sub_mul_padicQBracket])
  let f : C(ℤ_[p], K) := ⟨fun x ↦ (PadicInt.padicQBracket p (q ^ α) hqα x) ^ n,
    (PadicInt.padicQBracket p (q ^ α) hqα).continuous.pow n⟩
  have hpow : f = ((1 - q ^ α) ^ n)⁻¹ • ∑ l ∈ Finset.range (n + 1),
      ((n.choose l : K) * (-1 : K) ^ l) •
        PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq (α * l)) := by
    ext x
    simp only [f, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, hBr x]
    rw [div_pow, div_eq_inv_mul]; congr 1
    rw [sub_eq_add_neg, add_comm 1 (-B x), add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hqal : PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq (α * l)) x =
        B x ^ l := by simpa only [pow_mul] using PadicInt.padicQPow_mul_exp hqα l x
    rw [hqal, one_pow, mul_one, neg_eq_neg_one_mul (B x), mul_pow]; ring
  exact fermionicQIntegral_weight_mul_binomial hp2 hq α β n hqβ
    (fun l ↦ (n.choose l : K) * (-1 : K) ^ l) f hpow

/-- Exact specialization at $q^\alpha = 1$:
$g_{n+1,q}^{(\alpha,\beta)} = \frac{1 + q^\beta}{2} (n + 1) E_n(0)$. -/
theorem padicModifiedQGenocchi_succ_of_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] {q : K} (hq : ‖q - 1‖ < 1) {α : ℕ} (hqα1 : q ^ α = 1) (β n : ℕ) :
    padicModifiedQGenocchi p hp2 q hq α β (n + 1) =
      ((1 + q ^ β) / 2) * (n + 1 : K) * algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  have hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq α
  have hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq β
  let f : C(ℤ_[p], K) :=
    ⟨fun x ↦ algebraMap ℚ_[p] K (x : ℚ_[p]) ^ n,
      ((continuous_algebraMap ℚ_[p] K).comp PadicInt.isEmbedding_coe_ringHom.continuous).pow n⟩
  have hcongr :
      (⟨fun x ↦ padicWeightNegPow p q hq β x * (PadicInt.padicQBracket p (q ^ α) hqα x) ^ n,
          (padicWeightNegPow p q hq β).continuous.mul
            ((PadicInt.padicQBracket p (q ^ α) hqα).continuous.pow n)⟩ : C(ℤ_[p], K)) =
        ⟨fun x ↦ padicWeightNegPow p q hq β x * f x,
          (padicWeightNegPow p q hq β).continuous.mul f.continuous⟩ := by
    ext x
    have hqbr : PadicInt.padicQBracket p (q ^ α) hqα x = algebraMap ℚ_[p] K (x : ℚ_[p]) := by
      have h1 : PadicInt.padicQBracket p (1 : K) (by simp) x = algebraMap ℚ_[p] K (x : ℚ_[p]) :=
        (PadicInt.padicQBracket_one_left (p := p) (K := K) x).trans
          (TauCeti.padicIntAlgebraMap_apply x)
      simpa only [hqα1] using h1
    change padicWeightNegPow p q hq β x * (PadicInt.padicQBracket p (q ^ α) hqα x) ^ n =
      padicWeightNegPow p q hq β x * (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n
    rw [hqbr]
  rw [padicModifiedQGenocchi_succ, hcongr, fermionicQIntegral_weight_mul_eq hp2 hq β hqβ f,
    show PadicInt.fermionicIntegral p hp2 (K := K) f =
      algebraMap ℚ K ((Polynomial.euler n).eval 0) from PadicInt.fermionicIntegral_pow hp2 n]
  ring

/-- Equality between the $p$-adic integral `padicModifiedQGenocchi` and the field-level algebraic
definition `modifiedQGenocchi` for all $n \in \mathbb{N}$ when `[Algebra ℚ K]`. -/
theorem padicModifiedQGenocchi_eq_modifiedQGenocchi {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] (q : K) (hq : ‖q - 1‖ < 1) (α β n : ℕ) :
    padicModifiedQGenocchi p hp2 q hq α β n = modifiedQGenocchi q α β n := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hqα1 : q ^ α = 1
    · rw [padicModifiedQGenocchi_succ_of_pow_eq_one hp2 hq hqα1 β m,
        modifiedQGenocchi_succ_of_pow_eq_one hqα1 β m]
    · have hm1 : (m + 1 : K) ≠ 0 := natCast_succ_ne_zero_of_padic (p := p) (K := K) m
      have hdiv := padicModifiedQGenocchi_succ_div_eq hp2 hq hqα1 β m
      rw [div_eq_iff hm1] at hdiv
      rw [modifiedQGenocchi_succ_of_pow_ne_one hqα1 β m, hdiv]
      ring

/-- The $p$-adic modified $q$-Euler numbers $\varepsilon_{n,q} =
\int_{\mathbb{Z}_p} q^{-t} [t]_q^n\,\mathrm{d}\mu_{-q}(t)$. -/
noncomputable def padicModifiedQEuler (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (n : ℕ) : K :=
  PadicInt.fermionicQIntegral p hp2 q hq
    ⟨fun t ↦ padicWeightNegPow p q hq 1 t * (PadicInt.padicQBracket p q hq t) ^ n,
      (padicWeightNegPow p q hq 1).continuous.mul
        ((PadicInt.padicQBracket p q hq).continuous.pow n)⟩

/-- Definitional unfolding of `padicModifiedQEuler`. -/
theorem padicModifiedQEuler_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (n : ℕ) :
    padicModifiedQEuler p hp2 q hq n =
      PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun t ↦ padicWeightNegPow p q hq 1 t * (PadicInt.padicQBracket p q hq t) ^ n,
          (padicWeightNegPow p q hq 1).continuous.mul
            ((PadicInt.padicQBracket p q hq).continuous.pow n)⟩ := rfl

/-- Base value of modified $q$-Euler numbers: $\varepsilon_{0,q} = [2]_q / 2$. -/
@[simp, grind =]
theorem padicModifiedQEuler_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) :
    padicModifiedQEuler p hp2 q hq 0 = QAnalogue.qInt q 2 / 2 := by
  have h1 := fermionicQIntegral_weight_mul_eq hp2 hq 1 (by simpa using hq)
    (ContinuousMap.const ℤ_[p] (1 : K))
  simp only [pow_one, ContinuousMap.const_apply, mul_one, PadicInt.fermionicIntegral_const] at h1
  rw [padicModifiedQEuler_def]
  convert h1 using 1
  · congr 1; ext t; simp
  · rw [qInt_two_eq_one_add]

/-- Specialization $(\alpha, \beta) = (1, 1)$ connecting modified $q$-Genocchi numbers and
modified $q$-Euler numbers: $g_{n+1,q}^{(1,1)} / (n + 1) = \varepsilon_{n,q}$. -/
theorem padicModifiedQGenocchi_one_one_succ_div_eq_padicModifiedQEuler {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1) (n : ℕ) :
    padicModifiedQGenocchi p hp2 q hq 1 1 (n + 1) / (n + 1 : K) =
      padicModifiedQEuler p hp2 q hq n := by
  rw [padicModifiedQGenocchi_div_succ_eq_integral hp2 q hq 1 1 n
      (by simpa using hq) (by simpa using hq),
    padicModifiedQEuler_def]
  simp only [pow_one]

/-- Umbral recurrence for modified $q$-Euler numbers:
$(q\varepsilon + 1)^k + \varepsilon_{k,q} = \delta_{k,0} [2]_q$. -/
theorem padicModifiedQEuler_umbral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (k.choose j : K) * q ^ j * padicModifiedQEuler p hp2 q hq j) +
        padicModifiedQEuler p hp2 q hq k =
      if k = 0 then QAnalogue.qInt q 2 else 0 := by
  let f : C(ℤ_[p], K) := ⟨fun t ↦ (PadicInt.padicQBracket p q hq t) ^ k,
    (PadicInt.padicQBracket p q hq).continuous.pow k⟩
  have hsh := fermionicQIntegral_weight_shift_add hp2 hq 1 (by simpa using hq) f
  simp only [pow_one, smul_eq_mul] at hsh
  have hshift_sum :
      PadicInt.fermionicQIntegral p hp2 q hq
          ⟨fun x ↦ padicWeightNegPow p q hq 1 x * f (x + 1),
            (padicWeightNegPow p q hq 1).continuous.smul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : K) * q ^ j * padicModifiedQEuler p hp2 q hq j := by
    have hfun :
        (⟨fun x ↦ padicWeightNegPow p q hq 1 x * f (x + 1),
            (padicWeightNegPow p q hq 1).continuous.smul
              (f.continuous.comp (continuous_id.add continuous_const))⟩ : C(ℤ_[p], K)) =
          ∑ j ∈ Finset.range (k + 1), ((k.choose j : K) * q ^ j) •
            (⟨fun t ↦ padicWeightNegPow p q hq 1 t * (PadicInt.padicQBracket p q hq t) ^ j,
              (padicWeightNegPow p q hq 1).continuous.mul
                ((PadicInt.padicQBracket p q hq).continuous.pow j)⟩ : C(ℤ_[p], K)) := by
      ext x
      simp only [f, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [PadicInt.padicQBracket_succ, add_comm 1 (q * PadicInt.padicQBracket p q hq x),
        add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_pow]
      ring
    rw [hfun, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, padicModifiedQEuler_def]
  have hf0 : f 0 = if k = 0 then (1 : K) else 0 := by
    cases k with
    | zero => simp [f]
    | succ m => simp [f, zero_pow (Nat.succ_ne_zero m)]
  rw [hshift_sum] at hsh
  change _ + padicModifiedQEuler p hp2 q hq k = QAnalogue.qInt q 2 * f 0 at hsh
  rw [hsh, hf0]
  split_ifs <;> simp

end ModifiedQGenocchiNumbers

/-! ### 4. Modified $q$-Genocchi polynomials $g_{n,q}^{(\alpha,\beta)}(x)$ -/

section ModifiedQGenocchiPolynomials

/-- Open unit ball around `1` containment implied by `‖1 - q‖ < Padic.expRadius p`. -/
theorem norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) : ‖q - 1‖ < 1 := by
  rw [norm_sub_rev]
  exact hq.trans Padic.expRadius_lt_one

/-- Continuity of `t ↦ Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)` on
`ℤ_[p]`. -/
theorem continuous_qBracket_add_padicInt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (α : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    Continuous fun t : ℤ_[p] ↦
      Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t) := by
  have hc1 := Padic.contDiffOne_qBracket_affine (p := p) (q := q ^ α) (z := x) (c := 1)
    (Padic.norm_one_sub_pow_lt_expRadius hq α) hx (by simp)
  exact hc1.continuous.congr fun t ↦ by
    simp only [one_mul, TauCeti.padicIntAlgebraMap_apply]

/-- The $p$-adic modified $q$-Genocchi polynomials $g_{n,q}^{(\alpha,\beta)}(x)$ on the
exponential convergence region $\lVert 1 - q \rVert < r_p$, $\lVert x \rVert \lVert 1 - q^\alpha
\rVert < r_p$, defined via Kim's fermionic $p$-adic $q$-integral:
$g_{0,q}^{(\alpha,\beta)}(x) = 0$ and
$g_{m+1,q}^{(\alpha,\beta)}(x) = (m + 1) \int_{\mathbb{Z}_p} q^{-\beta t}
[x + t]_{q^\alpha}^m\,\mathrm{d}\mu_{-q^\beta}(t)$. -/
noncomputable def padicModifiedQGenocchiPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β : ℕ) (n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) : K :=
  match n with
  | 0 => 0
  | m + 1 =>
    let hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
    (m + 1 : K) *
      PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq' β)
        ⟨fun t ↦ padicWeightNegPow p q hq' β t *
            (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ m,
          (padicWeightNegPow p q hq' β).continuous.mul
            ((continuous_qBracket_add_padicInt hq α x hx).pow m)⟩

/-- Definitional unfolding of `padicModifiedQGenocchiPoly`. -/
theorem padicModifiedQGenocchiPoly_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β n x hx =
      match n with
      | 0 => 0
      | m + 1 =>
        let hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
        (m + 1 : K) *
          PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq' β)
            ⟨fun t ↦ padicWeightNegPow p q hq' β t *
                (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ m,
              (padicWeightNegPow p q hq' β).continuous.mul
                ((continuous_qBracket_add_padicInt hq α x hx).pow m)⟩ := by
  cases n <;> rfl

/-- At $n = 0$, `padicModifiedQGenocchiPoly` vanishes: $g_{0,q}^{(\alpha,\beta)}(x) = 0$. -/
@[simp, grind =]
theorem padicModifiedQGenocchiPoly_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β 0 x hx = 0 := rfl

/-- Successor formula for `padicModifiedQGenocchiPoly` at $n = m + 1$. -/
theorem padicModifiedQGenocchiPoly_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β m : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (m + 1) x hx =
      (m + 1 : K) *
        PadicInt.fermionicQIntegral p hp2 (q ^ β)
          (norm_pow_sub_one_lt_one (norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) β)
          ⟨fun t ↦ padicWeightNegPow p q
              (norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) β t *
              (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ m,
            (padicWeightNegPow p q _ β).continuous.mul
              ((continuous_qBracket_add_padicInt hq α x hx).pow m)⟩ := rfl

/-- Witt-type integral representation of $g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1)$. -/
theorem padicModifiedQGenocchiPoly_div_succ_eq_integral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) (α β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p)
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq)
    (hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq' β) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) x hx / (n + 1 : K) =
      PadicInt.fermionicQIntegral p hp2 (q ^ β) hqβ
        ⟨fun t ↦ padicWeightNegPow p q hq' β t *
            (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ n,
          (padicWeightNegPow p q hq' β).continuous.mul
            ((continuous_qBracket_add_padicInt hq α x hx).pow n)⟩ := by
  rw [padicModifiedQGenocchiPoly_succ]
  exact mul_div_cancel_left₀ _ (natCast_succ_ne_zero_of_padic (p := p) (K := K) n)

/-- $p$-adic integer-argument version of modified $q$-Genocchi polynomials for $x \in \mathbb{Z}_p$
on the wider unit ball $\lVert q - 1 \rVert < 1$, using `PadicInt.padicQBracket`. -/
noncomputable def padicModifiedQGenocchiPolyInt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℕ) : ℕ → ℤ_[p] → K
  | 0, _ => 0
  | m + 1, x =>
    (m + 1 : K) *
      PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
        ⟨fun t ↦ padicWeightNegPow p q hq β t *
            (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) (x + t)) ^ m,
          (padicWeightNegPow p q hq β).continuous.mul
            (((PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α)).continuous.comp
              (continuous_const.add continuous_id)).pow m)⟩

/-- Definitional unfolding of `padicModifiedQGenocchiPolyInt`. -/
theorem padicModifiedQGenocchiPolyInt_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β n : ℕ) (x : ℤ_[p]) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β n x =
      match n with
      | 0 => 0
      | m + 1 =>
        (m + 1 : K) *
          PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
            ⟨fun t ↦ padicWeightNegPow p q hq β t *
                (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) (x + t)) ^ m,
              (padicWeightNegPow p q hq β).continuous.mul
                (((PadicInt.padicQBracket p (q ^ α)
                  (norm_pow_sub_one_lt_one hq α)).continuous.comp
                    (continuous_const.add continuous_id)).pow m)⟩ := by
  cases n <;> rfl

/-- At $n = 0$, `padicModifiedQGenocchiPolyInt` vanishes. -/
@[simp, grind =]
theorem padicModifiedQGenocchiPolyInt_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β : ℕ) (x : ℤ_[p]) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β 0 x = 0 := rfl

/-- Successor formula for `padicModifiedQGenocchiPolyInt` at $n = m + 1$. -/
theorem padicModifiedQGenocchiPolyInt_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β m : ℕ) (x : ℤ_[p]) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β (m + 1) x =
      (m + 1 : K) *
        PadicInt.fermionicQIntegral p hp2 (q ^ β) (norm_pow_sub_one_lt_one hq β)
          ⟨fun t ↦ padicWeightNegPow p q hq β t *
              (PadicInt.padicQBracket p (q ^ α) (norm_pow_sub_one_lt_one hq α) (x + t)) ^ m,
            (padicWeightNegPow p q hq β).continuous.mul
              (((PadicInt.padicQBracket p (q ^ α)
                (norm_pow_sub_one_lt_one hq α)).continuous.comp
                  (continuous_const.add continuous_id)).pow m)⟩ := rfl

/-- At $x = 0$, `padicModifiedQGenocchiPolyInt` reduces to `padicModifiedQGenocchi`. -/
@[simp, grind =]
theorem padicModifiedQGenocchiPolyInt_zero_arg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖q - 1‖ < 1) (α β n : ℕ) :
    padicModifiedQGenocchiPolyInt p hp2 q hq α β n 0 =
      padicModifiedQGenocchi p hp2 q hq α β n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [padicModifiedQGenocchi_succ, padicModifiedQGenocchiPolyInt_succ]
    simp only [zero_add]

/-- Agreement of `padicModifiedQGenocchiPolyInt` with `padicModifiedQGenocchiPoly` at
`x : ℤ_[p]` whenever `‖1 - q‖ < Padic.expRadius p`. -/
theorem padicModifiedQGenocchiPolyInt_eq_padicModifiedQGenocchiPoly {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) (α β n : ℕ) (x : ℤ_[p])
    (hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq)
    (hx : ‖TauCeti.padicIntAlgebraMap p K x‖ * ‖1 - q ^ α‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _)
        (TauCeti.norm_padicIntAlgebraMap_le_one x)).trans_lt
          (Padic.norm_one_sub_pow_lt_expRadius hq α)) :
    padicModifiedQGenocchiPolyInt p hp2 q hq' α β n x =
      padicModifiedQGenocchiPoly p hp2 q hq α β n (TauCeti.padicIntAlgebraMap p K x) hx := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [padicModifiedQGenocchiPoly_succ, padicModifiedQGenocchiPolyInt_succ]
    congr 1
    exact congrArg (PadicInt.fermionicQIntegral p hp2 (q ^ β) _) <|
      ContinuousMap.ext fun t ↦ by
        simp only [ContinuousMap.coe_mk]
        congr 2
        rw [TauCeti.padicIntAlgebraMap_apply x, TauCeti.padicIntAlgebraMap_apply t, ← map_add,
          ← PadicInt.coe_add, Padic.qBracket_eq_padicQBracket
            (Padic.norm_one_sub_pow_lt_expRadius hq α) (x + t)]

/-- At $x = 0$, `padicModifiedQGenocchiPoly` reduces to `padicModifiedQGenocchi`. -/
@[simp, grind =]
theorem padicModifiedQGenocchiPoly_zero_arg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) (α β n : ℕ)
    (hx0 : ‖(0 : K)‖ * ‖1 - q ^ α‖ < Padic.expRadius p := by
      simpa only [norm_zero, zero_mul] using Padic.expRadius_pos) :
    padicModifiedQGenocchiPoly p hp2 q hq α β n 0 hx0 =
      padicModifiedQGenocchi p hp2 q
        (norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq) α β n := by
  have h := padicModifiedQGenocchiPolyInt_eq_padicModifiedQGenocchiPoly hp2 q hq α β n 0
  rw [padicModifiedQGenocchiPolyInt_zero_arg] at h
  simpa only [map_zero] using h.symm

/-- Closed-form binomial expansion of $g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1)$ over $K$ when
$q^\alpha \neq 1$. -/
theorem padicModifiedQGenocchiPoly_succ_div_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {α : ℕ} (hqα1 : q ^ α ≠ 1) (β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) x hx / (n + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ n *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : K) * (-1) ^ l * Padic.qPow (q ^ α) ((l : K) * x) /
            (1 + q ^ (α * l)) := by
  have hq' : ‖q - 1‖ < 1 := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
  have hqα_rad : ‖1 - q ^ α‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq α
  have hqα : ‖q ^ α - 1‖ < 1 := norm_pow_sub_one_lt_one hq' α
  have hqβ : ‖q ^ β - 1‖ < 1 := norm_pow_sub_one_lt_one hq' β
  rw [padicModifiedQGenocchiPoly_div_succ_eq_integral hp2 q hq α β n x hx hq' hqβ]
  let B : C(ℤ_[p], K) := PadicInt.padicQPow p (q ^ α) hqα
  have hBr : ∀ t : ℤ_[p],
      Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t) =
        (1 - Padic.qPow (q ^ α) x * B t) / (1 - q ^ α) := fun t ↦ by
    rw [Padic.qBracket_of_ne_one hqα1]
    have ht_bd : ‖algebraMap ℚ_[p] K (t : ℚ_[p])‖ * ‖1 - q ^ α‖ < Padic.expRadius p := by
      rw [← TauCeti.padicIntAlgebraMap_apply t]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (TauCeti.norm_padicIntAlgebraMap_le_one t)).trans_lt hqα_rad
    rw [TauCeti.padicIntAlgebraMap_apply t, Padic.qPow_add hqα_rad hx ht_bd,
      Padic.qPow_eq_padicQPow hqα_rad t]
  let f : C(ℤ_[p], K) :=
    ⟨fun t ↦ (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ n,
      (continuous_qBracket_add_padicInt hq α x hx).pow n⟩
  have hpow : f = ((1 - q ^ α) ^ n)⁻¹ • ∑ l ∈ Finset.range (n + 1),
      ((n.choose l : K) * (-1 : K) ^ l * Padic.qPow (q ^ α) ((l : K) * x)) •
        PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq' (α * l)) := by
    ext t
    simp only [f, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, hBr t]
    rw [div_pow, div_eq_inv_mul]; congr 1
    rw [sub_eq_add_neg, add_comm 1 (-(Padic.qPow (q ^ α) x * B t)), add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hqal : PadicInt.padicQPow p (q ^ (α * l)) (norm_pow_sub_one_lt_one hq' (α * l)) t =
        B t ^ l := by simpa only [pow_mul] using PadicInt.padicQPow_mul_exp hqα l t
    rw [hqal, Padic.qPow_natCast_mul hqα_rad hx l, one_pow, mul_one,
      neg_eq_neg_one_mul (Padic.qPow (q ^ α) x * B t), mul_pow, mul_pow]; ring
  exact fermionicQIntegral_weight_mul_binomial hp2 hq' α β n hqβ
    (fun l ↦ (n.choose l : K) * (-1 : K) ^ l * Padic.qPow (q ^ α) ((l : K) * x)) f hpow

/-- Equivalent closed-form binomial expansion writing `Padic.qPow (q ^ (α * l)) x` in place of
`Padic.qPow (q ^ α) ((l : K) * x)`. -/
theorem padicModifiedQGenocchiPoly_succ_div_eq_qPow_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {α : ℕ} (hqα1 : q ^ α ≠ 1) (β n : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) x hx / (n + 1 : K) =
      QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ n *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : K) * (-1) ^ l * Padic.qPow (q ^ (α * l)) x / (1 + q ^ (α * l)) := by
  rw [padicModifiedQGenocchiPoly_succ_div_eq hp2 hq hqα1 β n x hx]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : Padic.qPow (q ^ (α * l)) x = Padic.qPow (q ^ α) ((l : K) * x) := by
    rw [pow_mul, Padic.qPow_pow_left (Padic.norm_one_sub_pow_lt_expRadius hq α) l x]
  rw [hpow]

/-- Exact specialization of `padicModifiedQGenocchiPoly` at $q^\alpha = 1$:
$g_{n+1,q}^{(\alpha,\beta)}(x) = \frac{1 + q^\beta}{2} (n + 1) E_n(x)$. -/
theorem padicModifiedQGenocchiPoly_succ_of_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {α : ℕ} (hqα1 : q ^ α = 1)
    (β n : ℕ) (x : K) (hx : ‖x‖ * ‖1 - q ^ α‖ < Padic.expRadius p) :
    padicModifiedQGenocchiPoly p hp2 q hq α β (n + 1) x hx =
      ((1 + q ^ β) / 2) * (n + 1 : K) * Polynomial.aeval x (Polynomial.euler n) := by
  have hq' := norm_sub_one_lt_one_of_norm_one_sub_lt_expRadius hq
  have hqβ := norm_pow_sub_one_lt_one hq' β
  let f : C(ℤ_[p], K) :=
    ⟨fun t ↦ (x + algebraMap ℚ_[p] K (t : ℚ_[p])) ^ n,
      (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
        PadicInt.isEmbedding_coe_ringHom.continuous)).pow n⟩
  have hcongr :
      (⟨fun t ↦ padicWeightNegPow p q hq' β t *
            (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ n,
          (padicWeightNegPow p q hq' β).continuous.mul
            ((continuous_qBracket_add_padicInt hq α x hx).pow n)⟩ : C(ℤ_[p], K)) =
        ⟨fun t ↦ padicWeightNegPow p q hq' β t * f t,
          (padicWeightNegPow p q hq' β).continuous.mul f.continuous⟩ := by
    ext t
    change padicWeightNegPow p q hq' β t *
        (Padic.qBracket (q ^ α) (x + TauCeti.padicIntAlgebraMap p K t)) ^ n =
      padicWeightNegPow p q hq' β t * (x + algebraMap ℚ_[p] K (t : ℚ_[p])) ^ n
    rw [hqα1, Padic.qBracket_one_left, TauCeti.padicIntAlgebraMap_apply]
  rw [padicModifiedQGenocchiPoly_succ, hcongr, fermionicQIntegral_weight_mul_eq hp2 hq' β hqβ f,
    show PadicInt.fermionicIntegral p hp2 (K := K) f =
      Polynomial.aeval x (Polynomial.euler n) from PadicInt.fermionicIntegral_add_pow hp2 x n]
  ring

/-- Real-valued modified $q$-Genocchi polynomials $g_{n,q}^{(\alpha,\beta)}(x) \in \mathbb{R}$
(on the natural domain $q > 0$), defined by $0$ at $n = 0$, the Euler-polynomial value
$\frac{1 + q^\beta}{2} (m + 1) E_m(x)$ at $q^\alpha = 1$, and the closed-form binomial formula
otherwise. -/
noncomputable def realModifiedQGenocchiPoly (q : ℝ) (α β : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x =>
    if q ^ α = 1 then
      ((1 + q ^ β) / 2) * (m + 1 : ℝ) * Polynomial.aeval x (Polynomial.euler m)
    else
      (m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : ℝ) * (-1) ^ l * q ^ (((α * l : ℕ) : ℝ) * x) / (1 + q ^ (α * l))

/-- Definitional unfolding of `realModifiedQGenocchiPoly`. -/
theorem realModifiedQGenocchiPoly_def (q : ℝ) (α β n : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β n x =
      match n with
      | 0 => 0
      | m + 1 =>
        if q ^ α = 1 then
          ((1 + q ^ β) / 2) * (m + 1 : ℝ) * Polynomial.aeval x (Polynomial.euler m)
        else
          (m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
            ∑ l ∈ Finset.range (m + 1),
              (m.choose l : ℝ) * (-1) ^ l * q ^ (((α * l : ℕ) : ℝ) * x) / (1 + q ^ (α * l)) := by
  cases n <;> rfl

/-- At $n = 0$, `realModifiedQGenocchiPoly` vanishes. -/
@[simp, grind =]
theorem realModifiedQGenocchiPoly_zero (q : ℝ) (α β : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β 0 x = 0 := rfl

/-- Unfolding of `realModifiedQGenocchiPoly` at $n = m + 1$ when $q^\alpha = 1$. -/
theorem realModifiedQGenocchiPoly_succ_of_pow_eq_one {q : ℝ} {α : ℕ} (hqα : q ^ α = 1)
    (β m : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β (m + 1) x =
      ((1 + q ^ β) / 2) * (m + 1 : ℝ) * Polynomial.aeval x (Polynomial.euler m) := by
  simp [realModifiedQGenocchiPoly, hqα]

/-- Unfolding of `realModifiedQGenocchiPoly` at $n = m + 1$ when $q^\alpha \neq 1$. -/
theorem realModifiedQGenocchiPoly_succ_of_pow_ne_one {q : ℝ} {α : ℕ} (hqα : q ^ α ≠ 1)
    (β m : ℕ) (x : ℝ) :
    realModifiedQGenocchiPoly q α β (m + 1) x =
      (m + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 / (1 - q ^ α) ^ m *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : ℝ) * (-1) ^ l * q ^ (((α * l : ℕ) : ℝ) * x) / (1 + q ^ (α * l)) := by
  simp [realModifiedQGenocchiPoly, hqα]

/-- Evaluating `realModifiedQGenocchiPoly` at $x = 0$ for $q > 0$ recovers
`modifiedQGenocchi`. -/
@[simp, grind =]
theorem realModifiedQGenocchiPoly_zero_arg {q : ℝ} (hq : 0 < q) (α β n : ℕ) :
    realModifiedQGenocchiPoly q α β n 0 = modifiedQGenocchi q α β n := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hqα : q ^ α = 1
    · rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one hqα β m 0,
        modifiedQGenocchi_succ_of_pow_eq_one hqα β m, ← map_zero (algebraMap ℚ ℝ),
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    · rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hqα β m 0,
        modifiedQGenocchi_succ_of_pow_ne_one hqα β m]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.rpow_def_of_pos hq, mul_zero, mul_zero, Real.exp_zero, mul_one]

end ModifiedQGenocchiPolynomials

/-! ### 5. Intended-domain non-vacuity and sharpness witnesses on `ℚ_[3]` -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma norm_one_sub_four_lt_expRadius_three : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3 := by
  rw [show (1 : ℚ_[3]) - 4 = -((3 : ℕ) : ℚ_[3]) by norm_num, norm_neg, Padic.norm_p]
  exact Padic.inv_lt_expRadius (by decide)

/-- Non-vacuity witness on `ℚ_[3]`: at $p = 3$, $q = 4$, $\alpha = \beta = 1$,
$g_{1,4}^{(1,1)} = 5/2 \neq 0$ and $g_{2,4}^{(1,1)} = -1 \neq 0$. -/
theorem padicModifiedQGenocchi_three_four_one_one :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 = 5 / 2 ∧
      padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 ≠ 0 ∧
      padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 = -1 ∧
      padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ≠ 0 := by
  have h1 : padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3])
      norm_four_sub_one_padic_three 1 1 1 = 5 / 2 := by
    have hdiv := padicModifiedQGenocchi_succ_div_eq (p := 3) (by decide)
      norm_four_sub_one_padic_three (α := 1) (by norm_num) 1 0
    rw [Finset.sum_range_one, qInt_two_eq_one_add] at hdiv; norm_num at hdiv; exact hdiv
  have h2 : padicModifiedQGenocchi 3 (by decide) (4 : ℚ_[3])
      norm_four_sub_one_padic_three 1 1 2 = -1 := by
    have hdiv := padicModifiedQGenocchi_succ_div_eq (p := 3) (by decide)
      norm_four_sub_one_padic_three (α := 1) (by norm_num) 1 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, qInt_two_eq_one_add] at hdiv
    norm_num at hdiv; linear_combination 2 * hdiv
  exact ⟨norm_four_sub_one_padic_three, h1, by rw [h1]; norm_num, h2, by rw [h2]; norm_num⟩

/-- Non-vacuity witness on `ℚ_[3]` for modified $q$-Euler numbers and the sign erratum in the
umbral recurrence: $\varepsilon_{0,4} = 5/2$, $\varepsilon_{1,4} = -1/2$, so
$(4 \varepsilon + 1)^1 + \varepsilon_{1,4} = 0$, whereas the printed minus sign gives $1 \neq 0$. -/
theorem padicModifiedQEuler_three_four_witness :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq 0 = 5 / 2 ∧
      padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq 1 = -1 / 2 ∧
      (∑ j ∈ Finset.range 2,
          ((1 : ℕ).choose j : ℚ_[3]) * (4 : ℚ_[3]) ^ j *
            padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq j) -
          padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq 1 ≠ 0 := by
  obtain ⟨hq, _, _, h2, _⟩ := padicModifiedQGenocchi_three_four_one_one
  have he0 : padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq 0 = 5 / 2 := by
    rw [padicModifiedQEuler_zero, qInt_two_eq_one_add]; norm_num
  have he1 : padicModifiedQEuler 3 (by decide) (4 : ℚ_[3]) hq 1 = -1 / 2 := by
    rw [← padicModifiedQGenocchi_one_one_succ_div_eq_padicModifiedQEuler, h2]; norm_num
  refine ⟨hq, he0, he1, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, he0, he1]; norm_num

/-- Non-vacuity polynomial witness on `ℚ_[3]`: at $p = 3$, $q = 4$, $\alpha = \beta = 1$,
$g_{2,4}^{(1,1)}(1) = 1 \neq 0$. -/
theorem padicModifiedQGenocchiPoly_three_four_one_one_two_one :
    ∃ (hq : ‖(1 : ℚ_[3]) - 4‖ < Padic.expRadius 3)
      (hx : ‖(1 : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3),
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 1 hx = 1 ∧
      padicModifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 1 hx ≠ 0 := by
  have hx : ‖(1 : ℚ_[3])‖ * ‖1 - (4 : ℚ_[3]) ^ 1‖ < Padic.expRadius 3 := by
    simpa only [norm_one, one_mul, pow_one] using norm_one_sub_four_lt_expRadius_three
  have hdiv := padicModifiedQGenocchiPoly_succ_div_eq (p := 3) (by decide)
    norm_one_sub_four_lt_expRadius_three (α := 1) (by norm_num) 1 1 1 hx
  have hqpow1 : Padic.qPow (4 : ℚ_[3]) 1 = 4 := Padic.qPow_one_right
    (Padic.norm_one_sub_pow_lt_expRadius norm_one_sub_four_lt_expRadius_three 1 |> fun h ↦ by
      simpa using h)
  have hqpow0 : Padic.qPow (4 : ℚ_[3]) 0 = 1 := Padic.qPow_zero_right _
  rw [Finset.sum_range_succ, Finset.sum_range_one, qInt_two_eq_one_add] at hdiv
  simp only [Nat.cast_zero, Nat.cast_one, pow_one, mul_one, hqpow0, hqpow1] at hdiv
  norm_num at hdiv
  exact ⟨norm_one_sub_four_lt_expRadius_three, hx, hdiv, by rw [hdiv]; norm_num⟩

end Witnesses

end Papers.arxiv_1112_5902
