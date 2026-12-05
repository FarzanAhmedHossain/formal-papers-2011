module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kabalan Gaspard, "On the Applications of Cyclotomic Fields in Introductory Number Theory",
arXiv:1110.4445 (v2), https://arxiv.org/abs/1110.4445. Original paper copyright (c) 2011-2012
Kabalan Gaspard, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
Sections 5-6). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Papers.arxiv_1110_4445.PrimaryUnits
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-!
# First Case of Fermat's Last Theorem for Regular Primes $p > 3$

This module formalizes Section 2 ("Application to a Special Case of Fermat's Last Theorem",
lines 450–635) of Kabalan Gaspard, *"On the Applications of Cyclotomic Fields in Introductory
Number Theory"*, `arXiv:1110.4445v2`, under standard Lean axioms.

Let $p$ be an odd prime and $K = \mathbb{Q}(\zeta_p)$ be a $p$-th cyclotomic number field with ring
of integers $\mathcal{O}_K = \mathbb{Z}[\zeta_p]$ and class number
$h = |\mathrm{Cl}(\mathcal{O}_K)|$. Assuming $p > 3$ is regular ($p \nmid h$), Section 2 proves
the first case of Fermat's Last Theorem for exponent $p$: every integer solution
$(x_0, y_0, z_0) \in \mathbb{Z}^3$ to $x_0^p + y_0^p = z_0^p$ satisfies $p \mid x_0 y_0 z_0$.

1. **Exponent and coprimality reductions**: Fermat's Last Theorem for all $n \ge 3$ is equivalent to
   Fermat's Last Theorem for all odd primes $p$ (combining odd prime divisors with Fermat's descent
   for $n = 4$); for odd prime $p$, $x^p + y^p = \prod_{i=0}^{p-1} (x + \zeta^i y)$ in
   $\mathcal{O}_K$; and any solution to $x_0^p + y_0^p = z_0^p$ with $p \nmid x_0 y_0 z_0$ scales by
   $d = \gcd(x_0, y_0, z_0) > 0$ to a pairwise-coprime solution with $p \nmid x_1 y_1 z_1$.
2. **Pairwise coprimality of the cyclotomic factor ideals**: for $i \not\equiv j \pmod{p}$,
   $\mathrm{N}_{K/\mathbb{Q}}(\zeta^i - \zeta^j) = p$, and whenever $\gcd(x_0, y_0) = 1$ and
   $p \nmid x_0 + y_0$ (in particular when $x_0^p + y_0^p = z_0^p$ and $p \nmid z_0$), the ideals
   $(x_0 + \zeta^i y_0)$ and $(x_0 + \zeta^j y_0)$ are coprime in $\mathcal{O}_K$.
3. **Congruence modulo $p$ via real primary units**: for every $\alpha \in \mathcal{O}_K$,
   $\alpha^p$ is congruent modulo $p\mathcal{O}_K$ to a rational integer, hence to its complex
   conjugate $\overline{\alpha^p}$. Writing $x_0 + \zeta y_0 = \zeta^c u_0 \alpha^p$ with
   $u_0 \in (\mathcal{O}_K)^\times \cap K^+$ (obtained via the equivalence of primary and real units
   from Section 1) yields the four-term congruence
   $\zeta^{-c} x_0 + \zeta^{1-c} y_0 - \zeta^c x_0 - \zeta^{c-1} y_0 \equiv 0 \pmod{p}$.
4. **First case of Fermat's Last Theorem for regular primes $p > 3$**: analyzing $\mathbb{Z}$-linear
   combinations of $\{\zeta^j\}_{j \in \mathbb{Z}/p\mathbb{Z}}$ modulo $p\mathcal{O}_K$ via the
   integral power basis $\{1, \zeta, \dots, \zeta^{p-2}\}$ forces $p \mid x_1 - y_1$, and permuting
   $(x_1, y_1, z_1) \mapsto (x_1, -z_1, -y_1)$ forces $p \mid x_1 + z_1$, contradicting
   $x_1 + y_1 \equiv z_1 \pmod{p}$ when $p > 3$ and $p \nmid x_1$.
5. **Concrete specializations for $p = 5$ and $p = 3$**: since
   $h(\mathbb{Q}(e^{2\pi i / 5})) = 1$, $p = 5$ satisfies $5 \nmid h$, yielding an unconditional
   proof that $x_0^5 + y_0^5 = z_0^5 \implies 5 \mid x_0 y_0 z_0$, alongside the companion $p = 3$
   statement $h(\mathbb{Q}(e^{2\pi i / 3})) = 1 \wedge \mathrm{FLT}(3)$.

## Main declarations

* `IsCyclotomicExtension.Rat.fermatLastTheoremWith_int_forall_ge_three_iff`,
  `IsCyclotomicExtension.Rat.not_exists_odd_prime_dvd_four`,
  `IsPrimitiveRoot.intCast_pow_add_intCast_pow_eq_prod`,
  `IsCyclotomicExtension.Rat.exists_pos_mul_isCoprime_of_pow_add_pow_eq_pow`
* `IsPrimitiveRoot.norm_toIntegerUnit_zpow_sub_eq_of_not_modEq`,
  `IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul_of_not_dvd_add`,
  `IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul`
* `IsCyclotomicExtension.Rat.exists_natCast_dvd_pow_sub_intCast`,
  `IsCyclotomicExtension.Rat.natCast_dvd_pow_sub_complexConjRingEquiv_pow`,
  `IsPrimitiveRoot.natCast_dvd_zpow_linear_combination_of_eq_mul_pow`
* `IsPrimitiveRoot.modEq_neg_one_of_natCast_dvd_sum_zmod_mul_pow`,
  `IsPrimitiveRoot.dvd_of_natCast_dvd_sum_zmod_mul_pow_of_card_lt`,
  `IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber`,
  `IsCyclotomicExtension.Rat.not_pow_add_pow_eq_pow_of_not_dvd_classNumber`,
  `IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_cyclotomicField`,
  `Complex.dvd_mul_of_pow_add_pow_eq_pow_primeCyclotomicField`
* `Complex.classNumber_primeCyclotomicField_five`,
  `Complex.not_five_dvd_classNumber_primeCyclotomicField`,
  `Complex.five_dvd_mul_of_pow_five_add_pow_five_eq_pow_five`,
  `Complex.not_pow_five_add_pow_five_eq_pow_five_of_not_dvd`,
  `Complex.classNumber_primeCyclotomicField_three_and_flt_three`

## Source correspondence

* Lines 465–504 (`\label{FermatEq}` reductions and cyclotomic factorization):
  `IsCyclotomicExtension.Rat.fermatLastTheoremWith_int_forall_ge_three_iff`,
  `IsCyclotomicExtension.Rat.not_exists_odd_prime_dvd_four`,
  `IsPrimitiveRoot.intCast_pow_add_intCast_pow_eq_prod`,
  `IsCyclotomicExtension.Rat.exists_pos_mul_isCoprime_of_pow_add_pow_eq_pow`.
* Lemma 2 (`\label{CoprimeIdeals}`, lines 514–552):
  `IsPrimitiveRoot.norm_toIntegerUnit_zpow_sub_eq_of_not_modEq`,
  `IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul_of_not_dvd_add`,
  `IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul`.
* Congruence modulo $p$ and Equation `\label{congeq1}` (lines 573–594):
  `IsCyclotomicExtension.Rat.exists_natCast_dvd_pow_sub_intCast`,
  `IsCyclotomicExtension.Rat.natCast_dvd_pow_sub_complexConjRingEquiv_pow`,
  `IsPrimitiveRoot.natCast_dvd_zpow_linear_combination_of_eq_mul_pow`.
* Ideal factorization, class-number regularity, and main Section 2 theorem for $p > 3$
  (lines 506–512, 554–634): `IsPrimitiveRoot.modEq_neg_one_of_natCast_dvd_sum_zmod_mul_pow`,
  `IsPrimitiveRoot.dvd_of_natCast_dvd_sum_zmod_mul_pow_of_card_lt`,
  `IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber`,
  `IsCyclotomicExtension.Rat.not_pow_add_pow_eq_pow_of_not_dvd_classNumber`,
  `IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_cyclotomicField`,
  `Complex.dvd_mul_of_pow_add_pow_eq_pow_primeCyclotomicField`.
* Concrete $p = 5$ specialization and $p = 3$ companion remark (lines 632–634):
  `Complex.classNumber_primeCyclotomicField_five`,
  `Complex.not_five_dvd_classNumber_primeCyclotomicField`,
  `Complex.five_dvd_mul_of_pow_five_add_pow_five_eq_pow_five`,
  `Complex.not_pow_five_add_pow_five_eq_pow_five_of_not_dvd`,
  `Complex.classNumber_primeCyclotomicField_three_and_flt_three`.

-/

public section

open NumberField IntermediateField IsCyclotomicExtension.Rat
open scoped nonZeroDivisors

namespace Papers.arxiv_1110_4445

/-! ### 1. Odd-prime exponent reduction, cyclotomic factorization, and coprime scaling -/

namespace IsCyclotomicExtension.Rat

/-- Witness that $n = 4$ satisfies $3 \le 4$ while admitting no odd prime divisor. -/
theorem not_exists_odd_prime_dvd_four :
    3 ≤ 4 ∧ ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ 4 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, hp, hodd, hdvd⟩
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  obtain ⟨k, rfl⟩ := hodd
  have hp2 : 2 ≤ 2 * k + 1 := hp.two_le
  obtain rfl : k = 1 := by omega
  norm_num at hdvd

/-- Fermat's Last Theorem over `ℤ` holds for all exponents `n ≥ 3` if and only if it holds for all
odd prime exponents `p`, combining substitution by `(x₀ ^ (n / p), y₀ ^ (n / p), z₀ ^ (n / p))`
when an odd prime `p` divides `n` with Fermat's descent for `4 ∣ n`. -/
theorem fermatLastTheoremWith_int_forall_ge_three_iff :
    (∀ n : ℕ, 3 ≤ n → FermatLastTheoremWith ℤ n) ↔
      ∀ p : ℕ, p.Prime → Odd p → FermatLastTheoremWith ℤ p := by
  constructor
  · intro h p hp hodd
    obtain ⟨k, hk⟩ := hodd
    have hp2 : 2 ≤ p := hp.two_le
    exact h p (by omega)
  · intro h n hn
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with h4 | ⟨p, hp, hpn, hodd⟩
    · exact FermatLastTheoremWith.mono h4 (fermatLastTheoremFor_iff_int.mp fermatLastTheoremFour)
    · intro x₀ y₀ z₀ hx hy hz hf
      have hdiv : (n / p) * p = n := Nat.div_mul_cancel hpn
      have hf' : (x₀ ^ (n / p)) ^ p + (y₀ ^ (n / p)) ^ p = (z₀ ^ (n / p)) ^ p := by
        simpa only [← pow_mul, hdiv] using hf
      exact h p hp hodd (x₀ ^ (n / p)) (y₀ ^ (n / p)) (z₀ ^ (n / p))
        (pow_ne_zero _ hx) (pow_ne_zero _ hy) (pow_ne_zero _ hz) hf'

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

/-- For an odd prime `p` and a primitive `p`-th root of unity `ζ` in a field `K`,
`x ^ p + y ^ p` factors in `𝓞 K` as `∏ i ∈ Finset.range p, (x + ζ ^ i * y)`. -/
theorem intCast_pow_add_intCast_pow_eq_prod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (x y : ℤ) :
    (x : 𝓞 K) ^ p + (y : 𝓞 K) ^ p =
      ∏ i ∈ Finset.range p, ((x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)) := by
  apply RingOfIntegers.ext
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  let P : Polynomial K := Polynomial.X ^ p - Polynomial.C ((-(y : K)) ^ p)
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C ((-(y : K)) ^ p) hp.out.ne_zero
  have hdeg : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C ((-(y : K)) ^ p)
  have hroots : P.roots = (Multiset.range p).map (ζ ^ · * (-(y : K))) :=
    hζ.nthRoots_eq (a := (-(y : K)) ^ p) rfl
  have hcard : P.roots.card = P.natDegree := by
    rw [hroots, Multiset.card_map, Multiset.card_range, hdeg]
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have heval := congrArg (Polynomial.eval (x : K)) hfac.symm
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    hp_odd.neg_pow, sub_neg_eq_add, hroots, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map] at heval
  change algebraMap (𝓞 K) K ((x : 𝓞 K) ^ p + (y : 𝓞 K) ^ p) =
    algebraMap (𝓞 K) K (∏ i ∈ Finset.range p, ((x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)))
  simp only [map_add, map_pow, map_intCast, map_prod, map_mul]
  rw [heval, Finset.prod_eq_multiset_prod, Finset.range_val]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_neg, sub_neg_eq_add]
  rfl

end IsPrimitiveRoot

namespace IsCyclotomicExtension.Rat

private lemma gcd_eq_one_of_pow_add_pow_eq_pow {p : ℕ} (hp : 0 < p) {x y z : ℤ}
    (hf : x ^ p + y ^ p = z ^ p) (hg : (x.natAbs.gcd y.natAbs).gcd z.natAbs = 1) :
    x.natAbs.gcd y.natAbs = 1 := by
  by_contra hne
  obtain ⟨q, hq, hq_xy⟩ := Nat.exists_prime_and_dvd hne
  have hqx : (q : ℤ) ∣ x := Int.natCast_dvd.mpr (hq_xy.trans (Nat.gcd_dvd_left _ _))
  have hqy : (q : ℤ) ∣ y := Int.natCast_dvd.mpr (hq_xy.trans (Nat.gcd_dvd_right _ _))
  have hqz_pow : (q : ℤ) ∣ z ^ p := hf ▸ dvd_add (dvd_pow hqx hp.ne') (dvd_pow hqy hp.ne')
  have hqz : q ∣ z.natAbs :=
    Int.natCast_dvd.mp ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqz_pow)
  exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd hq_xy hqz)

private lemma gcd_eq_one_of_eq_sub_pow {p : ℕ} (hp : 0 < p) {a b z : ℤ}
    (hsub : b ^ p = z ^ p - a ^ p) (hab : a.natAbs.gcd b.natAbs = 1) :
    a.natAbs.gcd z.natAbs = 1 := by
  by_contra hne
  obtain ⟨q, hq, hq_az⟩ := Nat.exists_prime_and_dvd hne
  have hqa : (q : ℤ) ∣ a := Int.natCast_dvd.mpr (hq_az.trans (Nat.gcd_dvd_left _ _))
  have hqz : (q : ℤ) ∣ z := Int.natCast_dvd.mpr (hq_az.trans (Nat.gcd_dvd_right _ _))
  have hqb : (q : ℤ) ∣ b := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    (hsub ▸ dvd_sub (dvd_pow hqz hp.ne') (dvd_pow hqa hp.ne'))
  exact hq.not_dvd_one (hab ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqa) (Int.natCast_dvd.mp hqb))

private lemma isCoprime_of_gcd_three_eq_one_of_pow_add_pow_eq_pow {p : ℕ} (hp : 0 < p)
    {x y z : ℤ} (hf : x ^ p + y ^ p = z ^ p)
    (hg : (x.natAbs.gcd y.natAbs).gcd z.natAbs = 1) :
    IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have hxy : x.natAbs.gcd y.natAbs = 1 := gcd_eq_one_of_pow_add_pow_eq_pow hp hf hg
  have hxz : x.natAbs.gcd z.natAbs = 1 :=
    gcd_eq_one_of_eq_sub_pow hp (eq_sub_of_add_eq' hf) hxy
  have hyz : y.natAbs.gcd z.natAbs = 1 :=
    gcd_eq_one_of_eq_sub_pow hp (eq_sub_of_add_eq hf) (Nat.gcd_comm x.natAbs y.natAbs ▸ hxy)
  exact ⟨Int.isCoprime_iff_gcd_eq_one.mpr hxy, Int.isCoprime_iff_gcd_eq_one.mpr hxz,
    Int.isCoprime_iff_gcd_eq_one.mpr hyz⟩

/-- Any integer solution `(x₀, y₀, z₀)` to `x₀ ^ p + y₀ ^ p = z₀ ^ p` (`0 < p`) with
`¬ (p : ℤ) ∣ x₀ * y₀ * z₀` factors via a positive common divisor `d > 0` into a pairwise-coprime
integer solution `(x₁, y₁, z₁)` satisfying `¬ (p : ℤ) ∣ x₁ * y₁ * z₁`. -/
theorem exists_pos_mul_isCoprime_of_pow_add_pow_eq_pow {p : ℕ} (hp : 0 < p)
    {x₀ y₀ z₀ : ℤ} (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) (hndvd : ¬ (p : ℤ) ∣ x₀ * y₀ * z₀) :
    ∃ d x₁ y₁ z₁ : ℤ, 0 < d ∧ x₀ = d * x₁ ∧ y₀ = d * y₁ ∧ z₀ = d * z₁ ∧
      x₁ ^ p + y₁ ^ p = z₁ ^ p ∧ IsCoprime x₁ y₁ ∧ IsCoprime x₁ z₁ ∧ IsCoprime y₁ z₁ ∧
      ¬ (p : ℤ) ∣ x₁ * y₁ * z₁ := by
  have hxyz0 : x₀ * y₀ * z₀ ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hx0 : x₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz0)
  set g : ℕ := (x₀.natAbs.gcd y₀.natAbs).gcd z₀.natAbs
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦
    hx0 (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp hg0).1).1)
  set d : ℤ := (g : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr hg_pos
  obtain ⟨x₁, hx₁⟩ : d ∣ x₀ :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  obtain ⟨y₁, hy₁⟩ : d ∣ y₀ :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  obtain ⟨z₁, hz₁⟩ : d ∣ z₀ :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right (x₀.natAbs.gcd y₀.natAbs) z₀.natAbs)
  have hf₁ : x₁ ^ p + y₁ ^ p = z₁ ^ p := mul_left_cancel₀ (pow_ne_zero p hd_pos.ne') (by
    calc d ^ p * (x₁ ^ p + y₁ ^ p) = (d * x₁) ^ p + (d * y₁) ^ p := by ring
      _ = (d * z₁) ^ p := by rw [← hx₁, ← hy₁, ← hz₁, hf]
      _ = d ^ p * z₁ ^ p := by ring)
  have hgcd₁ : (x₁.natAbs.gcd y₁.natAbs).gcd z₁.natAbs = 1 :=
    Nat.eq_of_mul_eq_mul_left hg_pos (by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, mul_one,
        show g * x₁.natAbs = x₀.natAbs by rw [hx₁, Int.natAbs_mul, Int.natAbs_natCast],
        show g * y₁.natAbs = y₀.natAbs by rw [hy₁, Int.natAbs_mul, Int.natAbs_natCast],
        show g * z₁.natAbs = z₀.natAbs by rw [hz₁, Int.natAbs_mul, Int.natAbs_natCast]])
  obtain ⟨hcxy, hcxz, hcyz⟩ := isCoprime_of_gcd_three_eq_one_of_pow_add_pow_eq_pow hp hf₁ hgcd₁
  exact ⟨d, x₁, y₁, z₁, hd_pos, hx₁, hy₁, hz₁, hf₁, hcxy, hcxz, hcyz,
    fun hd ↦ hndvd (hd.trans ⟨d ^ 3, by rw [hx₁, hy₁, hz₁]; ring⟩)⟩

end IsCyclotomicExtension.Rat

/-! ### 2. Pairwise coprimality of the cyclotomic factor ideals -/

namespace IsPrimitiveRoot

section CoprimeIdeals

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- For an odd prime `p` and integers `i ≢ j (mod p)`, the algebraic norm of `ζ ^ i - ζ ^ j` in
`𝓞 K` over `ℤ` equals `p`. -/
theorem norm_toIntegerUnit_zpow_sub_eq_of_not_modEq (hp2 : p ≠ 2) {i j : ℤ}
    (hij : ¬ i ≡ j [ZMOD p]) :
    Algebra.norm ℤ
      ((((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K) -
        (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K)) = p := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  set r : ZMod p := ((i - j : ℤ) : ZMod p)
  have hr0 : r ≠ 0 := fun h0 ↦ hij
    (Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd (i - j) p).mp h0)).symm
  have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun hv ↦ hr0 ((ZMod.val_eq_zero r).mp hv)
  have hcop_r : r.val.Coprime p := (hp.out.coprime_iff_not_dvd.mpr fun hd ↦
    Nat.not_le_of_lt r.val_lt (Nat.le_of_dvd hr_pos hd)).symm
  have hη : IsPrimitiveRoot (ζ ^ r.val) p := hζ.pow_of_coprime r.val hcop_r
  have hrmod : (r.val : ℤ) ≡ i - j [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzpow_eq : ((toIntegerUnit hζ) ^ (i - j) : (𝓞 K)ˣ) = (toIntegerUnit hζ) ^ r.val := by
    rw [← zpow_natCast]; exact ((toIntegerUnit_zpow_eq_iff_modEq hζ).mpr hrmod).symm
  have hη_int : hη.toInteger = (((toIntegerUnit hζ) ^ r.val : (𝓞 K)ˣ) : 𝓞 K) := by
    apply RingOfIntegers.ext; rw [Units.val_pow_eq_pow_val, (val_toIntegerUnit hζ)]
    change ζ ^ r.val = ((hζ.toInteger ^ r.val : 𝓞 K) : K); push_cast; rfl
  have hsub_eq : (((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K) -
      (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) =
      (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) * (hη.toInteger - 1) := by
    have hij_val : (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) * hη.toInteger =
        (((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K) := by
      rw [hη_int, ← hzpow_eq, ← Units.val_mul, ← zpow_add, add_sub_cancel]
    linear_combination -hij_val
  have hnorm_uj : Algebra.norm ℤ (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    have hup : ((((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K)) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, (toIntegerUnit_pow_eq_one hζ), one_zpow, Units.val_one]
    have hnp : (Algebra.norm ℤ (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K)) ^ p = 1 := by
      rw [← map_pow, hup, map_one]
    have habs : (Algebra.norm ℤ (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K)).natAbs = 1 := by
      simpa [hp.out.ne_zero] using congrArg Int.natAbs hnp
    rcases Int.natAbs_eq_iff.mp habs with hn1 | hn1
    · exact hn1
    · simp [hn1, hp_odd.neg_pow] at hnp
  rw [hsub_eq, map_mul, hnorm_uj, one_mul]
  have hη_pow1 : IsPrimitiveRoot (ζ ^ r.val) (p ^ (0 + 1)) := by simpa using hη
  let _ : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by
    simpa using (inferInstance : IsCyclotomicExtension {p} ℚ K)
  exact hη_pow1.norm_toInteger_sub_one_of_prime_ne_two hp2

/-- For an odd prime `p`, coprime integers `x₀, y₀` with `p ∤ x₀ + y₀`, and `i ≢ j (mod p)`, the
principal ideals `(x₀ + ζ ^ i * y₀)` and `(x₀ + ζ ^ j * y₀)` in `𝓞 K` are coprime. -/
theorem isCoprime_span_intCast_add_zpow_mul_of_not_dvd_add (hp2 : p ≠ 2)
    {x₀ y₀ : ℤ} {i j : ℤ} (hc : IsCoprime x₀ y₀) (hxy : ¬ (p : ℤ) ∣ x₀ + y₀)
    (hij : ¬ i ≡ j [ZMOD p]) :
    IsCoprime
      (Ideal.span {(x₀ : 𝓞 K) + (((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K) * y₀})
      (Ideal.span {(x₀ : 𝓞 K) + (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) * y₀}) := by
  set u_i : 𝓞 K := (((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K)
  set u_j : 𝓞 K := (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K)
  set α_i : 𝓞 K := (x₀ : 𝓞 K) + u_i * y₀
  set α_j : 𝓞 K := (x₀ : 𝓞 K) + u_j * y₀
  set I : Ideal (𝓞 K) := Ideal.span {α_i}
  set J : Ideal (𝓞 K) := Ideal.span {α_j}
  obtain ⟨a, b, hab⟩ := hc
  have hmem_diff : u_i - u_j ∈ I ⊔ J := by
    have hαi : α_i ∈ I ⊔ J := Ideal.mem_sup_left (Ideal.subset_span rfl)
    have hαj : α_j ∈ I ⊔ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hy_mem : (u_i - u_j) * (y₀ : 𝓞 K) ∈ I ⊔ J := by
      rw [show (u_i - u_j) * (y₀ : 𝓞 K) = α_i - α_j by dsimp [α_i, α_j]; ring]
      exact (I ⊔ J).sub_mem hαi hαj
    have hx_mem : (u_i - u_j) * (x₀ : 𝓞 K) ∈ I ⊔ J := by
      rw [show (u_i - u_j) * (x₀ : 𝓞 K) = u_i * α_j - u_j * α_i by dsimp [α_i, α_j]; ring]
      exact (I ⊔ J).sub_mem ((I ⊔ J).mul_mem_left u_i hαj) ((I ⊔ J).mul_mem_left u_j hαi)
    have habK : (a : 𝓞 K) * (x₀ : 𝓞 K) + (b : 𝓞 K) * (y₀ : 𝓞 K) = 1 := by exact_mod_cast hab
    have hlin : u_i - u_j =
        (a : 𝓞 K) * ((u_i - u_j) * (x₀ : 𝓞 K)) + (b : 𝓞 K) * ((u_i - u_j) * (y₀ : 𝓞 K)) := by
      linear_combination -((u_i - u_j) * habK)
    rw [hlin]
    exact (I ⊔ J).add_mem ((I ⊔ J).mul_mem_left _ hx_mem) ((I ⊔ J).mul_mem_left _ hy_mem)
  have hnorm_diff : Algebra.norm ℤ (u_i - u_j) = p :=
    (norm_toIntegerUnit_zpow_sub_eq_of_not_modEq hζ) hp2 hij
  have hdiff_ne : u_i - u_j ≠ 0 := fun h0 ↦ hp.out.ne_zero (Int.natCast_eq_zero.mp (by
    rw [h0, Algebra.norm_zero] at hnorm_diff; exact hnorm_diff.symm))
  have habs_span : Ideal.absNorm (Ideal.span {u_i - u_j}) = p := by
    rw [Ideal.absNorm_span_singleton, hnorm_diff, Int.natAbs_natCast]
  have hdvd_p : Ideal.absNorm (I ⊔ J) ∣ p := by
    rw [← habs_span]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem (I ⊔ J) |>.mpr hmem_diff)
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
  · exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.absNorm_eq_one_iff.mp h1)
  · exfalso
    have hP_prime : (Ideal.span {u_i - u_j}).IsPrime :=
      (Ideal.span_singleton_prime hdiff_ne).mpr (Ideal.prime_of_irreducible_absNorm_span
        (habs_span ▸ (Nat.prime_iff.mp hp.out).irreducible))
    have heq_sup : Ideal.span {u_i - u_j} = I ⊔ J := by
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr hmem_diff)
      have hm := congrArg Ideal.absNorm hQ
      rw [map_mul, habs_span, hp_eq] at hm
      rw [hQ, Ideal.absNorm_eq_one_iff.mp
        (Nat.eq_of_mul_eq_mul_left hp.out.pos (hm.symm.trans (mul_one p).symm)), Ideal.mul_top]
    have hP_zeta : Ideal.span {u_i - u_j} = Ideal.span {hζ.toInteger - 1} := by
      let _ : (Ideal.span {u_i - u_j}).IsPrime := hP_prime
      let _ : (Ideal.span {u_i - u_j}).LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p)
          Ideal.IsPrime.ne_top' ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
        simpa [habs_span] using Ideal.absNorm_mem (Ideal.span {u_i - u_j})
      have hζ1 : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
      let _ : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {p} ℚ K)
      exact IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver p 0 K hζ1 _
    have hαi_mem : α_i ∈ Ideal.span {hζ.toInteger - 1} :=
      hP_zeta ▸ heq_sup ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)
    have hui_sub : u_i - 1 ∈ Ideal.span {hζ.toInteger - 1} := by
      let π := Ideal.Quotient.mk (Ideal.span {hζ.toInteger - 1})
      have hπ1 : π hζ.toInteger = 1 := by
        rw [← map_one π, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hunit : Units.map π.toMonoidHom (toIntegerUnit hζ) = 1 := Units.ext (by simp [hπ1])
      exact Ideal.Quotient.eq.mp (congrArg Units.val (by
        rw [map_zpow, hunit, one_zpow] : Units.map π.toMonoidHom ((toIntegerUnit hζ) ^ i) = 1))
    have hxy_mem : ((x₀ + y₀ : ℤ) : 𝓞 K) ∈ Ideal.span {hζ.toInteger - 1} := by
      rw [show ((x₀ + y₀ : ℤ) : 𝓞 K) = α_i - (u_i - 1) * (y₀ : 𝓞 K) by
        dsimp [α_i]; push_cast; ring]
      exact (Ideal.span {hζ.toInteger - 1}).sub_mem hαi_mem
        ((Ideal.span {hζ.toInteger - 1}).mul_mem_right _ hui_sub)
    exact hxy ((IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mp
      (Ideal.mem_span_singleton.mp hxy_mem))

/-- For an odd prime `p`, if `x₀ ^ p + y₀ ^ p = z₀ ^ p` with `IsCoprime x₀ y₀` and `p ∤ z₀`, then
for any `i ≢ j (mod p)` the ideals `(x₀ + ζ ^ i * y₀)` and `(x₀ + ζ ^ j * y₀)` in `𝓞 K` are
coprime. -/
theorem isCoprime_span_intCast_add_zpow_mul (hp2 : p ≠ 2) {x₀ y₀ z₀ : ℤ} {i j : ℤ}
    (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) (hc : IsCoprime x₀ y₀) (hpz : ¬ (p : ℤ) ∣ z₀)
    (hij : ¬ i ≡ j [ZMOD p]) :
    IsCoprime
      (Ideal.span {(x₀ : 𝓞 K) + (((toIntegerUnit hζ) ^ i : (𝓞 K)ˣ) : 𝓞 K) * y₀})
      (Ideal.span {(x₀ : 𝓞 K) + (((toIntegerUnit hζ) ^ j : (𝓞 K)ˣ) : 𝓞 K) * y₀}) := by
  refine (isCoprime_span_intCast_add_zpow_mul_of_not_dvd_add hζ) hp2 hc (fun hxy ↦ hpz ?_) hij
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy ⊢
  have hf_mod : ((x₀ ^ p + y₀ ^ p : ℤ) : ZMod p) = ((z₀ ^ p : ℤ) : ZMod p) :=
    congrArg Int.cast hf
  push_cast at hf_mod hxy
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hf_mod
  exact hf_mod.symm.trans hxy

end CoprimeIdeals

end IsPrimitiveRoot

/-! ### 3. Congruence modulo `p` for `p`-th powers and the four-term unit relation -/

namespace IsCyclotomicExtension.Rat

section CongruenceModP

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

/-- For every algebraic integer `α ∈ 𝓞 K` in a `{p}`-cyclotomic number field, `α ^ p` is congruent
modulo `(p : 𝓞 K)` to a rational integer `m ∈ ℤ`. -/
theorem exists_natCast_dvd_pow_sub_intCast (α : 𝓞 K) :
    ∃ m : ℤ, (p : 𝓞 K) ∣ α ^ p - (m : 𝓞 K) := by
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let P := Ideal.span {(p : 𝓞 K)}
  let π : 𝓞 K →+* 𝓞 K ⧸ P := Ideal.Quotient.mk P
  have hp_nonunit : (p : 𝓞 K) ∈ nonunits (𝓞 K) := by
    rw [mem_nonunits_iff]
    intro hu
    have hmem : (p : 𝓞 K) ∈ Ideal.span {hζ.toInteger - 1} := by
      have hζ1 : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ K) (p ^ (0 + 1)) := by
        simp [hζ]
      let _ : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {p} ℚ K)
      exact p_mem_span_zeta_sub_one p 0 hζ1
    exact hζ.zeta_sub_one_prime'.not_isUnit
      (isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp hmem) hu)
  let _ : CharP (𝓞 K ⧸ P) p := CharP.quotient (𝓞 K) p hp_nonunit
  suffices ∃ m : ℤ, π (α ^ p) = π (m : 𝓞 K) by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hm)⟩
  have hmem_top : α ∈ (⊤ : Subalgebra ℤ (𝓞 K)) := Algebra.mem_top
  rw [← (IsPrimitiveRoot.adjoin_toInteger_eq_top hζ)] at hmem_top
  refine Algebra.adjoin_induction (hx := hmem_top)
    (mem := fun x hx ↦ ?_)
    (algebraMap := fun c ↦ ⟨c ^ p, by simp⟩)
    (add := fun x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩ ↦ ?_)
    (mul := fun x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩ ↦ ?_)
  · rw [Set.mem_singleton_iff.mp hx, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
    exact ⟨1, by simp⟩
  · refine ⟨mx + my, ?_⟩
    rw [map_pow, map_add, add_pow_char, ← map_pow, ← map_pow, hmx, hmy, Int.cast_add, map_add]
  · refine ⟨mx * my, ?_⟩
    rw [mul_pow, map_mul, hmx, hmy, ← map_mul, Int.cast_mul]

/-- For every algebraic integer `α ∈ 𝓞 K` in a `{p}`-cyclotomic number field, `(p : 𝓞 K)` divides
`α ^ p - complexConjRingEquiv p K (α ^ p)`. -/
theorem natCast_dvd_pow_sub_complexConjRingEquiv_pow (α : 𝓞 K) :
    (p : 𝓞 K) ∣ α ^ p - complexConjRingEquiv p K (α ^ p) := by
  obtain ⟨m, hm⟩ := exists_natCast_dvd_pow_sub_intCast (p := p) α
  have hconj : (p : 𝓞 K) ∣ complexConjRingEquiv p K (α ^ p) - (m : 𝓞 K) := by
    simpa only [map_natCast, map_sub, map_intCast] using map_dvd (complexConjRingEquiv p K) hm
  have hsub := dvd_sub hm hconj
  rwa [sub_sub_sub_cancel_right] at hsub

end CongruenceModP

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

open IsCyclotomicExtension.Rat

/-- If `x₀ + ζ * y₀ = ζ ^ c * u₀ * α ^ p` in `𝓞 K`, where `u₀ ∈ (𝓞 K)ˣ` lies in the maximal real
subfield `maximalRealSubfield K`, then `(p : 𝓞 K)` divides
`ζ ^ (-c) * x₀ + ζ ^ (1 - c) * y₀ - ζ ^ c * x₀ - ζ ^ (c - 1) * y₀`. -/
theorem natCast_dvd_zpow_linear_combination_of_eq_mul_pow {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x₀ y₀ c : ℤ} {u₀ : (𝓞 K)ˣ} {α : 𝓞 K}
    (hu₀ : ((u₀ : 𝓞 K) : K) ∈ maximalRealSubfield K)
    (heq : (x₀ : 𝓞 K) + hζ.toInteger * y₀ =
      (((toIntegerUnit hζ) ^ c : (𝓞 K)ˣ) : 𝓞 K) * (u₀ : 𝓞 K) * α ^ p) :
    (p : 𝓞 K) ∣
      (((toIntegerUnit hζ) ^ (-c) : (𝓞 K)ˣ) : 𝓞 K) * x₀ +
        (((toIntegerUnit hζ) ^ (1 - c) : (𝓞 K)ˣ) : 𝓞 K) * y₀ -
        (((toIntegerUnit hζ) ^ c : (𝓞 K)ˣ) : 𝓞 K) * x₀ -
        (((toIntegerUnit hζ) ^ (c - 1) : (𝓞 K)ˣ) : 𝓞 K) * y₀ := by
  set zpowK : ℤ → 𝓞 K := fun k ↦ (((toIntegerUnit hζ) ^ k : (𝓞 K)ˣ) : 𝓞 K)
  have hu₀_conj : complexConjRingEquiv p K (u₀ : 𝓞 K) = (u₀ : 𝓞 K) :=
    RingOfIntegers.ext (by
      rw [coe_complexConjRingEquiv_apply, (complexConj_apply_eq_self_iff p K _).mpr hu₀])
  have hζ_conj (k : ℤ) : complexConjRingEquiv p K (zpowK k) = zpowK (-k) := by
    dsimp only [zpowK]
    rw [← val_complexConjUnits_apply, (complexConjUnits_toIntegerUnit_zpow hζ)]
  have hζ1_conj : complexConjRingEquiv p K hζ.toInteger = zpowK (-1) := by
    simpa only [zpowK, zpow_one, (val_toIntegerUnit hζ)] using hζ_conj 1
  have heq_conj : (x₀ : 𝓞 K) + zpowK (-1) * y₀ =
      zpowK (-c) * (u₀ : 𝓞 K) * complexConjRingEquiv p K (α ^ p) := by
    simpa only [zpowK, map_add, map_mul, map_intCast, hζ1_conj, hζ_conj, hu₀_conj] using
      congrArg (complexConjRingEquiv p K) heq
  have hmul_zpow (a b : ℤ) : zpowK a * zpowK b = zpowK (a + b) := by
    dsimp only [zpowK]; rw [← Units.val_mul, ← zpow_add]
  have h1 : zpowK (-c) * x₀ + zpowK (1 - c) * y₀ = (u₀ : 𝓞 K) * α ^ p := by
    have hm : zpowK (-c) * ((x₀ : 𝓞 K) + hζ.toInteger * y₀) =
        zpowK (-c) * (zpowK c * (u₀ : 𝓞 K) * α ^ p) := congrArg (zpowK (-c) * ·) heq
    have h1c : zpowK (-c) * hζ.toInteger = zpowK (1 - c) := by
      have h1z : hζ.toInteger = zpowK 1 := by simp [zpowK]
      rw [h1z, hmul_zpow]; congr 1; omega
    have hcancel : zpowK (-c) * zpowK c = 1 := by
      rw [hmul_zpow, neg_add_cancel]; simp [zpowK]
    calc zpowK (-c) * x₀ + zpowK (1 - c) * y₀
      _ = zpowK (-c) * ((x₀ : 𝓞 K) + hζ.toInteger * y₀) := by rw [← h1c]; ring
      _ = (zpowK (-c) * zpowK c) * ((u₀ : 𝓞 K) * α ^ p) := by rw [hm]; ring
      _ = (u₀ : 𝓞 K) * α ^ p := by rw [hcancel, one_mul]
  have h2 : zpowK c * x₀ + zpowK (c - 1) * y₀ =
      (u₀ : 𝓞 K) * complexConjRingEquiv p K (α ^ p) := by
    have hm := congrArg (zpowK c * ·) heq_conj
    have hc1 : zpowK c * zpowK (-1) = zpowK (c - 1) := by rw [hmul_zpow]; rfl
    have hcancel : zpowK c * zpowK (-c) = 1 := by
      rw [hmul_zpow, add_neg_cancel]; simp [zpowK]
    calc zpowK c * x₀ + zpowK (c - 1) * y₀
      _ = zpowK c * ((x₀ : 𝓞 K) + zpowK (-1) * y₀) := by rw [← hc1]; ring
      _ = (zpowK c * zpowK (-c)) * ((u₀ : 𝓞 K) * complexConjRingEquiv p K (α ^ p)) := by
          rw [hm]; ring
      _ = (u₀ : 𝓞 K) * complexConjRingEquiv p K (α ^ p) := by rw [hcancel, one_mul]
  have hdiff : zpowK (-c) * x₀ + zpowK (1 - c) * y₀ - zpowK c * x₀ - zpowK (c - 1) * y₀ =
      (u₀ : 𝓞 K) * (α ^ p - complexConjRingEquiv p K (α ^ p)) := by linear_combination h1 - h2
  change (p : 𝓞 K) ∣ zpowK (-c) * x₀ + zpowK (1 - c) * y₀ - zpowK c * x₀ - zpowK (c - 1) * y₀
  rw [hdiff]
  exact dvd_mul_of_dvd_right (natCast_dvd_pow_sub_complexConjRingEquiv_pow α) _

/-! ### 4. First case of Fermat's Last Theorem for regular primes `p > 3` -/

section ZModLinearCombination

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- If `(p : 𝓞 K)` divides `∑ j : ZMod p, (f j : 𝓞 K) * ζ ^ j.val` for `f : ZMod p → ℤ`, then
every coefficient `f j` is congruent to `f (-1)` modulo `p`. -/
theorem modEq_neg_one_of_natCast_dvd_sum_zmod_mul_pow {f : ZMod p → ℤ}
    (hdvd : (p : 𝓞 K) ∣ ∑ j : ZMod p, (f j : 𝓞 K) * hζ.toInteger ^ j.val) :
    ∀ j : ZMod p, f j ≡ f (-1) [ZMOD p] := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hrange : Finset.range p = Finset.range (p - 1 + 1) := congrArg Finset.range hp_sub.symm
  have hcast_pm1 : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left (by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (by rw [hp_sub, ZMod.natCast_self] : ((p - 1 + 1 : ℕ) : ZMod p) = 0))
  have hgeom : hζ.toInteger ^ (p - 1) = -∑ i ∈ Finset.range (p - 1), hζ.toInteger ^ i := by
    have hg := hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp1
    rw [hrange, Finset.sum_range_succ] at hg; exact eq_neg_of_add_eq_zero_right hg
  have hsum_eq : ∑ j : ZMod p, (f j : 𝓞 K) * hζ.toInteger ^ j.val =
      ∑ i ∈ Finset.range p, (f (i : ZMod p) : 𝓞 K) * hζ.toInteger ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (f (i : ZMod p) : 𝓞 K) * hζ.toInteger ^ i) p]
    let e : Fin p ≃ ZMod p :=
      ⟨fun k ↦ k.val, fun j ↦ ⟨j.val, j.val_lt⟩,
        fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt), fun j ↦ ZMod.natCast_zmod_val j⟩
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp [e]
  have hsum_basis : ∑ j : ZMod p, (f j : 𝓞 K) * hζ.toInteger ^ j.val =
      ∑ i ∈ Finset.range (p - 1), ((f (i : ZMod p) - f (-1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i := by
    rw [hsum_eq, hrange, Finset.sum_range_succ, hcast_pm1, hgeom, mul_neg,
      Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  obtain ⟨β, hβ⟩ := hdvd
  set B := hζ.integralPowerBasis.basis
  have hdim : hζ.integralPowerBasis.dim = p - 1 := (integralPowerBasis_dim_of_prime hζ)
  have hB_gen (k : Fin hζ.integralPowerBasis.dim) : B k = hζ.toInteger ^ (k : ℕ) := by
    rw [PowerBasis.coe_basis, hζ.integralPowerBasis_gen]
  have hsum_B :
      ∑ i ∈ Finset.range (p - 1), ((f (i : ZMod p) - f (-1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i =
        ∑ k : Fin hζ.integralPowerBasis.dim, (f (k.val : ZMod p) - f (-1)) • B k := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i ↦ ((f (i : ZMod p) - f (-1) : ℤ) : 𝓞 K) * hζ.toInteger ^ i) (p - 1)]
    exact Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i ↦ by
      simp only [finCongr_apply, Fin.val_cast, hB_gen, zsmul_eq_mul]
  intro j
  by_cases hj : j.val < p - 1
  · let k : Fin hζ.integralPowerBasis.dim := ⟨j.val, hdim ▸ hj⟩
    let φ : 𝓞 K →ₗ[ℤ] ℤ := (Finsupp.lapply k).comp B.repr.toLinearMap
    have hcoord := congrArg φ (hsum_B.symm.trans (hsum_basis.symm.trans hβ))
    have hlhs : φ (∑ m : Fin hζ.integralPowerBasis.dim,
        (f (m.val : ZMod p) - f (-1)) • B m) = f j - f (-1) := by
      rw [map_sum]
      have hterm (m : Fin hζ.integralPowerBasis.dim) :
          φ ((f (m.val : ZMod p) - f (-1)) • B m) =
            if m = k then f (m.val : ZMod p) - f (-1) else 0 := by
        rw [LinearMap.comp_apply, map_zsmul, LinearEquiv.coe_coe, B.repr_self,
          Finsupp.lapply_apply, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp only [Finset.mem_univ, ite_true, k, ZMod.natCast_zmod_val]
    have hrhs : φ ((p : 𝓞 K) * β) = (p : ℤ) * φ β := by
      rw [show (p : 𝓞 K) * β = (p : ℤ) • β by rw [zsmul_eq_mul, Int.cast_natCast], map_zsmul,
        smul_eq_mul]
    rw [hlhs, hrhs] at hcoord
    exact Int.modEq_iff_dvd.mpr ⟨-φ β, by linear_combination -hcoord⟩
  · have hj_eq : j.val = p - 1 := by have := j.val_lt; omega
    rw [show j = -1 by rw [← ZMod.natCast_zmod_val j, hj_eq, hcast_pm1]]

/-- If `(p : 𝓞 K)` divides `∑ j : ZMod p, (f j : 𝓞 K) * ζ ^ j.val` and strictly fewer than `p`
indices in `ZMod p` have `f j ≠ 0`, then `p` divides `f j` for every `j : ZMod p`. -/
theorem dvd_of_natCast_dvd_sum_zmod_mul_pow_of_card_lt {f : ZMod p → ℤ}
    (hcard : (Finset.univ.filter (fun j : ZMod p ↦ f j ≠ 0)).card < p)
    (hdvd : (p : 𝓞 K) ∣ ∑ j : ZMod p, (f j : 𝓞 K) * hζ.toInteger ^ j.val) :
    ∀ j : ZMod p, (p : ℤ) ∣ f j := by
  have hmod := (modEq_neg_one_of_natCast_dvd_sum_zmod_mul_pow hζ) hdvd
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ZMod p, f j₀ = 0 := by
    by_contra! hall
    rw [Finset.filter_eq_self.mpr fun j _ ↦ hall j, Finset.card_univ, ZMod.card] at hcard
    exact lt_irrefl p hcard
  have hneg1 : f (-1) ≡ 0 [ZMOD p] := by simpa only [hj₀] using (hmod j₀).symm
  exact fun j ↦ Int.modEq_zero_iff_dvd.mp ((hmod j).trans hneg1)

end ZModLinearCombination

end IsPrimitiveRoot

namespace IsCyclotomicExtension.Rat

section RegularFermatProof

private lemma exists_unit_mul_pow_of_pow_add_pow_eq_pow {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hreg : ¬ p ∣ NumberField.classNumber K) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {x₀ y₀ z₀ : ℤ} (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) (hc : IsCoprime x₀ y₀)
    (hpz : ¬ (p : ℤ) ∣ z₀) :
    ∃ (c : ℤ) (u₀ : (𝓞 K)ˣ) (α : 𝓞 K),
      ((u₀ : 𝓞 K) : K) ∈ maximalRealSubfield K ∧
        (x₀ : 𝓞 K) + hζ.toInteger * y₀ =
          (((IsPrimitiveRoot.toIntegerUnit hζ) ^ c : (𝓞 K)ˣ) : 𝓞 K) * (u₀ : 𝓞 K) * α ^ p := by
  have hprod_el : ∏ i ∈ Finset.range p,
      ((x₀ : 𝓞 K) + (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (i : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * y₀) =
      (z₀ : 𝓞 K) ^ p := by
    rw [← (by exact_mod_cast hf : (x₀ : 𝓞 K) ^ p + (y₀ : 𝓞 K) ^ p = (z₀ : 𝓞 K) ^ p),
      IsPrimitiveRoot.intCast_pow_add_intCast_pow_eq_prod hp2 hζ x₀ y₀]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, (IsPrimitiveRoot.val_toIntegerUnit hζ)]
  have hprod_id : ∏ i ∈ Finset.range p,
      Ideal.span {(x₀ : 𝓞 K) +
        (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (i : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * y₀} =
      (Ideal.span {(z₀ : 𝓞 K)}) ^ p := by
    rw [Ideal.prod_span_singleton, hprod_el, Ideal.span_singleton_pow]
  have hcop_pair : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j →
      IsCoprime
        (Ideal.span {(x₀ : 𝓞 K) +
          (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (i : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * y₀})
        (Ideal.span {(x₀ : 𝓞 K) +
          (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (j : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * y₀}) := by
    intro i hi j hj hij
    refine (IsPrimitiveRoot.isCoprime_span_intCast_add_zpow_mul hζ) hp2 hf hc hpz ?_
    rwa [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  obtain ⟨I, hI⟩ := Finset.exists_eq_pow_of_mul_eq_pow_of_coprime hcop_pair hprod_id 1
    (Finset.mem_range.mpr hp.out.one_lt)
  rw [Nat.cast_one, zpow_one, (IsPrimitiveRoot.val_toIntegerUnit hζ)] at hI
  have hel_ne : (x₀ : 𝓞 K) + hζ.toInteger * y₀ ≠ 0 := fun h0 ↦ by
    have hK0 : (x₀ : K) + ζ * (y₀ : K) = 0 := by
      have hv := congrArg (algebraMap (𝓞 K) K) h0
      rwa [map_add, map_mul, map_intCast, map_intCast, map_zero,
        ← RingOfIntegers.coe_eq_algebraMap] at hv
    have hK_conj : (x₀ : K) + ζ⁻¹ * (y₀ : K) = 0 := by
      simpa only [map_add, map_mul, map_intCast, map_zero,
        IsPrimitiveRoot.complexConj_apply hζ] using
        congrArg (complexConj p K) hK0
    have hsubK : (ζ - ζ⁻¹) * (y₀ : K) = 0 := by linear_combination hK0 - hK_conj
    have hζ_ne_inv : ζ - ζ⁻¹ ≠ 0 := fun hsub0 ↦ by
      have hsq : ζ ^ 2 = 1 := by
        rw [sq]; nth_rw 2 [sub_eq_zero.mp hsub0]; exact mul_inv_cancel₀ (hζ.ne_zero hp.out.ne_zero)
      exact hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by have := hp.out.two_le; omega) hsq
    have hy0 : y₀ = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hsubK).resolve_left hζ_ne_inv)
    have hx0 : x₀ = 0 := by simpa [hy0] using hK0
    have hz0 : z₀ = 0 := (pow_eq_zero_iff hp.out.ne_zero).mp
      (by simpa [hx0, hy0, hp.out.ne_zero] using hf.symm)
    exact hpz (hz0 ▸ dvd_zero _)
  have hI_ne : I ≠ 0 := fun hI0 ↦ hel_ne (by
    rwa [hI0, zero_pow hp.out.ne_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hI)
  let I₀ : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI_ne⟩
  have hcl_pow : (ClassGroup.mk0 I₀) ^ p = 1 := by
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    exact (hI ▸ ⟨(x₀ : 𝓞 K) + hζ.toInteger * y₀, rfl⟩ : (I ^ p).IsPrincipal)
  have hord1 : orderOf (ClassGroup.mk0 I₀) = 1 :=
    (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hcl_pow)).resolve_right
      fun hp_eq ↦ hreg (hp_eq ▸ orderOf_dvd_card)
  have hc1 : ClassGroup.mk0 I₀ = 1 := orderOf_eq_one_iff.mp hord1
  rw [ClassGroup.mk0_eq_one_iff] at hc1
  obtain ⟨α, hα⟩ := hc1
  change I = Ideal.span {α} at hα
  obtain ⟨u, hu⟩ : Associated (α ^ p) ((x₀ : 𝓞 K) + hζ.toInteger * y₀) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_pow, ← hα, hI]
  have hcop_u : IsCoprime (u : 𝓞 K) (p : 𝓞 K) := ⟨(u⁻¹ : (𝓞 K)ˣ), 0, by simp⟩
  obtain ⟨k, hk_prim, -⟩ :=
    IsPrimitiveRoot.exists_isEisensteinPrimary_toIntegerUnit_zpow_mul hp2 hζ hcop_u
  let u₀ : (𝓞 K)ˣ := (IsPrimitiveRoot.toIntegerUnit hζ) ^ k * u
  refine ⟨-k, u₀, α,
    (IsPrimitiveRoot.unit_mem_maximalRealSubfield_iff_isEisensteinPrimary hζ hp2 u₀).mpr
      (by simpa [u₀] using hk_prim), ?_⟩
  have humul : (IsPrimitiveRoot.toIntegerUnit hζ) ^ (-k) * u₀ = u := by simp [u₀, ← mul_assoc]
  rw [← Units.val_mul, humul, ← hu, mul_comm]

private lemma dvd_sub_of_pow_add_pow_eq_pow {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hreg : ¬ p ∣ NumberField.classNumber K) {x₀ y₀ z₀ : ℤ}
    (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) (hc : IsCoprime x₀ y₀)
    (hndvd : ¬ (p : ℤ) ∣ x₀ * y₀ * z₀) : (p : ℤ) ∣ x₀ - y₀ := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by
    by_contra! hlt
    exact absurd ((show p = 4 by omega) ▸ hp.out) (by decide)
  have hpx : ¬ (p : ℤ) ∣ x₀ := fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hpy : ¬ (p : ℤ) ∣ y₀ := fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hpz : ¬ (p : ℤ) ∣ z₀ := fun h ↦ hndvd (dvd_mul_of_dvd_right h _)
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨c, u₀, α, hu₀, heq⟩ :=
    exists_unit_mul_pow_of_pow_add_pow_eq_pow hp2 hreg hζ hf hc hpz
  have hcong := (IsPrimitiveRoot.natCast_dvd_zpow_linear_combination_of_eq_mul_pow hζ) hu₀ heq
  set γ : ZMod p := (c : ZMod p)
  let f : ZMod p → ℤ := fun j ↦
    (if j = -γ then x₀ else 0) + (if j = 1 - γ then y₀ else 0) -
      (if j = γ then x₀ else 0) - (if j = γ - 1 then y₀ else 0)
  have hzpow_zmod (k : ℤ) :
      (((IsPrimitiveRoot.toIntegerUnit hζ) ^ k : (𝓞 K)ˣ) : 𝓞 K) =
        hζ.toInteger ^ (k : ZMod p).val := by
    have hmod : ((k : ZMod p).val : ℤ) ≡ k [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← (IsPrimitiveRoot.toIntegerUnit_zpow_eq_iff_modEq hζ).mpr hmod, zpow_natCast,
      Units.val_pow_eq_pow_val, IsPrimitiveRoot.val_toIntegerUnit hζ]
  have hsingle (a : ZMod p) (m : ℤ) : ((hζ.toInteger ^ a.val : 𝓞 K) * (m : 𝓞 K)) =
      ∑ j : ZMod p, ((if j = a then m else 0 : ℤ) : 𝓞 K) * hζ.toInteger ^ j.val := by
    have hs : ∑ j : ZMod p, ((if j = a then m else 0 : ℤ) : 𝓞 K) * hζ.toInteger ^ j.val =
        ∑ j : ZMod p, if j = a then (m : 𝓞 K) * hζ.toInteger ^ j.val else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hs, Finset.sum_ite_eq']; simp [mul_comm]
  have hsum_f :
      (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (-c) : (𝓞 K)ˣ) : 𝓞 K) * x₀ +
        (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (1 - c) : (𝓞 K)ˣ) : 𝓞 K) * y₀ -
        (((IsPrimitiveRoot.toIntegerUnit hζ) ^ c : (𝓞 K)ˣ) : 𝓞 K) * x₀ -
        (((IsPrimitiveRoot.toIntegerUnit hζ) ^ (c - 1) : (𝓞 K)ˣ) : 𝓞 K) * y₀ =
        ∑ j : ZMod p, (f j : 𝓞 K) * hζ.toInteger ^ j.val := by
    rw [hzpow_zmod (-c), hzpow_zmod (1 - c), hzpow_zmod c, hzpow_zmod (c - 1),
      show ((-c : ℤ) : ZMod p) = -γ from Int.cast_neg c,
      show ((1 - c : ℤ) : ZMod p) = 1 - γ by push_cast; rfl,
      show ((c - 1 : ℤ) : ZMod p) = γ - 1 by push_cast; rfl,
      hsingle (-γ) x₀, hsingle (1 - γ) y₀, hsingle γ x₀, hsingle (γ - 1) y₀,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; push_cast; ring
  rw [hsum_f] at hcong
  have hcard : (Finset.univ.filter (fun j : ZMod p ↦ f j ≠ 0)).card < p := by
    have hsub : Finset.univ.filter (fun j : ZMod p ↦ f j ≠ 0) ⊆ {-γ, 1 - γ, γ, γ - 1} := by
      intro j hj
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact (Finset.mem_filter.mp hj).2 (by simp [f, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2])
    have hle4 : ({-γ, 1 - γ, γ, γ - 1} : Finset (ZMod p)).card ≤ 4 := by
      calc ({-γ, 1 - γ, γ, γ - 1} : Finset (ZMod p)).card
        _ ≤ ({1 - γ, γ, γ - 1} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({γ, γ - 1} : Finset (ZMod p)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({γ - 1} : Finset (ZMod p)).card + 1 + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans hle4) (by omega)
  have hall := (IsPrimitiveRoot.dvd_of_natCast_dvd_sum_zmod_mul_pow_of_card_lt hζ) hcard hcong
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := fun h20 ↦ by
    have hle : p ≤ 2 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp h20); omega
  have h_neq_1m : -γ ≠ 1 - γ := fun heq_g ↦
    zero_ne_one (by linear_combination heq_g : (0 : ZMod p) = 1)
  by_cases hγ0 : γ = 0
  · have h1_neg1 : (1 : ZMod p) ≠ -1 := fun h1m ↦ h2_ne_zero (by linear_combination h1m)
    have hf1 : f 1 = y₀ := by simp [f, hγ0, h1_neg1]
    exact (hpy (hf1 ▸ hall 1)).elim
  · have h_neq_g : -γ ≠ γ := fun heq_g ↦
      hγ0 ((mul_eq_zero.mp (show (2 : ZMod p) * γ = 0 by linear_combination -heq_g)).resolve_left
        h2_ne_zero)
    by_cases h2g1 : -γ = γ - 1
    · have hf_ng : f (-γ) = x₀ - y₀ := by
        dsimp only [f]; split_ifs <;> first | contradiction | ring
      exact hf_ng ▸ hall (-γ)
    · have hf_ng : f (-γ) = x₀ := by
        dsimp only [f]; split_ifs <;> first | contradiction | ring
      exact (hpx (hf_ng ▸ hall (-γ))).elim

/-- First case of Fermat's Last Theorem for regular primes `p > 3`: if `K` is a `{p}`-cyclotomic
number field whose class number is not divisible by `p`, then every integer solution
`x₀ ^ p + y₀ ^ p = z₀ ^ p` satisfies `(p : ℤ) ∣ x₀ * y₀ * z₀`. -/
theorem dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hreg : ¬ p ∣ NumberField.classNumber K)
    {x₀ y₀ z₀ : ℤ} (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) :
    (p : ℤ) ∣ x₀ * y₀ * z₀ := by
  by_contra hndvd
  obtain ⟨d, x₁, y₁, z₁, -, -, -, -, hf₁, hcxy, hcxz, -, hndvd₁⟩ :=
    exists_pos_mul_isCoprime_of_pow_add_pow_eq_pow hp.out.pos hf hndvd
  have hxy : (p : ℤ) ∣ x₁ - y₁ := dvd_sub_of_pow_add_pow_eq_pow hp3 hreg hf₁ hcxy hndvd₁
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hf₁_perm : x₁ ^ p + (-z₁) ^ p = (-y₁) ^ p := by
    rw [hp_odd.neg_pow, hp_odd.neg_pow]; linear_combination hf₁
  have hndvd₁_perm : ¬ (p : ℤ) ∣ x₁ * (-z₁) * (-y₁) := by
    rwa [show x₁ * (-z₁) * (-y₁) = x₁ * y₁ * z₁ by ring]
  have hxz : (p : ℤ) ∣ x₁ + z₁ := by
    simpa only [sub_neg_eq_add] using
      dvd_sub_of_pow_add_pow_eq_pow hp3 hreg hf₁_perm hcxz.neg_right hndvd₁_perm
  have hflt : (p : ℤ) ∣ x₁ + y₁ - z₁ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hf_mod : ((x₁ ^ p + y₁ ^ p : ℤ) : ZMod p) = ((z₁ ^ p : ℤ) : ZMod p) :=
      congrArg Int.cast hf₁
    push_cast at hf_mod ⊢
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hf_mod
    exact sub_eq_zero.mpr hf_mod
  have h3x : (p : ℤ) ∣ 3 * x₁ :=
    (show 3 * x₁ = (x₁ + y₁ - z₁) + (x₁ - y₁) + (x₁ + z₁) by ring) ▸ dvd_add (dvd_add hflt hxy) hxz
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h3x with hp3_dvd | hpx₁
  · have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hp3_dvd); omega
  · exact hndvd₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpx₁ _) _)

/-- Contradiction form of the first case of Fermat's Last Theorem for regular primes `p > 3`: if
`p` does not divide the class number of `K` and `(p : ℤ) ∤ x₀ * y₀ * z₀`, then
`x₀ ^ p + y₀ ^ p ≠ z₀ ^ p`. -/
theorem not_pow_add_pow_eq_pow_of_not_dvd_classNumber
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hreg : ¬ p ∣ NumberField.classNumber K)
    {x₀ y₀ z₀ : ℤ} (hndvd : ¬ (p : ℤ) ∣ x₀ * y₀ * z₀) :
    x₀ ^ p + y₀ ^ p ≠ z₀ ^ p :=
  fun hf ↦ hndvd (dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber hp3 K hreg hf)

/-- Specialization of the first case of Fermat's Last Theorem for regular primes `p > 3` to
`CyclotomicField p ℚ`. -/
theorem dvd_mul_of_pow_add_pow_eq_pow_cyclotomicField {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hreg : ¬ p ∣ NumberField.classNumber (CyclotomicField p ℚ)) {x₀ y₀ z₀ : ℤ}
    (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) : (p : ℤ) ∣ x₀ * y₀ * z₀ := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber hp3 (CyclotomicField p ℚ) hreg hf

end RegularFermatProof
end IsCyclotomicExtension.Rat

namespace Complex

/-- Concrete complex specialization of the first case of Fermat's Last Theorem for regular primes
`p > 3` on `Complex.primeCyclotomicField p = ℚ(exp (2 * π * I / p))`. -/
theorem dvd_mul_of_pow_add_pow_eq_pow_primeCyclotomicField {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hreg : ¬ p ∣ NumberField.classNumber (primeCyclotomicField p)) {x₀ y₀ z₀ : ℤ}
    (hf : x₀ ^ p + y₀ ^ p = z₀ ^ p) : (p : ℤ) ∣ x₀ * y₀ * z₀ :=
  IsCyclotomicExtension.Rat.dvd_mul_of_pow_add_pow_eq_pow_of_not_dvd_classNumber
    hp3 (primeCyclotomicField p) hreg hf

/-! ### 5. Non-vacuity and concrete specializations at `p = 5` and `p = 3` -/

/-- The `5`-th cyclotomic subfield `Complex.primeCyclotomicField 5` inside `ℂ` has class number
`1`. -/
theorem classNumber_primeCyclotomicField_five :
    NumberField.classNumber (primeCyclotomicField 5) = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    (IsCyclotomicExtension.Rat.five_pid (primeCyclotomicField 5))

/-- The prime `5` is regular: `5` does not divide the class number of
`Complex.primeCyclotomicField 5`. -/
theorem not_five_dvd_classNumber_primeCyclotomicField :
    ¬ 5 ∣ NumberField.classNumber (primeCyclotomicField 5) := by
  rw [classNumber_primeCyclotomicField_five]; decide

/-- Unconditional first case of Fermat's Last Theorem for exponent `5`, obtained by instantiating
the regular-prime theorem on `Complex.primeCyclotomicField 5`: every integer solution to
`x₀ ^ 5 + y₀ ^ 5 = z₀ ^ 5` satisfies `(5 : ℤ) ∣ x₀ * y₀ * z₀`. -/
theorem five_dvd_mul_of_pow_five_add_pow_five_eq_pow_five {x₀ y₀ z₀ : ℤ}
    (hf : x₀ ^ 5 + y₀ ^ 5 = z₀ ^ 5) : (5 : ℤ) ∣ x₀ * y₀ * z₀ := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact dvd_mul_of_pow_add_pow_eq_pow_primeCyclotomicField
    (by decide : 3 < 5) not_five_dvd_classNumber_primeCyclotomicField hf

/-- Unconditional contradiction form of the first case of Fermat's Last Theorem for exponent `5`:
no integers `x₀, y₀, z₀` with `(5 : ℤ) ∤ x₀ * y₀ * z₀` satisfy `x₀ ^ 5 + y₀ ^ 5 = z₀ ^ 5`. -/
theorem not_pow_five_add_pow_five_eq_pow_five_of_not_dvd {x₀ y₀ z₀ : ℤ}
    (hndvd : ¬ (5 : ℤ) ∣ x₀ * y₀ * z₀) : x₀ ^ 5 + y₀ ^ 5 ≠ z₀ ^ 5 :=
  fun hf ↦ hndvd (five_dvd_mul_of_pow_five_add_pow_five_eq_pow_five hf)

/-- Companion statement for `p = 3`: `Complex.primeCyclotomicField 3` has class number `1` and full
Fermat's Last Theorem over `ℤ` holds for exponent `3`. -/
theorem classNumber_primeCyclotomicField_three_and_flt_three :
    NumberField.classNumber (primeCyclotomicField 3) = 1 ∧ FermatLastTheoremWith ℤ 3 :=
  ⟨NumberField.classNumber_eq_one_iff.mpr
      (IsCyclotomicExtension.Rat.three_pid (primeCyclotomicField 3)),
    fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree⟩

end Complex

end Papers.arxiv_1110_4445
