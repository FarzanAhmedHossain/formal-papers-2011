module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Hesam Sharifi,
"Some Results for the Apostol-Genocchi Polynomials of Higher Order", arXiv:1104.1501 (v1),
https://arxiv.org/abs/1104.1501. Original paper copyright (c) 2011 Hassan Jolany and Hesam
Sharifi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi

import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Multiplication Formulas, Multiple Alternating Sums, and Howard-Type Recurrences

This module formalizes the multiple alternating sums from Section 1 (p. 5) and all of Section 2
(pp. 5–9) of Hassan Jolany and Hesam Sharifi, *"Some results for the Apostol-Genocchi polynomials
of higher order"* (`arXiv:1104.1501v1`), building on
`PaperLib.NumberTheory.BernoulliPolynomial.ApostolGenocchi`: Luo's simplex
`Bernoulli.multiIndexSimplex`, multiple and weighted alternating power sums `Bernoulli.multiAltSum`,
`Bernoulli.weightedAltSum`, and `Bernoulli.altPowerSum`, their formal exponential generating series
and weight-slice decomposition, odd and even Raabe-type multiplication formulas, closed-form
evaluations of $Z_n^{(l)}(m; \lambda)$, Howard-type recurrences, single-slice counterexamples for
$l \ge 2$, verbatim $l = 1$ recurrences, and lowering orders over $\mathbb{C}$.

## Main declarations

- `Bernoulli.multiIndexSimplex`, `Bernoulli.multiAltSum`, `Bernoulli.weightedAltSum`,
  `Bernoulli.altPowerSum`, `Bernoulli.multiAltSum_one_order`,
  `PowerSeries.coeff_pow_sum_C_mul_rescale_exp`,
  `Bernoulli.sum_multiIndexBox_pow_eq_sum_multiAltSum`
- `apostolGenocchi_mul_of_odd_complex`, `apostolGenocchi_mul_of_odd_complex_tsum`,
  `apostolGenocchi_one_mul_of_odd`, `apostolGenocchi_one_mul_of_odd_tsum`,
  `Polynomial.aeval_genocchi_mul_of_odd`, `Polynomial.eval_genocchi_mul_of_odd`
- `apostolGenocchi_mul_of_even_complex`, `apostolGenocchi_mul_of_even_complex_tsum`,
  `apostolGenocchi_one_mul_of_even_norlund`, `apostolGenocchi_one_mul_of_even_norlund_tsum`,
  `not_summable_norlundBernoulli_cor25_neg_one`, `Polynomial.aeval_genocchi_mul_of_even`,
  `Polynomial.eval_genocchi_mul_of_even`
- `Bernoulli.multiAltSum_eq_sum_apostolGenocchi`,
  `Bernoulli.multiAltSum_eq_sum_apostolGenocchi_complex`,
  `Bernoulli.multiAltSum_one_eq_sum_apostolGenocchi`
- `apostolGenocchiNumber_odd_pow_mul_sub`, `apostolGenocchiNumber_one_odd_pow_sub`,
  `apostolGenocchiNumber_one_order_odd_recurrence`, `genocchiNumber_odd_recurrence`,
  `apostolGenocchiNumber_even_pow_mul_sub`, `apostolGenocchiNumber_one_order_even_recurrence`,
  `apostolGenocchiNumber_one_even_pow_sub`, `genocchiNumber_even_recurrence`,
  `apostolGenocchiNumber_lowering_order_complex`

## Source correspondence

- `arXiv:1104.1501v1`, Section 1 (`main.tex:278-289`) & Section 2 (`main.tex:395-420`):
  `Bernoulli.multiIndexSimplex`, `Bernoulli.multiIndexSimplex_def`,
  `Bernoulli.mem_multiIndexSimplex`, `Bernoulli.multiAltSum`, `Bernoulli.multiAltSum_def`,
  `Bernoulli.multiAltSum_zero_order`, `Bernoulli.map_multiAltSum`, `Bernoulli.weightedAltSum`,
  `Bernoulli.weightedAltSum_def`, `Bernoulli.altPowerSum`, `Bernoulli.altPowerSum_def`,
  `Bernoulli.weightedAltSum_one`, `Bernoulli.multiAltSum_one_order`,
  `Bernoulli.multiAltSum_zero_left`, `PowerSeries.coeff_pow_sum_C_mul_rescale_exp`,
  `Bernoulli.sum_multiIndexBox_pow_eq_sum_multiAltSum`
- `arXiv:1104.1501v1`, Section 2, Theorem 2.1 (Eq. (1), `main.tex:298-306`) & Corollaries 2.2–2.3
  (`main.tex:341-345,349-352`):
  `apostolGenocchi_mul_of_odd_complex`, `apostolGenocchi_mul_of_odd_complex_tsum`,
  `apostolGenocchi_one_mul_of_odd`, `apostolGenocchi_one_mul_of_odd_tsum`,
  `Polynomial.aeval_genocchi_mul_of_odd`, `Polynomial.eval_genocchi_mul_of_odd`
- `arXiv:1104.1501v1`, Section 2, Theorem 2.4 (`main.tex:354-358`) & Corollaries 2.5–2.6
  (`main.tex:377-382,386-389`):
  `apostolGenocchi_mul_of_even_complex`, `apostolGenocchi_mul_of_even_complex_tsum`,
  `apostolGenocchi_one_mul_of_even_norlund`, `apostolGenocchi_one_mul_of_even_norlund_tsum`,
  `not_summable_norlundBernoulli_cor25_neg_one`, `Polynomial.aeval_genocchi_mul_of_even`,
  `Polynomial.eval_genocchi_mul_of_even`
- `arXiv:1104.1501v1`, Section 2, Theorem 2.7 (`main.tex:395-399`) & Corollary 2.8
  (`main.tex:428-434`):
  `Bernoulli.multiAltSum_eq_sum_apostolGenocchi`,
  `Bernoulli.multiAltSum_eq_sum_apostolGenocchi_complex`,
  `Bernoulli.multiAltSum_one_eq_sum_apostolGenocchi`
- `arXiv:1104.1501v1`, Section 2, Theorems 2.9 (`main.tex:440-445`), 2.13 (`main.tex:490-494`),
  2.15 (`main.tex:520-523`) & Corollaries 2.10–2.12 (`main.tex:468-488`), 2.14 (`main.tex:515-518`):
  `apostolGenocchiNumber_odd_pow_mul_sub`, `apostolGenocchiNumber_one_odd_pow_sub`,
  `apostolGenocchiNumber_one_order_odd_recurrence`, `genocchiNumber_odd_recurrence`,
  `apostolGenocchiNumber_even_pow_mul_sub`, `apostolGenocchiNumber_one_order_even_recurrence`,
  `apostolGenocchiNumber_one_even_pow_sub`, `genocchiNumber_even_recurrence`,
  `apostolGenocchiNumber_lowering_order_complex`, `counterexample_thm29_single_slice`,
  `counterexample_cor210_stated`, `counterexample_cor210_single_slice`,
  `counterexample_thm213_single_slice`, `counterexample_cor214_stated`,
  `Bernoulli.multiAltSum_two_two_three_half`,
  `apostolGenocchiNumber_odd_pow_mul_sub_three_two_two`

## Formalization notes

- Section 1 (p. 5) displays $Z_k^{(l)}(m; \lambda)$ without $(v_1 + 2v_2 + \dots + m v_m)^k$,
  whereas Theorem 2.7's proof (p. 7) supplies $(v_1 + 2v_2 + \dots + m v_m)^n$
  (`Bernoulli.multiAltSum`).
- Section 2 (Theorems 2.1 and 2.4, Corollaries 2.2 and 2.5, pp. 5–6) writes unrestricted series
  over $v_1, \dots, v_{m-1} \ge 0$ for arbitrary $\alpha \in \mathbb{C}$; at $\alpha = -1$,
  $m = 2$, $n = 0$ in Corollary 2.5 every summand is $1$
  (`not_summable_norlundBernoulli_cor25_neg_one`), whereas for $\alpha = l \in \mathbb{N}$ both
  the finite-sum and `tsum` forms hold.
- Section 2 (Theorems 2.9 and 2.13, Corollaries 2.10 and 2.14, pp. 7–8) retains only the top
  weight slice $j = l$ (where the outer prefactor $(-2)^l$ of Theorem 2.13 combines with $(-1)^l$
  to give $2^l$), omitting intermediate slices $1 \le j \le l - 1$ for $l \ge 2$ and
  double-counting the $j = 0$ term at $l = 0, n = 0$ (and also omits $m^k$ in Corollary 2.10 and
  writes $B_n^{(l)}$ for $B_k^{(l)}$ in Corollary 2.14); explicit counterexamples are proved
  alongside the sharp all-slice identities and verbatim $l = 1$ specializations.
-/

public section

namespace Papers.arxiv_1104_1501

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Luo's multiple alternating sums and exponential generating series -/

namespace Bernoulli

section MultipleAlternatingSums

/-- The multi-index simplex $\{v : \mathrm{Fin}\,m \to \mathbb{N} \mid \sum_i v_i = l\}$. -/
@[expose, nolint defsWithUnderscore]
def multiIndexSimplex (m l : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (l + 1)).filter fun v ↦ ∑ i, v i = l

/-- Definitional formula for `Bernoulli.multiIndexSimplex`. -/
theorem multiIndexSimplex_def (m l : ℕ) :
    multiIndexSimplex m l =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (l + 1)).filter fun v ↦ ∑ i, v i = l := rfl

/-- Membership characterization: $v \in \mathcal{S}_{m, l} \iff \sum_i v_i = l$. -/
@[simp, grind =] theorem mem_multiIndexSimplex {m l : ℕ} {v : Fin m → ℕ} :
    v ∈ multiIndexSimplex m l ↔ ∑ i, v i = l := by
  rw [multiIndexSimplex_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ mem_range.mpr ?_, h⟩⟩
  have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

private lemma multiIndexSimplex_eq_piAntidiag (m l : ℕ) :
    multiIndexSimplex m l = Finset.piAntidiag Finset.univ l := by ext v; simp

private lemma multiIndexSimplex_zero (m : ℕ) :
    multiIndexSimplex m 0 = {(0 : Fin m → ℕ)} := by ext v; simp [funext_iff]

private lemma multiIndexSimplex_one (m : ℕ) :
    multiIndexSimplex m 1 = Finset.univ.image (fun j : Fin m ↦ Pi.single j 1) := by
  ext v; simp only [mem_multiIndexSimplex, mem_image, mem_univ, true_and]
  refine ⟨fun hv ↦ ?_, fun ⟨j, hj⟩ ↦ by subst hj; simp⟩
  have ⟨j, hj⟩ : ∃ j : Fin m, v j ≠ 0 := by by_contra hall; push Not at hall; simp [hall] at hv
  refine ⟨j, funext fun i ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · have hle : v i ≤ ∑ x, v x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    simp only [Pi.single_eq_same]; omega
  · have hpair : v j + v i ≤ ∑ x, v x := by
      simpa [Finset.sum_pair hij.symm] using
        Finset.sum_le_sum_of_subset (f := v) (subset_univ ({j, i} : Finset (Fin m)))
    simp only [Pi.single_eq_of_ne hij]; omega

private lemma multinomial_univ_single {m : ℕ} (j : Fin m) (c : ℕ) :
    Nat.multinomial Finset.univ (Pi.single j c : Fin m → ℕ) = 1 := by
  have hspec := Nat.multinomial_spec Finset.univ (Pi.single j c : Fin m → ℕ)
  have hprod : (∏ i : Fin m, Nat.factorial ((Pi.single j c : Fin m → ℕ) i)) = c.factorial := by
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij]) (fun hj ↦ absurd (mem_univ j) hj)]
    simp
  rw [show (∑ i : Fin m, (Pi.single j c : Fin m → ℕ) i) = c by simp, hprod] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos c) (hspec.trans (mul_one _).symm)

/-- Luo's multiple alternating sum $Z_k^{(l)}(m; \lambda) = (-1)^l \sum_{v \in \mathcal{S}_{m, l}}
\binom{l}{v_1, \dots, v_m} (-\lambda)^{r(v)} r(v)^k$ in a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore]
def multiAltSum {R : Type*} [CommRing R] (k l m : ℕ) (lam : R) : R :=
  (-1 : R) ^ l * ∑ v ∈ multiIndexSimplex m l,
    (Nat.multinomial Finset.univ v : R) * (-lam) ^ _root_.Bernoulli.multiIndexWeight v *
      (_root_.Bernoulli.multiIndexWeight v : R) ^ k

/-- Definitional formula for `Bernoulli.multiAltSum`. -/
theorem multiAltSum_def {R : Type*} [CommRing R] (k l m : ℕ) (lam : R) :
    multiAltSum k l m lam = (-1 : R) ^ l * ∑ v ∈ multiIndexSimplex m l,
      (Nat.multinomial Finset.univ v : R) * (-lam) ^ _root_.Bernoulli.multiIndexWeight v *
        (_root_.Bernoulli.multiIndexWeight v : R) ^ k := rfl

/-- At order $l = 0$, $Z_k^{(0)}(m; \lambda) = \delta_{k, 0}$. -/
@[simp, grind =] theorem multiAltSum_zero_order {R : Type*} [CommRing R] (k m : ℕ) (lam : R) :
    multiAltSum k 0 m lam = if k = 0 then 1 else 0 := by
  have h0 : Nat.multinomial (Finset.univ : Finset (Fin m)) (0 : Fin m → ℕ) = 1 := by
    simpa using Nat.multinomial_spec (Finset.univ : Finset (Fin m)) (0 : Fin m → ℕ)
  simp [multiAltSum_def, multiIndexSimplex_zero, h0, zero_pow_eq]

/-- Ring homomorphisms preserve `Bernoulli.multiAltSum`. -/
@[simp, grind =] theorem map_multiAltSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k l m : ℕ) (lam : R) : f (multiAltSum k l m lam) = multiAltSum k l m (f lam) := by
  simp [multiAltSum_def]

/-- Weighted alternating power sum $Z_k(m; \lambda) = \sum_{j=0}^{m-1} (-1)^j \lambda^{j+1}
(j + 1)^k$ in a commutative ring $R$. -/
@[expose, nolint defsWithUnderscore]
def weightedAltSum {R : Type*} [CommRing R] (k m : ℕ) (lam : R) : R :=
  ∑ j ∈ Finset.range m, (-1 : R) ^ j * lam ^ (j + 1) * ((j + 1 : ℕ) : R) ^ k

/-- Definitional formula for `Bernoulli.weightedAltSum`. -/
theorem weightedAltSum_def {R : Type*} [CommRing R] (k m : ℕ) (lam : R) :
    weightedAltSum k m lam =
      ∑ j ∈ Finset.range m, (-1 : R) ^ j * lam ^ (j + 1) * ((j + 1 : ℕ) : R) ^ k := rfl

/-- Classical alternating power sum $Z_k(m) = \sum_{j=1}^m (-1)^{j+1} j^k \in \mathbb{Q}$. -/
@[expose, nolint defsWithUnderscore]
def altPowerSum (k m : ℕ) : ℚ := weightedAltSum k m (1 : ℚ)

/-- Definitional formula for `Bernoulli.altPowerSum`. -/
theorem altPowerSum_def (k m : ℕ) : altPowerSum k m = weightedAltSum k m (1 : ℚ) := rfl

/-- At $\lambda = 1 \in \mathbb{Q}$, `weightedAltSum` reduces to `altPowerSum`. -/
@[simp, grind =] theorem weightedAltSum_one (k m : ℕ) :
    weightedAltSum k m (1 : ℚ) = altPowerSum k m := rfl

/-- At order $l = 1$, `Bernoulli.multiAltSum` coincides with `Bernoulli.weightedAltSum`. -/
@[simp, grind =] theorem multiAltSum_one_order {R : Type*} [CommRing R] (k m : ℕ) (lam : R) :
    multiAltSum k 1 m lam = weightedAltSum k m lam := by
  have hinj : Function.Injective (fun j : Fin m ↦ Pi.single j (1 : ℕ)) := fun i j hij ↦ by
    by_contra hne; have h := congr_fun hij i; simp [hne] at h
  rw [multiAltSum_def, multiIndexSimplex_one, pow_one, sum_image (fun i _ j _ h ↦ hinj h),
    mul_sum, weightedAltSum_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [multinomial_univ_single, Nat.cast_one, one_mul, _root_.Bernoulli.multiIndexWeight_single,
    mul_one, show (-lam) ^ ((j : ℕ) + 1) = (-1 : R) ^ (j : ℕ) * (-1 : R) * lam ^ ((j : ℕ) + 1) by
      rw [neg_eq_neg_one_mul lam, mul_pow, pow_succ]]; ring

/-- At exponent $k = 0$, $Z_0^{(l)}(m; \lambda) = Z_0(m; \lambda)^l$ in any commutative ring $R$. -/
theorem multiAltSum_zero_left {R : Type*} [CommRing R] (l m : ℕ) (lam : R) :
    multiAltSum 0 l m lam = weightedAltSum 0 m lam ^ l := by
  have h1 : weightedAltSum 0 m lam = (-1 : R) * ∑ i : Fin m, (-lam) ^ ((i : ℕ) + 1) := by
    rw [weightedAltSum_def, ← Fin.sum_univ_eq_sum_range, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [pow_zero, mul_one, neg_eq_neg_one_mul lam, mul_pow, pow_succ]; ring
  rw [multiAltSum_def, multiIndexSimplex_eq_piAntidiag, h1, mul_pow]; congr 1
  rw [sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin m ↦ (-lam) ^ ((i : ℕ) + 1)) l]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [pow_zero, mul_one]; congr 1
  rw [Finset.prod_congr rfl fun i _ ↦ (pow_mul (-lam) _ _).symm, Finset.prod_pow_eq_pow_sum,
    ← _root_.Bernoulli.multiIndexWeight_def]

/-- Weight-slice decomposition of `Bernoulli.multiIndexBox d l` into `Bernoulli.multiAltSum`
slices for $0 \le j \le l$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem sum_multiIndexBox_pow_eq_sum_multiAltSum {R : Type*} [CommRing R] [Algebra ℚ R]
    (d l k : ℕ) (lam : R) :
    (∑ v ∈ _root_.Bernoulli.multiIndexBox d l,
        _root_.Bernoulli.genMultinomial (l : R) v * (-lam) ^ _root_.Bernoulli.multiIndexWeight v *
          (_root_.Bernoulli.multiIndexWeight v : R) ^ k) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : R) * (-1 : R) ^ j * multiAltSum k j d lam := by
  have hpart : _root_.Bernoulli.multiIndexBox d l =
      (Finset.range (l + 1)).biUnion (multiIndexSimplex d) := by
    ext v
    simp only [_root_.Bernoulli.mem_multiIndexBox, mem_biUnion, mem_range, mem_multiIndexSimplex]
    exact ⟨fun h ↦ ⟨∑ i, v i, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hsum⟩ ↦ by omega⟩
  have hdisj : (Finset.range (l + 1) : Set ℕ).PairwiseDisjoint (multiIndexSimplex d) :=
    fun _ _ _ _ hj ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hj ((mem_multiIndexSimplex.mp hv₁).symm.trans (mem_multiIndexSimplex.mp hv₂))
  rw [hpart, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [multiAltSum_def, ← mul_assoc, mul_assoc (l.choose j : R) ((-1 : R) ^ j) ((-1 : R) ^ j),
    hneg, mul_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [_root_.Bernoulli.genMultinomial_natCast, mem_multiIndexSimplex.mp hv]; ring

end MultipleAlternatingSums

end Bernoulli

namespace PowerSeries

private lemma pow_sum_C_mul_rescale_exp_eq_sum_multiIndexSimplex {R : Type*} [CommRing R]
    [Algebra ℚ R] (l m : ℕ) (lam : R) :
    (∑ j ∈ Finset.range m,
        _root_.PowerSeries.C ((-1 : R) ^ j * lam ^ (j + 1)) *
          PowerSeries.rescale ((j + 1 : ℕ) : R) (_root_.PowerSeries.exp R)) ^ l =
      ∑ v ∈ Bernoulli.multiIndexSimplex m l,
        _root_.PowerSeries.C ((-1 : R) ^ l * (Nat.multinomial Finset.univ v : R) *
            (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (Bernoulli.multiIndexWeight v : R) (_root_.PowerSeries.exp R) := by
  let u : Fin m → R⟦X⟧ := fun i ↦
    _root_.PowerSeries.C ((-1 : R) ^ (i : ℕ) * lam ^ ((i : ℕ) + 1)) *
      PowerSeries.rescale (((i : ℕ) + 1 : ℕ) : R) (_root_.PowerSeries.exp R)
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_pow_eq_sum_piAntidiag Finset.univ u l,
    Bernoulli.multiIndexSimplex_eq_piAntidiag]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hsum : ∑ i, v i = l := (Finset.mem_piAntidiag.mp hv).1
  have hterm : ∀ i : Fin m, u i ^ v i =
      _root_.PowerSeries.C ((-1 : R) ^ v i * (-lam) ^ (((i : ℕ) + 1) * v i)) *
        _root_.PowerSeries.exp R ^ (((i : ℕ) + 1) * v i) :=
    fun i ↦ by
      dsimp only [u]
      have hb : (-1 : R) ^ (i : ℕ) * lam ^ ((i : ℕ) + 1) = (-1 : R) * (-lam) ^ ((i : ℕ) + 1) := by
        rw [neg_eq_neg_one_mul lam, mul_pow, pow_succ]; ring
      rw [mul_pow, ← map_pow, hb, mul_pow, ← pow_mul, ← _root_.PowerSeries.exp_pow_eq_rescale_exp,
        ← pow_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
    ← map_prod (_root_.PowerSeries.C (R := R)), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hsum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    _root_.PowerSeries.exp_pow_eq_rescale_exp, ← Bernoulli.multiIndexWeight_def,
    ← map_natCast _root_.PowerSeries.C (Nat.multinomial Finset.univ v), ← mul_assoc, ← map_mul]
  congr 2; ring

/-- Formal exponential generating function identity for `Bernoulli.multiAltSum` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_pow_sum_C_mul_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (n l m : ℕ) (lam : R) :
    _root_.PowerSeries.coeff n ((∑ j ∈ Finset.range m,
        _root_.PowerSeries.C ((-1 : R) ^ j * lam ^ (j + 1)) *
          PowerSeries.rescale ((j + 1 : ℕ) : R) (_root_.PowerSeries.exp R)) ^ l) =
      (n.factorial : ℚ)⁻¹ • Bernoulli.multiAltSum n l m lam := by
  rw [pow_sum_C_mul_rescale_exp_eq_sum_multiIndexSimplex, map_sum, Bernoulli.multiAltSum_def,
    Algebra.smul_def, ← mul_assoc, mul_comm _ ((-1 : R) ^ l), mul_assoc, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [_root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_rescale,
    _root_.PowerSeries.coeff_exp, one_div]; ring

end PowerSeries

/-! ### 2. Odd and even multiplication formulas for higher-order Apostol–Genocchi polynomials -/

section MultiplicationFormulas

private lemma sum_multiIndexBox_one {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) (f : ℕ → R) :
    (∑ v ∈ Bernoulli.multiIndexBox d 1,
        Bernoulli.genMultinomial (1 : R) v * f (Bernoulli.multiIndexWeight v)) =
      ∑ k ∈ Finset.range (d + 1), f k := by
  have hpart : Bernoulli.multiIndexBox d 1 =
      Bernoulli.multiIndexSimplex d 0 ∪ Bernoulli.multiIndexSimplex d 1 := by
    ext v; simp only [Bernoulli.mem_multiIndexBox, mem_union, Bernoulli.mem_multiIndexSimplex]
    omega
  have hdisj : Disjoint (Bernoulli.multiIndexSimplex d 0) (Bernoulli.multiIndexSimplex d 1) :=
    Finset.disjoint_left.mpr fun _ hv₀ hv₁ ↦ by
      have h0 := Bernoulli.mem_multiIndexSimplex.mp hv₀
      have h1 := Bernoulli.mem_multiIndexSimplex.mp hv₁; omega
  have hinj : Function.Injective (fun j : Fin d ↦ Pi.single j (1 : ℕ)) := fun i j hij ↦ by
    by_contra hne; have h := congr_fun hij i; simp [hne] at h
  rw [hpart, Finset.sum_union hdisj, Bernoulli.multiIndexSimplex_zero, sum_singleton,
    Bernoulli.genMultinomial_zero, one_mul, Bernoulli.multiIndexWeight_zero,
    Bernoulli.multiIndexSimplex_one, sum_image (fun i _ j _ h ↦ hinj h), Finset.sum_range_succ',
    add_comm (f 0), ← Fin.sum_univ_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Nat.cast_one (R := R), Bernoulli.genMultinomial_natCast,
    show (∑ i : Fin d, (Pi.single j 1 : Fin d → ℕ) i) = 1 by simp, Nat.choose_self, Nat.cast_one,
    one_mul, Bernoulli.multinomial_univ_single, Nat.cast_one, one_mul,
    Bernoulli.multiIndexWeight_single, mul_one]

/-- Complex odd-multiplier multiplication formula for `Polynomial.apostolGenocchi`
(Theorem 2.1, Eq. (1), `main.tex:298-306`). -/
theorem apostolGenocchi_mul_of_odd_complex {m : ℕ} (hm : Odd m) (n l : ℕ) (x lam : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l lam n) =
      (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : ℂ) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.apostolGenocchi l (lam ^ m) n) :=
  Polynomial.aeval_apostolGenocchi_mul_of_odd hm n l x lam

/-- Infinite-series (`tsum`) form of `apostolGenocchi_mul_of_odd_complex`
(Theorem 2.1, Eq. (1), `main.tex:298-306`). -/
theorem apostolGenocchi_mul_of_odd_complex_tsum {m : ℕ} (hm : Odd m) (n l : ℕ) (x lam : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l lam n) =
      (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑' v : Fin (m - 1) → ℕ,
        Bernoulli.genMultinomial (l : ℂ) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.apostolGenocchi l (lam ^ m) n) :=
  Polynomial.aeval_apostolGenocchi_mul_of_odd_tsum hm n l x lam

/-- Odd-multiplier multiplication formula for higher-order Genocchi polynomials ($\lambda = 1$)
(Corollary 2.2, `main.tex:341-345`). -/
theorem apostolGenocchi_one_mul_of_odd {m : ℕ} (hm : Odd m) (n l : ℕ) (x : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l (1 : ℂ) n) =
      (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.apostolGenocchi l (1 : ℂ) n) := by
  simpa using apostolGenocchi_mul_of_odd_complex hm n l x (1 : ℂ)

/-- Infinite-series (`tsum`) form of `apostolGenocchi_one_mul_of_odd`
(Corollary 2.2, `main.tex:341-345`). -/
theorem apostolGenocchi_one_mul_of_odd_tsum {m : ℕ} (hm : Odd m) (n l : ℕ) (x : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l (1 : ℂ) n) =
      (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑' v : Fin (m - 1) → ℕ,
        Bernoulli.genMultinomial (l : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.apostolGenocchi l (1 : ℂ) n) := by
  simpa using apostolGenocchi_mul_of_odd_complex_tsum hm n l x (1 : ℂ)

/-- Classical odd-multiplier multiplication formula for `Polynomial.genocchi` over $K$
(Corollary 2.3, `main.tex:349-352`). -/
theorem Polynomial.aeval_genocchi_mul_of_odd {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (n : ℕ) (x : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.genocchi n) =
      (m : K) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range m,
        (-1 : K) ^ k * Polynomial.aeval (x + (k : K) / (m : K)) (Polynomial.genocchi n) := by
  have h := Polynomial.aeval_apostolGenocchi_mul_of_odd hm n 1 x (1 : K)
  simp only [Nat.cast_one, one_pow, Polynomial.apostolGenocchi_one_one,
    Polynomial.aeval_map_algebraMap, mul_assoc] at h
  rw [h, sum_multiIndexBox_one (m - 1)
    (fun k : ℕ ↦ (-1 : K) ^ k * Polynomial.aeval (x + (k : K) / (m : K)) (Polynomial.genocchi n)),
    Nat.sub_add_cancel hm.pos]

/-- Rational evaluation form of `Polynomial.aeval_genocchi_mul_of_odd`
(Corollary 2.3, `main.tex:349-352`). -/
theorem Polynomial.eval_genocchi_mul_of_odd {m : ℕ} (hm : Odd m) (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval ((m : ℚ) * x) =
      (m : ℚ) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range m,
        (-1 : ℚ) ^ k * (Polynomial.genocchi n).eval (x + (k : ℚ) / (m : ℚ)) := by
  simpa using Polynomial.aeval_genocchi_mul_of_odd hm n x

/-- Complex even-multiplier multiplication formula for `Polynomial.apostolGenocchi`
(Theorem 2.4, `main.tex:354-358`). -/
theorem apostolGenocchi_mul_of_even_complex {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n l : ℕ)
    (x lam : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l lam n) =
      (-2 : ℂ) ^ l * (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : ℂ) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.higherOrderApostolBernoulli l (lam ^ m) n) :=
  Polynomial.aeval_apostolGenocchi_mul_of_even hm0 hm n l x lam

/-- Infinite-series (`tsum`) form of `apostolGenocchi_mul_of_even_complex`
(Theorem 2.4, `main.tex:354-358`). -/
theorem apostolGenocchi_mul_of_even_complex_tsum {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n l : ℕ)
    (x lam : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l lam n) =
      (-2 : ℂ) ^ l * (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑' v : Fin (m - 1) → ℕ,
        Bernoulli.genMultinomial (l : ℂ) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.higherOrderApostolBernoulli l (lam ^ m) n) :=
  Polynomial.aeval_apostolGenocchi_mul_of_even_tsum hm0 hm n l x lam

/-- Even-multiplier formula at $\lambda = 1$ via `Polynomial.norlundBernoulli` over $\mathbb{C}$
(Corollary 2.5, `main.tex:377-382`). -/
theorem apostolGenocchi_one_mul_of_even_norlund {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n l : ℕ)
    (x : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l (1 : ℂ) n) =
      (-2 : ℂ) ^ l * (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.norlundBernoulli (l : ℂ) n) := by
  simpa [Polynomial.higherOrderApostolBernoulli_one_right] using
    apostolGenocchi_mul_of_even_complex hm0 hm n l x (1 : ℂ)

/-- Infinite-series (`tsum`) form of `apostolGenocchi_one_mul_of_even_norlund`
(Corollary 2.5, `main.tex:377-382`). -/
theorem apostolGenocchi_one_mul_of_even_norlund_tsum {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n l : ℕ)
    (x : ℂ) :
    Polynomial.aeval ((m : ℂ) * x) (Polynomial.apostolGenocchi l (1 : ℂ) n) =
      (-2 : ℂ) ^ l * (m : ℂ) ^ ((n : ℤ) - (l : ℤ)) * ∑' v : Fin (m - 1) → ℕ,
        Bernoulli.genMultinomial (l : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / (m : ℂ))
            (Polynomial.norlundBernoulli (l : ℂ) n) := by
  simpa [Polynomial.higherOrderApostolBernoulli_one_right] using
    apostolGenocchi_mul_of_even_complex_tsum hm0 hm n l x (1 : ℂ)

private lemma descPochhammer_eval_neg_one (k : ℕ) :
    (descPochhammer ℂ k).eval (-1 : ℂ) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]; ring

/-- At the non-natural complex order $\alpha = -1$ with even multiplier $m = 2$ and degree $n = 0$,
the unrestricted multi-index summand for Nörlund Bernoulli polynomials in Corollary 2.5
(`main.tex:377-382`) is identically $1$ on $\mathrm{Fin}\,1 \to \mathbb{N}$ and
fails to be summable for every $x \in \mathbb{C}$. -/
theorem not_summable_norlundBernoulli_cor25_neg_one (x : ℂ) :
    ¬ Summable (fun v : Fin 1 → ℕ ↦
      Bernoulli.genMultinomial (-1 : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
        Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / 2)
          (Polynomial.norlundBernoulli (-1 : ℂ) 0)) := by
  have hterm : (fun v : Fin 1 → ℕ ↦
      Bernoulli.genMultinomial (-1 : ℂ) v * (-1 : ℂ) ^ Bernoulli.multiIndexWeight v *
        Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : ℂ) / 2)
          (Polynomial.norlundBernoulli (-1 : ℂ) 0)) = fun _ ↦ (1 : ℂ) := by
    ext v
    have hsum : (∑ i : Fin 1, v i) = v 0 := Fin.sum_univ_one v
    have hw : Bernoulli.multiIndexWeight v = v 0 := by
      rw [Bernoulli.multiIndexWeight_def, Fin.sum_univ_one]; simp
    have hmult : Nat.multinomial Finset.univ v = 1 := by
      have hspec := Nat.multinomial_spec Finset.univ v
      rw [hsum, Fin.prod_univ_one] at hspec
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (v 0)) (hspec.trans (mul_one _).symm)
    have hkf : ((v 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (v 0))
    rw [Polynomial.norlundBernoulli_zero, map_one, mul_one, Bernoulli.genMultinomial_def, hsum,
      hw, hmult, Nat.cast_one, descPochhammer_eval_neg_one]
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]
    rw [div_mul_eq_mul_div, one_mul, mul_div_cancel_right₀ _ hkf, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  rw [hterm]
  exact fun hs ↦ one_ne_zero (tendsto_const_nhds_iff.mp hs.tendsto_cofinite_zero)

/-- Raabe-type even-multiplier multiplication formula connecting `Polynomial.genocchi` and
`Polynomial.bernoulli` over any characteristic-zero field $K$ (Corollary 2.6, `main.tex:386-389`):
$G_n(m x) = -2 m^{n - 1} \sum_{k=0}^{m-1} (-1)^k B_n\bigl(x + \frac{k}{m}\bigr)$. -/
theorem Polynomial.aeval_genocchi_mul_of_even {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm0 : 0 < m) (hm : Even m) (n : ℕ) (x : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.genocchi n) =
      -2 * (m : K) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range m,
        (-1 : K) ^ k * Polynomial.aeval (x + (k : K) / (m : K)) (Polynomial.bernoulli n) := by
  have h := Polynomial.aeval_apostolGenocchi_mul_of_even hm0 hm n 1 x (1 : K)
  simp only [pow_one, Nat.cast_one, one_pow, Polynomial.apostolGenocchi_one_one,
    Polynomial.higherOrderApostolBernoulli_one_one, Polynomial.aeval_map_algebraMap] at h
  rw [h]; congr 1; simp_rw [mul_assoc]
  rw [sum_multiIndexBox_one (m - 1)
    (fun k : ℕ ↦ (-1 : K) ^ k * Polynomial.aeval (x + (k : K) / (m : K)) (Polynomial.bernoulli n)),
    Nat.sub_add_cancel hm0]

/-- Rational evaluation form of `Polynomial.aeval_genocchi_mul_of_even`
(Corollary 2.6, `main.tex:386-389`). -/
theorem Polynomial.eval_genocchi_mul_of_even {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n : ℕ) (x : ℚ) :
    (Polynomial.genocchi n).eval ((m : ℚ) * x) =
      -2 * (m : ℚ) ^ ((n : ℤ) - 1) * ∑ k ∈ Finset.range m,
        (-1 : ℚ) ^ k * (Polynomial.bernoulli n).eval (x + (k : ℚ) / (m : ℚ)) := by
  simpa using Polynomial.aeval_genocchi_mul_of_even hm0 hm n x

end MultiplicationFormulas

/-! ### 3. Explicit evaluation of multiple alternating sums -/

namespace Bernoulli

section ExplicitMultiAltSum

private lemma factorial_mul_ascPochhammer_eval {K : Type*} [CommRing K] (n l : ℕ) :
    (n.factorial : K) * (ascPochhammer K l).eval ((n : K) + 1) = ((n + l).factorial : K) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ (n + l),
      Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring

private lemma mul_sum_C_neg_pow_mul_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ)
    (lam : R) :
    (PowerSeries.C lam * PowerSeries.exp R + 1) *
        (∑ j ∈ Finset.range m, PowerSeries.C ((-1 : R) ^ j * lam ^ (j + 1)) *
          PowerSeries.rescale ((j + 1 : ℕ) : R) (PowerSeries.exp R)) =
      PowerSeries.C ((-1 : R) ^ (m + 1)) * (PowerSeries.C lam * PowerSeries.exp R) ^ (m + 1) +
        PowerSeries.C lam * PowerSeries.exp R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : PowerSeries.C ((-1 : R) ^ m * lam ^ (m + 1)) *
        PowerSeries.rescale ((m + 1 : ℕ) : R) (PowerSeries.exp R) =
        PowerSeries.C ((-1 : R) ^ m) * (PowerSeries.C lam * PowerSeries.exp R) ^ (m + 1) := by
      rw [← PowerSeries.exp_pow_eq_rescale_exp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [hterm]
    simp only [pow_succ (PowerSeries.C lam * PowerSeries.exp R), pow_succ (-1 : R), map_mul,
      map_neg, map_one]; ring

/-- Closed-form evaluation of `Bernoulli.multiAltSum` via higher-order Apostol–Genocchi polynomials
and numbers over any characteristic-zero field $K$ (Theorem 2.7, `main.tex:395-399`):
$Z_n^{(l)}(m; \lambda) = 2^{-l} \sum_{j=0}^l \binom{l}{j}
\frac{(-1)^{j(m+1)} \lambda^{mj + l}}{(n + 1)_l}
\sum_{k=0}^{n+l} \binom{n+l}{k} G_k^{(j)}(mj + l; \lambda)\, G_{n+l-k}^{(l-j)}(\lambda)$. -/
theorem multiAltSum_eq_sum_apostolGenocchi {K : Type*} [Field K] [CharZero K]
    (m n l : ℕ) (lam : K) :
    multiAltSum n l m lam = (2 : K) ^ (-(l : ℤ)) * ∑ j ∈ Finset.range (l + 1),
      (l.choose j : K) * ((-1 : K) ^ (j * (m + 1)) * lam ^ (m * j + l) /
          (ascPochhammer K l).eval ((n : K) + 1)) *
        ∑ k ∈ Finset.range (n + l + 1), ((n + l).choose k : K) *
          Polynomial.aeval ((m * j + l : ℕ) : K) (Polynomial.apostolGenocchi j lam k) *
          apostolGenocchiNumber (l - j) lam (n + l - k) := by
  let S : K⟦X⟧ := ∑ j ∈ Finset.range m, PowerSeries.C ((-1 : K) ^ j * lam ^ (j + 1)) *
    PowerSeries.rescale ((j + 1 : ℕ) : K) (PowerSeries.exp K)
  let u : K⟦X⟧ := PowerSeries.C lam * PowerSeries.exp K
  have hbase : 2 * PowerSeries.X * S = PowerSeries.apostolGenocchiKernel lam *
      (PowerSeries.C ((-1 : K) ^ (m + 1)) * u ^ (m + 1) + u) := by
    rw [← PowerSeries.mul_apostolGenocchiKernel lam,
      show (u + 1) * PowerSeries.apostolGenocchiKernel lam * S =
        PowerSeries.apostolGenocchiKernel lam * ((u + 1) * S) by ring,
      mul_sum_C_neg_pow_mul_rescale_exp]
  have hpow : PowerSeries.C ((2 : K) ^ l) * (PowerSeries.X ^ l * S ^ l) =
      ∑ j ∈ Finset.range (l + 1),
        PowerSeries.C ((l.choose j : K) * (-1 : K) ^ (j * (m + 1)) * lam ^ (m * j + l)) *
          (PowerSeries.apostolGenocchiPoly j lam ((m * j + l : ℕ) : K) *
            PowerSeries.apostolGenocchiPoly (l - j) lam 0) := by
    calc
      PowerSeries.C ((2 : K) ^ l) * (PowerSeries.X ^ l * S ^ l)
        = (2 * PowerSeries.X * S) ^ l := by rw [map_pow, map_ofNat]; ring
      _ = PowerSeries.apostolGenocchiKernel lam ^ l * ∑ j ∈ Finset.range (l + 1),
            (PowerSeries.C ((-1 : K) ^ (m + 1)) * u ^ (m + 1)) ^ j * u ^ (l - j) *
              (l.choose j : K⟦X⟧) := by rw [hbase, mul_pow, add_pow]
      _ = _ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp_idx : (m + 1) * j + (l - j) = m * j + l := by
          rw [add_one_mul, add_assoc, Nat.add_sub_of_le hjl]
        have hu_pow : (PowerSeries.C ((-1 : K) ^ (m + 1)) * u ^ (m + 1)) ^ j * u ^ (l - j) =
            PowerSeries.C ((-1 : K) ^ (j * (m + 1)) * lam ^ (m * j + l)) *
              PowerSeries.rescale ((m * j + l : ℕ) : K) (PowerSeries.exp K) := by
          rw [mul_pow, ← map_pow, ← pow_mul (-1 : K), mul_comm (m + 1) j, ← pow_mul u,
            mul_assoc, ← pow_add u, hexp_idx]; dsimp only [u]
          rw [mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp, ← mul_assoc, ← map_mul]
        have hker : PowerSeries.apostolGenocchiKernel lam ^ l =
            PowerSeries.apostolGenocchiKernel lam ^ j *
              PowerSeries.apostolGenocchiKernel lam ^ (l - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjl]
        rw [hu_pow, hker, PowerSeries.apostolGenocchiPoly_def,
          PowerSeries.apostolGenocchiPoly_def, PowerSeries.rescale_zero, RingHom.comp_apply,
          PowerSeries.constantCoeff_exp, map_one, mul_one, ← map_natCast PowerSeries.C]
        simp only [map_mul]; ring
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff (n + l) f) hpow
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnl_ne : ((n + l).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + l))
  have hpoc := factorial_mul_ascPochhammer_eval (K := K) n l
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_pow_sum_C_mul_rescale_exp, Algebra.smul_def, map_inv₀, map_natCast,
    show (n.factorial : K) * ((2 : K) ^ l * ((n.factorial : K)⁻¹ * multiAltSum n l m lam)) =
      (2 : K) ^ l * multiAltSum n l m lam by field_simp [hn_ne],
    map_sum, Finset.mul_sum] at hc
  rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero l two_ne_zero), hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let T : K := ∑ k ∈ Finset.range (n + l + 1), ((n + l).choose k : K) *
    Polynomial.aeval ((m * j + l : ℕ) : K) (Polynomial.apostolGenocchi j lam k) *
    apostolGenocchiNumber (l - j) lam (n + l - k)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hconv : (∑ k ∈ Finset.range (n + l + 1),
      PowerSeries.coeff k (PowerSeries.apostolGenocchiPoly j lam ((m * j + l : ℕ) : K)) *
        PowerSeries.coeff (n + l - k) (PowerSeries.apostolGenocchiPoly (l - j) lam 0)) =
      ((n + l).factorial : K)⁻¹ * T := by
    dsimp only [T]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n + l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n + l - k).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + l - k))
    have hch : ((n + l).choose k : K) * (k.factorial : K) * ((n + l - k).factorial : K) =
        ((n + l).factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hkle
    rw [PowerSeries.coeff_apostolGenocchiPoly, PowerSeries.coeff_apostolGenocchiPoly,
      Polynomial.aeval_apostolGenocchi_zero]; field_simp [hnl_ne, hk_ne, hnk_ne]
    linear_combination
      Polynomial.aeval ((m * j + l : ℕ) : K) (Polynomial.apostolGenocchi j lam k) *
        apostolGenocchiNumber (l - j) lam (n + l - k) * hch.symm
  have hrat : (n.factorial : K) * ((n + l).factorial : K)⁻¹ =
      ((ascPochhammer K l).eval ((n : K) + 1))⁻¹ := by
    rw [← hpoc, mul_inv, mul_inv_cancel_left₀ hn_ne]
  rw [hconv]; dsimp only [T]
  rw [div_eq_mul_inv, ← hrat]; ring

/-- Complex specialization of `Bernoulli.multiAltSum_eq_sum_apostolGenocchi`
(Theorem 2.7, `main.tex:395-399`). -/
theorem multiAltSum_eq_sum_apostolGenocchi_complex (m n l : ℕ) (lam : ℂ) :
    multiAltSum n l m lam = (2 : ℂ) ^ (-(l : ℤ)) * ∑ j ∈ Finset.range (l + 1),
      (l.choose j : ℂ) * ((-1 : ℂ) ^ (j * (m + 1)) * lam ^ (m * j + l) /
          (ascPochhammer ℂ l).eval ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + l + 1), ((n + l).choose k : ℂ) *
          Polynomial.aeval ((m * j + l : ℕ) : ℂ) (Polynomial.apostolGenocchi j lam k) *
          apostolGenocchiNumber (l - j) lam (n + l - k) :=
  multiAltSum_eq_sum_apostolGenocchi m n l lam

/-- Specialization of `Bernoulli.multiAltSum_eq_sum_apostolGenocchi` at $\lambda = 1$
(Corollary 2.8, `main.tex:428-434`). -/
theorem multiAltSum_one_eq_sum_apostolGenocchi {K : Type*} [Field K] [CharZero K] (m n l : ℕ) :
    multiAltSum n l m (1 : K) = (2 : K) ^ (-(l : ℤ)) * ∑ j ∈ Finset.range (l + 1),
      (l.choose j : K) * ((-1 : K) ^ (j * (m + 1)) / (ascPochhammer K l).eval ((n : K) + 1)) *
        ∑ k ∈ Finset.range (n + l + 1), ((n + l).choose k : K) *
          Polynomial.aeval ((m * j + l : ℕ) : K) (Polynomial.apostolGenocchi j (1 : K) k) *
          apostolGenocchiNumber (l - j) (1 : K) (n + l - k) := by
  simpa using multiAltSum_eq_sum_apostolGenocchi m n l (1 : K)

end ExplicitMultiAltSum

end Bernoulli

/-! ### 4. Howard-type recurrences, single-slice counterexamples, and lowering orders -/

section HowardRecurrencesAndLowering

private lemma range_succ_eq_insert_Icc (l : ℕ) :
    Finset.range (l + 1) = insert 0 (Finset.Icc 1 l) := by
  ext j; simp only [mem_range, mem_insert, mem_Icc]; omega

private lemma mul_sum_multiIndexBox_appell {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hmK : (m : K) ≠ 0) (a : ℕ → K) (n l : ℕ) (lam : K) :
    (m : K) ^ n * (∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * a k *
            ((Bernoulli.multiIndexWeight v : K) / (m : K)) ^ (n - k)) =
      (m : K) ^ n * a n + ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k * a k *
        ∑ j ∈ Finset.Icc 1 l,
          (l.choose j : K) * (-1 : K) ^ j * Bernoulli.multiAltSum (n - k) j (m - 1) lam := by
  have hexp : (m : K) ^ n * (∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * a k *
            ((Bernoulli.multiIndexWeight v : K) / (m : K)) ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k * a k *
        ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
          Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
            (Bernoulli.multiIndexWeight v : K) ^ (n - k) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmn : (m : K) ^ n = (m : K) ^ k * (m : K) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hmpow : (m : K) ^ n * ((Bernoulli.multiIndexWeight v : K) / (m : K)) ^ (n - k) =
        (m : K) ^ k * (Bernoulli.multiIndexWeight v : K) ^ (n - k) := by
      rw [div_pow, hmn, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hmK)]
    linear_combination (n.choose k : K) * a k *
      (Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v) * hmpow
  rw [hexp]
  simp_rw [Papers.arxiv_1104_1501.Bernoulli.sum_multiIndexBox_pow_eq_sum_multiAltSum,
    range_succ_eq_insert_Icc l, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 l), mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Bernoulli.multiAltSum_zero_order]
  simp only [↓reduceIte, one_mul, mul_one]
  have hzero : (∑ k ∈ Finset.range n, (n.choose k : K) * (m : K) ^ k * a k *
      Bernoulli.multiAltSum (n - k) 0 (m - 1) lam) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Bernoulli.multiAltSum_zero_order,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)),
        mul_zero]
  rw [hzero, zero_add]

/-- Sharp odd-multiplier Howard-type recurrence for higher-order Apostol–Genocchi numbers over $K$
(Theorem 2.9, `main.tex:440-445`). -/
theorem apostolGenocchiNumber_odd_pow_mul_sub {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (n l : ℕ) (lam : K) :
    (m : K) ^ n * apostolGenocchiNumber l (lam ^ m) n -
        (m : K) ^ l * apostolGenocchiNumber l lam n =
      - ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
          apostolGenocchiNumber l (lam ^ m) k * ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : K) * (-1 : K) ^ j * Bernoulli.multiAltSum (n - k) j (m - 1) lam := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  have hmul := congrArg ((m : K) ^ l * ·)
    (Polynomial.aeval_apostolGenocchi_mul_of_odd hm n l 0 lam)
  rw [mul_zero, Polynomial.aeval_apostolGenocchi_zero, zpow_sub₀ hmK, zpow_natCast, zpow_natCast,
    ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero l hmK)] at hmul
  simp_rw [zero_add, Polynomial.aeval_apostolGenocchi] at hmul
  rw [mul_sum_multiIndexBox_appell hmK (apostolGenocchiNumber l (lam ^ m)) n l lam] at hmul
  linear_combination -hmul

/-- Specialization of `apostolGenocchiNumber_odd_pow_mul_sub` at $\lambda = 1$ for odd $m$
(Corollary 2.10, `main.tex:468-473`). -/
theorem apostolGenocchiNumber_one_odd_pow_sub {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (n l : ℕ) :
    ((m : K) ^ n - (m : K) ^ l) * apostolGenocchiNumber l (1 : K) n =
      - ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
          apostolGenocchiNumber l (1 : K) k * ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : K) * (-1 : K) ^ j * Bernoulli.multiAltSum (n - k) j (m - 1) (1 : K) :=
  by simpa [sub_mul] using apostolGenocchiNumber_odd_pow_mul_sub hm n l (1 : K)

/-- Order-$1$ odd-multiplier Howard-type recurrence for Apostol–Genocchi numbers over $K$
(Corollary 2.11, `main.tex:474-480`). -/
theorem apostolGenocchiNumber_one_order_odd_recurrence {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (n : ℕ) (lam : K) :
    (m : K) ^ n * apostolGenocchiNumber 1 (lam ^ m) n - (m : K) * apostolGenocchiNumber 1 lam n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
        apostolGenocchiNumber 1 (lam ^ m) k * Bernoulli.weightedAltSum (n - k) (m - 1) lam := by
  have h := apostolGenocchiNumber_odd_pow_mul_sub hm n 1 lam
  simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul, Bernoulli.multiAltSum_one_order, neg_one_mul, mul_neg, Finset.sum_neg_distrib,
    neg_neg] at h
  exact h

/-- Howard's odd-multiplier recurrence for classical Genocchi numbers
(Corollary 2.12, `main.tex:484-488`). -/
theorem genocchiNumber_odd_recurrence {m : ℕ} (hm : Odd m) (n : ℕ) :
    ((m : ℚ) ^ n - (m : ℚ)) * genocchiNumber n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (m : ℚ) ^ k * genocchiNumber k *
        Bernoulli.altPowerSum (n - k) (m - 1) := by
  simpa [sub_mul] using apostolGenocchiNumber_one_order_odd_recurrence hm n (1 : ℚ)

/-- Sharp even-multiplier Howard-type recurrence relating higher-order Apostol–Genocchi and
Apostol–Bernoulli numbers over $K$ (Theorem 2.13, `main.tex:490-494`). -/
theorem apostolGenocchiNumber_even_pow_mul_sub {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm0 : 0 < m) (hm : Even m) (n l : ℕ) (lam : K) :
    (m : K) ^ l * apostolGenocchiNumber l lam n -
        (-2 : K) ^ l * (m : K) ^ n * higherOrderApostolBernoulliNumber l (lam ^ m) n =
      (-2 : K) ^ l * ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
          higherOrderApostolBernoulliNumber l (lam ^ m) k * ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : K) * (-1 : K) ^ j * Bernoulli.multiAltSum (n - k) j (m - 1) lam := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hmul := congrArg ((m : K) ^ l * ·)
    (Polynomial.aeval_apostolGenocchi_mul_of_even hm0 hm n l 0 lam)
  have hscale : (m : K) ^ l * ((-2 : K) ^ l * ((m : K) ^ n / (m : K) ^ l)) =
      (-2 : K) ^ l * (m : K) ^ n := by rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero l hmK)]
  rw [mul_zero, Polynomial.aeval_apostolGenocchi_zero, zpow_sub₀ hmK, zpow_natCast, zpow_natCast,
    ← mul_assoc ((m : K) ^ l), hscale, mul_assoc ((-2 : K) ^ l)] at hmul
  simp_rw [zero_add, Polynomial.aeval_higherOrderApostolBernoulli] at hmul
  rw [mul_sum_multiIndexBox_appell hmK (higherOrderApostolBernoulliNumber l (lam ^ m)) n l lam]
    at hmul
  linear_combination hmul

/-- Order-$1$ even-multiplier recurrence for Apostol–Genocchi and Apostol–Bernoulli numbers
(Theorem 2.13 / Corollary 2.14 at order $l = 1$, `main.tex:490-518`). -/
theorem apostolGenocchiNumber_one_order_even_recurrence {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n : ℕ) (lam : K) :
    (m : K) * apostolGenocchiNumber 1 lam n +
        2 * (m : K) ^ n * higherOrderApostolBernoulliNumber 1 (lam ^ m) n =
      2 * ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
        higherOrderApostolBernoulliNumber 1 (lam ^ m) k *
          Bernoulli.weightedAltSum (n - k) (m - 1) lam := by
  have h := apostolGenocchiNumber_even_pow_mul_sub hm0 hm n 1 lam
  simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul, Bernoulli.multiAltSum_one_order, neg_one_mul, mul_neg, Finset.sum_neg_distrib] at h
  linear_combination h

/-- Specialization of `apostolGenocchiNumber_even_pow_mul_sub` at $\lambda = 1$
(Corollary 2.14, `main.tex:515-518`). -/
theorem apostolGenocchiNumber_one_even_pow_sub {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm0 : 0 < m) (hm : Even m) (n l : ℕ) :
    (m : K) ^ l * apostolGenocchiNumber l (1 : K) n -
        (-2 : K) ^ l * (m : K) ^ n * higherOrderApostolBernoulliNumber l (1 : K) n =
      (-2 : K) ^ l * ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (m : K) ^ k *
          higherOrderApostolBernoulliNumber l (1 : K) k * ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : K) * (-1 : K) ^ j * Bernoulli.multiAltSum (n - k) j (m - 1) (1 : K) :=
  by simpa using apostolGenocchiNumber_even_pow_mul_sub hm0 hm n l (1 : K)

/-- Classical even-multiplier recurrence expressing Genocchi numbers via Bernoulli numbers
(Corollary 2.14 at order $l = 1$, `main.tex:515-518`). -/
theorem genocchiNumber_even_recurrence {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n : ℕ) :
    (m : ℚ) * genocchiNumber n + 2 * (m : ℚ) ^ n * _root_.bernoulli n =
      2 * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (m : ℚ) ^ k * _root_.bernoulli k *
        Bernoulli.altPowerSum (n - k) (m - 1) := by
  simpa using apostolGenocchiNumber_one_order_even_recurrence hm0 hm n (1 : ℚ)

/-- Complex lowering-order recurrence for higher-order Apostol–Genocchi numbers ($n, k \ge 1$;
Theorem 2.15, `main.tex:520-523`). -/
theorem apostolGenocchiNumber_lowering_order_complex {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (lam : ℂ) :
    apostolGenocchiNumber (n + 1) lam k =
      2 * (k : ℂ) * apostolGenocchiNumber n lam (k - 1) -
        (2 - 2 * (k : ℂ) / (n : ℂ)) * apostolGenocchiNumber n lam k :=
  apostolGenocchiNumber_succ_order hn hk lam

/-! ### 5. Single-slice counterexamples and concrete intended-domain evaluations -/

private lemma multiAltSum_two_order_rat (k m : ℕ) (q : ℚ) :
    Bernoulli.multiAltSum k 2 m q = ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℚ) * Bernoulli.weightedAltSum r m q * Bernoulli.weightedAltSum (k - r) m q := by
  set S : ℚ⟦X⟧ := ∑ j ∈ Finset.range m, PowerSeries.C ((-1 : ℚ) ^ j * q ^ (j + 1)) *
    PowerSeries.rescale ((j + 1 : ℕ) : ℚ) (PowerSeries.exp ℚ) with hS
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hc := congrArg ((k.factorial : ℚ) * PowerSeries.coeff k ·) (sq S)
  rw [hS, PowerSeries.coeff_pow_sum_C_mul_rescale_exp, ← hS, smul_eq_mul,
    mul_inv_cancel_left₀ hk_ne, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  rw [hc]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hkr_ne : ((k - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
  have hch : (k.choose r : ℚ) * (r.factorial : ℚ) * ((k - r).factorial : ℚ) = (k.factorial : ℚ) :=
    mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  have hc1 := PowerSeries.coeff_pow_sum_C_mul_rescale_exp r 1 m q
  have hc2 := PowerSeries.coeff_pow_sum_C_mul_rescale_exp (k - r) 1 m q
  rw [pow_one, ← hS, Bernoulli.multiAltSum_one_order, smul_eq_mul] at hc1 hc2
  rw [hc1, hc2]; field_simp [hr_ne, hkr_ne]
  linear_combination
    -Bernoulli.weightedAltSum r m q * Bernoulli.weightedAltSum (k - r) m q * hch

private lemma apostolGenocchiNumber_two_order_two {K : Type*} [Field K] [CharZero K] {lam : K}
    (hlam : lam ≠ -1) : apostolGenocchiNumber 2 lam 2 = 8 / (lam + 1) ^ 2 := by
  have hlam1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  have hg0 : apostolGenocchiNumber 1 lam 0 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt hlam zero_lt_one
  have hd1 := Polynomial.aeval_apostolGenocchi_one_add_one lam 1 0
  rw [zero_add, Polynomial.aeval_apostolGenocchi_zero, Polynomial.aeval_apostolGenocchi,
    Finset.sum_range_succ, Finset.sum_range_one, hg0] at hd1
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, one_pow, mul_one, zero_add,
    Nat.choose_self, Nat.sub_self, pow_zero] at hd1
  have hg1 : apostolGenocchiNumber 1 lam 1 = 2 / (lam + 1) := by
    rw [eq_div_iff hlam1]; linear_combination hd1
  have hd2 := Polynomial.aeval_apostolGenocchi_one_add_one lam 2 0
  rw [zero_add, Polynomial.aeval_apostolGenocchi_zero, Polynomial.aeval_apostolGenocchi,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hg0] at hd2
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, one_pow, mul_one, zero_add,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_self, pow_zero,
    show 2 - 1 = 1 from rfl, zero_pow one_ne_zero] at hd2
  have hg2 : apostolGenocchiNumber 1 lam 2 = -4 * lam / (lam + 1) ^ 2 := by
    rw [hg1] at hd2; rw [eq_div_iff (pow_ne_zero 2 hlam1)]
    have hmul := congrArg ((lam + 1) * ·) hd2; field_simp [hlam1] at hmul; linear_combination hmul
  rw [apostolGenocchiNumber_succ_order le_rfl (by decide), show 2 - 1 = 1 from rfl, hg1, hg2]
  field_simp [hlam1]; ring

/-- At odd $m = 3$, $n = 2$, $l = 2$, and $\lambda = 2 / 3 \in \mathbb{C}$, the difference
$3^2 G_2^{(2)}((2 / 3)^3) - 3^2 G_2^{(2)}(2 / 3)$ differs from the single-slice sum of
Theorem 2.9 (`main.tex:440-445`). -/
theorem counterexample_thm29_single_slice :
    (3 : ℂ) ^ 2 * apostolGenocchiNumber 2 ((2 / 3 : ℂ) ^ 3) 2 -
        (3 : ℂ) ^ 2 * apostolGenocchiNumber 2 (2 / 3 : ℂ) 2 ≠
      (-1 : ℂ) ^ (2 - 1 : ℕ) * ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℂ) * (3 : ℂ) ^ k * apostolGenocchiNumber 2 ((2 / 3 : ℂ) ^ 3) k *
          Bernoulli.multiAltSum (2 - k) 2 2 (2 / 3 : ℂ) := by
  have hg0 : apostolGenocchiNumber 2 ((2 / 3 : ℂ) ^ 3) 0 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt (by norm_num) (by decide)
  have hg1 : apostolGenocchiNumber 2 ((2 / 3 : ℂ) ^ 3) 1 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt (by norm_num) (by decide)
  have hg2L : apostolGenocchiNumber 2 ((2 / 3 : ℂ) ^ 3) 2 = 5832 / 1225 := by
    rw [apostolGenocchiNumber_two_order_two (by norm_num)]; norm_num
  have hg2R : apostolGenocchiNumber 2 (2 / 3 : ℂ) 2 = 72 / 25 := by
    rw [apostolGenocchiNumber_two_order_two (by norm_num)]; norm_num
  have hz : Bernoulli.multiAltSum 0 2 2 (2 / 3 : ℂ) = 4 / 81 := by
    rw [Bernoulli.multiAltSum_zero_left, Bernoulli.weightedAltSum_def, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1, hg2L, hg2R,
    Nat.sub_self, hz]; norm_num [Nat.choose]

/-- At odd $m = 3$, $n = 2$, and $l = 1$, omitting $3^k$ in Corollary 2.10 (`main.tex:468-473`)
yields $-2$ against $-6$. -/
theorem counterexample_cor210_stated :
    ((3 : ℚ) ^ 2 - (3 : ℚ) ^ 1) * apostolGenocchiNumber 1 (1 : ℚ) 2 ≠
      (-1 : ℚ) ^ (1 - 1 : ℕ) * ∑ k ∈ Finset.range 3, (Nat.choose 2 k : ℚ) *
        apostolGenocchiNumber 1 (1 : ℚ) k * Bernoulli.multiAltSum (2 - k) 1 2 (1 : ℚ) := by
  simp only [apostolGenocchiNumber_one_one, Algebra.algebraMap_self, RingHom.id_apply,
    Bernoulli.multiAltSum_one_order, Bernoulli.weightedAltSum_def, Finset.sum_range_succ,
    Finset.sum_range_zero, genocchiNumber_zero, genocchiNumber_one, genocchiNumber_two]
  norm_num [Nat.choose]

/-- Even with $3^k$ included, at odd $m = 3$, $n = 3$, $l = 2$, the single-slice sum of
Corollary 2.10 (`main.tex:468-473`) at $\lambda = 1$ vanishes whereas
$(3^3 - 3^2) G_3^{(2)}(1) = -108$. -/
theorem counterexample_cor210_single_slice :
    ((3 : ℚ) ^ 3 - (3 : ℚ) ^ 2) * apostolGenocchiNumber 2 (1 : ℚ) 3 ≠
      (-1 : ℚ) ^ (2 - 1 : ℕ) * ∑ k ∈ Finset.range 4, (Nat.choose 3 k : ℚ) * (3 : ℚ) ^ k *
        apostolGenocchiNumber 2 (1 : ℚ) k * Bernoulli.multiAltSum (3 - k) 2 2 (1 : ℚ) := by
  have hg0 : apostolGenocchiNumber 2 (1 : ℚ) 0 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt (by norm_num) (by decide)
  have hg1 : apostolGenocchiNumber 2 (1 : ℚ) 1 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt (by norm_num) (by decide)
  have hz1 : Bernoulli.multiAltSum 1 2 2 (1 : ℚ) = 0 := by
    rw [multiAltSum_two_order_rat]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bernoulli.weightedAltSum_def]
    norm_num [Nat.choose]
  have hz0 : Bernoulli.multiAltSum 0 2 2 (1 : ℚ) = 0 := by
    rw [Bernoulli.multiAltSum_zero_left, Bernoulli.weightedAltSum_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hg0, hg1, apostolGenocchiNumber_two_one_two, apostolGenocchiNumber_two_one_three]
  simp only [show 3 - 2 = 1 from rfl, Nat.sub_self, hz1, hz0]; norm_num

/-- At even $m = 2$, $n = 1$, $l = 2$, and $\lambda = 1 \in \mathbb{C}$, the single-slice sum of
Theorem 2.13 (`main.tex:490-494`) vanishes whereas the left-hand side equals $8$. -/
theorem counterexample_thm213_single_slice :
    (2 : ℂ) ^ 2 * apostolGenocchiNumber 2 (1 : ℂ) 1 -
        (-2 : ℂ) ^ 2 * (2 : ℂ) ^ 1 * higherOrderApostolBernoulliNumber 2 ((1 : ℂ) ^ 2) 1 ≠
      (2 : ℂ) ^ 2 * ∑ k ∈ Finset.range 2, (Nat.choose 1 k : ℂ) * (2 : ℂ) ^ k *
        higherOrderApostolBernoulliNumber 2 ((1 : ℂ) ^ 2) k *
          Bernoulli.multiAltSum (1 - k) 2 1 (1 : ℂ) := by
  have hg1 : apostolGenocchiNumber 2 (1 : ℂ) 1 = 0 :=
    apostolGenocchiNumber_eq_zero_of_lt (by norm_num) (by decide)
  have hb0 : higherOrderApostolBernoulliNumber 2 (1 : ℂ) 0 = 1 := by
    rw [higherOrderApostolBernoulliNumber_one_right, norlundBernoulliNumber_zero]
  have hb1 : higherOrderApostolBernoulliNumber 2 (1 : ℂ) 1 = -1 := by
    have h := map_higherOrderApostolBernoulliNumber (algebraMap ℚ ℂ) 2 (1 : ℚ) 1
    rw [higherOrderApostolBernoulliNumber_two_one_one, map_neg, map_one] at h; exact h.symm
  have hz1 : Bernoulli.multiAltSum 1 2 1 (1 : ℂ) = 2 := by
    have hq : Bernoulli.multiAltSum 1 2 1 (1 : ℚ) = 2 := by
      rw [multiAltSum_two_order_rat]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bernoulli.weightedAltSum_def]
      norm_num [Nat.choose]
    have h := Bernoulli.map_multiAltSum (algebraMap ℚ ℂ) 1 2 1 (1 : ℚ)
    rw [hq, map_ofNat, map_one] at h; exact h.symm
  have hz0 : Bernoulli.multiAltSum 0 2 1 (1 : ℂ) = 1 := by
    rw [Bernoulli.multiAltSum_zero_left, Bernoulli.weightedAltSum_def, Finset.sum_range_one]
    norm_num
  simp only [one_pow, Finset.sum_range_succ, Nat.sub_zero, Nat.sub_self, hg1, hb0, hb1, hz1, hz0]
  norm_num [Nat.choose]

/-- At even $m = 2$, $n = 1$, and $l = 1$, writing $B_n^{(l)}$ for $B_k^{(l)}$ in Corollary 2.14
(`main.tex:515-518`) yields $-3 \neq 0$. -/
theorem counterexample_cor214_stated :
    (2 : ℚ) ^ 1 * apostolGenocchiNumber 1 (1 : ℚ) 1 -
        (-2 : ℚ) ^ 1 * (2 : ℚ) ^ 1 * higherOrderApostolBernoulliNumber 1 (1 : ℚ) 1 ≠
      (2 : ℚ) ^ 1 * ∑ k ∈ Finset.range 2, (Nat.choose 1 k : ℚ) * (2 : ℚ) ^ k *
        higherOrderApostolBernoulliNumber 1 (1 : ℚ) 1 *
          Bernoulli.multiAltSum (1 - k) 1 1 (1 : ℚ) := by
  simp only [apostolGenocchiNumber_one_one, higherOrderApostolBernoulliNumber_one_one,
    Algebra.algebraMap_self, RingHom.id_apply, Bernoulli.multiAltSum_one_order,
    Bernoulli.weightedAltSum_def, Finset.sum_range_succ, Finset.sum_range_zero, genocchiNumber_one,
    _root_.bernoulli_one]; norm_num [Nat.choose]

/-- Non-degenerate evaluation $Z_2^{(2)}(3; 1 / 2) = 3 / 4$ in $\mathbb{Q}$. -/
theorem Bernoulli.multiAltSum_two_two_three_half :
    Bernoulli.multiAltSum 2 2 3 (1 / 2 : ℚ) = 3 / 4 := by
  rw [multiAltSum_two_order_rat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bernoulli.weightedAltSum_def]
  norm_num [Nat.choose]

/-- Both sides of the repaired odd-multiplier recurrence at $m = 3$, $n = 2$, $l = 2$,
$\lambda = 2 / 3 \in \mathbb{Q}$ equal $20736 / 1225$. -/
theorem apostolGenocchiNumber_odd_pow_mul_sub_three_two_two :
    (3 : ℚ) ^ 2 * apostolGenocchiNumber 2 ((2 / 3 : ℚ) ^ 3) 2 -
        (3 : ℚ) ^ 2 * apostolGenocchiNumber 2 (2 / 3 : ℚ) 2 = 20736 / 1225 ∧
      - ∑ k ∈ Finset.range 3, (Nat.choose 2 k : ℚ) * (3 : ℚ) ^ k *
          apostolGenocchiNumber 2 ((2 / 3 : ℚ) ^ 3) k * ∑ j ∈ Finset.Icc 1 2,
            (Nat.choose 2 j : ℚ) * (-1 : ℚ) ^ j *
              Bernoulli.multiAltSum (2 - k) j 2 (2 / 3 : ℚ) = 20736 / 1225 := by
  have hlhs : (3 : ℚ) ^ 2 * apostolGenocchiNumber 2 ((2 / 3 : ℚ) ^ 3) 2 -
      (3 : ℚ) ^ 2 * apostolGenocchiNumber 2 (2 / 3 : ℚ) 2 = 20736 / 1225 := by
    rw [apostolGenocchiNumber_two_order_two (by norm_num),
      apostolGenocchiNumber_two_order_two (by norm_num)]; norm_num
  exact ⟨hlhs, (apostolGenocchiNumber_odd_pow_mul_sub ⟨1, by ring⟩ 2 2 (2 / 3 : ℚ)).symm.trans hlhs⟩

end HowardRecurrencesAndLowering

end Papers.arxiv_1104_1501
