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

public import Papers.arxiv_1112_5902.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified $q$-Genocchi Zeta Functions: Mellin Transform and Analytic Continuations

Formalizes the analytic continuations and negative-integer interpolation theorems from Section 3
of Serkan Araci, Mehmet Açikgöz, Feng Qi, and Hassan Jolany, *"A note on the modified $q$-Genocchi
numbers and polynomials with weight $(\alpha, \beta)$ and their interpolation function at
negative integers"* (`arXiv:1112.5902`), under standard Lean axioms.

## Main declarations

- Regime A ($q > 1$, $\alpha \ge 1$, $x > 0$): `qGenocchiZetaKernel`, `qGenocchiZetaCont`,
  `qGenocchiZetaDomain`, `isOpen_qGenocchiZetaDomain`, `hasSum_qGenocchiZetaCont_of_re_pos`,
  `mellin_qGenocchiZetaKernel_eq`, `mellin_qGenocchiZetaKernel_eq_cont`,
  `mellin_inv_mul_qGenocchiZetaKernel_eq`, `differentiableOn_qGenocchiZetaCont`,
  `qGenocchiZetaCont_neg_nat`.
- Regime A pole refutation: `tendsto_qGenocchiZetaCont_pole_witness`,
  `not_exists_entire_extension_qGenocchiZeta`,
  `not_exists_entire_extension_qGenocchiZeta_of_one_lt_re`.
- Regime B ($0 < q < 1$, $\alpha \ge 1$, $x > 0$): `qGenocchiZetaSub`,
  `summable_abel_qGenocchiZetaSub`, `tendsto_abel_qGenocchiZetaSub`,
  `differentiable_qGenocchiZetaSub`, `qGenocchiZetaSub_neg_nat`.
- Divergence of eq. (112) Dirichlet series:
  `not_summable_qGenocchiZetaSeries_of_lt_one`,
  `not_summable_qGenocchiZetaSeries_neg_nat`.

## Source correspondence

Section 3 (Mellin transform, Dirichlet series, meromorphic continuation for $q > 1$, Abel
regularization for $0 < q < 1$, and Theorem 6 negative-integer interpolation).

## Formalization Notes

- **Meromorphic rather than entire continuation for $q > 1$**: Definition 2 claims that
  $\xi^{(\alpha,\beta)}(s, x \mid q)$ continues analytically to an entire function on $\mathbb{C}$.
  For $q > 1$, $\alpha \ge 1$, $x > 0$, `qGenocchiZetaCont` has simple poles at
  $1 + q^{-\alpha (s + k)} = 0$; `tendsto_qGenocchiZetaCont_pole_witness` exhibits residue
  $-3 / \log 2 \ne 0$ at $s_0 = (\pi / \log 2) i$ ($q = 2$, $\alpha = \beta = x = 1$), and
  `not_exists_entire_extension_qGenocchiZeta` proves no entire extension exists. For $0 < q < 1$,
  `qGenocchiZetaSub` is genuinely entire (`differentiable_qGenocchiZetaSub`).
- **Divergence of eq. (112) series**: for $0 < q < 1$, the unregularized series diverges for all
  $s \in \mathbb{C}$ (`not_summable_qGenocchiZetaSeries_of_lt_one`); even for $q > 1$, direct
  substitution $s = -n$ into the Dirichlet series diverges
  (`not_summable_qGenocchiZetaSeries_neg_nat`).
-/

@[expose] public section

open Filter Topology Finset Set MeasureTheory Complex
open scoped Nat

namespace Papers.arxiv_1112_5902

section Helpers

private lemma qInt_two_eq_one_add_complex (z : ℂ) : QAnalogue.qInt z 2 = 1 + z := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_sub_eq {R : Type*} [Ring R] {l n : ℕ} (hln : l ≤ n) :
    (-1 : R) ^ (n - l) = (-1 : R) ^ n * (-1 : R) ^ l := by
  calc (-1 : R) ^ (n - l) = (-1 : R) ^ (n - l) * ((-1 : R) ^ l * (-1 : R) ^ l) := by
          rw [neg_one_pow_mul_self, mul_one]
    _ = (-1 : R) ^ n * (-1 : R) ^ l := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hln]

private lemma ascPochhammer_eval_eq_prod_range (s : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval s = ∏ j ∈ Finset.range k, (s + (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma differentiableAt_ascPochhammer_eval (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (ascPochhammer ℂ k).eval z) s := by
  induction k generalizing s with
  | zero => simp [differentiableAt_const]
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]; exact (ih s).mul (differentiableAt_id.add_const _)

private lemma ascPochhammer_eval_div_factorial_eq_choose (s : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval s / (k.factorial : ℂ) = Ring.choose (s + k - 1) k := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hk, ← nsmul_eq_mul', ← Ring.descPochhammer_eq_factorial_smul_choose,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  congr 2; ring

private lemma ascPochhammer_eval_neg_natCast_div_factorial (k n : ℕ) :
    (ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ) = (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp [hk_ne]

private lemma norm_ascPochhammer_div_factorial_le {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval s / (k.factorial : ℂ)‖ ≤
      ∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ) := by
  rw [ascPochhammer_eval_eq_prod_range, norm_div, Complex.norm_natCast,
    ← Finset.prod_range_add_one_eq_factorial k, Nat.cast_prod, norm_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (norm_nonneg _) (by positivity)) fun j _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right ((norm_add_le s (j : ℂ)).trans
    (by simpa [Complex.norm_natCast] using add_le_add_right hs (j : ℝ))) (by positivity)

private lemma summable_pochhammer_bound_mul_rpow {R : ℝ} (hR : 0 ≤ R) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ ↦ (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ρ ^ k := by
  set a : ℕ → ℝ := fun k ↦ (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ρ ^ k
  set r : ℝ := (1 + ρ) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1 : Tendsto (fun j : ℕ ↦ (R + j) / (j + 1 : ℝ)) atTop (𝓝 1) := by
    have hrw : (fun j : ℕ ↦ (R + j) / (j + 1 : ℝ)) = fun j : ℕ ↦ (R - 1) / (j + 1 : ℝ) + 1 := by
      ext j; field_simp [(by positivity : (j + 1 : ℝ) ≠ 0)]; ring
    rw [hrw]; simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (((by simpa using h1.mul (tendsto_const_nhds (x := ρ)) :
    Tendsto (fun j : ℕ ↦ ((R + j) / (j + 1 : ℝ)) * ρ) atTop (𝓝 ρ)).eventually
    (gt_mem_nhds (by dsimp [r]; linarith : ρ < r))).mono fun _ hj ↦ hj.le)
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (pow_nonneg hρ0 k)
  have hstep : ∀ k : ℕ, J ≤ k → a (k + 1) ≤ r * a k := fun k hk ↦ by
    simp only [a, Finset.prod_range_succ, pow_succ]
    calc ((∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ((R + k) / (k + 1 : ℝ))) * (ρ ^ k * ρ)
          = (((R + k) / (k + 1 : ℝ)) * ρ) * a k := by dsimp [a]; ring
      _ ≤ r * a k := mul_le_mul_of_nonneg_right (hJ k hk) (ha0 k)
  refine (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le (fun m ↦ ha0 (m + J)) ?_
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left (a J)))
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [add_right_comm m 1 J, pow_succ', mul_left_comm]
    exact (hstep (m + J) (Nat.le_add_left J m)).trans (mul_le_mul_of_nonneg_left ih hr0.le)

private lemma summable_pochhammer_double {s : ℂ} {A ρ r : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) {a z : ℕ → ℂ} (ha : ∀ k, ‖a k‖ ≤ A * ρ ^ k)
    (hz : ∀ k, ‖z k‖ ≤ r) :
    Summable fun p : ℕ × ℕ ↦
      ((ascPochhammer ℂ p.2).eval s / (p.2.factorial : ℂ)) * a p.2 * (z p.2) ^ p.1 := by
  set F : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.2).eval s / (p.2.factorial : ℂ)) * a p.2 * (z p.2) ^ p.1
  have hsum_g := summable_pochhammer_bound_mul_rpow (norm_nonneg s) hρ0 hρ1
  have hle : ∀ m k : ℕ, ‖F (m, k)‖ ≤
      A * r ^ m * ((∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * ρ ^ k) := fun m k ↦ by
    simp only [F, norm_mul, norm_pow]
    have h1 := norm_ascPochhammer_div_factorial_le (s := s) le_rfl k; have h2 := ha k
    have h3 : ‖z k‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg _) (hz k) m
    calc ‖(ascPochhammer ℂ k).eval s / (k.factorial : ℂ)‖ * ‖a k‖ * ‖z k‖ ^ m
        ≤ (∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * (A * ρ ^ k) * r ^ m := by gcongr
      _ = A * r ^ m * ((∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * ρ ^ k) := by ring
  refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun m ↦
    (hsum_g.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle m), ?_⟩)
  set S : ℝ := ∑' k : ℕ, (∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * ρ ^ k
  have hgeom_S : Summable fun m : ℕ ↦ A * r ^ m * S := by
    simpa only [mul_assoc] using ((summable_geometric_of_lt_one hr0 hr1).mul_left A).mul_right S
  refine hgeom_S.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [← tsum_mul_left]; exact Summable.tsum_le_tsum (hle m)
    ((hsum_g.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle m)) (hsum_g.mul_left _)

private lemma cpow_ofReal_mul {u : ℝ} (hu : 0 < u) (y : ℝ) (z : ℂ) :
    ((u ^ y : ℝ) : ℂ) ^ z = (u : ℂ) ^ ((y : ℂ) * z) := by
  have him : (Complex.log (u : ℂ) * (y : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log hu.le, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [Complex.ofReal_cpow hu.le, ← Complex.cpow_mul (z := z)
    (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]

private lemma cpow_ofReal_eq_exp {u : ℝ} (hu : 0 < u) (z : ℂ) :
    (u : ℂ) ^ z = Complex.exp ((Real.log u : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.ofReal_log hu.le]

private lemma qBracket_pos_of_one_lt {u : ℝ} (hu : 1 < u) {y : ℝ} (hy : 0 < y) :
    0 < Real.qBracket u y := by
  rw [Real.qBracket_def, ite_eq_right hu.ne']
  exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow hu hy)) (sub_neg.mpr hu)

private lemma mul_pow_qBracket_le_qBracket_add {u : ℝ} (hu : 1 < u) (x : ℝ) (m : ℕ) :
    u ^ m * Real.qBracket u x ≤ Real.qBracket u ((m : ℝ) + x) := by
  rw [Real.qBracket_add (zero_lt_one.trans hu), Real.rpow_natCast]
  exact le_add_of_nonneg_left (Real.qBracket_nonneg (zero_lt_one.trans hu) (Nat.cast_nonneg m))

private lemma mem_eball_zero_ofReal_of_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (w : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  simpa [← NNReal.coe_lt_coe, Complex.norm_real, abs_of_nonneg hw0] using hw1

private lemma exists_ball_den_lb_fin (f : ℕ → ℂ → ℂ) (hf : ∀ k, Continuous (f k))
    (s₀ : ℂ) (hs₀ : ∀ k, f k s₀ ≠ 0) (N : ℕ) :
    ∃ r > 0, ∃ c > 0, ∀ k < N, ∀ s ∈ Metric.ball s₀ r, c ≤ ‖f k s‖ := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, 1, zero_lt_one, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨r₁, hr₁, c₁, hc₁, hbd₁⟩ := ih
    obtain ⟨r₂, hr₂, hbd₂⟩ := Metric.mem_nhds_iff.mp
      ((hf N).continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr (hs₀ N)))))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min c₁ (‖f N s₀‖ / 2),
      lt_min hc₁ (half_pos (norm_pos_iff.mpr (hs₀ N))), fun k hk s hs ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
    · exact (min_le_left _ _).trans (hbd₁ k hkN s (Metric.ball_subset_ball (min_le_left _ _) hs))
    · exact (min_le_right _ _).trans (hbd₂ (Metric.ball_subset_ball (min_le_right _ _) hs)).le

end Helpers

/-! ### 1. Regime A ($q > 1$, $\alpha \ge 1$, $x > 0$): Mellin Transform & Meromorphic Continuation
-/

section RegimeA

/-- Mellin kernel `-C_q^{(α,β)}(-t, x) = [2]_{q^β} t ∑_{m=0}^∞ (-1)^m exp(-t [m + x]_{q^α})`. -/
noncomputable def qGenocchiZetaKernel (q : ℝ) (α β : ℕ) (x t : ℝ) : ℂ :=
  QAnalogue.qInt ((q : ℂ) ^ β) 2 * (t : ℂ) *
    ∑' m : ℕ, (-1 : ℂ) ^ m * Complex.exp (-(t : ℂ) * (Real.qBracket (q ^ α) (m + x) : ℂ))

/-- Definitional unfolding of `qGenocchiZetaKernel`. -/
theorem qGenocchiZetaKernel_def (q : ℝ) (α β : ℕ) (x t : ℝ) :
    qGenocchiZetaKernel q α β x t = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (t : ℂ) *
      ∑' m : ℕ, (-1 : ℂ) ^ m * Complex.exp (-(t : ℂ) * (Real.qBracket (q ^ α) (m + x) : ℂ)) := rfl

/-- Pochhammer analytic continuation $\xi^{(\alpha,\beta)}(s, x \mid q)$ in Regime A ($q > 1$,
$\alpha \ge 1$, $x > 0$). -/
noncomputable def qGenocchiZetaCont (q : ℝ) (α β : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s) *
    ∑' k : ℕ, ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
      (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * (s + k))) / (1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)))

/-- Definitional unfolding of `qGenocchiZetaCont`. -/
theorem qGenocchiZetaCont_def (q : ℝ) (α β : ℕ) (x : ℝ) (s : ℂ) :
    qGenocchiZetaCont q α β x s = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s) *
      ∑' k : ℕ, ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * (s + k))) / (1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k))) := rfl

/-- Natural domain of holomorphicity of `qGenocchiZetaCont`, excluding $1 + q^{-\alpha(s+k)} = 0$.
-/
def qGenocchiZetaDomain (q : ℝ) (α : ℕ) : Set ℂ :=
  {s : ℂ | ∀ k : ℕ, 1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)) ≠ 0}

/-- Membership characterization for `qGenocchiZetaDomain`. -/
@[simp, grind =]
theorem mem_qGenocchiZetaDomain_iff (q : ℝ) (α : ℕ) (s : ℂ) :
    s ∈ qGenocchiZetaDomain q α ↔ ∀ k : ℕ, 1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)) ≠ 0 := Iff.rfl

/-- Every point in `{s : ℂ | 0 < s.re}` lies in `qGenocchiZetaDomain q α` for `q > 1`, `α ≥ 1`. -/
theorem mem_qGenocchiZetaDomain_of_re_pos {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α)
    {s : ℂ} (hs : 0 < s.re) : s ∈ qGenocchiZetaDomain q α := by
  intro k hzero; have hu : 1 < q ^ α := one_lt_pow₀ hq (by omega)
  have hnorm : ‖((q ^ α : ℝ) : ℂ) ^ (-(s + k))‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hu (by simp; linarith)
  rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm

/-- Every non-positive integer `-n : ℂ` lies in `qGenocchiZetaDomain q α` for `q > 1`. -/
theorem neg_natCast_mem_qGenocchiZetaDomain {q : ℝ} (hq : 1 < q) (α n : ℕ) :
    (-n : ℂ) ∈ qGenocchiZetaDomain q α := by
  intro k hzero; have hu0 : 0 < q ^ α := pow_pos (zero_lt_one.trans hq) α
  have hreal : ((q ^ α : ℝ) : ℂ) ^ (-((-n : ℂ) + k)) = (((q ^ α) ^ ((n : ℝ) - k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hu0.le]; congr 1; push_cast; ring
  rw [hreal, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hzero
  exact (by linarith [Real.rpow_pos_of_pos hu0 ((n : ℝ) - k)] :
    0 < 1 + (q ^ α) ^ ((n : ℝ) - k)).ne' hzero

/-- Openness of `qGenocchiZetaDomain q α` for `1 < q` and `1 ≤ α`. -/
theorem isOpen_qGenocchiZetaDomain {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) :
    IsOpen (qGenocchiZetaDomain q α) := by
  have hu : 1 < q ^ α := one_lt_pow₀ hq (by omega); have hu0 : 0 < q ^ α := zero_lt_one.trans hu
  rw [Metric.isOpen_iff]; intro s₀ hs₀; set R : ℝ := ‖s₀‖ + 1; set N : ℕ := ⌊R⌋₊ + 1
  obtain ⟨rfin, hrfin, cfin, hcfin, hfin_bd⟩ := exists_ball_den_lb_fin
    (fun k s ↦ 1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)))
    (fun k ↦ by simp_rw [cpow_ofReal_eq_exp hu0]; fun_prop) s₀ hs₀ N
  refine ⟨min 1 rfin, lt_min zero_lt_one hrfin, fun s hs k ↦ ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact norm_pos_iff.mp (hcfin.trans_le
      (hfin_bd k hk s (Metric.ball_subset_ball (min_le_right _ _) hs)))
  · have hs0 : ‖s - s₀‖ < 1 := (mem_ball_iff_norm.mp hs).trans_le (min_le_left _ _)
    have hre : -R < s.re := by
      have := Complex.re_le_norm (-s); rw [norm_neg, Complex.neg_re] at this
      linarith [norm_le_norm_sub_add s s₀]
    have hN_gt : R < ((N : ℕ) : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one R
    have hnorm : ‖((q ^ α : ℝ) : ℂ) ^ (-(s + k))‖ < 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      exact Real.rpow_lt_one_of_one_lt_of_neg hu (by
        simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re]
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [hre, hN_gt, hkN])
    intro hzero; rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm

private lemma qBracket_cpow_neg_hasSum {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (m : ℕ) :
    HasSum (fun k : ℕ ↦ (((q : ℂ) ^ α - 1) ^ s) *
        ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * (s + k))) * (((q ^ α : ℝ) : ℂ) ^ (-(s + k))) ^ m)
      (1 / ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s) := by
  set u : ℝ := q ^ α; have hu : 1 < u := one_lt_pow₀ hq (by omega)
  have hu0 : 0 < u := zero_lt_one.trans hu; have hmx : 0 < (m : ℝ) + x := by positivity
  set w : ℝ := u ^ (-((m : ℝ) + x)); have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg hu (by linarith)
  have hqb_eq : Real.qBracket u (m + x) = u ^ ((m : ℝ) + x) * (1 - w) / (u - 1) := by
    rw [Real.qBracket_def, ite_eq_right hu.ne']
    have hmul : u ^ ((m : ℝ) + x) * w = 1 := by
      rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
    rw [show (1 : ℝ) - u ^ ((m : ℝ) + x) = -(u ^ ((m : ℝ) + x) * (1 - w)) by
        linear_combination -hmul, show (1 : ℝ) - u = -(u - 1) by ring, neg_div_neg_eq]
  have hqb_cpow : 1 / ((Real.qBracket u (m + x) : ℝ) : ℂ) ^ s =
      ((u - 1 : ℝ) : ℂ) ^ s * (((u ^ ((m : ℝ) + x) : ℝ) : ℂ) ^ (-s)) * (1 / (1 - (w : ℂ)) ^ s) := by
    rw [one_div, ← Complex.cpow_neg, hqb_eq, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (sub_pos.mpr hw1).le)
        (sub_pos.mpr hu).le, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (Real.rpow_nonneg hu0.le _) (sub_pos.mpr hw1).le, Complex.cpow_neg, Complex.cpow_neg,
      Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, one_div, div_inv_eq_mul]; ring
  have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum
    (mem_eball_zero_ofReal_of_nonneg hw0.le hw1)
  simp only [zero_add] at hbin
  have hterm := hbin.mul_left (((u - 1 : ℝ) : ℂ) ^ s * ((u ^ ((m : ℝ) + x) : ℝ) : ℂ) ^ (-s))
  rw [← hqb_cpow] at hterm; refine hterm.congr_fun fun k ↦ ?_
  have hu_cast : ((u - 1 : ℝ) : ℂ) = (q : ℂ) ^ α - 1 := by simp [u]
  simp only [FormalMultilinearSeries.ofScalars, smul_apply, List.ofFn_const, List.prod_replicate,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul]
  rw [← ascPochhammer_eval_div_factorial_eq_choose s k]
  have hpow : ((u ^ ((m : ℝ) + x) : ℝ) : ℂ) ^ (-s) * (w : ℂ) ^ k =
      ((u : ℂ) ^ (-(x : ℂ) * (s + k))) * ((u : ℂ) ^ (-(s + k))) ^ m := by
    rw [cpow_ofReal_mul hu0 ((m : ℝ) + x) (-s), ← Complex.cpow_natCast (w : ℂ) k,
      cpow_ofReal_mul hu0 (-((m : ℝ) + x)) (k : ℂ)]
    simp_rw [cpow_ofReal_eq_exp hu0, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    push_cast; ring
  rw [← hu_cast]; linear_combination -(((u - 1 : ℝ) : ℂ) ^ s *
    ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ))) * hpow

/-- **Dirichlet series agreement in Regime A**: for $q > 1$, $\alpha \ge 1$, $x > 0$,
$\mathrm{Re}(s) > 0$. -/
theorem hasSum_qGenocchiZetaCont_of_re_pos {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : ℕ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
        ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s) (qGenocchiZetaCont q α β x s) := by
  set u : ℝ := q ^ α
  have hu : 1 < u := one_lt_pow₀ hq (by omega); have hu0 : 0 < u := zero_lt_one.trans hu
  set a : ℕ → ℂ := fun k ↦ (u : ℂ) ^ (-(x : ℂ) * (s + k))
  set z : ℕ → ℂ := fun k ↦ -((u : ℂ) ^ (-(s + k)))
  have ha : ∀ k : ℕ, ‖a k‖ ≤ u ^ (-(x * s.re)) * (u ^ (-x)) ^ k := fun k ↦ by
    simp only [a, Complex.norm_cpow_eq_rpow_re_of_pos hu0, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.natCast_re]
    rw [← Real.rpow_natCast (u ^ (-x)) k, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    exact le_of_eq (congrArg (u ^ ·) (by ring))
  have hz : ∀ k : ℕ, ‖z k‖ ≤ u ^ (-s.re) := fun k ↦ by
    simp only [z, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Real.rpow_le_rpow_left_iff hu,
      Complex.neg_re, Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hF_sum := summable_pochhammer_double (s := s) (Real.rpow_nonneg hu0.le _)
    (Real.rpow_nonneg hu0.le _) (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr hx))
    (Real.rpow_nonneg hu0.le _) (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr hs)) ha hz
  set F : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.2).eval s / (p.2.factorial : ℂ)) * a p.2 * (z p.2) ^ p.1
  have hF_sum' : Summable (Function.uncurry fun m k ↦ F (m, k)) := hF_sum
  have hcomm : (∑' m : ℕ, ∑' k : ℕ, F (m, k)) = ∑' k : ℕ, ∑' m : ℕ, F (m, k) :=
    hF_sum'.tsum_comm.symm
  have hgeom : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (m, k))
      (((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) * a k / (1 + (u : ℂ) ^ (-(s + k)))) :=
    fun k ↦ by
      have hlt : ‖z k‖ < 1 :=
        (hz k).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr hs))
      simpa [F, z, sub_neg_eq_add, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one hlt).mul_left
          (((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) * a k)
  have hcol_sum : ∀ m : ℕ,
      QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s) * (∑' k : ℕ, F (m, k)) =
        QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
          ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := fun m ↦ by
    have hm2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hm1 : (-1 : ℂ) ^ m * (((q : ℂ) ^ α - 1) ^ s * ∑' k : ℕ, F (m, k)) =
        1 / ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := by
      rw [← (qBracket_cpow_neg_hasSum hq hα hx (s := s) m).tsum_eq, ← tsum_mul_left,
        ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_; dsimp only [F, z, a]
      have hzm : (-((u : ℂ) ^ (-(s + k)))) ^ m = (-1 : ℂ) ^ m * ((u : ℂ) ^ (-(s + k))) ^ m := by
        rw [neg_eq_neg_one_mul ((u : ℂ) ^ (-(s + k))), mul_pow]
      rw [hzm]
      calc (-1 : ℂ) ^ m * (((q : ℂ) ^ α - 1) ^ s * ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ) *
              ((u : ℂ) ^ (-(x : ℂ) * (s + k))) * ((-1 : ℂ) ^ m * ((u : ℂ) ^ (-(s + k))) ^ m)))
          = (((q : ℂ) ^ α - 1) ^ s * ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
              ((u : ℂ) ^ (-(x : ℂ) * (s + k))) * ((u : ℂ) ^ (-(s + k))) ^ m) *
              ((-1 : ℂ) ^ m) ^ 2 := by ring
        _ = _ := by rw [hm2, mul_one]
    calc QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s) * (∑' k : ℕ, F (m, k))
        = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m *
            ((-1 : ℂ) ^ m * (((q : ℂ) ^ α - 1) ^ s * ∑' k : ℕ, F (m, k))) := by
          linear_combination (QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s) *
            ∑' k : ℕ, F (m, k)) * (neg_one_pow_mul_self (R := ℂ) m).symm
      _ = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
            ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := by rw [hm1, mul_one_div]
  have hhas := (hF_sum.prod.hasSum).mul_left
    (QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s))
  rw [hcomm, tsum_congr fun k ↦ (hgeom k).tsum_eq] at hhas
  exact hhas.congr_fun fun m ↦ by simpa only [mul_assoc] using (hcol_sum m).symm

/-- **Mellin transform identity in Regime A**: for $q > 1$, $\alpha \ge 1$, $x > 0$,
$\mathrm{Re}(s) > 0$. -/
theorem mellin_qGenocchiZetaKernel_eq {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * qGenocchiZetaKernel q α β x t =
      QAnalogue.qInt ((q : ℂ) ^ β) 2 *
        ∑' m : ℕ, (-1 : ℂ) ^ m / ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := by
  set u : ℝ := q ^ α
  have hu : 1 < u := one_lt_pow₀ hq (by omega); have hu0 : 0 < u := zero_lt_one.trans hu
  set a : ℕ → ℝ := fun m ↦ Real.qBracket u ((m : ℝ) + x)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ qBracket_pos_of_one_lt hu (by positivity)
  set F : ℕ → ℝ → ℂ := fun m t ↦
    (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ m * Complex.exp (-(t : ℂ) * (a m : ℂ)))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioi 0)) := fun m ↦
    ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (continuousOn_of_forall_continuousAt
      fun _ ht ↦ continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))) (by fun_prop))
      measurableSet_Ioi
  have hnorm_eq : ∀ m : ℕ, ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖F m t‖ = t ^ (s.re - 1) * Real.exp (-(a m * t)) := fun m t ht ↦ by
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    rw [show -(t : ℂ) * (a m : ℂ) = ((-(a m * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hreal_int : ∀ m : ℕ,
      IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1) * Real.exp (-(a m * t))) (Set.Ioi 0) := fun m ↦ by
    have hc := ((integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ Real.exp (-y) * y ^ (s.re - 1)) 0 (ha_pos m)).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hs)).const_mul ((a m) ^ (1 - s.re))
    exact IntegrableOn.congr_fun hc (fun t ht ↦ by
      rw [mul_comm (Real.exp _), Real.mul_rpow (ha_pos m).le ht.le, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add (ha_pos m), sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul,
        mul_comm]) measurableSet_Ioi
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioi 0)) := fun m ↦
    (hreal_int m).mono' (hF_meas m) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht ↦ (hnorm_eq m t ht).le))
  have hnorm_val : ∀ m : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), ‖F m t‖) = (a m) ^ (-s.re) * Real.Gamma s.re := fun m ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm_eq m)]
    have hc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ Real.exp (-y) * y ^ (s.re - 1)) 0 (ha_pos m)
    rw [mul_zero, ← Real.Gamma_eq_integral hs, smul_eq_mul] at hc
    have heq : (a m) ^ (s.re - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (s.re - 1) * Real.exp (-(a m * t)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a m * t)) * (a m * t) ^ (s.re - 1) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [Real.mul_rpow (ha_pos m).le ht.le]; ring
    rw [hc] at heq
    have heq2 := (eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos (ha_pos m) _).ne').mpr heq
    rw [heq2, ← Real.rpow_neg_one (a m ^ (s.re - 1)), ← Real.rpow_mul (ha_pos m).le,
      ← Real.rpow_neg_one (a m), ← mul_assoc, ← Real.rpow_add (ha_pos m)]; congr 2; ring
  have hsum_norm : Summable fun m : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖ := by
    simp_rw [hnorm_val]
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg hu0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr hs))).mul_left
      ((a 0) ^ (-s.re) * Real.Gamma s.re)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (Real.rpow_nonneg (ha_pos m).le _) (Real.Gamma_pos_of_pos hs).le)
      fun m ↦ ?_
    have hrpow : (a m) ^ (-s.re) ≤ (a 0) ^ (-s.re) * (u ^ (-s.re)) ^ m := by
      calc (a m) ^ (-s.re) ≤ (u ^ m * a 0) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos hu0 m) (ha_pos 0))
              (by simpa [a] using mul_pow_qBracket_le_qBracket_add hu x m) (neg_nonpos.mpr hs.le)
        _ = (a 0) ^ (-s.re) * (u ^ (-s.re)) ^ m := by
            rw [Real.mul_rpow (pow_nonneg hu0.le m) (ha_pos 0).le, ← Real.rpow_natCast u m,
              ← Real.rpow_mul hu0.le, ← Real.rpow_natCast (u ^ (-s.re)) m, ← Real.rpow_mul hu0.le,
              mul_comm (m : ℝ), mul_comm]
    calc (a m) ^ (-s.re) * Real.Gamma s.re
        ≤ ((a 0) ^ (-s.re) * (u ^ (-s.re)) ^ m) * Real.Gamma s.re :=
          mul_le_mul_of_nonneg_right hrpow (Real.Gamma_pos_of_pos hs).le
      _ = ((a 0) ^ (-s.re) * Real.Gamma s.re) * (u ^ (-s.re)) ^ m := by ring
  have hker_eq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * qGenocchiZetaKernel q α β x t)
      (fun t : ℝ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * ∑' m : ℕ, F m t) (Set.Ioi 0) := fun t ht ↦ by
    have ht_pow : (t : ℂ) ^ (s - 2) * (t : ℂ) = (t : ℂ) ^ (s - 1) := by
      nth_rw 2 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]; congr 1; ring
    dsimp only; rw [qGenocchiZetaKernel_def]; simp_rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [F]
    linear_combination ((-1 : ℂ) ^ m * Complex.exp (-(t : ℂ) * (a m : ℂ)) *
      QAnalogue.qInt ((q : ℂ) ^ β) 2) * ht_pow
  have hFm_int : ∀ m : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), F m t) = (-1 : ℂ) ^ m / (a m : ℂ) ^ s * Complex.Gamma s := fun m ↦ by
    have heq_f : Set.EqOn (F m)
        (fun t : ℝ ↦ (-1 : ℂ) ^ m * ((t : ℂ) ^ (s - 1) * Complex.exp (-((a m : ℂ) * (t : ℂ)))))
        (Set.Ioi 0) := fun t _ ↦ by dsimp only [F]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi heq_f, integral_const_mul,
      Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (ha_pos m), one_div,
      Complex.inv_cpow_ofReal_nonneg (ha_pos m).le, div_eq_mul_inv]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hker_eq, integral_const_mul,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  simp_rw [hFm_int, tsum_mul_right]
  rw [mul_left_comm (Complex.Gamma s)⁻¹, ← mul_assoc (Complex.Gamma s)⁻¹,
    mul_assoc (Complex.Gamma s)⁻¹ _ (Complex.Gamma s), mul_comm _ (Complex.Gamma s),
    ← mul_assoc (Complex.Gamma s)⁻¹, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs),
    one_mul, mul_comm]

/-- Combined Mellin-Dirichlet-continuation identity in Regime A. -/
theorem mellin_qGenocchiZetaKernel_eq_cont {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * qGenocchiZetaKernel q α β x t =
      qGenocchiZetaCont q α β x s := by
  rw [mellin_qGenocchiZetaKernel_eq hq hα β hx hs,
    ← (hasSum_qGenocchiZetaCont_of_re_pos hq hα β hx hs).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- `mellin` formulation of the Regime A integral identity. -/
theorem mellin_inv_mul_qGenocchiZetaKernel_eq {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (t : ℂ)⁻¹ * qGenocchiZetaKernel q α β x t) s =
      Complex.Gamma s * qGenocchiZetaCont q α β x s := by
  have heq : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ((t : ℂ)⁻¹ * qGenocchiZetaKernel q α β x t))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * qGenocchiZetaKernel q α β x t) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only; rw [smul_eq_mul, ← mul_assoc, ← Complex.cpow_neg_one (t : ℂ),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]; congr 2; ring
  have hM : mellin (fun t : ℝ ↦ (t : ℂ)⁻¹ * qGenocchiZetaKernel q α β x t) s =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * qGenocchiZetaKernel q α β x t := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq]
  rw [hM, ← mellin_qGenocchiZetaKernel_eq_cont hq hα β hx hs, ← mul_assoc,
    mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs), one_mul]

private lemma norm_qGenocchiZetaCont_term_le {u x R c : ℝ} (hu : 1 < u) (hx : 0 ≤ x)
    (hc : 0 < c) {k : ℕ} {s : ℂ} (hs : ‖s‖ ≤ R) (hden : c ≤ ‖1 + (u : ℂ) ^ (-(s + k))‖) :
    ‖((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        ((u : ℂ) ^ (-(x : ℂ) * (s + k))) / (1 + (u : ℂ) ^ (-(s + k)))‖ ≤
      (c⁻¹ * u ^ (x * R)) * ((∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * (u ^ (-x)) ^ k) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hs_re : -R ≤ s.re := by
    have := Complex.re_le_norm (-s); rw [norm_neg, Complex.neg_re] at this; linarith
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, div_eq_mul_inv]
  have h1 := norm_ascPochhammer_div_factorial_le hs k
  have h2 : u ^ (-(x : ℂ) * (s + k)).re ≤ u ^ (x * R) * (u ^ (-x)) ^ k := by
    rw [neg_mul]; simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.natCast_re]
    rw [← Real.rpow_natCast (u ^ (-x)) k, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0,
      Real.rpow_le_rpow_left_iff hu]; nlinarith
  have h3 : ‖1 + (u : ℂ) ^ (-(s + k))‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc hden
  have hR0 : 0 ≤ R := (norm_nonneg s).trans hs
  have hprod0 : 0 ≤ ∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  calc ‖(ascPochhammer ℂ k).eval s / (k.factorial : ℂ)‖ * u ^ (-(x : ℂ) * (s + k)).re *
        ‖1 + (u : ℂ) ^ (-(s + k))‖⁻¹
      ≤ (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * (u ^ (x * R) * (u ^ (-x)) ^ k) * c⁻¹ := by
        gcongr
    _ = (c⁻¹ * u ^ (x * R)) * ((∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * (u ^ (-x)) ^ k) := by
        ring

/-- **Meromorphic analyticity in Regime A**: for $q > 1$, $\alpha \ge 1$, and $x > 0$,
`qGenocchiZetaCont q α β x` is holomorphic (`DifferentiableOn ℂ`) on `qGenocchiZetaDomain q α`. -/
theorem differentiableOn_qGenocchiZetaCont {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (qGenocchiZetaCont q α β x) (qGenocchiZetaDomain q α) := by
  have hu : 1 < q ^ α := one_lt_pow₀ hq (by omega); have hu0 : 0 < q ^ α := zero_lt_one.trans hu
  have hu1_ne : (q : ℂ) ^ α - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hu.ne'
  intro s₀ hs₀; refine DifferentiableAt.differentiableWithinAt ?_
  set R : ℝ := ‖s₀‖ + 1; set N : ℕ := ⌊R⌋₊ + 1
  have hN_gt : R < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one R
  obtain ⟨rfin, hrfin, cfin, hcfin, hfin_bd⟩ := exists_ball_den_lb_fin
    (fun k s ↦ 1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)))
    (fun k ↦ by simp_rw [cpow_ofReal_eq_exp hu0]; fun_prop) s₀ hs₀ N
  set r : ℝ := min 1 rfin; have hr_pos : 0 < r := lt_min zero_lt_one hrfin
  set V : Set ℂ := Metric.ball s₀ r
  have hV_ball : V ⊆ Metric.ball (0 : ℂ) R := fun s hs ↦ by
    have hs0 : ‖s - s₀‖ < 1 := (mem_ball_iff_norm.mp hs).trans_le (min_le_left _ _)
    rw [mem_ball_zero_iff]; linarith [norm_le_norm_sub_add s s₀]
  set c : ℝ := min cfin (1 - (q ^ α) ^ (-((N : ℝ) - R)))
  have hc_pos : 0 < c := lt_min hcfin
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr (sub_pos.mpr hN_gt))))
  have hden_lb : ∀ k : ℕ, ∀ s ∈ V, c ≤ ‖1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k))‖ := fun k s hs ↦ by
    rcases lt_or_ge k N with hk | hk
    · exact (min_le_left _ _).trans (hfin_bd k hk s (Metric.ball_subset_ball (min_le_right _ _) hs))
    · refine (min_le_right _ _).trans ?_
      have hs_norm : ‖s‖ < R := mem_ball_zero_iff.mp (hV_ball hs)
      have hs_re : -R ≤ s.re := by
        have hre := Complex.re_le_norm (-s); rw [norm_neg, Complex.neg_re] at hre
        linarith only [hre, hs_norm]
      have hnorm_le : ‖((q ^ α : ℝ) : ℂ) ^ (-(s + k))‖ ≤ (q ^ α) ^ (-((N : ℝ) - R)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Real.rpow_le_rpow_left_iff hu]
        simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re]
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [hs_re, hkN]
      have htri := norm_sub_norm_le (1 : ℂ) (-((q ^ α : ℝ) : ℂ) ^ (-(s + k)))
      simp only [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith only [htri, hnorm_le]
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ
      (fun s : ℂ ↦ ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * (s + k))) / (1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k)))) V :=
    fun k s hs ↦ by
      have hexp1 : DifferentiableAt ℂ (fun s : ℂ ↦ ((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * (s + k))) s := by
        simp_rw [cpow_ofReal_eq_exp hu0]; fun_prop
      have hexp2 : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + ((q ^ α : ℝ) : ℂ) ^ (-(s + k))) s := by
        simp_rw [cpow_ofReal_eq_exp hu0]; fun_prop
      exact ((((differentiableAt_ascPochhammer_eval k s).div_const _).mul hexp1).div hexp2
        (norm_pos_iff.mp (hc_pos.trans_le (hden_lb k s hs)))).differentiableWithinAt
  have hsum_u := (summable_pochhammer_bound_mul_rpow (by positivity : 0 ≤ R)
    (Real.rpow_nonneg hu0.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hu (neg_lt_zero.mpr hx))).mul_left (c⁻¹ * (q ^ α) ^ (x * R))
  have hsum_diff := Complex.differentiableOn_tsum_of_summable_norm hsum_u hterm_diff
    Metric.isOpen_ball fun k s hs ↦ norm_qGenocchiZetaCont_term_le hu hx.le hc_pos
      (mem_ball_zero_iff.mp (hV_ball hs)).le (hden_lb k s hs)
  have hpre : DifferentiableAt ℂ
      (fun s : ℂ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((q : ℂ) ^ α - 1) ^ s)) s₀ :=
    (differentiableAt_id.const_cpow (Or.inl hu1_ne)).const_mul _
  have hfull : DifferentiableAt ℂ (qGenocchiZetaCont q α β x) s₀ := hpre.fun_mul
    (hsum_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)))
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun s : ℂ ↦ (s - s₀)⁻¹ *
      (qGenocchiZetaCont q α β x s - qGenocchiZetaCont q α β x s₀)) (𝓝[≠] s₀) (𝓝 L) :=
    ⟨_, hfull.hasDerivAt.tendsto_slope.congr fun s ↦ by rw [slope_def_field, div_eq_inv_mul]⟩
  refine (hasDerivAt_iff_tendsto_slope.mpr (hL.congr fun s ↦ ?_)).differentiableAt
  rw [slope_def_field, div_eq_inv_mul]

/-- **Negative-integer interpolation for $q > 1$**: for all $q > 1$, $\alpha \ge 1$,
$x \in \mathbb{R}$, and all $n \in \mathbb{N}$,
$\xi^{(\alpha,\beta)}(-n, x \mid q) = g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1)$. -/
theorem qGenocchiZetaCont_neg_nat {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    (x : ℝ) (n : ℕ) :
    qGenocchiZetaCont q α β x (-n : ℂ) =
      (realModifiedQGenocchiPoly q α β (n + 1) x : ℂ) / (n + 1 : ℂ) := by
  have hu : 1 < q ^ α := one_lt_pow₀ hq (by omega); have hu0 : 0 < q ^ α := zero_lt_one.trans hu
  rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hu.ne' β n x, qGenocchiZetaCont_def]
  have htrunc : (∑' k : ℕ, ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
      (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * ((-n : ℂ) + k))) /
        (1 + ((q ^ α : ℝ) : ℂ) ^ (-((-n : ℂ) + k)))) =
      ∑ k ∈ Finset.range (n + 1), ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) : ℂ) ^ (-(x : ℂ) * ((-n : ℂ) + k))) /
          (1 + ((q ^ α : ℝ) : ℂ) ^ (-((-n : ℂ) + k))) := tsum_eq_sum fun k hk ↦ by
    rw [ascPochhammer_eval_neg_natCast_of_lt
      (Nat.lt_of_not_ge fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),
      zero_div, zero_mul, zero_div]
  have hpre : (((q : ℂ) ^ α - 1) ^ (-n : ℂ)) = (-1 : ℂ) ^ n / (1 - (q : ℂ) ^ α) ^ n := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, show (q : ℂ) ^ α - 1 = -(1 - (q : ℂ) ^ α) by ring,
      neg_eq_neg_one_mul, mul_pow, div_eq_mul_inv, mul_inv,
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self (R := ℂ) n)]
  have hn1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1u_pow : (1 - (q : ℂ) ^ α) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr (by exact_mod_cast hu.ne'.symm))
  have hqint_cast : ((QAnalogue.qInt (q ^ β) 2 : ℝ) : ℂ) = QAnalogue.qInt ((q : ℂ) ^ β) 2 := by
    simp [QAnalogue.qInt_succ']
  rw [htrunc, hpre]; push_cast; rw [hqint_cast]
  have hq_cast : ((q ^ α : ℝ) : ℂ) = (q : ℂ) ^ α := by push_cast; rfl
  set S : ℂ := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * (-1 : ℂ) ^ l *
    ((q ^ ((α : ℝ) * l * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * l))
  have hS_refl : (∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ l) *
      ((q ^ ((α : ℝ) * l * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * l))) = (-1 : ℂ) ^ n * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have hstep1 : QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((-1 : ℂ) ^ n / (1 - (q : ℂ) ^ α) ^ n) *
      ∑ k ∈ Finset.range (n + 1), ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
        (((q : ℂ) ^ α) ^ (-(x : ℂ) * ((-n : ℂ) + k))) /
          (1 + ((q : ℂ) ^ α) ^ (-((-n : ℂ) + k))) =
      QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((-1 : ℂ) ^ n / (1 - (q : ℂ) ^ α) ^ n) *
        ((-1 : ℂ) ^ n * S)) := by
    rw [mul_assoc (QAnalogue.qInt ((q : ℂ) ^ β) 2)]; congr 2
    rw [← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]; rw [← hS_refl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [ascPochhammer_eval_neg_natCast_div_factorial (n - l) n, Nat.choose_symm hln,
      neg_one_pow_sub_eq hln]
    have hexp_eq : -((-n : ℂ) + ((n - l : ℕ) : ℂ)) = (l : ℂ) := by
      have hsub : ((n - l : ℕ) : ℂ) = (n : ℂ) - (l : ℂ) := Nat.cast_sub hln
      rw [hsub]; ring
    have hneg_l : (-n : ℂ) + ((n - l : ℕ) : ℂ) = -(l : ℂ) := by linear_combination -hexp_eq
    have hden : ((q : ℂ) ^ α) ^ (-((-n : ℂ) + ((n - l : ℕ) : ℂ))) = (q : ℂ) ^ (α * l) := by
      rw [hexp_eq, Complex.cpow_natCast, ← pow_mul]
    have hnum : ((q : ℂ) ^ α) ^ (-(x : ℂ) * ((-n : ℂ) + ((n - l : ℕ) : ℂ))) =
        ((q ^ ((α : ℝ) * l * x) : ℝ) : ℂ) := by
      rw [← hq_cast, hneg_l, Complex.ofReal_cpow (zero_lt_one.trans hq).le, cpow_ofReal_eq_exp hu0,
        cpow_ofReal_eq_exp (zero_lt_one.trans hq)]; congr 1; push_cast [Real.log_pow]; ring
    rw [hden, hnum]; ring
  have hstep2 : QAnalogue.qInt ((q : ℂ) ^ β) 2 * (((-1 : ℂ) ^ n / (1 - (q : ℂ) ^ α) ^ n) *
      ((-1 : ℂ) ^ n * S)) =
      ((n + 1 : ℂ) * QAnalogue.qInt ((q : ℂ) ^ β) 2 / (1 - (q : ℂ) ^ α) ^ n * S) /
        (n + 1 : ℂ) := by
    have hneg2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hn1, h1u_pow]; rw [hneg2, mul_one]
  exact hstep1.trans hstep2

/-- **Simple-pole witness for $q > 1$**: at $q = 2$, $\alpha = \beta = x = 1$,
`qGenocchiZetaCont 2 1 1 1` has a simple pole at $s_0 = (\pi / \log 2) i$ with nonzero residue
$-3 / \log 2$. -/
theorem tendsto_qGenocchiZetaCont_pole_witness :
    let s₀ : ℂ := (Real.pi / Real.log 2) * Complex.I
    Tendsto (fun s : ℂ ↦ (s - s₀) * qGenocchiZetaCont 2 1 1 1 s)
      (𝓝[≠] s₀) (𝓝 (-3 / (Real.log 2 : ℂ))) ∧ (-3 / (Real.log 2 : ℂ)) ≠ 0 := by
  intro s₀; have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hlog_pos.ne')⟩
  set term : ℕ → ℂ → ℂ := fun k s ↦ ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
    ((2 : ℂ) ^ (-(1 : ℂ) * (s + k))) / (1 + (2 : ℂ) ^ (-(s + k)))
  have hq_eq : ∀ s : ℂ, qGenocchiZetaCont 2 1 1 1 s = 3 * ∑' k : ℕ, term k s := fun s ↦ by
    rw [qGenocchiZetaCont_def, qInt_two_eq_one_add_complex]; norm_num [Complex.one_cpow, term]
  set R : ℝ := ‖s₀‖ + 1; set c_tail : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c_tail :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hsum_bd := summable_pochhammer_bound_mul_rpow (by positivity : 0 ≤ R)
    (by norm_num : (0 : ℝ) ≤ 2 ^ (-1 : ℝ)) (by norm_num : (2 : ℝ) ^ (-1 : ℝ) < 1)
  set B : ℝ := (c_tail⁻¹ * (2 : ℝ) ^ R) * ∑' k : ℕ,
    (∏ j ∈ Finset.range (k + 1), (R + j) / (j + 1 : ℝ)) * ((2 : ℝ) ^ (-1 : ℝ)) ^ (k + 1)
  have hs0_re : s₀.re = 0 := by
    dsimp only [s₀]; rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
      ← Complex.ofReal_div, Complex.ofReal_im]; norm_num
  have htail_bd : ∀ s ∈ Metric.ball s₀ (1 / 2),
      Summable (fun k : ℕ ↦ term (k + 1) s) ∧ ‖∑' k : ℕ, term (k + 1) s‖ ≤ B := fun s hs ↦ by
    have hs_ball : ‖s‖ ≤ R := by linarith [mem_ball_iff_norm.mp hs, norm_le_norm_sub_add s s₀]
    have hs_re : -1 / 2 < s.re := by
      have h2 := Complex.abs_re_le_norm (s - s₀); rw [Complex.sub_re, hs0_re, sub_zero] at h2
      linarith [(abs_lt.mp (h2.trans_lt (mem_ball_iff_norm.mp hs))).1]
    have hterm_le : ∀ k : ℕ, ‖term (k + 1) s‖ ≤ (c_tail⁻¹ * (2 : ℝ) ^ R) *
        ((∏ j ∈ Finset.range (k + 1), (R + j) / (j + 1 : ℝ)) *
          ((2 : ℝ) ^ (-1 : ℝ)) ^ (k + 1)) := fun k ↦ by
        have hden_lb : c_tail ≤ ‖1 + ((2 : ℝ) : ℂ) ^ (-(s + (k + 1 : ℕ)))‖ := by
          have hnorm_k : ‖((2 : ℝ) : ℂ) ^ (-(s + (k + 1 : ℕ)))‖ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
              Real.rpow_le_rpow_left_iff one_lt_two]
            simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re]
            push_cast; linarith only [hs_re, Nat.cast_nonneg (α := ℝ) k]
          have htri := norm_sub_norm_le (1 : ℂ) (-((2 : ℝ) : ℂ) ^ (-(s + (k + 1 : ℕ))))
          simp only [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith only [htri, hnorm_k]
        simpa [term] using norm_qGenocchiZetaCont_term_le (x := 1) one_lt_two zero_le_one hc_pos
          hs_ball hden_lb
    have hsum_t_bd := ((summable_nat_add_iff 1).mpr hsum_bd).mul_left (c_tail⁻¹ * (2 : ℝ) ^ R)
    have hsum_t : Summable fun k : ℕ ↦ term (k + 1) s :=
      (hsum_t_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).of_norm
    exact ⟨hsum_t, (norm_tsum_le_tsum_norm hsum_t.norm).trans (by
      simpa only [B, ← tsum_mul_left] using Summable.tsum_le_tsum hterm_le hsum_t.norm hsum_t_bd)⟩
  have hsplit : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) * qGenocchiZetaCont 2 1 1 1 s =
      3 * ((2 : ℂ) ^ (-s) * ((s - s₀) / (1 + (2 : ℂ) ^ (-s)))) +
        (s - s₀) * (3 * ∑' k : ℕ, term (k + 1) s) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2)] with s hs _
    rw [hq_eq, ((summable_nat_add_iff 1).mp (htail_bd s hs).1).tsum_eq_zero_add]
    simp only [term, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, neg_one_mul, Nat.cast_zero, add_zero]; ring
  have hexp_s0 : (Real.log 2 : ℂ) * (-s₀) = -(Real.pi * Complex.I) := by
    have hl : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
    simp only [s₀]; field_simp [hl]
  have hs0_pow : (2 : ℂ) ^ (-s₀) = -1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, cpow_ofReal_eq_exp zero_lt_two, hexp_s0,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hderiv : HasDerivAt (fun s : ℂ ↦ 1 + (2 : ℂ) ^ (-s)) (Real.log 2 : ℂ) s₀ := by
    rw [show (fun s : ℂ ↦ 1 + (2 : ℂ) ^ (-s)) =
        fun s : ℂ ↦ 1 + Complex.exp (-(Real.log 2 : ℂ) * s) by
      ext s; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, cpow_ofReal_eq_exp zero_lt_two]; ring_nf]
    have hd := (((hasDerivAt_id s₀).const_mul (-(Real.log 2 : ℂ))).cexp).const_add (1 : ℂ)
    rw [id_eq, mul_one, show -(Real.log 2 : ℂ) * s₀ = -(Real.pi * Complex.I) by
        linear_combination hexp_s0, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      neg_one_mul, neg_neg] at hd; exact hd
  have hsl : Tendsto (fun s : ℂ ↦ (1 + (2 : ℂ) ^ (-s)) / (s - s₀)) (𝓝[≠] s₀)
      (𝓝 (Real.log 2 : ℂ)) :=
    hderiv.tendsto_slope.congr fun s ↦ by simp only [slope_def_field, hs0_pow]; ring
  have hinv : Tendsto (fun s : ℂ ↦ (s - s₀) / (1 + (2 : ℂ) ^ (-s))) (𝓝[≠] s₀)
      (𝓝 ((Real.log 2 : ℂ)⁻¹)) :=
    (hsl.inv₀ (Complex.ofReal_ne_zero.mpr hlog_pos.ne')).congr fun s ↦ by rw [inv_div]
  have hpow_cont : ContinuousAt (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) s₀ := by
    rw [show (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) = fun s : ℂ ↦ Complex.exp (-(Real.log 2 : ℂ) * s) by
      ext s; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, cpow_ofReal_eq_exp zero_lt_two]; ring_nf]
    fun_prop
  have hmain : Tendsto (fun s : ℂ ↦ 3 * ((2 : ℂ) ^ (-s) * ((s - s₀) / (1 + (2 : ℂ) ^ (-s)))))
      (𝓝[≠] s₀) (𝓝 (-3 / (Real.log 2 : ℂ))) := by
    have ht := (tendsto_const_nhds (x := (3 : ℂ))).mul
      ((hpow_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hinv)
    rw [hs0_pow] at ht; simpa [div_eq_mul_inv] using ht
  have htail_zero : Tendsto (fun s : ℂ ↦ (s - s₀) * (3 * ∑' k : ℕ, term (k + 1) s))
      (𝓝[≠] s₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (htail_bd s₀ (Metric.mem_ball_self (by norm_num))).2
    set δ : ℝ := min (1 / 2) (ε / (3 * B + 1))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    rw [eventually_nhdsWithin_iff]; filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs _
    have hbd := (htail_bd s (Metric.ball_subset_ball (min_le_left _ _) hs)).2
    have hlt := (mem_ball_iff_norm.mp hs).trans_le (min_le_right _ _)
    rw [dist_zero_right, norm_mul, norm_mul, Complex.norm_ofNat]
    calc ‖s - s₀‖ * (3 * ‖∑' k : ℕ, term (k + 1) s‖)
        ≤ ‖s - s₀‖ * (3 * B + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (3 * B + 1)) * (3 * B + 1) := mul_lt_mul_of_pos_right hlt (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hsum := hmain.add htail_zero; rw [add_zero] at hsum
  exact hsum.congr' (hsplit.mono fun _ h ↦ h.symm)

/-- **Refutation of entireness for $q > 1$**: no entire `F : ℂ → ℂ` agrees with
`3 * ∑' m, (-1)^m / ([m+1]_2 : ℂ)^s` on `{s : ℂ | 0 < s.re}`. -/
theorem not_exists_entire_extension_qGenocchiZeta :
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, 0 < s.re →
        F s = 3 * ∑' m : ℕ, (-1 : ℂ) ^ m / ((Real.qBracket 2 (m + 1) : ℝ) : ℂ) ^ s := by
  rintro ⟨F, hF_diff, hF_eq⟩; set s₀ : ℂ := (Real.pi / Real.log 2) * Complex.I
  obtain ⟨hpole, hres_ne⟩ := tendsto_qGenocchiZetaCont_pole_witness
  have hs0_re : s₀.re = 0 := by
    dsimp only [s₀]; rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
      ← Complex.ofReal_div, Complex.ofReal_im]; norm_num
  have hpath : Tendsto (fun t : ℝ ↦ s₀ + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] s₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht heq ↦
        (ne_of_gt ht) (Complex.ofReal_eq_zero.mp (add_eq_left.mp heq))⟩
    simpa using (show ContinuousAt (fun t : ℝ ↦ s₀ + (t : ℂ)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_zeta : Tendsto (fun t : ℝ ↦ (t : ℂ) * qGenocchiZetaCont 2 1 1 1 (s₀ + (t : ℂ)))
      (𝓝[>] 0) (𝓝 (-3 / (Real.log 2 : ℂ))) :=
    (hpole.comp hpath).congr fun t ↦ by dsimp only [Function.comp_def]; rw [add_sub_cancel_left]
  have hF_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * F (s₀ + (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * F (s₀ + (t : ℂ))) 0 :=
      Complex.continuous_ofReal.continuousAt.mul
        (hF_diff.continuous.continuousAt.comp (by fun_prop))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_eq : Tendsto (fun t : ℝ ↦ (t : ℂ) * F (s₀ + (t : ℂ)))
      (𝓝[>] 0) (𝓝 (-3 / (Real.log 2 : ℂ))) := by
    refine hlim_zeta.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hre : 0 < (s₀ + (t : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re, hs0_re, zero_add]; exact ht
    have hq_tsum := (hasSum_qGenocchiZetaCont_of_re_pos one_lt_two (le_refl 1) 1
      zero_lt_one hre).tsum_eq
    have heq_m : (fun m : ℕ ↦ QAnalogue.qInt (((2 : ℝ) : ℂ) ^ (1 : ℕ)) 2 * (-1 : ℂ) ^ m /
          ((Real.qBracket ((2 : ℝ) ^ (1 : ℕ)) (m + 1) : ℝ) : ℂ) ^ (s₀ + (t : ℂ))) =
        fun m : ℕ ↦ 3 * ((-1 : ℂ) ^ m /
          ((Real.qBracket 2 (m + 1) : ℝ) : ℂ) ^ (s₀ + (t : ℂ))) := by
      ext m; rw [pow_one, pow_one, qInt_two_eq_one_add_complex]; norm_num; ring
    dsimp only; rw [hF_eq _ hre, ← hq_tsum]; simp_rw [heq_m, tsum_mul_left]
  exact hres_ne (tendsto_nhds_unique hF_lim hlim_eq).symm

/-- Strengthened non-entireness theorem: no entire `F : ℂ → ℂ` agrees with the Dirichlet series
even on `{s : ℂ | 1 < s.re}`. -/
theorem not_exists_entire_extension_qGenocchiZeta_of_one_lt_re :
    ¬ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, 1 < s.re →
        F s = 3 * ∑' m : ℕ, (-1 : ℂ) ^ m / ((Real.qBracket 2 (m + 1) : ℝ) : ℂ) ^ s := by
  rintro ⟨F, hF_diff, hF_eq⟩
  refine not_exists_entire_extension_qGenocchiZeta ⟨F, hF_diff, fun s hs ↦ ?_⟩
  set H : Set ℂ := {z : ℂ | 0 < z.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hF_an : AnalyticOnNhd ℂ F H := hF_diff.differentiableOn.analyticOnNhd hH_open
  have hζ_an : AnalyticOnNhd ℂ (qGenocchiZetaCont 2 1 1 1) H :=
    ((differentiableOn_qGenocchiZetaCont one_lt_two (le_refl 1) 1 zero_lt_one).mono
      fun z hz ↦ mem_qGenocchiZetaDomain_of_re_pos one_lt_two (le_refl 1) hz).analyticOnNhd hH_open
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), F z = qGenocchiZetaCont 2 1 1 1 z := by
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))] with z hz
    rw [hF_eq z hz, ← (hasSum_qGenocchiZetaCont_of_re_pos one_lt_two (le_refl 1) 1 zero_lt_one
      (zero_lt_one.trans hz)).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [qInt_two_eq_one_add_complex]; norm_num; ring
  have hEqOn := hF_an.eqOn_of_preconnected_of_frequently_eq hζ_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [H]) hfreq
  rw [hEqOn hs, ← (hasSum_qGenocchiZetaCont_of_re_pos one_lt_two (le_refl 1) 1 zero_lt_one
    hs).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [qInt_two_eq_one_add_complex]; norm_num; ring

end RegimeA

/-! ### 2. Regime B ($0 < q < 1$, $\alpha \ge 1$, $x > 0$): Abel Regularization & Entire -/

section RegimeB

/-- Abel-regularized entire continuation $\xi^{(\alpha,\beta)}(s, x \mid q)$ in Regime B
($0 < q < 1$, $\alpha \ge 1$, $x > 0$). -/
noncomputable def qGenocchiZetaSub (q : ℝ) (α β : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s) *
    ∑' k : ℕ, ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
      (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k))

/-- Definitional unfolding of `qGenocchiZetaSub`. -/
theorem qGenocchiZetaSub_def (q : ℝ) (α β : ℕ) (x : ℝ) (s : ℂ) :
    qGenocchiZetaSub q α β x s = QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s) *
      ∑' k : ℕ, ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k)) := rfl

private lemma hasSum_damped_qGenocchiZetaSub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℂ) :
    HasSum (fun m : ℕ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m /
        ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s)
      (QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s) *
        ∑' k : ℕ, ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
          (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (r : ℂ) * (q : ℂ) ^ (α * k))) := by
  set u : ℝ := q ^ α
  have hu0 : 0 < u := pow_pos hq0 α; have hu1 : u < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  set a : ℕ → ℂ := fun k ↦ (((u ^ (k * x) : ℝ) : ℂ))
  set z : ℕ → ℂ := fun k ↦ -(r : ℂ) * (u : ℂ) ^ k
  have ha : ∀ k : ℕ, ‖a k‖ ≤ 1 * (u ^ x) ^ k := fun k ↦ by
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      ← Real.rpow_natCast (u ^ x) k, ← Real.rpow_mul hu0.le, mul_comm]
  have hz : ∀ k : ℕ, ‖z k‖ ≤ r := fun k ↦ by
    simp only [z, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      abs_of_pos hu0]
    exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hu0.le hu1.le)
  have hF_sum := summable_pochhammer_double (s := s) zero_le_one (Real.rpow_nonneg hu0.le _)
    (Real.rpow_lt_one hu0.le hu1 hx) hr0.le hr1 ha hz
  set F : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.2).eval s / (p.2.factorial : ℂ)) * a p.2 * (z p.2) ^ p.1
  have hF_sum' : Summable (Function.uncurry fun m k ↦ F (m, k)) := hF_sum
  have hcomm : (∑' m : ℕ, ∑' k : ℕ, F (m, k)) = ∑' k : ℕ, ∑' m : ℕ, F (m, k) :=
    hF_sum'.tsum_comm.symm
  have hgeom : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (m, k))
      (((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) * a k /
        (1 + (r : ℂ) * (q : ℂ) ^ (α * k))) := fun k ↦ by
    have hlt : ‖z k‖ < 1 := (hz k).trans_lt hr1
    have hpow_q : (u : ℂ) ^ k = (q : ℂ) ^ (α * k) := by simp only [u]; push_cast; rw [pow_mul]
    simpa [F, z, hpow_q, sub_neg_eq_add, neg_mul, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hlt).mul_left
        (((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) * a k)
  have hcol_sum : ∀ m : ℕ,
      QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s) * (∑' k : ℕ, F (m, k)) =
        QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m /
          ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := fun m ↦ by
    set w : ℝ := u ^ ((m : ℝ) + x)
    have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
    have hw1 : w < 1 := Real.rpow_lt_one hu0.le hu1 (by positivity)
    have hqb_cpow : 1 / ((Real.qBracket u (m + x) : ℝ) : ℂ) ^ s =
        ((1 - u : ℝ) : ℂ) ^ s * (1 / (1 - (w : ℂ)) ^ s) := by
      rw [one_div, ← Complex.cpow_neg, Real.qBracket_def, ite_eq_right hu1.ne, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg (sub_nonneg.mpr hw1.le) h1u.le, Complex.cpow_neg,
        Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, one_div, div_inv_eq_mul]; ring
    have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum
      (mem_eball_zero_ofReal_of_nonneg hw0.le hw1)
    simp only [zero_add] at hbin
    have hbin_m : ∑' k : ℕ, F (m, k) = (-r : ℂ) ^ m * (1 / (1 - (w : ℂ)) ^ s) := by
      rw [← (hbin.mul_left ((-r : ℂ) ^ m)).tsum_eq]; refine tsum_congr fun k ↦ ?_
      simp only [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
        smul_eq_mul]
      rw [← ascPochhammer_eval_div_factorial_eq_choose s k]
      have hwk : (w : ℂ) ^ k = a k * ((u : ℂ) ^ k) ^ m := by
        have hreal : w ^ k = u ^ ((k : ℝ) * x) * (u ^ k) ^ m := by
          simp only [w]; rw [← Real.rpow_natCast (u ^ ((m : ℝ) + x)) k, ← Real.rpow_mul hu0.le,
            ← Real.rpow_natCast (u ^ k) m, ← Real.rpow_natCast u k, ← Real.rpow_mul hu0.le,
            ← Real.rpow_add hu0]; congr 1; ring
        dsimp only [a]; exact_mod_cast hreal
      have hrm : (z k) ^ m = (-r : ℂ) ^ m * ((u : ℂ) ^ k) ^ m := by dsimp only [z]; rw [mul_pow]
      dsimp only [F]; rw [hwk, hrm]; ring
    have h1u_cast : ((1 - u : ℝ) : ℂ) = 1 - (q : ℂ) ^ α := by simp [u]
    rw [hbin_m, ← h1u_cast]
    calc QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - u : ℝ) : ℂ) ^ s *
          ((-r : ℂ) ^ m * (1 / (1 - (w : ℂ)) ^ s))
        = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m *
            (((1 - u : ℝ) : ℂ) ^ s * (1 / (1 - (w : ℂ)) ^ s)) := by ring
      _ = QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m /
            ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := by rw [← hqb_cpow, mul_one_div]
  have hhas := (hF_sum.prod.hasSum).mul_left
    (QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s))
  rw [hcomm, tsum_congr fun k ↦ (hgeom k).tsum_eq] at hhas
  exact hhas.congr_fun fun m ↦ by simpa only [mul_assoc] using (hcol_sum m).symm

/-- Summability of the Abel-damped series for `0 < q < 1`, `1 ≤ α`, `0 < x`, `0 < r < 1`. -/
theorem summable_abel_qGenocchiZetaSub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℂ) :
    Summable fun m : ℕ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s :=
  (hasSum_damped_qGenocchiZetaSub hq0 hq1 hα β hx hr0 hr1 s).summable

/-- **Abel regularization limit in Regime B**: for $0 < q < 1$, $\alpha \ge 1$, $x > 0$, EVERY
$s \in \mathbb{C}$. -/
theorem tendsto_abel_qGenocchiZetaSub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Tendsto (fun r : ℝ ↦ ∑' m : ℕ, QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-r : ℂ) ^ m /
        ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s)
      (𝓝[<] 1) (𝓝 (qGenocchiZetaSub q α β x s)) := by
  set u : ℝ := q ^ α
  have hu0 : 0 < u := pow_pos hq0 α; have hu1 : u < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hsum_bd := summable_pochhammer_bound_mul_rpow (norm_nonneg s)
    (Real.rpow_nonneg hu0.le _) (Real.rpow_lt_one hu0.le hu1 hx)
  set f : ℝ → ℕ → ℂ := fun r k ↦ ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
    (((u ^ (k * x) : ℝ) : ℂ)) / (1 + (r : ℂ) * (q : ℂ) ^ (α * k))
  set g : ℕ → ℂ := fun k ↦ ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
    (((u ^ (k * x) : ℝ) : ℂ)) / (1 + (q : ℂ) ^ (α * k))
  have hlim_k : ∀ k : ℕ, Tendsto (fun r : ℝ ↦ f r k) (𝓝[<] 1) (𝓝 (g k)) := fun k ↦ by
    have hden_ne : (1 + (q : ℂ) ^ (α * k)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ (α * k)).ne'
    have hc : ContinuousAt (fun r : ℝ ↦ f r k) 1 := by
      dsimp only [f]; fun_prop (disch := simpa using hden_ne)
    simpa only [f, g, Complex.ofReal_one, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ k : ℕ,
      ‖f r k‖ ≤ (∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * (u ^ x) ^ k := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr k
    have hden_lb : 1 ≤ ‖1 + (r : ℂ) * (q : ℂ) ^ (α * k)‖ := by
      have hpos : 1 ≤ 1 + r * q ^ (α * k) := by
        linarith [mul_nonneg hr.1.le (pow_nonneg hq0.le (α * k))]
      rw [show 1 + (r : ℂ) * (q : ℂ) ^ (α * k) = ((1 + r * q ^ (α * k) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hpos)]
      exact hpos
    have hux_eq : ‖((u ^ ((k : ℝ) * x) : ℝ) : ℂ)‖ = (u ^ x) ^ k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_natCast (u ^ x) k, ← Real.rpow_mul hu0.le, mul_comm]
    dsimp only [f]; rw [norm_div, norm_mul, hux_eq, div_eq_mul_inv]
    calc ‖(ascPochhammer ℂ k).eval s / (k.factorial : ℂ)‖ * (u ^ x) ^ k *
          ‖1 + (r : ℂ) * (q : ℂ) ^ (α * k)‖⁻¹
        ≤ (∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * (u ^ x) ^ k * 1 := by
          gcongr
          · exact norm_ascPochhammer_div_factorial_le le_rfl k
          · exact inv_le_one_of_one_le₀ hden_lb
      _ = (∏ j ∈ Finset.range k, (‖s‖ + j) / (j + 1 : ℝ)) * (u ^ x) ^ k := mul_one _
  have htsum_lim := (tendsto_tsum_of_dominated_convergence hsum_bd hlim_k hbound).const_mul
    (QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s))
  refine htsum_lim.congr' ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact ((hasSum_damped_qGenocchiZetaSub hq0 hq1 hα β hx hr.1 hr.2 s).tsum_eq).symm

/-- **Entireness in Regime B**: for $0 < q < 1$, $\alpha \ge 1$, and $x > 0$,
`qGenocchiZetaSub q α β x` is entire (`Differentiable ℂ`) on $\mathbb{C}$. -/
theorem differentiable_qGenocchiZetaSub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (qGenocchiZetaSub q α β x) := by
  have hu0 : 0 < q ^ α := pow_pos hq0 α; have hu1 : q ^ α < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1u_ne : 1 - (q : ℂ) ^ α ≠ 0 := by exact_mod_cast (sub_pos.mpr hu1).ne'
  intro s₀; set R : ℝ := ‖s₀‖ + 1
  have hsum_bd := summable_pochhammer_bound_mul_rpow (by positivity : 0 ≤ R)
    (Real.rpow_nonneg hu0.le _) (Real.rpow_lt_one hu0.le hu1 hx)
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ
      (fun s : ℂ ↦ ((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k))) (Metric.ball 0 R) :=
    fun k s _ ↦ ((((differentiableAt_ascPochhammer_eval k s).div_const _).mul_const
      _).div_const _).differentiableWithinAt
  have hnorm_le : ∀ k : ℕ, ∀ s ∈ Metric.ball (0 : ℂ) R,
      ‖((ascPochhammer ℂ k).eval s / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k))‖ ≤
        (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ((q ^ α) ^ x) ^ k := fun k s hs ↦ by
    have hden_lb : 1 ≤ ‖1 + (q : ℂ) ^ (α * k)‖ := by
      have hpos : 1 ≤ 1 + q ^ (α * k) := by linarith [pow_nonneg hq0.le (α * k)]
      rw [show 1 + (q : ℂ) ^ (α * k) = ((1 + q ^ (α * k) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hpos)]; exact hpos
    have hux_eq : ‖(((q ^ α : ℝ) ^ ((k : ℝ) * x) : ℝ) : ℂ)‖ = ((q ^ α) ^ x) ^ k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_natCast ((q ^ α) ^ x) k, ← Real.rpow_mul hu0.le, mul_comm]
    rw [norm_div, norm_mul, hux_eq, div_eq_mul_inv]
    calc ‖(ascPochhammer ℂ k).eval s / (k.factorial : ℂ)‖ * ((q ^ α) ^ x) ^ k *
          ‖1 + (q : ℂ) ^ (α * k)‖⁻¹
        ≤ (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ((q ^ α) ^ x) ^ k * 1 := by
          gcongr
          · exact norm_ascPochhammer_div_factorial_le (mem_ball_zero_iff.mp hs).le k
          · exact inv_le_one_of_one_le₀ hden_lb
      _ = (∏ j ∈ Finset.range k, (R + j) / (j + 1 : ℝ)) * ((q ^ α) ^ x) ^ k := mul_one _
  have hsum_at := (Complex.differentiableOn_tsum_of_summable_norm hsum_bd hterm_diff
    Metric.isOpen_ball hnorm_le).differentiableAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (by linarith)))
  have hpre : DifferentiableAt ℂ
      (fun s : ℂ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ s)) s₀ :=
    (differentiableAt_id.const_cpow (Or.inl h1u_ne)).const_mul _
  have hfull : DifferentiableAt ℂ (qGenocchiZetaSub q α β x) s₀ := hpre.fun_mul hsum_at
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun s : ℂ ↦ (s - s₀)⁻¹ *
      (qGenocchiZetaSub q α β x s - qGenocchiZetaSub q α β x s₀)) (𝓝[≠] s₀) (𝓝 L) :=
    ⟨_, hfull.hasDerivAt.tendsto_slope.congr fun s ↦ by rw [slope_def_field, div_eq_inv_mul]⟩
  refine (hasDerivAt_iff_tendsto_slope.mpr (hL.congr fun s ↦ ?_)).differentiableAt
  rw [slope_def_field, div_eq_inv_mul]

/-- **Negative-integer interpolation for $0 < q < 1$**: for all $0 < q < 1$, $\alpha \ge 1$,
$x \in \mathbb{R}$, and all $n \in \mathbb{N}$,
$\xi^{(\alpha,\beta)}(-n, x \mid q) = g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1)$. -/
theorem qGenocchiZetaSub_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) (x : ℝ) (n : ℕ) :
    qGenocchiZetaSub q α β x (-n : ℂ) =
      (realModifiedQGenocchiPoly q α β (n + 1) x : ℂ) / (n + 1 : ℂ) := by
  have hu1 : q ^ α < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hu1.ne β n x, qGenocchiZetaSub_def]
  have htrunc : (∑' k : ℕ, ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
      (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k))) =
      ∑ k ∈ Finset.range (n + 1), ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) ^ (k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k)) := tsum_eq_sum fun k hk ↦ by
    rw [ascPochhammer_eval_neg_natCast_of_lt
      (Nat.lt_of_not_ge fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))),
      zero_div, zero_mul, zero_div]
  have hn1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1u_pow : (1 - (q : ℂ) ^ α) ^ n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr (by exact_mod_cast hu1.ne'))
  have hqint_cast : ((QAnalogue.qInt (q ^ β) 2 : ℝ) : ℂ) = QAnalogue.qInt ((q : ℂ) ^ β) 2 := by
    simp [QAnalogue.qInt_succ']
  rw [htrunc]; push_cast; rw [hqint_cast, Complex.cpow_neg, Complex.cpow_natCast]
  set S : ℂ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
    ((q ^ ((α : ℝ) * k * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k))
  have hstep1 : QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), ((ascPochhammer ℂ k).eval (-n : ℂ) / (k.factorial : ℂ)) *
        (((q ^ α : ℝ) ^ ((k : ℝ) * x) : ℝ) : ℂ) / (1 + (q : ℂ) ^ (α * k)) =
      QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ n)⁻¹ * S := by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ascPochhammer_eval_neg_natCast_div_factorial k n]
    have hqk : (((q ^ α : ℝ) ^ ((k : ℝ) * x) : ℝ) : ℂ) = ((q ^ ((α : ℝ) * k * x) : ℝ) : ℂ) := by
      congr 1; rw [← Real.rpow_natCast q α, ← Real.rpow_mul hq0.le]; congr 1; ring
    rw [hqk]; ring
  have hstep2 : QAnalogue.qInt ((q : ℂ) ^ β) 2 * ((1 - (q : ℂ) ^ α) ^ n)⁻¹ * S =
      ((n + 1 : ℂ) * QAnalogue.qInt ((q : ℂ) ^ β) 2 / (1 - (q : ℂ) ^ α) ^ n * S) / (n + 1 : ℂ) := by
    field_simp [hn1, h1u_pow]
  exact hstep1.trans hstep2

end RegimeB


/-! ### 3. Divergence of the unregularized eq. (112) Dirichlet series -/

section ZetaSeriesDivergence

/-- **Divergence of the alternating $q$-Dirichlet series in Regime B ($0 < q < 1$)**: for
$0 < q < 1$, $\alpha \ge 1$, $\beta \in \mathbb{N}$, $x > 0$, and every $s \in \mathbb{C}$, the
series $[2]_{q^\beta} \sum_{m=0}^\infty (-1)^m / [m + x]_{q^\alpha}^s$ diverges because
$[m + x]_{q^\alpha} \to (1 - q^\alpha)^{-1} > 0$. -/
theorem not_summable_qGenocchiZetaSeries_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ¬ Summable fun m : ℕ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s := by
  intro hsum
  set u : ℝ := q ^ α
  have hu0 : 0 < u := pow_pos hq0 α
  have hu1 : u < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hnorm0 : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hpow_lim : Tendsto (fun m : ℕ ↦ u ^ ((m : ℝ) + x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ u ^ m * u ^ x) atTop (𝓝 (0 * u ^ x)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu1).mul_const _
    rw [zero_mul] at h1
    refine h1.congr fun m ↦ ?_
    rw [← Real.rpow_natCast u m, ← Real.rpow_add hu0]
  have hqb_lim : Tendsto (fun m : ℕ ↦ Real.qBracket u ((m : ℝ) + x)) atTop (𝓝 (1 - u)⁻¹) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 - u ^ ((m : ℝ) + x)) / (1 - u)) atTop
        (𝓝 ((1 - 0) / (1 - u))) :=
      (tendsto_const_nhds.sub hpow_lim).div_const (1 - u)
    rw [sub_zero, one_div] at hdiv
    refine hdiv.congr fun m ↦ ?_
    rw [Real.qBracket_def, ite_eq_right hu1.ne]
  have hden_lim : Tendsto (fun m : ℕ ↦ ‖((Real.qBracket u (m + x) : ℝ) : ℂ) ^ s‖)
      atTop (𝓝 ((1 - u)⁻¹ ^ s.re)) := by
    have hc : ContinuousAt (fun y : ℝ ↦ y ^ s.re) (1 - u)⁻¹ :=
      Real.continuousAt_rpow_const _ _ (Or.inl (inv_pos.mpr h1u_pos).ne')
    refine (hc.tendsto.comp hqb_lim).congr' ?_
    filter_upwards with m
    have hpos : 0 < Real.qBracket u ((m : ℝ) + x) := by
      rw [Real.qBracket_def, ite_eq_right hu1.ne]
      exact div_pos (sub_pos.mpr (Real.rpow_lt_one hu0.le hu1 (by positivity))) h1u_pos
    dsimp only [Function.comp_def]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hlim : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s‖)
      atTop (𝓝 (‖QAnalogue.qInt ((q : ℂ) ^ β) 2‖ / ((1 - u)⁻¹ ^ s.re))) := by
    have hq := (tendsto_const_nhds (x := ‖QAnalogue.qInt ((q : ℂ) ^ β) 2‖)).div hden_lim
      (Real.rpow_pos_of_pos (inv_pos.mpr h1u_pos) s.re).ne'
    refine hq.congr fun m ↦ ?_
    simp only [Pi.div_apply, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, u]
  have hpos : 0 < ‖QAnalogue.qInt ((q : ℂ) ^ β) 2‖ / ((1 - u)⁻¹ ^ s.re) := by
    have hqint : QAnalogue.qInt ((q : ℂ) ^ β) 2 ≠ 0 := by
      rw [qInt_two_eq_one_add_complex]
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ β).ne'
    exact div_pos (norm_pos_iff.mpr hqint) (Real.rpow_pos_of_pos (inv_pos.mpr h1u_pos) s.re)
  exact hpos.ne' (tendsto_nhds_unique hlim hnorm0)

/-- **Divergence of the alternating $q$-Dirichlet series at non-positive integers ($q > 1$)**:
for $q > 1$, $\alpha \ge 1$, $\beta \in \mathbb{N}$, $x > 0$, and every $n \in \mathbb{N}$,
substituting $s = -n$ directly into the Dirichlet series
$[2]_{q^\beta} \sum_{m=0}^\infty (-1)^m / [m + x]_{q^\alpha}^{-n}$ produces a divergent series
because $[m + x]_{q^\alpha}^n \ge [x]_{q^\alpha}^n > 0$. -/
theorem not_summable_qGenocchiZetaSeries_neg_nat {q : ℝ} (hq : 1 < q) {α : ℕ} (hα : 1 ≤ α)
    (β : ℕ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ¬ Summable fun m : ℕ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ (-n : ℂ) := by
  intro hsum
  set u : ℝ := q ^ α
  have hu : 1 < u := one_lt_pow₀ hq (by omega)
  have hqb_pos : 0 < Real.qBracket u x := qBracket_pos_of_one_lt hu hx
  have h2_pos : 0 < QAnalogue.qInt (q ^ β) 2 := by
    rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]
    have hq0 : 0 < q := zero_lt_one.trans hq
    positivity
  set c : ℝ := QAnalogue.qInt (q ^ β) 2 * (Real.qBracket u x) ^ n
  have hc_pos : 0 < c := mul_pos h2_pos (pow_pos hqb_pos n)
  have hbound : ∀ m : ℕ, c ≤ ‖QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ (-n : ℂ)‖ := fun m ↦ by
    have hmx_pos : 0 < Real.qBracket u ((m : ℝ) + x) := qBracket_pos_of_one_lt hu (by positivity)
    have hle_qb : Real.qBracket u x ≤ Real.qBracket u ((m : ℝ) + x) := by
      rw [Real.qBracket_add (zero_lt_one.trans hu)]
      have hpow1 : 1 ≤ u ^ (m : ℝ) := Real.one_le_rpow hu.le (Nat.cast_nonneg m)
      nlinarith [Real.qBracket_nonneg (zero_lt_one.trans hu) (Nat.cast_nonneg (α := ℝ) m)]
    have h2eq : ‖QAnalogue.qInt ((q : ℂ) ^ β) 2‖ = QAnalogue.qInt (q ^ β) 2 := by
      have heq : QAnalogue.qInt ((q : ℂ) ^ β) 2 = ((QAnalogue.qInt (q ^ β) 2 : ℝ) : ℂ) := by
        simp [QAnalogue.qInt_succ']
      rw [heq, Complex.norm_real, Real.norm_of_nonneg h2_pos.le]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, h2eq,
      Complex.cpow_neg, Complex.cpow_natCast, norm_inv, div_inv_eq_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hmx_pos.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqb_pos.le hle_qb n) h2_pos.le
  have hnorm0 : Tendsto (fun m : ℕ ↦ ‖QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ m /
      ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ (-n : ℂ)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm0 c hc_pos)
  have hlt : ‖QAnalogue.qInt ((q : ℂ) ^ β) 2 * (-1 : ℂ) ^ N /
      ((Real.qBracket (q ^ α) (N + x) : ℝ) : ℂ) ^ (-n : ℂ)‖ < c := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  exact (hbound N).not_gt hlt

end ZetaSeriesDivergence

end Papers.arxiv_1112_5902
