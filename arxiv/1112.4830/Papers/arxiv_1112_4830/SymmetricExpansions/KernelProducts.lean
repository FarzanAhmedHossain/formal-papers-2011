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

public import Papers.arxiv_1112_4830.SymmetricExpansions.Coefficients

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases

/-!
# Symmetric Expansions II: Bilinear $q$-Hermite Series and 2-, 3-, 4-Factor Products

Master bilinear continuous $q$-Hermite series linearization theorem on $[-1, 1]$ via the positive
Rogers--Szegő majorant at $x = 1$, general one-step multiplication against a Poisson kernel factor,
and closed-form expansions of two-, three-, and four-factor continuous $q$-Hermite generating-series
products in terms of $S_n^{(2)}$, $\sigma_n^{(3)}$, and $\sigma_n^{(4)}$ for `arXiv:1112.4830v3`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.contQHermite_one_right`,
  `Papers.arxiv_1112_4830.contQHermiteBilinearCoeff`,
  `Papers.arxiv_1112_4830.summable_bilinear_coeff_mul_rogersSzego_one`,
  `Papers.arxiv_1112_4830.hasSum_contQHermite_bilinear`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_bilinear`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_bilinear_real`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_step`.
* `Papers.arxiv_1112_4830.tsum_contQHermite_mul_two_complex`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_two_real`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_three_complex`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_three`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_four_complex`,
  `Papers.arxiv_1112_4830.tsum_contQHermite_mul_four`.

## Source correspondence

Corresponds to Section 2, Section 3.1, and Section 4 of `main.tex` (`arXiv:1112.4830v3`):

* Lemma 1, Eq. (2.7) (lines 535--566): `tsum_contQHermite_mul_two_complex`,
  `tsum_contQHermite_mul_two_real`.
* Lemma 2, Eq. (2.10) (lines 653--666 and 1099--1163): `tsum_contQHermite_mul_three_complex`,
  `tsum_contQHermite_mul_three`.
* Theorem 1, Eqs. (2.11)--(2.12) (lines 728--749 and 1165--1268):
  `tsum_contQHermite_mul_four_complex`, `tsum_contQHermite_mul_four`.
* Proposition 3 (lines 1299--1343): `contQHermiteBilinearCoeff`,
  `summable_bilinear_coeff_mul_rogersSzego_one`, `tsum_contQHermite_bilinear`,
  `tsum_contQHermite_mul_step`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

/-! ### Part 3: Master bilinear $q$-Hermite series engine and 2-, 3-, 4-factor expansions -/

section BilinearKernelEngine

/-- Right specialization $h_n(1 \mid q) = w_n(1 \mid q)$ in any commutative ring `R`. -/
theorem contQHermite_one_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    contQHermite q 1 n = rogersSzego q 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [contQHermite_one, rogersSzego_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp; norm_num
  | more n ih1 ih2 =>
    rw [contQHermite_succ_succ, ih1, ih2, ← symQPoly_two_one_right q 1 (n + 2),
      symQPoly_two_recurrence q 1 1 n, symQPoly_two_one_right, symQPoly_two_one_right]
    ring

/-- Shifted bilinear coefficient sequence
$C_r(c, d \mid q) = \sum_{s = 0}^r \binom{r}{s}_q \sum_{m = 0}^\infty \frac{1}{(q; q)_m}
c_{s + m} d_{r - s + m}$ over a normed field `𝕜`. -/
noncomputable def contQHermiteBilinearCoeff {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c d : ℕ → 𝕜)
    (r : ℕ) : 𝕜 :=
  ∑ s ∈ Finset.range (r + 1),
    QAnalogue.qBinom q r s *
      ∑' m : ℕ, 1 / TauCeti.qPochhammer q q m * c (s + m) * d (r - s + m)

/-- Explicit finite-and-series unfolding of `contQHermiteBilinearCoeff`. -/
theorem contQHermiteBilinearCoeff_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c d : ℕ → 𝕜)
    (r : ℕ) :
    contQHermiteBilinearCoeff q c d r =
      ∑ s ∈ Finset.range (r + 1),
        QAnalogue.qBinom q r s *
          ∑' m : ℕ, 1 / TauCeti.qPochhammer q q m * c (s + m) * d (r - s + m) :=
  rfl

private lemma ofReal_qPochhammer (q : ℝ) (k : ℕ) :
    ((TauCeti.qPochhammer q q k : ℝ) : ℂ) = TauCeti.qPochhammer (q : ℂ) (q : ℂ) k :=
  TauCeti.map_qPochhammer Complex.ofRealHom q q k

private lemma ofReal_contQHermite (q x : ℝ) (n : ℕ) :
    ((contQHermite q x n : ℝ) : ℂ) = contQHermite (q : ℂ) (x : ℂ) n :=
  map_contQHermite Complex.ofRealHom q x n

private lemma norm_qPochhammer_ofReal {q : ℝ} (hq : |q| < 1) (k : ℕ) :
    ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ = TauCeti.qPochhammer q q k := by
  rw [← ofReal_qPochhammer, Complex.norm_real,
    Real.norm_of_nonneg (qPochhammer_self_pos_of_abs_lt_one hq k).le]

private lemma norm_contQHermite_ofReal_le {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (n : ℕ) :
    ‖contQHermite (q : ℂ) (x : ℂ) n‖ ≤ rogersSzego q 1 n := by
  rw [← ofReal_contQHermite, Complex.norm_real, Real.norm_eq_abs]
  exact abs_contQHermite_le_rogersSzego_one hq hx n

private lemma sigma_range_ext {α : Type*} {f : α → ℕ}
    {u v : Σ a : α, Finset.range (f a)} (ha : u.1 = v.1) (hm : (u.2 : ℕ) = (v.2 : ℕ)) :
    u = v := by
  rcases u with ⟨a₁, m₁, _⟩
  rcases v with ⟨a₂, m₂, _⟩
  dsimp only at ha hm
  subst ha; subst hm; rfl

private def bilinearProdEquiv :
    (Σ jk : ℕ × ℕ, Finset.range (min jk.1 jk.2 + 1)) ≃ ℕ × (ℕ × ℕ) where
  toFun p := ⟨p.2.1, p.1.1 - p.2.1, p.1.2 - p.2.1⟩
  invFun x := ⟨⟨x.2.1 + x.1, x.2.2 + x.1⟩, ⟨x.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv := by
    rintro ⟨⟨j, k⟩, ⟨m, hm⟩⟩
    have hmin : m ≤ min j k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmj : m ≤ j := hmin.trans (Nat.min_le_left j k)
    have hmk : m ≤ k := hmin.trans (Nat.min_le_right j k)
    exact sigma_range_ext (Prod.ext (Nat.sub_add_cancel hmj) (Nat.sub_add_cancel hmk)) rfl
  right_inv := fun ⟨m, s, t⟩ ↦
    Prod.ext rfl (Prod.ext (Nat.add_sub_cancel s m) (Nat.add_sub_cancel t m))

private def bilinearCoeffEquiv :
    (Σ r : ℕ, Finset.range (r + 1)) × ℕ ≃ ℕ × (ℕ × ℕ) where
  toFun p := ⟨p.2, p.1.2.1, p.1.1 - p.1.2.1⟩
  invFun x := ⟨⟨x.2.1 + x.2.2, ⟨x.2.1, Finset.mem_range.mpr (by omega)⟩⟩, x.1⟩
  left_inv := by
    rintro ⟨⟨r, ⟨s, hs⟩⟩, m⟩
    have hsr : s ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    exact Prod.ext (sigma_range_ext (Nat.add_sub_of_le hsr) rfl) rfl
  right_inv := fun ⟨m, s, t⟩ ↦
    Prod.ext rfl (Prod.ext rfl (Nat.add_sub_cancel_left s t))

private noncomputable def bilinearGridReal (q : ℝ) (c d : ℕ → ℂ) (p : ℕ × (ℕ × ℕ)) : ℝ :=
  (‖c (p.2.1 + p.1)‖ * ‖d (p.2.2 + p.1)‖) /
    (TauCeti.qPochhammer q q p.1 *
      TauCeti.qPochhammer q q p.2.1 *
      TauCeti.qPochhammer q q p.2.2) *
    rogersSzego q 1 (p.2.1 + p.2.2)

private noncomputable def bilinearGridComplex (q x : ℝ) (c d : ℕ → ℂ) (p : ℕ × (ℕ × ℕ)) : ℂ :=
  (c (p.2.1 + p.1) * d (p.2.2 + p.1)) /
    (TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1 *
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2.1 *
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2.2) *
    (contQHermite q x (p.2.1 + p.2.2) : ℂ)

private lemma bilinearGridReal_nonneg {q : ℝ} (hq : |q| < 1) (c d : ℕ → ℂ) (p : ℕ × (ℕ × ℕ)) :
    0 ≤ bilinearGridReal q c d p :=
  mul_nonneg
    (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_pos
        (mul_pos (qPochhammer_self_pos_of_abs_lt_one hq p.1)
          (qPochhammer_self_pos_of_abs_lt_one hq p.2.1))
        (qPochhammer_self_pos_of_abs_lt_one hq p.2.2)).le)
    (rogersSzego_one_pos_of_abs_lt_one hq _).le

private lemma norm_bilinearGridComplex_le {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) (c d : ℕ → ℂ)
    (p : ℕ × (ℕ × ℕ)) :
    ‖bilinearGridComplex q x c d p‖ ≤ bilinearGridReal q c d p := by
  dsimp only [bilinearGridComplex, bilinearGridReal]
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_qPochhammer_ofReal hq,
    norm_qPochhammer_ofReal hq, norm_qPochhammer_ofReal hq]
  exact mul_le_mul_of_nonneg_left (norm_contQHermite_ofReal_le hq hx _)
    (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_pos
        (mul_pos (qPochhammer_self_pos_of_abs_lt_one hq p.1)
          (qPochhammer_self_pos_of_abs_lt_one hq p.2.1))
        (qPochhammer_self_pos_of_abs_lt_one hq p.2.2)).le)

private lemma bilinearProd_fiber_identity {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (u v h : ℕ → 𝕜) (j k : ℕ)
    (hmul : h j * h k =
      ∑ m ∈ Finset.range (min j k + 1),
        QAnalogue.qBinom q k m * QAnalogue.qBinom q j m * TauCeti.qPochhammer q q m *
          h (j + k - 2 * m)) :
    (∑ m ∈ Finset.range (min j k + 1),
        (u j * v k) /
          (TauCeti.qPochhammer q q m *
            TauCeti.qPochhammer q q (j - m) *
            TauCeti.qPochhammer q q (k - m)) *
          h (j - m + (k - m))) =
      (u j / TauCeti.qPochhammer q q j * h j) * (v k / TauCeti.qPochhammer q q k * h k) := by
  have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  calc
    (∑ m ∈ Finset.range (min j k + 1),
        (u j * v k) /
          (TauCeti.qPochhammer q q m *
            TauCeti.qPochhammer q q (j - m) *
            TauCeti.qPochhammer q q (k - m)) *
          h (j - m + (k - m)))
        = (u j * v k) / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q k) *
            ∑ m ∈ Finset.range (min j k + 1),
              QAnalogue.qBinom q k m * QAnalogue.qBinom q j m * TauCeti.qPochhammer q q m *
                h (j + k - 2 * m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmin : m ≤ min j k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
          have hmj : m ≤ j := hmin.trans (Nat.min_le_left j k)
          have hmk : m ≤ k := hmin.trans (Nat.min_le_right j k)
          have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
          have hqjm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (j - m)
          have hqkm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - m)
          rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmk,
            QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hmj,
            show j - m + (k - m) = j + k - 2 * m by omega]
          field_simp [hqj, hqk, hqm, hqjm, hqkm]
    _ = (u j * v k) / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q k) * (h j * h k) := by
          rw [← hmul]
    _ = (u j / TauCeti.qPochhammer q q j * h j) * (v k / TauCeti.qPochhammer q q k * h k) := by
          field_simp [hqj, hqk]

private lemma summable_bilinearGridReal {q : ℝ} (hq : |q| < 1) {c d : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ ‖d k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    Summable (bilinearGridReal q c d) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  refine bilinearProdEquiv.summable_iff.mp ?_
  refine (summable_sigma_of_nonneg fun p ↦ bilinearGridReal_nonneg hq c d _).mpr
    ⟨fun jk ↦ (hasSum_fintype _).summable, ?_⟩
  have hprod : Summable fun jk : ℕ × ℕ ↦
      (‖c jk.1‖ / TauCeti.qPochhammer q q jk.1 * rogersSzego q 1 jk.1) *
        (‖d jk.2‖ / TauCeti.qPochhammer q q jk.2 * rogersSzego q 1 jk.2) :=
    hc.mul_of_nonneg hd
      (fun j ↦ mul_nonneg
        (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)
        (rogersSzego_one_pos_of_abs_lt_one hq j).le)
      (fun k ↦ mul_nonneg
        (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq k).le)
        (rogersSzego_one_pos_of_abs_lt_one hq k).le)
  refine hprod.congr fun ⟨j, k⟩ ↦ ?_
  rw [tsum_fintype]
  change _ = ∑ b : Finset.range (min j k + 1), bilinearGridReal q c d ⟨b, j - b, k - b⟩
  rw [Finset.sum_coe_sort (Finset.range (min j k + 1)) (fun m ↦
    bilinearGridReal q c d ⟨m, j - m, k - m⟩)]
  have hexp :
      (∑ m ∈ Finset.range (min j k + 1), bilinearGridReal q c d ⟨m, j - m, k - m⟩) =
        ∑ m ∈ Finset.range (min j k + 1),
          (‖c j‖ * ‖d k‖) /
            (TauCeti.qPochhammer q q m *
              TauCeti.qPochhammer q q (j - m) *
              TauCeti.qPochhammer q q (k - m)) *
            rogersSzego q 1 (j - m + (k - m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmin : m ≤ min j k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmj : m ≤ j := hmin.trans (Nat.min_le_left j k)
    have hmk : m ≤ k := hmin.trans (Nat.min_le_right j k)
    dsimp only [bilinearGridReal]
    rw [Nat.sub_add_cancel hmj, Nat.sub_add_cancel hmk]
  have hlin : rogersSzego q 1 j * rogersSzego q 1 k =
      ∑ m ∈ Finset.range (min j k + 1),
        QAnalogue.qBinom q k m * QAnalogue.qBinom q j m * TauCeti.qPochhammer q q m *
          rogersSzego q 1 (j + k - 2 * m) := by
    simpa only [contQHermite_one_right] using contQHermite_mul q 1 j k
  exact (hexp.trans
    (bilinearProd_fiber_identity hqr (fun n ↦ ‖c n‖) (fun n ↦ ‖d n‖) (rogersSzego q 1) j k
      hlin)).symm

/-- Absolute summability of the inner shifted series
$\sum_{m = 0}^\infty \frac{1}{(q; q)_m} c_{s + m} d_{r - s + m}$ whenever $c$ and $d$ satisfy the
$w_n(1 \mid q)$ majorant condition. -/
theorem summable_norm_contQHermite_bilinear_shift {q : ℝ} (hq : |q| < 1) {c d : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ ‖d k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k)
    {r s : ℕ} (hsr : s ≤ r) :
    Summable fun m : ℕ ↦
      ‖1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ := by
  have hG' : Summable (bilinearGridReal q c d ∘ bilinearCoeffEquiv) :=
    bilinearCoeffEquiv.summable_iff.mpr (summable_bilinearGridReal hq hc hd)
  let rs : Σ n : ℕ, Finset.range (n + 1) := ⟨r, ⟨s, Finset.mem_range.mpr (by omega)⟩⟩
  have hrow : Summable fun m : ℕ ↦ bilinearGridReal q c d ⟨m, s, r - s⟩ :=
    ((summable_prod_of_nonneg fun _ ↦ bilinearGridReal_nonneg hq c d _).mp hG').1 rs
  refine (hrow.mul_left
    ((TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (r - s)) /
      rogersSzego q 1 r)).congr fun m ↦ ?_
  dsimp only [bilinearGridReal]
  rw [Nat.add_sub_of_le hsr, norm_mul, norm_mul, norm_div, norm_one, norm_qPochhammer_ofReal hq]
  field_simp [(rogersSzego_one_pos_of_abs_lt_one hq r).ne',
    (qPochhammer_self_pos_of_abs_lt_one hq s).ne',
    (qPochhammer_self_pos_of_abs_lt_one hq (r - s)).ne',
    (qPochhammer_self_pos_of_abs_lt_one hq m).ne']

/-- Preservation of the $w_r(1 \mid q)$ majorant summability condition under
`contQHermiteBilinearCoeff`: if $c$ and $d$ are $w_n(1 \mid q)$-summable, then so is
`contQHermiteBilinearCoeff (q : ℂ) c d`. -/
theorem summable_bilinear_coeff_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {c d : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ ‖d k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    Summable fun r : ℕ ↦
      ‖contQHermiteBilinearCoeff (q : ℂ) c d r‖ / TauCeti.qPochhammer q q r *
        rogersSzego q 1 r := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hG' : Summable (bilinearGridReal q c d ∘ bilinearCoeffEquiv) :=
    bilinearCoeffEquiv.summable_iff.mpr (summable_bilinearGridReal hq hc hd)
  have hprod := (summable_prod_of_nonneg fun _ ↦ bilinearGridReal_nonneg hq c d _).mp hG'
  have hmaj : Summable fun r : ℕ ↦
      ∑ s ∈ Finset.range (r + 1), ∑' m : ℕ, bilinearGridReal q c d ⟨m, s, r - s⟩ := by
    refine (hprod.2.sigma' fun r ↦ (hasSum_fintype _).summable).congr fun r ↦ ?_
    rw [tsum_fintype]
    change (∑ s : Finset.range (r + 1), ∑' m : ℕ, bilinearGridReal q c d ⟨m, s, r - s⟩) = _
    rw [Finset.sum_coe_sort (Finset.range (r + 1)) (fun s ↦
      ∑' m : ℕ, bilinearGridReal q c d ⟨m, s, r - s⟩)]
  refine Summable.of_nonneg_of_le
    (fun r ↦ mul_nonneg
      (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq r).le)
      (rogersSzego_one_pos_of_abs_lt_one hq r).le)
    (fun r ↦ ?_) hmaj
  rw [contQHermiteBilinearCoeff_def]
  have h1 :
      ‖∑ s ∈ Finset.range (r + 1),
          QAnalogue.qBinom (q : ℂ) r s *
            ∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ /
          TauCeti.qPochhammer q q r * rogersSzego q 1 r ≤
        (∑ s ∈ Finset.range (r + 1),
          ‖QAnalogue.qBinom (q : ℂ) r s *
            ∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖) /
          TauCeti.qPochhammer q q r * rogersSzego q 1 r :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_sum_le _ _) (qPochhammer_self_pos_of_abs_lt_one hq r).le)
      (rogersSzego_one_pos_of_abs_lt_one hq r).le
  refine h1.trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  have hqb_map : QAnalogue.qBinom (q : ℂ) r s = ((QAnalogue.qBinom q r s : ℝ) : ℂ) :=
    (QAnalogue.map_qBinom Complex.ofRealHom q r s).symm
  have hqb_nn : 0 ≤ QAnalogue.qBinom q r s := qBinom_nonneg_of_abs_lt_one hq r s
  have hshift_norm := summable_norm_contQHermite_bilinear_shift hq hc hd hsr
  have htsum_le :
      ‖∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ ≤
        ∑' m : ℕ, ‖1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ :=
    norm_tsum_le_tsum_norm hshift_norm
  rw [norm_mul, hqb_map, Complex.norm_real, Real.norm_of_nonneg hqb_nn]
  calc
    QAnalogue.qBinom q r s *
        ‖∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ /
        TauCeti.qPochhammer q q r * rogersSzego q 1 r
        ≤ QAnalogue.qBinom q r s *
            (∑' m : ℕ,
              ‖1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖) /
            TauCeti.qPochhammer q q r * rogersSzego q 1 r :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left htsum_le hqb_nn)
              (qPochhammer_self_pos_of_abs_lt_one hq r).le)
            (rogersSzego_one_pos_of_abs_lt_one hq r).le
    _ = (QAnalogue.qBinom q r s / TauCeti.qPochhammer q q r * rogersSzego q 1 r) *
          ∑' m : ℕ,
            ‖1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)‖ := by ring
    _ = ∑' m : ℕ, bilinearGridReal q c d ⟨m, s, r - s⟩ := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          dsimp only [bilinearGridReal]
          rw [Nat.add_sub_of_le hsr, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqr hsr,
            norm_mul, norm_mul, norm_div, norm_one, norm_qPochhammer_ofReal hq]
          field_simp [(qPochhammer_self_pos_of_abs_lt_one hq r).ne',
            (qPochhammer_self_pos_of_abs_lt_one hq s).ne',
            (qPochhammer_self_pos_of_abs_lt_one hq (r - s)).ne',
            (qPochhammer_self_pos_of_abs_lt_one hq m).ne']

private lemma summable_norm_contQHermite_series {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1)
    {c : ℕ → ℂ} (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j) :
    Summable fun j : ℕ ↦
      ‖c j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hc
  rw [norm_mul, norm_div, norm_qPochhammer_ofReal hq]
  exact mul_le_mul_of_nonneg_left (norm_contQHermite_ofReal_le hq hx j)
    (div_nonneg (norm_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)

/-- Master bilinear continuous $q$-Hermite series theorem (`HasSum` form) over $\mathbb{C}$ on
$x \in [-1, 1]$: when $|q| < 1$ and $c, d$ satisfy the $w_n(1 \mid q)$ majorant condition, the
series $\sum_{r = 0}^\infty \frac{C_r(c, d \mid q)}{(q; q)_r} h_r(x \mid q)$ converges to the
product of the $q$-Hermite series for $c$ and $d$. -/
theorem hasSum_contQHermite_bilinear {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c d : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ ‖d k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    HasSum
      (fun r : ℕ ↦
        contQHermiteBilinearCoeff (q : ℂ) c d r /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * (contQHermite q x r : ℂ))
      ((∑' j : ℕ, c j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) *
        (∑' k : ℕ, d k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ))) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hF_norm : Summable fun p ↦ ‖bilinearGridComplex q x c d p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_bilinearGridComplex_le hq hx c d) (summable_bilinearGridReal hq hc hd)
  have hF : Summable (bilinearGridComplex q x c d) := hF_norm.of_norm
  have hSideA :
      HasSum
        (fun jk : ℕ × ℕ ↦
          (c jk.1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) jk.1 * (contQHermite q x jk.1 : ℂ)) *
            (d jk.2 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) jk.2 * (contQHermite q x jk.2 : ℂ)))
        (∑' p, bilinearGridComplex q x c d p) := by
    have hsig := (bilinearProdEquiv.hasSum_iff.mpr hF.hasSum).sigma fun jk ↦ by
      change HasSum
        (fun m : Finset.range (min jk.1 jk.2 + 1) ↦
          bilinearGridComplex q x c d ⟨m, jk.1 - m, jk.2 - m⟩)
        (∑ m ∈ Finset.range (min jk.1 jk.2 + 1),
          bilinearGridComplex q x c d ⟨m, jk.1 - m, jk.2 - m⟩)
      rw [← Finset.sum_coe_sort (Finset.range (min jk.1 jk.2 + 1))]
      exact hasSum_fintype _
    refine hsig.congr_fun fun ⟨j, k⟩ ↦ ?_
    have hexp :
        (∑ m ∈ Finset.range (min j k + 1), bilinearGridComplex q x c d ⟨m, j - m, k - m⟩) =
          ∑ m ∈ Finset.range (min j k + 1),
            (c j * d k) /
              (TauCeti.qPochhammer (q : ℂ) (q : ℂ) m *
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) (j - m) *
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - m)) *
              contQHermite (q : ℂ) (x : ℂ) (j - m + (k - m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmin : m ≤ min j k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hmj : m ≤ j := hmin.trans (Nat.min_le_left j k)
      have hmk : m ≤ k := hmin.trans (Nat.min_le_right j k)
      dsimp only [bilinearGridComplex]
      rw [Nat.sub_add_cancel hmj, Nat.sub_add_cancel hmk]
    have hmul := contQHermite_mul (q : ℂ) (x : ℂ) j k
    exact (hexp.trans
      (bilinearProd_fiber_identity hqc c d (contQHermite (q : ℂ) (x : ℂ)) j k hmul)).symm
  have hprod_eq :
      ∑' p, bilinearGridComplex q x c d p =
        (∑' j : ℕ, c j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) *
          (∑' k : ℕ, d k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) := by
    rw [← hSideA.tsum_eq,
      tsum_mul_tsum_of_summable_norm (summable_norm_contQHermite_series hq hx hc)
        (summable_norm_contQHermite_series hq hx hd)]
  have hF'_norm : Summable fun p ↦ ‖(bilinearGridComplex q x c d ∘ bilinearCoeffEquiv) p‖ :=
    bilinearCoeffEquiv.summable_iff.mpr hF_norm
  have hrow_sum : ∀ rs : Σ r : ℕ, Finset.range (r + 1),
      HasSum (fun m : ℕ ↦ (bilinearGridComplex q x c d ∘ bilinearCoeffEquiv) (rs, m))
        (∑' m : ℕ, bilinearGridComplex q x c d ⟨m, rs.2.1, rs.1 - rs.2.1⟩) := fun rs ↦ by
    have hrow_norm : Summable fun m : ℕ ↦
        ‖(bilinearGridComplex q x c d ∘ bilinearCoeffEquiv) (rs, m)‖ :=
      ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hF'_norm).1 rs
    exact hrow_norm.of_norm.hasSum
  have hfiber := (bilinearCoeffEquiv.hasSum_iff.mpr hF.hasSum).prod_fiberwise hrow_sum
  have hSideB := hfiber.sigma fun r ↦ by
    change HasSum
      (fun s : Finset.range (r + 1) ↦
        ∑' m : ℕ, bilinearGridComplex q x c d ⟨m, s, r - s⟩)
      (∑ s ∈ Finset.range (r + 1), ∑' m : ℕ, bilinearGridComplex q x c d ⟨m, s, r - s⟩)
    rw [← Finset.sum_coe_sort (Finset.range (r + 1))]
    exact hasSum_fintype _
  rw [hprod_eq] at hSideB
  refine hSideB.congr_fun fun r ↦ ?_
  rw [contQHermiteBilinearCoeff_def, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  have hqr := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqc r
  have hqs := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqc s
  have hqrs := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqc (r - s)
  symm
  calc
    (∑' m : ℕ, bilinearGridComplex q x c d ⟨m, s, r - s⟩)
        = (QAnalogue.qBinom (q : ℂ) r s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) r *
            (contQHermite q x r : ℂ)) *
            ∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqc m
          dsimp only [bilinearGridComplex]
          rw [Nat.add_sub_of_le hsr, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqc hsr]
          field_simp [hqr, hqs, hqrs, hqm]
    _ = QAnalogue.qBinom (q : ℂ) r s *
          (∑' m : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m) * d (r - s + m)) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * (contQHermite q x r : ℂ) := by
          field_simp [hqr]

/-- Master bilinear continuous $q$-Hermite series theorem (`tsum` form) over $\mathbb{C}$ on
$x \in [-1, 1]$. -/
theorem tsum_contQHermite_bilinear {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c d : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ ‖d k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    (∑' j : ℕ, c j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) *
      (∑' k : ℕ, d k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) =
      ∑' r : ℕ,
        contQHermiteBilinearCoeff (q : ℂ) c d r /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * (contQHermite q x r : ℂ) :=
  (hasSum_contQHermite_bilinear hq hx hc hd).tsum_eq.symm

/-- Real specialization of the master bilinear continuous $q$-Hermite series theorem (`HasSum`
form) on $x \in [-1, 1]$. -/
theorem hasSum_contQHermite_bilinear_real {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c d : ℕ → ℝ}
    (hc : Summable fun j : ℕ ↦ |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ |d k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    HasSum
      (fun r : ℕ ↦
        contQHermiteBilinearCoeff q c d r / TauCeti.qPochhammer q q r * contQHermite q x r)
      ((∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
        (∑' k : ℕ, d k / TauCeti.qPochhammer q q k * contQHermite q x k)) := by
  let c' : ℕ → ℂ := fun j ↦ (c j : ℂ)
  let d' : ℕ → ℂ := fun k ↦ (d k : ℂ)
  let ofRealAdd : ℝ →+ ℂ := AddMonoidHom.mk' Complex.ofReal Complex.ofReal_add
  have hc' : Summable fun j : ℕ ↦ ‖c' j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j :=
    hc.congr fun j ↦ by simp [c', Complex.norm_real]
  have hd' : Summable fun k : ℕ ↦ ‖d' k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k :=
    hd.congr fun k ↦ by simp [d', Complex.norm_real]
  have hcoeff : ∀ r : ℕ,
      contQHermiteBilinearCoeff (q : ℂ) c' d' r = ((contQHermiteBilinearCoeff q c d r : ℝ) : ℂ) :=
    fun r ↦ by
      rw [contQHermiteBilinearCoeff_def, contQHermiteBilinearCoeff_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hqb_map : QAnalogue.qBinom (q : ℂ) r s = ((QAnalogue.qBinom q r s : ℝ) : ℂ) :=
        (QAnalogue.map_qBinom Complex.ofRealHom q r s).symm
      rw [Complex.ofReal_mul, ← hqb_map]
      congr 1
      have hsr_sum : Summable fun m : ℕ ↦
          1 / TauCeti.qPochhammer q q m * c (s + m) * d (r - s + m) := by
        refine ((summable_norm_contQHermite_bilinear_shift hq hc' hd' hsr).congr fun m ↦ ?_).of_abs
        dsimp only [c', d']
        rw [← ofReal_qPochhammer]
        have hcast :
            1 / ((TauCeti.qPochhammer q q m : ℝ) : ℂ) * (c (s + m) : ℂ) * (d (r - s + m) : ℂ) =
              ((1 / TauCeti.qPochhammer q q m * c (s + m) * d (r - s + m) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hc_has : HasSum
          (fun m : ℕ ↦ 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c' (s + m) * d' (r - s + m))
          ((∑' m : ℕ, 1 / TauCeti.qPochhammer q q m * c (s + m) * d (r - s + m) : ℝ) : ℂ) :=
        (hsr_sum.hasSum.map ofRealAdd Complex.continuous_ofReal).congr_fun fun m ↦ by
          change _ = Complex.ofReal _
          dsimp only [c', d']
          push_cast; rw [ofReal_qPochhammer]
      exact hc_has.tsum_eq
  have htsum_cast : ∀ {u : ℕ → ℝ},
      (Summable fun j : ℕ ↦ |u j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j) →
      (∑' j : ℕ, (u j : ℂ) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) =
        ((∑' j : ℕ, u j / TauCeti.qPochhammer q q j * contQHermite q x j : ℝ) : ℂ) :=
    fun {u} hu ↦ by
      have hu_sum : Summable fun j : ℕ ↦ u j / TauCeti.qPochhammer q q j * contQHermite q x j := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hu)
        rw [abs_mul, abs_div, abs_of_pos (qPochhammer_self_pos_of_abs_lt_one hq j)]
        exact mul_le_mul_of_nonneg_left (abs_contQHermite_le_rogersSzego_one hq hx j)
          (div_nonneg (abs_nonneg _) (qPochhammer_self_pos_of_abs_lt_one hq j).le)
      have hc_has : HasSum
          (fun j : ℕ ↦
            (u j : ℂ) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ))
          ((∑' j : ℕ, u j / TauCeti.qPochhammer q q j * contQHermite q x j : ℝ) : ℂ) :=
        (hu_sum.hasSum.map ofRealAdd Complex.continuous_ofReal).congr_fun fun j ↦ by
          change _ = Complex.ofReal _
          push_cast; rw [ofReal_qPochhammer, ofReal_contQHermite]
      exact hc_has.tsum_eq
  have hc_main := hasSum_contQHermite_bilinear hq hx hc' hd'
  rw [htsum_cast hc, htsum_cast hd, ← Complex.ofReal_mul] at hc_main
  have hre := hc_main.map (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
    Complex.continuous_re
  have hrhs_re :
      (AddMonoidHom.mk' Complex.re fun _ _ ↦ Complex.add_re _ _)
        (((∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
            (∑' k : ℕ, d k / TauCeti.qPochhammer q q k * contQHermite q x k) : ℝ) : ℂ) =
        (∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
          (∑' k : ℕ, d k / TauCeti.qPochhammer q q k * contQHermite q x k) :=
    Complex.ofReal_re _
  rw [hrhs_re] at hre
  refine hre.congr_fun fun r ↦ ?_
  symm
  change Complex.re (contQHermiteBilinearCoeff (q : ℂ) c' d' r /
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * contQHermite (q : ℂ) (x : ℂ) r) = _
  rw [hcoeff r, ← ofReal_qPochhammer, ← ofReal_contQHermite, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real specialization of the master bilinear continuous $q$-Hermite series theorem (`tsum` form)
on $x \in [-1, 1]$. -/
theorem tsum_contQHermite_bilinear_real {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c d : ℕ → ℝ}
    (hc : Summable fun j : ℕ ↦ |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    (hd : Summable fun k : ℕ ↦ |d k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k) :
    (∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
      (∑' k : ℕ, d k / TauCeti.qPochhammer q q k * contQHermite q x k) =
      ∑' r : ℕ,
        contQHermiteBilinearCoeff q c d r / TauCeti.qPochhammer q q r * contQHermite q x r :=
  (hasSum_contQHermite_bilinear_real hq hx hc hd).tsum_eq.symm

private lemma summable_pow_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {a : ℂ} (ha : ‖a‖ < 1) :
    Summable fun k : ℕ ↦ ‖a ^ k‖ / TauCeti.qPochhammer q q k * rogersSzego q 1 k := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha' : ‖(‖a‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg a)]
  exact (hasSum_rogersSzego_one hqr ha').summable.congr fun k ↦ by rw [norm_pow]

/-- General one-step multiplication of a $w_n(1 \mid q)$-majorized $q$-Hermite series by a single
Poisson-kernel series $\sum_{k = 0}^\infty \frac{a^k}{(q; q)_k} h_k(x \mid q)$ over $\mathbb{C}$. -/
theorem tsum_contQHermite_mul_step {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c : ℕ → ℂ}
    (hc : Summable fun j : ℕ ↦ ‖c j‖ / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    {a : ℂ} (ha : ‖a‖ < 1) :
    (∑' j : ℕ, c j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) *
      (∑' k : ℕ, a ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) =
      ∑' r : ℕ,
        (∑ s ∈ Finset.range (r + 1),
          QAnalogue.qBinom (q : ℂ) r s * a ^ (r - s) *
            ∑' m : ℕ, a ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * c (s + m)) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * (contQHermite q x r : ℂ) := by
  rw [tsum_contQHermite_bilinear hq hx hc (summable_pow_mul_rogersSzego_one hq ha)]
  refine tsum_congr fun r ↦ ?_
  congr 2
  rw [contQHermiteBilinearCoeff_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc (QAnalogue.qBinom (q : ℂ) r s) (a ^ (r - s))]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [pow_add a (r - s) m]; ring

/-- Real one-step multiplication of a $w_n(1 \mid q)$-majorized $q$-Hermite series by a single
Poisson-kernel series $\sum_{k = 0}^\infty \frac{a^k}{(q; q)_k} h_k(x \mid q)$ on $[-1, 1]$. -/
theorem tsum_contQHermite_mul_step_real {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {c : ℕ → ℝ}
    (hc : Summable fun j : ℕ ↦ |c j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j)
    {a : ℝ} (ha : |a| < 1) :
    (∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
      (∑' k : ℕ, a ^ k / TauCeti.qPochhammer q q k * contQHermite q x k) =
      ∑' r : ℕ,
        (∑ s ∈ Finset.range (r + 1),
          QAnalogue.qBinom q r s * a ^ (r - s) *
            ∑' m : ℕ, a ^ m / TauCeti.qPochhammer q q m * c (s + m)) /
          TauCeti.qPochhammer q q r * contQHermite q x r := by
  have hd : Summable fun k : ℕ ↦ |a ^ k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k := by
    have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
    exact (summable_pow_mul_rogersSzego_one hq hac).congr fun k ↦ by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [tsum_contQHermite_bilinear_real hq hx hc hd]
  refine tsum_congr fun r ↦ ?_
  congr 2
  rw [contQHermiteBilinearCoeff_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc (QAnalogue.qBinom q r s) (a ^ (r - s))]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [pow_add a (r - s) m]; ring

private lemma bilinearCoeff_pow_pow {q : ℝ} (hq : |q| < 1) {a b : ℂ} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (s : ℕ) :
    contQHermiteBilinearCoeff (q : ℂ) (a ^ ·) (b ^ ·) s =
      (1 / TauCeti.qPochhammerInf (a * b) (q : ℂ)) * symQPoly (q : ℂ) ![a, b] s := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hb
  rw [contQHermiteBilinearCoeff_def, symQPoly_two_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have htsum :
      (∑' k : ℕ, 1 / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * a ^ (m + k) * b ^ (s - m + k)) =
        (a ^ m * b ^ (s - m)) * (1 / TauCeti.qPochhammerInf (a * b) (q : ℂ)) := by
    rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hqc hab, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_add a m k, pow_add b (s - m) k, mul_pow]; ring
  rw [htsum]; ring

private lemma summable_norm_symQPoly_two_mul_rogersSzego_one {q : ℝ} (hq : |q| < 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Summable fun s : ℕ ↦
      ‖symQPoly (q : ℂ) ![a, b] s‖ / TauCeti.qPochhammer q q s * rogersSzego q 1 s := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hb
  have hinf_ne : TauCeti.qPochhammerInf (a * b) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hab
  have hbil := summable_bilinear_coeff_mul_rogersSzego_one hq
    (summable_pow_mul_rogersSzego_one hq ha) (summable_pow_mul_rogersSzego_one hq hb)
  refine (hbil.mul_left ‖TauCeti.qPochhammerInf (a * b) (q : ℂ)‖).congr fun s ↦ ?_
  rw [bilinearCoeff_pow_pow hq ha hb s, norm_mul, norm_div, norm_one]
  field_simp [norm_ne_zero_iff.mpr hinf_ne]

/-- Two-factor continuous $q$-Hermite generating-series product over $\mathbb{C}$ on
$x \in [-1, 1]$ (covering both real parameters and complex-conjugate pairs). -/
theorem tsum_contQHermite_mul_two_complex {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (∑' j : ℕ, a ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) *
      (∑' k : ℕ, b ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) =
      (1 / TauCeti.qPochhammerInf (a * b) (q : ℂ)) *
        ∑' s : ℕ,
          symQPoly (q : ℂ) ![a, b] s / TauCeti.qPochhammer (q : ℂ) (q : ℂ) s *
            (contQHermite q x s : ℂ) := by
  rw [tsum_contQHermite_bilinear hq hx (summable_pow_mul_rogersSzego_one hq ha)
    (summable_pow_mul_rogersSzego_one hq hb), ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [bilinearCoeff_pow_pow hq ha hb s]; ring

/-- Two-factor continuous $q$-Hermite generating-series product over $\mathbb{R}$ on
$x \in [-1, 1]$. -/
theorem tsum_contQHermite_mul_two_real {q x a b : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1)
    (ha : |a| < 1) (hb : |b| < 1) :
    (∑' j : ℕ, a ^ j / TauCeti.qPochhammer q q j * contQHermite q x j) *
      (∑' k : ℕ, b ^ k / TauCeti.qPochhammer q q k * contQHermite q x k) =
      (1 / TauCeti.qPochhammerInf (a * b) q) *
        ∑' s : ℕ, symQPoly q ![a, b] s / TauCeti.qPochhammer q q s * contQHermite q x s := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hab : ‖a * b‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans_lt hb
  have hc : Summable fun j : ℕ ↦ |a ^ j| / TauCeti.qPochhammer q q j * rogersSzego q 1 j := by
    have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
    exact (summable_pow_mul_rogersSzego_one hq hac).congr fun j ↦ by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]
  have hd : Summable fun k : ℕ ↦ |b ^ k| / TauCeti.qPochhammer q q k * rogersSzego q 1 k := by
    have hbc : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hb
    exact (summable_pow_mul_rogersSzego_one hq hbc).congr fun k ↦ by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [tsum_contQHermite_bilinear_real hq hx hc hd, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  have hcoeff : contQHermiteBilinearCoeff q (a ^ ·) (b ^ ·) s =
      (1 / TauCeti.qPochhammerInf (a * b) q) * symQPoly q ![a, b] s := by
    rw [contQHermiteBilinearCoeff_def, symQPoly_two_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have htsum :
        (∑' k : ℕ, 1 / TauCeti.qPochhammer q q k * a ^ (m + k) * b ^ (s - m + k)) =
          (a ^ m * b ^ (s - m)) * (1 / TauCeti.qPochhammerInf (a * b) q) := by
      rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hqr hab, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [pow_add a m k, pow_add b (s - m) k, mul_pow]; ring
    rw [htsum]; ring
  rw [hcoeff]; ring

private lemma symQPoly_two_carlitz_sum_eq_sigma3 {R : Type*} [CommRing R] (q a b c : R)
    (n : ℕ) :
    (∑ s ∈ Finset.range (n + 1),
      QAnalogue.qBinom q n s * c ^ (n - s) *
        ∑ r ∈ Finset.range (s + 1),
          QAnalogue.qBinom q s r * TauCeti.qPochhammer (b * c) q r * a ^ r * b ^ (s - r)) =
      sigma3 q a b c n := by
  have hinner : ∀ s : ℕ,
      (∑ r ∈ Finset.range (s + 1),
          QAnalogue.qBinom q s r * TauCeti.qPochhammer (b * c) q r * a ^ r * b ^ (s - r)) =
        ∑ j ∈ Finset.range (s + 1),
          QAnalogue.qBinom q s j * q ^ (j.choose 2) * (-(a * b * c)) ^ j *
            symQPoly q ![a, b] (s - j) := fun s ↦ by
    have hexp :
        (∑ r ∈ Finset.range (s + 1),
            QAnalogue.qBinom q s r * TauCeti.qPochhammer (b * c) q r * a ^ r * b ^ (s - r)) =
          ∑ r ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (r + 1),
            QAnalogue.qBinom q s r * QAnalogue.qBinom q r j * (-1 : R) ^ j * q ^ (j.choose 2) *
              (b * c) ^ j * a ^ r * b ^ (s - r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [QCalculus.qPochhammer_eq_sum_qBinom (b * c) q r, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, sum_range_triangular_swap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [symQPoly_two_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hjm : j + m ≤ s := by
      have := Finset.mem_range.mp hj; have := Finset.mem_range.mp hm; omega
    have hqb := qBinom_mul_qBinom q (Nat.le_add_right j m) hjm
    rw [Nat.add_sub_cancel_left] at hqb
    have hneg : (-(a * b * c)) ^ j = (-1 : R) ^ j * a ^ j * (b * c) ^ j := by
      rw [neg_eq_neg_one_mul, show a * b * c = a * (b * c) by ring, mul_pow, mul_pow]; ring
    calc
      QAnalogue.qBinom q s (j + m) * QAnalogue.qBinom q (j + m) j * (-1 : R) ^ j *
          q ^ (j.choose 2) * (b * c) ^ j * a ^ (j + m) * b ^ (s - (j + m))
          = (QAnalogue.qBinom q s (j + m) * QAnalogue.qBinom q (j + m) j) * q ^ (j.choose 2) *
              ((-1 : R) ^ j * a ^ j * (b * c) ^ j) * a ^ m * b ^ (s - j - m) := by
            rw [pow_add a j m, show s - (j + m) = s - j - m by omega]; ring
      _ = QAnalogue.qBinom q s j * q ^ (j.choose 2) * (-(a * b * c)) ^ j *
            (QAnalogue.qBinom q (s - j) m * a ^ m * b ^ (s - j - m)) := by
          rw [hqb, ← hneg]; ring
  have hout :
      (∑ s ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n s * c ^ (n - s) *
          ∑ r ∈ Finset.range (s + 1),
            QAnalogue.qBinom q s r * TauCeti.qPochhammer (b * c) q r * a ^ r * b ^ (s - r)) =
      ∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1),
        QAnalogue.qBinom q n s * QAnalogue.qBinom q s j * q ^ (j.choose 2) *
          (-(a * b * c)) ^ j * symQPoly q ![a, b] (s - j) * c ^ (n - s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hinner s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hout, sum_range_triangular_swap, sigma3_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinit : Fin.init ![a, b, c] = ![a, b] := by funext i; fin_cases i <;> rfl
  have hlast : (![a, b, c] : Fin 3 → R) (Fin.last 2) = c := rfl
  rw [symQPoly_succ_vars q ![a, b, c] (n - j), hinit, hlast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hjl : j + l ≤ n := by
    have := Finset.mem_range.mp hj; have := Finset.mem_range.mp hl; omega
  have hqb := qBinom_mul_qBinom q (Nat.le_add_right j l) hjl
  rw [Nat.add_sub_cancel_left] at hqb
  calc
    QAnalogue.qBinom q n (j + l) * QAnalogue.qBinom q (j + l) j * q ^ (j.choose 2) *
        (-(a * b * c)) ^ j * symQPoly q ![a, b] (j + l - j) * c ^ (n - (j + l))
        = (QAnalogue.qBinom q n (j + l) * QAnalogue.qBinom q (j + l) j) * q ^ (j.choose 2) *
            (-(a * b * c)) ^ j * symQPoly q ![a, b] l * c ^ (n - j - l) := by
          rw [Nat.add_sub_cancel_left, show n - (j + l) = n - j - l by omega]
    _ = QAnalogue.qBinom q n j * q ^ (j.choose 2) * (-(a * b * c)) ^ j *
          (QAnalogue.qBinom q (n - j) l * symQPoly q ![a, b] l * c ^ (n - j - l)) := by
        rw [hqb]; ring

/-- Three-factor continuous $q$-Hermite generating-series product over $\mathbb{C}$ on
$x \in [-1, 1]$ in terms of `sigma3`. -/
theorem tsum_contQHermite_mul_three_complex {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) {a b c : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    (∑' n : ℕ, a ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * (contQHermite q x n : ℂ)) *
      (∑' m : ℕ, b ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (contQHermite q x m : ℂ)) *
      (∑' k : ℕ, c ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) =
      (1 / (TauCeti.qPochhammerInf (a * b) (q : ℂ) * TauCeti.qPochhammerInf (a * c) (q : ℂ) *
          TauCeti.qPochhammerInf (b * c) (q : ℂ))) *
        ∑' n : ℕ,
          sigma3 (q : ℂ) a b c n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            (contQHermite q x n : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hac : ‖a * c‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hc
  have hbc : ‖b * c‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt hc
  rw [tsum_contQHermite_mul_two_complex hq hx ha hb, mul_assoc,
    tsum_contQHermite_mul_step hq hx (summable_norm_symQPoly_two_mul_rogersSzego_one hq ha hb) hc]
  have hstep :
      (∑' r : ℕ,
        (∑ s ∈ Finset.range (r + 1),
          QAnalogue.qBinom (q : ℂ) r s * c ^ (r - s) *
            ∑' m : ℕ,
              c ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * symQPoly (q : ℂ) ![a, b] (s + m)) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) r * (contQHermite q x r : ℂ)) =
      (1 / (TauCeti.qPochhammerInf (a * c) (q : ℂ) * TauCeti.qPochhammerInf (b * c) (q : ℂ))) *
        ∑' n : ℕ,
          sigma3 (q : ℂ) a b c n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            (contQHermite q x n : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hnum :
        (∑ s ∈ Finset.range (n + 1),
          QAnalogue.qBinom (q : ℂ) n s * c ^ (n - s) *
            ∑' m : ℕ,
              c ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * symQPoly (q : ℂ) ![a, b] (s + m)) =
        (1 / (TauCeti.qPochhammerInf (a * c) (q : ℂ) * TauCeti.qPochhammerInf (b * c) (q : ℂ))) *
          sigma3 (q : ℂ) a b c n := by
      rw [← symQPoly_two_carlitz_sum_eq_sigma3 (q : ℂ) a b c n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [tsum_symQPoly_two_shift hqc hac hbc s]
      ring
    rw [hnum]; ring
  rw [hstep, ← mul_assoc, div_mul_div_comm, one_mul, mul_assoc (TauCeti.qPochhammerInf (a * b) _),
    ← mul_assoc]

/-- Three-factor continuous $q$-Hermite generating-series product over $\mathbb{R}$ on
$x \in [-1, 1]$ in terms of `sigma3`. -/
theorem tsum_contQHermite_mul_three {q x a b c : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1)
    (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) :
    (∑' n : ℕ, a ^ n / TauCeti.qPochhammer q q n * contQHermite q x n) *
      (∑' m : ℕ, b ^ m / TauCeti.qPochhammer q q m * contQHermite q x m) *
      (∑' k : ℕ, c ^ k / TauCeti.qPochhammer q q k * contQHermite q x k) =
      (1 / (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (b * c) q)) *
        ∑' n : ℕ, sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hac : ‖a * c‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans_lt hc
  have hbc : ‖b * c‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.le).trans_lt hc
  have hsym_sum : Summable fun s : ℕ ↦
      |symQPoly q ![a, b] s| / TauCeti.qPochhammer q q s * rogersSzego q 1 s := by
    have hac' : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
    have hbc' : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hb
    refine (summable_norm_symQPoly_two_mul_rogersSzego_one hq hac' hbc').congr fun s ↦ ?_
    have hmap : ((symQPoly q ![a, b] s : ℝ) : ℂ) = symQPoly (q : ℂ) ![(a : ℂ), (b : ℂ)] s := by
      have hv : Complex.ofRealHom ∘ ![a, b] = ![(a : ℂ), (b : ℂ)] := by
        funext i; fin_cases i <;> rfl
      simpa [hv] using map_symQPoly Complex.ofRealHom q ![a, b] s
    rw [← hmap, Complex.norm_real, Real.norm_eq_abs]
  rw [tsum_contQHermite_mul_two_real hq hx ha hb, mul_assoc,
    tsum_contQHermite_mul_step_real hq hx hsym_sum hc]
  have hstep :
      (∑' r : ℕ,
        (∑ s ∈ Finset.range (r + 1),
          QAnalogue.qBinom q r s * c ^ (r - s) *
            ∑' m : ℕ, c ^ m / TauCeti.qPochhammer q q m * symQPoly q ![a, b] (s + m)) /
          TauCeti.qPochhammer q q r * contQHermite q x r) =
      (1 / (TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (b * c) q)) *
        ∑' n : ℕ, sigma3 q a b c n / TauCeti.qPochhammer q q n * contQHermite q x n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hnum :
        (∑ s ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n s * c ^ (n - s) *
            ∑' m : ℕ, c ^ m / TauCeti.qPochhammer q q m * symQPoly q ![a, b] (s + m)) =
        (1 / (TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (b * c) q)) *
          sigma3 q a b c n := by
      rw [← symQPoly_two_carlitz_sum_eq_sigma3 q a b c n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [tsum_symQPoly_two_shift hqr hac hbc s]
      ring
    rw [hnum]; ring
  rw [hstep, ← mul_assoc, div_mul_div_comm, one_mul, mul_assoc (TauCeti.qPochhammerInf (a * b) q),
    ← mul_assoc]

/-- Four-factor continuous $q$-Hermite generating-series product over $\mathbb{C}$ on
$x \in [-1, 1]$ in terms of `sigma4`. -/
theorem tsum_contQHermite_mul_four_complex {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1)
    {a b c d : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    (∑' n : ℕ, a ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * (contQHermite q x n : ℂ)) *
      (∑' m : ℕ, b ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (contQHermite q x m : ℂ)) *
      (∑' k : ℕ, c ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) *
      (∑' j : ℕ, d ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) =
      (TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * b) (q : ℂ) * TauCeti.qPochhammerInf (a * c) (q : ℂ) *
          TauCeti.qPochhammerInf (a * d) (q : ℂ) * TauCeti.qPochhammerInf (b * c) (q : ℂ) *
          TauCeti.qPochhammerInf (b * d) (q : ℂ) * TauCeti.qPochhammerInf (c * d) (q : ℂ))) *
        ∑' n : ℕ,
          sigma4 (q : ℂ) a b c d n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            (contQHermite q x n : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hac1 : ‖a * c * (1 : ℂ)‖ < 1 := by
    rw [mul_one, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hc
  have had1 : ‖a * d * (1 : ℂ)‖ < 1 := by
    rw [mul_one, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.le).trans_lt hd
  have hbc1 : ‖b * c * (1 : ℂ)‖ < 1 := by
    rw [mul_one, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt hc
  have hbd1 : ‖b * d * (1 : ℂ)‖ < 1 := by
    rw [mul_one, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt hd
  let S₁ := ∑' m : ℕ,
    symQPoly (q : ℂ) ![a, b] m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (contQHermite q x m : ℂ)
  let S₂ := ∑' k : ℕ,
    symQPoly (q : ℂ) ![c, d] k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)
  have hpair :
      (∑' n : ℕ, a ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * (contQHermite q x n : ℂ)) *
        (∑' m : ℕ, b ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * (contQHermite q x m : ℂ)) *
        (∑' k : ℕ, c ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (contQHermite q x k : ℂ)) *
        (∑' j : ℕ, d ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * (contQHermite q x j : ℂ)) =
        (1 / TauCeti.qPochhammerInf (a * b) (q : ℂ)) *
          (1 / TauCeti.qPochhammerInf (c * d) (q : ℂ)) * (S₁ * S₂) := by
    rw [mul_assoc (_ * _), tsum_contQHermite_mul_two_complex hq hx ha hb,
      tsum_contQHermite_mul_two_complex hq hx hc hd]
    dsimp only [S₁, S₂]; ring
  rw [hpair]
  have hbil : S₁ * S₂ =
      (TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) /
        (TauCeti.qPochhammerInf (a * c) (q : ℂ) * TauCeti.qPochhammerInf (a * d) (q : ℂ) *
          TauCeti.qPochhammerInf (b * c) (q : ℂ) * TauCeti.qPochhammerInf (b * d) (q : ℂ))) *
        ∑' n : ℕ,
          sigma4 (q : ℂ) a b c d n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            (contQHermite q x n : ℂ) := by
    dsimp only [S₁, S₂]
    rw [tsum_contQHermite_bilinear hq hx
      (summable_norm_symQPoly_two_mul_rogersSzego_one hq ha hb)
      (summable_norm_symQPoly_two_mul_rogersSzego_one hq hc hd), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hcoeff :
        contQHermiteBilinearCoeff (q : ℂ) (symQPoly (q : ℂ) ![a, b])
            (symQPoly (q : ℂ) ![c, d]) n =
          (TauCeti.qPochhammerInf (a * b * c * d) (q : ℂ) /
            (TauCeti.qPochhammerInf (a * c) (q : ℂ) * TauCeti.qPochhammerInf (a * d) (q : ℂ) *
              TauCeti.qPochhammerInf (b * c) (q : ℂ) * TauCeti.qPochhammerInf (b * d) (q : ℂ))) *
            sigma4 (q : ℂ) a b c d n := by
      rw [contQHermiteBilinearCoeff_def, ← double_carlitz_sum_eq_sigma4 (q : ℂ) a b c d n,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hshift := tsum_symQPoly_two_shift_mul hqc hac1 had1 hbc1 hbd1 k (n - k)
      simp only [one_pow, mul_one] at hshift
      rw [hshift]; ring
    rw [hcoeff]; ring
  rw [hbil, ← mul_assoc]
  congr 1
  rw [div_mul_div_comm, one_mul, div_mul_div_comm, one_mul]
  congr 1; ring

/-- Four-factor continuous $q$-Hermite generating-series product over $\mathbb{R}$ on
$x \in [-1, 1]$ in terms of `sigma4`. -/
theorem tsum_contQHermite_mul_four {q x a b c d : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1)
    (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) (hd : |d| < 1) :
    (∑' n : ℕ, a ^ n / TauCeti.qPochhammer q q n * contQHermite q x n) *
      (∑' m : ℕ, b ^ m / TauCeti.qPochhammer q q m * contQHermite q x m) *
      (∑' k : ℕ, c ^ k / TauCeti.qPochhammer q q k * contQHermite q x k) *
      (∑' j : ℕ, d ^ j / TauCeti.qPochhammer q q j * contQHermite q x j) =
      (TauCeti.qPochhammerInf (a * b * c * d) q /
        (TauCeti.qPochhammerInf (a * b) q * TauCeti.qPochhammerInf (a * c) q *
          TauCeti.qPochhammerInf (a * d) q * TauCeti.qPochhammerInf (b * c) q *
          TauCeti.qPochhammerInf (b * d) q * TauCeti.qPochhammerInf (c * d) q)) *
        ∑' n : ℕ, sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hac1 : ‖a * c * (1 : ℝ)‖ < 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans_lt hc
  have had1 : ‖a * d * (1 : ℝ)‖ < 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans_lt hd
  have hbc1 : ‖b * c * (1 : ℝ)‖ < 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.le).trans_lt hc
  have hbd1 : ‖b * d * (1 : ℝ)‖ < 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.le).trans_lt hd
  have hsym_ab : Summable fun s : ℕ ↦
      |symQPoly q ![a, b] s| / TauCeti.qPochhammer q q s * rogersSzego q 1 s := by
    have hac' : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
    have hbc' : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hb
    refine (summable_norm_symQPoly_two_mul_rogersSzego_one hq hac' hbc').congr fun s ↦ ?_
    have hmap : ((symQPoly q ![a, b] s : ℝ) : ℂ) = symQPoly (q : ℂ) ![(a : ℂ), (b : ℂ)] s := by
      have hv : Complex.ofRealHom ∘ ![a, b] = ![(a : ℂ), (b : ℂ)] := by
        funext i; fin_cases i <;> rfl
      simpa [hv] using map_symQPoly Complex.ofRealHom q ![a, b] s
    rw [← hmap, Complex.norm_real, Real.norm_eq_abs]
  have hsym_cd : Summable fun s : ℕ ↦
      |symQPoly q ![c, d] s| / TauCeti.qPochhammer q q s * rogersSzego q 1 s := by
    have hcc' : ‖(c : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hc
    have hdc' : ‖(d : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hd
    refine (summable_norm_symQPoly_two_mul_rogersSzego_one hq hcc' hdc').congr fun s ↦ ?_
    have hmap : ((symQPoly q ![c, d] s : ℝ) : ℂ) = symQPoly (q : ℂ) ![(c : ℂ), (d : ℂ)] s := by
      have hv : Complex.ofRealHom ∘ ![c, d] = ![(c : ℂ), (d : ℂ)] := by
        funext i; fin_cases i <;> rfl
      simpa [hv] using map_symQPoly Complex.ofRealHom q ![c, d] s
    rw [← hmap, Complex.norm_real, Real.norm_eq_abs]
  let S₁ := ∑' m : ℕ, symQPoly q ![a, b] m / TauCeti.qPochhammer q q m * contQHermite q x m
  let S₂ := ∑' k : ℕ, symQPoly q ![c, d] k / TauCeti.qPochhammer q q k * contQHermite q x k
  have hpair :
      (∑' n : ℕ, a ^ n / TauCeti.qPochhammer q q n * contQHermite q x n) *
        (∑' m : ℕ, b ^ m / TauCeti.qPochhammer q q m * contQHermite q x m) *
        (∑' k : ℕ, c ^ k / TauCeti.qPochhammer q q k * contQHermite q x k) *
        (∑' j : ℕ, d ^ j / TauCeti.qPochhammer q q j * contQHermite q x j) =
        (1 / TauCeti.qPochhammerInf (a * b) q) *
          (1 / TauCeti.qPochhammerInf (c * d) q) * (S₁ * S₂) := by
    rw [mul_assoc (_ * _), tsum_contQHermite_mul_two_real hq hx ha hb,
      tsum_contQHermite_mul_two_real hq hx hc hd]
    dsimp only [S₁, S₂]; ring
  rw [hpair]
  have hbil : S₁ * S₂ =
      (TauCeti.qPochhammerInf (a * b * c * d) q /
        (TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * d) q *
          TauCeti.qPochhammerInf (b * c) q * TauCeti.qPochhammerInf (b * d) q)) *
        ∑' n : ℕ, sigma4 q a b c d n / TauCeti.qPochhammer q q n * contQHermite q x n := by
    dsimp only [S₁, S₂]
    rw [tsum_contQHermite_bilinear_real hq hx hsym_ab hsym_cd, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hcoeff :
        contQHermiteBilinearCoeff q (symQPoly q ![a, b]) (symQPoly q ![c, d]) n =
          (TauCeti.qPochhammerInf (a * b * c * d) q /
            (TauCeti.qPochhammerInf (a * c) q * TauCeti.qPochhammerInf (a * d) q *
              TauCeti.qPochhammerInf (b * c) q * TauCeti.qPochhammerInf (b * d) q)) *
            sigma4 q a b c d n := by
      rw [contQHermiteBilinearCoeff_def, ← double_carlitz_sum_eq_sigma4 q a b c d n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hshift := tsum_symQPoly_two_shift_mul hqr hac1 had1 hbc1 hbd1 k (n - k)
      simp only [one_pow, mul_one] at hshift
      rw [hshift]; ring
    rw [hcoeff]; ring
  rw [hbil, ← mul_assoc]
  congr 1
  rw [div_mul_div_comm, one_mul, div_mul_div_comm, one_mul]
  congr 1; ring

end BilinearKernelEngine

end Papers.arxiv_1112_4830
