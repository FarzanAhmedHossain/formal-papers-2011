module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenping Ma, "New Quadriphase Sequences
   families with Larger Linear Span and Size", arXiv:1101.3398 (v1),
   https://arxiv.org/abs/1101.3398v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1101_3398.Theorem5Setup

/-!
# Linear Span of Family `𝒲` (Theorem 5)

This module proves Theorem 5 of Wenping Ma (`arXiv:1101.3398v1`, Section 4) for Family `𝒲`
of period `2 * (2 ^ n - 1)` (`n = e * (2 * l)`, `2 ≤ e`, `1 ≤ l`):

- `familyWUSeq_linearSpan`: **Theorem 5 `(1)`**,
  `LS(u_i) = n * (n + e) / (2 * e)`.
- `familyWVSeq_linearSpan`: **Theorem 5 `(2)`**,
  `LS(v_i) = n * (n + e) / (2 * e) + 2`.

## Main declarations

- `Papers.arxiv_1101_3398.familyWUSeq_linearSpan`.
- `Papers.arxiv_1101_3398.familyWVSeq_linearSpan`.

## Source correspondence

- `main.tex` (`arXiv:1101.3398v1`):
  - Section 4, Theorem 5 `(1)` and `(2)`: `familyWUSeq_linearSpan`, `familyWVSeq_linearSpan`.

## Formalization notes

None (see `README.md` `## Formalization Notes` and `Errata.lean` for the Theorem 2, 3, and 4
statement notes).
-/

namespace Papers.arxiv_1101_3398

open TruncatedWittVector

public section

section Helpers

private lemma t5_zmod4_nontrivial : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)

private lemma t5_modTwo_c_ne {n : ℕ} (η : GF2 n) :
    modTwo n (1 + 2 * teichmullerTwo η) ≠ 0 := by
  have h2 : modTwo n 2 = 0 := (map_ofNat (modTwo n) 2).trans CharTwo.two_eq_zero
  rw [map_add, map_one, map_mul, h2, zero_mul, add_zero]
  exact one_ne_zero

private lemma t5_lam_pow_ej {e n : ℕ} {lam : GF2 n} (hlam : lam ^ (2 ^ e) = lam) (s : ℕ) :
    lam ^ (2 ^ (e * s)) = lam := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hlam]

private noncomputable def t5XiBar (n : ℕ) : GF2 n :=
  modTwo n (-(teichmullerGen n ^ (2 ^ (n - 1))))

private lemma t5XiBar_eq_pow {n : ℕ} :
    t5XiBar n = (modTwo n (teichmullerGen n)) ^ (2 ^ (n - 1)) := by
  dsimp only [t5XiBar]
  rw [map_neg, map_pow, CharTwo.neg_eq]

private lemma t5XiBar_sq {n : ℕ} (hn : 1 ≤ n) :
    t5XiBar n ^ 2 = modTwo n (teichmullerGen n) := by
  rw [t5XiBar_eq_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn,
    gf2_pow_two_pow (by omega : n ≠ 0)]

private lemma t5XiBar_pow_double {n : ℕ} (hn : 1 ≤ n) :
    t5XiBar n ^ (2 * (2 ^ n - 1)) = 1 := by
  rw [pow_mul, t5XiBar_sq hn, modTwo_teichmullerGen_pow_period_t5 hn]

private noncomputable def t5UQuad (e l : ℕ) (lam : GF2 (e * (2 * l))) :
    ZMod (2 * (2 ^ (e * (2 * l)) - 1)) → ZMod 2 := fun t ↦
  (∑ j ∈ Finset.Ico 1 l,
    gfAbsTraceZ2 (e * (2 * l))
      (lam ^ (1 + 2 ^ (e * j)) * (t5XiBar (e * (2 * l)) ^ (2 ^ (e * j) + 1)) ^ t.val)) +
    gfPartialTraceZ2 (e * l) (e * (2 * l))
      (lam ^ 2 * (t5XiBar (e * (2 * l)) ^ (2 ^ (e * l) + 1)) ^ t.val)

private def t5DegJ (e l j : ℕ) : ℕ :=
  if j = l then e * l else e * (2 * l)

private noncomputable def t5GammaEven (e l j : ℕ) : GF2 (e * (2 * l)) :=
  (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ (1 + 2 ^ (e * j))

private noncomputable def t5GammaOdd (e l j : ℕ) : GF2 (e * (2 * l)) :=
  t5XiBar (e * (2 * l)) ^ (2 ^ (e * j) + 1)

private noncomputable def t5CoeffJ (e l : ℕ) (lam : GF2 (e * (2 * l))) (j : ℕ) :
    GF2 (e * (2 * l)) :=
  if j = l then lam ^ 2 else lam ^ (1 + 2 ^ (e * j))

private noncomputable def t5PolyM (e l : ℕ) : Polynomial (ZMod 2) :=
  ∏ j ∈ Finset.Icc 1 l, minpoly (ZMod 2) (t5GammaEven e l j)

private lemma t5GammaOdd_eq_pow {e l : ℕ} (j : ℕ) :
    t5GammaOdd e l j = (t5GammaEven e l j) ^ (2 ^ (e * (2 * l) - 1)) := by
  dsimp only [t5GammaOdd, t5GammaEven]
  rw [t5XiBar_eq_pow, ← pow_mul, mul_comm (2 ^ (e * (2 * l) - 1)) _, pow_mul,
    add_comm (2 ^ (e * j)) 1]

private lemma t5_minpoly_gammaOdd {e l : ℕ} (he : 1 ≤ e) (hl : 1 ≤ l) (j : ℕ) :
    minpoly (ZMod 2) (t5GammaOdd e l j) = minpoly (ZMod 2) (t5GammaEven e l j) := by
  rw [t5GammaOdd_eq_pow j]
  exact minpoly_pow_two_pow_sub_one_eq (by nlinarith) _

private lemma t5_natDegree_gammaEven {e l j : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    (hj : j ∈ Finset.Icc 1 l) :
    (minpoly (ZMod 2) (t5GammaEven e l j)).natDegree = t5DegJ e l j := by
  rw [Finset.mem_Icc] at hj
  dsimp only [t5GammaEven, t5DegJ]
  split_ifs with hjl
  · subst hjl
    have htmp := natDegree_minpoly_pow_one_add_two_pow_half (by nlinarith : 1 ≤ e * j)
    have hn_eq : 2 * (e * j) = e * (2 * j) := by ring
    rwa [hn_eq] at htmp
  · exact natDegree_minpoly_pow_one_add_two_pow_lt_half (by nlinarith [hj.1])
      (by nlinarith [lt_of_le_of_ne hj.2 hjl])

private lemma t5_gammaEven_distinct {e l i j : ℕ} (he : 2 ≤ e)
    (hi : i ∈ Finset.Icc 1 l) (hj : j ∈ Finset.Icc 1 l) (hij : i ≠ j) :
    minpoly (ZMod 2) (t5GammaEven e l i) ≠ minpoly (ZMod 2) (t5GammaEven e l j) := by
  rw [Finset.mem_Icc] at hi hj
  dsimp only [t5GammaEven]
  refine minpoly_pow_one_add_two_pow_ne (by nlinarith [hi.1]) (by nlinarith [hj.1])
    (by nlinarith [hi.2]) (by nlinarith [hj.2]) fun heq ↦ ?_
  exact hij (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) heq)

private lemma t5PolyM_monic (e l : ℕ) : (t5PolyM e l).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _j _ ↦ minpoly.monic (Algebra.IsIntegral.isIntegral _)

private lemma t5PolyM_natDegree {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l) :
    (t5PolyM e l).natDegree = (l - 1) * (e * (2 * l)) + e * l := by
  dsimp only [t5PolyM]
  have hl_mem : l ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨hl, le_rfl⟩
  rw [← Finset.mul_prod_erase (Finset.Icc 1 l) _ hl_mem, Polynomial.natDegree_mul
    (minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero
    (Polynomial.monic_prod_of_monic _ _ fun j _ ↦
      minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero,
    t5_natDegree_gammaEven he hl hl_mem]
  dsimp only [t5DegJ]
  simp only [↓reduceIte]
  have herase : (Finset.Icc 1 l).erase l = Finset.Ico 1 l := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [herase, Polynomial.natDegree_prod _ _ fun j _ ↦
    (minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero]
  have hcongr : ∀ j ∈ Finset.Ico 1 l,
      (minpoly (ZMod 2) (t5GammaEven e l j)).natDegree = e * (2 * l) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 := t5_natDegree_gammaEven he hl (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩)
    dsimp only [t5DegJ] at h1
    rwa [ite_eq_right_iff.mpr (by omega)] at h1
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  ring

private lemma t5_formula_eq {e l : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l) :
    e * (2 * l) + (t5PolyM e l).natDegree = (e * (2 * l)) * ((e * (2 * l)) + e) / (2 * e) := by
  rw [t5PolyM_natDegree he hl]
  have hnum : (e * (2 * l)) * ((e * (2 * l)) + e) =
      (2 * e) * (e * (2 * l) + ((l - 1) * (e * (2 * l)) + e * l)) := by
    zify [hl]; ring
  rw [hnum, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * e)]

private lemma t5UQuad_eq_sum {e l : ℕ} (hl : 1 ≤ l) (lam : GF2 (e * (2 * l)))
    (t : ZMod (2 * (2 ^ (e * (2 * l)) - 1))) :
    t5UQuad e l lam t =
      ∑ j ∈ Finset.Icc 1 l,
        gfPartialTraceZ2 (t5DegJ e l j) (e * (2 * l))
          (t5CoeffJ e l lam j * (t5GammaOdd e l j) ^ t.val) := by
  have hl_mem : l ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨hl, le_rfl⟩
  have herase : (Finset.Icc 1 l).erase l = Finset.Ico 1 l := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← Finset.add_sum_erase (Finset.Icc 1 l) _ hl_mem, herase, add_comm]
  dsimp only [t5UQuad]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    dsimp only [t5DegJ, t5CoeffJ, t5GammaOdd]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ← gfAbsTraceZ2_def]
  · dsimp only [t5DegJ, t5CoeffJ, t5GammaOdd]
    simp only [↓reduceIte]

private lemma t5UQuad_char_M {e l : ℕ} [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l) {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) :
    IsCharacteristicPolyGF2 (t5UQuad e l lam) (t5PolyM e l) := by
  have hn : 1 ≤ e * (2 * l) := by nlinarith
  have hM_eq : t5PolyM e l = ∏ j ∈ Finset.Icc 1 l, minpoly (ZMod 2) (t5GammaOdd e l j) := by
    dsimp only [t5PolyM]
    exact Finset.prod_congr rfl fun j _ ↦ (t5_minpoly_gammaOdd (by omega) hl j).symm
  rw [hM_eq]
  have hu_fn : t5UQuad e l lam = fun t ↦
      ∑ j ∈ Finset.Icc 1 l,
        gfPartialTraceZ2 (t5DegJ e l j) (e * (2 * l))
          (t5CoeffJ e l lam j * (t5GammaOdd e l j) ^ t.val) :=
    funext (t5UQuad_eq_sum hl lam)
  rw [hu_fn]
  refine isCharacteristicPolyGF2_prod_minpoly (Finset.Icc 1 l) (t5DegJ e l) (t5GammaOdd e l)
    (t5CoeffJ e l lam)
    (fun j _ ↦ by
      dsimp only [t5GammaOdd]
      rw [← pow_mul, mul_comm _ (2 * (2 ^ (e * (2 * l)) - 1)), pow_mul, t5XiBar_pow_double hn,
        one_pow])
    (fun j hj k ↦ ?_)
  have hfix : (t5GammaOdd e l j) ^ (2 ^ t5DegJ e l j) = t5GammaOdd e l j := by
    have h2 : (t5GammaOdd e l j) ^ (2 ^ (minpoly (ZMod 2) (t5GammaOdd e l j)).natDegree) =
        t5GammaOdd e l j :=
      pow_two_pow_eq_self_of_natDegree_minpoly rfl
    rwa [t5_minpoly_gammaOdd (by omega) hl j, t5_natDegree_gammaEven he hl hj] at h2
  rw [mul_pow, ← pow_mul, mul_comm k _, pow_mul, hfix]
  congr 1
  dsimp only [t5CoeffJ, t5DegJ]
  split_ifs with hjl
  · have hpow : lam ^ (2 ^ (e * l)) = lam := t5_lam_pow_ej hlam l
    rw [← pow_mul, mul_comm 2 (2 ^ (e * l)), pow_mul, hpow]
  · exact gf2_pow_two_pow (by omega) _

private lemma t5UQuad_even_seq {e l : ℕ} [NeZero (2 ^ (e * (2 * l)) - 1)]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    (lam : GF2 (e * (2 * l))) :
    (fun t₀ : ZMod (2 ^ (e * (2 * l)) - 1) ↦
      t5UQuad e l lam (((2 * t₀.val : ℕ) : ZMod (2 * (2 ^ (e * (2 * l)) - 1))))) =
    fun t₀ : ZMod (2 ^ (e * (2 * l)) - 1) ↦
      ∑ j ∈ Finset.Icc 1 l,
        gfPartialTraceZ2 (t5DegJ e l j) (e * (2 * l))
          (t5CoeffJ e l lam j * (t5GammaEven e l j) ^ t₀.val) := by
  have hn : 1 ≤ e * (2 * l) := by nlinarith
  ext t₀
  rw [t5UQuad_eq_sum hl lam]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hval2 : (((2 * t₀.val : ℕ) : ZMod (2 * (2 ^ (e * (2 * l)) - 1)))).val = 2 * t₀.val := by
    refine ZMod.val_natCast_of_lt ?_
    have hlt := ZMod.val_lt t₀
    omega
  rw [hval2]
  dsimp only [t5GammaOdd, t5GammaEven]
  have hexp : (2 ^ (e * j) + 1) * (2 * t₀.val) = 2 * ((1 + 2 ^ (e * j)) * t₀.val) := by ring
  rw [← pow_mul, hexp, pow_mul, t5XiBar_sq hn, pow_mul]

private lemma t5_coprime_alpha_M {e l : ℕ} (he : 2 ≤ e) :
    IsCoprime
      (minpoly (ZMod 2) (modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))))
      (t5PolyM e l) := by
  dsimp only [t5PolyM]
  refine IsCoprime.prod_right fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  let α := modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))
  have hirr : Irreducible (minpoly (ZMod 2) α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hirr2 : Irreducible (minpoly (ZMod 2) (t5GammaEven e l j)) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (t5GammaEven e l j))
  refine hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have heq := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Algebra.IsIntegral.isIntegral α))
    (minpoly.monic (Algebra.IsIntegral.isIntegral (t5GammaEven e l j)))
    ((hirr2.dvd_iff.mp hdvd).resolve_left hirr.not_isUnit).symm
  exact minpoly_pow_one_add_two_pow_ne_gen (by nlinarith [hj.1]) (by nlinarith [hj.2]) heq.symm

private lemma t5_coeff_mem_adjoin {e l j : ℕ} (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam) (hj : j ∈ Finset.Icc 1 l) :
    t5CoeffJ e l lam j ∈
      Algebra.adjoin (ZMod 2) ({t5GammaEven e l j} : Set (GF2 (e * (2 * l)))) := by
  have hn : 1 ≤ e * (2 * l) := by nlinarith
  dsimp only [t5CoeffJ, t5GammaEven]
  split_ifs with hjl
  · subst hjl
    exact mem_adjoin_pow_one_add_two_pow_half (by omega : 1 ≤ e) hl hlam
  · have hdeg_n :
        (minpoly (ZMod 2)
          ((modTwo (e * (2 * l)) (teichmullerGen (e * (2 * l)))) ^ (1 + 2 ^ (e * j)))).natDegree =
          e * (2 * l) := by
      have h1 := t5_natDegree_gammaEven he hl hj
      dsimp only [t5DegJ, t5GammaEven] at h1
      simp only [hjl, ↓reduceIte] at h1
      exact h1
    exact mem_adjoin_of_natDegree_minpoly_eq_t5 hn hdeg_n _

private lemma t5WU_char_lift {e l : ℕ} [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l) {lam : GF2 (e * (2 * l))} (hlam : lam ^ (2 ^ e) = lam)
    (η : GF2 (e * (2 * l))) {P_neg : Polynomial (ZMod 4)}
    (hP_char : IsCharacteristicPoly
      (fun t : ZMod (2 * (2 ^ (e * (2 * l)) - 1)) ↦
        grAbsTrace (e * (2 * l))
          ((1 + 2 * teichmullerTwo η) *
            (-(teichmullerGen (e * (2 * l)) ^ (2 ^ (e * (2 * l) - 1)))) ^ t.val))
      P_neg) :
    IsCharacteristicPoly (familyWUSeq e l lam η) (polyLift2 (t5PolyM e l) * P_neg) := by
  have hseq_eq : familyWUSeq e l lam η = fun t ↦
      grAbsTrace (e * (2 * l))
        ((1 + 2 * teichmullerTwo η) *
          (-(teichmullerGen (e * (2 * l)) ^ (2 ^ (e * (2 * l) - 1)))) ^ t.val) +
        twoMulOfZ2 (t5UQuad e l lam t) :=
    funext (familyWUSeq_eq_grAbsTrace_zeta he hl hlam η)
  rw [hseq_eq]
  have h1 := isCharacteristicPoly_mul_left (polyLift2 (t5PolyM e l)) hP_char
  have h2 : IsCharacteristicPoly (fun t ↦ twoMulOfZ2 (t5UQuad e l lam t))
      (P_neg * polyLift2 (t5PolyM e l)) := by
    refine isCharacteristicPoly_mul_left P_neg ?_
    rw [isCharacteristicPoly_twoMulOfZ2_iff, polyMod2_polyLift2]
    exact t5UQuad_char_M he hl hlam
  rw [mul_comm P_neg (polyLift2 (t5PolyM e l))] at h2
  exact isCharacteristicPoly_add h1 h2

end Helpers

/-- **Theorem 5 `(1)`**: for `n = e * (2 * l)` (`2 ≤ e`, `1 ≤ l`) and `lam, η : GF2 n` with
`lam ^ (2 ^ e) = lam`, `lam ≠ 0`, each sequence `u_i` in Family `𝒲` has periodic linear span
`LS(u_i) = n * (n + e) / (2 * e)`. -/
theorem familyWUSeq_linearSpan {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (η : GF2 (e * (2 * l))) :
    linearSpan (familyWUSeq e l lam η) =
      (e * (2 * l)) * ((e * (2 * l)) + e) / (2 * e) := by
  have : Nontrivial (ZMod 4) := t5_zmod4_nontrivial
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  have hn : 1 ≤ n := by omega
  have heven_n : Even n := ⟨e * l, by dsimp only [n]; ring⟩
  let α := modTwo n (teichmullerGen n)
  let M := t5PolyM e l
  obtain ⟨P_neg, hP_monic, hP_deg, hP_mod, hP_char⟩ :=
    exists_lift_neg_teichmullerHalf hn2 heven_n
  have hL_char := t5WU_char_lift he hl hlam_sub η (hP_char _)
  have hLM_monic : (polyLift2 M * P_neg).Monic :=
    (polyLift2_monic (t5PolyM_monic e l)).mul hP_monic
  have hLM_deg : (polyLift2 M * P_neg).natDegree = n + M.natDegree := by
    rw [(polyLift2_monic (t5PolyM_monic e l)).natDegree_mul hP_monic, natDegree_polyLift2 M,
      hP_deg, add_comm]
  have hne : {d : ℕ | ∃ f : Polynomial (ZMod 4),
      f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly (familyWUSeq e l lam η) f}.Nonempty :=
    ⟨n + M.natDegree, polyLift2 M * P_neg, hLM_monic, hLM_deg, hL_char⟩
  rw [← t5_formula_eq he hl]
  apply le_antisymm
  · exact (linearSpan_le_of_monic hLM_monic hL_char).trans_eq hLM_deg
  · refine le_linearSpan hne ?_
    rintro d ⟨f, hf_monic, rfl, hf_char⟩
    have hseq_eq : familyWUSeq e l lam η = fun t ↦
        grAbsTrace n ((1 + 2 * teichmullerTwo η) *
          (-(teichmullerGen n ^ (2 ^ (n - 1)))) ^ t.val) +
          twoMulOfZ2 (t5UQuad e l lam t) :=
      funext (familyWUSeq_eq_grAbsTrace_zeta he hl hlam_sub η)
    rw [hseq_eq] at hf_char
    obtain ⟨_, q, hq_monic, hq_deg, hq_gf2⟩ :=
      exists_quot_charPolyGF2_halfGen hn2 heven_n (t5_modTwo_c_ne η)
        (t5UQuad e l lam) hf_monic hf_char
    have hev_char := isCharacteristicPolyGF2_even_indices (L₀ := L₀) hq_gf2
    rw [t5UQuad_even_seq he hl lam] at hev_char
    have hM_dvd_sq : M ∣ (minpoly (ZMod 2) α ^ 2 * polyMod2 q) ^ 2 :=
      prod_minpoly_minimal_of_distinct (Finset.Icc 1 l) (t5DegJ e l) (t5GammaEven e l)
        (t5CoeffJ e l lam)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          dsimp only [t5DegJ]; split_ifs <;> nlinarith [hj.1])
        (fun j _ ↦ by
          dsimp only [t5GammaEven]
          rw [← pow_mul, mul_comm _ L₀, pow_mul, modTwo_teichmullerGen_pow_period_t5 hn, one_pow])
        (fun j hj ↦ by
          have h2 : (t5GammaEven e l j) ^ (2 ^ (minpoly (ZMod 2) (t5GammaEven e l j)).natDegree) =
              t5GammaEven e l j :=
            pow_two_pow_eq_self_of_natDegree_minpoly rfl
          rwa [t5_natDegree_gammaEven he hl hj] at h2)
        (fun j hj ↦ t5_natDegree_gammaEven he hl hj)
        (fun j _ ↦ by dsimp only [t5CoeffJ]; split_ifs <;> exact pow_ne_zero _ hlam0)
        (fun j hj ↦ t5_coeff_mem_adjoin he hl hlam_sub hj)
        (fun i hi j hj hij ↦ t5_gammaEven_distinct he hi hj hij)
        hev_char
    rw [mul_pow] at hM_dvd_sq
    have hM_dvd_qsq : M ∣ (polyMod2 q) ^ 2 :=
      ((t5_coprime_alpha_M he).pow_left (m := 4)).symm.dvd_of_dvd_mul_left (by
        have hpow4 : (minpoly (ZMod 2) α ^ 2) ^ 2 = minpoly (ZMod 2) α ^ 4 := by ring
        rwa [hpow4] at hM_dvd_sq)
    have hM_dvd_q : M ∣ polyMod2 q :=
      dvd_of_dvd_sq_prod_distinct_irreducible (Finset.Icc 1 l)
        (fun j ↦ minpoly (ZMod 2) (t5GammaEven e l j))
        (fun _ _ ↦ minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
        (fun i hi j hj hij hassoc ↦ t5_gammaEven_distinct he hi hj hij
          (Polynomial.eq_of_monic_of_associated
            (minpoly.monic (Algebra.IsIntegral.isIntegral _))
            (minpoly.monic (Algebra.IsIntegral.isIntegral _)) hassoc))
        hM_dvd_qsq
    have hle := Polynomial.natDegree_le_of_dvd hM_dvd_q (polyMod2_monic hq_monic).ne_zero
    rw [natDegree_polyMod2_of_monic hq_monic] at hle
    dsimp only [M] at hle
    omega

/-- **Theorem 5 `(2)`**: for `n = e * (2 * l)` (`2 ≤ e`, `1 ≤ l`) and `lam, η : GF2 n` with
`lam ^ (2 ^ e) = lam`, `lam ≠ 0`, each sequence `v_i` in Family `𝒲` has periodic linear span
`LS(v_i) = n * (n + e) / (2 * e) + 2`. -/
theorem familyWVSeq_linearSpan {e l : ℕ}
    [NeZero (2 ^ (e * (2 * l)) - 1)] [NeZero (2 * (2 ^ (e * (2 * l)) - 1))]
    (he : 2 ≤ e) (hl : 1 ≤ l)
    {lam : GF2 (e * (2 * l))} (hlam_sub : lam ^ (2 ^ e) = lam) (hlam0 : lam ≠ 0)
    (η : GF2 (e * (2 * l))) :
    linearSpan (familyWVSeq e l lam η) =
      (e * (2 * l)) * ((e * (2 * l)) + e) / (2 * e) + 2 := by
  have : Nontrivial (ZMod 4) := t5_zmod4_nontrivial
  let n := e * (2 * l)
  let L₀ := 2 ^ n - 1
  let L := 2 * L₀
  have hn2 : 2 ≤ n := by dsimp only [n]; nlinarith
  have hn : 1 ≤ n := by omega
  have heven_n : Even n := ⟨e * l, by dsimp only [n]; ring⟩
  have hodd_L₀ : Odd L₀ := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    refine ⟨2 ^ (n - 1) - 1, ?_⟩
    dsimp only [L₀]; omega
  let α := modTwo n (teichmullerGen n)
  let M := t5PolyM e l
  have hM_monic : M.Monic := t5PolyM_monic e l
  have hξbar_L₀ : t5XiBar n ^ L₀ = 1 := by
    have hsq : (t5XiBar n ^ L₀) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm L₀ 2, pow_mul, t5XiBar_sq hn, modTwo_teichmullerGen_pow_period_t5 hn]
    have hsub0 : (t5XiBar n ^ L₀ - 1) ^ 2 = 0 := by
      rw [CharTwo.sub_eq_add, CharTwo.add_sq, hsq, one_pow, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← sq]))
  let u_quad := t5UQuad e l lam
  let altOne : ZMod L → ZMod 2 := fun t ↦ if Even t.val then 1 else 0
  have hv_split : familyWVSeq e l lam η =
      fun t : ZMod L ↦ familyWUSeq e l lam η t + twoMulOfZ2 (altOne t) := by
    ext t
    rw [familyWVSeq_def, familyWUSeq_def]
    dsimp only [altOne]
    split_ifs <;> simp [twoMulOfZ2_one, twoMulOfZ2_zero]
  have hseq_v_eq : familyWVSeq e l lam η = fun t : ZMod L ↦
      grAbsTrace n ((1 + 2 * teichmullerTwo η) * (-(teichmullerGen n ^ (2 ^ (n - 1)))) ^ t.val) +
        twoMulOfZ2 (u_quad t + altOne t) := by
    ext t
    rw [hv_split]
    dsimp only
    rw [familyWUSeq_eq_grAbsTrace_zeta he hl hlam_sub η t, add_assoc, ← twoMulOfZ2_add]
    dsimp only [n, u_quad, t5UQuad, t5XiBar]
  obtain ⟨P_neg, hP_monic, hP_deg, hP_mod, hP_char⟩ :=
    exists_lift_neg_teichmullerHalf hn2 heven_n
  have hX2_ann_alt :
      IsCharacteristicPoly (fun t : ZMod L ↦ twoMulOfZ2 (altOne t))
        (Polynomial.X ^ 2 - (1 : Polynomial (ZMod 4))) := by
    have hdeg2 : (Polynomial.X ^ 2 - (1 : Polynomial (ZMod 4))).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide
    rw [isCharacteristicPoly_def, hdeg2]
    intro t
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, ↓reduceIte,
      Nat.cast_zero, add_zero]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
    have halt_step2 : altOne (t + ((2 : ℕ) : ZMod L)) = altOne t := by
      dsimp only [altOne]
      have hev_iff : Even (t + ((2 : ℕ) : ZMod L)).val ↔ Even t.val := by
        have h2mod : (t + ((2 : ℕ) : ZMod L)).val % 2 = t.val % 2 := by
          have hval2 : (((2 : ℕ) : ZMod L)).val = 2 % L := ZMod.val_natCast L 2
          have h2L : 2 ∣ L := dvd_mul_right 2 L₀
          rw [ZMod.val_add, hval2, Nat.mod_mod_of_dvd _ h2L, Nat.add_mod,
            Nat.mod_mod_of_dvd 2 h2L, ← Nat.add_mod, Nat.add_mod_right]
        rw [Nat.even_iff, Nat.even_iff, h2mod]
      by_cases hev : Even t.val
      · simp only [hev, hev_iff.mpr hev, ↓reduceIte]
      · simp only [hev, show ¬ Even (t + ((2 : ℕ) : ZMod L)).val from fun h ↦ hev (hev_iff.mp h),
          ↓reduceIte]
    rw [halt_step2]
    simp only [sub_self, zero_mul, add_zero, zero_sub, sub_zero, one_mul]
    ring
  have hX2_monic : (Polynomial.X ^ 2 - (1 : Polynomial (ZMod 4))).Monic := by
    rw [← Polynomial.C_1]
    exact Polynomial.monic_X_pow_sub_C 1 (by decide : 2 ≠ 0)
  let F_up : Polynomial (ZMod 4) :=
    (Polynomial.X ^ 2 - (1 : Polynomial (ZMod 4))) * (polyLift2 M * P_neg)
  have hF_up_monic : F_up.Monic :=
    hX2_monic.mul ((polyLift2_monic hM_monic).mul hP_monic)
  have hF_up_deg : F_up.natDegree = n + M.natDegree + 2 := by
    have hdeg2 : (Polynomial.X ^ 2 - (1 : Polynomial (ZMod 4))).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide
    dsimp only [F_up]
    rw [hX2_monic.natDegree_mul ((polyLift2_monic hM_monic).mul hP_monic),
      (polyLift2_monic hM_monic).natDegree_mul hP_monic, natDegree_polyLift2, hP_deg, hdeg2]
    ring
  have hF_up_char : IsCharacteristicPoly (familyWVSeq e l lam η) F_up := by
    rw [hv_split]
    have hwu_char : IsCharacteristicPoly (familyWUSeq e l lam η) F_up :=
      isCharacteristicPoly_mul_left (Polynomial.X ^ 2 - 1)
        (t5WU_char_lift he hl hlam_sub η (hP_char _))
    have halt_char : IsCharacteristicPoly (fun t : ZMod L ↦ twoMulOfZ2 (altOne t)) F_up := by
      dsimp only [F_up]; rw [mul_comm]
      exact isCharacteristicPoly_mul_left (polyLift2 M * P_neg) hX2_ann_alt
    exact isCharacteristicPoly_add hwu_char halt_char
  have hne : {d : ℕ | ∃ f : Polynomial (ZMod 4),
      f.Monic ∧ f.natDegree = d ∧ IsCharacteristicPoly (familyWVSeq e l lam η) f}.Nonempty :=
    ⟨n + M.natDegree + 2, F_up, hF_up_monic, hF_up_deg, hF_up_char⟩
  rw [← t5_formula_eq he hl]
  apply le_antisymm
  · exact (linearSpan_le_of_monic hF_up_monic hF_up_char).trans_eq hF_up_deg
  · refine le_linearSpan hne ?_
    rintro d ⟨f, hf_monic, rfl, hf_char⟩
    rw [hseq_v_eq] at hf_char
    obtain ⟨_, q, hq_monic, hq_deg, hq_gf2⟩ :=
      exists_quot_charPolyGF2_halfGen hn2 heven_n (t5_modTwo_c_ne η)
        (fun t ↦ u_quad t + altOne t) hf_monic hf_char
    let S := Finset.Icc 1 l
    have hev_char := isCharacteristicPolyGF2_even_indices (L₀ := L₀) hq_gf2
    have hev_seq :
        (fun t₀ : ZMod L₀ ↦
          u_quad (((2 * t₀.val : ℕ) : ZMod L)) + altOne (((2 * t₀.val : ℕ) : ZMod L))) =
        fun t₀ : ZMod L₀ ↦
          ∑ x ∈ insert none (S.image some),
            gfPartialTraceZ2 (Option.elim x 1 (t5DegJ e l)) n
              (Option.elim x 1 (t5CoeffJ e l lam) *
                (Option.elim x 1 (t5GammaEven e l)) ^ t₀.val) := by
      ext t₀
      have hval2 : (((2 * t₀.val : ℕ) : ZMod L)).val = 2 * t₀.val := by
        refine ZMod.val_natCast_of_lt ?_
        have hlt : t₀.val < L₀ := ZMod.val_lt t₀
        dsimp only [L]; omega
      have halt1 : altOne (((2 * t₀.val : ℕ) : ZMod L)) = 1 := by
        dsimp only [altOne]; simp only [hval2, even_two_mul, ↓reduceIte]
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp only [Option.elim_none, Option.elim_some, one_pow, mul_one]
      have htr1 : gfPartialTraceZ2 1 n (1 : GF2 n) = 1 := by
        have hpt1 : gfPartialTrace 1 n (1 : GF2 n) = 1 := by simp [gfPartialTrace_def]
        have h1 : twoMulOfZ2 (gfPartialTraceZ2 1 n (1 : GF2 n)) = twoMulOfZ2 1 := by
          rw [twoMulOfZ2_gfPartialTraceZ2 (Or.inr hpt1), hpt1, twoMulOfGF2_one, twoMulOfZ2_one]
        have h0 : twoMulOfZ2 (gfPartialTraceZ2 1 n (1 : GF2 n) + 1) = 0 := by
          rw [twoMulOfZ2_add, h1, twoMulOfZ2_one]; decide
        have hz := (twoMulOfZ2_eq_zero_iff _).mp h0
        exact (by decide : ∀ x : ZMod 2, x + 1 = 0 → x = 1) _ hz
      rw [htr1, halt1, add_comm]
      congr 1
      exact congrFun (t5UQuad_even_seq he hl lam) t₀
    rw [hev_seq] at hev_char
    have hmp1 : minpoly (ZMod 2) (1 : GF2 n) = Polynomial.X + 1 := by
      have h1 : minpoly (ZMod 2) (1 : GF2 n) = Polynomial.X - 1 := minpoly.one (ZMod 2) (GF2 n)
      rw [h1, sub_eq_add_neg]
      have hm1 : (-1 : Polynomial (ZMod 2)) = 1 := by
        ext k; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
      rw [hm1]
    have hprod_eq :
        (∏ x ∈ insert none (S.image some),
          minpoly (ZMod 2) (Option.elim x 1 (t5GammaEven e l))) =
          (Polynomial.X + 1) * M := by
      rw [Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp only [Option.elim_none, Option.elim_some, hmp1]
      rfl
    have hdistinct_opt : ∀ x ∈ insert none (S.image some), ∀ y ∈ insert none (S.image some),
        x ≠ y → minpoly (ZMod 2) (Option.elim x 1 (t5GammaEven e l)) ≠
          minpoly (ZMod 2) (Option.elim y 1 (t5GammaEven e l)) := by
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx_s <;> rcases hy with rfl | hy_s
      · exact absurd rfl hxy
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy_s
        intro heq
        have hdeg_eq := congrArg Polynomial.natDegree heq
        simp only [Option.elim_none, Option.elim_some, minpoly.one (ZMod 2) (GF2 n)] at hdeg_eq
        have h1 := t5_natDegree_gammaEven he hl hj
        rw [← hdeg_eq, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at h1
        rw [Finset.mem_Icc] at hj
        dsimp only [t5DegJ] at h1; split_ifs at h1 <;> nlinarith [hj.1]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx_s
        intro heq
        have hdeg_eq := congrArg Polynomial.natDegree heq
        simp only [Option.elim_none, Option.elim_some, minpoly.one (ZMod 2) (GF2 n)] at hdeg_eq
        have h1 := t5_natDegree_gammaEven he hl hi
        rw [hdeg_eq, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at h1
        rw [Finset.mem_Icc] at hi
        dsimp only [t5DegJ] at h1; split_ifs at h1 <;> nlinarith [hi.1]
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx_s
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy_s
        exact t5_gammaEven_distinct he hi hj (fun hij ↦ hxy (congrArg some hij))
    have hXM_dvd_sq : (Polynomial.X + 1) * M ∣ (minpoly (ZMod 2) α ^ 2 * polyMod2 q) ^ 2 := by
      rw [← hprod_eq]
      refine prod_minpoly_minimal_of_distinct (insert none (S.image some))
        (fun x ↦ Option.elim x 1 (t5DegJ e l))
        (fun x ↦ Option.elim x 1 (t5GammaEven e l))
        (fun x ↦ Option.elim x 1 (t5CoeffJ e l lam))
        (fun x hx ↦ by
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx_s
          · simp
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_s
            rw [Finset.mem_Icc] at hj
            dsimp only [Option.elim_some, t5DegJ]; split_ifs <;> nlinarith [hj.1])
        (fun x _ ↦ by
          cases x with
          | none => simp
          | some j =>
            dsimp only [Option.elim_some, t5GammaEven]
            rw [← pow_mul, mul_comm _ L₀, pow_mul, modTwo_teichmullerGen_pow_period_t5 hn,
              one_pow])
        (fun x hx ↦ by
          cases x with
          | none => simp
          | some j =>
            obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp
              ((Finset.mem_insert.mp hx).resolve_left (by simp))
            cases heq
            have h2 : (t5GammaEven e l j) ^
                (2 ^ (minpoly (ZMod 2) (t5GammaEven e l j)).natDegree) = t5GammaEven e l j :=
              pow_two_pow_eq_self_of_natDegree_minpoly rfl
            dsimp only [Option.elim_some]
            rwa [t5_natDegree_gammaEven he hl hj'] at h2)
        (fun x hx ↦ by
          cases x with
          | none => simp [hmp1]
          | some j =>
            obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp
              ((Finset.mem_insert.mp hx).resolve_left (by simp))
            cases heq
            exact t5_natDegree_gammaEven he hl hj')
        (fun x _ ↦ by
          cases x with
          | none => simp
          | some j =>
            dsimp only [Option.elim_some, t5CoeffJ]
            split_ifs <;> exact pow_ne_zero _ hlam0)
        (fun x hx ↦ by
          cases x with
          | none => simp
          | some j =>
            obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp
              ((Finset.mem_insert.mp hx).resolve_left (by simp))
            cases heq
            exact t5_coeff_mem_adjoin he hl hlam_sub hj')
        hdistinct_opt hev_char
    have hXM_cop : IsCoprime (minpoly (ZMod 2) α) ((Polynomial.X + 1) * M) := by
      refine IsCoprime.mul_right ?_ (t5_coprime_alpha_M he)
      rw [← hmp1]
      have hirr1 : Irreducible (minpoly (ZMod 2) α) :=
        minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
      refine hirr1.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd
        (minpoly.monic (Algebra.IsIntegral.isIntegral (1 : GF2 n))).ne_zero
      rw [minpoly.one (ZMod 2) (GF2 n), ← Polynomial.C_1, Polynomial.natDegree_X_sub_C,
        ← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg] at hle
      omega
    rw [mul_pow] at hXM_dvd_sq
    have hXM_dvd_qsq : (Polynomial.X + 1) * M ∣ (polyMod2 q) ^ 2 :=
      (hXM_cop.pow_left (m := 4)).symm.dvd_of_dvd_mul_left (by
        have hpow4 : (minpoly (ZMod 2) α ^ 2) ^ 2 = minpoly (ZMod 2) α ^ 4 := by ring
        rwa [hpow4] at hXM_dvd_sq)
    have hXM_dvd_q : (Polynomial.X + 1) * M ∣ polyMod2 q := by
      rw [← hprod_eq] at hXM_dvd_qsq ⊢
      refine dvd_of_dvd_sq_prod_distinct_irreducible (insert none (S.image some))
        (fun x ↦ minpoly (ZMod 2) (Option.elim x 1 (t5GammaEven e l)))
        (fun _ _ ↦ minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
        (fun x hx y hy hxy hassoc ↦ hdistinct_opt x hx y hy hxy
          (Polynomial.eq_of_monic_of_associated
            (minpoly.monic (Algebra.IsIntegral.isIntegral _))
            (minpoly.monic (Algebra.IsIntegral.isIntegral _)) hassoc))
        hXM_dvd_qsq
    obtain ⟨h, hq_fac⟩ := hXM_dvd_q
    let F : Polynomial (ZMod 2) := minpoly (ZMod 2) α ^ 2 * (M * h)
    have hF_char : IsCharacteristicPolyGF2
        (fun t : ZMod L ↦ (u_quad (t + 1) + altOne (t + 1)) + (u_quad t + altOne t)) F := by
      have hg_fac : minpoly (ZMod 2) α ^ 2 * polyMod2 q = F * (Polynomial.X + 1) := by
        dsimp only [F]; rw [hq_fac]; ring
      rw [hg_fac] at hq_gf2
      rw [isCharacteristicPolyGF2_def] at hq_gf2 ⊢
      intro t
      have hdeg_le : (F * (Polynomial.X + 1)).natDegree ≤ F.natDegree + 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        omega
      have hpad :
          (∑ k ∈ Finset.range ((F * (Polynomial.X + 1)).natDegree + 1),
            (F * (Polynomial.X + 1)).coeff k *
              (u_quad (t + (k : ZMod L)) + altOne (t + (k : ZMod L)))) =
          ∑ k ∈ Finset.range (F.natDegree + 2),
            (F * (Polynomial.X + 1)).coeff k *
              (u_quad (t + (k : ZMod L)) + altOne (t + (k : ZMod L))) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ ?_
        rw [Finset.mem_range] at hk_not
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      have ht := hq_gf2 t
      rw [hpad] at ht
      have hcoeff_F : ∀ k : ℕ, (F * (Polynomial.X + 1)).coeff (k + 1) =
          F.coeff k + F.coeff (k + 1) := by
        intro k; rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X, add_comm]
      have hcoeff0 : (F * (Polynomial.X + 1)).coeff 0 = F.coeff 0 := by
        rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, zero_add]
      have hF_hi : F.coeff (F.natDegree + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
      have hsplit_gen : ∀ d : ℕ,
          (∑ k ∈ Finset.range (d + 1),
            (F * (Polynomial.X + 1)).coeff k *
              (u_quad (t + (k : ZMod L)) + altOne (t + (k : ZMod L)))) =
          (∑ k ∈ Finset.range d,
            F.coeff k *
              ((u_quad (t + 1 + (k : ZMod L)) + altOne (t + 1 + (k : ZMod L))) +
                (u_quad (t + (k : ZMod L)) + altOne (t + (k : ZMod L))))) +
            F.coeff d * (u_quad (t + (d : ZMod L)) + altOne (t + (d : ZMod L))) := by
        intro d
        induction d with
        | zero => simp [hcoeff0]
        | succ d ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hcoeff_F d]
          have hstep_idx : t + ((d + 1 : ℕ) : ZMod L) = t + 1 + (d : ZMod L) := by
            push_cast; ring
          rw [hstep_idx]; ring
      have hsplit_sum := hsplit_gen (F.natDegree + 1)
      rw [hF_hi, zero_mul, add_zero] at hsplit_sum
      simp_rw [add_right_comm t (1 : ZMod L)] at hsplit_sum
      rw [← hsplit_sum, ht]
    have hu_per_L₀ : ∀ t : ZMod L, u_quad (t + (L₀ : ZMod L)) = u_quad t := by
      intro t
      have hval_add : (t + (L₀ : ZMod L)).val % L₀ = t.val % L₀ := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        have hL₀_dvd : L₀ ∣ L := dvd_mul_left L₀ 2
        rw [Nat.mod_mod_of_dvd _ hL₀_dvd, Nat.add_mod_right]
      have hpow_L₀ : ∀ j : ℕ,
          (t5XiBar n ^ (2 ^ (e * j) + 1)) ^ (t + (L₀ : ZMod L)).val =
            (t5XiBar n ^ (2 ^ (e * j) + 1)) ^ t.val := by
        intro j
        have h1 : (t5XiBar n ^ (2 ^ (e * j) + 1)) ^ L₀ = 1 := by
          rw [← pow_mul, mul_comm _ L₀, pow_mul, hξbar_L₀, one_pow]
        conv_lhs => rw [← Nat.div_add_mod (t + (L₀ : ZMod L)).val L₀, pow_add, pow_mul, h1,
          one_pow, one_mul, hval_add]
        conv_rhs => rw [← Nat.div_add_mod t.val L₀, pow_add, pow_mul, h1, one_pow, one_mul]
      dsimp only [u_quad, t5UQuad]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpow_L₀ j]
      · rw [hpow_L₀ l]
    let ι : ZMod L₀ → ZMod L := fun t₀ ↦ ((2 * t₀.val : ℕ) : ZMod L)
    have hsum_step_one :
        (∑ t₀ : ZMod L₀, ((u_quad (ι t₀ + 1) + altOne (ι t₀ + 1)) +
          (u_quad (ι t₀) + altOne (ι t₀)))) = 1 := by
      have hterm : ∀ t₀ : ZMod L₀,
          (u_quad (ι t₀ + 1) + altOne (ι t₀ + 1)) + (u_quad (ι t₀) + altOne (ι t₀)) =
            (u_quad (ι t₀ + 1) + u_quad (ι t₀)) + 1 := by
        intro t₀
        have hval2 : (ι t₀).val = 2 * t₀.val := by
          refine ZMod.val_natCast_of_lt ?_
          have hlt : t₀.val < L₀ := ZMod.val_lt t₀
          dsimp only [L]; omega
        have hL_gt2 : 2 < L := by
          have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
          dsimp only [L, L₀]; omega
        have hval2_1 : (ι t₀ + 1).val = 2 * t₀.val + 1 := by
          have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
          rw [ZMod.val_add, hval2, h1, Nat.mod_eq_of_lt]
          have hlt : t₀.val < L₀ := ZMod.val_lt t₀
          dsimp only [L]; omega
        have ha0 : altOne (ι t₀) = 1 := by
          dsimp only [altOne]; simp only [hval2, even_two_mul, ↓reduceIte]
        have ha1 : altOne (ι t₀ + 1) = 0 := by
          dsimp only [altOne]
          rw [hval2_1, ite_eq_right_iff.mpr (fun h ↦ absurd h
            (Nat.not_even_iff_odd.mpr ⟨t₀.val, rfl⟩))]
        rw [ha0, ha1]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      have hbij_odd :
          (∑ t₀ : ZMod L₀, u_quad (ι t₀ + 1)) = ∑ t₀ : ZMod L₀, u_quad (ι t₀) := by
        let halfL₀ : ZMod L₀ := (((L₀ + 1) / 2 : ℕ) : ZMod L₀)
        refine Finset.sum_nbij' (fun t₀ : ZMod L₀ ↦ t₀ + halfL₀)
          (fun t₀ : ZMod L₀ ↦ t₀ - halfL₀)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun t₀ _ ↦ add_sub_cancel_right t₀ halfL₀)
          (fun t₀ _ ↦ sub_add_cancel t₀ halfL₀) ?_
        intro t₀ _
        have h2half : 2 * ((L₀ + 1) / 2) = L₀ + 1 := by obtain ⟨k, hk⟩ := hodd_L₀; omega
        have hmod : (2 * (t₀ + halfL₀).val) % L = (2 * t₀.val + 1 + L₀) % L := by
          dsimp only [halfL₀]
          rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
          dsimp only [L]
          rw [← Nat.mul_mod_mul_left 2 _ L₀, Nat.mul_add, h2half]
          ring_nf
          exact Nat.mod_mod _ _
        have heq_zmod :
            ((2 * (t₀ + halfL₀).val : ℕ) : ZMod L) =
              ((2 * t₀.val : ℕ) : ZMod L) + 1 + (L₀ : ZMod L) := by
          rw [show ((2 * t₀.val : ℕ) : ZMod L) + 1 + (L₀ : ZMod L) =
              ((2 * t₀.val + 1 + L₀ : ℕ) : ZMod L) by push_cast; rfl,
            ZMod.natCast_eq_natCast_iff]
          exact hmod
        dsimp only [ι]
        rw [heq_zmod, hu_per_L₀]
      rw [hbij_odd, CharTwo.add_self_eq_zero, zero_add]
      obtain ⟨k, hk⟩ := hodd_L₀
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    have hsum_shift_k : ∀ k : ℕ,
        (∑ t₀ : ZMod L₀,
          ((u_quad (ι t₀ + 1 + (k : ZMod L)) + altOne (ι t₀ + 1 + (k : ZMod L))) +
          (u_quad (ι t₀ + (k : ZMod L)) + altOne (ι t₀ + (k : ZMod L))))) = 1 := by
      intro k
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hidx : ∀ t₀ : ZMod L₀,
            ι t₀ + ((m + m : ℕ) : ZMod L) = ι (t₀ + (m : ZMod L₀)) := by
          intro t₀
          dsimp only [ι]
          rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.val_add,
            ZMod.val_natCast, Nat.add_mod_mod]
          dsimp only [L]
          rw [show 2 * t₀.val + (m + m) = 2 * (t₀.val + m) by ring, Nat.mul_mod_mul_left,
            ← Nat.mul_mod_mul_left 2 (t₀.val + m) L₀]
          exact (Nat.mod_mod _ _).symm
        simp_rw [add_right_comm (ι _) 1 _, hidx]
        exact Equiv.sum_comp (Equiv.addRight (m : ZMod L₀))
          (fun t₀ : ZMod L₀ ↦ (u_quad (ι t₀ + 1) + altOne (ι t₀ + 1)) +
            (u_quad (ι t₀) + altOne (ι t₀))) |>.trans hsum_step_one
      · have hidx1 : ∀ t₀ : ZMod L₀,
            ι t₀ + ((2 * m + 1 : ℕ) : ZMod L) = ι (t₀ + (m : ZMod L₀)) + 1 := by
          intro t₀
          dsimp only [ι]
          rw [show ((2 * t₀.val : ℕ) : ZMod L) + ((2 * m + 1 : ℕ) : ZMod L) =
              ((2 * (t₀.val + m) + 1 : ℕ) : ZMod L) by push_cast; ring,
            show ((2 * (t₀ + (m : ZMod L₀)).val : ℕ) : ZMod L) + 1 =
              ((2 * (t₀ + (m : ZMod L₀)).val + 1 : ℕ) : ZMod L) by push_cast; rfl,
            ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.val_add, ZMod.val_natCast,
            Nat.add_mod_mod]
          dsimp only [L]
          have hmod2 : ∀ x : ℕ, (2 * x + 1) % (2 * L₀) = 2 * (x % L₀) + 1 := fun x ↦ by
            have hL₀_pos : 0 < L₀ := by
              have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
              dsimp only [L₀]; omega
            calc
              (2 * x + 1) % (2 * L₀)
                = (2 * L₀ * (x / L₀) + (2 * (x % L₀) + 1)) % (2 * L₀) := by
                    congr 1; have := Nat.div_add_mod x L₀; linarith
              _ = (2 * (x % L₀) + 1) % (2 * L₀) := Nat.mul_add_mod _ _ _
              _ = 2 * (x % L₀) + 1 := Nat.mod_eq_of_lt (by have := Nat.mod_lt x hL₀_pos; omega)
          rw [hmod2 (t₀.val + m), hmod2 ((t₀.val + m) % L₀), Nat.mod_mod]
        have hidx2 : ∀ t₀ : ZMod L₀,
            ι t₀ + 1 + ((2 * m + 1 : ℕ) : ZMod L) = ι (t₀ + ((m + 1 : ℕ) : ZMod L₀)) := by
          intro t₀
          dsimp only [ι]
          rw [show ((2 * t₀.val : ℕ) : ZMod L) + 1 + ((2 * m + 1 : ℕ) : ZMod L) =
              ((2 * (t₀.val + (m + 1)) : ℕ) : ZMod L) by push_cast; ring,
            ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.val_add, ZMod.val_natCast,
            Nat.add_mod_mod]
          dsimp only [L]
          rw [Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left 2 (t₀.val + (m + 1)) L₀]
          exact (Nat.mod_mod _ _).symm
        simp_rw [hidx1, hidx2, Finset.sum_add_distrib]
        have hsh1 := Equiv.sum_comp (Equiv.addRight (((m + 1 : ℕ) : ZMod L₀)))
          (fun t₀ : ZMod L₀ ↦ u_quad (ι t₀))
        have hsh2 := Equiv.sum_comp (Equiv.addRight (((m + 1 : ℕ) : ZMod L₀)))
          (fun t₀ : ZMod L₀ ↦ altOne (ι t₀))
        have hsh3 := Equiv.sum_comp (Equiv.addRight (m : ZMod L₀))
          (fun t₀ : ZMod L₀ ↦ u_quad (ι t₀ + 1))
        have hsh4 := Equiv.sum_comp (Equiv.addRight (m : ZMod L₀))
          (fun t₀ : ZMod L₀ ↦ altOne (ι t₀ + 1))
        dsimp only [Equiv.coe_addRight] at hsh1 hsh2 hsh3 hsh4
        rw [hsh1, hsh2, hsh3, hsh4]
        have hcomb :
            ((∑ x : ZMod L₀, u_quad (ι x)) + ∑ x : ZMod L₀, altOne (ι x)) +
              ((∑ x : ZMod L₀, u_quad (ι x + 1)) + ∑ x : ZMod L₀, altOne (ι x + 1)) =
            ∑ t₀ : ZMod L₀,
              ((u_quad (ι t₀ + 1) + altOne (ι t₀ + 1)) + (u_quad (ι t₀) + altOne (ι t₀))) := by
          simp_rw [Finset.sum_add_distrib]; ring
        rw [hcomb, hsum_step_one]
    have hF_eval1 : F.eval 1 = 0 := by
      rw [isCharacteristicPolyGF2_def] at hF_char
      have h0 : (∑ t₀ : ZMod L₀,
          ∑ k ∈ Finset.range (F.natDegree + 1),
            F.coeff k *
              ((u_quad (ι t₀ + 1 + (k : ZMod L)) + altOne (ι t₀ + 1 + (k : ZMod L))) +
                (u_quad (ι t₀ + (k : ZMod L)) + altOne (ι t₀ + (k : ZMod L))))) = 0 :=
        Finset.sum_eq_zero fun t₀ _ ↦ by
          have h := hF_char (ι t₀)
          simp_rw [add_right_comm (ι t₀) 1 _]
          exact h
      rw [Finset.sum_comm] at h0
      have h1 : (∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, hsum_shift_k k, mul_one]
      rw [Polynomial.eval_eq_sum_range, ← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hX1_dvd_F : Polynomial.X + 1 ∣ F := by
      have h1 : Polynomial.X - 1 ∣ F := Polynomial.dvd_iff_isRoot.mpr hF_eval1
      have hsub_add : Polynomial.X - (1 : Polynomial (ZMod 2)) = Polynomial.X + 1 := by
        rw [sub_eq_add_neg]
        have hm1 : (-1 : Polynomial (ZMod 2)) = 1 := by
          ext k; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
        rw [hm1]
      rwa [hsub_add] at h1
    have hX1_cop_min : IsCoprime (Polynomial.X + (1 : Polynomial (ZMod 2)))
        (minpoly (ZMod 2) α ^ 2) := by
      refine IsCoprime.symm (IsCoprime.pow_left ?_)
      rw [← hmp1]
      have hirr_a : Irreducible (minpoly (ZMod 2) α) :=
        minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
      refine hirr_a.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd
        (minpoly.monic (Algebra.IsIntegral.isIntegral (1 : GF2 n))).ne_zero
      rw [minpoly.one (ZMod 2) (GF2 n), ← Polynomial.C_1, Polynomial.natDegree_X_sub_C,
        ← hP_mod, natDegree_polyMod2_of_monic hP_monic, hP_deg] at hle
      omega
    have hX1_cop_M : IsCoprime (Polynomial.X + (1 : Polynomial (ZMod 2))) M := by
      refine IsCoprime.prod_right fun j hj ↦ IsCoprime.symm ?_
      rw [← hmp1]
      have hirr_j : Irreducible (minpoly (ZMod 2) (t5GammaEven e l j)) :=
        minpoly.irreducible (Algebra.IsIntegral.isIntegral (t5GammaEven e l j))
      refine hirr_j.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd
        (minpoly.monic (Algebra.IsIntegral.isIntegral (1 : GF2 n))).ne_zero
      rw [minpoly.one (ZMod 2) (GF2 n), ← Polynomial.C_1, Polynomial.natDegree_X_sub_C,
        t5_natDegree_gammaEven he hl hj] at hle
      rw [Finset.mem_Icc] at hj
      dsimp only [t5DegJ] at hle
      split_ifs at hle <;> nlinarith [hj.1]
    have hX1_dvd_h : Polynomial.X + 1 ∣ h := by
      dsimp only [F] at hX1_dvd_F
      rw [← mul_assoc] at hX1_dvd_F
      exact (hX1_cop_min.mul_right hX1_cop_M).dvd_of_dvd_mul_left hX1_dvd_F
    have hdeg_X1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X]; decide),
        Polynomial.natDegree_X]
    have hX1_monic : (Polynomial.X + (1 : Polynomial (ZMod 2))).Monic := by
      rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
    have hq_monic2 : (polyMod2 q).Monic := polyMod2_monic hq_monic
    have hh_ne0 : h ≠ 0 := fun hh0 ↦ by
      rw [hh0, mul_zero] at hq_fac
      exact hq_monic2.ne_zero hq_fac
    have hle_h : 1 ≤ h.natDegree := by
      rw [← hdeg_X1]; exact Polynomial.natDegree_le_of_dvd hX1_dvd_h hh_ne0
    have hdeg_q : (t5PolyM e l).natDegree + 2 ≤ q.natDegree := by
      rw [← natDegree_polyMod2_of_monic hq_monic, hq_fac,
        Polynomial.natDegree_mul (mul_ne_zero hX1_monic.ne_zero hM_monic.ne_zero) hh_ne0,
        Polynomial.natDegree_mul hX1_monic.ne_zero hM_monic.ne_zero, hdeg_X1]
      dsimp only [M]
      omega
    omega

end

end Papers.arxiv_1101_3398
