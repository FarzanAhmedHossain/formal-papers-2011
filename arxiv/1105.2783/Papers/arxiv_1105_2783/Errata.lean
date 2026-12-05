module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhua Sun, Hui Li, Zilong Wang, Tongjiang
   Yan, "$p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho
   type", arXiv:1105.2783 (v1), https://arxiv.org/abs/1105.2783. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_1105_2783.Basic

/-!
# Formalization Notes Counterexamples

Concrete counterexamples in $\mathrm{GF}(3^2)$ ($p = 3, m = 1, n = 2$) verifying that the
`+`-sign middle terms in Lemma 1 (`main.tex:209`) and the resulting swapped `y = 1` / `y = -1`
branch formulas in Theorem 1's proof (`main.tex:264-278`) disagree with $C_d(\tau)$ under the
paper's definitions (`main.tex:185-190`).

## Source correspondence

- `main.tex`, Section 2 (`lines 185–190`), Lemma 1 (`line 209`), and
  Theorem 1 proof (`lines 264–278`).

## Formalization notes

- `Papers.arxiv_1105_2783.lemma1_plus_sign_counterexample` and
  `Papers.arxiv_1105_2783.theorem1_branch_swap_counterexample` witness the two discrepancies
  documented in `Papers/arxiv_1105_2783/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_1105_2783

private lemma exists_galoisField32_primitiveRoot :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 3)
      (_ : Fintype.card F = 3 ^ (2 * 1)) (α : F),
      IsPrimitiveRoot α (3 ^ (2 * 1) - 1) := by
  classical
  have : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ (2 * 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  have hord_g : orderOf g = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
    decide
  have hprim_u : IsPrimitiveRoot g 8 := hord_g ▸ IsPrimitiveRoot.orderOf g
  have hprim : IsPrimitiveRoot (g : GaloisField 3 2) (3 ^ (2 * 1) - 1) := by
    have h8 : 3 ^ (2 * 1) - 1 = 8 := by decide
    rw [h8]
    exact IsPrimitiveRoot.coe_units_iff.mpr hprim_u
  exact ⟨GaloisField 3 2, inferInstance, inferInstance, inferInstance, hcard,
    (g : GaloisField 3 2), hprim⟩

/-- **Formalization Note 1 counterexample (`main.tex:209`)**: In $\mathrm{GF}(3^2)$
($p = 3, m = 1, n = 2$) with $d = 3 \equiv 1 \pmod{3^1 - 1}$ ($s = 1$) and $\tau = 0$
($y = \alpha^0 = 1$), the true cross-correlation is $C_3(0) = 8$, whereas the `+`-sign equation
$x^{2s-1} + y^{p^m} x^s + y x^{s-1} + 1 = 0$ on $x^{p^m + 1} = 1$ from Lemma 1 (`main.tex:209`)
has only $N_{\text{plus}}(1) = 1$ solution ($x = -1$), predicting
$-1 + (1 - 1)\cdot 3 = -1 \ne 8$. -/
theorem lemma1_plus_sign_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 3)
      (_ : Fintype.card F = 3 ^ (2 * 1)) (α : F) (_ : IsPrimitiveRoot α (3 ^ (2 * 1) - 1)),
      let d := 3
      let s := (d - 1) / (3 ^ 1 - 1)
      let y := α ^ 0
      crossCorrelation 3 α d 0 = 8 ∧
      Set.ncard {x : F | x ^ (3 ^ 1 + 1) = 1 ∧
        x ^ (2 * s - 1) + y ^ (3 ^ 1) * x ^ s + y * x ^ (s - 1) + 1 = 0} = 1 ∧
      (-1 : ℂ) + ((1 : ℂ) - 1) * 3 ≠ crossCorrelation 3 α d 0 := by
  obtain ⟨F, hFld, hFin, hCh, hcard, α, hα⟩ := exists_galoisField32_primitiveRoot
  refine ⟨F, hFld, hFin, hCh, hcard, α, hα, ?_⟩
  dsimp only
  have hs1 : (3 - 1) / (3 ^ 1 - 1) = 1 := by decide
  rw [hs1]
  have h8 : crossCorrelation 3 α 3 0 = 8 := by
    rw [crossCorrelation_apply, FiniteField.periodicCrossCorrelation_eq_sum_traceAddChar, hcard]
    have hterm : ∀ t ∈ Finset.range (3 ^ (2 * 1) - 1),
        _root_.FiniteField.traceAddChar 3 F (α ^ (t + 0) - α ^ (3 * t)) = 1 := by
      intro t _
      have hpow : α ^ (3 * t) = (α ^ t) ^ 3 := by rw [mul_comm 3 t, pow_mul]
      rw [add_zero, hpow, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, _root_.FiniteField.traceAddChar_pow_char 3 (α ^ t)]
      have hne : _root_.FiniteField.traceAddChar 3 F (α ^ t) ≠ 0 := by
        intro h0
        have hn := _root_.FiniteField.norm_traceAddChar 3 (α ^ t)
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      exact mul_inv_cancel₀ hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    norm_num
  refine ⟨h8, ?_, ?_⟩
  · have hset : {x : F | x ^ (3 ^ 1 + 1) = 1 ∧
        x ^ (2 * 1 - 1) + (α ^ 0) ^ (3 ^ 1) * x ^ 1 + (α ^ 0) * x ^ (1 - 1) + 1 = 0} =
        {-1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, pow_zero, pow_one, one_pow, one_mul,
        Nat.sub_self, Nat.mul_one]
      have h21 : (2 - 1 : ℕ) = 1 := rfl
      rw [h21, pow_one]
      constructor
      · rintro ⟨_, hlin⟩
        have h2 : (2 : F) ≠ 0 := by
          intro h20
          have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h20)
          omega
        have h2x : (2 : F) * (x + 1) = 0 := by
          calc
            (2 : F) * (x + 1) = x + x + 1 + 1 := by ring
            _ = 0 := hlin
        have hx1 : x + 1 = 0 := (mul_eq_zero.mp h2x).resolve_left h2
        linear_combination hx1
      · rintro rfl
        refine ⟨by ring, by ring⟩
    rw [hset, Set.ncard_singleton]
  · rw [h8]
    norm_num

/-- **Formalization Note 2 counterexample (`main.tex:264-278`)**: For $p = 3, m = 1, n = 2$
($p^m + 1 = 4 \equiv 0 \pmod 4$) and Helleseth's decimation $d = (3^2 - 1)/2 + 1 = 5$ ($s = 2$),
at $y = \alpha^0 = 1$ the true root count of `nihoPoly 3 2 1` on $x^4 = 1$ is
$N(1) = 2 = (p^m + 1)/2$ (giving $C_5(0) = 2$), rather than $1 + (p^m + 1)/2 = 3$ as written in
`main.tex:266`. -/
theorem theorem1_branch_swap_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 3)
      (_ : Fintype.card F = 3 ^ (2 * 1)) (α : F) (_ : IsPrimitiveRoot α (3 ^ (2 * 1) - 1)),
      (3 ^ 1 + 1) % 4 = 0 ∧
      Set.ncard {x : F | x ^ (3 ^ 1 + 1) = 1 ∧
        (FiniteField.nihoPoly (3 ^ 1) 2 (α ^ 0)).eval x = 0} = (3 ^ 1 + 1) / 2 ∧
      (3 ^ 1 + 1) / 2 ≠ 1 + (3 ^ 1 + 1) / 2 := by
  obtain ⟨F, hFld, hFin, hCh, hcard, α, hα⟩ := exists_galoisField32_primitiveRoot
  refine ⟨F, hFld, hFin, hCh, hcard, α, hα, by decide, ?_, by decide⟩
  have hset : {x : F | x ^ (3 ^ 1 + 1) = 1 ∧
      (FiniteField.nihoPoly (3 ^ 1) 2 (α ^ 0)).eval x = 0} = {1, -1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      FiniteField.eval_nihoPoly, pow_zero, pow_one, one_pow, one_mul]
    constructor
    · rintro ⟨_, hpoly⟩
      have hfac : (x - 1) * (x + 1) * (x - 1) = 0 := by
        calc
          (x - 1) * (x + 1) * (x - 1) = x ^ (2 * 2 - 1) - x ^ 2 - x ^ (2 - 1) + 1 := by ring
          _ = 0 := hpoly
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      · left; linear_combination h3
    · rintro (rfl | rfl)
      · exact ⟨by ring, by ring⟩
      · exact ⟨by ring, by ring⟩
  rw [hset, Set.ncard_pair (neg_one_ne_one_of_odd_char (F := F) 3 ⟨1, rfl⟩).symm]
  decide

end Papers.arxiv_1105_2783
