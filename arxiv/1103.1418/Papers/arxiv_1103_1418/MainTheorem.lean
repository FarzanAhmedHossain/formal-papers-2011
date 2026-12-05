module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changjiang Zhu, "Integral Solutions to Linear Indeterminate Equation", arXiv:1103.1418v1
(2011-03-07, https://arxiv.org/abs/1103.1418v1). Original paper copyright (c) 2011
Changjiang Zhu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1103_1418.TwoVar

import Mathlib.Tactic.FinCases

/-!
# Main Theorem: All Integral Solutions to $a_1 x_1 + \cdots + a_s x_s = n$

This module establishes the solvability criterion `(1.2)`, the main parametric characterization
(`Theorem 1.1`, formula `(1.4)`), the dual parametric characterization (`Remark 2.4`), and an
explicit computable parameter-to-solution equivalence with `Matrix.rowLinearSolSet`, following
Sections 1-2 of Changjiang Zhu, *Integral Solutions to Linear Indeterminate Equation*
(`arXiv:1103.1418v1`).

## Main declarations

- `Int.isRowLinearSolvable_iff_iterGcd_dvd`: solvability criterion `(1.2)` connecting
  `Matrix.IsRowLinearSolvable a n` with `Int.iterGcd a (s - 1) ∣ n`.
- `Int.eulerLinearSol_mem_rowLinearSolSet`: every parameter vector `t : Fin (s - 1) → ℤ` yields
  a solution in `Matrix.rowLinearSolSet a n`.
- `Int.eulerLinearSol_injective`: injectivity of the parametrization `Int.eulerLinearSol a n`.
- `Int.mem_rowLinearSolSet_iff_existsUnique_eulerLinearSol`,
  `Int.mem_rowLinearSolSet_iff_exists_eulerLinearSol`: full `Theorem 1.1` characterization (1.4)
  showing that `x ∈ Matrix.rowLinearSolSet a n` if and only if `x = Int.eulerLinearSol a n t`
  for a (unique) `t : Fin (s - 1) → ℤ`.
- `Int.eulerLinearParam`, `Int.rowLinearSolEquivEulerParam`,
  `Int.rowLinearSolEquivEulerParam_apply`, `Int.rowLinearSolEquivEulerParam_symm_apply`: explicit
  computable equivalence `(Fin (s - 1) → ℤ) ≃ Matrix.rowLinearSolSet a n` with forward and inverse
  evaluation lemmas.
- `Int.dualEulerLinearSol_mem_rowLinearSolSet`,
  `Int.dualEulerLinearSol_injective`,
  `Int.mem_rowLinearSolSet_iff_existsUnique_dualEulerLinearSol`,
  `Int.mem_rowLinearSolSet_iff_exists_dualEulerLinearSol`: formalization of `Remark 2.4` via the
  second two-variable parametric family.
- `Int.eulerLinearSol_example_three_var`: concrete intended-domain joint-satisfiability check on
  `![-6, 10, -15]`.

## Source correspondence

All declarations are placed inside `namespace Papers.arxiv_1103_1418` (`Int.*`).

- `main.tex` (`arXiv:1103.1418v1`, 2011-03-07):
  - Section 1, `(1.1)`, `(1.2)`: `Int.isRowLinearSolvable_iff_iterGcd_dvd`.
  - Section 1 & Section 2, `Theorem 1.1`, `(1.4)`, `(2.12)`-`(2.20)`:
    `Int.eulerLinearSol_mem_rowLinearSolSet`, `Int.eulerLinearSol_injective`,
    `Int.mem_rowLinearSolSet_iff_existsUnique_eulerLinearSol`,
    `Int.mem_rowLinearSolSet_iff_exists_eulerLinearSol`, `Int.eulerLinearParam`,
    `Int.rowLinearSolEquivEulerParam`.
  - Section 2, `Remark 2.4`: `Int.dualEulerLinearSol_mem_rowLinearSolSet`,
    `Int.dualEulerLinearSol_injective`,
    `Int.mem_rowLinearSolSet_iff_existsUnique_dualEulerLinearSol`,
    `Int.mem_rowLinearSolSet_iff_exists_dualEulerLinearSol`.
-/

public section

namespace Papers.arxiv_1103_1418

namespace Int

section SolvabilityCriterion

/-- For `0 < s`, the integer linear equation `a ⬝ᵥ x = n` is solvable over `ℤ` if and only if
`Int.iterGcd a (s - 1)` divides `n`. -/
theorem isRowLinearSolvable_iff_iterGcd_dvd {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ) (n : ℤ) :
    Matrix.IsRowLinearSolvable a n ↔ iterGcd a (s - 1) ∣ n := by
  rw [Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd, iterGcd_last_eq_tupleGcd hs a]

end SolvabilityCriterion

section BaseAndInductiveHelpers

private lemma iterGcd_one_eq_gcd {s : ℕ} (hs : 2 ≤ s) (a : Fin s → ℤ) :
    iterGcd a 1 = (Int.gcd (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) : ℤ) := by
  have hs0 : 0 < s := by omega
  have hs1 : 1 < s := by omega
  simp only [iterGcd_succ, hs1, iterGcd_zero, hs0, ↓reduceDIte, Int.gcd_def, Int.natAbs_natCast]

private lemma iterGcd_succ_eq_gcd {m : ℕ} (a : Fin (m + 3) → ℤ) :
    iterGcd a (m + 2) =
      (Int.gcd (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
        (a (Fin.last (m + 2))) : ℤ) := by
  rw [iterGcd_succ, dite_eq_left_of_eq_true (eq_true (by omega : m + 2 < m + 3)),
    iterGcd_castSucc a (k := m + 1) (by omega)]
  rfl

private lemma iterGcd_dvd_gcd_last {m : ℕ} {a : Fin (m + 3) → ℤ} {n : ℤ}
    (hdvd : iterGcd a (m + 2) ∣ n) :
    (Int.gcd (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
      (a (Fin.last (m + 2))) : ℤ) ∣ n :=
  iterGcd_succ_eq_gcd a ▸ hdvd

private lemma reducedIterGcd_last_eq_div_gcd {m : ℕ} (a : Fin (m + 3) → ℤ) :
    let d_prev := iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1)
    d_prev / (Int.gcd d_prev (a (Fin.last (m + 2))) : ℤ) = reducedIterGcd a (m + 1) := by
  intro d_prev
  rw [reducedIterGcd_of_pos a (Nat.succ_pos m), ← iterGcd_succ_eq_gcd a,
    ← iterGcd_castSucc a (k := m + 1) (by omega)]

private lemma reducedCoeff_last_eq_div_gcd {m : ℕ} (a : Fin (m + 3) → ℤ) :
    let d_prev := iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1)
    a (Fin.last (m + 2)) / (Int.gcd d_prev (a (Fin.last (m + 2))) : ℤ) =
      reducedCoeff a (Fin.last (m + 2)) := by
  intro d_prev
  rw [reducedCoeff_of_pos a (k := Fin.last (m + 2)) (by simp), ← iterGcd_succ_eq_gcd a]
  rfl

private lemma eulerLinearSol_fin_two (a : Fin 2 → ℤ) (n : ℤ) (t : Fin 1 → ℤ) :
    eulerLinearSol a n t = ![(twoVarEulerSolA (a 0) (a 1) n (t 0)).1,
      (twoVarEulerSolA (a 0) (a 1) n (t 0)).2] := by
  ext k
  have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
  have hr0 : reducedCoeff a ⟨0, by decide⟩ = a 0 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedCoeff_zero (s := 2) le_rfl a, hd]
    rfl
  have hr1 : reducedCoeff a 1 = a 1 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedCoeff_of_pos a (k := 1) le_rfl, Fin.val_one, hd]
  have hrd0 : reducedIterGcd a 0 = a 0 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedIterGcd_zero (s := 2) (by decide), hr0]
  fin_cases k
  · change eulerLinearSol a n t 0 = (twoVarEulerSolA (a 0) (a 1) n (t 0)).1
    rw [eulerLinearSol_succ_zero (m := 1) a n t, twoVarEulerSolA_fst]
    have hp1 : eulerWeightProd a 0 1 =
        (a 0 / (Int.gcd (a 0) (a 1) : ℤ)) ^
          (Nat.totient (a 1 / (Int.gcd (a 0) (a 1) : ℤ)).natAbs - 1) := by
      rw [eulerWeightProd_succ_right a (j := 0) (k := 0) le_rfl (by decide),
        eulerWeightProd_self, one_mul, hrd0]
      exact congrArg (fun x : ℤ ↦ _ ^ (Nat.totient x.natAbs - 1)) hr1
    have hsucc0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [hd, hp1, Fin.sum_univ_one, hsucc0, hr1]
    simp only [Fin.val_zero, eulerWeightProd_self, mul_one]
  · change eulerLinearSol a n t 1 = (twoVarEulerSolA (a 0) (a 1) n (t 0)).2
    rw [eulerLinearSol_succ_of_pos (m := 1) a n t (k := 1) le_rfl, twoVarEulerSolA_snd]
    have hf1 : eulerCongruenceFactor a 1 =
        1 - (a 0 / (Int.gcd (a 0) (a 1) : ℤ)) ^
          Nat.totient (a 1 / (Int.gcd (a 0) (a 1) : ℤ)).natAbs := by
      rw [eulerCongruenceFactor_def]
      change 1 - reducedIterGcd a 0 ^ Nat.totient (reducedCoeff a 1).natAbs = _
      rw [hrd0, hr1]
    change (n / iterGcd a 1) * (eulerCongruenceFactor a 1 / reducedCoeff a 1) *
        eulerWeightProd a 1 1 - reducedIterGcd a 0 * t 0 + _ = _
    rw [hd, hf1, hr1, eulerWeightProd_self, mul_one, hrd0, Fin.sum_univ_one]
    have hnot : ¬ (1 ≤ (0 : Fin 1).val) := by decide
    simp only [hnot, ↓reduceIte, add_zero]

private lemma dualEulerLinearSol_fin_two (a : Fin 2 → ℤ) (n : ℤ) (t : Fin 1 → ℤ) :
    dualEulerLinearSol a n t = ![(twoVarEulerSolB (a 0) (a 1) n (t 0)).1,
      (twoVarEulerSolB (a 0) (a 1) n (t 0)).2] := by
  ext k
  have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
  have hr0 : reducedCoeff a ⟨0, by decide⟩ = a 0 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedCoeff_zero (s := 2) le_rfl a, hd]
    rfl
  have hr1 : reducedCoeff a 1 = a 1 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedCoeff_of_pos a (k := 1) le_rfl, Fin.val_one, hd]
  have hrd0 : reducedIterGcd a 0 = a 0 / (Int.gcd (a 0) (a 1) : ℤ) := by
    rw [reducedIterGcd_zero (s := 2) (by decide), hr0]
  fin_cases k
  · change dualEulerLinearSol a n t 0 = (twoVarEulerSolB (a 0) (a 1) n (t 0)).1
    rw [dualEulerLinearSol_succ_zero (m := 1) a n t, twoVarEulerSolB_fst]
    have hp1 : dualEulerWeightProd a 0 1 =
        (1 - (a 1 / (Int.gcd (a 0) (a 1) : ℤ)) ^
          Nat.totient (a 0 / (Int.gcd (a 0) (a 1) : ℤ)).natAbs) /
          (a 0 / (Int.gcd (a 0) (a 1) : ℤ)) := by
      rw [dualEulerWeightProd_succ_right a (j := 0) (k := 0) le_rfl, dualEulerWeightProd_self,
        one_mul, dualEulerQuot_def, dualEulerCongruenceFactor_def,
        dite_eq_left_of_eq_true (eq_true (by decide : 0 + 1 < 2)), hrd0]
      exact congrArg (fun x : ℤ ↦ (1 - x ^ _) / _) hr1
    have hsucc0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [hd, hp1, Fin.sum_univ_one, hsucc0, hr1]
    simp only [Fin.val_zero, dualEulerWeightProd_self, mul_one]
  · change dualEulerLinearSol a n t 1 = (twoVarEulerSolB (a 0) (a 1) n (t 0)).2
    rw [dualEulerLinearSol_succ_of_pos (m := 1) a n t (k := 1) le_rfl, twoVarEulerSolB_snd]
    change reducedCoeff a 1 ^ (Nat.totient (reducedIterGcd a 0).natAbs - 1) *
        ((n / iterGcd a 1) * dualEulerWeightProd a 1 1 - _) + reducedIterGcd a 0 * t 0 = _
    rw [hd, hr1, hrd0, dualEulerWeightProd_self, mul_one, Fin.sum_univ_one]
    have hnot : ¬ ((1 : Fin 2).val ≤ (0 : Fin 1).val) := by decide
    simp only [hnot, ↓reduceIte, sub_zero]
    ring

private lemma eulerLinearSol_snoc_castSucc {m : ℕ} {a : Fin (m + 3) → ℤ} (ha : ∀ i, a i ≠ 0)
    (n : ℤ) (t' : Fin (m + 1) → ℤ) (t_last : ℤ) (k : Fin (m + 2)) :
    eulerLinearSol a n (Fin.snoc t' t_last) k.castSucc =
      eulerLinearSol (fun i : Fin (m + 2) ↦ a i.castSucc)
        (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1) *
          (twoVarEulerSolA (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
            (a (Fin.last (m + 2))) n t_last).1) t' k := by
  let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
  let d_prev := iterGcd a' (m + 1)
  let y := (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n t_last).1
  have hm_pos : 0 < m + 2 := by omega
  have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
  have hd_prev_ne : d_prev ≠ 0 := (iterGcd_pos hm_pos ha' (m + 1)).ne'
  have hy_eq : y = (n / iterGcd a (m + 2)) *
      reducedIterGcd a (m + 1) ^ (Nat.totient (reducedCoeff a (Fin.last (m + 2))).natAbs - 1) +
      reducedCoeff a (Fin.last (m + 2)) * t_last := by
    dsimp only [y]
    rw [twoVarEulerSolA_fst, ← iterGcd_succ_eq_gcd a, iterGcd_succ_eq_gcd a,
      reducedIterGcd_last_eq_div_gcd a, reducedCoeff_last_eq_div_gcd a]
  have hy_div : (d_prev * y) / d_prev = y := Int.mul_ediv_cancel_left y hd_prev_ne
  have hcoeff_last : reducedCoeff a (Fin.last (m + 1)).succ =
      reducedCoeff a (Fin.last (m + 2)) := by
    rw [Fin.succ_last]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hcast0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    rw [hcast0, eulerLinearSol_succ_zero (m := m + 2) a n (Fin.snoc t' t_last),
      eulerLinearSol_succ_zero (m := m + 1) a' (d_prev * y) t']
    change (n / iterGcd a (m + 2)) * eulerWeightProd a 0 (m + 2) + _ =
      ((d_prev * y) / d_prev) * eulerWeightProd a' 0 (m + 1) + _
    rw [hy_div, Fin.sum_univ_castSucc (n := m + 1), Fin.snoc_last]
    have hprod_step : eulerWeightProd a 0 (m + 2) =
        eulerWeightProd a' 0 (m + 1) *
          reducedIterGcd a (m + 1) ^
            (Nat.totient (reducedCoeff a (Fin.last (m + 2))).natAbs - 1) := by
      rw [eulerWeightProd_succ_right a (j := 0) (k := m + 1) (Nat.zero_le _) (by omega),
        eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl]
      rfl
    have hprod_last : eulerWeightProd a 0 (Fin.last (m + 1)).val =
        eulerWeightProd a' 0 (m + 1) := by
      rw [Fin.val_last]
      exact (eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl).symm
    have hsum_cast :
        ∑ r : Fin (m + 1),
            reducedCoeff a r.castSucc.succ * eulerWeightProd a 0 r.castSucc.val *
              (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r.castSucc =
          ∑ r : Fin (m + 1),
            reducedCoeff a' r.succ * eulerWeightProd a' 0 r.val * t' r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.snoc_castSucc, Fin.val_castSucc, Fin.succ_castSucc]
      have hrc : reducedCoeff a' r.succ = reducedCoeff a r.succ.castSucc :=
        reducedCoeff_castSucc (s := m + 2) (by omega) a r.succ
      have hwp : eulerWeightProd a' 0 r.val = eulerWeightProd a 0 r.val :=
        eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := r.val) (by have := r.isLt; omega)
      rw [hrc, hwp]
    rw [hprod_step, hprod_last, hcoeff_last, hsum_cast, hy_eq]
    ring
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    have hk1' : 1 ≤ k.castSucc.val := by simpa using hk1
    rw [eulerLinearSol_succ_of_pos (m := m + 2) a n (Fin.snoc t' t_last) hk1',
      eulerLinearSol_succ_of_pos (m := m + 1) a' (d_prev * y) t' hk1]
    simp only [Fin.val_castSucc]
    change (n / iterGcd a (m + 2)) *
        (eulerCongruenceFactor a k.castSucc / reducedCoeff a k.castSucc) *
        eulerWeightProd a k.val (m + 2) - _ + _ =
      ((d_prev * y) / d_prev) * (eulerCongruenceFactor a' k / reducedCoeff a' k) *
        eulerWeightProd a' k.val (m + 1) - _ + _
    have hq : eulerCongruenceFactor a k.castSucc / reducedCoeff a k.castSucc =
        eulerCongruenceFactor a' k / reducedCoeff a' k := by
      rw [eulerCongruenceFactor_castSucc (s := m + 2) (by omega) a hk1,
        reducedCoeff_castSucc (s := m + 2) (by omega) a k]
    have hrd : reducedIterGcd a (k.val - 1) = reducedIterGcd a' (k.val - 1) :=
      (reducedIterGcd_castSucc (s := m + 2) (by omega) a (i := k.val - 1)
        (by have := k.isLt; omega)).symm
    have ht_idx : (Fin.snoc (α := fun _ ↦ ℤ) t' t_last)
          ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1' k.castSucc.isLt⟩ =
        t' ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1 k.isLt⟩ := by
      have hc : (⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1 k.isLt⟩ : Fin (m + 1)).castSucc =
          ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1' k.castSucc.isLt⟩ := rfl
      rw [← hc, Fin.snoc_castSucc]
    have hprod_step : eulerWeightProd a k.val (m + 2) =
        eulerWeightProd a' k.val (m + 1) *
          reducedIterGcd a (m + 1) ^
            (Nat.totient (reducedCoeff a (Fin.last (m + 2))).natAbs - 1) := by
      rw [eulerWeightProd_succ_right a (j := k.val) (k := m + 1) (by have := k.isLt; omega)
        (by omega), eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl]
      rfl
    rw [hy_div, Fin.sum_univ_castSucc (n := m + 1), Fin.snoc_last]
    have hprod_last : eulerWeightProd a k.val (Fin.last (m + 1)).val =
        eulerWeightProd a' k.val (m + 1) := by
      rw [Fin.val_last]
      exact (eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl).symm
    have hsum_cast :
        ∑ r : Fin (m + 1),
            (if 1 ≤ r.castSucc.val then
              (reducedCoeff a r.castSucc.succ *
                  (eulerCongruenceFactor a k.castSucc / reducedCoeff a k.castSucc)) *
                eulerWeightProd a k.val r.castSucc.val *
                (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r.castSucc
            else 0) =
          ∑ r : Fin (m + 1),
            (if 1 ≤ r.val then
              (reducedCoeff a' r.succ *
                  (eulerCongruenceFactor a' k / reducedCoeff a' k)) *
                eulerWeightProd a' k.val r.val * t' r
            else 0) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.val_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc]
      split_ifs
      · have hrc : reducedCoeff a' r.succ = reducedCoeff a r.succ.castSucc :=
          reducedCoeff_castSucc (s := m + 2) (by omega) a r.succ
        have hwp : eulerWeightProd a' k.val r.val = eulerWeightProd a k.val r.val :=
          eulerWeightProd_castSucc (s := m + 2) (by omega) a (k := r.val)
            (by have := r.isLt; omega)
        rw [hrc, hwp, hq]
      · rfl
    have h1_last : 1 ≤ (Fin.last (m + 1)).val := by simp
    simp only [h1_last, ↓reduceIte]
    rw [hprod_last, hcoeff_last, hsum_cast, hprod_step, hq, hrd, ht_idx, hy_eq]
    ring

private lemma eulerLinearSol_snoc_last {m : ℕ} (a : Fin (m + 3) → ℤ)
    (n : ℤ) (t' : Fin (m + 1) → ℤ) (t_last : ℤ) :
    eulerLinearSol a n (Fin.snoc t' t_last) (Fin.last (m + 2)) =
      (twoVarEulerSolA (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
        (a (Fin.last (m + 2))) n t_last).2 := by
  have hk1 : 1 ≤ (Fin.last (m + 2)).val := by simp
  have hm2 : m + 2 - 1 = m + 1 := by omega
  rw [eulerLinearSol_succ_of_pos (m := m + 2) a n (Fin.snoc t' t_last) hk1]
  simp only [Fin.val_last]
  have hsum0 :
      ∑ r : Fin (m + 2),
        (if 1 ≤ r.val then
          (reducedCoeff a r.succ *
            (eulerCongruenceFactor a (Fin.last (m + 2)) / reducedCoeff a (Fin.last (m + 2)))) *
            eulerWeightProd a (m + 2) r.val * (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs
    · rw [eulerWeightProd_of_lt a (by have := r.isLt; omega)]
      ring
    · rfl
  have hfac : eulerCongruenceFactor a (Fin.last (m + 2)) =
      1 - reducedIterGcd a (m + 1) ^ Nat.totient (reducedCoeff a (Fin.last (m + 2))).natAbs := by
    rw [eulerCongruenceFactor_def, Fin.val_last, hm2]
  have hidx_last : (⟨m + 2 - 1, Nat.sub_lt_right_of_lt_add hk1 (Fin.last (m + 2)).isLt⟩ :
      Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp)
  rw [eulerWeightProd_self, mul_one, hidx_last, Fin.snoc_last, hsum0, add_zero, hm2, hfac]
  rw [twoVarEulerSolA_snd, ← iterGcd_succ_eq_gcd a, iterGcd_succ_eq_gcd a,
    reducedIterGcd_last_eq_div_gcd a, reducedCoeff_last_eq_div_gcd a]

private lemma dualEulerLinearSol_snoc_castSucc {m : ℕ} {a : Fin (m + 3) → ℤ}
    (ha : ∀ i, a i ≠ 0) (n : ℤ) (t' : Fin (m + 1) → ℤ) (t_last : ℤ) (k : Fin (m + 2)) :
    dualEulerLinearSol a n (Fin.snoc t' t_last) k.castSucc =
      dualEulerLinearSol (fun i : Fin (m + 2) ↦ a i.castSucc)
        (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1) *
          (twoVarEulerSolB (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
            (a (Fin.last (m + 2))) n t_last).1) t' k := by
  let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
  let d_prev := iterGcd a' (m + 1)
  let y := (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n t_last).1
  have hm_pos : 0 < m + 2 := by omega
  have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
  have hd_prev_ne : d_prev ≠ 0 := (iterGcd_pos hm_pos ha' (m + 1)).ne'
  have hy_eq : y = (n / iterGcd a (m + 2)) * dualEulerQuot a (m + 1) -
      reducedCoeff a (Fin.last (m + 2)) * t_last := by
    dsimp only [y]
    rw [twoVarEulerSolB_fst, ← iterGcd_succ_eq_gcd a, iterGcd_succ_eq_gcd a,
      reducedIterGcd_last_eq_div_gcd a, reducedCoeff_last_eq_div_gcd a, dualEulerQuot_def,
      dualEulerCongruenceFactor_def,
      dite_eq_left_of_eq_true (eq_true (by omega : m + 1 + 1 < m + 3))]
    rfl
  have hy_div : (d_prev * y) / d_prev = y := Int.mul_ediv_cancel_left y hd_prev_ne
  have hcoeff_last : reducedCoeff a (Fin.last (m + 1)).succ =
      reducedCoeff a (Fin.last (m + 2)) := by
    rw [Fin.succ_last]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hcast0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    rw [hcast0, dualEulerLinearSol_succ_zero (m := m + 2) a n (Fin.snoc t' t_last),
      dualEulerLinearSol_succ_zero (m := m + 1) a' (d_prev * y) t']
    change (n / iterGcd a (m + 2)) * dualEulerWeightProd a 0 (m + 2) - _ =
      ((d_prev * y) / d_prev) * dualEulerWeightProd a' 0 (m + 1) - _
    rw [hy_div, Fin.sum_univ_castSucc (n := m + 1), Fin.snoc_last]
    have hprod_step : dualEulerWeightProd a 0 (m + 2) =
        dualEulerWeightProd a' 0 (m + 1) * dualEulerQuot a (m + 1) := by
      rw [dualEulerWeightProd_succ_right a (j := 0) (k := m + 1) (Nat.zero_le _),
        dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl]
    have hprod_last : dualEulerWeightProd a 0 (Fin.last (m + 1)).val =
        dualEulerWeightProd a' 0 (m + 1) := by
      rw [Fin.val_last]
      exact (dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl).symm
    have hsum_cast :
        ∑ r : Fin (m + 1),
            reducedCoeff a r.castSucc.succ * dualEulerWeightProd a 0 r.castSucc.val *
              (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r.castSucc =
          ∑ r : Fin (m + 1),
            reducedCoeff a' r.succ * dualEulerWeightProd a' 0 r.val * t' r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.snoc_castSucc, Fin.val_castSucc, Fin.succ_castSucc]
      have hrc : reducedCoeff a' r.succ = reducedCoeff a r.succ.castSucc :=
        reducedCoeff_castSucc (s := m + 2) (by omega) a r.succ
      have hwp : dualEulerWeightProd a' 0 r.val = dualEulerWeightProd a 0 r.val :=
        dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := r.val)
          (by have := r.isLt; omega)
      rw [hrc, hwp]
    rw [hprod_step, hprod_last, hcoeff_last, hsum_cast, hy_eq]
    ring
  · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    have hk1' : 1 ≤ k.castSucc.val := by simpa using hk1
    rw [dualEulerLinearSol_succ_of_pos (m := m + 2) a n (Fin.snoc t' t_last) hk1',
      dualEulerLinearSol_succ_of_pos (m := m + 1) a' (d_prev * y) t' hk1]
    simp only [Fin.val_castSucc]
    change reducedCoeff a k.castSucc ^ (Nat.totient (reducedIterGcd a (k.val - 1)).natAbs - 1) *
        ((n / iterGcd a (m + 2)) * dualEulerWeightProd a k.val (m + 2) - _) + _ =
      reducedCoeff a' k ^ (Nat.totient (reducedIterGcd a' (k.val - 1)).natAbs - 1) *
        (((d_prev * y) / d_prev) * dualEulerWeightProd a' k.val (m + 1) - _) + _
    have hrc_k : reducedCoeff a' k = reducedCoeff a k.castSucc :=
      reducedCoeff_castSucc (s := m + 2) (by omega) a k
    have hrd : reducedIterGcd a (k.val - 1) = reducedIterGcd a' (k.val - 1) :=
      (reducedIterGcd_castSucc (s := m + 2) (by omega) a (i := k.val - 1)
        (by have := k.isLt; omega)).symm
    have ht_idx : (Fin.snoc (α := fun _ ↦ ℤ) t' t_last)
          ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1' k.castSucc.isLt⟩ =
        t' ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1 k.isLt⟩ := by
      have hc : (⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1 k.isLt⟩ : Fin (m + 1)).castSucc =
          ⟨k.val - 1, Nat.sub_lt_right_of_lt_add hk1' k.castSucc.isLt⟩ := rfl
      rw [← hc, Fin.snoc_castSucc]
    have hprod_step : dualEulerWeightProd a k.val (m + 2) =
        dualEulerWeightProd a' k.val (m + 1) * dualEulerQuot a (m + 1) := by
      rw [dualEulerWeightProd_succ_right a (j := k.val) (k := m + 1) (by have := k.isLt; omega),
        dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl]
    rw [hy_div, Fin.sum_univ_castSucc (n := m + 1), Fin.snoc_last]
    have hprod_last : dualEulerWeightProd a k.val (Fin.last (m + 1)).val =
        dualEulerWeightProd a' k.val (m + 1) := by
      rw [Fin.val_last]
      exact (dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := m + 1) le_rfl).symm
    have hsum_cast :
        ∑ r : Fin (m + 1),
            (if k.val ≤ r.castSucc.val then
              reducedCoeff a r.castSucc.succ *
                dualEulerWeightProd a k.val r.castSucc.val *
                (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r.castSucc
            else 0) =
          ∑ r : Fin (m + 1),
            (if k.val ≤ r.val then
              reducedCoeff a' r.succ * dualEulerWeightProd a' k.val r.val * t' r
            else 0) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.val_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc]
      split_ifs
      · have hrc : reducedCoeff a' r.succ = reducedCoeff a r.succ.castSucc :=
          reducedCoeff_castSucc (s := m + 2) (by omega) a r.succ
        have hwp : dualEulerWeightProd a' k.val r.val = dualEulerWeightProd a k.val r.val :=
          dualEulerWeightProd_castSucc (s := m + 2) (by omega) a (k := r.val)
            (by have := r.isLt; omega)
        rw [hrc, hwp]
      · rfl
    have hk_le_last : k.val ≤ (Fin.last (m + 1)).val := by have := k.isLt; simp; omega
    simp only [hk_le_last, ↓reduceIte]
    rw [hprod_last, hcoeff_last, hsum_cast, hprod_step, hrc_k, hrd, ht_idx, hy_eq]
    ring

private lemma dualEulerLinearSol_snoc_last {m : ℕ} (a : Fin (m + 3) → ℤ)
    (n : ℤ) (t' : Fin (m + 1) → ℤ) (t_last : ℤ) :
    dualEulerLinearSol a n (Fin.snoc t' t_last) (Fin.last (m + 2)) =
      (twoVarEulerSolB (iterGcd (fun i : Fin (m + 2) ↦ a i.castSucc) (m + 1))
        (a (Fin.last (m + 2))) n t_last).2 := by
  have hk1 : 1 ≤ (Fin.last (m + 2)).val := by simp
  have hm2 : m + 2 - 1 = m + 1 := by omega
  rw [dualEulerLinearSol_succ_of_pos (m := m + 2) a n (Fin.snoc t' t_last) hk1]
  simp only [Fin.val_last]
  have hsum0 :
      ∑ r : Fin (m + 2),
        (if m + 2 ≤ r.val then
          reducedCoeff a r.succ *
            dualEulerWeightProd a (m + 2) r.val * (Fin.snoc (α := fun _ ↦ ℤ) t' t_last) r
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬ (m + 2 ≤ r.val) := by have := r.isLt; omega
    simp only [hnot, ↓reduceIte]
  have hidx_last : (⟨m + 2 - 1, Nat.sub_lt_right_of_lt_add hk1 (Fin.last (m + 2)).isLt⟩ :
      Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp)
  rw [dualEulerWeightProd_self, mul_one, hsum0, sub_zero, hidx_last, Fin.snoc_last, hm2]
  rw [twoVarEulerSolB_snd, ← iterGcd_succ_eq_gcd a, iterGcd_succ_eq_gcd a,
    reducedIterGcd_last_eq_div_gcd a, reducedCoeff_last_eq_div_gcd a]
  ring

end BaseAndInductiveHelpers

section MainTheorem

private lemma eulerLinearSol_mem_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n → ∀ (t : Fin (m + 1) → ℤ),
        eulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n
  | 0, a, ha, n, hdvd, t => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    rw [Matrix.mem_rowLinearSolSet_iff, dotProduct, Fin.sum_univ_two, eulerLinearSol_fin_two]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      twoVarEulerSolA_eq (ha 1) hdvd' (t 0)
  | m + 1, a, ha, n, hdvd, t => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have hsnoc : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t) (t (Fin.last (m + 1))) = t :=
      Fin.snoc_init_self t
    let y := (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t (Fin.last (m + 1)))).1
    have hih := eulerLinearSol_mem_aux m a' ha' (d_prev * y) (dvd_mul_right d_prev y) (Fin.init t)
    rw [Matrix.mem_rowLinearSolSet_iff] at hih ⊢
    have hsum_cast : ∑ i : Fin (m + 2), a' i * eulerLinearSol a n t i.castSucc = d_prev * y := by
      calc ∑ i : Fin (m + 2), a' i * eulerLinearSol a n t i.castSucc
          = ∑ i : Fin (m + 2), a' i * eulerLinearSol a' (d_prev * y) (Fin.init t) i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hstep := eulerLinearSol_snoc_castSucc ha n (Fin.init t) (t (Fin.last (m + 1))) i
              rw [hsnoc] at hstep
              rw [hstep]
        _ = d_prev * y := hih
    have hsplit : a ⬝ᵥ eulerLinearSol a n t =
        (∑ i : Fin (m + 2), a' i * eulerLinearSol a n t i.castSucc) +
          a (Fin.last (m + 2)) * eulerLinearSol a n t (Fin.last (m + 2)) := by
      simpa [dotProduct, a'] using Fin.sum_univ_castSucc
        (fun i : Fin (m + 3) ↦ a i * eulerLinearSol a n t i)
    have hlast := eulerLinearSol_snoc_last a n (Fin.init t) (t (Fin.last (m + 1)))
    rw [hsnoc] at hlast
    rw [hsplit, hsum_cast, hlast]
    exact twoVarEulerSolA_eq (ha (Fin.last (m + 2))) (iterGcd_dvd_gcd_last hdvd)
      (t (Fin.last (m + 1)))

private lemma eulerLinearSol_injective_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n →
        Function.Injective (eulerLinearSol a n)
  | 0, a, ha, n, hdvd, t₁, t₂, heq => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    have hsol := twoVarEulerSolA_eq (ha 1) hdvd' (t₁ 0)
    obtain ⟨_, _, huniq⟩ := (twoVar_sol_iff_existsUnique_twoVarEulerSolA (ha 1) hdvd').mp hsol
    have hpair2 : twoVarEulerSolA (a 0) (a 1) n (t₁ 0) =
        twoVarEulerSolA (a 0) (a 1) n (t₂ 0) := by
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      rw [eulerLinearSol_fin_two, eulerLinearSol_fin_two] at h0 h1
      exact Prod.ext h0 h1
    have ht0 : t₁ 0 = t₂ 0 := (huniq (t₁ 0) rfl).trans (huniq (t₂ 0) hpair2).symm
    ext k
    fin_cases k
    exact ht0
  | m + 1, a, ha, n, hdvd, t₁, t₂, heq => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have hd_prev_ne : d_prev ≠ 0 := (iterGcd_pos (by omega) ha' (m + 1)).ne'
    have ht₁ : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t₁) (t₁ (Fin.last (m + 1))) = t₁ :=
      Fin.snoc_init_self t₁
    have ht₂ : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t₂) (t₂ (Fin.last (m + 1))) = t₂ :=
      Fin.snoc_init_self t₂
    let y₁ := (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t₁ (Fin.last (m + 1)))).1
    let y₂ := (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1)))).1
    have hz_eq : (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t₁ (Fin.last (m + 1)))).2 =
        (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1)))).2 := by
      have hlast := congrFun heq (Fin.last (m + 2))
      have hl₁ := eulerLinearSol_snoc_last a n (Fin.init t₁) (t₁ (Fin.last (m + 1)))
      have hl₂ := eulerLinearSol_snoc_last a n (Fin.init t₂) (t₂ (Fin.last (m + 1)))
      rw [ht₁] at hl₁
      rw [ht₂] at hl₂
      rw [hl₁, hl₂] at hlast
      exact hlast
    have hmem₁ := eulerLinearSol_mem_aux m a' ha' (d_prev * y₁) (dvd_mul_right d_prev y₁)
      (Fin.init t₁)
    have hmem₂ := eulerLinearSol_mem_aux m a' ha' (d_prev * y₂) (dvd_mul_right d_prev y₂)
      (Fin.init t₂)
    rw [Matrix.mem_rowLinearSolSet_iff] at hmem₁ hmem₂
    have hy_eq : y₁ = y₂ := by
      have hsum_eq :
          ∑ i : Fin (m + 2), a' i * eulerLinearSol a' (d_prev * y₁) (Fin.init t₁) i =
            ∑ i : Fin (m + 2), a' i * eulerLinearSol a' (d_prev * y₂) (Fin.init t₂) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk := congrFun heq i.castSucc
        have hs₁ := eulerLinearSol_snoc_castSucc ha n (Fin.init t₁) (t₁ (Fin.last (m + 1))) i
        have hs₂ := eulerLinearSol_snoc_castSucc ha n (Fin.init t₂) (t₂ (Fin.last (m + 1))) i
        rw [ht₁] at hs₁
        rw [ht₂] at hs₂
        rw [hs₁, hs₂] at hk
        exact congrArg (a' i * ·) hk
      have hmul : d_prev * y₁ = d_prev * y₂ := by
        change a' ⬝ᵥ eulerLinearSol a' (d_prev * y₁) (Fin.init t₁) =
          a' ⬝ᵥ eulerLinearSol a' (d_prev * y₂) (Fin.init t₂) at hsum_eq
        rw [hmem₁, hmem₂] at hsum_eq
        exact hsum_eq
      exact mul_left_cancel₀ hd_prev_ne hmul
    have hdvd_last := iterGcd_dvd_gcd_last hdvd
    have hsol := twoVarEulerSolA_eq (ha (Fin.last (m + 2))) hdvd_last (t₁ (Fin.last (m + 1)))
    obtain ⟨_, _, huniq⟩ :=
      (twoVar_sol_iff_existsUnique_twoVarEulerSolA (ha (Fin.last (m + 2))) hdvd_last).mp hsol
    have hpair2 : (y₁, (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n
        (t₁ (Fin.last (m + 1)))).2) =
        twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1))) :=
      Prod.ext hy_eq hz_eq
    have ht_last : t₁ (Fin.last (m + 1)) = t₂ (Fin.last (m + 1)) :=
      (huniq _ rfl).trans (huniq _ hpair2).symm
    have hinit : Fin.init t₁ = Fin.init t₂ := by
      apply eulerLinearSol_injective_aux m a' ha' (d_prev * y₁) (dvd_mul_right d_prev y₁)
      ext k
      have hk := congrFun heq k.castSucc
      have hs₁ := eulerLinearSol_snoc_castSucc ha n (Fin.init t₁) (t₁ (Fin.last (m + 1))) k
      have hs₂ := eulerLinearSol_snoc_castSucc ha n (Fin.init t₂) (t₂ (Fin.last (m + 1))) k
      rw [ht₁] at hs₁
      rw [ht₂] at hs₂
      rw [hs₁, hs₂] at hk
      change eulerLinearSol a' (d_prev * y₁) (Fin.init t₁) k =
        eulerLinearSol a' (d_prev * y₂) (Fin.init t₂) k at hk
      rw [show y₂ = y₁ from hy_eq.symm] at hk
      exact hk
    rw [← ht₁, ← ht₂, hinit, ht_last]

/-- Computable back-substitution parameter extractor recovering `t : Fin (s - 1) → ℤ` from any
candidate solution `x : Fin s → ℤ` of `a ⬝ᵥ x = n`. -/
@[expose] def eulerLinearParam :
    {s : ℕ} → (a : Fin s → ℤ) → (n : ℤ) → (Fin s → ℤ) → (Fin (s - 1) → ℤ)
  | 0, _, _, _ => fun i ↦ Fin.elim0 i
  | 1, _, _, _ => fun i ↦ Fin.elim0 i
  | 2, a, n, x =>
    let d : ℤ := (Int.gcd (a 0) (a 1) : ℤ)
    let b₀ := a 1 / d
    let c₀ := n / d
    let a₀ := a 0 / d
    fun _ ↦ (x 0 - c₀ * a₀ ^ (Nat.totient b₀.natAbs - 1)) / b₀
  | m + 3, a, n, x =>
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    let d_prev := iterGcd a' (m + 1)
    let d : ℤ := (Int.gcd d_prev (a (Fin.last (m + 2))) : ℤ)
    let d_bar := d_prev / d
    let a_bar := a (Fin.last (m + 2)) / d
    let n₁ := n / d
    let t_last :=
      (n₁ * ((1 - d_bar ^ Nat.totient a_bar.natAbs) / a_bar) - x (Fin.last (m + 2))) / d_bar
    let sum_prev := n - a (Fin.last (m + 2)) * x (Fin.last (m + 2))
    Fin.snoc (eulerLinearParam a' sum_prev (fun i ↦ x i.castSucc)) t_last

/-- Definitional base-case expansion of `Int.eulerLinearParam` on `Fin 2`. -/
theorem eulerLinearParam_fin_two (a : Fin 2 → ℤ) (n : ℤ) (x : Fin 2 → ℤ) :
    eulerLinearParam a n x =
      fun _ ↦ (x 0 - (n / (Int.gcd (a 0) (a 1) : ℤ)) *
        (a 0 / (Int.gcd (a 0) (a 1) : ℤ)) ^
          (Nat.totient (a 1 / (Int.gcd (a 0) (a 1) : ℤ)).natAbs - 1)) /
        (a 1 / (Int.gcd (a 0) (a 1) : ℤ)) := rfl

/-- Definitional step expansion of `Int.eulerLinearParam` on `Fin (m + 3)`. -/
theorem eulerLinearParam_succ_three {m : ℕ} (a : Fin (m + 3) → ℤ) (n : ℤ) (x : Fin (m + 3) → ℤ) :
    eulerLinearParam a n x =
      let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
      let d_prev := iterGcd a' (m + 1)
      let d : ℤ := (Int.gcd d_prev (a (Fin.last (m + 2))) : ℤ)
      let d_bar := d_prev / d
      let a_bar := a (Fin.last (m + 2)) / d
      let n₁ := n / d
      let t_last :=
        (n₁ * ((1 - d_bar ^ Nat.totient a_bar.natAbs) / a_bar) - x (Fin.last (m + 2))) / d_bar
      let sum_prev := n - a (Fin.last (m + 2)) * x (Fin.last (m + 2))
      Fin.snoc (n := m + 1) (α := fun _ ↦ ℤ)
        (eulerLinearParam a' sum_prev (fun i ↦ x i.castSucc)) t_last := rfl

private lemma eulerLinearSol_eulerLinearParam_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n → ∀ (x : Fin (m + 2) → ℤ),
        x ∈ Matrix.rowLinearSolSet a n →
          eulerLinearSol a n (eulerLinearParam a n x) = x
  | 0, a, ha, n, hdvd, x, hx => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    rw [Matrix.mem_rowLinearSolSet_iff, dotProduct, Fin.sum_univ_two] at hx
    obtain ⟨t0, ht0⟩ := (twoVar_sol_iff_twoVarEulerSolA (ha 1) hdvd').mp hx
    have hx0 : x 0 = (twoVarEulerSolA (a 0) (a 1) n t0).1 := congrArg Prod.fst ht0
    have hx1 : x 1 = (twoVarEulerSolA (a 0) (a 1) n t0).2 := congrArg Prod.snd ht0
    have hb0_ne : a 1 / (Int.gcd (a 0) (a 1) : ℤ) ≠ 0 := by
      have hmul : (Int.gcd (a 0) (a 1) : ℤ) * (a 1 / (Int.gcd (a 0) (a 1) : ℤ)) = a 1 :=
        Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
      intro h0
      rw [h0, mul_zero] at hmul
      exact ha 1 hmul.symm
    have hparam : eulerLinearParam a n x 0 = t0 := by
      rw [eulerLinearParam_fin_two, hx0, twoVarEulerSolA_fst, add_sub_cancel_left,
        Int.mul_ediv_cancel_left _ hb0_ne]
    rw [eulerLinearSol_fin_two, hparam]
    ext k
    fin_cases k
    · exact hx0.symm
    · exact hx1.symm
  | m + 1, a, ha, n, hdvd, x, hx => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have hd_prev_ne : d_prev ≠ 0 := (iterGcd_pos (by omega) ha' (m + 1)).ne'
    have hdvd_sum : d_prev ∣ ∑ i : Fin (m + 2), a' i * x i.castSucc :=
      Finset.dvd_sum fun i _ ↦ (iterGcd_dvd_coeff a' (Nat.le_of_lt_succ i.isLt)).mul_right _
    have hdot_split : a ⬝ᵥ x = (∑ i : Fin (m + 2), a' i * x i.castSucc) +
        a (Fin.last (m + 2)) * x (Fin.last (m + 2)) := by
      simpa [dotProduct, a'] using Fin.sum_univ_castSucc (fun i : Fin (m + 3) ↦ a i * x i)
    rw [Matrix.mem_rowLinearSolSet_iff, hdot_split] at hx
    obtain ⟨y, hy⟩ := hdvd_sum
    have htwo : d_prev * y + a (Fin.last (m + 2)) * x (Fin.last (m + 2)) = n := by linarith
    obtain ⟨t_last, ht_last⟩ :=
      (twoVar_sol_iff_twoVarEulerSolA (ha (Fin.last (m + 2))) (iterGcd_dvd_gcd_last hdvd)).mp htwo
    have hy_fst : (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n t_last).1 = y :=
      (congrArg Prod.fst ht_last).symm
    have hz_snd : (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n t_last).2 =
        x (Fin.last (m + 2)) := (congrArg Prod.snd ht_last).symm
    let d : ℤ := (Int.gcd d_prev (a (Fin.last (m + 2))) : ℤ)
    have hdbar_ne : d_prev / d ≠ 0 := by
      have hmul : d * (d_prev / d) = d_prev := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
      intro h0
      rw [h0, mul_zero] at hmul
      exact hd_prev_ne hmul.symm
    have ht_last_eq :
        ((n / d) * ((1 - (d_prev / d) ^ Nat.totient (a (Fin.last (m + 2)) / d).natAbs) /
          (a (Fin.last (m + 2)) / d)) - x (Fin.last (m + 2))) / (d_prev / d) = t_last := by
      have hz_exp : x (Fin.last (m + 2)) =
          (n / d) * ((1 - (d_prev / d) ^ Nat.totient (a (Fin.last (m + 2)) / d).natAbs) /
            (a (Fin.last (m + 2)) / d)) - (d_prev / d) * t_last := by
        simpa only [twoVarEulerSolA_snd] using hz_snd.symm
      rw [hz_exp, sub_sub_cancel, Int.mul_ediv_cancel_left _ hdbar_ne]
    have hsum_prev : n - a (Fin.last (m + 2)) * x (Fin.last (m + 2)) = d_prev * y := by linarith
    have hx'_mem : (fun i : Fin (m + 2) ↦ x i.castSucc) ∈
        Matrix.rowLinearSolSet a' (d_prev * y) := by
      rw [Matrix.mem_rowLinearSolSet_iff]
      exact hy
    have hih := eulerLinearSol_eulerLinearParam_aux m a' ha' (d_prev * y)
      (dvd_mul_right d_prev y) (fun i ↦ x i.castSucc) hx'_mem
    have hparam_decomp : eulerLinearParam a n x =
        Fin.snoc (n := m + 1) (α := fun _ ↦ ℤ)
          (eulerLinearParam a' (d_prev * y) (fun i ↦ x i.castSucc)) t_last := by
      rw [eulerLinearParam_succ_three]
      dsimp only
      rw [hsum_prev, ht_last_eq]
    rw [hparam_decomp]
    ext k
    cases k using Fin.lastCases with
    | cast k0 =>
      have hk0 := eulerLinearSol_snoc_castSucc ha n
        (eulerLinearParam a' (d_prev * y) (fun i ↦ x i.castSucc)) t_last k0
      change eulerLinearSol a n _ k0.castSucc =
        eulerLinearSol a' (d_prev * (twoVarEulerSolA d_prev (a (Fin.last (m + 2))) n t_last).1)
          _ k0 at hk0
      rw [hy_fst] at hk0
      rw [hk0]
      exact congrFun hih k0
    | last =>
      rw [eulerLinearSol_snoc_last a n
        (eulerLinearParam a' (d_prev * y) (fun i ↦ x i.castSucc)) t_last, hz_snd]

/-- Soundness of `Int.eulerLinearSol`: when `2 ≤ s`, all coefficients `a i` are nonzero, and
`Int.iterGcd a (s - 1) ∣ n`, every parameter vector `t : Fin (s - 1) → ℤ` gives an integer
solution `Int.eulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n`. -/
theorem eulerLinearSol_mem_rowLinearSolSet {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (t : Fin (s - 1) → ℤ) :
    eulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  exact eulerLinearSol_mem_aux m a ha n hdvd t

/-- Injectivity of the Euler parametrization `Int.eulerLinearSol a n` when `2 ≤ s`, all
coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`. -/
theorem eulerLinearSol_injective {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ} (ha : ∀ i, a i ≠ 0)
    {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) :
    Function.Injective (eulerLinearSol a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  exact eulerLinearSol_injective_aux m a ha n hdvd

/-- Right-inverse property of `Int.eulerLinearParam`: for every solution
`hx : x ∈ Matrix.rowLinearSolSet a n`, `Int.eulerLinearSol a n (Int.eulerLinearParam a n x) = x`. -/
theorem eulerLinearSol_eulerLinearParam {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) {x : Fin s → ℤ}
    (hx : x ∈ Matrix.rowLinearSolSet a n) :
    eulerLinearSol a n (eulerLinearParam a n x) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  exact eulerLinearSol_eulerLinearParam_aux m a ha n hdvd x hx

/-- Left-inverse property of `Int.eulerLinearParam`: recovering parameters from
`Int.eulerLinearSol a n t` returns `t`. -/
@[simp]
theorem eulerLinearParam_eulerLinearSol {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (t : Fin (s - 1) → ℤ) :
    eulerLinearParam a n (eulerLinearSol a n t) = t :=
  eulerLinearSol_injective hs ha hdvd
    (eulerLinearSol_eulerLinearParam hs ha hdvd (eulerLinearSol_mem_rowLinearSolSet hs ha hdvd t))

/-- Unique-parameter Euler-totient characterization of `Matrix.rowLinearSolSet a n`: when `2 ≤ s`,
all coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`, a vector `x : Fin s → ℤ`
satisfies `a ⬝ᵥ x = n` if and only if there exists a unique `t : Fin (s - 1) → ℤ` such that
`x = Int.eulerLinearSol a n t`. -/
theorem mem_rowLinearSolSet_iff_existsUnique_eulerLinearSol {s : ℕ} (hs : 2 ≤ s)
    {a : Fin s → ℤ} (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n)
    (x : Fin s → ℤ) :
    x ∈ Matrix.rowLinearSolSet a n ↔ ∃! t : Fin (s - 1) → ℤ, x = eulerLinearSol a n t := by
  constructor
  · intro hx
    refine ⟨eulerLinearParam a n x, (eulerLinearSol_eulerLinearParam hs ha hdvd hx).symm,
      fun t' ht' ↦ ?_⟩
    exact eulerLinearSol_injective hs ha hdvd
      (ht'.symm.trans (eulerLinearSol_eulerLinearParam hs ha hdvd hx).symm)
  · rintro ⟨t, rfl, -⟩
    exact eulerLinearSol_mem_rowLinearSolSet hs ha hdvd t

/-- Complete Euler-totient parametric characterization of `Matrix.rowLinearSolSet a n`: when
`2 ≤ s`, all coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`, a vector
`x : Fin s → ℤ` satisfies `a ⬝ᵥ x = n` if and only if `x = Int.eulerLinearSol a n t` for some
`t : Fin (s - 1) → ℤ`. -/
theorem mem_rowLinearSolSet_iff_exists_eulerLinearSol {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (x : Fin s → ℤ) :
    x ∈ Matrix.rowLinearSolSet a n ↔ ∃ t : Fin (s - 1) → ℤ, x = eulerLinearSol a n t := by
  constructor
  · intro hx
    exact ⟨eulerLinearParam a n x, (eulerLinearSol_eulerLinearParam hs ha hdvd hx).symm⟩
  · rintro ⟨t, rfl⟩
    exact eulerLinearSol_mem_rowLinearSolSet hs ha hdvd t

/-- Explicit computable equivalence `(Fin (s - 1) → ℤ) ≃ Matrix.rowLinearSolSet a n` pairing
`Int.eulerLinearSol a n` with `Int.eulerLinearParam a n`. -/
@[expose] def rowLinearSolEquivEulerParam {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) :
    (Fin (s - 1) → ℤ) ≃ Matrix.rowLinearSolSet a n where
  toFun t := ⟨eulerLinearSol a n t, eulerLinearSol_mem_rowLinearSolSet hs ha hdvd t⟩
  invFun x := eulerLinearParam a n x.1
  left_inv t := eulerLinearParam_eulerLinearSol hs ha hdvd t
  right_inv x := Subtype.ext (eulerLinearSol_eulerLinearParam hs ha hdvd x.2)

/-- Forward evaluation of `Int.rowLinearSolEquivEulerParam`. -/
@[simp]
theorem rowLinearSolEquivEulerParam_apply {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (t : Fin (s - 1) → ℤ) :
    (rowLinearSolEquivEulerParam hs ha hdvd t : Fin s → ℤ) = eulerLinearSol a n t := rfl

/-- Inverse evaluation of `Int.rowLinearSolEquivEulerParam`. -/
@[simp]
theorem rowLinearSolEquivEulerParam_symm_apply {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n)
    (x : Matrix.rowLinearSolSet a n) :
    (rowLinearSolEquivEulerParam hs ha hdvd).symm x = eulerLinearParam a n x.1 := rfl

end MainTheorem

section DualParametrization

private lemma dualEulerLinearSol_mem_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n → ∀ (t : Fin (m + 1) → ℤ),
        dualEulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n
  | 0, a, ha, n, hdvd, t => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    rw [Matrix.mem_rowLinearSolSet_iff, dotProduct, Fin.sum_univ_two, dualEulerLinearSol_fin_two]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      twoVarEulerSolB_eq (ha 0) hdvd' (t 0)
  | m + 1, a, ha, n, hdvd, t => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have hsnoc : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t) (t (Fin.last (m + 1))) = t :=
      Fin.snoc_init_self t
    let y := (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t (Fin.last (m + 1)))).1
    have hih := dualEulerLinearSol_mem_aux m a' ha' (d_prev * y) (dvd_mul_right d_prev y)
      (Fin.init t)
    rw [Matrix.mem_rowLinearSolSet_iff] at hih ⊢
    have hsum_cast :
        ∑ i : Fin (m + 2), a' i * dualEulerLinearSol a n t i.castSucc = d_prev * y := by
      calc ∑ i : Fin (m + 2), a' i * dualEulerLinearSol a n t i.castSucc
          = ∑ i : Fin (m + 2), a' i * dualEulerLinearSol a' (d_prev * y) (Fin.init t) i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hstep :=
                dualEulerLinearSol_snoc_castSucc ha n (Fin.init t) (t (Fin.last (m + 1))) i
              rw [hsnoc] at hstep
              rw [hstep]
        _ = d_prev * y := hih
    have hsplit : a ⬝ᵥ dualEulerLinearSol a n t =
        (∑ i : Fin (m + 2), a' i * dualEulerLinearSol a n t i.castSucc) +
          a (Fin.last (m + 2)) * dualEulerLinearSol a n t (Fin.last (m + 2)) := by
      simpa [dotProduct, a'] using Fin.sum_univ_castSucc
        (fun i : Fin (m + 3) ↦ a i * dualEulerLinearSol a n t i)
    have hlast := dualEulerLinearSol_snoc_last a n (Fin.init t) (t (Fin.last (m + 1)))
    rw [hsnoc] at hlast
    rw [hsplit, hsum_cast, hlast]
    exact twoVarEulerSolB_eq (iterGcd_pos (by omega) ha' (m + 1)).ne'
      (iterGcd_dvd_gcd_last hdvd) (t (Fin.last (m + 1)))

private lemma dualEulerLinearSol_injective_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n →
        Function.Injective (dualEulerLinearSol a n)
  | 0, a, ha, n, hdvd, t₁, t₂, heq => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    have hsol := twoVarEulerSolB_eq (ha 0) hdvd' (t₁ 0)
    obtain ⟨_, _, huniq⟩ := (twoVar_sol_iff_existsUnique_twoVarEulerSolB (ha 0) hdvd').mp hsol
    have hpair2 : twoVarEulerSolB (a 0) (a 1) n (t₁ 0) =
        twoVarEulerSolB (a 0) (a 1) n (t₂ 0) := by
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      rw [dualEulerLinearSol_fin_two, dualEulerLinearSol_fin_two] at h0 h1
      exact Prod.ext h0 h1
    have ht0 : t₁ 0 = t₂ 0 := (huniq (t₁ 0) rfl).trans (huniq (t₂ 0) hpair2).symm
    ext k
    fin_cases k
    exact ht0
  | m + 1, a, ha, n, hdvd, t₁, t₂, heq => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have ht₁ : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t₁) (t₁ (Fin.last (m + 1))) = t₁ :=
      Fin.snoc_init_self t₁
    have ht₂ : Fin.snoc (α := fun _ ↦ ℤ) (Fin.init t₂) (t₂ (Fin.last (m + 1))) = t₂ :=
      Fin.snoc_init_self t₂
    let y₁ := (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t₁ (Fin.last (m + 1)))).1
    let y₂ := (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1)))).1
    have hz_eq : (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t₁ (Fin.last (m + 1)))).2 =
        (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1)))).2 := by
      have hlast := congrFun heq (Fin.last (m + 2))
      have hl₁ := dualEulerLinearSol_snoc_last a n (Fin.init t₁) (t₁ (Fin.last (m + 1)))
      have hl₂ := dualEulerLinearSol_snoc_last a n (Fin.init t₂) (t₂ (Fin.last (m + 1)))
      rw [ht₁] at hl₁
      rw [ht₂] at hl₂
      rw [hl₁, hl₂] at hlast
      exact hlast
    have hmem₁ := dualEulerLinearSol_mem_aux m a' ha' (d_prev * y₁) (dvd_mul_right d_prev y₁)
      (Fin.init t₁)
    have hmem₂ := dualEulerLinearSol_mem_aux m a' ha' (d_prev * y₂) (dvd_mul_right d_prev y₂)
      (Fin.init t₂)
    rw [Matrix.mem_rowLinearSolSet_iff] at hmem₁ hmem₂
    have hd_prev_ne : d_prev ≠ 0 := (iterGcd_pos (by omega) ha' (m + 1)).ne'
    have hy_eq : y₁ = y₂ := by
      have hsum_eq :
          ∑ i : Fin (m + 2), a' i * dualEulerLinearSol a' (d_prev * y₁) (Fin.init t₁) i =
            ∑ i : Fin (m + 2), a' i * dualEulerLinearSol a' (d_prev * y₂) (Fin.init t₂) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk := congrFun heq i.castSucc
        have hs₁ :=
          dualEulerLinearSol_snoc_castSucc ha n (Fin.init t₁) (t₁ (Fin.last (m + 1))) i
        have hs₂ :=
          dualEulerLinearSol_snoc_castSucc ha n (Fin.init t₂) (t₂ (Fin.last (m + 1))) i
        rw [ht₁] at hs₁
        rw [ht₂] at hs₂
        rw [hs₁, hs₂] at hk
        exact congrArg (a' i * ·) hk
      have hmul : d_prev * y₁ = d_prev * y₂ := by
        change a' ⬝ᵥ dualEulerLinearSol a' (d_prev * y₁) (Fin.init t₁) =
          a' ⬝ᵥ dualEulerLinearSol a' (d_prev * y₂) (Fin.init t₂) at hsum_eq
        rw [hmem₁, hmem₂] at hsum_eq
        exact hsum_eq
      exact mul_left_cancel₀ hd_prev_ne hmul
    have hdvd_last := iterGcd_dvd_gcd_last hdvd
    have hsol := twoVarEulerSolB_eq hd_prev_ne hdvd_last (t₁ (Fin.last (m + 1)))
    obtain ⟨_, _, huniq⟩ :=
      (twoVar_sol_iff_existsUnique_twoVarEulerSolB hd_prev_ne hdvd_last).mp hsol
    have hpair2 : (y₁, (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n
        (t₁ (Fin.last (m + 1)))).2) =
        twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n (t₂ (Fin.last (m + 1))) :=
      Prod.ext hy_eq hz_eq
    have ht_last : t₁ (Fin.last (m + 1)) = t₂ (Fin.last (m + 1)) :=
      (huniq _ rfl).trans (huniq _ hpair2).symm
    have hinit : Fin.init t₁ = Fin.init t₂ := by
      apply dualEulerLinearSol_injective_aux m a' ha' (d_prev * y₁) (dvd_mul_right d_prev y₁)
      ext k
      have hk := congrFun heq k.castSucc
      have hs₁ :=
        dualEulerLinearSol_snoc_castSucc ha n (Fin.init t₁) (t₁ (Fin.last (m + 1))) k
      have hs₂ :=
        dualEulerLinearSol_snoc_castSucc ha n (Fin.init t₂) (t₂ (Fin.last (m + 1))) k
      rw [ht₁] at hs₁
      rw [ht₂] at hs₂
      rw [hs₁, hs₂] at hk
      change dualEulerLinearSol a' (d_prev * y₁) (Fin.init t₁) k =
        dualEulerLinearSol a' (d_prev * y₂) (Fin.init t₂) k at hk
      rw [show y₂ = y₁ from hy_eq.symm] at hk
      exact hk
    rw [← ht₁, ← ht₂, hinit, ht_last]

private lemma exists_dualEulerLinearSol_of_mem_aux :
    ∀ (m : ℕ) (a : Fin (m + 2) → ℤ), (∀ i, a i ≠ 0) →
      ∀ (n : ℤ), iterGcd a (m + 1) ∣ n → ∀ (x : Fin (m + 2) → ℤ),
        x ∈ Matrix.rowLinearSolSet a n → ∃ t : Fin (m + 1) → ℤ, x = dualEulerLinearSol a n t
  | 0, a, ha, n, hdvd, x, hx => by
    have hd : iterGcd a 1 = (Int.gcd (a 0) (a 1) : ℤ) := iterGcd_one_eq_gcd (s := 2) le_rfl a
    have hdvd' : (Int.gcd (a 0) (a 1) : ℤ) ∣ n := hd ▸ hdvd
    rw [Matrix.mem_rowLinearSolSet_iff, dotProduct, Fin.sum_univ_two] at hx
    obtain ⟨t0, ht0⟩ := (twoVar_sol_iff_twoVarEulerSolB (ha 0) hdvd').mp hx
    refine ⟨fun _ ↦ t0, ?_⟩
    rw [dualEulerLinearSol_fin_two]
    ext k
    fin_cases k
    · exact congrArg Prod.fst ht0
    · exact congrArg Prod.snd ht0
  | m + 1, a, ha, n, hdvd, x, hx => by
    let a' : Fin (m + 2) → ℤ := fun i ↦ a i.castSucc
    have ha' : ∀ i, a' i ≠ 0 := fun i ↦ ha i.castSucc
    let d_prev := iterGcd a' (m + 1)
    have hdvd_sum : d_prev ∣ ∑ i : Fin (m + 2), a' i * x i.castSucc :=
      Finset.dvd_sum fun i _ ↦ (iterGcd_dvd_coeff a' (Nat.le_of_lt_succ i.isLt)).mul_right _
    have hdot_split : a ⬝ᵥ x = (∑ i : Fin (m + 2), a' i * x i.castSucc) +
        a (Fin.last (m + 2)) * x (Fin.last (m + 2)) := by
      simpa [dotProduct, a'] using Fin.sum_univ_castSucc (fun i : Fin (m + 3) ↦ a i * x i)
    rw [Matrix.mem_rowLinearSolSet_iff, hdot_split] at hx
    obtain ⟨y, hy⟩ := hdvd_sum
    have htwo : d_prev * y + a (Fin.last (m + 2)) * x (Fin.last (m + 2)) = n := by linarith
    obtain ⟨t_last, ht_last⟩ :=
      (twoVar_sol_iff_twoVarEulerSolB (iterGcd_pos (by omega) ha' (m + 1)).ne'
        (iterGcd_dvd_gcd_last hdvd)).mp htwo
    have hx'_mem : (fun i : Fin (m + 2) ↦ x i.castSucc) ∈
        Matrix.rowLinearSolSet a' (d_prev * y) := by
      rw [Matrix.mem_rowLinearSolSet_iff]
      exact hy
    obtain ⟨t', ht'⟩ := exists_dualEulerLinearSol_of_mem_aux m a' ha' (d_prev * y)
      (dvd_mul_right d_prev y) _ hx'_mem
    have hy_fst : (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n t_last).1 = y :=
      (congrArg Prod.fst ht_last).symm
    have hz_snd : (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n t_last).2 =
        x (Fin.last (m + 2)) := (congrArg Prod.snd ht_last).symm
    refine ⟨Fin.snoc t' t_last, ?_⟩
    ext k
    cases k using Fin.lastCases with
    | cast k0 =>
      have hk0 := dualEulerLinearSol_snoc_castSucc ha n t' t_last k0
      change dualEulerLinearSol a n (Fin.snoc t' t_last) k0.castSucc =
        dualEulerLinearSol a'
          (d_prev * (twoVarEulerSolB d_prev (a (Fin.last (m + 2))) n t_last).1) t' k0 at hk0
      rw [hy_fst] at hk0
      rw [hk0]
      exact congrFun ht' k0
    | last =>
      rw [dualEulerLinearSol_snoc_last a n t' t_last, hz_snd]

/-- Soundness of the dual Euler-totient parametrization `Int.dualEulerLinearSol`: when `2 ≤ s`,
all coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`, every parameter vector
`t : Fin (s - 1) → ℤ` gives an integer solution
`Int.dualEulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n`. -/
theorem dualEulerLinearSol_mem_rowLinearSolSet {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (t : Fin (s - 1) → ℤ) :
    dualEulerLinearSol a n t ∈ Matrix.rowLinearSolSet a n := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  exact dualEulerLinearSol_mem_aux m a ha n hdvd t

/-- Injectivity of `Int.dualEulerLinearSol a n` when `2 ≤ s`, all coefficients `a i` are nonzero,
and `Int.iterGcd a (s - 1) ∣ n`. -/
theorem dualEulerLinearSol_injective {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ} (ha : ∀ i, a i ≠ 0)
    {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) :
    Function.Injective (dualEulerLinearSol a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  exact dualEulerLinearSol_injective_aux m a ha n hdvd

/-- Unique-parameter dual Euler-totient characterization of `Matrix.rowLinearSolSet a n`: when
`2 ≤ s`, all coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`,
`x ∈ Matrix.rowLinearSolSet a n` if and only if there exists a unique `t : Fin (s - 1) → ℤ` with
`x = Int.dualEulerLinearSol a n t`. -/
theorem mem_rowLinearSolSet_iff_existsUnique_dualEulerLinearSol {s : ℕ} (hs : 2 ≤ s)
    {a : Fin s → ℤ} (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n)
    (x : Fin s → ℤ) :
    x ∈ Matrix.rowLinearSolSet a n ↔ ∃! t : Fin (s - 1) → ℤ, x = dualEulerLinearSol a n t := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := exists_dualEulerLinearSol_of_mem_aux m a ha n hdvd x hx
    refine ⟨t, ht, fun t' ht' ↦ ?_⟩
    exact dualEulerLinearSol_injective_aux m a ha n hdvd (ht'.symm.trans ht)
  · rintro ⟨t, rfl, -⟩
    exact dualEulerLinearSol_mem_aux m a ha n hdvd t

/-- Dual Euler-totient parametric characterization of `Matrix.rowLinearSolSet a n`: when `2 ≤ s`,
all coefficients `a i` are nonzero, and `Int.iterGcd a (s - 1) ∣ n`,
`x ∈ Matrix.rowLinearSolSet a n` if and only if `x = Int.dualEulerLinearSol a n t` for some
`t : Fin (s - 1) → ℤ`. -/
theorem mem_rowLinearSolSet_iff_exists_dualEulerLinearSol {s : ℕ} (hs : 2 ≤ s) {a : Fin s → ℤ}
    (ha : ∀ i, a i ≠ 0) {n : ℤ} (hdvd : iterGcd a (s - 1) ∣ n) (x : Fin s → ℤ) :
    x ∈ Matrix.rowLinearSolSet a n ↔ ∃ t : Fin (s - 1) → ℤ, x = dualEulerLinearSol a n t := by
  constructor
  · intro hx
    obtain ⟨t, ht, -⟩ :=
      (mem_rowLinearSolSet_iff_existsUnique_dualEulerLinearSol hs ha hdvd x).mp hx
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact dualEulerLinearSol_mem_rowLinearSolSet hs ha hdvd t

end DualParametrization

section NonVacuityWitness

/-- Joint intended-domain satisfiability witness on `a = ![-6, 10, -15] : Fin 3 → ℤ` and
`n = -3`: nonvanishing mixed-sign coefficients, non-coprime initial pair `iterGcd a 1 = 2`,
terminal gcd `iterGcd a 2 = 1 ∣ -3`, and membership
`eulerLinearSol a (-3) t ∈ Matrix.rowLinearSolSet a (-3)` hold simultaneously for all
`t : Fin 2 → ℤ`. -/
theorem eulerLinearSol_example_three_var :
    let a : Fin 3 → ℤ := ![-6, 10, -15]
    (∀ i, a i ≠ 0) ∧ iterGcd a 1 = 2 ∧ iterGcd a 2 = 1 ∧
      iterGcd a 2 ∣ (-3 : ℤ) ∧
      ∀ t : Fin 2 → ℤ, eulerLinearSol a (-3) t ∈ Matrix.rowLinearSolSet a (-3) := by
  intro a
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    fin_cases i <;> decide
  have hd1 : iterGcd a 1 = 2 := by decide
  have hd2 : iterGcd a 2 = 1 := by decide
  refine ⟨ha, hd1, hd2, hd2 ▸ one_dvd _, fun t ↦
    eulerLinearSol_mem_rowLinearSolSet (s := 3) (by decide) ha (hd2 ▸ one_dvd _) t⟩

end NonVacuityWitness

end Int

end Papers.arxiv_1103_1418
