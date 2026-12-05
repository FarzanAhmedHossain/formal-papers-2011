module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v2), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3824.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divided Differences, Interpolation Signs, Transitivity, and Rote's Example

Formalizes Section 2 of Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres theorems*
(`arXiv:1111.3824v2`, lines 700–911):

- Lemma 2.1: `cauchy_dividedDiff` (Cauchy's mean-value theorem for divided differences).
- Lemma 2.2: `newtonPoly`, `newtonPoly_eq_lagrange_interpolate`, `newtonPoly_unique`,
  `newtonPoly_coeff_top`, `newtonPoly_iteratedDeriv` (Newton's interpolation formula).
- Corollary 2.3: `isPositiveTuple_iff_pointDividedDiff_nonneg`,
  `tupleSign_eq_realSign_pointDividedDiff`, `isKthOrderMonotone_iff_pointDividedDiff`.
- Lemma 2.4: `eval_sub_interp_eq_pointDividedDiff_mul_prod`, `realSign_sub_interp_eq`,
  `tupleSign_of_lt_interp`, `tupleSign_of_gt_interp`.
- Lemma 2.5: `erdosSzekeresColoring_isTransitive`, `isKthOrderMonotone_iff_consecutive`.
- Figure 1 (Rote's example): `roteExample`, `roteExample_no_single_function`, `exists_rote_example`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial Set

/-! ### 1. Cauchy's Mean-Value Theorem for Divided Differences (Lemma 2.1) -/

private lemma degree_le_of_degree_lt_succ {n : ℕ} {P : Polynomial ℝ}
    (hP : P.degree < ((n + 1 : ℕ) : WithBot ℕ)) : P.degree ≤ (n : WithBot ℕ) := by
  rcases eq_or_ne P 0 with rfl | hne
  · simp
  · rw [degree_eq_natDegree hne] at hP ⊢; exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hP)

private lemma degree_lt_of_degree_le_of_coeff_eq_zero {n : ℕ} {P : Polynomial ℝ}
    (hle : P.degree ≤ (n : WithBot ℕ)) (h0 : P.coeff n = 0) : P.degree < (n : WithBot ℕ) := by
  rcases eq_or_ne P 0 with rfl | hne
  · simp
  · rw [degree_eq_natDegree hne] at hle ⊢
    exact_mod_cast lt_of_le_of_ne (by exact_mod_cast hle : P.natDegree ≤ n) fun heq ↦
      Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq, h0])

private lemma iteratedDeriv_eval_of_degree_le {k : ℕ} {P : Polynomial ℝ}
    (hP : P.degree ≤ (k : WithBot ℕ)) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ P.eval t) x = (k.factorial : ℝ) * P.coeff k := by
  have hdeg : (Polynomial.derivative^[k] P).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative P k).trans
      (Nat.sub_eq_zero_of_le (Polynomial.natDegree_le_of_degree_le hP)).le)
  rw [congrFun (Lagrange.iteratedDeriv_polynomial_eval P k) x,
    Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, eval_C]

private lemma exists_iteratedDeriv_eq_zero_on_Ioo {m : ℕ} {h : ℝ → ℝ} {y : Fin (m + 2) → ℝ}
    (hy : StrictMono y) (hcont : ContinuousOn h (Icc (y 0) (y (Fin.last (m + 1)))))
    (hdiff : ∀ j ≤ m, DifferentiableOn ℝ (iteratedDeriv j h) (Ioo (y 0) (y (Fin.last (m + 1)))))
    (hroots : ∀ i : Fin (m + 2), h (y i) = 0) :
    ∃ ξ ∈ Ioo (y 0) (y (Fin.last (m + 1))), iteratedDeriv (m + 1) h ξ = 0 := by
  induction m generalizing h with
  | zero =>
    obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope h (hy (by decide : (0 : Fin 2) < Fin.last 1)) hcont
      (by simpa [iteratedDeriv_zero] using hdiff 0 le_rfl)
    rw [hroots (Fin.last 1), hroots 0, sub_self, zero_div] at hs
    exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hs⟩
  | succ m ih =>
    have hdiff0 : DifferentiableOn ℝ h (Ioo (y 0) (y (Fin.last (m + 2)))) := by
      simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_le _)
    have hstep : ∀ i : Fin (m + 2), ∃ c ∈ Ioo (y i.castSucc) (y i.succ), deriv h c = 0 := fun i ↦ by
      obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope h (hy Fin.castSucc_lt_succ)
        (hcont.mono (Icc_subset_Icc (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))))
        (hdiff0.mono (Ioo_subset_Ioo (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))))
      rw [hroots i.succ, hroots i.castSucc, sub_self, zero_div] at hs; exact ⟨c, hc, hs⟩
    choose y' hy' using hstep
    have hIcc : Icc (y' 0) (y' (Fin.last (m + 1))) ⊆ Ioo (y 0) (y (Fin.last (m + 2))) := fun _ ht ↦
      ⟨(hy' 0).1.1.trans_le ht.1,
        ht.2.trans_lt (by simpa only [Fin.succ_last] using (hy' (Fin.last (m + 1))).1.2)⟩
    obtain ⟨ξ, hξ, hξ0⟩ := ih
      (fun i j hij ↦ ((hy' i).1.2.trans_le (hy.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
        (hy' j).1.1)
      ((by simpa [iteratedDeriv_one] using hdiff 1 (Nat.succ_le_succ (Nat.zero_le m)) :
        DifferentiableOn ℝ (deriv h) _).continuousOn.mono hIcc)
      (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact (hdiff (j + 1)
        (Nat.add_le_add_right hj 1)).mono (Ioo_subset_Icc_self.trans hIcc))
      fun i ↦ (hy' i).2
    exact ⟨ξ, hIcc (Ioo_subset_Icc_self hξ), by rwa [iteratedDeriv_succ']⟩

private lemma iteratedDeriv_sub_on_open {k : ℕ} {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) U)
    (hg : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j g) U) :
    ∀ j ≤ k, ∀ t ∈ U,
      iteratedDeriv j (fun s ↦ f s - g s) t = iteratedDeriv j f t - iteratedDeriv j g t
  | 0, _, _, _ => by simp [iteratedDeriv_zero]
  | j + 1, hj, t, ht => by
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hev : iteratedDeriv j (fun s ↦ f s - g s) =ᶠ[nhds t]
        fun s ↦ iteratedDeriv j f s - iteratedDeriv j g s :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hU.mem_nhds ht, iteratedDeriv_sub_on_open hU hf hg j hjk.le⟩
    rw [iteratedDeriv_succ, hev.deriv_eq,
      deriv_fun_sub ((hf j hjk).differentiableAt (hU.mem_nhds ht))
        ((hg j hjk).differentiableAt (hU.mem_nhds ht)),
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- **Cauchy's mean-value theorem for divided differences** (Lemma 2.1). -/
theorem cauchy_dividedDiff {k : ℕ} (hk : 1 ≤ k) {x : Fin (k + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc (x 0) (x (Fin.last k))))
    (hdiff : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) (Ioo (x 0) (x (Fin.last k)))) :
    ∃ ξ ∈ Ioo (x 0) (x (Fin.last k)),
      pointDividedDiff (fun i ↦ (x i, f (x i))) = iteratedDeriv k f ξ / (k.factorial : ℝ) := by
  rcases k with _ | m; · omega
  let L : Polynomial ℝ := Lagrange.interpolate Finset.univ x (f ∘ x)
  have hL_deg : L.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := degree_le_of_degree_lt_succ (by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (m + 2))))
        (f ∘ x) hx.injective.injOn)
  have hL_cd := Lagrange.contDiff_polynomial_eval L (m + 1 : ℕ)
  have hL_diff : ∀ j < m + 1, DifferentiableOn ℝ (iteratedDeriv j (fun t : ℝ ↦ L.eval t))
      (Ioo (x 0) (x (Fin.last (m + 1)))) := fun j hj ↦
    (hL_cd.differentiable_iteratedDeriv j (by exact_mod_cast hj)).differentiableOn
  have hsub := iteratedDeriv_sub_on_open isOpen_Ioo hdiff hL_diff
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero_on_Ioo (h := fun t ↦ f t - L.eval t) hx
    (hcont.sub hL_cd.continuous.continuousOn)
    (fun j hj ↦ ((hdiff j (Nat.lt_succ_of_le hj)).sub (hL_diff j (Nat.lt_succ_of_le hj))).congr
      fun t ht ↦ hsub j (Nat.lt_succ_of_le hj).le t ht)
    fun i ↦ by
      dsimp only [L]
      rw [Lagrange.eval_interpolate_at_node (f ∘ x) hx.injective.injOn (Finset.mem_univ i),
        Function.comp_apply, sub_self]
  rw [hsub (m + 1) le_rfl ξ hξ, iteratedDeriv_eval_of_degree_le hL_deg ξ, sub_eq_zero] at hξ0
  refine ⟨ξ, hξ, ?_⟩
  rw [pointDividedDiff_eq_coeff_interpolate (p := fun i ↦ (x i, f (x i))) hx.injective]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    (by change L.coeff _ * _ = _; linarith)

/-! ### 2. Newton's Interpolation Formula (Lemma 2.2) -/

/-- The Newton interpolation polynomial of degree at most $k$ for `p : Fin (k + 1) → ℝ × ℝ`. -/
noncomputable def newtonPoly {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) : Polynomial ℝ :=
  ∑ i : Fin (k + 1), C (pointDividedDiff (fun j : Fin (i.val + 1) ↦ p ⟨j.val, by omega⟩)) *
    ∏ j : Fin i.val, (X - C (p ⟨j.val, by omega⟩).1)

/-- Definitional characterization of `newtonPoly`. -/
lemma newtonPoly_def {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) :
    newtonPoly p = ∑ i : Fin (k + 1),
      C (pointDividedDiff (fun j : Fin (i.val + 1) ↦ p ⟨j.val, by omega⟩)) *
        ∏ j : Fin i.val, (X - C (p ⟨j.val, by omega⟩).1) := by rfl

/-- Recursive step for `newtonPoly`: splitting off the top divided-difference term. -/
theorem newtonPoly_succ {k : ℕ} (p : Fin (k + 2) → ℝ × ℝ) :
    newtonPoly p = newtonPoly (p ∘ Fin.castSucc) +
      C (pointDividedDiff p) * ∏ j : Fin (k + 1), (X - C (p j.castSucc).1) := by
  rw [newtonPoly_def, Fin.sum_univ_castSucc, newtonPoly_def]; congr 1

private lemma degree_and_coeff_C_mul_prod_X_sub_C {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    (C c * ∏ j : Fin n, (X - C (x j))).degree ≤ (n : WithBot ℕ) ∧
      (C c * ∏ j : Fin n, (X - C (x j))).coeff n = c := by
  let W : Polynomial ℝ := ∏ j : Fin n, (X - C (x j))
  have hmon : W.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)
  have hnat : W.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)]; simp
  refine ⟨(Polynomial.degree_mul_le _ _).trans <| (add_le_add Polynomial.degree_C_le
    (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnat])).trans_eq (zero_add _), ?_⟩
  change (C c * W).coeff n = c
  rw [Polynomial.coeff_C_mul, show W.coeff n = W.coeff W.natDegree from congrArg W.coeff hnat.symm,
    ← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]

/-- Degree bound for `newtonPoly`: `(newtonPoly p).degree ≤ k`. -/
theorem newtonPoly_degree_le {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) :
    (newtonPoly p).degree ≤ (k : WithBot ℕ) := by
  rw [newtonPoly_def]
  exact (Polynomial.degree_sum_le _ _).trans <| Finset.sup_le fun i _ ↦
    (degree_and_coeff_C_mul_prod_X_sub_C _ _).1.trans
      (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt))

/-- The degree-$k$ coefficient of `newtonPoly p` equals `pointDividedDiff p`. -/
theorem newtonPoly_coeff_top {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) :
    (newtonPoly p).coeff k = pointDividedDiff p := by
  rcases k with _ | k
  · simp [newtonPoly]
  · rw [newtonPoly_succ, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt
      ((newtonPoly_degree_le (p ∘ Fin.castSucc)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))),
      zero_add, (degree_and_coeff_C_mul_prod_X_sub_C _ _).2]

private lemma eq_zero_of_degree_lt_of_eval_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {R : Polynomial ℝ} (hdeg : R.degree < (n : WithBot ℕ))
    (hval : ∀ j : Fin n, R.eval (x j) = 0) : R = 0 :=
  (Lagrange.eq_interpolate_of_eval_eq (s := (Finset.univ : Finset (Fin n))) (fun _ ↦ (0 : ℝ))
    hx.injOn (by simpa [Finset.card_univ, Fintype.card_fin] using hdeg) (fun j _ ↦ hval j)).trans
    (Lagrange.eq_interpolate_of_eval_eq (s := (Finset.univ : Finset (Fin n))) (fun _ ↦ (0 : ℝ))
      hx.injOn (by simp) (fun _ _ ↦ Polynomial.eval_zero)).symm

/-- **Newton's interpolation identity** (Lemma 2.2): `newtonPoly p` coincides with
`Lagrange.interpolate` when the $x$-coordinates of `p` are pairwise distinct. -/
theorem newtonPoly_eq_lagrange_interpolate {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) :
    newtonPoly p = Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2) := by
  induction k with
  | zero =>
    rw [show newtonPoly p = C (p 0).2 by simp [newtonPoly]]
    exact Lagrange.eq_interpolate_of_eval_eq (fun i ↦ (p i).2) hx.injOn
      (Polynomial.degree_C_le.trans_lt (by simp)) fun i _ ↦ by rw [Fin.eq_zero i, eval_C]
  | succ k ih =>
    let L := Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
    have hL_deg : L.degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := degree_le_of_degree_lt_succ (by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (k + 2))))
          (fun i ↦ (p i).2) hx.injOn)
    have hR_deg : (newtonPoly p - L).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      degree_lt_of_degree_le_of_coeff_eq_zero
        ((Polynomial.degree_sub_le _ _).trans (max_le (newtonPoly_degree_le p) hL_deg))
        (by rw [Polynomial.coeff_sub, newtonPoly_coeff_top,
          ← pointDividedDiff_eq_coeff_interpolate hx, sub_self])
    have hxi : Function.Injective (fun i : Fin (k + 1) ↦ (p i.castSucc).1) :=
      hx.comp (Fin.castSucc_injective _)
    refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_eval_zero hxi hR_deg fun j ↦ ?_)
    have hprod0 : (∏ r : Fin (k + 1), (X - C (p r.castSucc).1)).eval (p j.castSucc).1 = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [Polynomial.eval_sub, newtonPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, hprod0,
      mul_zero, add_zero, ih (p := p ∘ Fin.castSucc) hxi]
    dsimp only [Function.comp_apply]
    rw [Lagrange.eval_interpolate_at_node (fun r ↦ (p r.castSucc).2) hxi.injOn (Finset.mem_univ j),
      Lagrange.eval_interpolate_at_node (fun r ↦ (p r).2) hx.injOn (Finset.mem_univ j.castSucc),
      sub_self]

/-- `newtonPoly p` interpolates all points of `p` when the $x$-coordinates are distinct. -/
theorem newtonPoly_eval {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) (i : Fin (k + 1)) :
    (newtonPoly p).eval (p i).1 = (p i).2 := by
  rw [newtonPoly_eq_lagrange_interpolate hx]
  exact Lagrange.eval_interpolate_at_node (fun j ↦ (p j).2) hx.injOn (Finset.mem_univ i)

/-- Uniqueness of the degree-at-most-$k$ interpolating polynomial (Lemma 2.2). -/
theorem newtonPoly_unique {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) {f : Polynomial ℝ}
    (hdeg : f.degree ≤ (k : WithBot ℕ)) (hval : ∀ i, f.eval (p i).1 = (p i).2) :
    f = newtonPoly p := by
  rw [newtonPoly_eq_lagrange_interpolate hx]
  exact Lagrange.eq_interpolate_of_eval_eq (fun i ↦ (p i).2) hx.injOn
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hdeg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)))
    fun i _ ↦ hval i

/-- The $k$th derivative of `newtonPoly p` is `k! * pointDividedDiff p` (Lemma 2.2). -/
theorem newtonPoly_iteratedDeriv {k : ℕ} (p : Fin (k + 1) → ℝ × ℝ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ (newtonPoly p).eval t) x = (k.factorial : ℝ) * pointDividedDiff p := by
  rw [iteratedDeriv_eval_of_degree_le (newtonPoly_degree_le p) x, newtonPoly_coeff_top]

/-! ### 3. Divided-Difference Characterization of Positivity and Sign (Corollary 2.3) -/

/-- **Corollary 2.3 (positive case)**: `IsPositiveTuple k p ↔ 0 ≤ Δ_k(p)`. -/
theorem isPositiveTuple_iff_pointDividedDiff_nonneg {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) : IsPositiveTuple k p ↔ 0 ≤ pointDividedDiff p := by
  rw [isPositiveTuple_iff]
  refine ⟨fun ⟨f, hdiff, hge, hval⟩ ↦ ?_, fun hnn ↦
    ⟨fun t ↦ (newtonPoly p).eval t,
      fun j hj ↦ (Lagrange.contDiff_polynomial_eval (newtonPoly p) k).differentiable_iteratedDeriv
        j (by exact_mod_cast hj),
      fun x ↦ by rw [newtonPoly_iteratedDeriv p x]; exact mul_nonneg (Nat.cast_nonneg _) hnn,
      fun i ↦ newtonPoly_eval hx.injective i⟩⟩
  rcases k with _ | m
  · rw [pointDividedDiff_zero, ← hval 0]; simpa [iteratedDeriv_zero] using hge (p 0).1
  · obtain ⟨ξ, _, hξ⟩ := cauchy_dividedDiff (Nat.succ_pos m) hx
      ((by simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_lt_succ m) :
        Differentiable ℝ f).continuous.continuousOn) (fun j hj ↦ (hdiff j hj).differentiableOn)
    rw [show (fun i ↦ ((p i).1, f (p i).1)) = p from funext fun i ↦ Prod.ext rfl (hval i)] at hξ
    rw [hξ]; exact div_nonneg (hge ξ) (Nat.cast_nonneg _)

/-- **Corollary 2.3 (negative case)**: `IsNegativeTuple k p ↔ Δ_k(p) ≤ 0`. -/
theorem isNegativeTuple_iff_pointDividedDiff_nonpos {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) : IsNegativeTuple k p ↔ pointDividedDiff p ≤ 0 := by
  rw [isNegativeTuple_iff_neg_y,
    isPositiveTuple_iff_pointDividedDiff_nonneg (p := fun i ↦ ((p i).1, -(p i).2)) hx,
    pointDividedDiff_neg_y, neg_nonneg]

/-- Every $(k + 1)$-tuple with strictly increasing $x$-coordinates is positive or negative. -/
theorem isPositiveTuple_or_isNegativeTuple {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) : IsPositiveTuple k p ∨ IsNegativeTuple k p := by
  rw [isPositiveTuple_iff_pointDividedDiff_nonneg hx,
    isNegativeTuple_iff_pointDividedDiff_nonpos hx]
  exact le_total 0 (pointDividedDiff p)

private lemma pointDividedDiff_ne_zero_of_isKGeneralPosition {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    pointDividedDiff p ≠ 0 :=
  (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx).mp hgp (RelEmbedding.refl _)

/-- A $(k + 1)$-tuple in $k$-general position cannot be both positive and negative. -/
theorem not_isPositiveTuple_and_isNegativeTuple {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    ¬ (IsPositiveTuple k p ∧ IsNegativeTuple k p) := fun ⟨hpos, hneg⟩ ↦
  pointDividedDiff_ne_zero_of_isKGeneralPosition hx.injective hgp <|
    le_antisymm ((isNegativeTuple_iff_pointDividedDiff_nonpos hx).mp hneg)
      ((isPositiveTuple_iff_pointDividedDiff_nonneg hx).mp hpos)

/-- Under $k$-general position, positivity is equivalent to `0 < pointDividedDiff p`. -/
theorem isPositiveTuple_iff_pointDividedDiff_pos {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    IsPositiveTuple k p ↔ 0 < pointDividedDiff p := by
  rw [isPositiveTuple_iff_pointDividedDiff_nonneg hx, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨h, (pointDividedDiff_ne_zero_of_isKGeneralPosition hx.injective hgp).symm⟩,
    And.left⟩

/-- Under $k$-general position, negativity is equivalent to `pointDividedDiff p < 0`. -/
theorem isNegativeTuple_iff_pointDividedDiff_neg {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    IsNegativeTuple k p ↔ pointDividedDiff p < 0 := by
  rw [isNegativeTuple_iff_pointDividedDiff_nonpos hx, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨h, pointDividedDiff_ne_zero_of_isKGeneralPosition hx.injective hgp⟩, And.left⟩

/-- **Corollary 2.3 (sign formula)**: `tupleSign k p = realSign (Δ_k(p))`. -/
theorem tupleSign_eq_realSign_pointDividedDiff {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    tupleSign k p = realSign (pointDividedDiff p) := by
  rcases lt_or_gt_of_ne (pointDividedDiff_ne_zero_of_isKGeneralPosition hx.injective hgp) with h | h
  · have hN := (isNegativeTuple_iff_pointDividedDiff_neg hx hgp).mpr h
    rw [tupleSign_eq_neg_one hN fun hP ↦ not_isPositiveTuple_and_isNegativeTuple hx hgp ⟨hP, hN⟩,
      realSign_of_neg h]
  · have hP := (isPositiveTuple_iff_pointDividedDiff_pos hx hgp).mpr h
    rw [tupleSign_eq_one hP fun hN ↦ not_isPositiveTuple_and_isNegativeTuple hx hgp ⟨hP, hN⟩,
      realSign_of_pos h]

/-- Divided-difference characterization of $k$th-order monotonicity. -/
theorem isKthOrderMonotone_iff_pointDividedDiff {k n : ℕ} {p : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) :
    IsKthOrderMonotone k p ↔
      (∀ f : Fin (k + 1) ↪o Fin n, 0 ≤ pointDividedDiff (p ∘ f)) ∨
        (∀ f : Fin (k + 1) ↪o Fin n, pointDividedDiff (p ∘ f) ≤ 0) :=
  isKthOrderMonotone_iff.trans <| or_congr
    (forall_congr' fun f ↦ isPositiveTuple_iff_pointDividedDiff_nonneg (hx.comp f.strictMono))
    (forall_congr' fun f ↦ isNegativeTuple_iff_pointDividedDiff_nonpos (hx.comp f.strictMono))

/-! ### 4. Interpolation Sign Criterion (Lemma 2.4) -/

/-- Remainder identity for degree-$< k$ interpolation through $K \setminus \{p_i\}$:
$y_i - f(x_i) = \Delta_k(p_0, \dots, p_k) \prod_{j \ne i} (x_i - x_j)$. -/
theorem eval_sub_interp_eq_pointDividedDiff_mul_prod {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun j ↦ (p j).1)) (i : Fin (k + 1)) {f : Polynomial ℝ}
    (hf_deg : f.degree < (k : WithBot ℕ))
    (hf_val : ∀ j : Fin k, f.eval (p (i.succAbove j)).1 = (p (i.succAbove j)).2) :
    (p i).2 - f.eval (p i).1 =
      pointDividedDiff p * ∏ j : Fin k, ((p i).1 - (p (i.succAbove j)).1) := by
  rcases k with _ | m
  · have hf0 : f = 0 := eq_zero_of_degree_lt_of_eval_zero (x := Fin.elim0)
      (fun j ↦ j.elim0) hf_deg fun j ↦ j.elim0
    rw [Fin.eq_zero i, hf0, Polynomial.eval_zero, sub_zero, pointDividedDiff_zero]; simp
  · have hinj : Function.Injective (Fin.lastCases i i.succAbove) := fun a b hab ↦ by
      cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne i _)
      · exact absurd hab (Fin.succAbove_ne i _)
      · exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab)
    let e : Fin (m + 2) ≃ Fin (m + 2) :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    have hxq : Function.Injective (fun j ↦ ((p ∘ e) j).1) := hx.comp e.injective
    have hfq : f = newtonPoly ((p ∘ e) ∘ Fin.castSucc) :=
      newtonPoly_unique (hxq.comp (Fin.castSucc_injective _)) (degree_le_of_degree_lt_succ hf_deg)
        fun j ↦ by simpa only [Function.comp_apply, e, Equiv.ofBijective_apply,
          Fin.lastCases_castSucc] using hf_val j
    have heval := newtonPoly_eval (p := p ∘ e) hxq (Fin.last (m + 1))
    rw [newtonPoly_succ, ← hfq, Polynomial.eval_add, Polynomial.eval_mul, eval_C,
      Polynomial.eval_prod] at heval
    simp only [Function.comp_apply, e, Equiv.ofBijective_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Polynomial.eval_sub, Polynomial.eval_X, eval_C] at heval
    rw [pointDividedDiff_comp_equiv hx e] at heval; linarith

private lemma realSign_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    realSign (∏ j ∈ s, g j) = ∏ j ∈ s, realSign (g j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.prod_cons, Finset.prod_cons, realSign_mul, ih]

/-- Sign of the nodal product $\prod_{j \ne i} (x_i - x_j)$ when $x_0 < \cdots < x_k$. -/
theorem realSign_prod_sub_succAbove {k : ℕ} {x : Fin (k + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (k + 1)) :
    realSign (∏ j : Fin k, (x i - x (i.succAbove j))) = (-1 : ℤ) ^ (k - i.val) := by
  let s : Finset (Fin k) := Finset.univ.filter (fun j ↦ i.val ≤ j.val)
  rw [realSign_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ i.val ≤ j.val)]
  have hneg : ∏ j ∈ s, realSign (x i - x (i.succAbove j)) = (-1 : ℤ) ^ #s := by
    rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i ≤ j.castSucc := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
    rw [Fin.succAbove_of_le_castSucc i j hij]
    exact realSign_of_neg (sub_neg.mpr (hx (hij.trans_lt Fin.castSucc_lt_succ)))
  have hpos : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ i.val ≤ j.val),
      realSign (x i - x (i.succAbove j)) = 1 := Finset.prod_eq_one fun j hj ↦ by
    have hji : j.castSucc < i := Fin.lt_def.mpr (not_le.mp (Finset.mem_filter.mp hj).2)
    rw [Fin.succAbove_of_castSucc_lt i j hji]; exact realSign_of_pos (sub_pos.mpr (hx hji))
  have hcard : #s = k - i.val := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,
      show s.image Fin.val = Finset.Ico i.val k by
        ext m; simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨h ▸ hj, h ▸ j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩,
      Nat.card_Ico]
  change (∏ j ∈ s, _) * _ = _; rw [hneg, hpos, mul_one, hcard]

/-- **Lemma 2.4 (combined sign identity)**:
$\mathrm{sgn}(y_i - f(x_i)) = \mathrm{sgn}(K) \cdot (-1)^{k - i}$. -/
theorem realSign_sub_interp_eq {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun j ↦ (p j).1)) (hgp : IsKGeneralPosition k p) (i : Fin (k + 1))
    {f : Polynomial ℝ} (hf_deg : f.degree < (k : WithBot ℕ))
    (hf_val : ∀ j : Fin k, f.eval (p (i.succAbove j)).1 = (p (i.succAbove j)).2) :
    realSign ((p i).2 - f.eval (p i).1) = tupleSign k p * (-1 : ℤ) ^ (k - i.val) := by
  rw [eval_sub_interp_eq_pointDividedDiff_mul_prod hx.injective i hf_deg hf_val, realSign_mul,
    realSign_prod_sub_succAbove hx i, tupleSign_eq_realSign_pointDividedDiff hx hgp]

private lemma eq_mul_neg_one_pow {a b : ℤ} {n : ℕ} (h : a = b * (-1 : ℤ) ^ n) :
    b = a * (-1 : ℤ) ^ n := by
  rw [h, mul_assoc, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, mul_one]

/-- **Lemma 2.4 (below the graph)**: `tupleSign k p = (-1) ^ (k + 1 - i.val)`. -/
theorem tupleSign_of_lt_interp {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun j ↦ (p j).1)) (hgp : IsKGeneralPosition k p) (i : Fin (k + 1))
    {f : Polynomial ℝ} (hf_deg : f.degree < (k : WithBot ℕ))
    (hf_val : ∀ j : Fin k, f.eval (p (i.succAbove j)).1 = (p (i.succAbove j)).2)
    (hlt : (p i).2 < f.eval (p i).1) : tupleSign k p = (-1 : ℤ) ^ (k + 1 - i.val) := by
  have h := eq_mul_neg_one_pow (realSign_sub_interp_eq hx hgp i hf_deg hf_val)
  rw [realSign_of_neg (sub_neg.mpr hlt)] at h
  rw [h, show k + 1 - i.val = k - i.val + 1 by have := i.isLt; omega, pow_succ]; ring

/-- **Lemma 2.4 (above the graph)**: `tupleSign k p = (-1) ^ (k - i.val)`. -/
theorem tupleSign_of_gt_interp {k : ℕ} {p : Fin (k + 1) → ℝ × ℝ}
    (hx : StrictMono (fun j ↦ (p j).1)) (hgp : IsKGeneralPosition k p) (i : Fin (k + 1))
    {f : Polynomial ℝ} (hf_deg : f.degree < (k : WithBot ℕ))
    (hf_val : ∀ j : Fin k, f.eval (p (i.succAbove j)).1 = (p (i.succAbove j)).2)
    (hgt : f.eval (p i).1 < (p i).2) : tupleSign k p = (-1 : ℤ) ^ (k - i.val) := by
  have h := eq_mul_neg_one_pow (realSign_sub_interp_eq hx hgp i hf_deg hf_val)
  rw [realSign_of_pos (sub_pos.mpr hgt), one_mul] at h; exact h

/-! ### 5. Transitivity of the Sign Coloring (Lemma 2.5) -/

private lemma pointDividedDiff_succAbove_pos {m : ℕ} {L : Fin (m + 3) → ℝ × ℝ}
    (hx : StrictMono (fun r ↦ (L r).1))
    (h0 : 0 < pointDividedDiff (L ∘ Fin.castSucc)) (h1 : 0 < pointDividedDiff (L ∘ Fin.succ))
    (i : Fin (m + 3)) : 0 < pointDividedDiff (L ∘ i.succAbove) := by
  by_cases hi0 : i = 0; · subst hi0; simpa only [Fin.succAbove_zero] using h1
  by_cases hilast : i = Fin.last (m + 2); · subst hilast; simpa only [Fin.succAbove_last] using h0
  obtain ⟨i₁, hi₁⟩ := Fin.eq_succ_of_ne_zero fun h : i.castPred hilast = 0 ↦
    hi0 (by simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc h)
  have hi_eq : i = i₁.succ.castSucc := by rw [← hi₁, Fin.castSucc_castPred]
  have hx_last := hx.comp Fin.strictMono_castSucc
  have hx_i : StrictMono (fun r ↦ ((L ∘ i.succAbove) r).1) :=
    hx.comp (Fin.succAboveOrderEmb i).strictMono
  let f₁ : Polynomial ℝ := newtonPoly (fun r : Fin (m + 1) ↦ L r.succ.castSucc)
  let fᵢ : Polynomial ℝ := newtonPoly ((L ∘ Fin.castSucc) ∘ i₁.succ.succAbove)
  have hdeg_lt : ∀ q : Fin (m + 1) → ℝ × ℝ, (newtonPoly q).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    fun _ ↦ (newtonPoly_degree_le _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  have hf₁_val : ∀ r : Fin (m + 1), f₁.eval (L r.succ.castSucc).1 = (L r.succ.castSucc).2 :=
    newtonPoly_eval (hx.comp (Fin.strictMono_castSucc.comp Fin.strictMono_succ)).injective
  have hfᵢ_val : ∀ r : Fin (m + 1),
      fᵢ.eval (L (i₁.succ.succAbove r).castSucc).1 = (L (i₁.succ.succAbove r).castSucc).2 :=
    newtonPoly_eval (hx_last.comp (Fin.succAboveOrderEmb i₁.succ).strictMono).injective
  let xRoot : Fin m → ℝ := fun j ↦ (L (i₁.succAbove j).succ.castSucc).1
  let W : Polynomial ℝ := ∏ j : Fin m, (X - C (xRoot j))
  have hg_factor : f₁ - fᵢ = C ((f₁ - fᵢ).coeff m) * W := by
    refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_eval_zero (x := xRoot) (hx.injective.comp
      ((Fin.castSucc_injective _).comp ((Fin.succ_injective _).comp Fin.succAbove_right_injective)))
      (degree_lt_of_degree_le_of_coeff_eq_zero ((Polynomial.degree_sub_le _ _).trans (max_le
        ((Polynomial.degree_sub_le _ _).trans (max_le (newtonPoly_degree_le _)
          (newtonPoly_degree_le _))) (degree_and_coeff_C_mul_prod_X_sub_C _ _).1))
        (by rw [Polynomial.coeff_sub, (degree_and_coeff_C_mul_prod_X_sub_C _ _).2, sub_self]))
      fun j ↦ ?_)
    have hW0 : W.eval (xRoot j) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul, hW0, mul_zero, sub_zero,
      hf₁_val (i₁.succAbove j), show fᵢ.eval (xRoot j) = (L (i₁.succAbove j).succ.castSucc).2 by
        simpa only [Fin.succ_succAbove_succ, xRoot] using hfᵢ_val j.succ, sub_self]
  have hc_pos : 0 < (f₁ - fᵢ).coeff m := by
    have h0_rem := eval_sub_interp_eq_pointDividedDiff_mul_prod (p := L ∘ Fin.castSucc) (f := f₁)
      hx_last.injective 0 (hdeg_lt _) fun r ↦ by
        simpa only [Function.comp_apply, Fin.succAbove_zero] using hf₁_val r
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succAbove_zero] at h0_rem
    rw [Fin.prod_univ_succAbove _ i₁, ← hi_eq, show (∏ j : Fin m, ((L 0).1 -
        (L (i₁.succAbove j).succ.castSucc).1)) = W.eval (L 0).1 by
      rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [xRoot]] at h0_rem
    have hW0_ne : W.eval (L 0).1 ≠ 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, eval_C]
        exact (sub_neg.mpr (hx (Fin.lt_def.mpr (by simp)))).ne
    have hev := congrArg (Polynomial.eval (L 0).1) hg_factor
    rw [Polynomial.eval_sub, Polynomial.eval_mul, eval_C, show fᵢ.eval (L 0).1 = (L 0).2 by
      simpa only [Fin.succAbove_of_castSucc_lt i₁.succ 0 (Fin.succ_pos i₁),
        Fin.castSucc_zero] using hfᵢ_val 0] at hev
    rw [mul_right_cancel₀ hW0_ne (show (f₁ - fᵢ).coeff m * W.eval (L 0).1 =
      (pointDividedDiff (L ∘ Fin.castSucc) * ((L i).1 - (L 0).1)) * W.eval (L 0).1 by linarith)]
    exact mul_pos h0 (sub_pos.mpr (hx (Fin.pos_iff_ne_zero.mpr hi0)))
  have hg_last_pos : 0 < f₁.eval (L (Fin.last (m + 2))).1 - fᵢ.eval (L (Fin.last (m + 2))).1 := by
    rw [← Polynomial.eval_sub, hg_factor, Polynomial.eval_mul, eval_C, Polynomial.eval_prod]
    exact mul_pos hc_pos (Finset.prod_pos fun j _ ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_X, eval_C]
      exact sub_pos.mpr (hx (Fin.castSucc_lt_last _)))
  have hf₁_lt_last : 0 < (L (Fin.last (m + 2))).2 - f₁.eval (L (Fin.last (m + 2))).1 := by
    have hrem := eval_sub_interp_eq_pointDividedDiff_mul_prod (p := L ∘ Fin.succ) (f := f₁)
      (hx.comp Fin.strictMono_succ).injective (Fin.last (m + 1)) (hdeg_lt _) fun r ↦ by
        simpa only [Function.comp_apply, Fin.succAbove_last, Fin.succ_castSucc] using hf₁_val r
    simp only [Function.comp_apply, Fin.succ_last, Fin.succAbove_last] at hrem
    rw [hrem]; exact mul_pos h1 (Finset.prod_pos fun j _ ↦
      sub_pos.mpr (hx (by rw [Fin.succ_castSucc]; exact Fin.castSucc_lt_last _)))
  have hi_last : i.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
    rw [hi_eq, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)),
      Fin.succ_last]
  have hrem_i := eval_sub_interp_eq_pointDividedDiff_mul_prod (p := L ∘ i.succAbove) (f := fᵢ)
    hx_i.injective (Fin.last (m + 1)) (hdeg_lt _) fun r ↦ by
      have hidx : i.succAbove ((Fin.last (m + 1)).succAbove r) =
          (i₁.succ.succAbove r).castSucc := by
        rw [hi_eq, Fin.succAbove_last]
        rcases lt_or_ge r.castSucc i₁.succ with hr | hr
        · rw [Fin.succAbove_of_castSucc_lt _ _ hr,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hr)]
        · rw [Fin.succAbove_of_le_castSucc _ _ hr,
            Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hr),
            Fin.succ_castSucc]
      simpa only [Function.comp_apply, hidx] using hfᵢ_val r
  have hlhs : 0 < ((L ∘ i.succAbove) (Fin.last (m + 1))).2 -
      fᵢ.eval ((L ∘ i.succAbove) (Fin.last (m + 1))).1 := by
    simp only [Function.comp_apply, hi_last]; linarith
  exact pos_of_mul_pos_left (hrem_i ▸ hlhs) (Finset.prod_pos fun j _ ↦
    sub_pos.mpr (hx_i (by rw [Fin.succAbove_last]; exact Fin.castSucc_lt_last j))).le

/-- **Lemma 2.5**: `erdosSzekeresColoring k p` is transitive under $k$-general
position. -/
theorem erdosSzekeresColoring_isTransitive {k N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    Finset.IsTransitiveColoring (k + 1) (erdosSzekeresColoring k p) := by
  rcases k with _ | m; · exact Finset.isTransitiveColoring_one (erdosSzekeresColoring 0 p)
  rw [Finset.isTransitiveColoring_iff]; intro f heq j
  let L : Fin (m + 3) → ℝ × ℝ := p ∘ f
  have hxL := hx.comp f.strictMono
  have hgpL := hgp.comp_orderEmb f
  have hcol : ∀ (g : Fin (m + 2) → Fin (m + 3)) (hg : StrictMono g),
      erdosSzekeresColoring (m + 1) p
          ⟨Finset.univ.map ⟨f ∘ g, f.injective.comp hg.injective⟩, by simp⟩ = 0 ↔
        0 < pointDividedDiff (L ∘ g) := fun g hg ↦ by
    let ge := OrderEmbedding.ofStrictMono g hg
    exact (Iff.trans (Eq.to_iff (congrArg (· = 0) (congrArg (erdosSzekeresColoring (m + 1) p)
        (Subtype.ext (by ext x; simp [ge])))))
      (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p (ge.trans f))).trans
      (isPositiveTuple_iff_pointDividedDiff_pos (hxL.comp hg) (hgpL.comp_orderEmb ge))
  have hcast := hcol Fin.castSucc Fin.strictMono_castSucc
  have hsucc := hcol Fin.succ Fin.strictMono_succ
  have hj := hcol j.succAbove (Fin.succAboveOrderEmb j).strictMono
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hfin2 (erdosSzekeresColoring (m + 1) p
      ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective _)⟩, by simp⟩)
    with hc0 | hc1
  · rw [hc0]
    exact hj.mpr (pointDividedDiff_succAbove_pos hxL (hcast.mp hc0) (hsucc.mp (heq ▸ hc0)) j)
  · let L' : Fin (m + 3) → ℝ × ℝ := fun r ↦ ((L r).1, -(L r).2)
    have hpos' : ∀ (g : Fin (m + 2) → Fin (m + 3)) (hg : StrictMono g),
        erdosSzekeresColoring (m + 1) p
          ⟨Finset.univ.map ⟨f ∘ g, f.injective.comp hg.injective⟩, by simp⟩ = 1 →
        0 < pointDividedDiff (L' ∘ g) := fun g hg hc ↦ by
      rw [show pointDividedDiff (L' ∘ g) = -pointDividedDiff (L ∘ g) from
        pointDividedDiff_neg_y (L ∘ g), neg_pos]
      exact lt_of_le_of_ne (not_lt.mp fun hP ↦ absurd (hc.symm.trans ((hcol g hg).mpr hP))
        (by decide)) ((isKGeneralPosition_iff_pointDividedDiff_ne_zero hxL.injective).mp hgpL
          (OrderEmbedding.ofStrictMono g hg))
    have hnegj := pointDividedDiff_succAbove_pos (L := L') hxL
      (hpos' _ Fin.strictMono_castSucc hc1) (hpos' _ Fin.strictMono_succ (heq.symm.trans hc1)) j
    rw [show pointDividedDiff (L' ∘ j.succAbove) = -pointDividedDiff (L ∘ j.succAbove) from
      pointDividedDiff_neg_y (L ∘ j.succAbove), neg_pos] at hnegj
    rw [hc1]; exact (hfin2 _).resolve_left fun h0 ↦ absurd (hj.mp h0) hnegj.not_gt

/-- Consecutive-tuple sufficiency for $k$th-order monotonicity under $k$-general position. -/
theorem isKthOrderMonotone_iff_consecutive {k n : ℕ} {p : Fin n → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition k p) :
    IsKthOrderMonotone k p ↔
      (∀ a (ha : a + (k + 1) ≤ n),
        IsPositiveTuple k (fun j : Fin (k + 1) ↦ p ⟨a + j.val, by omega⟩)) ∨
      (∀ a (ha : a + (k + 1) ≤ n),
        IsNegativeTuple k (fun j : Fin (k + 1) ↦ p ⟨a + j.val, by omega⟩)) := by
  let shiftEmb : (a : ℕ) → (a + (k + 1) ≤ n) → Fin (k + 1) ↪o Fin n := fun a ha ↦
    OrderEmbedding.ofStrictMono (fun j ↦ ⟨a + j.val, by omega⟩) fun _ _ huv ↦ by
      simp only [Fin.lt_def] at huv ⊢; omega
  let col (f : Fin (k + 1) ↪o Fin n) :=
    erdosSzekeresColoring k p ⟨Finset.univ.map f.toEmbedding, by simp⟩
  have hmono_of : ∀ c, (∀ a ha, col (shiftEmb a ha) = c) → ∀ f, col f = c := fun c hc f ↦
    Finset.isUniformMono_iff.mp
      ((erdosSzekeresColoring_isTransitive hx hgp).isUniformMono_of_consecutive
        (RelEmbedding.refl _) c hc) (Finset.univ.map f.toEmbedding) (by simp)
      fun x _ ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
  rw [isKthOrderMonotone_iff]
  refine ⟨Or.imp (fun h a ha ↦ h (shiftEmb a ha)) (fun h a ha ↦ h (shiftEmb a ha)), ?_⟩
  rintro (hpos | hneg)
  · exact Or.inl fun f ↦ (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p f).mp <|
      hmono_of 0 (fun a ha ↦
        (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p (shiftEmb a ha)).mpr (hpos a ha)) f
  · have hcol1 : ∀ f, col f = 1 ↔ IsNegativeTuple k (p ∘ f) := fun f ↦
      ((by decide : ∀ a : Fin 2, a = 1 ↔ a ≠ 0) _).trans <|
        (not_congr (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p f)).trans
          ⟨(isPositiveTuple_or_isNegativeTuple (hx.comp f.strictMono)).resolve_left,
            fun hN hP ↦ not_isPositiveTuple_and_isNegativeTuple (hx.comp f.strictMono)
              (hgp.comp_orderEmb f) ⟨hP, hN⟩⟩
    exact Or.inr fun f ↦ (hcol1 f).mp <|
      hmono_of 1 (fun a ha ↦ (hcol1 (shiftEmb a ha)).mpr (hneg a ha)) f

/-! ### 6. Rote's Example (Section 2, Figure 1) -/

/-- Rote's $6$-point configuration (Section 2, Figure 1): three points on the $x$-axis and three
points on the parabola $y = x^2 - 1$. -/
noncomputable def roteExample : Fin 6 → ℝ × ℝ :=
  ![(-4, 0), (-3, 0), (-2, 0), (11 / 10, 21 / 100), (2, 3), (3, 8)]

/-- Definitional characterization of `roteExample`. -/
lemma roteExample_def :
    roteExample = ![(-4, 0), (-3, 0), (-2, 0), (11 / 10, 21 / 100), (2, 3), (3, 8)] := by rfl

/-- The $x$-coordinates of `roteExample` are strictly increasing. -/
theorem roteExample_strictMono_fst : StrictMono (fun i ↦ (roteExample i).1) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> (dsimp [roteExample]; norm_num)

private lemma pointDividedDiff_three (p : Fin 4 → ℝ × ℝ) :
    pointDividedDiff p =
      ((((p 3).2 - (p 2).2) / ((p 3).1 - (p 2).1) - ((p 2).2 - (p 1).2) / ((p 2).1 - (p 1).1)) /
          ((p 3).1 - (p 1).1) -
        (((p 2).2 - (p 1).2) / ((p 2).1 - (p 1).1) - ((p 1).2 - (p 0).2) / ((p 1).1 - (p 0).1)) /
          ((p 2).1 - (p 0).1)) / ((p 3).1 - (p 0).1) := by
  rw [pointDividedDiff_succ, pointDividedDiff_succ, pointDividedDiff_one, pointDividedDiff_one,
    pointDividedDiff_succ, pointDividedDiff_one, pointDividedDiff_one]; rfl

private lemma roteExample_pointDividedDiff_pos (f : Fin 4 ↪o Fin 6) :
    0 < pointDividedDiff (roteExample ∘ f) := by
  have hdd : ∀ a b c d : Fin 6, a < b → b < c → c < d →
      0 < pointDividedDiff ![roteExample a, roteExample b, roteExample c, roteExample d] :=
    fun a b c d hab hbc hcd ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (fin_cases c <;>
        first | exact absurd hbc (by decide) | (fin_cases d <;>
          first | exact absurd hcd (by decide) |
            (rw [pointDividedDiff_three]; dsimp [roteExample]; norm_num)))
  rw [show roteExample ∘ f = ![roteExample (f 0), roteExample (f 1), roteExample (f 2),
      roteExample (f 3)] from funext fun i ↦ by fin_cases i <;> rfl]
  exact hdd (f 0) (f 1) (f 2) (f 3) (f.strictMono (by decide : (0 : Fin 4) < 1))
    (f.strictMono (by decide : (1 : Fin 4) < 2)) (f.strictMono (by decide : (2 : Fin 4) < 3))

/-- `roteExample` is in $3$-general position. -/
theorem roteExample_isKGeneralPosition : IsKGeneralPosition 3 roteExample :=
  (isKGeneralPosition_iff_pointDividedDiff_ne_zero roteExample_strictMono_fst.injective).mpr
    fun f ↦ (roteExample_pointDividedDiff_pos f).ne'

/-- Every $4$-subtuple of `roteExample` is $3$rd-order positive. -/
theorem roteExample_isPositiveTuple (f : Fin 4 ↪o Fin 6) :
    IsPositiveTuple 3 (roteExample ∘ f) :=
  (isPositiveTuple_iff_pointDividedDiff_nonneg
    (roteExample_strictMono_fst.comp f.strictMono)).mpr (roteExample_pointDividedDiff_pos f).le

/-- **Rote's obstruction** (Section 2, Figure 1): `roteExample` lies on the graph of no function
`f : ℝ → ℝ` with everywhere nonnegative $3$rd derivative. -/
theorem roteExample_no_single_function :
    ¬ ∃ f : ℝ → ℝ, (∀ j < 3, Differentiable ℝ (iteratedDeriv j f)) ∧
      (∀ x : ℝ, 0 ≤ iteratedDeriv 3 f x) ∧
      ∀ i : Fin 6, f (roteExample i).1 = (roteExample i).2 := by
  rintro ⟨f, hd, hg, hv0⟩
  have hdd (q : Fin 4 → ℝ × ℝ) (hm : StrictMono (fun i ↦ (q i).1))
      (hv : ∀ i, f (q i).1 = (q i).2) : 0 ≤ pointDividedDiff q :=
    (isPositiveTuple_iff_pointDividedDiff_nonneg hm).mp (isPositiveTuple_iff.mpr ⟨f, hd, hg, hv⟩)
  have hq₁ := hdd ![roteExample 0, roteExample 1, roteExample 2, (0, f 0)]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> (dsimp [roteExample]; norm_num))
    fun i ↦ by fin_cases i <;> dsimp <;> exact hv0 _
  have hq₂ := hdd ![(0, f 0), roteExample 3, roteExample 4, roteExample 5]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> (dsimp [roteExample]; norm_num))
    fun i ↦ by fin_cases i <;> dsimp <;> exact hv0 _
  rw [pointDividedDiff_three] at hq₁ hq₂; dsimp [roteExample] at hq₁ hq₂; norm_num at hq₁ hq₂
  linarith

/-- **Rote's example** (Section 2, Figure 1): existence of a $6$-point $3$rd-order positive set
in $3$-general position lying on the graph of no function with nonnegative $3$rd derivative. -/
theorem exists_rote_example :
    ∃ p : Fin 6 → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) ∧ IsKGeneralPosition 3 p ∧
      (∀ f : Fin 4 ↪o Fin 6, IsPositiveTuple 3 (p ∘ f)) ∧
      ¬ ∃ f : ℝ → ℝ, (∀ j < 3, Differentiable ℝ (iteratedDeriv j f)) ∧
        (∀ x : ℝ, 0 ≤ iteratedDeriv 3 f x) ∧ ∀ i : Fin 6, f (p i).1 = (p i).2 :=
  ⟨roteExample, roteExample_strictMono_fst, roteExample_isKGeneralPosition,
    roteExample_isPositiveTuple, roteExample_no_single_function⟩

end Papers.arxiv_1111_3824
