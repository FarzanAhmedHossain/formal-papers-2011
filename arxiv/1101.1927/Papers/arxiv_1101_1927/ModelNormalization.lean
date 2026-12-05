module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hwee Kuan Lee, "A Finite State Model for
   Time Travel", arXiv:1101.1927 (v1), https://arxiv.org/abs/1101.1927. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1101_1927.Defs

import Mathlib.MeasureTheory.OuterMeasure.Caratheodory

/-!
# Probability Normalization and Consistency Equations

Formalizes the standard Markov chain probability axioms, the Appendix A (Section IV)
factorization of the backward-loop path weight into `U`, `T_hat`, and `V`, the equivalence
between global path normalization and the `SatisfiesTV` condition, and the two-state and
three-state consistency equations from Hwee Kuan Lee, *A Finite State Model for Time Travel*
(`arXiv:1101.1927v1`, Sections II, II.A, II.D, and Appendix A / Section IV), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1101_1927.mcPathProb_nonneg`, `sum_mcPathProb_filter_last`,
  `sum_mcPathProb`, `isProbDist_mcPathProb`: probability normalization for `mcPathProb` (Eq. (4)).
- `Papers.arxiv_1101_1927.eventProb_mem_Icc`, `eventProb_univ`,
  `eventProb_union_of_disjoint`, `toOuterMeasure_prob_axioms`: finite-event probability axioms
  (Eqs. (1)–(3)).
- `Papers.arxiv_1101_1927.loopPathProb_marginal_triple`, `sum_loopPathProb_eq_prefixDist`,
  `loopPathProb_marginal_k`: Appendix A (Eqs. (22)–(26)) and Appendix B (Eq. (30)) marginal
  factorizations.
- `Papers.arxiv_1101_1927.sum_loopPathProb_eq_one_of_satisfiesTV`, `isProbDist_loopPathProb`,
  `satisfiesTV_iff_forall_prefixDist_sum_eq_one`,
  `satisfiesTV_iff_forall_prefix_chain_sum_eq_one`: reduction of global normalization (Eq. (7)) to
  `SatisfiesTV` (Eqs. (9) and (27)).
- `Papers.arxiv_1101_1927.twoState_tv_iff`, `threeState_tv_iff`,
  `threeState_tv_iff_zero_distinct`: explicit two-state (Eq. (10)) and three-state (Eq. (12))
  consistency equations.

## Source correspondence

- `9.tex`, Section II (Eqs. (1)–(9)), Section II.A (Eq. (10)),
  Section II.D (Eq. (12)), Appendix A (Section IV, Eqs. (21)–(27)), and Appendix B (Section V,
  Eq. (30)).
-/

public section

namespace Papers.arxiv_1101_1927

open Matrix ProbabilityTheory

section MarkovChainAxioms

/-- Every Markov chain path weight `mcPathProb p T π` is nonnegative when `p` and `T` are
entrywise nonnegative. -/
theorem mcPathProb_nonneg {Ω : Type*} {m : ℕ} {p : Ω → ℝ} {T : Fin m → Matrix Ω Ω ℝ}
    (hp : ∀ x, 0 ≤ p x) (hT : ∀ j a b, 0 ≤ T j a b) (π : Fin (m + 1) → Ω) :
    0 ≤ mcPathProb p T π := by
  rw [mcPathProb_apply]
  exact mul_nonneg (hp (π 0)) (Finset.prod_nonneg fun j _ ↦ hT j (π j.succ) (π j.castSucc))

private theorem stepRangeProd_castSucc {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (T : Fin (m + 1) → Matrix Ω Ω ℝ) :
    ∀ {a len : ℕ}, a + len ≤ m →
      stepRangeProd (fun j : Fin m ↦ T j.castSucc) a len = stepRangeProd T a len
  | a, 0, _ => by simp
  | a, len + 1, hle => by
      have hlt1 : a + len < m := by omega
      have hlt2 : a + len < m + 1 := by omega
      rw [stepRangeProd_succ_of_lt (fun j : Fin m ↦ T j.castSucc) hlt1,
        stepRangeProd_succ_of_lt T hlt2, stepRangeProd_castSucc T (by omega)]
      rfl

private theorem intervalTransition_castSucc {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (T : Fin (m + 1) → Matrix Ω Ω ℝ) :
    intervalTransition (fun j : Fin m ↦ T j.castSucc) 0 m = intervalTransition T 0 m := by
  rw [intervalTransition_def, intervalTransition_def]
  exact stepRangeProd_castSucc T (by omega)

/-- Summing `mcPathProb p T π` over all paths ending at `π (Fin.last m) = s` equals the
multi-step matrix-vector action `(intervalTransition T 0 m *ᵥ p) s`. -/
theorem sum_mcPathProb_filter_last {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ {m : ℕ} (p : Ω → ℝ) (T : Fin m → Matrix Ω Ω ℝ) (s : Ω),
      ∑ π : Fin (m + 1) → Ω with π (Fin.last m) = s, mcPathProb p T π =
        (intervalTransition T 0 m *ᵥ p) s
  | 0, p, T, s => by
      have hfilt :
          (Finset.univ.filter fun π : Fin 1 → Ω ↦ π (Fin.last 0) = s) = {fun _ ↦ s} := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          ext i
          rw [Fin.eq_zero i]
          exact h
        · intro h
          rw [h]
      rw [hfilt, Finset.sum_singleton, mcPathProb_apply, intervalTransition_self, one_mulVec]
      simp
  | m + 1, p, T, s => by
      have hsplit :
          (∑ π : Fin (m + 2) → Ω with π (Fin.last (m + 1)) = s, mcPathProb p T π) =
            ∑ q : Fin (m + 1) → Ω, mcPathProb p T (Fin.snoc q s) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Ω)),
          Fintype.sum_prod_type]
        simp only [Fin.snocEquiv_apply, Fin.snoc_last]
        have hite : ∀ x : Ω,
            (∑ q : Fin (m + 1) → Ω, if x = s then mcPathProb p T (Fin.snoc q x) else 0) =
              if x = s then ∑ q : Fin (m + 1) → Ω, mcPathProb p T (Fin.snoc q x) else 0 := by
          intro x
          split_ifs <;> simp
        simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      have hterm : ∀ q : Fin (m + 1) → Ω,
          mcPathProb p T (Fin.snoc q s) =
            mcPathProb p (fun j : Fin m ↦ T j.castSucc) q *
              T (Fin.last m) s (q (Fin.last m)) := by
        intro q
        simp only [mcPathProb_apply, Fin.prod_univ_castSucc, Fin.snoc_apply_zero,
          Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        ring
      rw [hsplit]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise Finset.univ (fun q : Fin (m + 1) → Ω ↦ q (Fin.last m))]
      have hfiber : ∀ sPrev : Ω,
          (∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) → Ω ↦ q (Fin.last m) = sPrev),
            mcPathProb p (fun j : Fin m ↦ T j.castSucc) q *
              T (Fin.last m) s (q (Fin.last m))) =
            (intervalTransition T 0 m *ᵥ p) sPrev * T (Fin.last m) s sPrev := by
        intro sPrev
        have hcongr :
            (∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) → Ω ↦ q (Fin.last m) = sPrev),
              mcPathProb p (fun j : Fin m ↦ T j.castSucc) q *
                T (Fin.last m) s (q (Fin.last m))) =
              ∑ q : Fin (m + 1) → Ω with q (Fin.last m) = sPrev,
                mcPathProb p (fun j : Fin m ↦ T j.castSucc) q * T (Fin.last m) s sPrev := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Finset.mem_filter] at hq
          rw [hq.2]
        rw [hcongr, ← Finset.sum_mul,
          sum_mcPathProb_filter_last p (fun j : Fin m ↦ T j.castSucc) sPrev,
          intervalTransition_castSucc]
      simp_rw [hfiber]
      have hmul :
          (∑ sPrev : Ω, (intervalTransition T 0 m *ᵥ p) sPrev * T (Fin.last m) s sPrev) =
            (T (Fin.last m) *ᵥ (intervalTransition T 0 m *ᵥ p)) s := by
        rw [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun sPrev _ ↦ mul_comm _ _
      have hlast : Fin.last m = ⟨m, Nat.lt_succ_self m⟩ := rfl
      rw [hmul, mulVec_mulVec, hlast,
        ← intervalTransition_succ_right T (Nat.zero_le m) (Nat.lt_succ_self m)]

/-- Total mass conservation for a standard Markov chain: summing `mcPathProb p T π` over all
sequences equals `∑ x, p x` (Eq. (4)). -/
theorem sum_mcPathProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (p : Ω → ℝ) {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) :
    ∑ π : Fin (m + 1) → Ω, mcPathProb p T π = ∑ x : Ω, p x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun π : Fin (m + 1) → Ω ↦ π (Fin.last m))]
  simp_rw [sum_mcPathProb_filter_last p T]
  exact sum_mulVec_of_mem_colStochastic (intervalTransition_mem_colStochastic hT 0 m)

/-- The Markov chain path weights `mcPathProb p T` form a finite probability distribution when `p`
is a probability distribution and every `T j` is column-stochastic (Eq. (4)). -/
theorem isProbDist_mcPathProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {p : Ω → ℝ} {T : Fin m → Matrix Ω Ω ℝ}
    (hp : IsProbDist p) (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) :
    IsProbDist (mcPathProb p T) := by
  rw [isProbDist_iff]
  refine ⟨mcPathProb_nonneg (fun x ↦ hp.nonneg x)
    (fun j _ _ ↦ nonneg_of_mem_colStochastic (hT j)), ?_⟩
  rw [sum_mcPathProb p hT, hp.sum_eq_one]

/-- Every finite event `A : Finset α` under `IsProbDist w` has probability in `[0, 1]`
(Eq. (1)). -/
theorem eventProb_mem_Icc {α : Type*} [Fintype α] {w : α → ℝ} (hw : IsProbDist w)
    (A : Finset α) : (∑ x ∈ A, w x) ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun x _ ↦ hw.nonneg x, ?_⟩
  calc
    ∑ x ∈ A, w x ≤ ∑ x : α, w x :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ hw.nonneg x
    _ = 1 := hw.sum_eq_one

/-- Normalization over the sample space `Finset.univ` for `IsProbDist w` (Eq. (2)). -/
theorem eventProb_univ {α : Type*} [Fintype α] {w : α → ℝ} (hw : IsProbDist w) :
    ∑ x ∈ Finset.univ, w x = 1 :=
  hw.sum_eq_one

/-- Finite additivity on disjoint finite events `A` and `B` (Eq. (3)). -/
theorem eventProb_union_of_disjoint {α : Type*} [DecidableEq α] (w : α → ℝ)
    (A B : Finset α) (hAB : Disjoint A B) :
    ∑ x ∈ A ∪ B, w x = (∑ x ∈ A, w x) + (∑ x ∈ B, w x) :=
  Finset.sum_union hAB

/-- Probability axioms (range in `[0, 1]`, unit total mass, and disjoint union additivity via
`PMF.toOuterMeasure_caratheodory`) for the outer measure induced by `hp.toPMF`. -/
theorem toOuterMeasure_prob_axioms {α : Type*} [Fintype α] {w : α → ℝ} (hp : IsProbDist w) :
    (∀ s : Set α, 0 ≤ hp.toPMF.toOuterMeasure s ∧ hp.toPMF.toOuterMeasure s ≤ 1) ∧
      hp.toPMF.toOuterMeasure Set.univ = 1 ∧
      (∀ s t : Set α, Disjoint s t →
        hp.toPMF.toOuterMeasure (s ∪ t) =
          hp.toPMF.toOuterMeasure s + hp.toPMF.toOuterMeasure t) := by
  have huniv : hp.toPMF.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff hp.toPMF Set.univ).mpr (Set.subset_univ _)
  refine ⟨fun s ↦ ⟨zero_le, ?_⟩, huniv, fun s t hst ↦ ?_⟩
  · calc
      hp.toPMF.toOuterMeasure s ≤ hp.toPMF.toOuterMeasure Set.univ :=
        hp.toPMF.toOuterMeasure.mono (Set.subset_univ s)
      _ = 1 := huniv
  · have hcar : @MeasurableSet α hp.toPMF.toOuterMeasure.caratheodory s := by
      rw [PMF.toOuterMeasure_caratheodory]
      trivial
    have hsplit :=
      (MeasureTheory.OuterMeasure.isCaratheodory_iff hp.toPMF.toOuterMeasure).mp hcar (s ∪ t)
    have h1 : (s ∪ t) ∩ s = s := Set.union_inter_cancel_left
    have h2 : (s ∪ t) \ s = t := Set.union_sdiff_cancel_left hst.inter_eq.subset
    rwa [h1, h2] at hsplit

end MarkovChainAxioms

section LoopFactorization

/-- Every backward-loop path weight `loopPathProb i₀ k p T T_hat π` is nonnegative when `p`, `T`,
and `T_hat` are entrywise nonnegative. -/
theorem loopPathProb_nonneg {Ω : Type*} {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    {p : Ω → ℝ} {T : Fin m → Matrix Ω Ω ℝ} {T_hat : Ω → Ω → Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hT : ∀ j a b, 0 ≤ T j a b) (hT_hat : ∀ a b c, 0 ≤ T_hat a b c)
    (π : Fin (m + 1) → Ω) :
    0 ≤ loopPathProb i₀ k p T T_hat π := by
  rw [loopPathProb_apply]
  refine mul_nonneg (hp (π 0)) (Finset.prod_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact hT_hat (π j.succ) (π j.castSucc) (π k)
  · exact hT j (π j.succ) (π j.castSucc)

private theorem stepRangeProd_shift {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (T : Fin m → Matrix Ω Ω ℝ) (b len : ℕ) (hble : b + len ≤ m) :
    ∀ {n : ℕ}, n ≤ len →
      stepRangeProd (fun j : Fin len ↦ T ⟨b + j.1, by omega⟩) 0 n = stepRangeProd T b n
  | 0, _ => by simp
  | n + 1, hn => by
      have hlt1 : 0 + n < len := by omega
      have hlt2 : b + n < m := by omega
      rw [stepRangeProd_succ_of_lt (fun j : Fin len ↦ T ⟨b + j.1, by omega⟩) hlt1,
        stepRangeProd_succ_of_lt T hlt2, stepRangeProd_shift T b len hble (by omega)]
      simp

private theorem intervalTransition_shift {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (T : Fin m → Matrix Ω Ω ℝ) (b len : ℕ) (hble : b + len ≤ m) :
    intervalTransition (fun j : Fin len ↦ T ⟨b + j.1, by omega⟩) 0 len =
      intervalTransition T b (b + len) := by
  rw [intervalTransition_def, intervalTransition_def]
  simp only [Nat.sub_zero, Nat.add_sub_cancel_left]
  exact stepRangeProd_shift T b len hble (le_refl len)

private def tripleVertexEquiv (a d r m : ℕ) (hm : (a + 1) + ((d + 1) + r) = m + 1) :
    Fin (a + 1) ⊕ Fin (d + 1) ⊕ Fin r ≃ Fin (m + 1) :=
  ((Equiv.refl (Fin (a + 1))).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr hm))

private def tripleEdgeEquiv (a d r m : ℕ) (hm : a + (1 + (d + r)) = m) :
    Fin a ⊕ Fin 1 ⊕ Fin d ⊕ Fin r ≃ Fin m :=
  ((Equiv.refl (Fin a)).sumCongr
    ((Equiv.refl (Fin 1)).sumCongr finSumFinEquiv)).trans
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr hm)))

private def triplePathEquiv (Ω : Type*) (a d r m : ℕ) (hm : (a + 1) + ((d + 1) + r) = m + 1) :
    (Fin (m + 1) → Ω) ≃ (Fin (a + 1) → Ω) × (Fin (d + 1) → Ω) × (Fin r → Ω) :=
  ((Equiv.piCongrLeft (fun _ ↦ Ω) (tripleVertexEquiv a d r m hm)).symm).trans
    ((Equiv.sumArrowEquivProdArrow (Fin (a + 1)) (Fin (d + 1) ⊕ Fin r) Ω).trans
      ((Equiv.refl _).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin (d + 1)) (Fin r) Ω)))

private theorem tripleVertexEquiv_inl {a d r m : ℕ} (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (x : Fin (a + 1)) :
    (tripleVertexEquiv a d r m hm (Sum.inl x)).1 = x.1 := by
  simp [tripleVertexEquiv, finSumFinEquiv_apply_left]

private theorem tripleVertexEquiv_inr_inl {a d r m : ℕ} (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (y : Fin (d + 1)) :
    (tripleVertexEquiv a d r m hm (Sum.inr (Sum.inl y))).1 = a + 1 + y.1 := by
  simp [tripleVertexEquiv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]

private theorem tripleVertexEquiv_inr_inr {a d r m : ℕ} (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (z : Fin r) :
    (tripleVertexEquiv a d r m hm (Sum.inr (Sum.inr z))).1 = a + 1 + (d + 1) + z.1 := by
  simp [tripleVertexEquiv, finSumFinEquiv_apply_right, Nat.add_assoc]

private theorem triplePathEquiv_symm_inl {Ω : Type*} {a d r m : ℕ}
    (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω) (q₃ : Fin r → Ω) (x : Fin (a + 1)) :
    ((triplePathEquiv Ω a d r m hm).symm (q₁, q₂, q₃))
      (tripleVertexEquiv a d r m hm (Sum.inl x)) = q₁ x := by
  simp [triplePathEquiv]

private theorem triplePathEquiv_symm_inr_inl {Ω : Type*} {a d r m : ℕ}
    (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω) (q₃ : Fin r → Ω) (y : Fin (d + 1)) :
    ((triplePathEquiv Ω a d r m hm).symm (q₁, q₂, q₃))
      (tripleVertexEquiv a d r m hm (Sum.inr (Sum.inl y))) = q₂ y := by
  simp [triplePathEquiv]

private theorem triplePathEquiv_symm_inr_inr {Ω : Type*} {a d r m : ℕ}
    (hm : (a + 1) + ((d + 1) + r) = m + 1)
    (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω) (q₃ : Fin r → Ω) (z : Fin r) :
    ((triplePathEquiv Ω a d r m hm).symm (q₁, q₂, q₃))
      (tripleVertexEquiv a d r m hm (Sum.inr (Sum.inr z))) = q₃ z := by
  simp [triplePathEquiv]

private theorem sum_suffix_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {r : ℕ}
    (T_suf : Fin r → Matrix Ω Ω ℝ) (hT_suf : ∀ j : Fin r, T_suf j ∈ colStochastic ℝ Ω)
    (sFut : Ω) :
    ∑ q₃ : Fin r → Ω,
      ∏ j : Fin r, T_suf j ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j.succ)
        ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j.castSucc) = 1 := by
  have hsum :
      ∑ π : Fin (r + 1) → Ω, mcPathProb (Pi.single sFut (1 : ℝ)) T_suf π = 1 := by
    rw [sum_mcPathProb (Pi.single sFut (1 : ℝ)) hT_suf]
    simp
  rw [← hsum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Ω)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, mcPathProb_apply, Fin.cons_zero]
  rw [Finset.sum_congr rfl (fun x _ ↦ Finset.mul_sum Finset.univ _ _ |>.symm)]
  have hsingle : ∀ x : Ω,
      (Pi.single sFut (1 : ℝ) : Ω → ℝ) x *
          ∑ q₃ : Fin r → Ω, ∏ j : Fin r,
            T_suf j ((Fin.cons (α := fun _ ↦ Ω) x q₃) j.succ)
              ((Fin.cons (α := fun _ ↦ Ω) x q₃) j.castSucc) =
        if x = sFut then
          ∑ q₃ : Fin r → Ω, ∏ j : Fin r,
            T_suf j ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j.succ)
              ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j.castSucc)
        else 0 := by
    intro x
    rcases eq_or_ne x sFut with rfl | hne
    · simp
    · simp [hne]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private theorem sum_middle_eq_loopForward {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (T_mid : Fin d → Matrix Ω Ω ℝ) (sCurr sFut : Ω) :
    (∑ q₂ : Fin (d + 1) → Ω with q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut,
      ∏ j : Fin d, T_mid j (q₂ j.succ) (q₂ j.castSucc)) =
      intervalTransition T_mid 0 d sFut sCurr := by
  have hrew :
      (∑ q₂ : Fin (d + 1) → Ω with q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut,
        ∏ j : Fin d, T_mid j (q₂ j.succ) (q₂ j.castSucc)) =
      ∑ q₂ : Fin (d + 1) → Ω with q₂ (Fin.last d) = sFut,
        mcPathProb (Pi.single sCurr (1 : ℝ)) T_mid q₂ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [mcPathProb_apply]
    by_cases h1 : q₂ 0 = sCurr <;> by_cases h2 : q₂ (Fin.last d) = sFut <;> simp [h1, h2]
  rw [hrew, sum_mcPathProb_filter_last (Pi.single sCurr (1 : ℝ)) T_mid sFut, mulVec, dotProduct]
  have hterm : ∀ x : Ω,
      intervalTransition T_mid 0 d sFut x * (Pi.single sCurr (1 : ℝ) : Ω → ℝ) x =
        if x = sCurr then intervalTransition T_mid 0 d sFut sCurr else 0 := by
    intro x
    rcases eq_or_ne x sCurr with rfl | hne
    · simp
    · simp [hne]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Appendix A (Section IV, Eqs. (22)–(26)) marginalization at
`(π i₀.castSucc, π i₀.succ, π k)`: summing over all paths passing through `sPrev`, `sCurr`, `sFut`
yields `U(sPrev) * T_hat(sCurr|sPrev,sFut) * V(sFut|sCurr)`. -/
theorem loopPathProb_marginal_triple {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    (p : Ω → ℝ) {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω)
    (T_hat : Ω → Ω → Ω → ℝ) (sPrev sCurr sFut : Ω) :
    ∑ π : Fin (m + 1) → Ω with π i₀.castSucc = sPrev ∧ π i₀.succ = sCurr ∧ π k = sFut,
      loopPathProb i₀ k p T T_hat π =
      prefixDist T i₀ p sPrev * T_hat sCurr sPrev sFut * loopForwardMatrix T i₀ k sFut sCurr := by
  let a : ℕ := i₀.1
  let d : ℕ := k.1 - (i₀.1 + 1)
  let r : ℕ := m - k.1
  have hle1 : i₀.1 + 1 ≤ k.1 := hik
  have hle2 : k.1 ≤ m := Fin.is_le k
  have hvm : (a + 1) + ((d + 1) + r) = m + 1 := by omega
  have hem : a + (1 + (d + r)) = m := by omega
  let T_pre : Fin a → Matrix Ω Ω ℝ := fun j ↦ T ⟨j.1, by omega⟩
  let T_mid : Fin d → Matrix Ω Ω ℝ := fun j ↦ T ⟨a + 1 + j.1, by omega⟩
  let T_suf : Fin r → Matrix Ω Ω ℝ := fun j ↦ T ⟨a + 1 + d + j.1, by omega⟩
  have h0_eq : (0 : Fin (m + 1)) = tripleVertexEquiv a d r m hvm (Sum.inl 0) := by
    ext; simp [tripleVertexEquiv_inl]
  have hi₀_cast_eq : i₀.castSucc = tripleVertexEquiv a d r m hvm (Sum.inl (Fin.last a)) := by
    ext; simp [tripleVertexEquiv_inl, a]
  have hi₀_succ_eq : i₀.succ = tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inl 0)) := by
    ext; simp [tripleVertexEquiv_inr_inl, a]
  have hk_eq : k = tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inl (Fin.last d))) := by
    ext; simp [tripleVertexEquiv_inr_inl, a, d]; omega
  have he_pre : ∀ j₁ : Fin a,
      (tripleEdgeEquiv a d r m hem (Sum.inl j₁) : Fin m) = ⟨j₁.1, by omega⟩ := by
    intro j₁; ext; simp [tripleEdgeEquiv, finSumFinEquiv_apply_left]
  have he_loop :
      (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inl 0)) : Fin m) = i₀ := by
    ext; simp [tripleEdgeEquiv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, a]
  have he_mid : ∀ j₂ : Fin d,
      (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inl j₂))) : Fin m) =
        ⟨a + 1 + j₂.1, by omega⟩ := by
    intro j₂
    ext
    simp [tripleEdgeEquiv, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Nat.add_assoc]
  have he_suf : ∀ j₃ : Fin r,
      (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃))) : Fin m) =
        ⟨a + 1 + d + j₃.1, by omega⟩ := by
    intro j₃
    ext
    simp [tripleEdgeEquiv, finSumFinEquiv_apply_right, Nat.add_assoc]
  have hfactor : ∀ (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω) (q₃ : Fin r → Ω),
      loopPathProb i₀ k p T T_hat ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) =
        mcPathProb p T_pre q₁ * T_hat (q₂ 0) (q₁ (Fin.last a)) (q₂ (Fin.last d)) *
          (∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)) *
          (∏ j₃ : Fin r,
            T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.succ)
              ((Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.castSucc)) := by
    intro q₁ q₂ q₃
    let π := (triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)
    have hp0 : ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) 0 = q₁ 0 := by
      simpa [h0_eq] using triplePathEquiv_symm_inl hvm q₁ q₂ q₃ 0
    have hpre_prod :
        (∏ j₁ : Fin a,
          let j := tripleEdgeEquiv a d r m hem (Sum.inl j₁)
          if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
          else T j (π j.succ) (π j.castSucc)) =
          ∏ j₁ : Fin a, T_pre j₁ (q₁ j₁.succ) (q₁ j₁.castSucc) := by
      refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
      dsimp only
      have hne : (tripleEdgeEquiv a d r m hem (Sum.inl j₁) : Fin m) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; simp [he_pre, a] at this; omega
      have hc : (tripleEdgeEquiv a d r m hem (Sum.inl j₁)).castSucc =
          tripleVertexEquiv a d r m hvm (Sum.inl j₁.castSucc) := by
        ext; simp [he_pre, tripleVertexEquiv_inl]
      have hs : (tripleEdgeEquiv a d r m hem (Sum.inl j₁)).succ =
          tripleVertexEquiv a d r m hvm (Sum.inl j₁.succ) := by
        ext; simp [he_pre, tripleVertexEquiv_inl]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hc, hs, he_pre]
      simp only [π, triplePathEquiv_symm_inl, T_pre]
    have hloop_fac :
        (let j := tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inl 0))
        if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
        else T j (π j.succ) (π j.castSucc)) =
          T_hat (q₂ 0) (q₁ (Fin.last a)) (q₂ (Fin.last d)) := by
      dsimp only
      rw [he_loop, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hi₀_cast_eq, hi₀_succ_eq, hk_eq]
      simp [π, triplePathEquiv_symm_inl, triplePathEquiv_symm_inr_inl]
    have hmid_prod :
        (∏ j₂ : Fin d,
          let j := tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inl j₂)))
          if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
          else T j (π j.succ) (π j.castSucc)) =
          ∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc) := by
      refine Finset.prod_congr rfl fun j₂ _ ↦ ?_
      dsimp only
      have hne : (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inl j₂))) : Fin m) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; simp [he_mid, a] at this; omega
      have hc : (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inl j₂)))).castSucc =
          tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inl j₂.castSucc)) := by
        ext; simp [he_mid, tripleVertexEquiv_inr_inl]
      have hs : (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inl j₂)))).succ =
          tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inl j₂.succ)) := by
        ext; simp [he_mid, tripleVertexEquiv_inr_inl]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hc, hs, he_mid]
      simp only [π, triplePathEquiv_symm_inr_inl, T_mid]
    have hsuf_prod :
        (∏ j₃ : Fin r,
          let j := tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))
          if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
          else T j (π j.succ) (π j.castSucc)) =
          ∏ j₃ : Fin r,
            T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.succ)
              ((Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.castSucc) := by
      refine Finset.prod_congr rfl fun j₃ _ ↦ ?_
      dsimp only
      have hne : (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃))) : Fin m) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; simp [he_suf, a] at this; omega
      have hs : (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))).succ =
          tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inr j₃)) := by
        ext; simp [he_suf, tripleVertexEquiv_inr_inr]; omega
      have hpi_s : π (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))).succ =
          (Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.succ := by
        rw [hs]
        dsimp only [π]
        rw [triplePathEquiv_symm_inr_inr, Fin.cons_succ]
      have hpi_c : π (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))).castSucc =
          (Fin.cons (α := fun _ ↦ Ω) (q₂ (Fin.last d)) q₃) j₃.castSucc := by
        by_cases hj0 : j₃.1 = 0
        · have hj3 : j₃.castSucc = (0 : Fin (r + 1)) := by ext; exact hj0
          have hc0 :
              (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))).castSucc =
                tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inl (Fin.last d))) := by
            ext; simp [he_suf, tripleVertexEquiv_inr_inl, hj0]
          rw [hc0]
          dsimp only [π]
          rw [triplePathEquiv_symm_inr_inl, hj3, Fin.cons_zero]
        · let j' : Fin r := ⟨j₃.1 - 1, by omega⟩
          have hj3 : j₃.castSucc = j'.succ := by ext; simp [j']; omega
          have hcs :
              (tripleEdgeEquiv a d r m hem (Sum.inr (Sum.inr (Sum.inr j₃)))).castSucc =
                tripleVertexEquiv a d r m hvm (Sum.inr (Sum.inr j')) := by
            ext; simp [he_suf, tripleVertexEquiv_inr_inr, j']; omega
          rw [hcs]
          dsimp only [π]
          rw [triplePathEquiv_symm_inr_inr, hj3, Fin.cons_succ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hpi_s, hpi_c, he_suf]
    rw [loopPathProb_apply, hp0,
      ← Equiv.prod_comp (tripleEdgeEquiv a d r m hem)]
    simp only [Fintype.prod_sum_type, Fin.prod_univ_one]
    rw [hpre_prod, hloop_fac, hmid_prod, hsuf_prod, mcPathProb_apply]
    ring
  rw [Finset.sum_filter,
    ← Equiv.sum_comp (triplePathEquiv Ω a d r m hvm).symm,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcond : ∀ (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω) (q₃ : Fin r → Ω),
      (if ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) i₀.castSucc = sPrev ∧
          ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) i₀.succ = sCurr ∧
          ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) k = sFut then
        loopPathProb i₀ k p T T_hat ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃))
      else 0) =
      if q₁ (Fin.last a) = sPrev then
        if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
          (mcPathProb p T_pre q₁ * T_hat sCurr sPrev sFut) *
            (∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)) *
            (∏ j₃ : Fin r,
              T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.succ)
                ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.castSucc))
        else 0
      else 0 := by
    intro q₁ q₂ q₃
    have h1 :
        ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) i₀.castSucc = q₁ (Fin.last a) := by
      rw [hi₀_cast_eq, triplePathEquiv_symm_inl]
    have h2 : ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) i₀.succ = q₂ 0 := by
      rw [hi₀_succ_eq, triplePathEquiv_symm_inr_inl]
    have h3 : ((triplePathEquiv Ω a d r m hvm).symm (q₁, q₂, q₃)) k = q₂ (Fin.last d) := by
      rw [hk_eq, triplePathEquiv_symm_inr_inl]
    rw [h1, h2, h3]
    by_cases hq1 : q₁ (Fin.last a) = sPrev <;>
      by_cases hq2 : q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hq1, hq2⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hq1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hq2 hn),
        hfactor, hq1, hq2.1, hq2.2]
    · simp [hq1, hq2]
    · simp [hq1]
    · simp [hq1]
  simp_rw [hcond]
  have hT_pre_eq : T_pre = fun j : Fin a ↦ T ⟨0 + j.1, by omega⟩ := by
    ext j
    simp [T_pre]
  have hsum_pre :
      (∑ q₁ : Fin (a + 1) → Ω, if q₁ (Fin.last a) = sPrev then mcPathProb p T_pre q₁ else 0) =
        prefixDist T i₀ p sPrev := by
    rw [← Finset.sum_filter, sum_mcPathProb_filter_last p T_pre sPrev, hT_pre_eq,
      intervalTransition_shift T 0 a (by omega), Nat.zero_add, prefixDist_apply]
  have hsum_mid :
      (∑ q₂ : Fin (d + 1) → Ω,
        if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
          ∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)
        else 0) =
        loopForwardMatrix T i₀ k sFut sCurr := by
    rw [← Finset.sum_filter, sum_middle_eq_loopForward T_mid sCurr sFut,
      intervalTransition_shift T (a + 1) d (by omega), loopForwardMatrix_apply]
    have hk_add : a + 1 + d = k.1 := by omega
    rw [hk_add]
  have hsum_suf :
      (∑ q₃ : Fin r → Ω,
        ∏ j₃ : Fin r,
          T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.succ)
            ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.castSucc)) = 1 :=
    sum_suffix_eq_one T_suf (fun j ↦ hT _) sFut
  let S₃ : ℝ := ∑ q₃ : Fin r → Ω,
    ∏ j₃ : Fin r,
      T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.succ)
        ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.castSucc)
  let S₂ : ℝ := ∑ q₂ : Fin (d + 1) → Ω,
    if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
      ∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)
    else 0
  let S₁ : ℝ := ∑ q₁ : Fin (a + 1) → Ω,
    if q₁ (Fin.last a) = sPrev then mcPathProb p T_pre q₁ else 0
  have hS3 : ∀ (q₁ : Fin (a + 1) → Ω) (q₂ : Fin (d + 1) → Ω),
      (∑ q₃ : Fin r → Ω,
        if q₁ (Fin.last a) = sPrev then
          if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
            (mcPathProb p T_pre q₁ * T_hat sCurr sPrev sFut) *
              (∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)) *
              (∏ j₃ : Fin r,
                T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.succ)
                  ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.castSucc))
          else 0
        else 0) =
      if q₁ (Fin.last a) = sPrev then
        (mcPathProb p T_pre q₁ * T_hat sCurr sPrev sFut * S₃) *
          (if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
            ∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)
          else 0)
      else 0 := by
    intro q₁ q₂
    by_cases hq1 : q₁ (Fin.last a) = sPrev <;>
      by_cases hq2 : q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut
    · simp only [hq1, hq2, and_self, ↓reduceIte]
      rw [← Finset.mul_sum]
      ring
    · simp [hq1, hq2]
    · simp [hq1]
    · simp [hq1]
  have hS2 : ∀ q₁ : Fin (a + 1) → Ω,
      (∑ q₂ : Fin (d + 1) → Ω,
        if q₁ (Fin.last a) = sPrev then
          (mcPathProb p T_pre q₁ * T_hat sCurr sPrev sFut * S₃) *
            (if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
              ∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)
            else 0)
        else 0) =
      (if q₁ (Fin.last a) = sPrev then mcPathProb p T_pre q₁ else 0) *
        (T_hat sCurr sPrev sFut * S₂ * S₃) := by
    intro q₁
    by_cases hq1 : q₁ (Fin.last a) = sPrev
    · simp only [hq1, ↓reduceIte]
      rw [← Finset.mul_sum]
      ring
    · simp [hq1]
  calc
    (∑ q₁ : Fin (a + 1) → Ω, ∑ q₂ : Fin (d + 1) → Ω, ∑ q₃ : Fin r → Ω,
      if q₁ (Fin.last a) = sPrev then
        if q₂ 0 = sCurr ∧ q₂ (Fin.last d) = sFut then
          (mcPathProb p T_pre q₁ * T_hat sCurr sPrev sFut) *
            (∏ j₂ : Fin d, T_mid j₂ (q₂ j₂.succ) (q₂ j₂.castSucc)) *
            (∏ j₃ : Fin r,
              T_suf j₃ ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.succ)
                ((Fin.cons (α := fun _ ↦ Ω) sFut q₃) j₃.castSucc))
        else 0
      else 0)
      = ∑ q₁ : Fin (a + 1) → Ω,
          (if q₁ (Fin.last a) = sPrev then mcPathProb p T_pre q₁ else 0) *
            (T_hat sCurr sPrev sFut * S₂ * S₃) := by
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.sum_congr rfl (fun q₂ _ ↦ hS3 q₁ q₂), hS2 q₁]
    _ = S₁ * T_hat sCurr sPrev sFut * S₂ * S₃ := by
        rw [← Finset.sum_mul]
        change S₁ * (T_hat sCurr sPrev sFut * S₂ * S₃) = _
        ring
    _ = prefixDist T i₀ p sPrev * T_hat sCurr sPrev sFut *
          loopForwardMatrix T i₀ k sFut sCurr := by
        rw [show S₁ = prefixDist T i₀ p sPrev from hsum_pre,
          show S₂ = loopForwardMatrix T i₀ k sFut sCurr from hsum_mid,
          show S₃ = 1 from hsum_suf, mul_one]

/-- Appendix A total sum formula (Section IV, Eqs. (22)–(26)): summing `loopPathProb` over all
paths factors through `U`, `T_hat`, and `V`. -/
theorem sum_loopPathProb_eq_prefixDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    (p : Ω → ℝ) {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω)
    (T_hat : Ω → Ω → Ω → ℝ) :
    ∑ π : Fin (m + 1) → Ω, loopPathProb i₀ k p T T_hat π =
      ∑ sPrev : Ω, prefixDist T i₀ p sPrev *
        ∑ sCurr : Ω, ∑ sFut : Ω,
          T_hat sCurr sPrev sFut * loopForwardMatrix T i₀ k sFut sCurr := by
  rw [← Finset.sum_fiberwise Finset.univ
    (fun π : Fin (m + 1) → Ω ↦ (π i₀.castSucc, π i₀.succ, π k))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sCurr _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sFut _ ↦ ?_
  have hfilt :
      (Finset.univ.filter fun π : Fin (m + 1) → Ω ↦
        (π i₀.castSucc, π i₀.succ, π k) = (sPrev, sCurr, sFut)) =
      Finset.univ.filter fun π : Fin (m + 1) → Ω ↦
        π i₀.castSucc = sPrev ∧ π i₀.succ = sCurr ∧ π k = sFut := by
    ext π
    simp [Prod.ext_iff]
  rw [hfilt, loopPathProb_marginal_triple hik p hT T_hat sPrev sCurr sFut, mul_assoc]

/-- Marginal probability at future time `k` (Appendix B / Section V, Eq. (30)): summing
`loopPathProb` over all paths with `π k = sFut`. -/
theorem loopPathProb_marginal_k {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    (p : Ω → ℝ) {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω)
    (T_hat : Ω → Ω → Ω → ℝ) (sFut : Ω) :
    ∑ π : Fin (m + 1) → Ω with π k = sFut, loopPathProb i₀ k p T T_hat π =
      ∑ sPrev : Ω, prefixDist T i₀ p sPrev *
        ∑ sCurr : Ω, T_hat sCurr sPrev sFut * loopForwardMatrix T i₀ k sFut sCurr := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun π : Fin (m + 1) → Ω ↦ π k = sFut)
    (fun π : Fin (m + 1) → Ω ↦ (π i₀.castSucc, π i₀.succ))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sCurr _ ↦ ?_
  have hfilt :
      ((Finset.univ.filter fun π : Fin (m + 1) → Ω ↦ π k = sFut).filter
        fun π : Fin (m + 1) → Ω ↦ (π i₀.castSucc, π i₀.succ) = (sPrev, sCurr)) =
      Finset.univ.filter fun π : Fin (m + 1) → Ω ↦
        π i₀.castSucc = sPrev ∧ π i₀.succ = sCurr ∧ π k = sFut := by
    ext π
    simp [Prod.ext_iff]
    tauto
  rw [hfilt, loopPathProb_marginal_triple hik p hT T_hat sPrev sCurr sFut, mul_assoc]

/-- Sufficiency of `SatisfiesTV` for global normalization `∑ π, loopPathProb i₀ k p T T_hat π = 1`
(Eqs. (7) and (9)). -/
theorem sum_loopPathProb_eq_one_of_satisfiesTV {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    {p : Ω → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω)
    {T_hat : Ω → Ω → Ω → ℝ} (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k)) :
    ∑ π : Fin (m + 1) → Ω, loopPathProb i₀ k p T T_hat π = 1 := by
  rw [sum_loopPathProb_eq_prefixDist hik p hT T_hat]
  have hsum : ∀ sPrev : Ω,
      prefixDist T i₀ p sPrev *
          ∑ sCurr : Ω, ∑ sFut : Ω,
            T_hat sCurr sPrev sFut * loopForwardMatrix T i₀ k sFut sCurr =
        prefixDist T i₀ p sPrev := by
    intro sPrev
    rw [satisfiesTV_iff.mp hTV sPrev, mul_one]
  simp_rw [hsum]
  exact (isProbDist_prefixDist hT hp i₀).sum_eq_one

/-- Under local conditional constraints `IsLoopCondProb T_hat` and global consistency
`SatisfiesTV`, `loopPathProb i₀ k p T T_hat` is a finite probability distribution. -/
theorem isProbDist_loopPathProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    {p : Ω → ℝ} (hp : IsProbDist p)
    {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω)
    {T_hat : Ω → Ω → Ω → ℝ} (hT_hat : IsLoopCondProb T_hat)
    (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k)) :
    IsProbDist (loopPathProb i₀ k p T T_hat) := by
  rw [isProbDist_iff]
  refine ⟨loopPathProb_nonneg (fun x ↦ hp.nonneg x)
    (fun j _ _ ↦ nonneg_of_mem_colStochastic (hT j)) hT_hat.nonneg, ?_⟩
  exact sum_loopPathProb_eq_one_of_satisfiesTV hik hp hT hTV

/-- Appendix A (Section IV, Eqs. (26)–(27)) reduction: universal normalization over all
probability distributions `U` is equivalent to `SatisfiesTV T_hat V`. -/
theorem satisfiesTV_iff_forall_prefixDist_sum_eq_one {Ω : Type*} [Fintype Ω]
    (T_hat : Ω → Ω → Ω → ℝ) (V : Matrix Ω Ω ℝ) :
    (∀ U : Ω → ℝ, IsProbDist U →
      ∑ sPrev : Ω, U sPrev *
        ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr = 1) ↔
      SatisfiesTV T_hat V := by
  classical
  constructor
  · intro h
    rw [satisfiesTV_iff]
    intro sPrev
    have hU := h (Pi.single sPrev (1 : ℝ)) (isProbDist_pi_single sPrev)
    have hterm : ∀ x : Ω,
        (Pi.single sPrev (1 : ℝ) : Ω → ℝ) x *
            ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr x sFut * V sFut sCurr =
          if x = sPrev then
            ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr
          else 0 := by
      intro x
      rcases eq_or_ne x sPrev with rfl | hne
      · simp
      · simp [hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ] at hU
    simpa using hU
  · intro hTV U hU
    have hterm : ∀ sPrev : Ω,
        U sPrev * ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr = U sPrev := by
      intro sPrev
      rw [satisfiesTV_iff.mp hTV sPrev, mul_one]
    simp_rw [hterm]
    exact hU.sum_eq_one

private theorem loopForwardMatrix_congr_gt {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    {i₀ : Fin m} {k : Fin (m + 1)} {T T' : Fin m → Matrix Ω Ω ℝ}
    (hAgree : ∀ j : Fin m, i₀ < j → T' j = T j) :
    loopForwardMatrix T' i₀ k = loopForwardMatrix T i₀ k := by
  rw [loopForwardMatrix_def, loopForwardMatrix_def,
    intervalTransition_def, intervalTransition_def]
  have hstep : ∀ len : ℕ, (i₀.1 + 1) + len ≤ m →
      stepRangeProd T' (i₀.1 + 1) len = stepRangeProd T (i₀.1 + 1) len := by
    intro len hle
    induction len with
    | zero => simp
    | succ len ih =>
        have hlt : (i₀.1 + 1) + len < m := by omega
        rw [stepRangeProd_succ_of_lt T' hlt, stepRangeProd_succ_of_lt T hlt, ih (by omega)]
        have hgt : i₀ < ⟨i₀.1 + 1 + len, hlt⟩ := by
          change i₀.1 < i₀.1 + 1 + len
          omega
        rw [hAgree ⟨i₀.1 + 1 + len, hlt⟩ hgt]
  exact hstep (k.1 - (i₀.1 + 1)) (by have := Fin.is_le k; omega)

private theorem prefixDist_one_eq_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (i₀ : Fin m) (p : Ω → ℝ) {T' : Fin m → Matrix Ω Ω ℝ}
    (hT'_le : ∀ j : Fin m, ¬ i₀ < j → T' j = 1) :
    prefixDist T' i₀ p = p := by
  have hstep : ∀ len : ℕ, len ≤ i₀.1 → stepRangeProd T' 0 len = 1 := by
    intro len hle
    induction len with
    | zero => simp
    | succ len ih =>
        have hlt : 0 + len < m := by omega
        rw [stepRangeProd_succ_of_lt T' hlt, ih (by omega)]
        have hnot : ¬ i₀ < ⟨0 + len, hlt⟩ := by
          change ¬ i₀.1 < 0 + len
          omega
        rw [hT'_le ⟨0 + len, hlt⟩ hnot, one_mul]
  rw [prefixDist_def, intervalTransition_def, Nat.sub_zero, hstep i₀.1 (le_refl _), one_mulVec]

/-- Appendix A (Section IV, Eqs. (26)–(27)) characterization of `SatisfiesTV`: holding the
post-loop transition matrices `j > i₀` (and hence `V`) fixed while varying `(p, T')` on the
prefix, global normalization `∑ π, loopPathProb i₀ k p T' T_hat π = 1` holds identically if and
only if `SatisfiesTV T_hat (loopForwardMatrix T i₀ k)`. -/
theorem satisfiesTV_iff_forall_prefix_chain_sum_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)} (hik : i₀.succ ≤ k)
    {T : Fin m → Matrix Ω Ω ℝ} (hT : ∀ j : Fin m, i₀ < j → T j ∈ colStochastic ℝ Ω)
    (T_hat : Ω → Ω → Ω → ℝ) :
    (∀ (p : Ω → ℝ) (T' : Fin m → Matrix Ω Ω ℝ), IsProbDist p →
      (∀ j : Fin m, T' j ∈ colStochastic ℝ Ω) →
      (∀ j : Fin m, i₀ < j → T' j = T j) →
      ∑ π : Fin (m + 1) → Ω, loopPathProb i₀ k p T' T_hat π = 1) ↔
      SatisfiesTV T_hat (loopForwardMatrix T i₀ k) := by
  constructor
  · intro h
    rw [satisfiesTV_iff]
    intro sPrev
    let p : Ω → ℝ := Pi.single sPrev 1
    let T' : Fin m → Matrix Ω Ω ℝ := fun j ↦ if i₀ < j then T j else 1
    have hp : IsProbDist p := isProbDist_pi_single sPrev
    have hT' : ∀ j : Fin m, T' j ∈ colStochastic ℝ Ω := by
      intro j
      dsimp only [T']
      split_ifs with hj
      · exact hT j hj
      · exact Submonoid.one_mem (colStochastic ℝ Ω)
    have hAgree : ∀ j : Fin m, i₀ < j → T' j = T j := by
      intro j hj
      simp [T', hj]
    have hT'_le : ∀ j : Fin m, ¬ i₀ < j → T' j = 1 := by
      intro j hj
      simp [T', hj]
    have htot := h p T' hp hT' hAgree
    rw [sum_loopPathProb_eq_prefixDist hik p hT' T_hat,
      loopForwardMatrix_congr_gt hAgree, prefixDist_one_eq_self i₀ p hT'_le] at htot
    have hterm : ∀ x : Ω,
        p x * ∑ sCurr : Ω, ∑ sFut : Ω,
            T_hat sCurr x sFut * loopForwardMatrix T i₀ k sFut sCurr =
          if x = sPrev then
            ∑ sCurr : Ω, ∑ sFut : Ω,
              T_hat sCurr sPrev sFut * loopForwardMatrix T i₀ k sFut sCurr
          else 0 := by
      intro x
      dsimp only [p]
      rcases eq_or_ne x sPrev with rfl | hne
      · simp
      · simp [hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ] at htot
    simpa using htot
  · intro hTV p T' hp hT' hAgree
    have hTV' : SatisfiesTV T_hat (loopForwardMatrix T' i₀ k) := by
      rwa [loopForwardMatrix_congr_gt hAgree]
    exact sum_loopPathProb_eq_one_of_satisfiesTV hik hp hT' hTV'

end LoopFactorization

section ConsistencyEquations

/-- Two-state consistency equation (Eq. (10), Section II.A): under local column normalization
of `T_hat` and `V`, `SatisfiesTV T_hat V` holds if and only if
`(T_hat 0 sPrev 1 - T_hat 0 sPrev 0) * (V 1 0 - V 1 1) = 0` for every `sPrev : Fin 2`. -/
theorem twoState_tv_iff {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ} {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hT_hat : ∀ b c : Fin 2, ∑ a : Fin 2, T_hat a b c = 1)
    (hV : ∀ c : Fin 2, ∑ r : Fin 2, V r c = 1) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 2, (T_hat 0 sPrev 1 - T_hat 0 sPrev 0) * (V 1 0 - V 1 1) = 0 := by
  rw [satisfiesTV_iff]
  refine forall_congr' fun sPrev ↦ ?_
  have ht0 := hT_hat sPrev 0
  have ht1 := hT_hat sPrev 1
  have hv0 := hV 0
  have hv1 := hV 1
  rw [Fin.sum_univ_two] at ht0 ht1 hv0 hv1
  simp only [Fin.sum_univ_two]
  have hid :
      (T_hat 0 sPrev 0 * V 0 0 + T_hat 0 sPrev 1 * V 1 0) +
          (T_hat 1 sPrev 0 * V 0 1 + T_hat 1 sPrev 1 * V 1 1) - 1 =
        (T_hat 0 sPrev 1 - T_hat 0 sPrev 0) * (V 1 0 - V 1 1) := by
    linear_combination
      T_hat 0 sPrev 0 * hv0 + T_hat 1 sPrev 0 * hv1 +
        (1 - V 1 1) * ht0 + V 1 1 * ht1
  constructor <;> intro h <;> linarith

/-- Two-state consistency equation (Eq. (10)) specialized to `IsLoopCondProb T_hat` and
`V ∈ colStochastic ℝ (Fin 2)`. -/
theorem twoState_tv_iff_of_colStochastic {T_hat : Fin 2 → Fin 2 → Fin 2 → ℝ}
    {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hT_hat : IsLoopCondProb T_hat) (hV : V ∈ colStochastic ℝ (Fin 2)) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 2, (T_hat 0 sPrev 1 - T_hat 0 sPrev 0) * (V 1 0 - V 1 1) = 0 :=
  twoState_tv_iff hT_hat.sum_eq_one (sum_col_of_mem_colStochastic hV)

/-- Three-state consistency equation (Eq. (12), Section II.D): when `T_hat · · 0 = N` and
`T_hat · · 1 = T_hat · · 2 = S`, under column normalization `SatisfiesTV T_hat V` holds iff
`(N 1 sPrev - S 1 sPrev) * (V 0 1 - V 0 0) + (N 2 sPrev - S 2 sPrev) * (V 0 2 - V 0 0) = 0`
for all `sPrev : Fin 3`. -/
theorem threeState_tv_iff {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {N S V : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = S a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = S a b)
    (hNcol : ∀ b : Fin 3, ∑ a : Fin 3, N a b = 1)
    (hScol : ∀ b : Fin 3, ∑ a : Fin 3, S a b = 1)
    (hVcol : ∀ c : Fin 3, ∑ r : Fin 3, V r c = 1) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 3,
        (N 1 sPrev - S 1 sPrev) * (V 0 1 - V 0 0) +
          (N 2 sPrev - S 2 sPrev) * (V 0 2 - V 0 0) = 0 := by
  rw [satisfiesTV_iff]
  refine forall_congr' fun sPrev ↦ ?_
  have hn := hNcol sPrev
  have hs := hScol sPrev
  have hv0 := hVcol 0
  have hv1 := hVcol 1
  have hv2 := hVcol 2
  rw [Fin.sum_univ_three] at hn hs hv0 hv1 hv2
  simp only [Fin.sum_univ_three, hN, hS1, hS2]
  have hid :
      (N 0 sPrev * V 0 0 + S 0 sPrev * V 1 0 + S 0 sPrev * V 2 0) +
          (N 1 sPrev * V 0 1 + S 1 sPrev * V 1 1 + S 1 sPrev * V 2 1) +
          (N 2 sPrev * V 0 2 + S 2 sPrev * V 1 2 + S 2 sPrev * V 2 2) - 1 =
        (N 1 sPrev - S 1 sPrev) * (V 0 1 - V 0 0) +
          (N 2 sPrev - S 2 sPrev) * (V 0 2 - V 0 0) := by
    linear_combination
      V 0 0 * hn + (1 - V 0 0) * hs +
        S 0 sPrev * hv0 + S 1 sPrev * hv1 + S 2 sPrev * hv2
  constructor <;> intro h <;> linarith

/-- Three-state consistency equation (Eq. (12)) specialized to column-stochastic `N`, `S`, and
`V`. -/
theorem threeState_tv_iff_of_colStochastic {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {N S V : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : ∀ a b : Fin 3, T_hat a b 0 = N a b)
    (hS1 : ∀ a b : Fin 3, T_hat a b 1 = S a b)
    (hS2 : ∀ a b : Fin 3, T_hat a b 2 = S a b)
    (hNcol : N ∈ colStochastic ℝ (Fin 3))
    (hScol : S ∈ colStochastic ℝ (Fin 3))
    (hVcol : V ∈ colStochastic ℝ (Fin 3)) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 3,
        (N 1 sPrev - S 1 sPrev) * (V 0 1 - V 0 0) +
          (N 2 sPrev - S 2 sPrev) * (V 0 2 - V 0 0) = 0 :=
  threeState_tv_iff hN hS1 hS2 (sum_col_of_mem_colStochastic hNcol)
    (sum_col_of_mem_colStochastic hScol) (sum_col_of_mem_colStochastic hVcol)

/-- Symmetric three-state consistency equation (Eq. (12)) for Section II.F, where `T_hat · · 0 = S`
and `T_hat · · 1 = T_hat · · 2 = N`. -/
theorem threeState_tv_iff_zero_distinct {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {N S V : Matrix (Fin 3) (Fin 3) ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = S a b)
    (hN1 : ∀ a b : Fin 3, T_hat a b 1 = N a b)
    (hN2 : ∀ a b : Fin 3, T_hat a b 2 = N a b)
    (hNcol : ∀ b : Fin 3, ∑ a : Fin 3, N a b = 1)
    (hScol : ∀ b : Fin 3, ∑ a : Fin 3, S a b = 1)
    (hVcol : ∀ c : Fin 3, ∑ r : Fin 3, V r c = 1) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 3,
        (S 1 sPrev - N 1 sPrev) * (V 0 1 - V 0 0) +
          (S 2 sPrev - N 2 sPrev) * (V 0 2 - V 0 0) = 0 :=
  threeState_tv_iff hS0 hN1 hN2 hScol hNcol hVcol

/-- Symmetric three-state consistency equation specialized to column-stochastic `N`, `S`, and `V`.
-/
theorem threeState_tv_iff_zero_distinct_of_colStochastic {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    {N S V : Matrix (Fin 3) (Fin 3) ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = S a b)
    (hN1 : ∀ a b : Fin 3, T_hat a b 1 = N a b)
    (hN2 : ∀ a b : Fin 3, T_hat a b 2 = N a b)
    (hNcol : N ∈ colStochastic ℝ (Fin 3))
    (hScol : S ∈ colStochastic ℝ (Fin 3))
    (hVcol : V ∈ colStochastic ℝ (Fin 3)) :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Fin 3,
        (S 1 sPrev - N 1 sPrev) * (V 0 1 - V 0 0) +
          (S 2 sPrev - N 2 sPrev) * (V 0 2 - V 0 0) = 0 :=
  threeState_tv_iff_zero_distinct hS0 hN1 hN2 (sum_col_of_mem_colStochastic hNcol)
    (sum_col_of_mem_colStochastic hScol) (sum_col_of_mem_colStochastic hVcol)

end ConsistencyEquations

end Papers.arxiv_1101_1927
