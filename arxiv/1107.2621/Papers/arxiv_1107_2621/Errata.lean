module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Depth and minimal number of
generators of square free monomial ideals", arXiv:1107.2621 (v1, 2011-07-13),
https://arxiv.org/abs/1107.2621. Source paper dedicated to the public domain under CC Public
Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/), provided
without warranties (see license). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.RingTheory.StanleyDepth.IntervalPartition
public import Papers.arxiv_1107_2621.DepthBound
public import Papers.arxiv_1107_2621.TightIdeals

import PaperLib.RingTheory.GradedResolution.HomogeneousDepth

/-!
# Statement Discrepancies, Counterexamples, and Sharp Repairs for arXiv:1107.2621v3

Formal counterexamples on genuine polynomial ideals and interval partitions together with sharp
repairs for the four statement discrepancies in `main.tex`
(`arXiv:1107.2621v3`).

## Main declarations

- `Papers.arxiv_1107_2621.erratum1_prop1_d1_colon_ideal_counterexample`: counterexample on
  $S = \mathbb{Q}[x_0, x_1]$ showing that at $d = 1$ the colon reduction $J = (I : x_0) \cap S'$
  of Proposition 1 Case 1 yields $J = \top$ with $\mathrm{depth}_{S'}(J) = 1 > 0$ and
  $\mathrm{depth}_S(J S) = 2 > 1$, while the repaired Proposition 1
  (`Papers.arxiv_1107_2621.depth_le_of_popescuRatioMulChoose_lt_squarefreeCount`) still gives
  $\mathrm{depth}_S(I) = 1$.
- `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_counterexample` and
  `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_repaired`: counterexample at $n = 3, d = 1$ on
  `popescuI ℚ 3` ($\mu(I_3) = 3 > 2 = \frac{2}{3}\binom{3}{1}$) and the exact equivalence
  $\mu(I_n) \le \frac{n - d}{n - d + 1}\binom{n}{d} \iff n \ge 4$ for $d = n - 2$, $n \ge 3$.
- `Papers.arxiv_1107_2621.erratum3_remark7_ratio_counterexample` and
  `Papers.arxiv_1107_2621.erratum3_remark7_ratio_repaired_iff`: counterexamples at $(n, d) = (5, 2)$
  (Example 5 parameters) and $(n, d) = (4, 1)$ to $\binom{n}{d+1} \le
  \frac{n-d}{n-d+1}\binom{n}{d}$, and the sharp equivalence with $n \le 2d$.
- `Papers.arxiv_1107_2621.exampleFivePaperU`, `Papers.arxiv_1107_2621.exampleFivePaperV`,
  `Papers.arxiv_1107_2621.erratum4_example5_paper_not_partition`,
  `Papers.arxiv_1107_2621.exampleFiveRepairedU`, `Papers.arxiv_1107_2621.exampleFiveRepairedV`,
  and `Papers.arxiv_1107_2621.erratum4_example5_repaired_16_partition`: the 15-interval family
  from Example 5 fails to partition $P_I$ (omitting $\{1, 4\}$ and $\{0, 1, 4\}$), while adjoining
  $[\{1, 4\}, \{0, 1, 4\}]$ yields a valid 16-interval partition of Stanley depth $3$.

## Source correspondence

Cites `main.tex` (`arXiv:1107.2621v3`):

- Line 234 (Proposition 1, Case 1 at $d = 1$):
  `Papers.arxiv_1107_2621.erratum1_prop1_d1_colon_ideal_counterexample`.
- Line 258 (pre-Lemma 6 inequality for $n \ge 3$, $d = n - 2$):
  `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_counterexample`,
  `Papers.arxiv_1107_2621.erratum2_tight_ideal_ratio_repaired`.
- Line 284 (Remark 7, binomial ratio inequality):
  `Papers.arxiv_1107_2621.erratum3_remark7_ratio_counterexample`,
  `Papers.arxiv_1107_2621.erratum3_remark7_ratio_repaired_iff`.
- Lines 290–291 (interval partition for Example 5):
  `Papers.arxiv_1107_2621.exampleFivePaperU`, `Papers.arxiv_1107_2621.exampleFivePaperV`,
  `Papers.arxiv_1107_2621.erratum4_example5_paper_not_partition`,
  `Papers.arxiv_1107_2621.exampleFiveRepairedU`, `Papers.arxiv_1107_2621.exampleFiveRepairedV`,
  `Papers.arxiv_1107_2621.erratum4_example5_repaired_16_partition`.
-/

@[expose] public section

namespace Papers.arxiv_1107_2621

open MvPolynomial

/-! ### 1. Degree-`1` colon reduction counterexample -/

section ErratumOne

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Degree-`1` colon-ideal counterexample.** On `S = MvPolynomial (Fin 2) ℚ` at `d = 1`,
`I = idealOfVars (Fin 2) ℚ` satisfies the dense degree-`1` squarefree count condition and
variable-wise colon threshold at `X 0`, yet
`J = (I.colon {X 0}).comap (rename Subtype.val).toRingHom` equals `⊤` and has `S'`-depth `1`
(not `≤ 0`) and `S`-extension depth `2` (not `≤ 1`), while `mvPolyGradedDepth ℚ (Fin 2) I = 1`. -/
theorem erratum1_prop1_d1_colon_ideal_counterexample :
    let V' := {u : Fin 2 // u ≠ 0}
    let S := MvPolynomial (Fin 2) ℚ
    let s : Set (Finset (Fin 2)) := {{0}, {1}}
    let I : Ideal S := idealOfVars (Fin 2) ℚ
    let J : Ideal (MvPolynomial V' ℚ) :=
      (I.colon {X 0}).comap (rename (Subtype.val : V' → Fin 2)).toRingHom
    IsSquarefreeMonomialIdeal I ∧
      I = Ideal.span ((squarefreeMonomial ℚ) '' s) ∧
      (∀ A ∈ s, 1 ≤ A.card) ∧
      popescuRatioMulChoose 2 1 < (squarefreeCount (Fin 2) ℚ I 1 : ℚ) ∧
      popescuRatioMulChoose 1 0 < (squarefreeCountWithVar (Fin 2) ℚ I 1 0 : ℚ) ∧
      J = ⊤ ∧
      mvPolyGradedDepth ℚ V' J = 1 ∧
      ¬ mvPolyGradedDepth ℚ V' J ≤ ((1 - 1 : ℕ) : ℕ∞) ∧
      mvPolyGradedDepth ℚ (Fin 2)
          (J.map (rename (Subtype.val : V' → Fin 2)).toRingHom : Ideal S) = 2 ∧
      ¬ mvPolyGradedDepth ℚ (Fin 2)
          (J.map (rename (Subtype.val : V' → Fin 2)).toRingHom : Ideal S) ≤ 1 ∧
      mvPolyGradedDepth ℚ (Fin 2) I = 1 := by
  intro V' S s I J
  have hI_span : I = Ideal.span ((squarefreeMonomial ℚ) '' s) := by
    dsimp [I, s]
    rw [← coordVarIdeal_univ ℚ, coordVarIdeal_def]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩
      fin_cases v
      · exact ⟨{0}, Or.inl rfl, squarefreeMonomial_singleton ℚ 0⟩
      · exact ⟨{1}, Or.inr rfl, squarefreeMonomial_singleton ℚ 1⟩
    · rintro ⟨A, rfl | rfl, rfl⟩
      · exact ⟨0, (squarefreeMonomial_singleton ℚ 0).symm⟩
      · exact ⟨1, (squarefreeMonomial_singleton ℚ 1).symm⟩
  have hI_sqf : IsSquarefreeMonomialIdeal I := hI_span ▸ isSquarefreeMonomialIdeal_span_image s
  have hs_ge : ∀ A ∈ s, 1 ≤ A.card := by
    dsimp [s]
    rintro A (rfl | rfl) <;> decide
  have hs_eq : ∀ A ∈ s, A.card = 1 := by
    dsimp [s]
    rintro A (rfl | rfl) <;> decide
  have hcount : squarefreeCount (Fin 2) ℚ I 1 = 2 := by
    rw [← minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card hI_span hs_eq,
      minimalGeneratorCount_eq_card_of_eq_span_card hI_span hs_eq]
    let F : Finset (Finset (Fin 2)) := {{0}, {1}}
    have hF : s = (F : Set (Finset (Fin 2))) := by
      simp [s, F]
    rw [hF, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hgt_I : popescuRatioMulChoose 2 1 < (squarefreeCount (Fin 2) ℚ I 1 : ℚ) := by
    rw [hcount, popescuRatioMulChoose_def, show (2 : ℕ).choose 1 = 2 by decide]
    norm_num
  have hcol_top : I.colon {X 0} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
    rw [hI_span]
    exact Ideal.subset_span ⟨{0}, Set.mem_insert _ _, squarefreeMonomial_singleton ℚ 0⟩
  have hJ_top : J = ⊤ := by
    dsimp [J]
    rw [hcol_top, Ideal.comap_top]
  have hcount_var : squarefreeCountWithVar (Fin 2) ℚ I 1 0 = 1 := by
    rw [squarefreeCountWithVar_eq_squarefreeCount_colon I le_rfl 0]
    change squarefreeCount V' ℚ J 0 = 1
    exact squarefreeCount_zero_eq_one_iff.mpr hJ_top
  have hgt_var : popescuRatioMulChoose 1 0 < (squarefreeCountWithVar (Fin 2) ℚ I 1 0 : ℚ) := by
    rw [hcount_var, popescuRatioMulChoose_def, show (1 : ℕ).choose 0 = 1 by decide]
    norm_num
  have hcardV' : Fintype.card V' = 1 := by
    have hc := Fintype.card_subtype_compl (fun u : Fin 2 ↦ u = 0)
    rw [show Fintype.card {u : Fin 2 // u = 0} = 1 from Fintype.card_unique, Fintype.card_fin] at hc
    exact hc
  let S' := MvPolynomial V' ℚ
  have hJ_depth : mvPolyGradedDepth ℚ V' J = 1 := by
    let eJ : J ≃ₗ[S'] S' := (LinearEquiv.ofEq J ⊤ hJ_top).trans Submodule.topEquiv
    rw [mvPolyGradedDepth_congr eJ, mvPolyGradedDepth_eq_idealOfVars_depth,
      depth_idealOfVars_self, hcardV', Nat.cast_one]
  have hJ_not_le : ¬ mvPolyGradedDepth ℚ V' J ≤ ((1 - 1 : ℕ) : ℕ∞) := by
    rw [hJ_depth]
    decide
  have hJmap_top : J.map (rename (Subtype.val : V' → Fin 2)).toRingHom = ⊤ := by
    rw [hJ_top, Ideal.map_top]
  have hJmap_depth :
      mvPolyGradedDepth ℚ (Fin 2)
          (J.map (rename (Subtype.val : V' → Fin 2)).toRingHom : Ideal S) = 2 := by
    let eJmap :
        (J.map (rename (Subtype.val : V' → Fin 2)).toRingHom : Ideal S) ≃ₗ[S] S :=
      (LinearEquiv.ofEq _ ⊤ hJmap_top).trans Submodule.topEquiv
    rw [mvPolyGradedDepth_congr eJmap, mvPolyGradedDepth_eq_idealOfVars_depth,
      depth_idealOfVars_self, Fintype.card_fin]
    rfl
  have hJmap_not_le :
      ¬ mvPolyGradedDepth ℚ (Fin 2)
          (J.map (rename (Subtype.val : V' → Fin 2)).toRingHom : Ideal S) ≤ 1 := by
    rw [hJmap_depth]
    decide
  have hI_depth : mvPolyGradedDepth ℚ (Fin 2) I = 1 := by
    have hgt_card :
        popescuRatioMulChoose (Fintype.card (Fin 2)) 1 < (squarefreeCount (Fin 2) ℚ I 1 : ℚ) := by
      simpa using hgt_I
    exact depth_eq_of_popescuRatioMulChoose_lt_squarefreeCount le_rfl hI_span hs_ge hgt_card
  exact ⟨hI_sqf, hI_span, hs_ge, hgt_I, hgt_var, hJ_top, hJ_depth, hJ_not_le, hJmap_depth,
    hJmap_not_le, hI_depth⟩

end ErratumOne

/-! ### 2. Generator-count ratio inequality for `popescuI K n` (`n ≥ 3`, `d = n - 2`) -/

section ErratumTwo

/-- **Counterexample at `n = 3`, `d = 1`.** For `popescuI ℚ 3`, `minimalGeneratorCount` equals
`3 = Nat.choose 3 2` while `popescuRatioMulChoose 3 (3 - 2) = 2`, so
`(minimalGeneratorCount (popescuI ℚ 3) : ℚ) ≤ popescuRatioMulChoose 3 (3 - 2)` fails. -/
theorem erratum2_tight_ideal_ratio_counterexample :
    minimalGeneratorCount (popescuI ℚ 3) = 3 ∧
      minimalGeneratorCount (popescuI ℚ 3) = Nat.choose 3 2 ∧
      popescuRatioMulChoose 3 (3 - 2) = 2 ∧
      ¬ ((minimalGeneratorCount (popescuI ℚ 3) : ℚ) ≤ popescuRatioMulChoose 3 (3 - 2)) := by
  refine ⟨popescuI_minimalGeneratorCount_eq (n := 3) (by decide),
    popescuI_minimalGeneratorCount_eq_choose (n := 3) (by decide),
    ?_,
    not_popescuI_minimalGeneratorCount_le_ratio_three ℚ⟩
  simpa using popescuRatioMulChoose_three_one

/-- **Sharp ratio threshold for `popescuI K n`.** For `3 ≤ n` and `d = n - 2`,
`(minimalGeneratorCount (popescuI K n) : ℚ) ≤ popescuRatioMulChoose n (n - 2)` holds if and only
if `4 ≤ n`. -/
theorem erratum2_tight_ideal_ratio_repaired (K : Type*) [Field K] {n : ℕ} (hn : 3 ≤ n) :
    (minimalGeneratorCount (popescuI K n) : ℚ) ≤ popescuRatioMulChoose n (n - 2) ↔ 4 ≤ n := by
  rw [popescuI_minimalGeneratorCount_eq_choose hn, show (n - 2) + 1 = n - 1 by omega]
  exact choose_pred_le_popescuRatioMulChoose_sub_two_iff hn

end ErratumTwo

/-! ### 3. Binomial-ratio inequality `n.choose (d + 1) ≤ popescuRatioMulChoose n d` -/

section ErratumThree

/-- **Binomial-ratio counterexamples.** The inequality
`(n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d` fails at `(n, d) = (5, 2)` (where
`10 > 15 / 2`) and at `(n, d) = (4, 1)` (where `6 > 3`). -/
theorem erratum3_remark7_ratio_counterexample :
    (5 : ℕ).choose (2 + 1) = 10 ∧
      popescuRatioMulChoose 5 2 = 15 / 2 ∧
      ¬ (((5 : ℕ).choose (2 + 1) : ℚ) ≤ popescuRatioMulChoose 5 2) ∧
      (4 : ℕ).choose (1 + 1) = 6 ∧
      popescuRatioMulChoose 4 1 = 3 ∧
      ¬ (((4 : ℕ).choose (1 + 1) : ℚ) ≤ popescuRatioMulChoose 4 1) := by
  have hc5 : (5 : ℕ).choose (2 + 1) = 10 := by decide
  have hc4 : (4 : ℕ).choose (1 + 1) = 6 := by decide
  have h52 : popescuRatioMulChoose 5 2 = 15 / 2 := by
    rw [popescuRatioMulChoose_def, show (5 : ℕ).choose 2 = 10 by decide]
    norm_num
  have h41 : popescuRatioMulChoose 4 1 = 3 := by
    rw [popescuRatioMulChoose_def, show (4 : ℕ).choose 1 = 4 by decide]
    norm_num
  refine ⟨hc5, h52, ?_, hc4, h41, ?_⟩
  · rw [hc5, h52]
    norm_num
  · rw [hc4, h41]
    norm_num

/-- **Sharp binomial-ratio equivalence.** For `1 ≤ d` and `d ≤ n`,
`(n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d ↔ n ≤ 2 * d`. -/
theorem erratum3_remark7_ratio_repaired_iff {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d ↔ n ≤ 2 * d :=
  choose_succ_le_popescuRatioMulChoose_iff hd hdn

end ErratumThree

/-! ### 4. Interval partition of `exampleFiveIdeal K` -/

section ErratumFour

/-- Lower endpoints of the `15`-interval family on `Fin 5` for `exampleFiveIdeal K` (omitting
`[{1, 4}, {0, 1, 4}]`). -/
def exampleFivePaperU : Fin 15 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}, {2, 4}, {3, 4},
    {1, 2, 3}, {1, 2, 4},
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 1, 2, 3, 4}]

/-- Definitional unfolding of `MvPolynomial.exampleFivePaperU`. -/
lemma exampleFivePaperU_def :
    exampleFivePaperU =
      ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}, {2, 4}, {3, 4},
        {1, 2, 3}, {1, 2, 4},
        {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
        {0, 1, 2, 3, 4}] := rfl

/-- Upper endpoints of the `15`-interval family on `Fin 5` for `exampleFiveIdeal K` (omitting
`[{1, 4}, {0, 1, 4}]`). -/
def exampleFivePaperV : Fin 15 → Finset (Fin 5) :=
  ![{0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {0, 1, 2}, {0, 2, 3}, {2, 3, 4}, {1, 3, 4},
    {1, 2, 3}, {1, 2, 4},
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 1, 2, 3, 4}]

/-- Definitional unfolding of `MvPolynomial.exampleFivePaperV`. -/
lemma exampleFivePaperV_def :
    exampleFivePaperV =
      ![{0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {0, 1, 2}, {0, 2, 3}, {2, 3, 4}, {1, 3, 4},
        {1, 2, 3}, {1, 2, 4},
        {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
        {0, 1, 2, 3, 4}] := rfl

/-- Lower endpoints of the `16`-interval partition `exampleFiveRepairedU` on `Fin 5`, appending
`{1, 4}` (`x₂x₅`) to `exampleFivePaperU`. -/
def exampleFiveRepairedU : Fin 16 → Finset (Fin 5) :=
  Fin.snoc exampleFivePaperU {1, 4}

/-- Definitional unfolding of `MvPolynomial.exampleFiveRepairedU`. -/
lemma exampleFiveRepairedU_def :
    exampleFiveRepairedU = Fin.snoc exampleFivePaperU {1, 4} := rfl

@[simp, grind =]
lemma exampleFiveRepairedU_castSucc (i : Fin 15) :
    exampleFiveRepairedU i.castSucc = exampleFivePaperU i := by
  rw [exampleFiveRepairedU_def, Fin.snoc_castSucc]

@[simp, grind =]
lemma exampleFiveRepairedU_last :
    exampleFiveRepairedU (Fin.last 15) = {1, 4} := by
  rw [exampleFiveRepairedU_def, Fin.snoc_last]

/-- Upper endpoints of the `16`-interval partition `exampleFiveRepairedV` on `Fin 5`, appending
`{0, 1, 4}` (`x₁x₂x₅`) to `exampleFivePaperV`. -/
def exampleFiveRepairedV : Fin 16 → Finset (Fin 5) :=
  Fin.snoc exampleFivePaperV {0, 1, 4}

/-- Definitional unfolding of `MvPolynomial.exampleFiveRepairedV`. -/
lemma exampleFiveRepairedV_def :
    exampleFiveRepairedV = Fin.snoc exampleFivePaperV {0, 1, 4} := rfl

@[simp, grind =]
lemma exampleFiveRepairedV_castSucc (i : Fin 15) :
    exampleFiveRepairedV i.castSucc = exampleFivePaperV i := by
  rw [exampleFiveRepairedV_def, Fin.snoc_castSucc]

@[simp, grind =]
lemma exampleFiveRepairedV_last :
    exampleFiveRepairedV (Fin.last 15) = {0, 1, 4} := by
  rw [exampleFiveRepairedV_def, Fin.snoc_last]

private def exampleFiveGenFinset : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4}}

private lemma mem_exampleFiveGenSets_iff (A : Finset (Fin 5)) :
    A ∈ exampleFiveGenSets ↔ A ∈ exampleFiveGenFinset := by
  rw [exampleFiveGenSets_def]
  simp [exampleFiveGenFinset]

private lemma squarefreeMonomial_mem_exampleFiveIdeal_iff {K : Type*} [Field K]
    (w : Finset (Fin 5)) :
    squarefreeMonomial K w ∈ exampleFiveIdeal K ↔ ∃ A ∈ exampleFiveGenFinset, A ⊆ w := by
  classical
  rw [exampleFiveIdeal_def, squarefreeMonomial_eq_monomial_finsetExp]
  have himg : ((squarefreeMonomial K) '' exampleFiveGenSets : Set (MvPolynomial (Fin 5) K)) =
      (fun α : Fin 5 →₀ ℕ ↦ monomial α (1 : K)) '' (finsetExp '' exampleFiveGenSets) := by
    ext p
    simp [Set.mem_image, squarefreeMonomial_eq_monomial_finsetExp]
  rw [himg, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and,
    finsetExp_le_iff, support_finsetExp, Finset.coe_subset, mem_exampleFiveGenSets_iff]

/-- **Non-partition witness for the `15`-interval family.** Both `{1, 4}` (`x₂x₅`) and `{0, 1, 4}`
(`x₁x₂x₅`) lie in `P_I` for `exampleFiveIdeal K`, yet neither belongs to any of the `15` intervals
`(exampleFivePaperU, exampleFivePaperV)`; hence those `15` intervals do not form an
`IsIntervalPartition` of `P_I`. -/
theorem erratum4_example5_paper_not_partition (K : Type*) [Field K] :
    let P : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) | squarefreeMonomial K w ∈ exampleFiveIdeal K}
    ({1, 4} : Finset (Fin 5)) ∈ P ∧
      (∀ i : Fin 15, ¬ (exampleFivePaperU i ⊆ {1, 4} ∧ {1, 4} ⊆ exampleFivePaperV i)) ∧
      ({0, 1, 4} : Finset (Fin 5)) ∈ P ∧
      (∀ i : Fin 15,
        ¬ (exampleFivePaperU i ⊆ {0, 1, 4} ∧ {0, 1, 4} ⊆ exampleFivePaperV i)) ∧
      ¬ IsIntervalPartition P exampleFivePaperU exampleFivePaperV := by
  intro P
  have h14_mem : ({1, 4} : Finset (Fin 5)) ∈ P := by
    rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFiveIdeal_iff]
    exact ⟨{1, 4}, by decide, Finset.Subset.rfl⟩
  have h014_mem : ({0, 1, 4} : Finset (Fin 5)) ∈ P := by
    rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFiveIdeal_iff]
    exact ⟨{1, 4}, by decide, by decide⟩
  have h14_not : ∀ i : Fin 15,
      ¬ (exampleFivePaperU i ⊆ {1, 4} ∧ {1, 4} ⊆ exampleFivePaperV i) := by
    intro i
    fin_cases i <;> decide
  have h014_not : ∀ i : Fin 15,
      ¬ (exampleFivePaperU i ⊆ {0, 1, 4} ∧ {0, 1, 4} ⊆ exampleFivePaperV i) := by
    intro i
    fin_cases i <;> decide
  refine ⟨h14_mem, h14_not, h014_mem, h014_not, fun hP ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := hP.2 {1, 4} h14_mem
  exact h14_not i hi

private lemma exampleFiveRepaired_endpoints_valid :
    ∀ i : Fin 16, exampleFiveRepairedU i ⊆ exampleFiveRepairedV i ∧
      ∃ A ∈ exampleFiveGenFinset, A ⊆ exampleFiveRepairedU i := by
  intro i
  fin_cases i <;> decide

private lemma exampleFiveRepaired_unique_of_mem :
    ∀ w : Finset (Fin 5), (∃ A ∈ exampleFiveGenFinset, A ⊆ w) →
      ∃! i : Fin 16, exampleFiveRepairedU i ⊆ w ∧ w ⊆ exampleFiveRepairedV i := by
  intro w hw
  have hcount :
      ∀ w : Finset (Fin 5), (∃ A ∈ exampleFiveGenFinset, A ⊆ w) →
        (Finset.univ.filter fun i : Fin 16 ↦
          exampleFiveRepairedU i ⊆ w ∧ w ⊆ exampleFiveRepairedV i).card = 1 := by
    decide
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hcount w hw)
  have himem : exampleFiveRepairedU i ⊆ w ∧ w ⊆ exampleFiveRepairedV i := by
    have hmem : i ∈ Finset.univ.filter (fun j : Fin 16 ↦
        exampleFiveRepairedU j ⊆ w ∧ w ⊆ exampleFiveRepairedV j) := by
      rw [hi]
      exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨i, himem, fun j hj ↦ ?_⟩
  have hjmem : j ∈ Finset.univ.filter (fun k : Fin 16 ↦
      exampleFiveRepairedU k ⊆ w ∧ w ⊆ exampleFiveRepairedV k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [hi, Finset.mem_singleton] at hjmem
  exact hjmem

/-- **Valid `16`-interval partition witness.** Adjoining `[{1, 4}, {0, 1, 4}]` (`[x₂x₅, x₁x₂x₅]`)
yields a valid `16`-interval partition `(exampleFiveRepairedU, exampleFiveRepairedV)` of `P_I` for
`exampleFiveIdeal K`, with `decompStanleyDepth exampleFiveRepairedV = 3`. -/
theorem erratum4_example5_repaired_16_partition (K : Type*) [Field K] :
    let P : Set (Finset (Fin 5)) :=
      {w : Finset (Fin 5) | squarefreeMonomial K w ∈ exampleFiveIdeal K}
    IsIntervalPartition P exampleFiveRepairedU exampleFiveRepairedV ∧
      decompStanleyDepth exampleFiveRepairedV = 3 := by
  intro P
  refine ⟨?_, ?_⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨hsub, A, hA, hAu⟩ := exampleFiveRepaired_endpoints_valid i
      refine ⟨hsub, fun w huw _ ↦ ?_⟩
      rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFiveIdeal_iff]
      exact ⟨A, hA, hAu.trans huw⟩
    · rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFiveIdeal_iff] at hw
      exact exampleFiveRepaired_unique_of_mem w hw
  · refine le_antisymm ?_ (le_decompStanleyDepth_iff.mpr fun i ↦ ?_)
    · rw [decompStanleyDepth_def]
      refine (iInf_le (fun j : Fin 16 ↦ ((exampleFiveRepairedV j).card : ℕ∞)) 0).trans ?_
      have hcard0 : (exampleFiveRepairedV 0).card = 3 := by decide
      rw [hcard0]
      exact le_rfl
    · have hle : 3 ≤ (exampleFiveRepairedV i).card := by
        fin_cases i <;> decide
      exact Nat.cast_le.mpr hle

end ErratumFour

end Papers.arxiv_1107_2621

end
