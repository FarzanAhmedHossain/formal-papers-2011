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

/-!
# Stanley Depth Bounds, Stanley's Conjecture, and Interval Partitions of Examples

Combinatorial Stanley depth formulas, Stanley's Conjecture corollaries, and explicit interval
partitions for squarefree monomial ideals following the final section of Popescu's paper
(`main.tex`, `arXiv:1107.2621v1`, lines 275–293).

## Main declarations

- `Papers.arxiv_1107_2621.squarefreeMonomial_mem_span_iff`: over `[CommSemiring R] [Nontrivial R]`,
  `squarefreeMonomial R w ∈ Ideal.span ((squarefreeMonomial R) '' S)` holds if and only if
  `∃ A ∈ S, A ⊆ w`.
- `Papers.arxiv_1107_2621.exampleFourPartitionU`, `Papers.arxiv_1107_2621.exampleFourPartitionV`,
  `Papers.arxiv_1107_2621.isIntervalPartition_exampleFour`,
  `Papers.arxiv_1107_2621.exampleFour_sdepth`,
  `Papers.arxiv_1107_2621.exampleFour_satisfiesStanleyConjecture`: Popescu's `2`-interval partition
  of `exampleFourIdeal K = (X 0 * X 1, X 1 * X 2)` in `MvPolynomial (Fin 3) K`, exact Stanley
  depth `= 2`, and `SatisfiesStanleyConjecture`.
- `Papers.arxiv_1107_2621.sdepth_eq_of_choose_succ_lt_minimalGeneratorCount`: if `I` is generated
  by squarefree monomials of equal degree `d` with
  `(Fintype.card V).choose (d + 1) < minimalGeneratorCount I`, then `stanleyDepth I = d`.
- `Papers.arxiv_1107_2621.satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount`,
  `satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.choose_succ_le_popescuRatioMulChoose_of_le_two_mul`: Stanley's
  Conjecture in Popescu's dense squarefree regime and the guarded binomial-ratio inequality under
  `n ≤ 2 * d`.
- `Papers.arxiv_1107_2621.exampleFivePartitionU`, `Papers.arxiv_1107_2621.exampleFivePartitionV`,
  `Papers.arxiv_1107_2621.isIntervalPartition_exampleFive`,
  `Papers.arxiv_1107_2621.exampleFive_sdepth_le_three`,
  `Papers.arxiv_1107_2621.exampleFive_sdepth`,
  `Papers.arxiv_1107_2621.exampleFive_satisfiesStanleyConjecture`: repaired `16`-interval
  partition of `exampleFiveIdeal K` in `MvPolynomial (Fin 5) K`, exact Stanley depth `= 3`, and
  `SatisfiesStanleyConjecture` (`2 ≤ 3`).

## Source correspondence

Cites `main.tex` (`arXiv:1107.2621v2`):

- Lines 275–278 (Herzog–Vlădoiu–Zheng interval-partition characterization of `sdepth_S I`):
  reuses `MvPolynomial.stanleyDepth_ideal_eq_sSup_intervalPartition`,
  `MvPolynomial.IsIntervalPartition.le_stanleyDepth_ideal`,
  `MvPolynomial.stanleyDepth_ideal_le_of_intervalPartition`, and
  `MvPolynomial.le_stanleyDepth_ideal_of_forall_card_le` together with
  `Papers.arxiv_1107_2621.squarefreeMonomial_mem_span_iff`.
- Lines 279–282 (Example 4 Stanley depth):
  `Papers.arxiv_1107_2621.exampleFourPartitionU`, `Papers.arxiv_1107_2621.exampleFourPartitionV`,
  `Papers.arxiv_1107_2621.isIntervalPartition_exampleFour`,
  `Papers.arxiv_1107_2621.exampleFour_sdepth`,
  `Papers.arxiv_1107_2621.exampleFour_satisfiesStanleyConjecture`.
- Lines 283–286 (Remark 7):
  `Papers.arxiv_1107_2621.sdepth_eq_of_choose_succ_lt_minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount`,
  `satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.choose_succ_le_popescuRatioMulChoose_of_le_two_mul`.
- Lines 289–293 (Example 5 Stanley depth):
  `Papers.arxiv_1107_2621.exampleFivePartitionU`, `Papers.arxiv_1107_2621.exampleFivePartitionV`,
  `Papers.arxiv_1107_2621.isIntervalPartition_exampleFive`,
  `Papers.arxiv_1107_2621.exampleFive_sdepth_le_three`,
  `Papers.arxiv_1107_2621.exampleFive_sdepth`,
  `Papers.arxiv_1107_2621.exampleFive_satisfiesStanleyConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_1107_2621

open MvPolynomial

/-! ### 1. Squarefree monomial ideal membership criterion -/

section Membership

/-- Over a nontrivial commutative semiring `R`, a squarefree monomial `squarefreeMonomial R w`
belongs to `Ideal.span ((squarefreeMonomial R) '' S)` if and only if `w` contains some generator
support `A ∈ S`. -/
@[simp, grind =]
theorem squarefreeMonomial_mem_span_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set (Finset σ)} {w : Finset σ} :
    squarefreeMonomial R w ∈ Ideal.span ((squarefreeMonomial R) '' S) ↔ ∃ A ∈ S, A ⊆ w := by
  classical
  have himg : (squarefreeMonomial R '' S : Set (MvPolynomial σ R)) =
      (fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' ((finsetExp : Finset σ → (σ →₀ ℕ)) '' S) := by
    ext p
    simp [Set.mem_image, squarefreeMonomial_eq_monomial_finsetExp]
  refine ⟨fun hw ↦ ?_, fun ⟨A, hAS, hAw⟩ ↦ ?_⟩
  · rw [himg, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image] at hw
    have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : R)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨_, ⟨A, hAS, rfl⟩, hle⟩ := hw (finsetExp w) hsupp
    rw [finsetExp_le_iff, support_finsetExp, Finset.coe_subset] at hle
    exact ⟨A, hAS, hle⟩
  · obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R hAw
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨A, hAS, rfl⟩)

end Membership

/-! ### 2. Path ideal `exampleFourIdeal`: Stanley depth `= 2` and Stanley's Conjecture -/

section ExampleFour

/-- Lower endpoints `![{0, 1}, {1, 2}]` of Popescu's `2`-interval partition of
`exampleFourIdeal K` on `Fin 3`. -/
def exampleFourPartitionU : Fin 2 → Finset (Fin 3) :=
  ![{0, 1}, {1, 2}]

/-- Definitional unfolding of `MvPolynomial.exampleFourPartitionU`. -/
lemma exampleFourPartitionU_def :
    exampleFourPartitionU = ![({0, 1} : Finset (Fin 3)), {1, 2}] := rfl

/-- Upper endpoints `![{0, 1, 2}, {1, 2}]` of Popescu's `2`-interval partition of
`exampleFourIdeal K` on `Fin 3`. -/
def exampleFourPartitionV : Fin 2 → Finset (Fin 3) :=
  ![{0, 1, 2}, {1, 2}]

/-- Definitional unfolding of `MvPolynomial.exampleFourPartitionV`. -/
lemma exampleFourPartitionV_def :
    exampleFourPartitionV = ![({0, 1, 2} : Finset (Fin 3)), {1, 2}] := rfl

private def exampleFourGenFinset : Finset (Finset (Fin 3)) :=
  {{0, 1}, {1, 2}}

private lemma coe_exampleFourGenFinset :
    (exampleFourGenFinset : Set (Finset (Fin 3))) = exampleFourGenSets := by
  rw [exampleFourGenSets_def]
  simp [exampleFourGenFinset]

private lemma squarefreeMonomial_mem_exampleFourIdeal_iff (K : Type*) [Field K]
    (w : Finset (Fin 3)) :
    squarefreeMonomial K w ∈ exampleFourIdeal K ↔ ∃ A ∈ exampleFourGenFinset, A ⊆ w := by
  rw [exampleFourIdeal_def, ← coe_exampleFourGenFinset, squarefreeMonomial_mem_span_iff]
  simp

/-- `(exampleFourPartitionU, exampleFourPartitionV)` is an interval partition of the squarefree
monomial supports in `exampleFourIdeal K`. -/
theorem isIntervalPartition_exampleFour (K : Type*) [Field K] :
    IsIntervalPartition {w : Finset (Fin 3) | squarefreeMonomial K w ∈ exampleFourIdeal K}
      exampleFourPartitionU exampleFourPartitionV := by
  have hset : {w : Finset (Fin 3) | squarefreeMonomial K w ∈ exampleFourIdeal K} =
      {w : Finset (Fin 3) | ∃ A ∈ exampleFourGenFinset, A ⊆ w} := by
    ext w
    exact squarefreeMonomial_mem_exampleFourIdeal_iff K w
  rw [hset, isIntervalPartition_iff]
  refine ⟨by decide, fun w hw ↦ ?_⟩
  have hcard :
      ((Finset.univ : Finset (Fin 2)).filter fun i ↦
        exampleFourPartitionU i ⊆ w ∧ w ⊆ exampleFourPartitionV i).card = 1 := by
    revert w hw
    decide
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ j : Fin 2,
      (exampleFourPartitionU j ⊆ w ∧ w ⊆ exampleFourPartitionV j) ↔ j = i := fun j ↦ by
    have hj : j ∈ (Finset.univ : Finset (Fin 2)).filter
        (fun k ↦ exampleFourPartitionU k ⊆ w ∧ w ⊆ exampleFourPartitionV k) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  exact ⟨i, (hmem i).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

/-- Over any field `K`, `exampleFourIdeal K = (X 0 * X 1, X 1 * X 2)` in `MvPolynomial (Fin 3) K`
has Stanley depth `2`. -/
theorem exampleFour_sdepth (K : Type*) [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 3))
      (exampleFourIdeal K : Submodule (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))) = 2 := by
  have hsqf : IsSquarefreeMonomialIdeal (exampleFourIdeal K) :=
    exampleFourIdeal_isSquarefreeMonomialIdeal K
  refine le_antisymm ?_ ?_
  · refine stanleyDepth_ideal_le_of_intervalPartition hsqf fun r u v hP ↦ ?_
    let P : Set (Finset (Fin 3)) :=
      {w : Finset (Fin 3) | squarefreeMonomial K w ∈ exampleFourIdeal K}
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ P := by
      rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFourIdeal_iff]
      decide
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ P := by
      rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFourIdeal_iff]
      decide
    obtain ⟨i₀, hi₀, _⟩ := hP.2 {0, 1} h01
    obtain ⟨i₁, hi₁, _⟩ := hP.2 {1, 2} h12
    by_contra! hgt
    have hgt' : ((2 : ℕ) : ℕ∞) < decompStanleyDepth v := hgt
    have hcard : ∀ i : Fin r, 3 ≤ (v i).card := fun i ↦ by
      have hi : ((3 : ℕ) : ℕ∞) ≤ ((v i).card : ℕ∞) :=
        Order.add_one_le_of_lt (hgt'.trans_le (iInf_le (fun j : Fin r ↦ ((v j).card : ℕ∞)) i))
      exact Nat.cast_le.mp hi
    have hv₀ : v i₀ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hcard i₀)
    have hv₁ : v i₁ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hcard i₁)
    have huniv : (Finset.univ : Finset (Fin 3)) ∈ P := hv₀ ▸ hP.right_mem i₀
    obtain ⟨_, _, huniq⟩ := hP.2 Finset.univ huniv
    have hi_eq : i₀ = i₁ := by
      have h₀ : i₀ = _ := huniq i₀ ⟨hi₀.1.trans (Finset.subset_univ _), hv₀.symm.subset⟩
      have h₁ : i₁ = _ := huniq i₁ ⟨hi₁.1.trans (Finset.subset_univ _), hv₁.symm.subset⟩
      exact h₀.trans h₁.symm
    subst hi_eq
    have hu_sub : u i₀ ⊆ ({1} : Finset (Fin 3)) := by
      have hinter : ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} := by decide
      rw [← hinter]
      exact Finset.subset_inter hi₀.1 hi₁.1
    have h1_sub : ({1} : Finset (Fin 3)) ⊆ v i₀ := hv₀.symm ▸ Finset.subset_univ _
    have h1_mem : ({1} : Finset (Fin 3)) ∈ P := (hP.1 i₀).2 {1} hu_sub h1_sub
    rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFourIdeal_iff] at h1_mem
    exact absurd h1_mem (by decide)
  · have hle := (isIntervalPartition_exampleFour K).le_stanleyDepth_ideal hsqf
    have hdepth : decompStanleyDepth exampleFourPartitionV = 2 := by
      refine le_antisymm ?_ (le_decompStanleyDepth_iff.mpr ?_)
      · rw [decompStanleyDepth_def]
        exact (iInf_le (fun j : Fin 2 ↦ ((exampleFourPartitionV j).card : ℕ∞)) 1).trans
          (by rw [exampleFourPartitionV_def]; decide)
      · rw [exampleFourPartitionV_def]
        intro i
        fin_cases i <;> decide
    exact hdepth ▸ hle

/-- Over any field `K`, `exampleFourIdeal K` satisfies Stanley's Conjecture
(`mvPolyGradedDepth = 2 ≤ 2 = stanleyDepth`). -/
theorem exampleFour_satisfiesStanleyConjecture (K : Type*) [Field K] :
    SatisfiesStanleyConjecture (submoduleMultigradedPiece (multigradedPiece K (Fin 3))
      (exampleFourIdeal K : Submodule (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))) := by
  rw [satisfiesStanleyConjecture_iff, exampleFour_depth K, exampleFour_sdepth K]

end ExampleFour

/-! ### 3. Stanley depth equality and Stanley's Conjecture in the dense regime -/

section RemarkSeven

/-- **Dense-ideal Stanley depth formula.** Over a field `K` and finite variable type `V`, if `I` is
generated by squarefree monomials all of degree `d` and
`(Fintype.card V).choose (d + 1) < minimalGeneratorCount I`, then `stanleyDepth I = d`. -/
theorem sdepth_eq_of_choose_succ_lt_minimalGeneratorCount {K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {s : Set (Finset V)} {d : ℕ}
    (hI : I = Ideal.span ((squarefreeMonomial K) '' s)) (hs : ∀ A ∈ s, A.card = d)
    (hmu : (Fintype.card V).choose (d + 1) < minimalGeneratorCount I) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K V)
      (I : Submodule (MvPolynomial V K) (MvPolynomial V K))) = (d : ℕ∞) := by
  classical
  have hsqf : IsSquarefreeMonomialIdeal I := hI ▸ isSquarefreeMonomialIdeal_span_image s
  have hdeg : ∀ w : Finset V, squarefreeMonomial K w ∈ I → d ≤ w.card := fun w hw ↦ by
    rw [hI, squarefreeMonomial_mem_span_iff] at hw
    obtain ⟨A, hAs, hAw⟩ := hw
    exact (hs A hAs) ▸ Finset.card_le_card hAw
  refine le_antisymm ?_ (le_stanleyDepth_ideal_of_forall_card_le hsqf hdeg)
  refine stanleyDepth_ideal_le_of_intervalPartition hsqf fun r u v hP ↦ ?_
  by_contra! hgt
  have hcard_v : ∀ i : Fin r, d + 1 ≤ (v i).card := fun i ↦ by
    have hi : ((d : ℕ∞) + 1) ≤ ((v i).card : ℕ∞) :=
      Order.add_one_le_of_lt (hgt.trans_le (iInf_le (fun j : Fin r ↦ ((v j).card : ℕ∞)) i))
    exact_mod_cast hi
  let P : Set (Finset V) := {w : Finset V | squarefreeMonomial K w ∈ I}
  let D := {A : Finset V // A.card = d ∧ squarefreeMonomial K A ∈ I}
  have hmemP : ∀ a : D, a.1 ∈ P := fun a ↦ a.2.2
  choose idx hidx huniq using fun a : D ↦ hP.2 a.1 (hmemP a)
  have hu_eq : ∀ a : D, u (idx a) = a.1 := fun a ↦ by
    have hcard_u : a.1.card ≤ (u (idx a)).card :=
      a.2.1.trans_le (hdeg (u (idx a)) (hP.left_mem (idx a)))
    exact Finset.eq_of_subset_of_card_le (hidx a).1 hcard_u
  have hsdiff : ∀ a : D, (v (idx a) \ a.1).Nonempty := fun a ↦ by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (hidx a).2, a.2.1]
    have hv := hcard_v (idx a)
    omega
  choose x hx using hsdiff
  let T : Finset (Finset V) := (Finset.univ : Finset V).powersetCard (d + 1)
  let φ : D → ↥T := fun a ↦
    ⟨insert (x a) a.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      have hnot : x a ∉ a.1 := (Finset.mem_sdiff.mp (hx a)).2
      rw [Finset.card_insert_of_notMem hnot, a.2.1]⟩⟩
  have hφ_mem : ∀ a : D, u (idx a) ⊆ (φ a).1 ∧ (φ a).1 ⊆ v (idx a) := fun a ↦ by
    refine ⟨(hu_eq a).trans_subset (Finset.subset_insert (x a) a.1), ?_⟩
    exact Finset.insert_subset (Finset.mem_sdiff.mp (hx a)).1 (hidx a).2
  have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
    have hval : (φ a₁).1 = (φ a₂).1 := congrArg Subtype.val heq
    have hmem₁ := hφ_mem a₁
    have hmem₂ := hφ_mem a₂
    rw [← hval] at hmem₂
    have hPφ : (φ a₁).1 ∈ P := (hP.1 (idx a₁)).2 (φ a₁).1 hmem₁.1 hmem₁.2
    obtain ⟨j, _, hj_uniq⟩ := hP.2 (φ a₁).1 hPφ
    have hidx_eq : idx a₁ = idx a₂ :=
      (hj_uniq (idx a₁) hmem₁).trans (hj_uniq (idx a₂) hmem₂).symm
    exact Subtype.ext ((hu_eq a₁).symm.trans ((congrArg u hidx_eq).trans (hu_eq a₂)))
  have hcard_le : Nat.card D ≤ Nat.card ↥T := Nat.card_le_card_of_injective φ hφ_inj
  have hcard_D : Nat.card D = minimalGeneratorCount I := by
    rw [minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card hI hs, squarefreeCount_def]
  have hcard_target : Nat.card ↥T = (Fintype.card V).choose (d + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  rw [hcard_D, hcard_target] at hcard_le
  exact not_lt.mpr hcard_le hmu

/-- **Stanley's Conjecture in Popescu's dense squarefree regime.** Over a field `K` and finite
variable type `V`, if `1 ≤ d`, `I` is generated by squarefree monomials of degree `≥ d`, and
`popescuRatioMulChoose (Fintype.card V) d < squarefreeCount V K I d`, then `I` satisfies Stanley's
Conjecture (`mvPolyGradedDepth K V I ≤ stanleyDepth I`). -/
theorem satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount {K V : Type*}
    [Field K] [Fintype V] {I : Ideal (MvPolynomial V K)} {s : Set (Finset V)} {d : ℕ}
    (hd : 1 ≤ d) (hI : I = Ideal.span ((squarefreeMonomial K) '' s)) (hs : ∀ A ∈ s, d ≤ A.card)
    (hgt : popescuRatioMulChoose (Fintype.card V) d < (squarefreeCount V K I d : ℚ)) :
    SatisfiesStanleyConjecture (submoduleMultigradedPiece (multigradedPiece K V)
      (I : Submodule (MvPolynomial V K) (MvPolynomial V K))) := by
  rw [satisfiesStanleyConjecture_iff]
  have hsqf : IsSquarefreeMonomialIdeal I := hI ▸ isSquarefreeMonomialIdeal_span_image s
  refine (depth_le_of_popescuRatioMulChoose_lt_squarefreeCount hd hI hs hgt).trans
    (le_stanleyDepth_ideal_of_forall_card_le hsqf fun w hw ↦ ?_)
  rw [hI, squarefreeMonomial_mem_span_iff] at hw
  obtain ⟨A, hAs, hAw⟩ := hw
  exact (hs A hAs).trans (Finset.card_le_card hAw)

/-- **Equigenerated Stanley's Conjecture corollary.** If `1 ≤ d`, `I` is generated by squarefree
monomials all of degree `d`, and
`popescuRatioMulChoose (Fintype.card V) d < minimalGeneratorCount I`, then `I` satisfies Stanley's
Conjecture. -/
theorem satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_minimalGeneratorCount {K V : Type*}
    [Field K] [Fintype V] {I : Ideal (MvPolynomial V K)} {s : Set (Finset V)} {d : ℕ}
    (hd : 1 ≤ d) (hI : I = Ideal.span ((squarefreeMonomial K) '' s)) (hs : ∀ A ∈ s, A.card = d)
    (hgt : popescuRatioMulChoose (Fintype.card V) d < (minimalGeneratorCount I : ℚ)) :
    SatisfiesStanleyConjecture (submoduleMultigradedPiece (multigradedPiece K V)
      (I : Submodule (MvPolynomial V K) (MvPolynomial V K))) := by
  rw [minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card hI hs] at hgt
  exact satisfiesStanleyConjecture_of_popescuRatioMulChoose_lt_squarefreeCount hd hI
    (fun A hA ↦ (hs A hA).ge) hgt

/-- **Guarded binomial-ratio comparison.** For `1 ≤ d`, `d ≤ n`, and `n ≤ 2 * d`,
`(n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d`. -/
theorem choose_succ_le_popescuRatioMulChoose_of_le_two_mul {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hn : n ≤ 2 * d) :
    (n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d :=
  (choose_succ_le_popescuRatioMulChoose_iff hd hdn).mpr hn

end RemarkSeven

/-! ### 4. Ideal `exampleFiveIdeal`: repaired `16`-interval partition and Stanley depth `= 3` -/

section ExampleFive

/-- Lower endpoints of the repaired `16`-interval partition of `exampleFiveIdeal K` on `Fin 5`:
Popescu's `7` quadratic-to-cubic intervals, the restored interval `[{1, 4}, {0, 1, 4}]`, the `2`
remaining cubic singletons `{1, 2, 3}` and `{1, 2, 4}`, the `5` quartic singletons, and the
quintic singleton `{0, 1, 2, 3, 4}`. -/
def exampleFivePartitionU : Fin 16 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
    {1, 2, 3}, {1, 2, 4},
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 1, 2, 3, 4}]

/-- Definitional unfolding of `MvPolynomial.exampleFivePartitionU`. -/
lemma exampleFivePartitionU_def :
    exampleFivePartitionU =
      ![({0, 1} : Finset (Fin 5)), {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4},
        {1, 2, 3}, {1, 2, 4},
        {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
        {0, 1, 2, 3, 4}] := rfl

/-- Upper endpoints of the repaired `16`-interval partition of `exampleFiveIdeal K` on `Fin 5`,
each of cardinality at least `3`. -/
def exampleFivePartitionV : Fin 16 → Finset (Fin 5) :=
  ![{0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {2, 3, 4}, {1, 3, 4},
    {1, 2, 3}, {1, 2, 4},
    {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
    {0, 1, 2, 3, 4}]

/-- Definitional unfolding of `MvPolynomial.exampleFivePartitionV`. -/
lemma exampleFivePartitionV_def :
    exampleFivePartitionV =
      ![({0, 1, 3} : Finset (Fin 5)), {0, 2, 4}, {0, 3, 4}, {0, 1, 2},
        {0, 1, 4}, {0, 2, 3}, {2, 3, 4}, {1, 3, 4},
        {1, 2, 3}, {1, 2, 4},
        {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4},
        {0, 1, 2, 3, 4}] := rfl

private def exampleFiveGenFinset : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4}}

private lemma coe_exampleFiveGenFinset :
    (exampleFiveGenFinset : Set (Finset (Fin 5))) = exampleFiveGenSets := by
  rw [exampleFiveGenSets_def]
  simp [exampleFiveGenFinset]

private lemma squarefreeMonomial_mem_exampleFiveIdeal_iff (K : Type*) [Field K]
    (w : Finset (Fin 5)) :
    squarefreeMonomial K w ∈ exampleFiveIdeal K ↔ ∃ A ∈ exampleFiveGenFinset, A ⊆ w := by
  rw [exampleFiveIdeal_def, ← coe_exampleFiveGenFinset, squarefreeMonomial_mem_span_iff]
  simp

/-- `(exampleFivePartitionU, exampleFivePartitionV)` is an interval partition of the `24`
squarefree monomial supports in `exampleFiveIdeal K`. -/
theorem isIntervalPartition_exampleFive (K : Type*) [Field K] :
    IsIntervalPartition {w : Finset (Fin 5) | squarefreeMonomial K w ∈ exampleFiveIdeal K}
      exampleFivePartitionU exampleFivePartitionV := by
  have hset : {w : Finset (Fin 5) | squarefreeMonomial K w ∈ exampleFiveIdeal K} =
      {w : Finset (Fin 5) | ∃ A ∈ exampleFiveGenFinset, A ⊆ w} := by
    ext w
    exact squarefreeMonomial_mem_exampleFiveIdeal_iff K w
  rw [hset, isIntervalPartition_iff]
  refine ⟨by decide, fun w hw ↦ ?_⟩
  have hcard :
      ((Finset.univ : Finset (Fin 16)).filter fun i ↦
        exampleFivePartitionU i ⊆ w ∧ w ⊆ exampleFivePartitionV i).card = 1 := by
    revert w hw
    decide
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ j : Fin 16,
      (exampleFivePartitionU j ⊆ w ∧ w ⊆ exampleFivePartitionV j) ↔ j = i := fun j ↦ by
    have hj : j ∈ (Finset.univ : Finset (Fin 16)).filter
        (fun k ↦ exampleFivePartitionU k ⊆ w ∧ w ⊆ exampleFivePartitionV k) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  exact ⟨i, (hmem i).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

/-- **Pigeonhole upper bound for `exampleFiveIdeal K`.** Over any field `K`,
`stanleyDepth (exampleFiveIdeal K) ≤ 3`, since `8` disjoint intervals starting at degree `2` of
upper cardinality `≥ 4` would require at least `8 * 2 = 16 > (5).choose 3 = 10` cubic subsets. -/
theorem exampleFive_sdepth_le_three (K : Type*) [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
      (exampleFiveIdeal K : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K))) ≤ 3 := by
  have hsqf : IsSquarefreeMonomialIdeal (exampleFiveIdeal K) :=
    exampleFiveIdeal_isSquarefreeMonomialIdeal K
  have hdeg : ∀ w : Finset (Fin 5), squarefreeMonomial K w ∈ exampleFiveIdeal K → 2 ≤ w.card := by
    intro w hw
    rw [squarefreeMonomial_mem_exampleFiveIdeal_iff] at hw
    revert w hw
    decide
  refine stanleyDepth_ideal_le_of_intervalPartition hsqf fun r u v hP ↦ ?_
  by_contra! hgt
  have hgt' : ((3 : ℕ) : ℕ∞) < decompStanleyDepth v := hgt
  have hcard_v : ∀ i : Fin r, 4 ≤ (v i).card := fun i ↦ by
    have hi : ((4 : ℕ) : ℕ∞) ≤ ((v i).card : ℕ∞) :=
      Order.add_one_le_of_lt (hgt'.trans_le (iInf_le (fun j : Fin r ↦ ((v j).card : ℕ∞)) i))
    exact Nat.cast_le.mp hi
  let P : Set (Finset (Fin 5)) :=
    {w : Finset (Fin 5) | squarefreeMonomial K w ∈ exampleFiveIdeal K}
  let G := ↥exampleFiveGenFinset
  have hG_card2 : ∀ a : G, a.1.card = 2 := by decide
  have hG_mem : ∀ a : G, a.1 ∈ P := fun a ↦ by
    rw [Set.mem_ofPred_eq, squarefreeMonomial_mem_exampleFiveIdeal_iff]
    exact ⟨a.1, a.2, Finset.Subset.rfl⟩
  choose idx hidx _ using fun a : G ↦ hP.2 a.1 (hG_mem a)
  have hu_eq : ∀ a : G, u (idx a) = a.1 := fun a ↦ by
    have hcard_u : a.1.card ≤ (u (idx a)).card :=
      (hG_card2 a).trans_le (hdeg (u (idx a)) (hP.left_mem (idx a)))
    exact Finset.eq_of_subset_of_card_le (hidx a).1 hcard_u
  have hsdiff_two : ∀ a : G, 1 < (v (idx a) \ a.1).card := fun a ↦ by
    rw [Finset.card_sdiff_of_subset (hidx a).2, hG_card2 a]
    have hv := hcard_v (idx a)
    omega
  have hex_pair : ∀ a : G, ∃ x y : Fin 5,
      x ∈ v (idx a) \ a.1 ∧ y ∈ v (idx a) \ a.1 ∧ x ≠ y :=
    fun a ↦ Finset.one_lt_card_iff.mp (hsdiff_two a)
  choose x y hx hy hxy using hex_pair
  let pick : G × Bool → Fin 5 := fun ⟨a, b⟩ ↦ cond b (x a) (y a)
  have hpick_mem : ∀ p : G × Bool, pick p ∈ v (idx p.1) \ p.1.1 := by
    rintro ⟨a, _ | _⟩
    · exact hy a
    · exact hx a
  let T₃ : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3
  let ψ : G × Bool → ↥T₃ :=
    fun p ↦ ⟨insert (pick p) p.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      have hnot : pick p ∉ p.1.1 := (Finset.mem_sdiff.mp (hpick_mem p)).2
      rw [Finset.card_insert_of_notMem hnot, hG_card2 p.1]⟩⟩
  have hψ_int : ∀ p : G × Bool, u (idx p.1) ⊆ (ψ p).1 ∧ (ψ p).1 ⊆ v (idx p.1) := fun p ↦
    ⟨(hu_eq p.1).trans_subset (Finset.subset_insert (pick p) p.1.1),
      Finset.insert_subset (Finset.mem_sdiff.mp (hpick_mem p)).1 (hidx p.1).2⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hval : insert (pick (a₁, b₁)) a₁.1 = insert (pick (a₂, b₂)) a₂.1 :=
      congrArg Subtype.val heq
    have hm₁ := hψ_int (a₁, b₁)
    have hm₂ := hψ_int (a₂, b₂)
    change u (idx a₁) ⊆ insert (pick (a₁, b₁)) a₁.1 ∧
      insert (pick (a₁, b₁)) a₁.1 ⊆ v (idx a₁) at hm₁
    change u (idx a₂) ⊆ insert (pick (a₂, b₂)) a₂.1 ∧
      insert (pick (a₂, b₂)) a₂.1 ⊆ v (idx a₂) at hm₂
    rw [← hval] at hm₂
    have hPψ : insert (pick (a₁, b₁)) a₁.1 ∈ P := (hP.1 (idx a₁)).2 _ hm₁.1 hm₁.2
    obtain ⟨j, _, hj_uniq⟩ := hP.2 _ hPψ
    have hidx_eq : idx a₁ = idx a₂ :=
      (hj_uniq (idx a₁) hm₁).trans (hj_uniq (idx a₂) hm₂).symm
    have ha_eq : a₁ = a₂ :=
      Subtype.ext ((hu_eq a₁).symm.trans ((congrArg u hidx_eq).trans (hu_eq a₂)))
    subst ha_eq
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hx_mem : x a₁ ∈ insert (y a₁) a₁.1 := by
          change x a₁ ∈ insert (pick (a₁, false)) a₁.1
          rw [hval]
          exact Finset.mem_insert_self (x a₁) a₁.1
        rcases Finset.mem_insert.mp hx_mem with hxy_eq | hxa
        · exact hxy a₁ hxy_eq
        · exact (Finset.mem_sdiff.mp (hx a₁)).2 hxa
      · exfalso
        have hx_mem : x a₁ ∈ insert (y a₁) a₁.1 := by
          change x a₁ ∈ insert (pick (a₁, false)) a₁.1
          rw [← hval]
          exact Finset.mem_insert_self (x a₁) a₁.1
        rcases Finset.mem_insert.mp hx_mem with hxy_eq | hxa
        · exact hxy a₁ hxy_eq
        · exact (Finset.mem_sdiff.mp (hx a₁)).2 hxa
      · rfl
    subst hb_eq
    rfl
  have hcard_le : Fintype.card (G × Bool) ≤ Fintype.card ↥T₃ :=
    Fintype.card_le_of_injective ψ hψ_inj
  have h16 : Fintype.card (G × Bool) = 16 := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    decide
  have h10 : Fintype.card ↥T₃ = 10 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  rw [h16, h10] at hcard_le
  exact absurd hcard_le (by decide)

/-- Over any field `K`, `exampleFiveIdeal K` in `MvPolynomial (Fin 5) K` has Stanley depth `3`. -/
theorem exampleFive_sdepth (K : Type*) [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
      (exampleFiveIdeal K : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K))) = 3 := by
  have hsqf : IsSquarefreeMonomialIdeal (exampleFiveIdeal K) :=
    exampleFiveIdeal_isSquarefreeMonomialIdeal K
  refine le_antisymm (exampleFive_sdepth_le_three K) ?_
  have hle := (isIntervalPartition_exampleFive K).le_stanleyDepth_ideal hsqf
  have hdepth : decompStanleyDepth exampleFivePartitionV = 3 := by
    refine le_antisymm ?_ (le_decompStanleyDepth_iff.mpr ?_)
    · rw [decompStanleyDepth_def]
      exact (iInf_le (fun j : Fin 16 ↦ ((exampleFivePartitionV j).card : ℕ∞)) 0).trans
        (by rw [exampleFivePartitionV_def]; decide)
    · rw [exampleFivePartitionV_def]
      intro i
      fin_cases i <;> decide
  exact hdepth ▸ hle

/-- Over any field `K`, `exampleFiveIdeal K` satisfies Stanley's Conjecture
(`mvPolyGradedDepth = 2 ≤ 3 = stanleyDepth`). -/
theorem exampleFive_satisfiesStanleyConjecture (K : Type*) [Field K] :
    SatisfiesStanleyConjecture (submoduleMultigradedPiece (multigradedPiece K (Fin 5))
      (exampleFiveIdeal K : Submodule (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K))) := by
  rw [satisfiesStanleyConjecture_iff, exampleFive_depth K, exampleFive_sdepth K]
  decide

end ExampleFive

end Papers.arxiv_1107_2621
