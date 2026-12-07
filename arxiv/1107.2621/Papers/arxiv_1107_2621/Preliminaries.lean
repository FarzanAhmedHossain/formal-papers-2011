module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Depth and minimal number of
generators of square free monomial ideals", arXiv:1107.2621 (v1, 2011-07-13),
https://arxiv.org/abs/1107.2621. Source paper dedicated to the public domain under CC Public
Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/), provided
without warranties (see license). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Combinatorial Preliminaries for Squarefree Monomial Counts and Binomial Bounds

Foundational counting invariants, double-counting identities, colon-ideal degree reduction, minimal
monomial generator counts, and rational-binomial threshold inequalities for squarefree monomial
ideals in `MvPolynomial V K`, following Popescu's paper on depth and minimal numbers of generators
(`main.tex`).

## Main declarations

- `Papers.arxiv_1107_2621.squarefreeCount`: cardinality $\rho_d(I)$ of squarefree monomials of
  degree $d$ contained in $I \subseteq K[x_v : v \in V]$, with
  `Papers.arxiv_1107_2621.squarefreeCount_def`,
  `Papers.arxiv_1107_2621.squarefreeCount_eq_card_filter`,
  `Papers.arxiv_1107_2621.squarefreeCount_le_choose`,
  `Papers.arxiv_1107_2621.squarefreeCount_mono`,
  `Papers.arxiv_1107_2621.squarefreeCount_eq_zero_of_card_lt`,
  `Papers.arxiv_1107_2621.squarefreeCount_pos_iff`, and
  `Papers.arxiv_1107_2621.squarefreeCount_zero_eq_one_iff`.
- `Papers.arxiv_1107_2621.squarefreeCountWithVar`: cardinality $\nu_v(I)$ of squarefree monomials
  of degree $d$ in $I \cap (x_v)$, with `Papers.arxiv_1107_2621.squarefreeCountWithVar_def`,
  `Papers.arxiv_1107_2621.squarefreeCountWithVar_eq_card_filter`,
  `Papers.arxiv_1107_2621.squarefreeCountWithVar_le_choose`, and exact colon-ideal transfer
  `Papers.arxiv_1107_2621.squarefreeCountWithVar_eq_squarefreeCount_colon`.
- `Papers.arxiv_1107_2621.sum_squarefreeCountWithVar_eq_mul_squarefreeCount`: double-counting
  identity $\sum_{v \in V} \nu_v(I) = d\,\rho_d(I)$.
- `Papers.arxiv_1107_2621.colon_X_comap_rename_eq_span_squarefreeMonomial` and
  `Papers.arxiv_1107_2621.exists_span_squarefreeMonomial_colon_comap`: variable-deletion colon
  ideal $(I : x_v) \cap K[x_u : u \neq v]$ and degree reduction from $\ge d$ to $\ge d - 1$.
- `Papers.arxiv_1107_2621.minimalGeneratorCount`: minimal monomial generator count $\mu(I)$ via
  `MvPolynomial.minimalMonomialExponents`, with
  `Papers.arxiv_1107_2621.minimalGeneratorCount_def`,
  `Papers.arxiv_1107_2621.minimalGeneratorCount_eq_card_minimalMonomialFinset`,
  `Papers.arxiv_1107_2621.minimalGeneratorCount_eq_card_of_isAntichain`, and equigenerated
  agreement `Papers.arxiv_1107_2621.minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card`.
- `Papers.arxiv_1107_2621.mul_choose_pred_eq_mul_choose`,
  `Papers.arxiv_1107_2621.popescuRatioMulChoose`,
  `Papers.arxiv_1107_2621.popescuRatioMulChoose_double_count`,
  `Papers.arxiv_1107_2621.exists_popescuRatioMulChoose_lt_squarefreeCountWithVar`,
  `Papers.arxiv_1107_2621.choose_succ_le_popescuRatioMulChoose_iff`, and
  `Papers.arxiv_1107_2621.choose_pred_le_popescuRatioMulChoose_sub_two_iff`: binomial and rational
  ratio identities and the exact threshold $n \le 2d$ (failing at $n = 3, d = 1$).

## Source correspondence

Cites `main.tex` (`arXiv:1107.2621v3`):

- Lines 222, 230–241 (notation $\rho_d(I)$, $\nu_i$, and double counting for Proposition 1):
  `Papers.arxiv_1107_2621.squarefreeCount`, `Papers.arxiv_1107_2621.squarefreeCountWithVar`,
  `Papers.arxiv_1107_2621.squarefreeCountWithVar_eq_squarefreeCount_colon`,
  `Papers.arxiv_1107_2621.sum_squarefreeCountWithVar_eq_mul_squarefreeCount`,
  `Papers.arxiv_1107_2621.exists_span_squarefreeMonomial_colon_comap`,
  `Papers.arxiv_1107_2621.mul_choose_pred_eq_mul_choose`,
  `Papers.arxiv_1107_2621.popescuRatioMulChoose`,
  `Papers.arxiv_1107_2621.popescuRatioMulChoose_double_count`,
  `Papers.arxiv_1107_2621.exists_popescuRatioMulChoose_lt_squarefreeCountWithVar`.
- Lines 249–255 (Corollary 3 and Examples 4 & 5):
  `Papers.arxiv_1107_2621.minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card`.
- Lines 258–260 and 283–285 (Lemma 6 and Remark 7):
  `Papers.arxiv_1107_2621.choose_succ_le_popescuRatioMulChoose_iff`,
  `Papers.arxiv_1107_2621.choose_pred_le_popescuRatioMulChoose_sub_two_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1107_2621

open MvPolynomial

/-! ### 1. Squarefree monomial counts -/

section SquarefreeCounts

/-- The number `ρ_d(I)` of squarefree monomials of degree `d` belonging to an ideal
`I : Ideal (MvPolynomial V K)` over a field `K`. Returns `0` if infinitely many such monomials
exist (via `Nat.card`). -/
noncomputable def squarefreeCount (V K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) : ℕ :=
  Nat.card {A : Finset V // A.card = d ∧ squarefreeMonomial K A ∈ I}

/-- Definitional unfolding of `MvPolynomial.squarefreeCount`. -/
lemma squarefreeCount_def (V K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) :
    squarefreeCount V K I d =
      Nat.card {A : Finset V // A.card = d ∧ squarefreeMonomial K A ∈ I} := rfl

/-- Over `[Fintype V]`, `squarefreeCount V K I d` equals the cardinality of the filtered `Finset`
of `d`-element subsets `A : Finset V` with `squarefreeMonomial K A ∈ I`. -/
theorem squarefreeCount_eq_card_filter {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) (d : ℕ)
    [DecidablePred fun A : Finset V ↦ A.card = d ∧ squarefreeMonomial K A ∈ I] :
    squarefreeCount V K I d =
      (Finset.univ.filter fun A : Finset V ↦ A.card = d ∧ squarefreeMonomial K A ∈ I).card := by
  rw [squarefreeCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Over `[Fintype V]`, `squarefreeCount V K I d ≤ (Fintype.card V).choose d`. -/
theorem squarefreeCount_le_choose {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) :
    squarefreeCount V K I d ≤ (Fintype.card V).choose d := by
  classical
  rw [squarefreeCount_eq_card_filter]
  refine (Finset.card_le_card (t := (Finset.univ : Finset V).powersetCard d) ?_).trans ?_
  · intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ A, hA.2.1⟩
  · rw [Finset.card_powersetCard, Finset.card_univ]

/-- Over `[Finite V]`, `squarefreeCount V K I d` is monotone in the ideal `I`. -/
theorem squarefreeCount_mono {V K : Type*} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hIJ : I ≤ J) (d : ℕ) :
    squarefreeCount V K I d ≤ squarefreeCount V K J d := by
  rw [squarefreeCount_def, squarefreeCount_def]
  refine Nat.card_le_card_of_injective
    (fun A ↦ ⟨A.1, A.2.1, hIJ A.2.2⟩) (fun _ _ h ↦ Subtype.ext (congrArg (fun B ↦ B.1) h))

/-- Over `[Fintype V]`, `squarefreeCount V K I d = 0` whenever `Fintype.card V < d`. -/
theorem squarefreeCount_eq_zero_of_card_lt {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) {d : ℕ} (hd : Fintype.card V < d) :
    squarefreeCount V K I d = 0 :=
  Nat.le_zero.mp ((squarefreeCount_le_choose I d).trans_eq (Nat.choose_eq_zero_of_lt hd))

/-- Over any field `K`, `squarefreeCount V K ⊥ d = 0`. -/
@[simp, grind =] theorem squarefreeCount_bot {V K : Type*} [Field K] (d : ℕ) :
    squarefreeCount V K ⊥ d = 0 := by
  rw [squarefreeCount_def]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨A, _, hmem⟩ ↦ ?_⟩
  have hsupp := congrArg MvPolynomial.support (Ideal.mem_bot.mp hmem : squarefreeMonomial K A = 0)
  rw [support_squarefreeMonomial, support_zero] at hsupp
  exact Finset.singleton_ne_empty _ hsupp

/-- Over `[Fintype V]`, `squarefreeCount V K ⊤ d = (Fintype.card V).choose d`. -/
@[simp, grind =] theorem squarefreeCount_top {V K : Type*} [Field K] [Fintype V] (d : ℕ) :
    squarefreeCount V K ⊤ d = (Fintype.card V).choose d := by
  classical
  rw [squarefreeCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun A : Finset V ↦
      A.card = d ∧ squarefreeMonomial K A ∈ (⊤ : Ideal (MvPolynomial V K))) =
      (Finset.univ : Finset V).powersetCard d := by
    ext A
    simp [Finset.mem_powersetCard, Submodule.mem_top]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]

/-- If `0 < squarefreeCount V K I d`, then `I` contains a squarefree monomial of degree `d`. -/
theorem exists_squarefreeMonomial_mem_of_pos_squarefreeCount {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} {d : ℕ} (hpos : 0 < squarefreeCount V K I d) :
    ∃ A : Finset V, A.card = d ∧ squarefreeMonomial K A ∈ I := by
  by_contra hnone
  push Not at hnone
  have hzero : squarefreeCount V K I d = 0 := by
    rw [squarefreeCount_def]
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨A, hA, hmem⟩ ↦ hnone A hA hmem⟩
  exact hpos.ne' hzero

/-- Over `[Finite V]`, `0 < squarefreeCount V K I d` iff `I` contains a squarefree monomial of
degree `d`. -/
theorem squarefreeCount_pos_iff {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {d : ℕ} :
    0 < squarefreeCount V K I d ↔ ∃ A : Finset V, A.card = d ∧ squarefreeMonomial K A ∈ I := by
  refine ⟨exists_squarefreeMonomial_mem_of_pos_squarefreeCount, fun ⟨A, hA, hmem⟩ ↦ ?_⟩
  rw [squarefreeCount_def]
  exact @Nat.card_pos _ ⟨⟨A, hA, hmem⟩⟩ _

/-- In degree `0`, `squarefreeCount V K I 0 = 1 ↔ I = ⊤`. -/
@[simp, grind =] theorem squarefreeCount_zero_eq_one_iff {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} :
    squarefreeCount V K I 0 = 1 ↔ I = ⊤ := by
  rw [squarefreeCount_def]
  refine ⟨fun h1 ↦ ?_, fun htop ↦ ?_⟩
  · have hpos : 0 < squarefreeCount V K I 0 := by rw [squarefreeCount_def, h1]; decide
    obtain ⟨A, hA, hmem⟩ := exists_squarefreeMonomial_mem_of_pos_squarefreeCount hpos
    rw [Finset.card_eq_zero.mp hA, squarefreeMonomial_empty] at hmem
    exact (Ideal.eq_top_iff_one I).mpr hmem
  · subst htop
    have : Nonempty {A : Finset V // A.card = 0 ∧
        squarefreeMonomial K A ∈ (⊤ : Ideal (MvPolynomial V K))} :=
      ⟨⟨∅, rfl, Submodule.mem_top⟩⟩
    have : Subsingleton {A : Finset V // A.card = 0 ∧
        squarefreeMonomial K A ∈ (⊤ : Ideal (MvPolynomial V K))} :=
      ⟨fun ⟨A, hA, _⟩ ⟨B, hB, _⟩ ↦
        Subtype.ext ((Finset.card_eq_zero.mp hA).trans (Finset.card_eq_zero.mp hB).symm)⟩
    exact Nat.card_unique

/-- In degree `0`, `squarefreeCount V K I 0 = 0 ↔ I ≠ ⊤`. -/
@[simp, grind =] theorem squarefreeCount_zero_eq_zero_iff {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} :
    squarefreeCount V K I 0 = 0 ↔ I ≠ ⊤ := by
  refine ⟨fun h0 htop ↦ ?_, fun hne ↦ ?_⟩
  · have h1 := squarefreeCount_zero_eq_one_iff.mpr htop
    omega
  · rw [squarefreeCount_def]
    refine @Nat.card_of_isEmpty _ ⟨fun ⟨A, hA, hmem⟩ ↦ ?_⟩
    rw [Finset.card_eq_zero.mp hA, squarefreeMonomial_empty] at hmem
    exact hne ((Ideal.eq_top_iff_one I).mpr hmem)

/-- The number `ν_v(I)` of squarefree monomials of degree `d` in `I ∩ (X v)`. Returns `0` if
infinitely many such monomials exist (via `Nat.card`). -/
noncomputable def squarefreeCountWithVar (V K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) (v : V) : ℕ :=
  Nat.card {A : Finset V // A.card = d ∧ v ∈ A ∧ squarefreeMonomial K A ∈ I}

/-- Definitional unfolding of `MvPolynomial.squarefreeCountWithVar`. -/
lemma squarefreeCountWithVar_def (V K : Type*) [Field K]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) (v : V) :
    squarefreeCountWithVar V K I d v =
      Nat.card {A : Finset V // A.card = d ∧ v ∈ A ∧ squarefreeMonomial K A ∈ I} := rfl

/-- Over `[Fintype V]`, `squarefreeCountWithVar V K I d v` equals the cardinality of the filtered
`Finset` of `d`-element subsets `A : Finset V` containing `v` with `squarefreeMonomial K A ∈ I`. -/
theorem squarefreeCountWithVar_eq_card_filter {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) (v : V)
    [DecidablePred fun A : Finset V ↦ A.card = d ∧ v ∈ A ∧ squarefreeMonomial K A ∈ I] :
    squarefreeCountWithVar V K I d v =
      (Finset.univ.filter fun A : Finset V ↦
        A.card = d ∧ v ∈ A ∧ squarefreeMonomial K A ∈ I).card := by
  rw [squarefreeCountWithVar_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `squarefreeCountWithVar V K I 0 v = 0`, since no empty subset contains `v`. -/
@[simp, grind =] theorem squarefreeCountWithVar_zero {V K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) (v : V) :
    squarefreeCountWithVar V K I 0 v = 0 := by
  rw [squarefreeCountWithVar_def]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨A, hcard, hv, _⟩ ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hcard] at hv
  exact Finset.notMem_empty v hv

/-- Over `[Finite V]`, `squarefreeCountWithVar V K I d v ≤ squarefreeCount V K I d`. -/
theorem squarefreeCountWithVar_le_squarefreeCount {V K : Type*} [Field K] [Finite V]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) (v : V) :
    squarefreeCountWithVar V K I d v ≤ squarefreeCount V K I d := by
  rw [squarefreeCountWithVar_def, squarefreeCount_def]
  refine Nat.card_le_card_of_injective
    (fun A ↦ ⟨A.1, A.2.1, A.2.2.2⟩) (fun _ _ h ↦ Subtype.ext (congrArg (fun B ↦ B.1) h))

private lemma rename_squarefreeMonomial {α β R : Type*} [CommSemiring R]
    {f : α → β} (hf : Function.Injective f) (B : Finset α) :
    rename f (squarefreeMonomial R B) = squarefreeMonomial R (B.map ⟨f, hf⟩) := by
  simp only [squarefreeMonomial_def, map_prod, rename_X, Finset.prod_map]
  rfl

/-- Exact colon-ideal count transfer: for `1 ≤ d`, the number of degree-`d` squarefree monomials
in `I ∩ (X v)` equals `squarefreeCount` of `(I.colon {X v}).comap (rename Subtype.val).toRingHom`
in degree `d - 1` on `{u : V // u ≠ v}`. -/
theorem squarefreeCountWithVar_eq_squarefreeCount_colon {V K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) {d : ℕ} (hd : 1 ≤ d) (v : V) :
    squarefreeCountWithVar V K I d v =
      squarefreeCount {u : V // u ≠ v} K
        ((I.colon {X v}).comap (rename Subtype.val).toRingHom) (d - 1) := by
  classical
  rw [squarefreeCountWithVar_def, squarefreeCount_def]
  refine Nat.card_congr ?_
  let emb : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine
    { toFun := fun A ↦ ⟨A.1.subtype (· ≠ v), ?_, ?_⟩
      invFun := fun B ↦ ⟨insert v (B.1.map emb), ?_, Finset.mem_insert_self v _, ?_⟩
      left_inv := fun A ↦ Subtype.ext ?_
      right_inv := fun B ↦ Subtype.ext ?_ }
  · have hmap : (A.1.subtype (· ≠ v)).map emb = A.1.erase v := by
      ext u
      simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists, emb,
        Function.Embedding.coeFn_mk, exists_and_right, exists_eq_right, Finset.mem_erase]
      tauto
    rw [← Finset.card_map emb, hmap, Finset.card_erase_of_mem A.2.2.1, A.2.1]
  · rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      rename_squarefreeMonomial Subtype.val_injective, Submodule.mem_colon_singleton, smul_eq_mul]
    have hmap : (A.1.subtype (· ≠ v)).map ⟨Subtype.val, Subtype.val_injective⟩ = A.1.erase v := by
      ext u
      simp only [Finset.mem_map, Finset.mem_subtype, Subtype.exists,
        Function.Embedding.coeFn_mk, exists_and_right, exists_eq_right, Finset.mem_erase]
      tauto
    rw [hmap, mul_comm, ← squarefreeMonomial_insert K (Finset.notMem_erase v A.1),
      Finset.insert_erase A.2.2.1]
    exact A.2.2.2
  · have hvnot : v ∉ B.1.map emb := by
      simp [emb]
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, B.2.1, Nat.sub_add_cancel hd]
  · have hvnot : v ∉ B.1.map emb := by
      simp [emb]
    rw [squarefreeMonomial_insert K hvnot, ← rename_squarefreeMonomial Subtype.val_injective,
      mul_comm]
    exact Submodule.mem_colon_singleton.mp (Ideal.mem_comap.mp B.2.2)
  · ext u
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Subtype.exists, emb,
      Function.Embedding.coeFn_mk, exists_and_right, exists_eq_right]
    exact ⟨by rintro (rfl | ⟨_, hu⟩); exacts [A.2.2.1, hu],
      fun hu ↦ if huv : u = v then Or.inl huv else Or.inr ⟨huv, hu⟩⟩
  · ext u
    simp only [Finset.mem_subtype, Finset.mem_insert, Finset.mem_map, Subtype.exists, emb,
      Function.Embedding.coeFn_mk, exists_and_right, exists_eq_right]
    exact ⟨by rintro (hu | ⟨_, huB⟩); exacts [absurd hu u.2, by simpa using huB],
      fun huB ↦ Or.inr ⟨u.2, huB⟩⟩

/-- Over `[Fintype V]`, for `1 ≤ d`,
`squarefreeCountWithVar V K I d v ≤ (Fintype.card V - 1).choose (d - 1)`. -/
theorem squarefreeCountWithVar_le_choose {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) {d : ℕ} (hd : 1 ≤ d) (v : V) :
    squarefreeCountWithVar V K I d v ≤ (Fintype.card V - 1).choose (d - 1) := by
  classical
  rw [squarefreeCountWithVar_eq_squarefreeCount_colon I hd v]
  refine (squarefreeCount_le_choose _ _).trans_eq ?_
  have hcard : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun u : V ↦ u = v)
    simp only [Fintype.card_unique] at hcomp
    exact hcomp
  rw [hcard]

end SquarefreeCounts

/-! ### 2. Double counting and colon-ideal degree reduction -/

section DoubleCountingAndColon

/-- **Double counting identity.** Over `[Fintype V]`,
`∑ v : V, squarefreeCountWithVar V K I d v = d * squarefreeCount V K I d`. -/
theorem sum_squarefreeCountWithVar_eq_mul_squarefreeCount {V K : Type*} [Field K] [Fintype V]
    (I : Ideal (MvPolynomial V K)) (d : ℕ) :
    ∑ v : V, squarefreeCountWithVar V K I d v = d * squarefreeCount V K I d := by
  classical
  let F : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V ↦ A.card = d ∧ squarefreeMonomial K A ∈ I
  have hterm (v : V) :
      squarefreeCountWithVar V K I d v = (F.filter (fun A : Finset V ↦ v ∈ A)).card := by
    rw [squarefreeCountWithVar_eq_card_filter]
    congr 1
    ext A
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp_rw [hterm, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner (A : Finset V) (hA : A ∈ F) : (∑ v : V, if v ∈ A then 1 else 0) = d := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ A) = A := by
      ext v
      simp
    rw [hfilt]
    exact (Finset.mem_filter.mp hA).2.1
  calc
    ∑ A ∈ F, ∑ v : V, (if v ∈ A then 1 else 0) = ∑ A ∈ F, d := Finset.sum_congr rfl hinner
    _ = F.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ = d * F.card := mul_comm _ _
    _ = d * squarefreeCount V K I d := by rw [squarefreeCount_eq_card_filter]

/-- **Colon-ideal generator formula.** Over any commutative semiring `R`, for `I` spanned by
`squarefreeMonomial R '' s` and `v : V`, `(I.colon {X v}).comap (rename Subtype.val).toRingHom`
is spanned by `squarefreeMonomial R` on the variable-deleted sets
`{B : Finset {u : V // u ≠ v} | ∃ A ∈ s, ∀ u, u ∈ B ↔ u.1 ∈ A}`. -/
theorem colon_X_comap_rename_eq_span_squarefreeMonomial {V R : Type*} [CommSemiring R]
    (s : Set (Finset V)) (v : V) :
    ((Ideal.span ((squarefreeMonomial R) '' s)).colon {X v}).comap
        (rename Subtype.val :
          MvPolynomial {u : V // u ≠ v} R →ₐ[R] MvPolynomial V R).toRingHom =
      Ideal.span ((squarefreeMonomial R) ''
        {B : Finset {u : V // u ≠ v} | ∃ A ∈ s, ∀ u : {u : V // u ≠ v}, u ∈ B ↔ u.1 ∈ A}) := by
  classical
  let s' : Set (Finset {u : V // u ≠ v}) :=
    {B : Finset {u : V // u ≠ v} | ∃ A ∈ s, ∀ u : {u : V // u ≠ v}, u ∈ B ↔ u.1 ∈ A}
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Submodule.mem_colon_singleton, smul_eq_mul] at hf
    have hmon : IsMonomialIdeal (Ideal.span ((squarefreeMonomial R) '' s)) :=
      (isSquarefreeMonomialIdeal_span_image s).isMonomialIdeal
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    rw [← mul_one (f.coeff α), ← C_mul_monomial]
    refine Ideal.mul_mem_left _ (C (f.coeff α)) ?_
    let β : V →₀ ℕ := α.mapDomain Subtype.val + Finsupp.single v 1
    have hβsupp : β ∈ (rename Subtype.val f * X v).support := by
      have hβ_eq : β = Finsupp.single v 1 + α.mapDomain Subtype.val := add_comm _ _
      rw [mem_support_iff, mul_comm, X, hβ_eq, coeff_monomial_mul, one_mul,
        coeff_rename_mapDomain _ Subtype.val_injective]
      exact mem_support_iff.mp hα
    have hβmem : monomial β (1 : R) ∈ Ideal.span ((squarefreeMonomial R) '' s) :=
      hmon.mem_iff.mp hf β hβsupp
    have himg : (squarefreeMonomial R '' s : Set (MvPolynomial V R)) =
        (fun d : V →₀ ℕ ↦ monomial d (1 : R)) ''
          ((fun A : Finset V ↦ A.sum fun i ↦ Finsupp.single i 1) '' s) := by
      ext p
      simp [Set.mem_image, squarefreeMonomial_eq_monomial]
    rw [himg, mem_ideal_span_monomial_image] at hβmem
    obtain ⟨_, ⟨A, hAs, rfl⟩, hAle⟩ :=
      hβmem β (by rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton])
    rw [finset_sum_single_one_le_iff] at hAle
    let B : Finset {u : V // u ≠ v} := A.subtype (· ≠ v)
    have hBs' : B ∈ s' := ⟨A, hAs, fun u ↦ Finset.mem_subtype⟩
    have hBsub : (B : Set {u : V // u ≠ v}) ⊆ α.support := by
      intro u huB
      have huA : u.1 ∈ A := (Finset.mem_subtype.mp huB)
      have huβ : u.1 ∈ β.support := hAle huA
      simp only [β, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne u.2,
        add_zero, Finsupp.mapDomain_apply_of_injective Subtype.val_injective α u] at huβ
      exact Finsupp.mem_support_iff.mpr huβ
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R (Finset.coe_subset.mp hBsub)
    have hα_mul : monomial α (1 : R) = squarefreeMonomial R (α.support) *
        monomial (α - α.support.sum fun u ↦ Finsupp.single u 1) 1 := by
      rw [squarefreeMonomial_eq_monomial, monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (finset_sum_single_one_le_iff.mpr Set.Subset.rfl)]
    rw [hα_mul, hq, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨B, hBs', rfl⟩)
  · rintro _ ⟨B, ⟨A, hAs, hBA⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Submodule.mem_colon_singleton, smul_eq_mul, rename_squarefreeMonomial Subtype.val_injective,
      mul_comm]
    let emb : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hvnot : v ∉ B.map emb := by
      simp [emb]
    rw [← squarefreeMonomial_insert R hvnot]
    have hsub : A ⊆ insert v (B.map emb) := by
      intro a haA
      by_cases hav : a = v
      · rw [hav]
        exact Finset.mem_insert_self v _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨a, hav⟩, ?_, rfl⟩)
        exact (hBA ⟨a, hav⟩).mpr haA
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R hsub
    rw [hq]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨A, hAs, rfl⟩)

/-- **Colon-ideal degree reduction.** If `I` is generated by squarefree monomials of degree `≥ d`,
then `(I.colon {X v}).comap (rename Subtype.val).toRingHom` is generated by squarefree monomials
of degree `≥ d - 1` on `{u : V // u ≠ v}`. -/
theorem exists_span_squarefreeMonomial_colon_comap {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} {s : Set (Finset V)} {d : ℕ}
    (hI : I = Ideal.span ((squarefreeMonomial K) '' s)) (hs : ∀ A ∈ s, d ≤ A.card) (v : V) :
    ∃ s' : Set (Finset {u : V // u ≠ v}),
      (I.colon {X v}).comap (rename Subtype.val).toRingHom =
        Ideal.span ((squarefreeMonomial K) '' s') ∧ ∀ B ∈ s', d - 1 ≤ B.card := by
  classical
  let s' : Set (Finset {u : V // u ≠ v}) :=
    {B : Finset {u : V // u ≠ v} | ∃ A ∈ s, ∀ u : {u : V // u ≠ v}, u ∈ B ↔ u.1 ∈ A}
  refine ⟨s', ?_, ?_⟩
  · rw [hI]
    exact colon_X_comap_rename_eq_span_squarefreeMonomial s v
  · rintro B ⟨A, hAs, hBA⟩
    have hmap : B.map ⟨Subtype.val, Subtype.val_injective⟩ = A.erase v := by
      ext u
      simp only [Finset.mem_map, Subtype.exists, Function.Embedding.coeFn_mk, exists_and_right,
        exists_eq_right, Finset.mem_erase]
      exact ⟨fun ⟨huv, huB⟩ ↦ ⟨huv, (hBA ⟨u, huv⟩).mp huB⟩,
        fun ⟨huv, huA⟩ ↦ ⟨huv, (hBA ⟨u, huv⟩).mpr huA⟩⟩
    have hcard : B.card = (A.erase v).card := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    rw [hcard]
    have hle : A.card - 1 ≤ (A.erase v).card := Finset.pred_card_le_card_erase
    exact (Nat.sub_le_sub_right (hs A hAs) 1).trans hle

end DoubleCountingAndColon

/-! ### 3. Minimal generator count -/

section MinimalGenerators

/-- The minimal number of monomial generators `μ(I)` of a monomial ideal `I`, defined as
`Nat.card (minimalMonomialExponents I)`. Returns `0` if infinitely many minimal exponents exist. -/
noncomputable def minimalGeneratorCount {V R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial V R)) : ℕ :=
  Nat.card (minimalMonomialExponents I)

/-- Definitional unfolding of `MvPolynomial.minimalGeneratorCount`. -/
lemma minimalGeneratorCount_def {V R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial V R)) :
    minimalGeneratorCount I = Nat.card (minimalMonomialExponents I) := rfl

/-- Over `[Finite V]`, `minimalGeneratorCount I = (minimalMonomialFinset I).card`. -/
theorem minimalGeneratorCount_eq_card_minimalMonomialFinset {V R : Type*} [CommSemiring R]
    [Finite V] (I : Ideal (MvPolynomial V R)) :
    minimalGeneratorCount I = (minimalMonomialFinset I).card := by
  rw [minimalGeneratorCount_def, ← coe_minimalMonomialFinset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

/-- Over `[Nontrivial R]`, `minimalGeneratorCount ⊥ = 0`. -/
@[simp, grind =] theorem minimalGeneratorCount_bot {V R : Type*} [CommSemiring R] [Nontrivial R] :
    minimalGeneratorCount (⊥ : Ideal (MvPolynomial V R)) = 0 := by
  rw [minimalGeneratorCount_def]
  refine @Nat.card_of_isEmpty _ ⟨fun ⟨α, hα⟩ ↦ ?_⟩
  have hmem := minimalMonomialExponents_subset_monomialUpperSet ⊥ hα
  rw [monomialUpperSet_bot] at hmem
  exact UpperSet.notMem_top hmem

/-- Over any commutative semiring `R`, `minimalGeneratorCount ⊤ = 1`. -/
@[simp, grind =] theorem minimalGeneratorCount_top {V R : Type*} [CommSemiring R] :
    minimalGeneratorCount (⊤ : Ideal (MvPolynomial V R)) = 1 := by
  rw [minimalGeneratorCount_def]
  have hmin0 : (0 : V →₀ ℕ) ∈ minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R)) := by
    rw [mem_minimalMonomialExponents_iff]
    exact ⟨mem_monomialUpperSet_iff.mpr Submodule.mem_top, fun _ _ _ ↦ bot_le⟩
  have : Nonempty (minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R))) := ⟨⟨0, hmin0⟩⟩
  have : Subsingleton (minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R))) :=
    ⟨fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ Subtype.ext <|
      (hα.eq_of_le (mem_monomialUpperSet_iff.mpr Submodule.mem_top) bot_le).symm.trans
      (hβ.eq_of_le (mem_monomialUpperSet_iff.mpr Submodule.mem_top) bot_le)⟩
  exact Nat.card_unique

/-- Over `[Nontrivial R]`, if `I` is spanned by an antichain `B` of monic monomial exponents,
then `minimalGeneratorCount I = Nat.card B`. -/
theorem minimalGeneratorCount_eq_card_of_isAntichain {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} {B : Set (V →₀ ℕ)}
    (hanti : IsAntichain (· ≤ ·) B)
    (hspan : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' B)) :
    minimalGeneratorCount I = Nat.card B := by
  have hI : IsMonomialIdeal I := hspan ▸ isMonomialIdeal_span_monomial_image B
  rw [minimalGeneratorCount_def, (hI.eq_minimalMonomialExponents_iff.mpr ⟨hanti, hspan⟩).symm]

/-- Over `[Nontrivial R]`, if `I` is spanned by squarefree monomials all of equal degree `d`,
then `minimalGeneratorCount I = Nat.card s`. -/
theorem minimalGeneratorCount_eq_card_of_eq_span_card {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} {s : Set (Finset V)} {d : ℕ}
    (hI : I = Ideal.span ((squarefreeMonomial R) '' s)) (hs : ∀ A ∈ s, A.card = d) :
    minimalGeneratorCount I = Nat.card s := by
  let φ : Finset V → (V →₀ ℕ) := fun A ↦ A.sum fun i ↦ Finsupp.single i 1
  have hφ_inj : Function.Injective φ := fun A B hAB ↦ by
    have := congrArg Finsupp.support hAB
    simpa [φ, support_finset_sum_single_one] using this
  have hspan : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' (φ '' s)) := by
    rw [hI, Set.image_image]
    congr 1
    ext p
    simp only [Set.mem_image]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦
      by rw [squarefreeMonomial_eq_monomial]
  have hanti : IsAntichain (· ≤ ·) (φ '' s) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne hle
    have hsub : A ⊆ B := by
      have hsupp : (φ A).support ⊆ (φ B).support := Finsupp.support_mono hle
      simpa [φ, support_finset_sum_single_one] using hsupp
    have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by rw [hs A hA, hs B hB])
    exact hne (congrArg φ hAB)
  rw [minimalGeneratorCount_eq_card_of_isAntichain hanti hspan]
  exact Nat.card_congr (Equiv.Set.imageOfInjOn φ s hφ_inj.injOn).symm

/-- If `I` is generated by squarefree monomials all of equal degree `d`, then
`minimalGeneratorCount I = squarefreeCount V K I d`. -/
theorem minimalGeneratorCount_eq_squarefreeCount_of_eq_span_card {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} {s : Set (Finset V)} {d : ℕ}
    (hI : I = Ideal.span ((squarefreeMonomial K) '' s)) (hs : ∀ A ∈ s, A.card = d) :
    minimalGeneratorCount I = squarefreeCount V K I d := by
  rw [minimalGeneratorCount_eq_card_of_eq_span_card hI hs, squarefreeCount_def]
  refine Nat.card_congr ?_
  have himg : (squarefreeMonomial K '' s : Set (MvPolynomial V K)) =
      (fun α : V →₀ ℕ ↦ monomial α (1 : K)) ''
        ((fun A : Finset V ↦ A.sum fun i ↦ Finsupp.single i 1) '' s) := by
    ext p
    simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  have hmem_iff (A : Finset V) (hA : A.card = d) : squarefreeMonomial K A ∈ I ↔ A ∈ s := by
    refine ⟨fun hmem ↦ ?_, fun hAs ↦ hI ▸ Ideal.subset_span ⟨A, hAs, rfl⟩⟩
    rw [hI, himg, mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨B, hBs, rfl⟩, hBle⟩ :=
      hmem (A.sum fun i ↦ Finsupp.single i 1)
        (by rw [support_squarefreeMonomial, Finset.mem_singleton])
    rw [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset] at hBle
    have hBA : B = A := Finset.eq_of_subset_of_card_le hBle (by rw [hs B hBs, hA])
    exact hBA ▸ hBs
  exact
    { toFun := fun A ↦ ⟨A.1, hs A.1 A.2, hI ▸ Ideal.subset_span ⟨A.1, A.2, rfl⟩⟩
      invFun := fun A ↦ ⟨A.1, (hmem_iff A.1 A.2.1).mp A.2.2⟩
      left_inv := fun A ↦ Subtype.ext rfl
      right_inv := fun A ↦ Subtype.ext rfl }

end MinimalGenerators

/-! ### 4. Rational and binomial inequalities -/

section BinomialInequalities

/-- Double-counting binomial identity: for `1 ≤ d`, `n * (n - 1).choose (d - 1) = d * n.choose d`.
-/
theorem mul_choose_pred_eq_mul_choose (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    n * (n - 1).choose (d - 1) = d * n.choose d := by
  cases d with
  | zero => exact absurd hd (by decide)
  | succ k =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact (Nat.add_one_mul_choose_eq m k).trans (Nat.mul_comm _ _)

/-- Popescu's threshold ratio multiplied by `n.choose d`:
`((n - d) / (n - d + 1)) * n.choose d` in `ℚ`. -/
def popescuRatioMulChoose (n d : ℕ) : ℚ :=
  ((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) * (n.choose d : ℚ)

/-- Definitional unfolding of `MvPolynomial.popescuRatioMulChoose`. -/
lemma popescuRatioMulChoose_def (n d : ℕ) :
    popescuRatioMulChoose n d =
      ((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) * (n.choose d : ℚ) := rfl

/-- When `d ≤ n`, `popescuRatioMulChoose n d` in terms of `ℕ`-subtraction casts. -/
lemma popescuRatioMulChoose_eq_natSub {n d : ℕ} (hdn : d ≤ n) :
    popescuRatioMulChoose n d =
      ((n - d : ℕ) : ℚ) / (((n - d : ℕ) : ℚ) + 1) * (n.choose d : ℚ) := by
  rw [popescuRatioMulChoose_def, Nat.cast_sub hdn]

/-- At `d = n`, `popescuRatioMulChoose n n = 0`. -/
@[simp, grind =] theorem popescuRatioMulChoose_self (n : ℕ) :
    popescuRatioMulChoose n n = 0 := by
  simp [popescuRatioMulChoose_def]

/-- When `n < d`, `popescuRatioMulChoose n d = 0`. -/
theorem popescuRatioMulChoose_eq_zero_of_lt {n d : ℕ} (hnd : n < d) :
    popescuRatioMulChoose n d = 0 := by
  rw [popescuRatioMulChoose_def, Nat.choose_eq_zero_of_lt hnd, Nat.cast_zero, mul_zero]

/-- `popescuRatioMulChoose n d` is nonnegative for all `n, d : ℕ`. -/
theorem popescuRatioMulChoose_nonneg (n d : ℕ) :
    0 ≤ popescuRatioMulChoose n d := by
  rcases le_or_gt d n with hdn | hnd
  · rw [popescuRatioMulChoose_eq_natSub hdn]
    positivity
  · rw [popescuRatioMulChoose_eq_zero_of_lt hnd]

/-- Double-counting identity for `popescuRatioMulChoose`: for `1 ≤ n` and `1 ≤ d`,
`(n : ℚ) * popescuRatioMulChoose (n - 1) (d - 1) = (d : ℚ) * popescuRatioMulChoose n d`. -/
theorem popescuRatioMulChoose_double_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (n : ℚ) * popescuRatioMulChoose (n - 1) (d - 1) = (d : ℚ) * popescuRatioMulChoose n d := by
  rcases le_or_gt d n with hdn | hnd
  · rw [popescuRatioMulChoose_def, popescuRatioMulChoose_def]
    simp only [Nat.cast_sub hn, Nat.cast_sub hd, Nat.cast_one]
    have hsub_eq : ((n : ℚ) - 1) - ((d : ℚ) - 1) = (n : ℚ) - (d : ℚ) := by ring
    rw [hsub_eq]
    have hmul : (n : ℚ) * ((n - 1).choose (d - 1) : ℚ) = (d : ℚ) * (n.choose d : ℚ) := by
      exact_mod_cast mul_choose_pred_eq_mul_choose n hd
    calc
      (n : ℚ) * (((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) *
          ((n - 1).choose (d - 1) : ℚ))
        = ((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) *
            ((n : ℚ) * ((n - 1).choose (d - 1) : ℚ)) := by ring
      _ = ((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) *
            ((d : ℚ) * (n.choose d : ℚ)) := by rw [hmul]
      _ = (d : ℚ) * (((n : ℚ) - (d : ℚ)) / ((n : ℚ) - (d : ℚ) + 1) * (n.choose d : ℚ)) := by
          ring
  · have hnd' : n - 1 < d - 1 := by omega
    rw [popescuRatioMulChoose_eq_zero_of_lt hnd, popescuRatioMulChoose_eq_zero_of_lt hnd',
      mul_zero, mul_zero]

/-- Double-counting pigeonhole step for squarefree monomials of degree `d ≥ 1`: if
`squarefreeCount V K I d > popescuRatioMulChoose (Fintype.card V) d`, then some variable `v : V`
satisfies `squarefreeCountWithVar V K I d v > popescuRatioMulChoose (Fintype.card V - 1) (d - 1)`.
-/
theorem exists_popescuRatioMulChoose_lt_squarefreeCountWithVar {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} {d : ℕ} (hd : 1 ≤ d)
    (hgt : popescuRatioMulChoose (Fintype.card V) d < squarefreeCount V K I d) :
    ∃ v : V,
      popescuRatioMulChoose (Fintype.card V - 1) (d - 1) < squarefreeCountWithVar V K I d v := by
  by_contra hno
  push Not at hno
  have hV : 1 ≤ Fintype.card V := by
    by_contra hV0
    have hcard0 : Fintype.card V = 0 := by omega
    have hlt : Fintype.card V < d := by omega
    rw [squarefreeCount_eq_zero_of_card_lt I hlt, hcard0,
      popescuRatioMulChoose_eq_zero_of_lt (by omega : 0 < d)] at hgt
    exact lt_irrefl (0 : ℚ) hgt
  have hsum :
      (∑ v : V, (squarefreeCountWithVar V K I d v : ℚ)) ≤
        ∑ _v : V, popescuRatioMulChoose (Fintype.card V - 1) (d - 1) :=
    Finset.sum_le_sum fun v _ ↦ hno v
  have hsum_lhs :
      (∑ v : V, (squarefreeCountWithVar V K I d v : ℚ)) =
        (d : ℚ) * (squarefreeCount V K I d : ℚ) := by
    exact_mod_cast sum_squarefreeCountWithVar_eq_mul_squarefreeCount I d
  have hsum_rhs :
      (∑ _v : V, popescuRatioMulChoose (Fintype.card V - 1) (d - 1)) =
        (Fintype.card V : ℚ) * popescuRatioMulChoose (Fintype.card V - 1) (d - 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_lhs, hsum_rhs, popescuRatioMulChoose_double_count hV hd] at hsum
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hle : (squarefreeCount V K I d : ℚ) ≤ popescuRatioMulChoose (Fintype.card V) d :=
    le_of_mul_le_mul_left hsum hd_pos
  exact not_lt.mpr hle hgt

/-- Exact binomial threshold for `1 ≤ d` and `d ≤ n`:
`(n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d ↔ n ≤ 2 * d`. -/
theorem choose_succ_le_popescuRatioMulChoose_iff {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (n.choose (d + 1) : ℚ) ≤ popescuRatioMulChoose n d ↔ n ≤ 2 * d := by
  cases d with
  | zero => exact absurd hd (by decide)
  | succ k =>
    rcases eq_or_lt_of_le hdn with rfl | hlt
    · simp only [Nat.choose_succ_self, Nat.cast_zero, popescuRatioMulChoose_self, le_refl,
        true_iff]
      omega
    · have hchoose : ((n.choose (k + 1 + 1) : ℚ)) =
          ((n - (k + 1) : ℕ) : ℚ) / ((k + 1 : ℚ) + 1) * (n.choose (k + 1) : ℚ) := by
        have hnat : n.choose (k + 1 + 1) * (k + 1 + 1) = n.choose (k + 1) * (n - (k + 1)) :=
          Nat.choose_succ_right_eq n (k + 1)
        have hq : (n.choose (k + 1 + 1) : ℚ) * ((k + 1 : ℚ) + 1) =
            (n.choose (k + 1) : ℚ) * ((n - (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hden : ((k + 1 : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hden]
        linarith
      rw [hchoose, popescuRatioMulChoose_eq_natSub hdn]
      have hpos1 : (0 : ℚ) < ((n - (k + 1) : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_pos_of_lt hlt
      have hpos2 : (0 : ℚ) < (n.choose (k + 1) : ℚ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hdn)
      have hden1 : (0 : ℚ) < ((k + 1 : ℚ) + 1) := by positivity
      have hden2 : (0 : ℚ) < ((n - (k + 1) : ℕ) : ℚ) + 1 := by positivity
      have hrew1 :
          ((n - (k + 1) : ℕ) : ℚ) / ((k + 1 : ℚ) + 1) * (n.choose (k + 1) : ℚ) =
            ((n - (k + 1) : ℕ) : ℚ) * (n.choose (k + 1) : ℚ) * (1 / ((k + 1 : ℚ) + 1)) := by
        ring
      have hrew2 :
          ((n - (k + 1) : ℕ) : ℚ) / (((n - (k + 1) : ℕ) : ℚ) + 1) * (n.choose (k + 1) : ℚ) =
            ((n - (k + 1) : ℕ) : ℚ) * (n.choose (k + 1) : ℚ) *
              (1 / (((n - (k + 1) : ℕ) : ℚ) + 1)) := by
        ring
      rw [hrew1, hrew2]
      constructor
      · intro hle
        have hfrac : 1 / ((k + 1 : ℚ) + 1) ≤ 1 / (((n - (k + 1) : ℕ) : ℚ) + 1) :=
          le_of_mul_le_mul_left hle (mul_pos hpos1 hpos2)
        have hden_le : ((n - (k + 1) : ℕ) : ℚ) + 1 ≤ (k + 1 : ℚ) + 1 :=
          (one_div_le_one_div hden1 hden2).mp hfrac
        have hnat_le : n - (k + 1) ≤ k + 1 := by
          exact_mod_cast show ((n - (k + 1) : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) by
            push_cast
            linarith
        omega
      · intro hnle
        have hnat_le : n - (k + 1) ≤ k + 1 := by omega
        have hden_le : ((n - (k + 1) : ℕ) : ℚ) + 1 ≤ (k + 1 : ℚ) + 1 := by
          have hq : ((n - (k + 1) : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
            exact_mod_cast hnat_le
          push_cast at hq
          linarith
        have hfrac : 1 / ((k + 1 : ℚ) + 1) ≤ 1 / (((n - (k + 1) : ℕ) : ℚ) + 1) :=
          (one_div_le_one_div hden1 hden2).mpr hden_le
        exact mul_le_mul_of_nonneg_left hfrac (mul_pos hpos1 hpos2).le

/-- Specialization of `choose_succ_le_popescuRatioMulChoose_iff` to `d = n - 2` (`3 ≤ n`):
`(n.choose (n - 1) : ℚ) ≤ popescuRatioMulChoose n (n - 2) ↔ 4 ≤ n`. -/
theorem choose_pred_le_popescuRatioMulChoose_sub_two_iff {n : ℕ} (hn : 3 ≤ n) :
    (n.choose (n - 1) : ℚ) ≤ popescuRatioMulChoose n (n - 2) ↔ 4 ≤ n := by
  have h1 : 1 ≤ n - 2 := by omega
  have h2 : n - 2 ≤ n := Nat.sub_le n 2
  have h3 : n - 2 + 1 = n - 1 := by omega
  rw [← h3, choose_succ_le_popescuRatioMulChoose_iff h1 h2]
  omega

/-- Concrete `n = 3, d = 1` value: `popescuRatioMulChoose 3 1 = 2`. -/
theorem popescuRatioMulChoose_three_one : popescuRatioMulChoose 3 1 = 2 := by
  rw [popescuRatioMulChoose_def]
  norm_num

/-- Concrete failure at `n = 3, d = 1`: `¬ ((3 : ℕ).choose 2 : ℚ) ≤ popescuRatioMulChoose 3 1`. -/
theorem not_choose_two_le_popescuRatioMulChoose_three_one :
    ¬ ((3 : ℕ).choose 2 : ℚ) ≤ popescuRatioMulChoose 3 1 := by
  rw [popescuRatioMulChoose_three_one]
  norm_num

/-- Concrete threshold hold at `n = 4, d = 2`:
`((4 : ℕ).choose 3 : ℚ) ≤ popescuRatioMulChoose 4 2`. -/
theorem choose_three_le_popescuRatioMulChoose_four_two :
    ((4 : ℕ).choose 3 : ℚ) ≤ popescuRatioMulChoose 4 2 := by
  rw [popescuRatioMulChoose_def, show (4 : ℕ).choose 2 = 6 by decide,
    show (4 : ℕ).choose 3 = 4 by decide]
  norm_num

end BinomialInequalities

end Papers.arxiv_1107_2621

end
