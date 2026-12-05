module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Depth and minimal number of
generators of square free monomial ideals", arXiv:1107.2621 (v1, 2011-07-13),
https://arxiv.org/abs/1107.2621. Source paper dedicated to the public domain under CC Public
Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/), provided
without warranties (see license). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.RingTheory.StanleyDepth.Basic
public import Papers.arxiv_1107_2621.Preliminaries

import PaperLib.RingTheory.GradedResolution.HomogeneousDepth

/-!
# Tight Squarefree Monomial Ideals and Exact Depth Formulas

Construction and homological analysis of Popescu's tight family of equigenerated squarefree
monomial ideals $L_n = (f_0, \dots, f_{n-2})$ and $I_n = (L_n, f_{n-1})$ in
$S = K[x_0, \dots, x_{n-1}]$ generated in degree $d = n - 2$ (`n ≥ 3`), where
$f_i = w / (x_i x_{i+1})$ for $0 \le i < n - 1$ and $f_{n-1} = w / (x_0 x_{n-1})$ in 0-based
indexing (`Fin n`).

## Main declarations

- `Papers.arxiv_1107_2621.popescuLGen`, `Papers.arxiv_1107_2621.popescuLastGen`,
  `Papers.arxiv_1107_2621.popescuL`, `Papers.arxiv_1107_2621.popescuI`: generator supports, ideal
  constructions, `_def` / membership / cardinality formulas, and `IsSquarefreeMonomialIdeal`
  proofs.
- `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_eq`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_eq_choose`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_le_ratio`: exact minimal generator count
  $\mu(I_n) = n = \binom{n}{d + 1}$ for `3 ≤ n` and the sharpness inequality
  $\mu(I_n) \le \frac{n - d}{n - d + 1}\binom{n}{d}$ for `4 ≤ n` (together with the `n = 3`
  counterexample `Papers.arxiv_1107_2621.not_popescuI_minimalGeneratorCount_le_ratio_three` and
  `n = 4` witness `Papers.arxiv_1107_2621.witness_popescu_finFour_rat`).
- `Papers.arxiv_1107_2621.depth_idealOfVars_quotient_map_renameEquiv`,
  `Papers.arxiv_1107_2621.depth_idealOfVars_quotient_map_rename_castSucc`,
  `Papers.arxiv_1107_2621.depth_idealOfVars_quotient_map_rename_castSucc_sup_X`: invariance of
  `idealOfVars`-depth under variable bijections and specialization to `Fin.castSucc` extensions.
- `Papers.arxiv_1107_2621.popescuL_depth_and_popescuI_depth`,
  `Papers.arxiv_1107_2621.popescuL_depth`, `Papers.arxiv_1107_2621.popescuI_depth`: Popescu's
  exact depth identities $\mathrm{depth}_S(L_n) = n - 1$ and $\mathrm{depth}_S(I_n) = n - 2$ for
  `3 ≤ n`.

## Source correspondence

Cites `main.tex` (`arXiv:1107.2621v2`):

- Lines 257–263 (definitions of $L_n, I_n$, minimal generator count $\mu(I_n) = n = \binom{n}{d+1}$,
  and sharpness bound $\mu(I_n) \le \frac{n-d}{n-d+1}\binom{n}{d}$):
  `Papers.arxiv_1107_2621.popescuLGen`, `Papers.arxiv_1107_2621.popescuLastGen`,
  `Papers.arxiv_1107_2621.popescuL`, `Papers.arxiv_1107_2621.popescuI`,
  `Papers.arxiv_1107_2621.popescuL_isSquarefreeMonomialIdeal`,
  `Papers.arxiv_1107_2621.popescuI_isSquarefreeMonomialIdeal`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_eq_choose`,
  `Papers.arxiv_1107_2621.popescuI_minimalGeneratorCount_le_ratio`.
- Lines 261–274 (Lemma 6):
  `Papers.arxiv_1107_2621.popescuL_depth_and_popescuI_depth`,
  `Papers.arxiv_1107_2621.popescuL_depth`, `Papers.arxiv_1107_2621.popescuI_depth`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_1107_2621

open MvPolynomial

/-! ### 1. Constructions of `L_n` and `I_n` -/

section Constructions

/-- Variable support `{j : Fin n | j ≠ i ∧ j ≠ i + 1}` of the `i`-th generator
`f_i = w / (x_i x_{i+1})` (`0 ≤ i < n - 1`) of `L_n` in `MvPolynomial (Fin n) K`. -/
def popescuLGen (n : ℕ) (i : Fin (n - 1)) : Finset (Fin n) :=
  Finset.univ \ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}

/-- Definitional unfolding of `MvPolynomial.popescuLGen`. -/
lemma popescuLGen_def (n : ℕ) (i : Fin (n - 1)) :
    popescuLGen n i = Finset.univ \ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} := rfl

@[simp, grind =]
theorem mem_popescuLGen_iff {n : ℕ} {i : Fin (n - 1)} {j : Fin n} :
    j ∈ popescuLGen n i ↔ j.1 ≠ i.1 ∧ j.1 ≠ i.1 + 1 := by
  simp [popescuLGen_def, Fin.ext_iff, not_or]

/-- Every `popescuLGen n i` has cardinality `n - 2`. -/
theorem card_popescuLGen {n : ℕ} (i : Fin (n - 1)) :
    (popescuLGen n i).card = n - 2 := by
  classical
  have hsub : ({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [popescuLGen_def, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne]

/-- Variable support `{j : Fin n | j ≠ 0 ∧ j ≠ n - 1}` of the `n`-th generator
`f_n = w / (x_0 x_{n-1})` of `I_n` in `MvPolynomial (Fin n) K` for `2 ≤ n` (and `Finset.univ`
when `n < 2`). -/
def popescuLastGen (n : ℕ) : Finset (Fin n) :=
  if _hn : 2 ≤ n then Finset.univ \ {⟨0, by omega⟩, ⟨n - 1, by omega⟩} else Finset.univ

/-- Definitional unfolding of `MvPolynomial.popescuLastGen`. -/
lemma popescuLastGen_def (n : ℕ) :
    popescuLastGen n =
      if _hn : 2 ≤ n then Finset.univ \ {⟨0, by omega⟩, ⟨n - 1, by omega⟩} else Finset.univ := rfl

@[simp, grind =]
theorem mem_popescuLastGen_iff {n : ℕ} (hn : 2 ≤ n) {j : Fin n} :
    j ∈ popescuLastGen n ↔ j.1 ≠ 0 ∧ j.1 ≠ n - 1 := by
  simp [popescuLastGen_def, hn, Fin.ext_iff, not_or]

/-- For `2 ≤ n`, `popescuLastGen n` has cardinality `n - 2`. -/
theorem card_popescuLastGen {n : ℕ} (hn : 2 ≤ n) :
    (popescuLastGen n).card = n - 2 := by
  classical
  have hsub : ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [popescuLastGen_def]
  split_ifs
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]

/-- Popescu's squarefree monomial ideal `L_n = (f_1, ..., f_{n-1})` in `MvPolynomial (Fin n) K`. -/
noncomputable def popescuL (K : Type*) [Field K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun i : Fin (n - 1) ↦ squarefreeMonomial K (popescuLGen n i))

/-- Definitional unfolding of `MvPolynomial.popescuL`. -/
lemma popescuL_def (K : Type*) [Field K] (n : ℕ) :
    popescuL K n =
      Ideal.span (Set.range fun i : Fin (n - 1) ↦ squarefreeMonomial K (popescuLGen n i)) := rfl

/-- Image-span form of `MvPolynomial.popescuL`. -/
theorem popescuL_eq_span_image (K : Type*) [Field K] (n : ℕ) :
    popescuL K n = Ideal.span ((squarefreeMonomial K) '' Set.range (popescuLGen n)) := by
  rw [popescuL_def, ← Set.range_comp]
  rfl

/-- `popescuL K n` is a squarefree monomial ideal. -/
theorem popescuL_isSquarefreeMonomialIdeal (K : Type*) [Field K] (n : ℕ) :
    IsSquarefreeMonomialIdeal (popescuL K n) := by
  rw [popescuL_eq_span_image]
  exact isSquarefreeMonomialIdeal_span_image _

/-- Popescu's squarefree monomial ideal `I_n = L_n + (f_n)` in `MvPolynomial (Fin n) K`. -/
noncomputable def popescuI (K : Type*) [Field K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  popescuL K n ⊔ Ideal.span {squarefreeMonomial K (popescuLastGen n)}

/-- Definitional unfolding of `MvPolynomial.popescuI`. -/
lemma popescuI_def (K : Type*) [Field K] (n : ℕ) :
    popescuI K n = popescuL K n ⊔ Ideal.span {squarefreeMonomial K (popescuLastGen n)} := rfl

/-- Image-span form of `MvPolynomial.popescuI`. -/
theorem popescuI_eq_span_image (K : Type*) [Field K] (n : ℕ) :
    popescuI K n =
      Ideal.span ((squarefreeMonomial K) '' (Set.range (popescuLGen n) ∪ {popescuLastGen n})) := by
  rw [popescuI_def, popescuL_eq_span_image, Set.image_union, Set.image_singleton, Ideal.span_union]

/-- `popescuI K n` is a squarefree monomial ideal. -/
theorem popescuI_isSquarefreeMonomialIdeal (K : Type*) [Field K] (n : ℕ) :
    IsSquarefreeMonomialIdeal (popescuI K n) := by
  rw [popescuI_eq_span_image]
  exact isSquarefreeMonomialIdeal_span_image _

end Constructions

/-! ### 2. Minimal generator count and sharpness threshold -/

section MinimalGenerators

private def popescuGenAll (n : ℕ) (k : Fin n) : Finset (Fin n) :=
  if hk : k.1 < n - 1 then popescuLGen n ⟨k.1, hk⟩ else popescuLastGen n

private lemma range_popescuGenAll {n : ℕ} (hn : 3 ≤ n) :
    Set.range (popescuGenAll n) = Set.range (popescuLGen n) ∪ {popescuLastGen n} := by
  ext A
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < n - 1
    · exact Or.inl ⟨⟨k.1, hk⟩, by simp [popescuGenAll, hk]⟩
    · exact Or.inr (by simp [popescuGenAll, hk])
  · rintro (⟨i, rfl⟩ | rfl)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [popescuGenAll, i.isLt]
    · refine ⟨⟨n - 1, by omega⟩, ?_⟩
      simp [popescuGenAll]

private lemma popescuGenAll_ne_of_lt_of_not_lt {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (ha : a.1 < n - 1) (hb : ¬ b.1 < n - 1) (hab : popescuGenAll n a = popescuGenAll n b) :
    False := by
  have ha_compl : ∀ x : Fin n, x ∉ popescuGenAll n a ↔ x ∉ popescuGenAll n b :=
    fun x ↦ by rw [hab]
  have hmem : ∀ x : Fin n, (x.1 = a.1 ∨ x.1 = a.1 + 1) ↔ (x.1 = 0 ∨ x.1 = n - 1) := fun x ↦ by
    have hx := ha_compl x
    simp only [popescuGenAll, ha, hb, ↓reduceDIte, mem_popescuLGen_iff,
      mem_popescuLastGen_iff (by omega : 2 ≤ n)] at hx
    omega
  have h1 := (hmem ⟨a.1, a.isLt⟩).mp (Or.inl rfl)
  have h2 := (hmem ⟨a.1 + 1, by omega⟩).mp (Or.inr rfl)
  dsimp at h1 h2
  omega

private lemma popescuGenAll_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (popescuGenAll n) := by
  intro a b hab
  by_cases ha : a.1 < n - 1 <;> by_cases hb : b.1 < n - 1
  · have hmem : ∀ x : Fin n,
        (x.1 = a.1 ∨ x.1 = a.1 + 1) ↔ (x.1 = b.1 ∨ x.1 = b.1 + 1) := fun x ↦ by
      have hx : x ∉ popescuGenAll n a ↔ x ∉ popescuGenAll n b := by rw [hab]
      simp only [popescuGenAll, ha, hb, ↓reduceDIte, mem_popescuLGen_iff] at hx
      omega
    have h1 := (hmem ⟨a.1, a.isLt⟩).mp (Or.inl rfl)
    have h2 := (hmem ⟨a.1 + 1, by omega⟩).mp (Or.inr rfl)
    have h3 := (hmem ⟨b.1, b.isLt⟩).mpr (Or.inl rfl)
    exact Fin.ext (by dsimp at h1 h2 h3; omega)
  · exact absurd hab (popescuGenAll_ne_of_lt_of_not_lt hn ha hb)
  · exact absurd hab.symm (popescuGenAll_ne_of_lt_of_not_lt hn hb ha)
  · exact Fin.ext (by omega)

/-- For `3 ≤ n`, the minimal number of monomial generators of `popescuI K n` equals `n` and
`n.choose ((n - 2) + 1)`. -/
theorem popescuI_minimalGeneratorCount {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    minimalGeneratorCount (popescuI K n) = n ∧
      minimalGeneratorCount (popescuI K n) = n.choose ((n - 2) + 1) := by
  let s : Set (Finset (Fin n)) := Set.range (popescuLGen n) ∪ {popescuLastGen n}
  have hs_card : ∀ A ∈ s, A.card = n - 2 := by
    rintro A (⟨i, rfl⟩ | rfl)
    · exact card_popescuLGen i
    · exact card_popescuLastGen (by omega)
  have hcount : minimalGeneratorCount (popescuI K n) = Nat.card s :=
    minimalGeneratorCount_eq_card_of_eq_span_card (popescuI_eq_span_image K n) hs_card
  have hcard_s : Nat.card s = n := by
    rw [show s = Set.range (popescuGenAll n) from (range_popescuGenAll hn).symm]
    exact (Nat.card_congr
      (Equiv.ofInjective (popescuGenAll n) (popescuGenAll_injective hn)).symm).trans
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  have hchoose : n.choose ((n - 2) + 1) = n := by
    rw [show (n - 2) + 1 = n - 1 by omega, Nat.choose_symm (by omega : 1 ≤ n),
      Nat.choose_one_right]
  rw [hcount, hcard_s, hchoose]
  exact ⟨rfl, rfl⟩

/-- For `3 ≤ n`, `minimalGeneratorCount (popescuI K n) = n`. -/
theorem popescuI_minimalGeneratorCount_eq {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    minimalGeneratorCount (popescuI K n) = n :=
  (popescuI_minimalGeneratorCount hn).1

/-- For `3 ≤ n`, `minimalGeneratorCount (popescuI K n) = n.choose ((n - 2) + 1)`. -/
theorem popescuI_minimalGeneratorCount_eq_choose {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    minimalGeneratorCount (popescuI K n) = n.choose ((n - 2) + 1) :=
  (popescuI_minimalGeneratorCount hn).2

/-- Sharpness witness for `4 ≤ n` (repaired from `n ≥ 3` in the source):
`(minimalGeneratorCount (popescuI K n) : ℚ) ≤ popescuRatioMulChoose n (n - 2)`. -/
theorem popescuI_minimalGeneratorCount_le_ratio {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (minimalGeneratorCount (popescuI K n) : ℚ) ≤ popescuRatioMulChoose n (n - 2) := by
  have hn3 : 3 ≤ n := by omega
  rw [popescuI_minimalGeneratorCount_eq_choose hn3, show (n - 2) + 1 = n - 1 by omega]
  exact (choose_pred_le_popescuRatioMulChoose_sub_two_iff hn3).mpr hn

/-- Counterexample showing sharpness of `4 ≤ n`: at `n = 3`,
`¬ (minimalGeneratorCount (popescuI K 3) : ℚ) ≤ popescuRatioMulChoose 3 (3 - 2)`. -/
theorem not_popescuI_minimalGeneratorCount_le_ratio_three (K : Type*) [Field K] :
    ¬ (minimalGeneratorCount (popescuI K 3) : ℚ) ≤ popescuRatioMulChoose 3 (3 - 2) := by
  rw [popescuI_minimalGeneratorCount_eq (n := 3) (by decide), show (3 - 2 : ℕ) = 1 by decide,
    popescuRatioMulChoose_three_one]
  norm_num

end MinimalGenerators

/-! ### 3. Depth transport under variable equivalences and `Fin.castSucc` -/

section DepthTransport

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma map_idealOfVars_renameEquiv {K : Type*} {V₁ V₂ : Type*} [Field K]
    (e : V₁ ≃ V₂) :
    (idealOfVars V₁ K).map (renameEquiv K e).toRingEquiv.toRingHom = idealOfVars V₂ K := by
  rw [idealOfVars, Ideal.map_span, idealOfVars]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e i, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨X (e.symm j), ⟨e.symm j, rfl⟩, by simp⟩

/-- Invariance of `idealOfVars`-depth of quotients under variable equivalences `e : V₁ ≃ V₂`. -/
theorem depth_idealOfVars_quotient_map_renameEquiv {K : Type*} {V₁ V₂ : Type*} [Field K]
    [Finite V₁] [Finite V₂] (e : V₁ ≃ V₂) (I : Ideal (MvPolynomial V₁ K)) :
    (idealOfVars V₂ K).depth (ModuleCat.of (MvPolynomial V₂ K)
        (MvPolynomial V₂ K ⧸ I.map (renameEquiv K e).toRingEquiv.toRingHom)) =
      (idealOfVars V₁ K).depth (ModuleCat.of (MvPolynomial V₁ K) (MvPolynomial V₁ K ⧸ I)) := by
  let S₁ := MvPolynomial V₁ K
  let S₂ := MvPolynomial V₂ K
  let eRing : S₁ ≃+* S₂ := (renameEquiv K e).toRingEquiv
  let qEquiv : S₁ ⧸ I ≃+* S₂ ⧸ I.map eRing.toRingHom :=
    Ideal.quotientEquiv I (I.map eRing.toRingHom) eRing rfl
  let _ : Algebra S₁ S₂ := eRing.toRingHom.toAlgebra
  let _ : Module S₁ (S₂ ⧸ I.map eRing.toRingHom) := Module.compHom _ eRing.toRingHom
  let _ : IsScalarTower S₁ S₂ (S₂ ⧸ I.map eRing.toRingHom) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : (S₁ ⧸ I) ≃ₗ[S₁] (S₂ ⧸ I.map eRing.toRingHom) :=
    { qEquiv.toAddEquiv with
      map_smul' := fun a m ↦ by
        change qEquiv (Ideal.Quotient.mk I a * m) = eRing a • qEquiv m
        rw [map_mul]
        rfl }
  symm
  rw [Ideal.depth_eq_of_linearEquiv (idealOfVars V₁ K) φL,
    Ideal.depth_restrictScalars_eq_map (A := S₁) (S := S₂)
      (N := S₂ ⧸ I.map eRing.toRingHom) (idealOfVars V₁ K)]
  change (Ideal.map eRing.toRingHom (idealOfVars V₁ K)).depth _ = _
  rw [map_idealOfVars_renameEquiv e]

private def finEquivNeLast (n : ℕ) : Fin n ≃ {u : Fin (n + 1) // u ≠ Fin.last n} where
  toFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  invFun u := u.1.castPred u.2
  left_inv _ := Fin.castPred_castSucc
  right_inv u := Subtype.ext (Fin.castSucc_castPred u.1 u.2)

private lemma isHomogeneous_rename_of_isHomogeneous {R V₁ V₂ : Type*} [CommSemiring R]
    (f : V₁ → V₂) {d : ℕ} {g : MvPolynomial V₁ R} (hg : g.IsHomogeneous d) :
    (rename f g).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hg, rename_homogeneousComponent]
  exact homogeneousComponent_isHomogeneous d (rename f g)

private lemma isHomogeneous_map_rename {R V₁ V₂ : Type*} [CommRing R]
    (f : V₁ → V₂) {H : Ideal (MvPolynomial V₁ R)}
    (hH : H.IsHomogeneous (homogeneousSubmodule V₁ R)) :
    (H.map (rename (R := R) f).toRingHom).IsHomogeneous (homogeneousSubmodule V₂ R) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule V₁ R) H).mp hH
  rw [hS, Ideal.map_span]
  refine Ideal.homogeneous_span (homogeneousSubmodule V₂ R) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := a.2
  exact ⟨d, (mem_homogeneousSubmodule d _).mpr
    (isHomogeneous_rename_of_isHomogeneous f ((mem_homogeneousSubmodule d a.1).mp hd))⟩

private lemma map_rename_castSucc_eq {K : Type*} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) :
    I.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom =
      (I.map (renameEquiv K (finEquivNeLast n)).toRingEquiv.toRingHom).map
        (rename (Subtype.val : {u : Fin (n + 1) // u ≠ Fin.last n} → Fin (n + 1))).toRingHom := by
  rw [Ideal.map_map]
  congr 1
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ by
    simp [finEquivNeLast]

/-- Extending a homogeneous ideal `I` from `Fin n` to `Fin (n + 1)` via `Fin.castSucc`
increases the `idealOfVars`-depth of its quotient by `1`. -/
theorem depth_idealOfVars_quotient_map_rename_castSucc {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    (idealOfVars (Fin (n + 1)) K).depth (ModuleCat.of (MvPolynomial (Fin (n + 1)) K)
        (MvPolynomial (Fin (n + 1)) K ⧸
          I.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom)) =
      (idealOfVars (Fin n) K).depth
        (ModuleCat.of (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)) + 1 := by
  let I' := I.map (renameEquiv K (finEquivNeLast n)).toRingEquiv.toRingHom
  have hI' : I'.IsHomogeneous (homogeneousSubmodule {u : Fin (n + 1) // u ≠ Fin.last n} K) :=
    isHomogeneous_map_rename (finEquivNeLast n) hI
  rw [map_rename_castSucc_eq n I,
    depth_idealOfVars_quotient_map_rename_subtype_val (Fin.last n) hI',
    depth_idealOfVars_quotient_map_renameEquiv (finEquivNeLast n) I]

/-- Extending a homogeneous ideal `I` from `Fin n` to `Fin (n + 1)` via `Fin.castSucc` and
adjoining `X (Fin.last n)` preserves the `idealOfVars`-depth of its quotient. -/
theorem depth_idealOfVars_quotient_map_rename_castSucc_sup_X {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    (idealOfVars (Fin (n + 1)) K).depth (ModuleCat.of (MvPolynomial (Fin (n + 1)) K)
        (MvPolynomial (Fin (n + 1)) K ⧸
          (I.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom ⊔
            Ideal.span {X (Fin.last n)}))) =
      (idealOfVars (Fin n) K).depth
        (ModuleCat.of (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)) := by
  let I' := I.map (renameEquiv K (finEquivNeLast n)).toRingEquiv.toRingHom
  have hI' : I'.IsHomogeneous (homogeneousSubmodule {u : Fin (n + 1) // u ≠ Fin.last n} K) :=
    isHomogeneous_map_rename (finEquivNeLast n) hI
  rw [map_rename_castSucc_eq n I,
    depth_idealOfVars_quotient_map_rename_subtype_val_sup_X (Fin.last n) hI',
    depth_idealOfVars_quotient_map_renameEquiv (finEquivNeLast n) I]

end DepthTransport

/-! ### 4. Exact depth formulas for `popescuL` and `popescuI` -/

section LemmaSix

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma squarefreeMonomial_ne_zero {V K : Type*} [Field K] (A : Finset V) :
    squarefreeMonomial K A ≠ 0 := by
  intro h0
  have hsupp := congrArg MvPolynomial.support h0
  rw [support_squarefreeMonomial, support_zero] at hsupp
  exact Finset.singleton_ne_empty _ hsupp

private lemma squarefreeMonomial_mem_idealOfVars {V K : Type*} [Field K]
    {A : Finset V} (hA : A.Nonempty) :
    squarefreeMonomial K A ∈ idealOfVars V K := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K (Finset.singleton_subset_iff.mpr hv)
  rw [hq, squarefreeMonomial_singleton]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma isMaximal_idealOfVars_field (V K : Type*) [Field K] :
    (idealOfVars V K).IsMaximal :=
  (coordVarIdeal_univ K (ι := V)) ▸ isMaximal_coordVarIdeal_univ K V

private lemma depth_idealOfVars_quotient_self_field {V K : Type*} [Field K] :
    (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ idealOfVars V K)) = 0 := by
  rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
  refine ⟨Ideal.Quotient.mk (idealOfVars V K) 1, ?_, ?_⟩
  · rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨r, hr⟩
    change Ideal.Quotient.mk (idealOfVars V K) (r * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact (isMaximal_idealOfVars_field V K).isPrime.one_notMem

private lemma depth_quotient_map_rename_castSucc_span_squarefree_sup_X {K : Type*} [Field K]
    {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty) :
    (idealOfVars (Fin (n + 1)) K).depth (ModuleCat.of (MvPolynomial (Fin (n + 1)) K)
        (MvPolynomial (Fin (n + 1)) K ⧸
          Ideal.span {X (Fin.last n),
            rename (Fin.castSucc : Fin n → Fin (n + 1)) (squarefreeMonomial K B)})) =
      ((n - 1 : ℕ) : ℕ∞) := by
  let S := MvPolynomial (Fin n) K
  let g : S := squarefreeMonomial K B
  let Ig : Ideal S := Ideal.span {g}
  have hIg_sqf : IsSquarefreeMonomialIdeal Ig := by
    rw [isSquarefreeMonomialIdeal_iff]
    exact ⟨{B}, by rw [Set.image_singleton]⟩
  have hspan_eq :
      Ideal.span {X (Fin.last n),
          rename (Fin.castSucc : Fin n → Fin (n + 1)) g} =
        Ig.map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom ⊔
          Ideal.span {X (Fin.last n)} := by
    rw [Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      sup_comm, ← Ideal.span_union, Set.singleton_union]
  rw [hspan_eq, depth_idealOfVars_quotient_map_rename_castSucc_sup_X hIg_sqf.isHomogeneous]
  have hreg : IsSMulRegular S g := mul_right_injective₀ (squarefreeMonomial_ne_zero B)
  have hker_eq : (g • (⊤ : Submodule S S)) = Ig := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, -, rfl⟩
      exact Ideal.mul_mem_right y Ig (Ideal.mem_span_singleton_self g)
    · intro hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact ⟨y, trivial, rfl⟩
  let eQ : QuotSMulTop g S ≃ₗ[S] (S ⧸ Ig) := Submodule.quotEquivOfEq _ _ hker_eq
  have hred := (idealOfVars (Fin n) K).depth_quotSMulTop_succ_eq_depth
    (ModuleCat.of S S) (squarefreeMonomial_mem_idealOfVars hB) hreg
  rw [Ideal.depth_eq_of_linearEquiv (idealOfVars (Fin n) K) eQ, depth_idealOfVars_self,
    Fintype.card_fin] at hred
  cases hd : (idealOfVars (Fin n) K).depth (ModuleCat.of S (S ⧸ Ig)) with
  | top =>
    rw [hd, top_add] at hred
    exact absurd hred (ENat.top_ne_natCast n)
  | coe k =>
    rw [hd, ← Nat.cast_one, ← Nat.cast_add, ENat.natCast_inj] at hred
    exact congrArg Nat.cast (by omega)

private lemma depth_idealOfVars_quotient_of_ideal_eq {K V : Type*} [Field K] [Finite V]
    {H : Ideal (MvPolynomial V K)} (hH : H.IsHomogeneous (homogeneousSubmodule V K))
    (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) {d : ℕ}
    (hdepth : mvPolyGradedDepth K V H = (d : ℕ∞)) :
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) =
      ((d - 1 : ℕ) : ℕ∞) := by
  have hadd : (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) + 1 = (d : ℕ∞) := by
    rw [← depth_idealOfVars_ideal_eq_depth_quotient_add_one hH hH_bot hH_top]
    simpa [mvPolyGradedDepth_def, coordVarIdeal_univ] using hdepth
  cases hd : (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) with
  | top => rw [hd, top_add] at hadd; exact absurd hadd (ENat.top_ne_natCast d)
  | coe k =>
    rw [hd, ← Nat.cast_succ, ENat.natCast_inj] at hadd
    exact congrArg Nat.cast (by omega)

private lemma mvPolyGradedDepth_ideal_of_quotient {K V : Type*} [Field K] [Finite V]
    {H : Ideal (MvPolynomial V K)} (hH : H.IsHomogeneous (homogeneousSubmodule V K))
    (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) {q : ℕ}
    (hq : (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ H)) =
      (q : ℕ∞)) :
    mvPolyGradedDepth K V H = ((q + 1 : ℕ) : ℕ∞) := by
  rw [mvPolyGradedDepth_def, coordVarIdeal_univ,
    depth_idealOfVars_ideal_eq_depth_quotient_add_one hH hH_bot hH_top, hq, ← Nat.cast_succ]

private lemma monomial_one_mem_span_squarefree_iff {V K : Type*} [Field K]
    (s : Set (Finset V)) (α : V →₀ ℕ) :
    monomial α (1 : K) ∈ Ideal.span ((squarefreeMonomial K) '' s) ↔
      ∃ A ∈ s, ∀ i ∈ A, 1 ≤ α i := by
  classical
  have himg : (squarefreeMonomial K '' s : Set (MvPolynomial V K)) =
      (fun β : V →₀ ℕ ↦ monomial β (1 : K)) ''
        ((fun A : Finset V ↦ A.sum fun i ↦ Finsupp.single i 1) '' s) := by
    ext p
    simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  rw [himg, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and,
    finset_sum_single_one_le_iff, Finset.coe_subset]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  simp only [Finset.subset_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero]

private lemma popescuL_ne_bot {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuL K n ≠ ⊥ := by
  intro hb
  have hmem : squarefreeMonomial K (popescuLGen n ⟨0, by omega⟩) ∈ popescuL K n :=
    Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩
  rw [hb, Ideal.mem_bot] at hmem
  exact squarefreeMonomial_ne_zero _ hmem

private lemma popescuL_le_idealOfVars {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuL K n ≤ idealOfVars (Fin n) K := by
  rw [popescuL_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hne : (popescuLGen n i).Nonempty :=
    Finset.card_pos.mp (by rw [card_popescuLGen]; omega)
  exact squarefreeMonomial_mem_idealOfVars hne

private lemma popescuL_ne_top {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuL K n ≠ ⊤ :=
  ne_top_of_le_ne_top (isMaximal_idealOfVars_field (Fin n) K).ne_top
    (popescuL_le_idealOfVars hn)

private lemma popescuI_ne_bot {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuI K n ≠ ⊥ :=
  fun hb ↦ popescuL_ne_bot hn (le_bot_iff.mp (le_sup_left.trans_eq hb))

private lemma popescuI_le_idealOfVars {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuI K n ≤ idealOfVars (Fin n) K := by
  refine sup_le (popescuL_le_idealOfVars hn) (Ideal.span_le.mpr ?_)
  rintro _ rfl
  have hne : (popescuLastGen n).Nonempty :=
    Finset.card_pos.mp (by rw [card_popescuLastGen (by omega)]; omega)
  exact squarefreeMonomial_mem_idealOfVars hne

private lemma popescuI_ne_top {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    popescuI K n ≠ ⊤ :=
  ne_top_of_le_ne_top (isMaximal_idealOfVars_field (Fin n) K).ne_top
    (popescuI_le_idealOfVars hn)

private lemma monomial_one_mem_popescuL_iff {K : Type*} [Field K] {n : ℕ}
    (α : Fin n →₀ ℕ) :
    monomial α (1 : K) ∈ popescuL K n ↔
      ∃ i : Fin (n - 1), ∀ j : Fin n, j.1 ≠ i.1 → j.1 ≠ i.1 + 1 → 1 ≤ α j := by
  rw [popescuL_eq_span_image, monomial_one_mem_span_squarefree_iff]
  simp only [Set.mem_range, exists_exists_eq_and, mem_popescuLGen_iff, and_imp]

private lemma monomial_one_mem_popescuI_iff {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (α : Fin n →₀ ℕ) :
    monomial α (1 : K) ∈ popescuI K n ↔
      (∃ i : Fin (n - 1), ∀ j : Fin n, j.1 ≠ i.1 → j.1 ≠ i.1 + 1 → 1 ≤ α j) ∨
        (∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ n - 1 → 1 ≤ α j) := by
  rw [popescuI_eq_span_image, monomial_one_mem_span_squarefree_iff]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, ⟨i, rfl⟩ | rfl, hA⟩
    · exact Or.inl ⟨i, fun j h1 h2 ↦ hA j (mem_popescuLGen_iff.mpr ⟨h1, h2⟩)⟩
    · exact Or.inr fun j h1 h2 ↦ hA j ((mem_popescuLastGen_iff hn).mpr ⟨h1, h2⟩)
  · rintro (⟨i, hi⟩ | hlast)
    · exact ⟨popescuLGen n i, Or.inl ⟨i, rfl⟩,
        fun j hj ↦ hi j (mem_popescuLGen_iff.mp hj).1 (mem_popescuLGen_iff.mp hj).2⟩
    · exact ⟨popescuLastGen n, Or.inr rfl,
        fun j hj ↦ hlast j ((mem_popescuLastGen_iff hn).mp hj).1
          ((mem_popescuLastGen_iff hn).mp hj).2⟩

private lemma map_rename_castSucc_popescuL_eq {K : Type*} [Field K] (n : ℕ) :
    (popescuL K n).map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom =
      Ideal.span ((squarefreeMonomial K) ''
        ((Finset.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) '' Set.range (popescuLGen n))) := by
  rw [popescuL_eq_span_image, Ideal.map_span, Set.image_image, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    squarefreeMonomial_def, map_prod, rename_X, Finset.prod_map, Function.Embedding.coeFn_mk]

private lemma isSquarefreeMonomialIdeal_map_rename_castSucc_popescuL {K : Type*} [Field K] (n : ℕ) :
    IsSquarefreeMonomialIdeal
      ((popescuL K n).map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom) := by
  rw [map_rename_castSucc_popescuL_eq]
  exact isSquarefreeMonomialIdeal_span_image _

private lemma monomial_one_mem_map_popescuL_iff {K : Type*} [Field K] {n : ℕ}
    (α : Fin (n + 1) →₀ ℕ) :
    monomial α (1 : K) ∈
        (popescuL K n).map (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom ↔
      ∃ i : Fin (n - 1), ∀ j : Fin n, j.1 ≠ i.1 → j.1 ≠ i.1 + 1 → 1 ≤ α j.castSucc := by
  rw [map_rename_castSucc_popescuL_eq, monomial_one_mem_span_squarefree_iff]
  simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, fun j hj1 hj2 ↦ hi j (mem_popescuLGen_iff.mpr ⟨hj1, hj2⟩)⟩
  · rintro ⟨i, hi⟩
    exact ⟨popescuLGen n i, ⟨i, rfl⟩,
      fun j hj ↦ hi j (mem_popescuLGen_iff.mp hj).1 (mem_popescuLGen_iff.mp hj).2⟩

private lemma monomial_one_mem_span_X_last_squarefree_iff {K : Type*} [Field K] {n : ℕ}
    (B : Finset (Fin (n + 1))) (α : Fin (n + 1) →₀ ℕ) :
    monomial α (1 : K) ∈ Ideal.span {X (Fin.last n), squarefreeMonomial K B} ↔
      1 ≤ α (Fin.last n) ∨ ∀ k ∈ B, 1 ≤ α k := by
  have hspan :
      (Ideal.span {X (Fin.last n), squarefreeMonomial K B} : Ideal (MvPolynomial (Fin (n + 1)) K)) =
        Ideal.span ((squarefreeMonomial K) '' {{Fin.last n}, B}) := by
    rw [Set.image_pair, squarefreeMonomial_singleton]
  rw [hspan, monomial_one_mem_span_squarefree_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finset.mem_singleton, forall_eq]

private lemma isMonomialIdeal_span_X_squarefree {V R : Type*} [CommSemiring R] (v : V)
    (B : Finset V) :
    IsMonomialIdeal (Ideal.span {X v, squarefreeMonomial R B}) := by
  refine (isSquarefreeMonomialIdeal_iff.mpr ⟨{{v}, B}, ?_⟩).isMonomialIdeal
  rw [Set.image_pair, squarefreeMonomial_singleton]

private lemma popescuL_succ_eq_inf {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    let v : Fin (n + 1) := Fin.last n
    let ιRing := (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    let fLast : MvPolynomial (Fin (n + 1)) K :=
      squarefreeMonomial K (popescuLGen (n + 1) ⟨n - 1, by omega⟩)
    popescuL K (n + 1) = (popescuL K n).map ιRing ⊓ Ideal.span {X v, fLast} := by
  intro v ιRing fLast
  have h1 : IsMonomialIdeal (popescuL K (n + 1)) :=
    (popescuL_isSquarefreeMonomialIdeal K (n + 1)).isMonomialIdeal
  have h2 : IsMonomialIdeal ((popescuL K n).map ιRing ⊓ Ideal.span {X v, fLast}) :=
    (isSquarefreeMonomialIdeal_map_rename_castSucc_popescuL n).isMonomialIdeal.inf
      (isMonomialIdeal_span_X_squarefree v _)
  refine (h1.ext_iff h2).mpr fun α ↦ ?_
  rw [Submodule.mem_inf, monomial_one_mem_popescuL_iff, monomial_one_mem_map_popescuL_iff,
    monomial_one_mem_span_X_last_squarefree_iff]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hil : i.1 < n - 1
    · exact ⟨⟨⟨i.1, hil⟩, fun j hj1 hj2 ↦ hi j.castSucc hj1 hj2⟩,
        Or.inl (hi v (by simp [v]; omega) (by simp [v]; omega))⟩
    · have hi_eq : i.1 = n - 1 := by have := i.isLt; omega
      refine ⟨⟨⟨n - 2, by omega⟩, fun j hj1 hj2 ↦ ?_⟩, Or.inr fun k hk ↦ ?_⟩
      · have hjlt := j.isLt; dsimp only at hj1 hj2
        exact hi j.castSucc (by simp; omega) (by simp; omega)
      · rw [mem_popescuLGen_iff] at hk
        exact hi k (by simp [hi_eq, hk.1]) (by simpa [hi_eq] using hk.2)
  · rintro ⟨⟨i, hi⟩, hv | hf⟩
    · refine ⟨⟨i.1, by have := i.isLt; omega⟩, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkn : k.1 = n
      · exact (Fin.ext hkn : k = v) ▸ hv
      · let j : Fin n := ⟨k.1, by have := k.isLt; omega⟩
        exact (show j.castSucc = k from Fin.ext rfl) ▸ hi j hk1 hk2
    · exact ⟨⟨n - 1, by omega⟩, fun k hk1 hk2 ↦
        hf k (mem_popescuLGen_iff.mpr ⟨hk1, by simpa using hk2⟩)⟩

private lemma popescuL_map_sup_span_last {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    let v : Fin (n + 1) := Fin.last n
    let ιRing := (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    let fLast : MvPolynomial (Fin (n + 1)) K :=
      squarefreeMonomial K (popescuLGen (n + 1) ⟨n - 1, by omega⟩)
    (popescuL K n).map ιRing ⊔ Ideal.span {X v, fLast} =
      (popescuL K n).map ιRing ⊔ Ideal.span {X v} := by
  intro v ιRing fLast
  have hf_mem : fLast ∈ (popescuL K n).map ιRing := by
    let B : Finset (Fin n) := popescuLGen n ⟨n - 2, by omega⟩
    let B' : Finset (Fin (n + 1)) := B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have hsub : B' ⊆ popescuLGen (n + 1) ⟨n - 1, by omega⟩ := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hjlt := j.isLt
      rw [mem_popescuLGen_iff] at hj ⊢
      dsimp only at hj
      exact ⟨by simp; omega, by simp; omega⟩
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K hsub
    have hB_mem : squarefreeMonomial K B' ∈ (popescuL K n).map ιRing := by
      have hB_map : ιRing (squarefreeMonomial K B) = squarefreeMonomial K B' := by
        simp [ιRing, B', squarefreeMonomial_def, map_prod]
      rw [← hB_map]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨n - 2, by omega⟩, rfl⟩)
    rw [show fLast = squarefreeMonomial K (popescuLGen (n + 1) ⟨n - 1, by omega⟩) from rfl, hq]
    exact Ideal.mul_mem_right q _ hB_mem
  have hspan : (Ideal.span {X v, fLast} : Ideal (MvPolynomial (Fin (n + 1)) K)) =
      Ideal.span {X v} ⊔ Ideal.span {fLast} := by
    rw [← Ideal.span_union, Set.singleton_union]
  rw [hspan, ← sup_assoc, sup_comm ((popescuL K n).map ιRing) (Ideal.span {X v}),
    sup_assoc, sup_of_le_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_mem)),
    sup_comm]

private lemma popescuI_succ_eq_inf {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    let v : Fin (n + 1) := Fin.last n
    let ιRing := (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    let u : MvPolynomial (Fin (n + 1)) K := squarefreeMonomial K ((popescuLastGen n).map emb)
    popescuI K (n + 1) = (popescuL K n).map ιRing ⊓ Ideal.span {X v, u} := by
  intro v ιRing emb u
  have h1 : IsMonomialIdeal (popescuI K (n + 1)) :=
    (popescuI_isSquarefreeMonomialIdeal K (n + 1)).isMonomialIdeal
  have h2 : IsMonomialIdeal ((popescuL K n).map ιRing ⊓ Ideal.span {X v, u}) :=
    (isSquarefreeMonomialIdeal_map_rename_castSucc_popescuL n).isMonomialIdeal.inf
      (isMonomialIdeal_span_X_squarefree v _)
  refine (h1.ext_iff h2).mpr fun α ↦ ?_
  rw [Submodule.mem_inf, monomial_one_mem_popescuI_iff (by omega : 2 ≤ n + 1),
    monomial_one_mem_map_popescuL_iff, monomial_one_mem_span_X_last_squarefree_iff]
  constructor
  · rintro (⟨i, hi⟩ | hlast)
    · have hmemL : monomial α (1 : K) ∈ popescuL K (n + 1) :=
        (monomial_one_mem_popescuL_iff α).mpr ⟨i, hi⟩
      rw [popescuL_succ_eq_inf hn, Submodule.mem_inf, monomial_one_mem_map_popescuL_iff,
        monomial_one_mem_span_X_last_squarefree_iff] at hmemL
      refine ⟨hmemL.1, hmemL.2.imp id fun hf k hk ↦ hf k ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hjlt := j.isLt
      rw [mem_popescuLastGen_iff (by omega : 2 ≤ n)] at hj
      rw [mem_popescuLGen_iff]
      exact ⟨hj.2, by dsimp [emb]; omega⟩
    · refine ⟨⟨⟨0, by omega⟩, fun j hj1 _ ↦ hlast j.castSucc hj1 (by
        have := j.isLt; simp; omega)⟩, Or.inr fun k hk ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      have hjlt := j.isLt
      rw [mem_popescuLastGen_iff (by omega : 2 ≤ n)] at hj
      exact hlast j.castSucc hj.1 (by dsimp [emb]; omega)
  · rintro ⟨⟨i, hi⟩, hv | hu⟩
    · refine Or.inl ⟨⟨i.1, by have := i.isLt; omega⟩, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkn : k.1 = n
      · exact (Fin.ext hkn : k = v) ▸ hv
      · let j : Fin n := ⟨k.1, by have := k.isLt; omega⟩
        exact (show j.castSucc = k from Fin.ext rfl) ▸ hi j hk1 hk2
    · have hu' : ∀ j : Fin n, j.1 ≠ 0 → j.1 ≠ n - 1 → 1 ≤ α j.castSucc := fun j hj1 hj2 ↦
        hu j.castSucc (Finset.mem_map.mpr ⟨j, (mem_popescuLastGen_iff (by omega)).mpr ⟨hj1, hj2⟩,
          rfl⟩)
      by_cases hi0 : i.1 = 0
      · refine Or.inr fun k hk0 hkn ↦ ?_
        let j : Fin n := ⟨k.1, by have := k.isLt; omega⟩
        have hkj : j.castSucc = k := Fin.ext rfl
        rw [← hkj]
        by_cases hj1 : j.1 = 1
        · exact hu' j (by dsimp [j] at *; omega) (by dsimp [j] at *; omega)
        · exact hi j (by dsimp [j] at *; omega) (by dsimp [j] at *; omega)
      · refine Or.inl ⟨⟨n - 1, by omega⟩, fun k hkn1 hkn ↦ ?_⟩
        have hklt := k.isLt; dsimp only at hkn1 hkn
        let j : Fin n := ⟨k.1, by omega⟩
        have hkj : j.castSucc = k := Fin.ext rfl
        rw [← hkj]
        by_cases hj0 : j.1 = 0
        · have hilt := i.isLt
          exact hi j (by dsimp [j] at *; omega) (by dsimp [j] at *; omega)
        · exact hu' j hj0 (by dsimp [j] at *; omega)

private lemma popescuL_map_sup_span_u {K : Type*} [Field K] (n : ℕ) :
    let v : Fin (n + 1) := Fin.last n
    let ιRing := (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    let u : MvPolynomial (Fin (n + 1)) K := squarefreeMonomial K ((popescuLastGen n).map emb)
    (popescuL K n).map ιRing ⊔ Ideal.span {X v, u} =
      (popescuI K n).map ιRing ⊔ Ideal.span {X v} := by
  intro v ιRing emb u
  have hu_eq : u = ιRing (squarefreeMonomial K (popescuLastGen n)) := by
    simp [u, ιRing, emb, squarefreeMonomial_def, map_prod]
  have hspan_vu : (Ideal.span {X v, u} : Ideal (MvPolynomial (Fin (n + 1)) K)) =
      Ideal.span {X v} ⊔ Ideal.span {u} := by
    rw [← Ideal.span_union, Set.singleton_union]
  have hmap_last : (Ideal.span {squarefreeMonomial K (popescuLastGen n)}).map ιRing =
      Ideal.span {u} := by
    rw [Ideal.map_span, Set.image_singleton, hu_eq]
  rw [hspan_vu, popescuI_def, Ideal.map_sup, hmap_last,
    sup_comm (Ideal.span {X v}) (Ideal.span {u}), ← sup_assoc,
    sup_comm ((popescuL K n).map ιRing ⊔ Ideal.span {u}) (Ideal.span {X v}),
    sup_comm (Ideal.span {X v}) _]

private lemma popescuL_depth_and_popescuI_depth_three {K : Type*} [Field K] :
    mvPolyGradedDepth K (Fin 3) (popescuL K 3) = ((3 - 1 : ℕ) : ℕ∞) ∧
      mvPolyGradedDepth K (Fin 3) (popescuI K 3) = ((3 - 2 : ℕ) : ℕ∞) := by
  let S₃ := MvPolynomial (Fin 3) K
  let 𝔪₃ := idealOfVars (Fin 3) K
  have hL₃_eq : popescuL K 3 =
      Ideal.span {X (Fin.last 2),
        rename (Fin.castSucc : Fin 2 → Fin 3) (squarefreeMonomial K ({0} : Finset (Fin 2)))} := by
    let R₃ : Ideal S₃ := Ideal.span {X (Fin.last 2), squarefreeMonomial K ({0} : Finset (Fin 3))}
    have hR_eq : (Ideal.span {X (Fin.last 2),
          rename (Fin.castSucc : Fin 2 → Fin 3)
            (squarefreeMonomial K ({0} : Finset (Fin 2)))} : Ideal S₃) = R₃ := by
      simp [R₃, squarefreeMonomial_singleton]
    refine ((popescuL_isSquarefreeMonomialIdeal K 3).isMonomialIdeal.ext_iff
      (hR_eq ▸ isMonomialIdeal_span_X_squarefree (Fin.last 2) ({0} : Finset (Fin 3)))).mpr
      fun α ↦ ?_
    rw [monomial_one_mem_popescuL_iff, hR_eq, monomial_one_mem_span_X_last_squarefree_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (hi (Fin.last 2) (by decide) (by decide))
      · exact Or.inr fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hi 0 (by decide) (by decide)
    · rintro (hv | h0)
      · refine ⟨0, fun j hj1 hj2 ↦ ?_⟩
        fin_cases j
        · exact absurd rfl hj1
        · exact absurd rfl hj2
        · exact hv
      · refine ⟨1, fun j hj1 hj2 ↦ ?_⟩
        fin_cases j
        · exact h0 0 (Finset.mem_singleton_self 0)
        · exact absurd rfl hj1
        · exact absurd rfl hj2
  have hQ_L₃ : 𝔪₃.depth (ModuleCat.of S₃ (S₃ ⧸ popescuL K 3)) = 1 := by
    rw [hL₃_eq]
    simpa using depth_quotient_map_rename_castSucc_span_squarefree_sup_X (K := K) (n := 2)
      (Finset.singleton_nonempty (0 : Fin 2))
  have hI₃_eq : popescuI K 3 = 𝔪₃ := by
    refine le_antisymm (popescuI_le_idealOfVars (by decide)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have h0 : popescuLGen 3 1 = {0} := by ext j; fin_cases j <;> decide
      exact Ideal.mem_sup_left (Ideal.subset_span
        ⟨1, by dsimp only; rw [h0, squarefreeMonomial_singleton]; rfl⟩)
    · have h1 : popescuLastGen 3 = {1} := by ext j; fin_cases j <;> decide
      exact Ideal.mem_sup_right
        (by rw [h1, squarefreeMonomial_singleton]; exact Ideal.mem_span_singleton_self _)
    · have h2 : popescuLGen 3 0 = {2} := by ext j; fin_cases j <;> decide
      exact Ideal.mem_sup_left (Ideal.subset_span
        ⟨0, by dsimp only; rw [h2, squarefreeMonomial_singleton]; rfl⟩)
  have hQ_I₃ : 𝔪₃.depth (ModuleCat.of S₃ (S₃ ⧸ popescuI K 3)) = 0 := by
    rw [hI₃_eq]
    exact depth_idealOfVars_quotient_self_field
  have hL₃_depth : mvPolyGradedDepth K (Fin 3) (popescuL K 3) = ((3 - 1 : ℕ) : ℕ∞) :=
    (mvPolyGradedDepth_ideal_of_quotient (popescuL_isSquarefreeMonomialIdeal K 3).isHomogeneous
      (popescuL_ne_bot (by decide)) (popescuL_ne_top (by decide)) hQ_L₃).trans rfl
  have hI₃_depth : mvPolyGradedDepth K (Fin 3) (popescuI K 3) = ((3 - 2 : ℕ) : ℕ∞) :=
    (mvPolyGradedDepth_ideal_of_quotient (popescuI_isSquarefreeMonomialIdeal K 3).isHomogeneous
      (popescuI_ne_bot (by decide)) (popescuI_ne_top (by decide)) hQ_I₃).trans rfl
  exact ⟨hL₃_depth, hI₃_depth⟩

/-- **Exact depth of `popescuL K n` and `popescuI K n`.** For `3 ≤ n` and any field `K`,
`mvPolyGradedDepth K (Fin n) (popescuL K n) = n - 1` and
`mvPolyGradedDepth K (Fin n) (popescuI K n) = n - 2`. -/
theorem popescuL_depth_and_popescuI_depth {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    mvPolyGradedDepth K (Fin n) (popescuL K n) = ((n - 1 : ℕ) : ℕ∞) ∧
      mvPolyGradedDepth K (Fin n) (popescuI K n) = ((n - 2 : ℕ) : ℕ∞) := by
  induction n, hn using Nat.le_induction with
  | base => exact popescuL_depth_and_popescuI_depth_three
  | succ n hn ih =>
    rcases ih with ⟨ihL, ihI⟩
    let S := MvPolynomial (Fin n) K
    let S₁ := MvPolynomial (Fin (n + 1)) K
    let 𝔪 := idealOfVars (Fin n) K
    let 𝔪₁ := idealOfVars (Fin (n + 1)) K
    let v : Fin (n + 1) := Fin.last n
    let ιRing := (rename (R := K) (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    have hLn_hom := (popescuL_isSquarefreeMonomialIdeal K n).isHomogeneous
    have hIn_hom := (popescuI_isSquarefreeMonomialIdeal K n).isHomogeneous
    have hQLn : 𝔪.depth (ModuleCat.of S (S ⧸ popescuL K n)) = ((n - 2 : ℕ) : ℕ∞) := by
      have h := depth_idealOfVars_quotient_of_ideal_eq hLn_hom
        (popescuL_ne_bot hn) (popescuL_ne_top hn) ihL
      simpa [show n - 1 - 1 = n - 2 by omega] using h
    have hQIn : 𝔪.depth (ModuleCat.of S (S ⧸ popescuI K n)) = ((n - 3 : ℕ) : ℕ∞) := by
      have h := depth_idealOfVars_quotient_of_ideal_eq hIn_hom
        (popescuI_ne_bot hn) (popescuI_ne_top hn) ihI
      simpa [show n - 2 - 1 = n - 3 by omega] using h
    have hMapL :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ (popescuL K n).map ιRing)) = ((n - 1 : ℕ) : ℕ∞) := by
      rw [depth_idealOfVars_quotient_map_rename_castSucc hLn_hom, hQLn, ← Nat.cast_succ]
      exact congrArg Nat.cast (by omega)
    have hSupL :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ ((popescuL K n).map ιRing ⊔ Ideal.span {X v}))) =
          ((n - 2 : ℕ) : ℕ∞) := by
      rw [depth_idealOfVars_quotient_map_rename_castSucc_sup_X hLn_hom, hQLn]
    have hSupI :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ ((popescuI K n).map ιRing ⊔ Ideal.span {X v}))) =
          ((n - 3 : ℕ) : ℕ∞) := by
      rw [depth_idealOfVars_quotient_map_rename_castSucc_sup_X hIn_hom, hQIn]
    -- Depth of `S₁ ⧸ L_{n+1}`
    let B₁ : Finset (Fin (n + 1)) := popescuLGen (n + 1) ⟨n - 1, by omega⟩
    let B₁' : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩
    have hB₁_map : rename (Fin.castSucc : Fin n → Fin (n + 1)) (squarefreeMonomial K B₁') =
        squarefreeMonomial K B₁ := by
      have hset : B₁'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = B₁ := by
        ext k
        simp only [B₁', B₁, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Function.Embedding.coeFn_mk, mem_popescuLGen_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, ⟨hj, _⟩, rfl⟩
          have hjlt := j.isLt
          exact ⟨fun h ↦ hj (Fin.ext h), by dsimp; omega⟩
        · rintro ⟨hk1, hk2⟩
          have hklt := k.isLt
          refine ⟨⟨k.1, by omega⟩, ⟨fun h ↦ hk1 (congrArg Fin.val h), trivial⟩, rfl⟩
      rw [← hset]
      simp [squarefreeMonomial_def, map_prod]
    have hB₁'_ne : B₁'.Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩
    have hJ₁_depth :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ Ideal.span {X v, squarefreeMonomial K B₁})) =
          ((n - 1 : ℕ) : ℕ∞) := by
      rw [← hB₁_map]
      exact depth_quotient_map_rename_castSucc_span_squarefree_sup_X hB₁'_ne
    have hltL :
        𝔪₁.depth (ModuleCat.of S₁
            (S₁ ⧸ ((popescuL K n).map ιRing ⊔ Ideal.span {X v, squarefreeMonomial K B₁}))) <
          𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ (popescuL K n).map ιRing)) ⊓
            𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ Ideal.span {X v, squarefreeMonomial K B₁})) := by
      rw [popescuL_map_sup_span_last hn, hSupL, hMapL, hJ₁_depth, inf_idem]
      exact ENat.natCast_lt_natCast.mpr (by omega)
    have hQL_succ :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ popescuL K (n + 1))) = ((n - 1 : ℕ) : ℕ∞) := by
      rw [popescuL_succ_eq_inf hn, Ideal.depth_inf_quotient_eq_succ_of_lt 𝔪₁ _ _ hltL,
        popescuL_map_sup_span_last hn, hSupL, ← Nat.cast_succ]
      exact congrArg Nat.cast (by omega)
    -- Depth of `S₁ ⧸ I_{n+1}`
    let u : MvPolynomial (Fin (n + 1)) K :=
      squarefreeMonomial K ((popescuLastGen n).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
    have hu_map : rename (Fin.castSucc : Fin n → Fin (n + 1))
        (squarefreeMonomial K (popescuLastGen n)) = u := by
      simp [u, squarefreeMonomial_def, map_prod]
    have hlast_ne : (popescuLastGen n).Nonempty :=
      Finset.card_pos.mp (by rw [card_popescuLastGen (by omega)]; omega)
    have hJ₂_depth :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ Ideal.span {X v, u})) = ((n - 1 : ℕ) : ℕ∞) := by
      rw [← hu_map]
      exact depth_quotient_map_rename_castSucc_span_squarefree_sup_X hlast_ne
    have hltI :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ ((popescuL K n).map ιRing ⊔ Ideal.span {X v, u}))) <
          𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ (popescuL K n).map ιRing)) ⊓
            𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ Ideal.span {X v, u})) := by
      rw [popescuL_map_sup_span_u n, hSupI, hMapL, hJ₂_depth, inf_idem]
      exact ENat.natCast_lt_natCast.mpr (by omega)
    have hQI_succ :
        𝔪₁.depth (ModuleCat.of S₁ (S₁ ⧸ popescuI K (n + 1))) = ((n - 2 : ℕ) : ℕ∞) := by
      rw [popescuI_succ_eq_inf hn, Ideal.depth_inf_quotient_eq_succ_of_lt 𝔪₁ _ _ hltI,
        popescuL_map_sup_span_u n, hSupI, ← Nat.cast_succ]
      exact congrArg Nat.cast (by omega)
    have hL_succ :
        mvPolyGradedDepth K (Fin (n + 1)) (popescuL K (n + 1)) =
          (((n + 1) - 1 : ℕ) : ℕ∞) := by
      rw [mvPolyGradedDepth_ideal_of_quotient
        (popescuL_isSquarefreeMonomialIdeal K (n + 1)).isHomogeneous
        (popescuL_ne_bot (by omega)) (popescuL_ne_top (by omega)) hQL_succ]
      exact congrArg Nat.cast (by omega)
    have hI_succ :
        mvPolyGradedDepth K (Fin (n + 1)) (popescuI K (n + 1)) =
          (((n + 1) - 2 : ℕ) : ℕ∞) := by
      rw [mvPolyGradedDepth_ideal_of_quotient
        (popescuI_isSquarefreeMonomialIdeal K (n + 1)).isHomogeneous
        (popescuI_ne_bot (by omega)) (popescuI_ne_top (by omega)) hQI_succ]
      exact congrArg Nat.cast (by omega)
    exact ⟨hL_succ, hI_succ⟩

/-- **Exact depth of `popescuL K n`.** For `3 ≤ n` and any field `K`,
`mvPolyGradedDepth K (Fin n) (popescuL K n) = ((n - 1 : ℕ) : ℕ∞)`. -/
theorem popescuL_depth {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    mvPolyGradedDepth K (Fin n) (popescuL K n) = ((n - 1 : ℕ) : ℕ∞) :=
  (popescuL_depth_and_popescuI_depth hn).1

/-- **Exact depth of `popescuI K n`.** For `3 ≤ n` and any field `K`,
`mvPolyGradedDepth K (Fin n) (popescuI K n) = ((n - 2 : ℕ) : ℕ∞)`. -/
theorem popescuI_depth {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    mvPolyGradedDepth K (Fin n) (popescuI K n) = ((n - 2 : ℕ) : ℕ∞) :=
  (popescuL_depth_and_popescuI_depth hn).2

/-- Concrete `[Nontrivial]` witness on `ℚ[X₀, X₁, X₂, X₃]` for `n = 4`, `d = 2`: verifies
`IsSquarefreeMonomialIdeal`, minimal generator count `4 = 4.choose 3`, sharpness bound
`4 ≤ popescuRatioMulChoose 4 2`, and depths `depth L_4 = 3`, `depth I_4 = 2`. -/
theorem witness_popescu_finFour_rat :
    IsSquarefreeMonomialIdeal (popescuL ℚ 4) ∧
      IsSquarefreeMonomialIdeal (popescuI ℚ 4) ∧
      minimalGeneratorCount (popescuI ℚ 4) = 4 ∧
      minimalGeneratorCount (popescuI ℚ 4) = (4 : ℕ).choose 3 ∧
      (minimalGeneratorCount (popescuI ℚ 4) : ℚ) ≤ popescuRatioMulChoose 4 2 ∧
      mvPolyGradedDepth ℚ (Fin 4) (popescuL ℚ 4) = 3 ∧
      mvPolyGradedDepth ℚ (Fin 4) (popescuI ℚ 4) = 2 := by
  refine ⟨popescuL_isSquarefreeMonomialIdeal ℚ 4, popescuI_isSquarefreeMonomialIdeal ℚ 4,
    popescuI_minimalGeneratorCount_eq (n := 4) (by decide),
    popescuI_minimalGeneratorCount_eq_choose (n := 4) (by decide),
    popescuI_minimalGeneratorCount_le_ratio (n := 4) (by decide),
    ?_, ?_⟩
  · simpa using popescuL_depth (K := ℚ) (n := 4) (by decide)
  · simpa using popescuI_depth (K := ℚ) (n := 4) (by decide)

end LemmaSix

end Papers.arxiv_1107_2621

end
