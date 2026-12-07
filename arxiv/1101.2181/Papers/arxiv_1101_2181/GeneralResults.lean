module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Tran Thi Hieu
   Nghia, "Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals",
   arXiv:1101.2181 (v2), https://arxiv.org/abs/1101.2181. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1101_2181.MDAlgebra

/-!
# General Structural Results on MD-Algebras

Formalization of Subsection 2.1 (*Some Results on the Class of MD-algebras*) from Le Anh Vu,
Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification of 5-Dimensional MD-Algebras Having
Non-Commutative Derived Ideals*, `arXiv:1101.2181v2` (`https://arxiv.org/abs/1101.2181`). All
proofs rely only on standard Lean axioms.

## Source correspondence

* `main.tex:117-118`, `main.tex:174-200` (Theorem 2.1.1):
  `not_isMDAlgebra_of_finrank_derivedSeries_two_add_one`,
  `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_pred`.
* `main.tex:122-135` (Lemma 2.1.2): `bijective_adRestrict_derivedSeries_two`.
* `main.tex:137-150` (Lemma 2.1.3): `exists_add_mem_derivedSeries_two_lie_eq_zero`,
  `exists_adapted_basis_lie_eq_zero_of_finrank_derivedSeries_two_add_one`.
* `main.tex:152-170` (Lemma 2.1.4): `lie_mem_span_of_lie_eq_zero`.
* `main.tex:207-209`, `main.tex:277-326` (Theorem 2.1.5):
  `isMDnAlgebra_iff_isLieAbelian_derivedSeries_one`.
* `main.tex:214-228` (Lemma 2.1.6):
  `maxKirillovRank_eq_two_of_finrank_derivedSeries_one_eq_pred`,
  `kirillovRank_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred`,
  `coadjointOrbitDim_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred`.
* `main.tex:231-274` (Lemma 2.1.7): `bijective_ad_quotient_derivedSeries`,
  `isUnit_ad_quotient_matrix`, `det_ad_quotient_matrix_ne_zero`.

## Main declarations

* `derivedSeries_succ_lt_of_ne_bot`, `finrank_derivedSeries_succ_lt_of_ne_bot`,
  `exists_adapted_basis_two_ideals`.
* `adRestrictIdeal`, `bijective_adRestrict_derivedSeries_two`,
  `exists_add_mem_derivedSeries_two_lie_eq_zero`,
  `exists_adapted_basis_lie_eq_zero_of_finrank_derivedSeries_two_add_one`,
  `lie_mem_span_of_lie_eq_zero`, `not_isMDAlgebra_of_finrank_derivedSeries_two_add_one`,
  `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_pred`.
* `maxKirillovRank_eq_two_of_finrank_derivedSeries_one_eq_pred`,
  `kirillovRank_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred`,
  `coadjointOrbitDim_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred`,
  `derivedTwoSubmodule`, `adQuotientDerivedSeries`, `bijective_ad_quotient_derivedSeries`,
  `isUnit_ad_quotient_matrix`, `det_ad_quotient_matrix_ne_zero`,
  `isMDnAlgebra_iff_isLieAbelian_derivedSeries_one`.
-/

public section

open scoped Manifold ContDiff Matrix
open Module (Dual Basis finrank)
open TauCeti.Lie

namespace Papers.arxiv_1101_2181

/-! ### Part 1: Solvable Derived-Series Descent and Adapted Flag Bases -/

section SolvableDescentAndFlagBasis

private theorem finrank_toSubmodule_eq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : finrank K I.toSubmodule = finrank K I := rfl

private theorem lieIdeal_finrank_pos_of_ne_bot {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] {I : LieIdeal K L} (hI : I ≠ ⊥) :
    1 ≤ finrank K I :=
  Nat.pos_of_ne_zero fun h0 ↦
    hI ((LieSubmodule.toSubmodule_eq_bot I).mp (Submodule.finrank_eq_zero.mp h0))

private theorem basis_repr_self_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) {i j : Fin n} (h : i.val ≠ j.val) : b.repr (b i) j = 0 := by
  rw [b.repr_self, Finsupp.single_eq_of_ne (fun heq ↦ h (congrArg Fin.val heq).symm)]

private theorem finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) :
    finrank ℝ (ℝ ∙ x) ≤ 1 := by
  by_cases h : x = 0
  · rw [h, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton h]

private theorem isUnit_of_mulVec_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ v : Fin m → ℝ, A *ᵥ v = 0 → v = 0) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp <|
    (LinearMap.ker_eq_bot (f := Matrix.mulVecLin A)).mp
      (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℝ).mpr (h v hv))

private theorem det_ne_zero_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    A.det ≠ 0 := by
  obtain ⟨u, hu⟩ := hA
  exact left_ne_zero_of_mul_eq_one (b := u.inv.det)
    (by rw [← Matrix.det_mul, ← hu, u.val_inv, Matrix.det_one])

/-- In any solvable Lie algebra, every nonzero term of the derived series strictly contains the
next term. -/
theorem derivedSeries_succ_lt_of_ne_bot {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSolvable L] {m : ℕ} (hm : LieAlgebra.derivedSeries R L m ≠ ⊥) :
    LieAlgebra.derivedSeries R L (m + 1) < LieAlgebra.derivedSeries R L m := by
  refine lt_of_le_of_ne (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ m) fun heq ↦ hm ?_
  have hconst (j : ℕ) :
      LieAlgebra.derivedSeries R L (m + j) = LieAlgebra.derivedSeries R L m := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      change ⁅LieAlgebra.derivedSeries R L (m + j), LieAlgebra.derivedSeries R L (m + j)⁆ = _
      rw [ih, ← LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def]; exact heq
  obtain ⟨N, hN⟩ := LieAlgebra.IsSolvable.solvable (R := R) (L := L)
  have hle : LieAlgebra.derivedSeries R L m ≤ LieAlgebra.derivedSeries R L N :=
    hconst N ▸ LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_add_left N m)
  exact le_bot_iff.mp (hle.trans hN.le)

/-- In a finite-dimensional solvable Lie algebra over a field, every nonzero term of the derived
series has strictly larger dimension than the next term. -/
theorem finrank_derivedSeries_succ_lt_of_ne_bot {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSolvable L] {m : ℕ}
    (hm : LieAlgebra.derivedSeries K L m ≠ ⊥) :
    finrank K (LieAlgebra.derivedSeries K L (m + 1)) <
      finrank K (LieAlgebra.derivedSeries K L m) := by
  have hlt := derivedSeries_succ_lt_of_ne_bot hm
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hlt.le fun h ↦ hlt.ne (LieSubmodule.toSubmodule_injective h))

private theorem mem_span_basis_image_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (s : Set (Fin n)) (x : V) :
    x ∈ Submodule.span K (b '' s) ↔ ∀ i : Fin n, i ∉ s → b.repr x i = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · refine Submodule.span_induction ?_ (by intro _ _; simp)
      (fun _ _ _ _ hu hv i hi ↦ by simp [hu i hi, hv i hi])
      (fun _ _ _ hu i hi ↦ by simp [hu i hi]) hx
    rintro _ ⟨j, hj, rfl⟩ i hi
    rw [b.repr_self, Finsupp.single_eq_of_ne (fun hji ↦ hi (by subst hji; exact hj))]
  · rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [h i hi, zero_smul]; exact Submodule.zero_mem _

/-- **Adapted flag basis**: for any nested pair of subspaces $V_2 \le V_1$ of an $n$-dimensional
vector space $V$, there exists an ordered basis $b : \mathrm{Fin}\, n \to V$ such that $V_1$ is
spanned by $\{b_i \mid n - \dim V_1 \le i\}$ and $V_2$ is spanned by
$\{b_i \mid n - \dim V_2 \le i\}$, with matching coordinate vanishing characterizations. -/
theorem exists_adapted_basis_two_ideals {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {V₁ V₂ : Submodule K V} (h21 : V₂ ≤ V₁) {n : ℕ}
    (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ x : V, x ∈ V₁ ↔ ∀ i : Fin n, i.val < n - finrank K V₁ → b.repr x i = 0) ∧
      (∀ x : V, x ∈ V₂ ↔ ∀ i : Fin n, i.val < n - finrank K V₂ → b.repr x i = 0) ∧
      V₁ = Submodule.span K (b '' {i : Fin n | n - finrank K V₁ ≤ i.val}) ∧
      V₂ = Submodule.span K (b '' {i : Fin n | n - finrank K V₂ ≤ i.val}) := by
  set d₁ : ℕ := finrank K V₁; set d₂ : ℕ := finrank K V₂
  set k : ℕ := n - d₁; set m : ℕ := n - d₂
  have hd21 : d₂ ≤ d₁ := Submodule.finrank_mono h21
  have hd1n : d₁ ≤ n := hn ▸ Submodule.finrank_le V₁
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl V₁
  have hdC₁ : finrank K C₁ = k := by have := Submodule.finrank_add_eq_of_isCompl hC₁; omega
  let W₂ : Submodule K V₁ := V₂.comap V₁.subtype
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl W₂
  have hdW₂ : finrank K W₂ = d₂ := (Submodule.comapSubtypeEquivOfLe h21).finrank_eq
  have hdU₁ : finrank K U₁ = m - k := by have := Submodule.finrank_add_eq_of_isCompl hU₁; omega
  let bC₁ := (Module.finBasis K C₁).reindex (finCongr hdC₁)
  let bU₁ := (Module.finBasis K U₁).reindex (finCongr hdU₁)
  let bW₂ := (Module.finBasis K W₂).reindex (finCongr hdW₂)
  let e₁ := Submodule.prodEquivOfIsCompl U₁ W₂ hU₁.symm; let b₁ := (bU₁.prod bW₂).map e₁
  let e₀ := Submodule.prodEquivOfIsCompl C₁ V₁ hC₁.symm; let b₀ := (bC₁.prod b₁).map e₀
  let eq₁ : Fin (m - k) ⊕ Fin d₂ ≃ Fin d₁ := finSumFinEquiv.trans (finCongr (by omega))
  let eq₀ : Fin k ⊕ (Fin (m - k) ⊕ Fin d₂) ≃ Fin n :=
    ((Equiv.refl (Fin k)).sumCongr eq₁).trans (finSumFinEquiv.trans (finCongr (by omega)))
  let b : Basis (Fin n) K V := b₀.reindex eq₀
  have hsymm_lt_k {i : Fin n} (hi : i.val < k) : eq₀.symm i = Sum.inl ⟨i.val, hi⟩ :=
    eq₀.symm_apply_eq.mpr (Fin.ext (by simp [eq₀, eq₁]))
  have hsymm_mid {i : Fin n} (hlo : k ≤ i.val) (hhi : i.val < m) :
      eq₀.symm i = Sum.inr (Sum.inl ⟨i.val - k, by omega⟩) :=
    eq₀.symm_apply_eq.mpr (Fin.ext (by simp [eq₀, eq₁]; omega))
  have hsymm_ge_m {i : Fin n} (hlo : m ≤ i.val) :
      eq₀.symm i = Sum.inr (Sum.inr ⟨i.val - m, by omega⟩) :=
    eq₀.symm_apply_eq.mpr (Fin.ext <| by
      simp only [eq₀, eq₁, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)
  have hb_inr (s : Fin (m - k) ⊕ Fin d₂) : b₀ (Sum.inr s) = (b₁ s : V) := by
    change ((bC₁.prod b₁ (Sum.inr s)).1 : V) + ((bC₁.prod b₁ (Sum.inr s)).2 : V) = _
    rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add]
  have he₀_right {x : V} (hx : x ∈ V₁) : e₀.symm x = (0, ⟨x, hx⟩) := e₀.symm_apply_eq.mpr <| by
    change x = ((0 : C₁) : V) + x; rw [ZeroMemClass.coe_zero, zero_add]
  have hV1_iff (x : V) : x ∈ V₁ ↔ ∀ i : Fin n, i.val < k → b.repr x i = 0 := by
    refine ⟨fun hx i hi ↦ ?_, fun h ↦ ?_⟩
    · rw [Basis.repr_reindex_apply, hsymm_lt_k hi]
      simp only [b₀, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]
      rw [he₀_right hx, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    · rw [← b.sum_repr x]; refine Submodule.sum_mem V₁ fun i _ ↦ ?_
      by_cases hi : i.val < k
      · rw [h i hi, zero_smul]; exact V₁.zero_mem
      · refine V₁.smul_mem _ ?_; rw [Basis.reindex_apply]
        by_cases him : i.val < m
        · rw [hsymm_mid (by omega) him, hb_inr]; exact (b₁ _).2
        · rw [hsymm_ge_m (by omega), hb_inr]; exact (b₁ _).2
  have hV2_iff (x : V) : x ∈ V₂ ↔ ∀ i : Fin n, i.val < m → b.repr x i = 0 := by
    refine ⟨fun hx i hi ↦ ?_, fun h ↦ ?_⟩
    · by_cases hik : i.val < k
      · exact (hV1_iff x).mp (h21 hx) i hik
      · rw [Basis.repr_reindex_apply, hsymm_mid (by omega) hi]
        simp only [b₀, b₁, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr,
          Basis.prod_repr_inl]
        have hsym1 : e₁.symm ⟨x, h21 hx⟩ = (0, ⟨⟨x, h21 hx⟩, hx⟩) := e₁.symm_apply_eq.mpr <| by
          apply Subtype.ext; change x = (((0 : U₁) : V₁) : V) + x
          rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, zero_add]
        rw [he₀_right (h21 hx), hsym1, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    · rw [← b.sum_repr x]; refine Submodule.sum_mem V₂ fun i _ ↦ ?_
      by_cases hi : i.val < m
      · rw [h i hi, zero_smul]; exact V₂.zero_mem
      · rw [Basis.reindex_apply, hsymm_ge_m (by omega), hb_inr]
        have hmem : ∀ a : Fin d₂, (b₁ (Sum.inr a) : V) = ((bW₂ a : V₁) : V) := fun a ↦ by
          change (((bU₁.prod bW₂ (Sum.inr a)).1 : V₁) : V) +
            (((bU₁.prod bW₂ (Sum.inr a)).2 : V₁) : V) = _
          rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero,
            ZeroMemClass.coe_zero, zero_add]
        rw [hmem]; exact V₂.smul_mem _ (bW₂ _).2
  have hsp (S : Submodule K V) (c : ℕ)
      (h : ∀ x, x ∈ S ↔ ∀ i : Fin n, i.val < c → b.repr x i = 0) :
      S = Submodule.span K (b '' {i : Fin n | c ≤ i.val}) := by
    ext x; rw [h x, mem_span_basis_image_iff]
    exact ⟨fun f i hi ↦ f i (by simpa using hi), fun f i hi ↦ f i (by simpa using hi)⟩
  exact ⟨b, hV1_iff, hV2_iff, hsp V₁ k hV1_iff, hsp V₂ m hV2_iff⟩

end SolvableDescentAndFlagBasis

/-! ### Part 2: Codimension-One Second Derived Ideal Lemmas and Obstruction -/

section CodimOneDerivedTwo
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The restriction of the adjoint operator $\mathrm{ad}_X = [X, \cdot]$ to a Lie ideal
$I \trianglelefteq L$. -/
def adRestrictIdeal (I : LieIdeal ℝ L) (X : L) : I →ₗ[ℝ] I := LieModule.toEnd ℝ L I X

/-- Definitional unfolding of `adRestrictIdeal`. -/
theorem adRestrictIdeal_def (I : LieIdeal ℝ L) (X : L) :
    adRestrictIdeal I X = LieModule.toEnd ℝ L I X := by rfl

/-- Evaluation of `adRestrictIdeal I X` coerced to the ambient Lie algebra $L$. -/
@[simp] theorem adRestrictIdeal_apply (I : LieIdeal ℝ L) (X : L) (y : I) :
    (adRestrictIdeal I X y : L) = ⁅X, (y : L)⁆ := by rfl

/-- `adRestrictIdeal` sends Lie brackets to endomorphism commutators. -/
theorem adRestrictIdeal_lie (I : LieIdeal ℝ L) (X Y : L) :
    adRestrictIdeal I ⁅X, Y⁆ =
      adRestrictIdeal I X * adRestrictIdeal I Y - adRestrictIdeal I Y * adRestrictIdeal I X := by
  ext y; exact lie_lie X Y (y : L)

/-- `adRestrictIdeal I` is $\mathbb{R}$-linear in the acting element $X \in L$. -/
theorem adRestrictIdeal_smul (I : LieIdeal ℝ L) (c : ℝ) (X : L) :
    adRestrictIdeal I (c • X) = c • adRestrictIdeal I X :=
  map_smul (LieModule.toEnd ℝ L I) c X

private theorem derivedSeries_one_eq_sup_span_singleton [FiniteDimensional ℝ L]
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    {X : L} (hX1 : X ∈ LieAlgebra.derivedSeries ℝ L 1)
    (hX2 : X ∉ LieAlgebra.derivedSeries ℝ L 2) :
    (LieAlgebra.derivedSeries ℝ L 2).toSubmodule ⊔ (ℝ ∙ X) =
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_eq
    (sup_le (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX1))) ?_
  have hX2' : X ∉ (LieAlgebra.derivedSeries ℝ L 2).toSubmodule := hX2
  rw [Submodule.finrank_sup_span_singleton hX2', finrank_toSubmodule_eq, finrank_toSubmodule_eq]
  exact hdim

/-- **Adjoint automorphism on a codimension-one abelian second derived ideal**: if $L^2$ is
abelian and $\dim L^2 + 1 = \dim L^1$, then for any $X \in L^1 \setminus L^2$, the restricted
adjoint map $\mathrm{ad}_X|_{L^2} : L^2 \to L^2$ is bijective. -/
theorem bijective_adRestrict_derivedSeries_two [FiniteDimensional ℝ L]
    [IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2)]
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    {X : L} (hX1 : X ∈ LieAlgebra.derivedSeries ℝ L 1)
    (hX2 : X ∉ LieAlgebra.derivedSeries ℝ L 2) :
    Function.Bijective (adRestrictIdeal (LieAlgebra.derivedSeries ℝ L 2) X) := by
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hsup : G2.toSubmodule ⊔ (ℝ ∙ X) = G1.toSubmodule :=
    derivedSeries_one_eq_sup_span_singleton hdim hX1 hX2
  have hsurj : Function.Surjective (adRestrictIdeal G2 X) := by
    let R : Submodule ℝ L := (LinearMap.range (adRestrictIdeal G2 X)).map G2.toSubmodule.subtype
    have hG2_le : G2.toSubmodule ≤ R := by
      change (LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤).toSubmodule ≤ R
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have hu' : u ∈ G2.toSubmodule ⊔ (ℝ ∙ X) := by rw [hsup]; exact hu
      have hv' : v ∈ G2.toSubmodule ⊔ (ℝ ∙ X) := by rw [hsup]; exact hv
      obtain ⟨u₂, hu₂, _, hxu, rfl⟩ := Submodule.mem_sup.mp hu'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxu
      obtain ⟨v₂, hv₂, _, hxv, rfl⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have hbr : ⁅u₂ + a • X, v₂ + b • X⁆ = ⁅X, a • v₂ - b • u₂⁆ := by
        have h1 : ⁅u₂, b • X⁆ = -(b • ⁅X, u₂⁆) := by rw [lie_smul, ← lie_skew u₂ X, smul_neg]
        rw [add_lie, lie_add, lie_add, LieIdeal.lie_eq_zero_of_mem hu₂ hv₂, h1, smul_lie,
          smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_add, add_zero, lie_sub,
          lie_smul, lie_smul]; abel
      exact Submodule.mem_map.mpr ⟨adRestrictIdeal G2 X ⟨a • v₂ - b • u₂,
        G2.sub_mem (G2.smul_mem a hv₂) (G2.smul_mem b hu₂)⟩,
        LinearMap.mem_range_self _ _, hbr.symm⟩
    intro z
    obtain ⟨_, hy, hyz⟩ := Submodule.mem_map.mp (hG2_le z.2)
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hy; exact ⟨w, Subtype.ext hyz⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- **Centralizer shift modulo a nontrivial codimension-one abelian second derived ideal**: under
the hypotheses of `bijective_adRestrict_derivedSeries_two` with $L^2 \neq \bot$, every element
$Y \in L$ can be translated by some $Z \in L^2$ so that $[Y + Z, X] = 0$. -/
theorem exists_add_mem_derivedSeries_two_lie_eq_zero [FiniteDimensional ℝ L]
    [IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2)]
    (hG2 : LieAlgebra.derivedSeries ℝ L 2 ≠ ⊥)
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    {X : L} (hX1 : X ∈ LieAlgebra.derivedSeries ℝ L 1)
    (hX2 : X ∉ LieAlgebra.derivedSeries ℝ L 2) (Y : L) :
    ∃ Z ∈ LieAlgebra.derivedSeries ℝ L 2, ⁅Y + Z, X⁆ = 0 := by
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hYX : ⁅Y, X⁆ ∈ G2.toSubmodule ⊔ (ℝ ∙ X) :=
    (derivedSeries_one_eq_sup_span_singleton hdim hX1 hX2).symm ▸
      (LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal ℝ L)) (N := (⊤ : LieIdeal ℝ L))
        trivial trivial)
  obtain ⟨W, hW, _, hXc, hWXc⟩ := Submodule.mem_sup.mp hYX
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXc
  have hbij := bijective_adRestrict_derivedSeries_two hdim hX1 hX2
  obtain ⟨Z, hZ⟩ := hbij.2 ⟨W, hW⟩
  have hYZ : ⁅Y + (Z : L), X⁆ = c • X := by
    rw [add_lie, ← hWXc, ← lie_skew (Z : L) X,
      show ⁅X, (Z : L)⁆ = W from congrArg Subtype.val hZ]; abel
  let A : Module.End ℝ G2 := adRestrictIdeal G2 (Y + (Z : L))
  let B : Module.End ℝ G2 := adRestrictIdeal G2 X
  let e : G2 ≃ₗ[ℝ] G2 := LinearEquiv.ofBijective B hbij
  let Binv : Module.End ℝ G2 := e.symm.toLinearMap
  have hmul : A - B * (A * Binv) = c • (1 : Module.End ℝ G2) := by
    have hcomm : A * B - B * A = c • B := by
      rw [← adRestrictIdeal_lie G2 (Y + (Z : L)) X, hYZ, adRestrictIdeal_smul]
    simpa only [sub_mul, smul_mul_assoc, mul_assoc,
      show B * Binv = 1 from LinearMap.ext e.apply_symm_apply, mul_one] using
      congrArg (· * Binv) hcomm
  have htr : c * (finrank ℝ G2 : ℝ) = 0 := by
    have ht := congrArg (LinearMap.trace ℝ G2) hmul
    rw [map_sub, LinearMap.trace_mul_comm ℝ B (A * Binv), mul_assoc,
      show Binv * B = 1 from LinearMap.ext e.symm_apply_apply, mul_one, sub_self,
      map_smul, LinearMap.trace_one, smul_eq_mul] at ht; exact ht.symm
  have hfin_ne : (finrank ℝ G2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lieIdeal_finrank_pos_of_ne_bot hG2))
  exact ⟨(Z : L), Z.2, by rw [hYZ, (mul_eq_zero.mp htr).resolve_right hfin_ne, zero_smul]⟩

/-- **Adapted basis with vanishing brackets against the codimension-one generator**: given a basis
adapted to $L^2 \subset L^1 \subset L$ with $\dim L^2 + 1 = \dim L^1$, $L^2$ abelian and nonzero,
and $X_{k+1} = b_k \in L^1 \setminus L^2$, one can modify the first $k$ basis vectors by elements
of $L^2$ to obtain an adapted basis $b'$ satisfying $[b'_i, b'_k] = 0$ for all $i < k$. -/
theorem exists_adapted_basis_lie_eq_zero_of_finrank_derivedSeries_two_add_one
    [FiniteDimensional ℝ L] [IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2)]
    (hG2_ne : LieAlgebra.derivedSeries ℝ L 2 ≠ ⊥)
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    {n k : ℕ} (hk : k < n) (b : Basis (Fin n) ℝ L)
    (hG1 : ∀ x : L, x ∈ LieAlgebra.derivedSeries ℝ L 1 ↔
      ∀ i : Fin n, i.val < k → b.repr x i = 0)
    (hG2 : ∀ x : L, x ∈ LieAlgebra.derivedSeries ℝ L 2 ↔
      ∀ i : Fin n, i.val < k + 1 → b.repr x i = 0) :
    ∃ b' : Basis (Fin n) ℝ L,
      (∀ i : Fin n, b' i - b i ∈ LieAlgebra.derivedSeries ℝ L 2) ∧
      (∀ i : Fin n, k ≤ i.val → b' i = b i) ∧
      (∀ i : Fin n, i.val < k → ⁅b' i, b' ⟨k, hk⟩⁆ = 0) ∧
      (∀ x : L, x ∈ LieAlgebra.derivedSeries ℝ L 1 ↔
        ∀ i : Fin n, i.val < k → b'.repr x i = 0) ∧
      (∀ x : L, x ∈ LieAlgebra.derivedSeries ℝ L 2 ↔
        ∀ i : Fin n, i.val < k + 1 → b'.repr x i = 0) := by
  let X : L := b ⟨k, hk⟩
  have hX1 : X ∈ LieAlgebra.derivedSeries ℝ L 1 :=
    (hG1 X).mpr fun i hi ↦ basis_repr_self_eq_zero b (by dsimp; omega)
  have hX2 : X ∉ LieAlgebra.derivedSeries ℝ L 2 := fun hmem ↦ by
    have h0 := (hG2 X).mp hmem ⟨k, hk⟩ (by dsimp; omega)
    rw [b.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0
  have hz_ex (i : Fin n) : ∃ z ∈ LieAlgebra.derivedSeries ℝ L 2,
      (k ≤ i.val → z = 0) ∧ (i.val < k → ⁅b i + z, X⁆ = 0) := by
    by_cases hi : i.val < k
    · obtain ⟨z, hz, hbr⟩ :=
        exists_add_mem_derivedSeries_two_lie_eq_zero hG2_ne hdim hX1 hX2 (b i)
      exact ⟨z, hz, fun hge ↦ absurd hi (not_lt.mpr hge), fun _ ↦ hbr⟩
    · exact ⟨0, zero_mem _, fun _ ↦ rfl, fun hlt ↦ absurd hlt hi⟩
  choose z hzG2 hz_ge hz_lt using hz_ex
  let T : L →ₗ[ℝ] L := b.constr ℝ fun i ↦ b i + z i
  let S : L →ₗ[ℝ] L := b.constr ℝ fun i ↦ b i - z i
  have hfix (f : Fin n → L) (hf : ∀ j : Fin n, k + 1 ≤ j.val → f j = b j) {w : L}
      (hw : w ∈ LieAlgebra.derivedSeries ℝ L 2) : b.constr ℝ f w = w := by
    conv_lhs => rw [← b.sum_repr w]
    conv_rhs => rw [← b.sum_repr w]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, Basis.constr_basis]
    by_cases hj : j.val < k + 1
    · rw [(hG2 w).mp hw j hj, zero_smul, zero_smul]
    · rw [hf j (by omega)]
  let b' : Basis (Fin n) ℝ L := b.map (LinearEquiv.ofLinearMap T S
    (b.ext fun i ↦ by
      rw [LinearMap.comp_apply, Basis.constr_basis, map_sub, Basis.constr_basis,
        hfix _ (fun j hj ↦ by rw [hz_ge j (by omega), add_zero]) (hzG2 i),
        add_sub_cancel_right, LinearMap.id_apply])
    (b.ext fun i ↦ by
      rw [LinearMap.comp_apply, Basis.constr_basis, map_add, Basis.constr_basis,
        hfix _ (fun j hj ↦ by rw [hz_ge j (by omega), sub_zero]) (hzG2 i),
        sub_add_cancel, LinearMap.id_apply]))
  have hb'_apply (i : Fin n) : b' i = b i + z i := b.constr_basis ℝ (fun j ↦ b j + z j) i
  have hrepr_eq (x : L) {j : Fin n} (hj : j.val < k + 1) : b'.repr x j = b.repr x j := by
    change b.repr (S x) j = b.repr x j
    have hS_sub : S x - x ∈ LieAlgebra.derivedSeries ℝ L 2 := by
      have hsub : S x - x = -(∑ i : Fin n, b.repr x i • z i) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Basis.constr_basis, smul_sub]; abel
      rw [hsub]
      exact neg_mem (Submodule.sum_mem (LieAlgebra.derivedSeries ℝ L 2).toSubmodule fun i _ ↦
        Submodule.smul_mem _ _ (hzG2 i))
    have h0 : b.repr (S x - x) j = 0 := (hG2 _).mp hS_sub j hj
    rwa [map_sub, Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
  refine ⟨b', fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hb'_apply, add_sub_cancel_left]; exact hzG2 i
  · rw [hb'_apply, hz_ge i hi, add_zero]
  · rw [hb'_apply, hb'_apply ⟨k, hk⟩, hz_ge ⟨k, hk⟩ le_rfl, add_zero]; exact hz_lt i hi
  · rw [hG1 x]; exact forall₂_congr fun i hi ↦ by rw [hrepr_eq x (by omega)]
  · rw [hG2 x]; exact forall₂_congr fun i hi ↦ by rw [hrepr_eq x hi]

/-- **Bracket closure into the codimension-one line**: under the hypotheses of
`bijective_adRestrict_derivedSeries_two`, if two elements $U, V \in L$ both commute with
$X \in L^1 \setminus L^2$, then $[U, V] \in \mathbb{R} \cdot X$. -/
theorem lie_mem_span_of_lie_eq_zero [FiniteDimensional ℝ L]
    [IsLieAbelian (LieAlgebra.derivedSeries ℝ L 2)]
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1))
    {X : L} (hX1 : X ∈ LieAlgebra.derivedSeries ℝ L 1)
    (hX2 : X ∉ LieAlgebra.derivedSeries ℝ L 2)
    {U V : L} (hUX : ⁅U, X⁆ = 0) (hVX : ⁅V, X⁆ = 0) :
    ⁅U, V⁆ ∈ ℝ ∙ X := by
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hUV : ⁅U, V⁆ ∈ G2.toSubmodule ⊔ (ℝ ∙ X) :=
    (derivedSeries_one_eq_sup_span_singleton hdim hX1 hX2).symm ▸
      (LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal ℝ L)) (N := (⊤ : LieIdeal ℝ L))
        trivial trivial)
  obtain ⟨W, hW, _, hXc, hWXc⟩ := Submodule.mem_sup.mp hUV
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXc
  have hXW : ⁅X, W⁆ = 0 := by
    have hjac := lie_jacobi U V X
    rw [hVX, show ⁅X, U⁆ = 0 by rw [← lie_skew, hUX, neg_zero], lie_zero, lie_zero,
      zero_add, zero_add, ← hWXc, lie_add, lie_smul, lie_self, smul_zero, add_zero] at hjac
    exact hjac
  have hW0 : (⟨W, hW⟩ : G2) = 0 :=
    (bijective_adRestrict_derivedSeries_two hdim hX1 hX2).1
      (by rw [map_zero]; exact Subtype.ext hXW)
  rw [← hWXc, show W = 0 from congrArg Subtype.val hW0, zero_add]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

private theorem det_fromBlocks_skew_border {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (u : Fin r → ℝ) :
    (Matrix.fromBlocks M
      (Matrix.of fun a (j : Fin 2) ↦ if j = 0 then 0 else u a)
      (Matrix.of fun (i : Fin 2) c ↦ if i = 0 then 0 else -u c)
      (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]])).det = M.det := by
  let B₁₂ : Matrix (Fin r) (Fin 2) ℝ := Matrix.of fun a j ↦ if j = 0 then 0 else u a
  let B₂₁ : Matrix (Fin 2) (Fin r) ℝ := Matrix.of fun i c ↦ if i = 0 then 0 else -u c
  let B₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
  let C : Matrix (Fin r) (Fin 2) ℝ := Matrix.of fun a j ↦ if j = 0 then -u a else 0
  have hCB₂₁ : C * B₂₁ = 0 := by
    ext a c; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [C, B₂₁]
  have hCB₂₂ : B₁₂ + C * B₂₂ = 0 := by
    ext a j; fin_cases j <;> simp [Matrix.mul_apply, C, B₁₂, B₂₂]
  have hmul : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) C 0 1 *
      Matrix.fromBlocks M B₁₂ B₂₁ B₂₂ = Matrix.fromBlocks M 0 B₂₁ B₂₂ := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, hCB₂₁, add_zero, hCB₂₂]
  have hB₂₂ : B₂₂.det = 1 := by rw [Matrix.det_fin_two]; simp [B₂₂]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one,
    one_mul, Matrix.det_fromBlocks_zero₁₂, hB₂₂, mul_one] at hdet; exact hdet

private theorem exists_subspace_basis_kirillov_det_ne_zero [FiniteDimensional ℝ L]
    (F : Dual ℝ L) {U V : Submodule ℝ L} (hUV : U ⊔ V = ⊤)
    (hV : V ≤ LinearMap.ker F.kirillovForm) {r : ℕ} (hF : kirillovRank F = r) :
    ∃ w : Fin r → L, (∀ a, w a ∈ U) ∧
      (Matrix.of fun a c : Fin r ↦ F ⁅w a, w c⁆).det ≠ 0 := by
  let K : Submodule ℝ L := LinearMap.ker F.kirillovForm
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl (K.comap U.subtype)
  let W' : Submodule ℝ L := W.map U.subtype
  have hcompl : IsCompl W' K := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxW hxK ↦ ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨u, huW, rfl⟩ := Submodule.mem_map.mp hxW
      exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp (hKW.symm.disjoint.le_bot ⟨huW, hxK⟩))
    · rw [eq_top_iff]; intro x _
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hUV.symm ▸ Submodule.mem_top (x := x))
      obtain ⟨w, hw, ku, hku, hsum⟩ :=
        Submodule.mem_sup.mp (hKW.symm.sup_eq_top.symm ▸ Submodule.mem_top (x := (⟨u, hu⟩ : U)))
      rw [show u = (w : L) + (ku : L) from (congrArg Subtype.val hsum).symm, add_assoc]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) (K.add_mem hku (hV hv))
  have hdimW' : finrank ℝ W' = r := by
    have hsum : finrank ℝ W' + finrank ℝ (LinearMap.ker F.kirillovForm) = finrank ℝ L :=
      Submodule.finrank_add_eq_of_isCompl hcompl
    have hq := kirillovRank_eq_finrank_sub_functionalIndex F
    have hle := LieAlgebra.functionalIndex_le_finrank F
    rw [LieAlgebra.functionalIndex_def] at hq hle; omega
  let bW : Basis (Fin r) ℝ W' := (Module.finBasis ℝ W').reindex (finCongr hdimW')
  refine ⟨fun a ↦ (bW a : L), fun a ↦ ?_,
    det_ne_zero_of_isUnit (isUnit_of_mulVec_eq_zero fun v hv ↦ ?_)⟩
  · dsimp only; obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp (bW a).2; rw [← hu]; exact u.2
  · let x : W' := ∑ c, v c • bW c
    have hx_bW (a : Fin r) : F ⁅(bW a : L), (x : L)⁆ = 0 := by
      simpa [Matrix.mulVec, dotProduct, x, Submodule.coe_sum, Submodule.coe_smul, lie_sum,
        lie_smul, mul_comm] using congrFun hv a
    have hxW' : ∀ y ∈ W', F.kirillovForm (x : L) y = 0 := fun y hy ↦ by
      have hy_eq : y = ∑ a, bW.repr ⟨y, hy⟩ a • (bW a : L) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (bW.sum_repr ⟨y, hy⟩).symm
      rw [hy_eq, map_sum]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [map_smul, Dual.kirillovForm_apply, ← lie_skew, map_neg, hx_bW a, neg_zero, smul_zero]
    have hxK : (x : L) ∈ K := by
      rw [LinearMap.mem_ker]; ext z
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top (x := z))
      have h2 : F.kirillovForm (x : L) y₂ = 0 := by
        rw [Dual.kirillovForm_swap, LinearMap.mem_ker.mp hy₂, LinearMap.zero_apply, neg_zero]
      rw [map_add, hxW' y₁ hy₁, h2, add_zero, LinearMap.zero_apply]
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hcompl.disjoint.le_bot ⟨x.2, hxK⟩))
    exact funext fun c ↦ by
      simpa [x, map_sum, map_smul, Basis.repr_self, Finsupp.single_apply] using
        congrArg (fun u ↦ bW.repr u c) hx0

/-- **Non-existence of MD-algebras with codimension-one nontrivial second derived ideal**
(additive dimension form): no MD-algebra $L$ has $L^2 \neq \bot$ and
$\dim L^2 + 1 = \dim L^1$. -/
theorem not_isMDAlgebra_of_finrank_derivedSeries_two_add_one (hL : IsMDAlgebra L)
    (hG2 : LieAlgebra.derivedSeries ℝ L 2 ≠ ⊥)
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) + 1 =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1)) : False := by
  have := hL.finiteDimensional; have := hL.isSolvable
  have := isLieAbelian_derivedSeries_two_of_isMDAlgebra hL
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG2_pos : 1 ≤ finrank ℝ G2 := lieIdeal_finrank_pos_of_ne_bot hG2
  have hdim' : finrank ℝ G2 + 1 = finrank ℝ G1 := hdim
  have hG1_ne : G1 ≠ ⊥ := fun hbot ↦ by
    have h0 : finrank ℝ G1 = 0 := by
      rw [← finrank_toSubmodule_eq, hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    omega
  have hL_ne : LieAlgebra.derivedSeries ℝ L 0 ≠ ⊥ := fun hbot ↦
    hG1_ne (le_bot_iff.mp ((LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 0).trans hbot.le))
  have hlt1 : finrank ℝ G1 < finrank ℝ L := by
    have h0 : finrank ℝ (LieAlgebra.derivedSeries ℝ L 0) = finrank ℝ L := by
      rw [← finrank_toSubmodule_eq, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.top_toSubmodule, finrank_top]
    exact h0 ▸ finrank_derivedSeries_succ_lt_of_ne_bot hL_ne
  set n : ℕ := finrank ℝ L; set k : ℕ := n - finrank ℝ G1
  have hk1_lt : k + 1 < n := by omega
  have h21 : G2.toSubmodule ≤ G1.toSubmodule := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
  obtain ⟨b₀, hG1₀, hG2₀, _, _⟩ := exists_adapted_basis_two_ideals h21 (rfl : finrank ℝ L = n)
  rw [finrank_toSubmodule_eq] at hG1₀ hG2₀
  rw [show n - finrank ℝ G2 = k + 1 by omega] at hG2₀
  obtain ⟨b, _, _, hbiX, hG1_repr, hG2_repr⟩ :=
    exists_adapted_basis_lie_eq_zero_of_finrank_derivedSeries_two_add_one
      hG2 hdim (by omega : k < n) b₀ hG1₀ hG2₀
  let idxX : Fin n := ⟨k, by omega⟩; let X : L := b idxX
  have hX1 : X ∈ G1 := (hG1_repr X).mpr fun i hi ↦
    basis_repr_self_eq_zero b (by dsimp [idxX]; omega)
  have hX2 : X ∉ G2 := fun hmem ↦ by
    have h0 := (hG2_repr X).mp hmem idxX (by dsimp [idxX]; omega)
    rw [b.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0
  let U : Submodule ℝ L := Submodule.span ℝ (b '' {i : Fin n | i.val < k})
  have hUX (u : L) (hu : u ∈ U) : ⁅u, X⁆ = 0 := by
    refine Submodule.span_induction ?_ (zero_lie X)
      (fun _ _ _ _ ha hc ↦ by rw [add_lie, ha, hc, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_lie, ha, smul_zero]) hu
    rintro _ ⟨i, hi, rfl⟩; exact hbiX i hi
  have hUV_top : U ⊔ G1.toSubmodule = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.val < k
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    · exact Submodule.mem_sup_right (G1.smul_mem _ ((hG1_repr (b i)).mpr fun j hj ↦
        basis_repr_self_eq_zero b (by omega)))
  let F₁ : Dual ℝ L := b.coord idxX
  have hF₁X : F₁ X = 1 := by simp [F₁, X, Basis.coord_apply]
  have hF₁G2 {y : L} (hy : y ∈ G2) : F₁ y = 0 := (hG2_repr y).mp hy idxX (by dsimp [idxX]; omega)
  have hG1_ker : G1.toSubmodule ≤ LinearMap.ker F₁.kirillovForm := by
    intro y hy; rw [LinearMap.mem_ker]; ext z; rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
    obtain ⟨y₂, hy₂, _, hyc, rfl⟩ :=
      Submodule.mem_sup.mp ((derivedSeries_one_eq_sup_span_singleton hdim hX1 hX2).symm ▸ hy)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyc
    obtain ⟨u, hu, g, hg, rfl⟩ := Submodule.mem_sup.mp (hUV_top.symm ▸ Submodule.mem_top (x := z))
    have h1 : F₁ ⁅y₂, u + g⁆ = 0 := by rw [← lie_skew, map_neg, hF₁G2 (G2.lie_mem hy₂), neg_zero]
    have h2 : F₁ ⁅c • X, u⁆ = 0 := by
      rw [smul_lie, ← lie_skew, hUX u hu, neg_zero, smul_zero, map_zero]
    have h3 : F₁ ⁅c • X, g⁆ = 0 := by
      rw [smul_lie, map_smul, hF₁G2 (LieSubmodule.lie_mem_lie hX1 hg), smul_zero]
    rw [add_lie, map_add, h1, zero_add, lie_add, map_add, h2, h3, add_zero]
  set r : ℕ := maxKirillovRank L
  have hF₁_rank : kirillovRank F₁ = r :=
    kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hL hX1 (by rw [hF₁X]; exact one_ne_zero)
  obtain ⟨w, hwU, hMdet⟩ := exists_subspace_basis_kirillov_det_ne_zero F₁ hUV_top hG1_ker hF₁_rank
  let Z₀ : L := b ⟨k + 1, hk1_lt⟩
  have hZ₀G2 : Z₀ ∈ G2 := (hG2_repr Z₀).mpr fun i hi ↦ basis_repr_self_eq_zero b (by dsimp; omega)
  have hXZ₀_ne : ⁅X, Z₀⁆ ≠ 0 := fun h0 ↦ b.ne_zero ⟨k + 1, hk1_lt⟩ <|
    congrArg Subtype.val ((bijective_adRestrict_derivedSeries_two hdim hX1 hX2).1
      (by rw [map_zero]; exact Subtype.ext h0 : adRestrictIdeal G2 X ⟨Z₀, hZ₀G2⟩ = _))
  have hex_j : ∃ j : Fin n, b.repr ⁅X, Z₀⁆ j ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hXZ₀_ne ((b.sum_repr _).symm.trans (Finset.sum_eq_zero fun j _ ↦ by simp [hnot j]))
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hj₀_ge : k + 1 ≤ j₀.val := by
    by_contra hlt; exact hj₀ ((hG2_repr ⁅X, Z₀⁆).mp (G2.lie_mem hZ₀G2) j₀ (by omega))
  let φ : Dual ℝ L := (b.repr ⁅X, Z₀⁆ j₀)⁻¹ • b.coord j₀
  have hφXZ₀ : φ ⁅X, Z₀⁆ = 1 := by
    rw [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hj₀]
  have hφX : φ X = 0 := by
    rw [LinearMap.smul_apply, Basis.coord_apply,
      basis_repr_self_eq_zero b (by dsimp [idxX]; omega), smul_zero]
  let F₂ : Dual ℝ L := F₁ + φ
  have hF₂_rank : kirillovRank F₂ = r :=
    kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hL hX1 (by simp [F₂, hF₁X, hφX])
  let v : Fin r ⊕ Fin 2 → L := Sum.elim w ![X, Z₀]
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a c ↦ F₁ ⁅w a, w c⁆
  let uVec : Fin r → ℝ := fun a ↦ F₂ ⁅w a, Z₀⁆
  have hKmat_eq : (Matrix.of fun p q ↦ F₂ ⁅v p, v q⁆) = Matrix.fromBlocks M
      (Matrix.of fun a (j : Fin 2) ↦ if j = 0 then 0 else uVec a)
      (Matrix.of fun (i : Fin 2) c ↦ if i = 0 then 0 else -uVec c)
      (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]) := by
    ext p q; rcases p with a | i <;> rcases q with c | j
    · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (lie_mem_span_of_lie_eq_zero hdim hX1 hX2 (hUX _ (hwU a)) (hUX _ (hwU c)))
      simp [M, v, F₂, ← ht, hφX]
    · fin_cases j <;> simp [v, uVec, hUX _ (hwU a)]
    · fin_cases i
      · change F₂ ⁅X, w c⁆ = 0; rw [← lie_skew, hUX _ (hwU c), neg_zero, map_zero]
      · change F₂ ⁅Z₀, w c⁆ = -uVec c; rw [← lie_skew, map_neg]
    · fin_cases i <;> fin_cases j
      · change F₂ ⁅X, X⁆ = 0; simp
      · change F₂ ⁅X, Z₀⁆ = 1; simp [F₂, hF₁G2 (G2.lie_mem hZ₀G2), hφXZ₀]
      · change F₂ ⁅Z₀, X⁆ = -1
        rw [← lie_skew, map_neg]; simp [F₂, hF₁G2 (G2.lie_mem hZ₀G2), hφXZ₀]
      · change F₂ ⁅Z₀, Z₀⁆ = 0; simp
  have hcard := card_le_kirillovRank_of_det_ne_zero F₂ v
    (by rw [hKmat_eq, det_fromBlocks_skew_border]; exact hMdet)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hF₂_rank] at hcard; omega

/-- **Non-existence of MD-algebras with codimension-one nontrivial second derived ideal**: there
is no MD-algebra $L$ whose second derived ideal $L^2$ is nonzero and satisfies
$\dim L^2 = \dim L^1 - 1$. -/
theorem not_isMDAlgebra_of_finrank_derivedSeries_two_eq_pred (hL : IsMDAlgebra L)
    (hG2 : LieAlgebra.derivedSeries ℝ L 2 ≠ ⊥)
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) =
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) - 1) : False := by
  have := hL.finiteDimensional; have hG2_pos := lieIdeal_finrank_pos_of_ne_bot hG2
  have h21 : finrank ℝ (LieAlgebra.derivedSeries ℝ L 2) ≤
      finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) :=
    Submodule.finrank_mono (LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1)
  exact not_isMDAlgebra_of_finrank_derivedSeries_two_add_one hL hG2 (by omega)

end CodimOneDerivedTwo

/-! ### Part 3: Codimension-One Derived Ideal Rank Bound and Adjoint Quotient Invertibility -/

section CodimOneDerivedOne

private theorem kirillovRank_le_two_of_codim_one_vanish_derivedSeries_two {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {X₁ : L}
    (hspan : (ℝ ∙ X₁) ⊔ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤)
    {F : Dual ℝ L} (hF : ∀ z ∈ LieAlgebra.derivedSeries ℝ L 2, F z = 0) :
    kirillovRank F ≤ 2 := by
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let ψ : G1 →ₗ[ℝ] ℝ :=
    { toFun y := F ⁅X₁, (y : L)⁆
      map_add' x y := by simp [lie_add]
      map_smul' c x := by simp [lie_smul] }
  have hK_le : (LinearMap.ker ψ).map G1.toSubmodule.subtype ≤ LinearMap.ker F.kirillovForm := by
    intro y hy; obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
    rw [LinearMap.mem_ker]; ext z; rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
    obtain ⟨_, hXc, g, hg, rfl⟩ := Submodule.mem_sup.mp (hspan.symm ▸ Submodule.mem_top (x := z))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXc
    have hy'0 : F ⁅X₁, (y' : L)⁆ = 0 := LinearMap.mem_ker.mp hy'
    have h1 : F ⁅(y' : L), c • X₁⁆ = 0 := by
      rw [lie_smul, ← lie_skew (y' : L) X₁, smul_neg, map_neg, map_smul, hy'0, smul_zero,
        neg_zero]
    have h2 : F ⁅(y' : L), g⁆ = 0 := hF _ (LieSubmodule.lie_mem_lie y'.2 hg)
    simp only [Submodule.coe_subtype, lie_add, map_add, h1, h2, add_zero]
  have hfinK : finrank ℝ (LinearMap.ker ψ) ≤ finrank ℝ (LinearMap.ker F.kirillovForm) :=
    (Submodule.finrank_map_subtype_eq G1.toSubmodule (LinearMap.ker ψ)).symm.trans_le
      (Submodule.finrank_mono hK_le)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrg : finrank ℝ (LinearMap.range ψ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ)
  have htop : finrank ℝ L ≤ 1 + finrank ℝ G1 := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ X₁) G1.toSubmodule
    rw [hspan, finrank_top, finrank_toSubmodule_eq] at h1
    have := finrank_span_singleton_le_one X₁; omega
  have hkr := kirillovRank_eq_finrank_sub_functionalIndex F
  rw [LieAlgebra.functionalIndex_def] at hkr; omega

private theorem exists_sup_span_singleton_eq_top_of_finrank_pred {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {S : Submodule ℝ L}
    (hS : finrank ℝ S + 1 = finrank ℝ L) :
    ∃ X₁ : L, (ℝ ∙ X₁) ⊔ S = ⊤ := by
  have hex : ∃ X₁ : L, X₁ ∉ S := by
    by_contra hnot; push Not at hnot
    have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ hnot x
    rw [htop, finrank_top] at hS; omega
  obtain ⟨X₁, hX₁⟩ := hex
  refine ⟨X₁, ?_⟩; rw [sup_comm]
  exact Submodule.eq_top_of_finrank_eq (by rw [Submodule.finrank_sup_span_singleton hX₁, hS])

private theorem exists_dual_vanish_and_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {x : V} (hx : x ∉ S) :
    ∃ F : Dual ℝ V, (∀ y ∈ S, F y = 0) ∧ F x ≠ 0 := by
  have hq : S.mkQ x ≠ 0 := fun h0 ↦ hx ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let b := Module.finBasis ℝ (V ⧸ S)
  have hex : ∃ i, b.repr (S.mkQ x) i ≠ 0 := by
    by_contra h; push Not at h
    exact hq <| (b.sum_repr _).symm.trans <|
      Finset.sum_eq_zero fun i _ ↦ by simp only [h i, zero_smul]
  obtain ⟨i, hi⟩ := hex
  refine ⟨(b.coord i).comp S.mkQ, fun y hy ↦ ?_, by simpa [Basis.coord_apply] using hi⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hy,
    map_zero]

/-- **Maximum Kirillov rank for codimension-one derived ideals**: if $L$ is an MD-algebra with
$\dim L \ge 2$ and $\dim L^1 = \dim L - 1$, then `maxKirillovRank L = 2`. -/
theorem maxKirillovRank_eq_two_of_finrank_derivedSeries_one_eq_pred {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (hL : IsMDAlgebra L) (hdim : 2 ≤ finrank ℝ L)
    (hG1 : finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = finrank ℝ L - 1) :
    maxKirillovRank L = 2 := by
  have := hL.finiteDimensional; have := hL.isSolvable
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG1_dim : finrank ℝ G1 = finrank ℝ L - 1 := hG1
  have hG1_ne : G1 ≠ ⊥ := fun hbot ↦ by
    have h0 : finrank ℝ G1 = 0 := by
      rw [← finrank_toSubmodule_eq, hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    omega
  have hG2_lt : G2 < G1 := derivedSeries_succ_lt_of_ne_bot hG1_ne
  have hex2 : ∃ X₂ ∈ G1, X₂ ∉ G2 := by
    by_contra hnot; push Not at hnot; exact hG2_lt.ne (le_antisymm hG2_lt.le hnot)
  obtain ⟨X₂, hX₂1, hX₂2⟩ := hex2
  obtain ⟨F₀, hF₀_G2, hF₀X₂⟩ := exists_dual_vanish_and_ne_zero G2.toSubmodule hX₂2
  obtain ⟨X₁, hspan⟩ := exists_sup_span_singleton_eq_top_of_finrank_pred (S := G1.toSubmodule)
    (by rw [finrank_toSubmodule_eq]; omega)
  have hle2 := kirillovRank_le_two_of_codim_one_vanish_derivedSeries_two hspan hF₀_G2
  have hpos := kirillovRank_pos_iff_exists_mem_derivedSeries_one.mpr ⟨X₂, hX₂1, hF₀X₂⟩
  have hmax := kirillovRank_eq_maxKirillovRank_of_apply_ne_zero hL hX₂1 hF₀X₂
  obtain ⟨m, hm⟩ := even_kirillovRank F₀; omega

/-- **Kirillov rank dichotomy for codimension-one derived ideals**: if $L$ is an MD-algebra with
$\dim L \ge 2$ and $\dim L^1 = \dim L - 1$, then every functional $F \in L^*$ has Kirillov rank
either $0$ or $2$. -/
theorem kirillovRank_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] (hL : IsMDAlgebra L) (hdim : 2 ≤ finrank ℝ L)
    (hG1 : finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = finrank ℝ L - 1) (F : Dual ℝ L) :
    kirillovRank F = 0 ∨ kirillovRank F = 2 := by
  have hmax := maxKirillovRank_eq_two_of_finrank_derivedSeries_one_eq_pred hL hdim hG1
  have h := ((isMDAlgebra_iff_forall_kirillovRank_eq_zero_or_eq_maxKirillovRank L).mp hL).2.2 F
  rwa [hmax] at h

section LieGroupRankDichotomy
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Coadjoint orbit dimension dichotomy for codimension-one derived ideals**: if $G$ is a smooth
finite-dimensional MD-group whose tangent Lie algebra satisfies $\dim \mathrm{Lie}(G) \ge 2$ and
$\dim [\mathrm{Lie}(G), \mathrm{Lie}(G)] = \dim \mathrm{Lie}(G) - 1$, then every coadjoint orbit
$\Omega_F$ has dimension $0$ or $2$. -/
theorem coadjointOrbitDim_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (hG : IsMDGroup I G) (hdim : 2 ≤ finrank ℝ (GroupLieAlgebra I G))
    (hG1 : finrank ℝ (LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I G) 1) =
      finrank ℝ (GroupLieAlgebra I G) - 1)
    (F : Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitDim I G F = 0 ∨ coadjointOrbitDim I G F = 2 := by
  rw [coadjointOrbitDim_eq_kirillovRank]
  exact kirillovRank_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred hG.isMDAlgebra hdim hG1 F

end LieGroupRankDichotomy

/-- The second derived ideal $L^2$ viewed as a subspace of the first derived ideal $L^1$. -/
def derivedTwoSubmodule (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    Submodule ℝ (LieAlgebra.derivedSeries ℝ L 1) :=
  (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype

/-- Definitional unfolding of `derivedTwoSubmodule`. -/
theorem derivedTwoSubmodule_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    derivedTwoSubmodule L = (LieAlgebra.derivedSeries ℝ L 2).toSubmodule.comap
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.subtype := by rfl

/-- Membership characterization for `derivedTwoSubmodule`. -/
@[simp] theorem mem_derivedTwoSubmodule_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x : LieAlgebra.derivedSeries ℝ L 1) :
    x ∈ derivedTwoSubmodule L ↔ (x : L) ∈ LieAlgebra.derivedSeries ℝ L 2 := by exact Iff.rfl

/-- The linear endomorphism on the quotient $L^1 / L^2$ induced by $\mathrm{ad}_X|_{L^1}$. -/
def adQuotientDerivedSeries {L : Type*} [LieRing L] [LieAlgebra ℝ L] (X : L) :
    (LieAlgebra.derivedSeries ℝ L 1 ⧸ derivedTwoSubmodule L) →ₗ[ℝ]
      (LieAlgebra.derivedSeries ℝ L 1 ⧸ derivedTwoSubmodule L) :=
  Submodule.mapQ (derivedTwoSubmodule L) (derivedTwoSubmodule L)
    (adRestrictIdeal (LieAlgebra.derivedSeries ℝ L 1) X)
    (fun _ hx ↦ (mem_derivedTwoSubmodule_iff _).mpr <| by
      rw [adRestrictIdeal_apply]
      exact (LieAlgebra.derivedSeries ℝ L 2).lie_mem ((mem_derivedTwoSubmodule_iff _).mp hx))

/-- Definitional unfolding of `adQuotientDerivedSeries`. -/
theorem adQuotientDerivedSeries_def {L : Type*} [LieRing L] [LieAlgebra ℝ L] (X : L) :
    adQuotientDerivedSeries X =
      Submodule.mapQ (derivedTwoSubmodule L) (derivedTwoSubmodule L)
        (adRestrictIdeal (LieAlgebra.derivedSeries ℝ L 1) X)
        (fun _ hx ↦ (mem_derivedTwoSubmodule_iff _).mpr <| by
          rw [adRestrictIdeal_apply]
          exact (LieAlgebra.derivedSeries ℝ L 2).lie_mem
            ((mem_derivedTwoSubmodule_iff _).mp hx)) := by rfl

/-- Action of `adQuotientDerivedSeries X` on cosets in $L^1 / L^2$. -/
@[simp] theorem adQuotientDerivedSeries_mk {L : Type*} [LieRing L] [LieAlgebra ℝ L] (X : L)
    (x : LieAlgebra.derivedSeries ℝ L 1) :
    adQuotientDerivedSeries X (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (adRestrictIdeal (LieAlgebra.derivedSeries ℝ L 1) X x) := by rfl

/-- **Coordinate-free adjoint invertibility on $L^1 / L^2$**: if $L = \mathbb{R} X_1 + L^1$ is
finite-dimensional, then the endomorphism on $L^1 / L^2$ induced by $\mathrm{ad}_{X_1}$ is
bijective. -/
theorem bijective_ad_quotient_derivedSeries {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {X₁ : L}
    (hspan : (ℝ ∙ X₁) ⊔ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤) :
    Function.Bijective (adQuotientDerivedSeries X₁) := by
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let π : G1 →ₗ[ℝ] (G1 ⧸ derivedTwoSubmodule L) := (derivedTwoSubmodule L).mkQ
  have hsurj : Function.Surjective (adQuotientDerivedSeries X₁) := by
    let M : Submodule ℝ L :=
      ((LinearMap.range (adQuotientDerivedSeries X₁)).comap π).map G1.toSubmodule.subtype
    have hG1_le : G1.toSubmodule ≤ M := by
      change (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ M
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      obtain ⟨_, huX, g₁, hg₁, rfl⟩ :=
        Submodule.mem_sup.mp (hspan.symm ▸ Submodule.mem_top (x := u))
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp huX
      obtain ⟨_, hvX, g₂, hg₂, rfl⟩ :=
        Submodule.mem_sup.mp (hspan.symm ▸ Submodule.mem_top (x := v))
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hvX
      let w : G1 := a • ⟨g₂, hg₂⟩ - b • ⟨g₁, hg₁⟩
      let uv : G1 := ⟨⁅a • X₁ + g₁, b • X₁ + g₂⁆, LieSubmodule.lie_mem_lie trivial trivial⟩
      have hdiff : uv - adRestrictIdeal G1 X₁ w ∈ derivedTwoSubmodule L := by
        rw [mem_derivedTwoSubmodule_iff]
        have heq : ((uv - adRestrictIdeal G1 X₁ w : G1) : L) = ⁅g₁, g₂⁆ := by
          change ⁅a • X₁ + g₁, b • X₁ + g₂⁆ - ⁅X₁, a • g₂ - b • g₁⁆ = ⁅g₁, g₂⁆
          have h1 : ⁅g₁, b • X₁⁆ = -(b • ⁅X₁, g₁⁆) := by rw [lie_smul, ← lie_skew g₁ X₁, smul_neg]
          rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_self, smul_zero,
            smul_zero, zero_add, h1, lie_sub, lie_smul, lie_smul]; abel
        rw [heq]; exact LieSubmodule.lie_mem_lie hg₁ hg₂
      have hmk : π uv = adQuotientDerivedSeries X₁ (π w) := sub_eq_zero.mp <| by
        rw [show adQuotientDerivedSeries X₁ (π w) = π (adRestrictIdeal G1 X₁ w) from rfl,
          ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hdiff
      exact Submodule.mem_map.mpr ⟨uv, ⟨π w, hmk.symm⟩, rfl⟩
    intro q; induction q using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨y', hy', hy'eq⟩ := Submodule.mem_map.mp (hG1_le y.2)
      exact (Subtype.ext hy'eq : y' = y) ▸ hy'
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- **Invertibility of the adjoint action matrix on $L^1 / L^2$**: given an ordered basis
$b : \mathrm{Fin}\, n \to L$ adapted to $L^1 = \mathrm{span}\{b_i \mid 1 \le i\}$ and
$L^2 = \mathrm{span}\{b_i \mid k \le i\}$ with $1 < k \le n$, the $(k - 1) \times (k - 1)$
structure-constant matrix $A_{l, j} = b^*_{l+1}([b_0, b_{j+1}])$ is invertible. -/
theorem isUnit_ad_quotient_matrix {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) (b : Basis (Fin n) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule =
      Submodule.span ℝ (b '' {i : Fin n | 1 ≤ i.val}))
    (hG2 : (LieAlgebra.derivedSeries ℝ L 2).toSubmodule =
      Submodule.span ℝ (b '' {i : Fin n | k ≤ i.val})) :
    IsUnit (Matrix.of fun l j : Fin (k - 1) ↦
      b.repr ⁅b ⟨0, by omega⟩, b ⟨j.val + 1, by omega⟩⁆ ⟨l.val + 1, by omega⟩) := by
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG1_repr (x : L) : x ∈ G1 ↔ b.repr x ⟨0, by omega⟩ = 0 := by
    change x ∈ G1.toSubmodule ↔ _; rw [hG1, mem_span_basis_image_iff]
    refine ⟨fun h ↦ h ⟨0, by omega⟩ (by simp), fun h i hi ↦ ?_⟩
    exact (Fin.ext (by simp only [Set.mem_ofPred_eq, not_le] at hi; dsimp; omega) :
      i = ⟨0, by omega⟩) ▸ h
  have hG2_repr (x : L) : x ∈ G2 ↔ ∀ i : Fin n, i.val < k → b.repr x i = 0 := by
    change x ∈ G2.toSubmodule ↔ _; rw [hG2, mem_span_basis_image_iff]
    exact ⟨fun h i hi ↦ h i (by simpa using hi), fun h i hi ↦ h i (by simpa using hi)⟩
  have hspan : (ℝ ∙ b ⟨0, by omega⟩) ⊔ G1.toSubmodule = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · exact Submodule.mem_sup_right (G1.smul_mem _ ((hG1_repr (b i)).mpr
        (basis_repr_self_eq_zero b (by dsimp; omega))))
  let idx (l : Fin (k - 1)) : Fin n := ⟨l.val + 1, by omega⟩
  refine isUnit_of_mulVec_eq_zero fun v hv ↦ ?_
  have hxG1 : (∑ j : Fin (k - 1), v j • b (idx j)) ∈ G1 :=
    Submodule.sum_mem G1.toSubmodule fun j _ ↦
      G1.smul_mem _ ((hG1_repr _).mpr (basis_repr_self_eq_zero b (by dsimp [idx]; omega)))
  let x : G1 := ⟨∑ j : Fin (k - 1), v j • b (idx j), hxG1⟩
  have hbrG2 : (adRestrictIdeal G1 (b ⟨0, by omega⟩) x : L) ∈ G2 := (hG2_repr _).mpr fun i hi ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact (hG1_repr _).mp (adRestrictIdeal G1 (b ⟨0, by omega⟩) x).2
    · let l : Fin (k - 1) := ⟨i.val - 1, by omega⟩
      rw [show i = idx l from Fin.ext (by dsimp [idx, l]; omega)]
      change (b.coord (idx l)) ⁅b ⟨0, by omega⟩, ∑ j : Fin (k - 1), v j • b (idx j)⁆ = 0
      simpa [Matrix.mulVec, dotProduct, lie_sum, lie_smul, map_sum, Basis.coord_apply,
        mul_comm] using congrFun hv l
  have hq0 : adQuotientDerivedSeries (b ⟨0, by omega⟩) (Submodule.Quotient.mk x) =
      adQuotientDerivedSeries (b ⟨0, by omega⟩) 0 := by
    rw [map_zero, adQuotientDerivedSeries_mk, Submodule.Quotient.mk_eq_zero]
    exact (mem_derivedTwoSubmodule_iff _).mpr hbrG2
  have hxG2 : (x : L) ∈ G2 := (mem_derivedTwoSubmodule_iff x).mp <|
    (Submodule.Quotient.mk_eq_zero _).mp ((bijective_ad_quotient_derivedSeries hspan).1 hq0)
  ext l
  have h0 : (b.coord (idx l)) (∑ j : Fin (k - 1), v j • b (idx j)) = 0 :=
    (hG2_repr (x : L)).mp hxG2 (idx l) (by dsimp [idx]; omega)
  rw [map_sum, Finset.sum_eq_single l] at h0
  · simpa [Basis.coord_apply] using h0
  · intro j _ hjl
    rw [map_smul, Basis.coord_apply, basis_repr_self_eq_zero b (by
      dsimp [idx]; intro heq; exact hjl (Fin.ext (by omega))), smul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Determinant nonvanishing form of `isUnit_ad_quotient_matrix`. -/
theorem det_ad_quotient_matrix_ne_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) (b : Basis (Fin n) ℝ L)
    (hG1 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule =
      Submodule.span ℝ (b '' {i : Fin n | 1 ≤ i.val}))
    (hG2 : (LieAlgebra.derivedSeries ℝ L 2).toSubmodule =
      Submodule.span ℝ (b '' {i : Fin n | k ≤ i.val})) :
    (Matrix.of fun l j : Fin (k - 1) ↦
      b.repr ⁅b ⟨0, by omega⟩, b ⟨j.val + 1, by omega⟩⁆ ⟨l.val + 1, by omega⟩).det ≠ 0 :=
  det_ne_zero_of_isUnit (isUnit_ad_quotient_matrix hk hkn b hG1 hG2)

end CodimOneDerivedOne

/-! ### Part 4: Commutativity Characterization for Codimension-One Derived Ideals -/

section CodimOneMDnCharacterization

private theorem polarized_pfaffian_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h2 : ∀ H : Dual ℝ L, kirillovRank H ≤ 2)
    {F : Dual ℝ L} {u₀ u₁ u₂ u₃ : L}
    (h23 : F ⁅u₂, u₃⁆ = 0) (h13 : F ⁅u₁, u₃⁆ = 0) (h12 : F ⁅u₁, u₂⁆ = 0) (G : Dual ℝ L) :
    F ⁅u₀, u₁⁆ * G ⁅u₂, u₃⁆ - F ⁅u₀, u₂⁆ * G ⁅u₁, u₃⁆ + F ⁅u₀, u₃⁆ * G ⁅u₁, u₂⁆ = 0 := by
  have hFG := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two (h2 (F + G)) u₀ u₁ u₂ u₃
  have hG := kirillov_pfaffian_eq_zero_of_kirillovRank_le_two (h2 G) u₀ u₁ u₂ u₃
  simp only [LinearMap.add_apply, h23, h13, h12, zero_add] at hFG; linarith

/-- **Commutativity criterion for $\mathrm{MD}n$-algebras with codimension-one derived ideal**: a
solvable $n$-dimensional real Lie algebra ($n \ge 5$) with $\dim L^1 = n - 1$ is an
$\mathrm{MD}n$-algebra if and only if its first derived ideal $L^1 = [L, L]$ is abelian. -/
theorem isMDnAlgebra_iff_isLieAbelian_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSolvable L] {n : ℕ} (hn : 5 ≤ n)
    (hdim : finrank ℝ L = n) (hG1 : finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = n - 1) :
    IsMDnAlgebra n L ↔ IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) := by
  let G1 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 1
  let G2 : LieIdeal ℝ L := LieAlgebra.derivedSeries ℝ L 2
  have hG1_dim : finrank ℝ G1 = n - 1 := hG1
  refine ⟨fun hMDn ↦ ?_, fun hab ↦ ?_⟩
  · have hMD : IsMDAlgebra L := hMDn.isMDAlgebra
    have := isLieAbelian_derivedSeries_two_of_isMDAlgebra hMD
    by_contra hnotab
    have hG2_ne : G2 ≠ ⊥ := fun hbot ↦
      hnotab ((LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ L) 1).mpr hbot)
    have hG1_ne : G1 ≠ ⊥ := fun hbot ↦
      hG2_ne (le_bot_iff.mp ((LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1).trans hbot.le))
    have h2 : ∀ H : Dual ℝ L, kirillovRank H ≤ 2 := fun H ↦ by
      rcases kirillovRank_eq_zero_or_two_of_finrank_derivedSeries_one_eq_pred hMD
          (by omega) (by omega) H with h0 | h2 <;> omega
    have hd2_pos : 1 ≤ finrank ℝ G2 := lieIdeal_finrank_pos_of_ne_bot hG2_ne
    have hd2_lt : finrank ℝ G2 < finrank ℝ G1 := finrank_derivedSeries_succ_lt_of_ne_bot hG1_ne
    set k : ℕ := n - finrank ℝ G2
    have h21 : G2.toSubmodule ≤ G1.toSubmodule := LieAlgebra.derivedSeriesOfIdeal_succ_le ⊤ 1
    obtain ⟨b, hG1_repr, hG2_repr, hG1_span, hG2_span⟩ := exists_adapted_basis_two_ideals h21 hdim
    rw [finrank_toSubmodule_eq] at hG1_repr hG2_repr hG1_span hG2_span
    rw [show n - finrank ℝ G1 = 1 by omega] at hG1_repr hG1_span
    by_cases hk2 : k = 2
    · exact not_isMDAlgebra_of_finrank_derivedSeries_two_eq_pred hMD hG2_ne
        (show finrank ℝ G2 = finrank ℝ G1 - 1 by omega)
    · have hk3 : 3 ≤ k := by omega
      let idx (p : Fin (k - 1)) : Fin n := ⟨p.val + 1, by omega⟩
      let A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
        Matrix.of fun l j ↦ b.repr ⁅b ⟨0, by omega⟩, b (idx j)⁆ (idx l)
      have hA_inj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        (isUnit_ad_quotient_matrix (by omega) (by omega) b hG1_span hG2_span)
      have hb_G1 {i : Fin n} (hi : 1 ≤ i.val) : b i ∈ G1 :=
        (hG1_repr (b i)).mpr fun j hj ↦ basis_repr_self_eq_zero b (by omega)
      have hb_G2 {i : Fin n} (hi : k ≤ i.val) : b i ∈ G2 :=
        (hG2_repr (b i)).mpr fun j hj ↦ basis_repr_self_eq_zero b (by omega)
      have hFs_G2 (s : Fin (k - 1)) {z : L} (hz : z ∈ G2) : b.coord (idx s) z = 0 :=
        (hG2_repr z).mp hz (idx s) (by dsimp [idx]; omega)
      have hFs_br (s : Fin (k - 1)) {u v : L} (hu : u ∈ G1) (hv : v ∈ G1) :
          b.coord (idx s) ⁅u, v⁆ = 0 := hFs_G2 s (LieSubmodule.lie_mem_lie hu hv)
      have hmix (p : Fin (k - 1)) {i : Fin n} (hi : k ≤ i.val) : ⁅b (idx p), b i⁆ = 0 := by
        obtain ⟨q, hpq⟩ : ∃ q : Fin (k - 1), p ≠ q := by
          by_cases hp0 : p.val = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        apply b.ext_elem_iff.mpr; intro l; rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
        let G : Dual ℝ L := b.coord l
        let v : Fin (k - 1) → ℝ :=
          G ⁅b (idx q), b i⁆ • Pi.single p 1 - G ⁅b (idx p), b i⁆ • Pi.single q 1
        have hAv : A *ᵥ v = 0 := by
          ext s
          have hpol := polarized_pfaffian_eq_zero h2 (F := b.coord (idx s))
            (u₀ := b ⟨0, by omega⟩) (u₁ := b (idx p)) (u₂ := b (idx q)) (u₃ := b i)
            (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by omega)))
            (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by omega)))
            (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by dsimp [idx]; omega))) G
          rw [hFs_G2 s (G2.lie_mem (hb_G2 hi)), zero_mul, add_zero] at hpol
          simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single,
            Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          simpa [A, Basis.coord_apply, mul_comm] using hpol
        simpa [v, hpq.symm, G, Basis.coord_apply, Pi.single_apply] using
          congrFun (hA_inj (hAv.trans (Matrix.mulVec_zero A).symm)) q
      have hbr_ge_k {i j : Fin n} (hi : 1 ≤ i.val) (hj : 1 ≤ j.val)
          (h : k ≤ i.val ∨ k ≤ j.val) : ⁅b i, b j⁆ = 0 := by
        by_cases hik : k ≤ i.val
        · by_cases hjk : k ≤ j.val
          · exact LieIdeal.lie_eq_zero_of_mem (hb_G2 hik) (hb_G2 hjk)
          · rw [← lie_skew, show b j = b (idx ⟨j.val - 1, by omega⟩) from
                congrArg b (Fin.ext (by dsimp [idx]; omega)),
              hmix ⟨j.val - 1, by omega⟩ hik, neg_zero]
        · rw [show b i = b (idx ⟨i.val - 1, by omega⟩) from
              congrArg b (Fin.ext (by dsimp [idx]; omega)),
            hmix ⟨i.val - 1, by omega⟩ (h.resolve_left hik)]
      have hspan_br {S : Submodule ℝ L}
          (h : ∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val → ⁅b i, b j⁆ ∈ S)
          {u v : L} (hu : u ∈ G1) (hv : v ∈ G1) : ⁅u, v⁆ ∈ S := by
        rw [← b.sum_repr u, ← b.sum_repr v, sum_lie]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_; rw [smul_lie, lie_smul]
        by_cases hi0 : i.val = 0
        · rw [(hG1_repr u).mp hu i (by omega), zero_smul]; exact S.zero_mem
        · by_cases hj0 : j.val = 0
          · rw [(hG1_repr v).mp hv j (by omega), zero_smul, smul_zero]; exact S.zero_mem
          · exact S.smul_mem _ (S.smul_mem _ (h i j (by omega) (by omega)))
      by_cases hk3eq : k = 3
      · let X₂ : L := b ⟨1, by omega⟩; let X₃ : L := b ⟨2, by omega⟩
        have hG2_le : G2.toSubmodule ≤ ℝ ∙ ⁅X₂, X₃⁆ := by
          change (LieAlgebra.derivedSeriesOfIdeal ℝ L 2 ⊤).toSubmodule ≤ _
          rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
            Submodule.span_le]
          rintro _ ⟨u, hu, v, hv, rfl⟩
          refine hspan_br (fun i j hi hj ↦ ?_) hu hv
          by_cases hge : k ≤ i.val ∨ k ≤ j.val
          · rw [hbr_ge_k hi hj hge]; exact Submodule.zero_mem _
          · rcases (show (i.val = 1 ∨ i.val = 2) ∧ (j.val = 1 ∨ j.val = 2) by omega) with
              ⟨hi1 | hi2, hj1 | hj2⟩
            · rw [show i = j from Fin.ext (by omega), lie_self]; exact Submodule.zero_mem _
            · rw [show ⁅b i, b j⁆ = ⁅X₂, X₃⁆ by
                rw [show b i = X₂ from congrArg b (Fin.ext hi1),
                  show b j = X₃ from congrArg b (Fin.ext hj2)]]
              exact Submodule.mem_span_singleton_self _
            · rw [show ⁅b i, b j⁆ = -⁅X₂, X₃⁆ by
                rw [show b i = X₃ from congrArg b (Fin.ext hi2),
                  show b j = X₂ from congrArg b (Fin.ext hj1), ← lie_skew]]
              exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
            · rw [show i = j from Fin.ext (by omega), lie_self]; exact Submodule.zero_mem _
        have hle1 : finrank ℝ G2 ≤ 1 :=
          (Submodule.finrank_mono hG2_le).trans (finrank_span_singleton_le_one ⁅X₂, X₃⁆)
        omega
      · have hk4 : 4 ≤ k := by omega
        have hmid (p q : Fin (k - 1)) : ⁅b (idx p), b (idx q)⁆ = 0 := by
          by_cases hpq : p = q
          · subst hpq; exact lie_self _
          · have hlt : ({p, q} : Finset (Fin (k - 1))).card <
                (Finset.univ : Finset (Fin (k - 1))).card := by
              rw [Finset.card_univ, Fintype.card_fin]
              exact Finset.card_le_two.trans_lt (by omega)
            obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            have hrp : r ≠ p := hr.1; have hrq : r ≠ q := hr.2
            apply b.ext_elem_iff.mpr; intro l; rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
            let G : Dual ℝ L := b.coord l
            let w : Fin (k - 1) → ℝ := G ⁅b (idx q), b (idx r)⁆ • Pi.single p 1 -
              G ⁅b (idx p), b (idx r)⁆ • Pi.single q 1 + G ⁅b (idx p), b (idx q)⁆ • Pi.single r 1
            have hAw : A *ᵥ w = 0 := by
              ext s
              have hpol := polarized_pfaffian_eq_zero h2 (F := b.coord (idx s))
                (u₀ := b ⟨0, by omega⟩) (u₁ := b (idx p)) (u₂ := b (idx q)) (u₃ := b (idx r))
                (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by dsimp [idx]; omega)))
                (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by dsimp [idx]; omega)))
                (hFs_br s (hb_G1 (by dsimp [idx]; omega)) (hb_G1 (by dsimp [idx]; omega))) G
              simp only [w, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
                Matrix.mulVec_single, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
                smul_eq_mul]
              simpa [A, Basis.coord_apply, mul_comm] using hpol
            simpa [w, hrp, hrq, G, Basis.coord_apply, Pi.single_apply] using
              congrFun (hA_inj (hAw.trans (Matrix.mulVec_zero A).symm)) r
        apply hnotab; refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
        refine (Submodule.mem_bot ℝ).mp (hspan_br (fun i j hi hj ↦ ?_) hu hv)
        rw [Submodule.mem_bot]
        by_cases hge : k ≤ i.val ∨ k ≤ j.val
        · exact hbr_ge_k hi hj hge
        · rw [show b i = b (idx ⟨i.val - 1, by omega⟩) from
              congrArg b (Fin.ext (by dsimp [idx]; omega)),
            show b j = b (idx ⟨j.val - 1, by omega⟩) from
              congrArg b (Fin.ext (by dsimp [idx]; omega))]
          exact hmid ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  · have hG2_bot : G2 = ⊥ :=
      (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal ℝ L) 1).mp hab
    obtain ⟨X₁, hspan⟩ := exists_sup_span_singleton_eq_top_of_finrank_pred
      (S := G1.toSubmodule) (by rw [finrank_toSubmodule_eq]; omega)
    refine (isMDnAlgebra_def n L).mpr ⟨by omega, hdim, (isMDAlgebra_def L).mpr
      ⟨inferInstance, inferInstance, 2, ⟨1, rfl⟩, by omega, fun F ↦ ?_⟩⟩
    have hF_G2 : ∀ z ∈ G2, F z = 0 := fun z hz ↦ by
      rw [(LieSubmodule.mem_bot z).mp (hG2_bot ▸ hz), map_zero]
    have hle2 := kirillovRank_le_two_of_codim_one_vanish_derivedSeries_two hspan hF_G2
    obtain ⟨m, hm⟩ := even_kirillovRank F; omega

end CodimOneMDnCharacterization

end Papers.arxiv_1101_2181
