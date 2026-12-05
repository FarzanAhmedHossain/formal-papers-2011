module

public import Papers.arxiv_1106_4853.AutGroupFactor
public import Papers.arxiv_1106_4853.CoordAlgGeom

import Mathlib.Tactic.Ring

/-!
# Automorphically Equivalent Linear Algebras Not Geometrically Equivalent

This module formalizes Section 5 (Proposition 5.1, `\label{not_geom_equiv}`, and the main
counterexample from the Abstract) of A. Tsurkov, *Automorphic Equivalence of Linear Algebras*
(`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain):

1. Over $k = \mathbb{Q}$, the equational variety `sqZeroVariety` of linear algebras satisfying the
   identity $(x_1 x_1) x_2 = 0$, and its $2$-generated free algebra
   `sqZeroFreeAlg₂` ($H = F_{\mathrm{sq}}(x_1, x_2)$).
2. The quotient model `sqZeroQuotCong.Quotient` ($F(x_1, x_2)/J$, where $J \subseteq F^3$
   consists of polynomials whose degree-$3$ part lies in $\mathrm{span}\{(x_i x_j) x_k\}$),
   showing that $(u u) v = 0$ holds in $F/J$ while $x_2 (x_1 x_1) \notin J$.
3. **Proposition 5.1** (`\label{not_geom_equiv}`): For any admissible word family
   `W = linearAlgWordFamily φ a b` ($a \neq \pm b$) with $b \neq 0$, $H$ and $H_W^*$ are
   automorphically equivalent (`automEquiv_verbalAlgebra_sqZeroFreeAlg₂`, via Tsurkov 2007
   Theorem 5.1) yet **not** geometrically equivalent
   (`not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂`), yielding an explicit pair of linear algebras over
   $\mathbb{Q}$ realizing the separation (`exists_automEquiv_not_geomEquiv`).

## Main declarations

- `sqZeroEquation`, `sqZeroVariety`, `sqZeroFreeAlg₂`, `sqZeroFreeAlg₂_models`,
  `sqZeroFreeAlg₂_sq_mul_eq_zero`
- `sqZeroIdealSubmodule`, `sqZeroQuotCong`, `sqZeroQuotCong_quotient_models`
- `automEquiv_verbalAlgebra_sqZeroFreeAlg₂`, `not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂`,
  `not_geomEquiv_of_not_isInnerAut`, `exists_automEquiv_not_geomEquiv`

## Source correspondence

All references are to `main.tex`:
- Section 5 (`\label{not_geom_equiv}`, lines 1203–1270) and Abstract (lines 98–100):
  `sqZeroVariety`, `sqZeroFreeAlg₂`, `automEquiv_verbalAlgebra_sqZeroFreeAlg₂`,
  `not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂`, `exists_automEquiv_not_geomEquiv`.
-/

@[expose] public section

open scoped MonoidAlgebra
open FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

/-! ### 1. The Variety $(x_1 x_1) x_2 = 0$ and its 2-Generated Free Algebra $H$ -/

section SqZeroVariety

/-- The defining equation $(x_0 x_0) x_1 = 0$ in `linearAlgLang ℚ`. -/
def sqZeroEquation : (linearAlgLang ℚ).FinEquation :=
  ⟨2, linMul (linMul (.var 0) (.var 0)) (.var 1), linZero⟩

/-- The variety of $\mathbb{Q}$-linear algebras satisfying $(x_0 x_0) x_1 = 0$. -/
def sqZeroVariety : (linearAlgLang ℚ).Variety :=
  ⟨insert sqZeroEquation (linearAlgEquations ℚ)⟩

/-- Definitional equality for `sqZeroVariety.equations`. -/
theorem sqZeroVariety_equations :
    sqZeroVariety.equations = insert sqZeroEquation (linearAlgEquations ℚ) := rfl

/-- The 2-generated free algebra $H$ in the variety `sqZeroVariety`. -/
def sqZeroFreeAlg₂ : Type :=
  (FreeAlgObj.ofRange sqZeroVariety 2).carrier

/-- Canonical `linearAlgLang ℚ`-structure on `sqZeroFreeAlg₂`. -/
instance instStructureSqZeroFreeAlg₂ : (linearAlgLang ℚ).Structure sqZeroFreeAlg₂ :=
  inferInstanceAs <| (linearAlgLang ℚ).Structure (FreeAlgObj.ofRange sqZeroVariety 2).carrier

/-- `sqZeroFreeAlg₂` models `sqZeroVariety`. -/
theorem sqZeroFreeAlg₂_models_sqZero : sqZeroVariety.Models sqZeroFreeAlg₂ :=
  (FreeAlgObj.ofRange sqZeroVariety 2).models

/-- `sqZeroFreeAlg₂` models `linearAlgVariety ℚ`. -/
theorem sqZeroFreeAlg₂_models : (linearAlgVariety ℚ).Models sqZeroFreeAlg₂ := by
  rw [Variety.models_iff, linearAlgVariety_equations]
  intro e he
  exact (Variety.models_iff sqZeroVariety sqZeroFreeAlg₂).mp sqZeroFreeAlg₂_models_sqZero e
    (Set.mem_insert_of_mem _ he)

/-- Every `u, v : sqZeroFreeAlg₂` satisfies `(u * u) * v = 0`. -/
theorem sqZeroFreeAlg₂_sq_mul_eq_zero (u v : sqZeroFreeAlg₂) :
    let _ := nonUnitalNonAssocRingOfModels sqZeroFreeAlg₂_models
    (u * u) * v = 0 := by
  let _ := nonUnitalNonAssocRingOfModels sqZeroFreeAlg₂_models
  let _ := moduleOfModels sqZeroFreeAlg₂_models
  have hsat := (Variety.models_iff sqZeroVariety sqZeroFreeAlg₂).mp sqZeroFreeAlg₂_models_sqZero
    sqZeroEquation (Set.mem_insert _ _)
  have heq := satisfiesEquation_iff.mp hsat ![u, v]
  change (linMul (linMul (.var 0) (.var 0)) (.var 1)).realize (![u, v] : Fin 2 → sqZeroFreeAlg₂) =
    (linZero : (linearAlgLang ℚ).Term (Fin 2)).realize (![u, v] : Fin 2 → sqZeroFreeAlg₂) at heq
  rw [realize_linMul, realize_linMul, realize_linZero] at heq
  exact heq

end SqZeroVariety

/-! ### 2. The Quotient Test Algebra $F(x_1, x_2)/J$ -/

section TestQuotient

private lemma sub_linPart_fin2_mem_idealPowTwo (p : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) :
    p - (p.coeff (FreeMagma.of 0) • FreeNonUnitalNonAssocAlgebra.of ℚ 0 +
        p.coeff (FreeMagma.of 1) • FreeNonUnitalNonAssocAlgebra.of ℚ 1) ∈
      idealPowSubmodule ℚ (Fin 2) 2 := by
  have hne01 : FreeMagma.of (0 : Fin 2) ≠ FreeMagma.of 1 := fun h ↦ by cases h
  intro w hw
  cases w with
  | of s =>
    fin_cases s <;> exfalso <;> apply FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hw <;>
      simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single, hne01, hne01.symm]
  | mul w₁ w₂ =>
    have h1 := w₁.degree_pos
    have h2 := w₂.degree_pos
    change 2 ≤ (w₁ * w₂).degree
    rw [FreeMagma.degree_mul]
    omega

/-- The subspace $J \subseteq F(x_0, x_1)$ of polynomials of degree $\ge 3$ whose degree-$3$
monomials all have the left-associated form $(x_i x_j) x_k$. -/
def sqZeroIdealSubmodule : Submodule ℚ (FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) where
  carrier :=
    { p | (∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, 3 ≤ w.degree) ∧
      (∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, w.degree = 3 →
        ∃ i j k : Fin 2, w = (FreeMagma.of i * FreeMagma.of j) * FreeMagma.of k) }
  zero_mem' := by simp
  add_mem' {p q} hp hq :=
    ⟨fun w hw ↦ by
      rcases FreeNonUnitalNonAssocAlgebra.mem_support_add hw with h | h
      exacts [hp.1 w h, hq.1 w h],
     fun w hw hdeg ↦ by
      rcases FreeNonUnitalNonAssocAlgebra.mem_support_add hw with h | h
      exacts [hp.2 w h hdeg, hq.2 w h hdeg]⟩
  smul_mem' c {p} hp :=
    ⟨fun w hw ↦ hp.1 w (Finsupp.support_smul hw),
     fun w hw hdeg ↦ hp.2 w (Finsupp.support_smul hw) hdeg⟩

@[simp, grind =] theorem mem_sqZeroIdealSubmodule_iff
    {p : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)} :
    p ∈ sqZeroIdealSubmodule ↔
      (∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, 3 ≤ w.degree) ∧
      (∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, w.degree = 3 →
        ∃ i j k : Fin 2, w = (FreeMagma.of i * FreeMagma.of j) * FreeMagma.of k) :=
  Iff.rfl

private lemma idealPowFour_le_sqZeroIdealSubmodule :
    idealPowSubmodule ℚ (Fin 2) 4 ≤ sqZeroIdealSubmodule := fun p hp ↦ by
  refine ⟨fun w hw ↦ le_trans (by omega) (hp w hw), fun w hw hdeg ↦ ?_⟩
  have h4 := hp w hw
  omega

private lemma sqZeroIdealSubmodule_le_idealPowThree :
    sqZeroIdealSubmodule ≤ idealPowSubmodule ℚ (Fin 2) 3 := fun _ hp w hw ↦ hp.1 w hw

private lemma mul_left_mem_sqZeroIdealSubmodule (q : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2))
    {p : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)} (hp : p ∈ sqZeroIdealSubmodule) :
    q * p ∈ sqZeroIdealSubmodule := by
  have hq : q ∈ idealPowSubmodule ℚ (Fin 2) 1 := (idealPowSubmodule_one ℚ (Fin 2)).symm ▸ trivial
  exact idealPowFour_le_sqZeroIdealSubmodule
    (mul_mem_idealPowSubmodule ℚ (Fin 2) hq (sqZeroIdealSubmodule_le_idealPowThree hp))

private lemma mul_right_mem_sqZeroIdealSubmodule {p : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)}
    (hp : p ∈ sqZeroIdealSubmodule) (q : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) :
    p * q ∈ sqZeroIdealSubmodule := by
  have hq : q ∈ idealPowSubmodule ℚ (Fin 2) 1 := (idealPowSubmodule_one ℚ (Fin 2)).symm ▸ trivial
  exact idealPowFour_le_sqZeroIdealSubmodule
    (mul_mem_idealPowSubmodule ℚ (Fin 2) (sqZeroIdealSubmodule_le_idealPowThree hp) hq)

private lemma gen_mul_gen_mul_gen_mem_sqZeroIdealSubmodule (i j k : Fin 2) :
    (FreeNonUnitalNonAssocAlgebra.of ℚ i * FreeNonUnitalNonAssocAlgebra.of ℚ j) *
      FreeNonUnitalNonAssocAlgebra.of ℚ k ∈ sqZeroIdealSubmodule := by
  have hsingle : (FreeNonUnitalNonAssocAlgebra.of ℚ i * FreeNonUnitalNonAssocAlgebra.of ℚ j) *
        FreeNonUnitalNonAssocAlgebra.of ℚ k =
      MonoidAlgebra.single ((FreeMagma.of i * FreeMagma.of j) * FreeMagma.of k) (1 : ℚ) := by
    simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single]
  rw [hsingle, mem_sqZeroIdealSubmodule_iff]
  refine ⟨fun w hw ↦ ?_, fun w hw _ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]
    simp [FreeMagma.degree_mul]
  · exact ⟨i, j, k, Finset.mem_singleton.mp (Finsupp.support_single_subset hw)⟩

private lemma sq_mul_mem_sqZeroIdealSubmodule
    (p q : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) :
    (p * p) * q ∈ sqZeroIdealSubmodule := by
  let x₀ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 0
  let x₁ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 1
  let p₀ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) :=
    p.coeff (FreeMagma.of 0) • x₀ + p.coeff (FreeMagma.of 1) • x₁
  let p' : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := p - p₀
  let q₀ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) :=
    q.coeff (FreeMagma.of 0) • x₀ + q.coeff (FreeMagma.of 1) • x₁
  let q' : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := q - q₀
  have hp_eq : p = p₀ + p' := (add_sub_cancel p₀ p).symm
  have hq_eq : q = q₀ + q' := (add_sub_cancel q₀ q).symm
  have hp' : p' ∈ idealPowSubmodule ℚ (Fin 2) 2 := sub_linPart_fin2_mem_idealPowTwo p
  have hq' : q' ∈ idealPowSubmodule ℚ (Fin 2) 2 := sub_linPart_fin2_mem_idealPowTwo q
  have hp₀_2 : p₀ * p₀ ∈ idealPowSubmodule ℚ (Fin 2) 2 := by
    have hp₀_1 : p₀ ∈ idealPowSubmodule ℚ (Fin 2) 1 :=
      (idealPowSubmodule_one ℚ (Fin 2)).symm ▸ trivial
    exact mul_mem_idealPowSubmodule ℚ (Fin 2) hp₀_1 hp₀_1
  have hp_rem : p₀ * p' + p' * p₀ + p' * p' ∈ idealPowSubmodule ℚ (Fin 2) 3 := by
    have hp₀_1 : p₀ ∈ idealPowSubmodule ℚ (Fin 2) 1 :=
      (idealPowSubmodule_one ℚ (Fin 2)).symm ▸ trivial
    exact (idealPowSubmodule ℚ (Fin 2) 3).add_mem
      ((idealPowSubmodule ℚ (Fin 2) 3).add_mem
        (mul_mem_idealPowSubmodule ℚ (Fin 2) hp₀_1 hp')
        (mul_mem_idealPowSubmodule ℚ (Fin 2) hp' hp₀_1))
      (idealPowSubmodule_anti ℚ (Fin 2) (by omega)
        (mul_mem_idealPowSubmodule ℚ (Fin 2) hp' hp'))
  have hrem : (p₀ * p₀) * q' + (p₀ * p' + p' * p₀ + p' * p') * q ∈ sqZeroIdealSubmodule := by
    apply idealPowFour_le_sqZeroIdealSubmodule
    have hq_1 : q ∈ idealPowSubmodule ℚ (Fin 2) 1 :=
      (idealPowSubmodule_one ℚ (Fin 2)).symm ▸ trivial
    exact (idealPowSubmodule ℚ (Fin 2) 4).add_mem
      (mul_mem_idealPowSubmodule ℚ (Fin 2) hp₀_2 hq')
      (mul_mem_idealPowSubmodule ℚ (Fin 2) hp_rem hq_1)
  have hlin : (p₀ * p₀) * q₀ ∈ sqZeroIdealSubmodule := by
    have hmul00 : p₀ * p₀ =
        (p.coeff (FreeMagma.of 0) * p.coeff (FreeMagma.of 0)) • (x₀ * x₀) +
        (p.coeff (FreeMagma.of 0) * p.coeff (FreeMagma.of 1)) • (x₀ * x₁) +
        (p.coeff (FreeMagma.of 1) * p.coeff (FreeMagma.of 0)) • (x₁ * x₀) +
        (p.coeff (FreeMagma.of 1) * p.coeff (FreeMagma.of 1)) • (x₁ * x₁) := by
      dsimp only [p₀]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        mul_comm (p.coeff (FreeMagma.of 1)) (p.coeff (FreeMagma.of 0))]
      abel
    have hmul_p : ∀ k : Fin 2,
        (p₀ * p₀) * FreeNonUnitalNonAssocAlgebra.of ℚ k ∈ sqZeroIdealSubmodule := fun k ↦ by
      rw [hmul00, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      exact sqZeroIdealSubmodule.add_mem
        (sqZeroIdealSubmodule.add_mem
          (sqZeroIdealSubmodule.add_mem
            (sqZeroIdealSubmodule.smul_mem _ (gen_mul_gen_mul_gen_mem_sqZeroIdealSubmodule 0 0 k))
            (sqZeroIdealSubmodule.smul_mem _ (gen_mul_gen_mul_gen_mem_sqZeroIdealSubmodule 0 1 k)))
          (sqZeroIdealSubmodule.smul_mem _ (gen_mul_gen_mul_gen_mem_sqZeroIdealSubmodule 1 0 k)))
        (sqZeroIdealSubmodule.smul_mem _ (gen_mul_gen_mul_gen_mem_sqZeroIdealSubmodule 1 1 k))
    dsimp only [q₀]
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact sqZeroIdealSubmodule.add_mem
      (sqZeroIdealSubmodule.smul_mem _ (hmul_p 0))
      (sqZeroIdealSubmodule.smul_mem _ (hmul_p 1))
  have hdecomp : (p * p) * q = (p₀ * p₀) * q₀ +
      ((p₀ * p₀) * q' + (p₀ * p' + p' * p₀ + p' * p') * q) := by
    conv_lhs => rw [hp_eq]
    have hpp : (p₀ + p') * (p₀ + p') = p₀ * p₀ + (p₀ * p' + p' * p₀ + p' * p') := by
      simp only [add_mul, mul_add]
      abel
    rw [hpp, add_mul]
    conv_lhs => arg 1; rw [hq_eq, mul_add]
    abel
  rw [hdecomp]
  exact sqZeroIdealSubmodule.add_mem hlin hrem

/-- The `(linearAlgLang ℚ)`-congruence on `FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)` induced by
`sqZeroIdealSubmodule`. -/
def sqZeroQuotCong :
    (linearAlgLang ℚ).Congruence (FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) where
  r p q := p - q ∈ sqZeroIdealSubmodule
  iseqv :=
    { refl := fun p ↦ by simpa only [sub_self] using sqZeroIdealSubmodule.zero_mem
      symm := fun {p q} hpq ↦ by
        simpa only [neg_sub] using sqZeroIdealSubmodule.neg_mem hpq
      trans := fun {p q r} hpq hqr ↦ by
        simpa only [sub_add_sub_cancel] using sqZeroIdealSubmodule.add_mem hpq hqr }
  fun_equiv' := fun {n} fn p q hpq ↦ by
    cases fn with
    | zero =>
      simpa only [funMap_linearAlgFn_zero, sub_self] using sqZeroIdealSubmodule.zero_mem
    | neg =>
      simp only [funMap_linearAlgFn_neg]
      rw [show -(p 0) - -(q 0) = -(p 0 - q 0) by abel]
      exact sqZeroIdealSubmodule.neg_mem (hpq 0)
    | smul c =>
      simp only [funMap_linearAlgFn_smul]
      rw [← smul_sub]
      exact sqZeroIdealSubmodule.smul_mem c (hpq 0)
    | add =>
      simp only [funMap_linearAlgFn_add]
      rw [show (p 0 + p 1) - (q 0 + q 1) = (p 0 - q 0) + (p 1 - q 1) by abel]
      exact sqZeroIdealSubmodule.add_mem (hpq 0) (hpq 1)
    | mul =>
      simp only [funMap_linearAlgFn_mul]
      have hdiff : p 0 * p 1 - q 0 * q 1 = (p 0 - q 0) * p 1 + q 0 * (p 1 - q 1) := by
        simp only [sub_mul, mul_sub]
        abel
      rw [hdiff]
      exact sqZeroIdealSubmodule.add_mem
        (mul_right_mem_sqZeroIdealSubmodule (hpq 0) (p 1))
        (mul_left_mem_sqZeroIdealSubmodule (q 0) (hpq 1))

@[simp, grind =] theorem sqZeroQuotCong_rel (p q : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) :
    sqZeroQuotCong p q ↔ p - q ∈ sqZeroIdealSubmodule := Iff.rfl

/-- The quotient algebra $F(x_0, x_1)/J$ models `sqZeroVariety`. -/
theorem sqZeroQuotCong_quotient_models : sqZeroVariety.Models sqZeroQuotCong.Quotient := by
  rw [Variety.models_iff, sqZeroVariety_equations]
  rintro e (rfl | he)
  · rw [sqZeroEquation, satisfiesEquation_iff]
    intro v
    obtain ⟨p, hp⟩ := sqZeroQuotCong.quotMk_surjective (v 0)
    obtain ⟨q, hq⟩ := sqZeroQuotCong.quotMk_surjective (v 1)
    have h0 : v 0 = sqZeroQuotCong.quotMk p := hp.symm
    have h1 : v 1 = sqZeroQuotCong.quotMk q := hq.symm
    change Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
        ![Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2) ![v 0, v 0], v 1] =
      Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default
    rw [h0, h1]
    have hmap : Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
          ![Structure.funMap (L := linearAlgLang ℚ)
            (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
            ![sqZeroQuotCong.quotMk p, sqZeroQuotCong.quotMk p],
            sqZeroQuotCong.quotMk q] =
        sqZeroQuotCong.quotMk ((p * p) * q) := by
      have h1 : Structure.funMap (L := linearAlgLang ℚ)
            (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
            ![sqZeroQuotCong.quotMk p, sqZeroQuotCong.quotMk p] =
          sqZeroQuotCong.quotMk (p * p) := by
        have hm := (sqZeroQuotCong.quotMk).map_fun
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2) ![p, p]
        have hcomp : ((sqZeroQuotCong.quotMk ∘ ![p, p]) : Fin 2 → sqZeroQuotCong.Quotient) =
            ![sqZeroQuotCong.quotMk p, sqZeroQuotCong.quotMk p] := by
          ext i; fin_cases i <;> rfl
        rw [hcomp] at hm
        exact hm.symm
      rw [h1]
      have hm := (sqZeroQuotCong.quotMk).map_fun
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2) ![p * p, q]
      have hcomp : ((sqZeroQuotCong.quotMk ∘ ![p * p, q]) : Fin 2 → sqZeroQuotCong.Quotient) =
          ![sqZeroQuotCong.quotMk (p * p), sqZeroQuotCong.quotMk q] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp] at hm
      exact hm.symm
    have hzero : Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0)
          (default : Fin 0 → sqZeroQuotCong.Quotient) =
        sqZeroQuotCong.quotMk 0 := by
      have hm := (sqZeroQuotCong.quotMk).map_fun
        (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default
      have hcomp : ((sqZeroQuotCong.quotMk ∘ default) : Fin 0 → sqZeroQuotCong.Quotient) =
          default := by
        ext i; exact Fin.elim0 i
      rw [hcomp] at hm
      exact hm.symm
    rw [hmap, hzero, sqZeroQuotCong.quotMk_eq_iff, sqZeroQuotCong_rel, sub_zero]
    exact sq_mul_mem_sqZeroIdealSubmodule p q
  · exact (linearAlgVariety_models_ofAlg ℚ _).quotient sqZeroQuotCong e he

end TestQuotient

/-! ### 3. Section 5: Automorphic Equivalence without Geometric Equivalence -/

section Counterexample

/-- For every admissible word family `W` of `linearAlgVariety ℚ`, `sqZeroFreeAlg₂` and
`VerbalAlgebra W sqZeroFreeAlg₂ _` are automorphically equivalent. -/
theorem automEquiv_verbalAlgebra_sqZeroFreeAlg₂ {W : WordFamily (linearAlgVariety ℚ)}
    (hW : IsAdmissibleWordFamily W) :
    AutomEquiv (linearAlgVariety ℚ) sqZeroFreeAlg₂
      (VerbalAlgebra W sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) :=
  automEquiv_verbalAlgebra (hH := sqZeroFreeAlg₂_models) hW

private lemma coeff_degThree_right_of_mem_sqZeroIdealSubmodule
    {p : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)} (hp : p ∈ sqZeroIdealSubmodule) :
    p.coeff (FreeMagma.of 1 * (FreeMagma.of 0 * FreeMagma.of 0)) = 0 := by
  by_contra hne
  have hsupp := FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
  have hdeg : (FreeMagma.of (1 : Fin 2) * (FreeMagma.of 0 * FreeMagma.of 0)).degree = 3 := by
    simp [FreeMagma.degree_mul]
  obtain ⟨i, j, k, h⟩ := hp.2 _ hsupp hdeg
  cases h

private lemma sqZeroFreeAlg₂_idCong_lhsWord :
    idCong (linearAlgVariety ℚ) sqZeroFreeAlg₂ (FreeAlgObj.ofRange (linearAlgVariety ℚ) 2)
      ((freeOfFinEquiv ℚ 2).symm
        ((FreeNonUnitalNonAssocAlgebra.of ℚ (0 : Fin 2) *
          FreeNonUnitalNonAssocAlgebra.of ℚ 0) * FreeNonUnitalNonAssocAlgebra.of ℚ 1))
      ((freeOfFinEquiv ℚ 2).symm 0) := by
  let V := linearAlgVariety ℚ
  let X₂ := FreeAlgObj.ofRange V 2
  let e₂ := freeOfFinEquiv ℚ 2
  let x₀ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 0
  let x₁ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 1
  let lhsWord : X₂.carrier := e₂.symm ((x₀ * x₀) * x₁)
  let zeroWord : X₂.carrier := e₂.symm 0
  have he_zeroWord : e₂ zeroWord = 0 := e₂.apply_symm_apply 0
  have hzeroWord' : zeroWord = Structure.funMap (L := linearAlgLang ℚ)
      (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default := by
    apply e₂.injective
    have hm := e₂.map_fun (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default
    have hcomp : (e₂ ∘ default : Fin 0 → FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) = default := by
      ext i; exact Fin.elim0 i
    rw [hcomp] at hm
    have hzeroF : (0 : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) =
        Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default :=
      (funMap_linearAlgFn_zero default).symm
    exact he_zeroWord.trans (hzeroF.trans hm.symm)
  have hlhs : lhsWord = Structure.funMap (L := linearAlgLang ℚ)
      (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
      ![Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
        ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0],
        FreeAlgObj.finGen V 2 1] := by
    apply e₂.injective
    have hm := e₂.map_fun (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
      ![Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
        ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0],
        FreeAlgObj.finGen V 2 1]
    have hcomp1 : (e₂ ∘ ![Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
          ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0],
          FreeAlgObj.finGen V 2 1] : Fin 2 → FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) =
        ![e₂ (Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
          ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]),
          x₁] := by
      funext i; fin_cases i
      · rfl
      · exact freeOfFinEquiv_finGen ℚ 2 1
    have hm0 := e₂.map_fun (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
      ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]
    have hcomp0 : (e₂ ∘ ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0] :
          Fin 2 → FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) = ![x₀, x₀] := by
      funext i; fin_cases i <;> exact freeOfFinEquiv_finGen ℚ 2 0
    rw [hcomp1] at hm
    rw [hcomp0] at hm0
    have hmul0 : e₂ (Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
          ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]) = x₀ * x₀ :=
      hm0.trans (funMap_linearAlgFn_mul ![x₀, x₀])
    have heq_fin : ![e₂ (Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
          ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]), x₁] = ![x₀ * x₀, x₁] := by
      rw [hmul0]
    rw [heq_fin] at hm
    have hmul_out : Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2) ![x₀ * x₀, x₁] =
        (x₀ * x₀) * x₁ :=
      funMap_linearAlgFn_mul ![x₀ * x₀, x₁]
    exact (e₂.apply_symm_apply _).trans (hm.trans hmul_out).symm
  rw [idCong_rel]
  intro μ
  let _ := nonUnitalNonAssocRingOfModels sqZeroFreeAlg₂_models
  let _ := moduleOfModels sqZeroFreeAlg₂_models
  change μ lhsWord = μ zeroWord
  rw [hlhs, hzeroWord']
  have hμ_mul := μ.map_fun (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
    ![Structure.funMap (L := linearAlgLang ℚ)
      (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
      ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0],
      FreeAlgObj.finGen V 2 1]
  have hcomp_outer : (μ ∘ ![Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
        ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0],
        FreeAlgObj.finGen V 2 1] : Fin 2 → sqZeroFreeAlg₂) =
      ![μ (Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
        ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]),
        μ (FreeAlgObj.finGen V 2 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp_outer] at hμ_mul
  have hμ_inner := μ.map_fun (LinearAlgFn.mul : (linearAlgLang ℚ).Functions 2)
    ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0]
  have hcomp_inner : (μ ∘ ![FreeAlgObj.finGen V 2 0, FreeAlgObj.finGen V 2 0] :
        Fin 2 → sqZeroFreeAlg₂) =
      ![μ (FreeAlgObj.finGen V 2 0), μ (FreeAlgObj.finGen V 2 0)] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp_inner] at hμ_inner
  rw [hμ_mul, hμ_inner, μ.map_fun (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default]
  change (μ (FreeAlgObj.finGen V 2 0) * μ (FreeAlgObj.finGen V 2 0)) *
      μ (FreeAlgObj.finGen V 2 1) =
    Structure.funMap (L := linearAlgLang ℚ)
      (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) (μ ∘ default)
  have hzero_rhs : Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) (μ ∘ default) =
      (0 : sqZeroFreeAlg₂) :=
    funMap_linearAlgFn_zero (A := sqZeroFreeAlg₂) (μ ∘ default)
  rw [hzero_rhs]
  exact sqZeroFreeAlg₂_sq_mul_eq_zero _ _

private lemma admissibleIso_sqZero_zeroWord (φ : RingAut ℚ) (a b : ℚ)
    (hW : IsAdmissibleWordFamily (linearAlgWordFamily φ a b)) :
    (admissibleIso hW (FreeAlgObj.ofRange (linearAlgVariety ℚ) 2)
      ((freeOfFinEquiv ℚ 2).symm 0)).ofVerbal = (freeOfFinEquiv ℚ 2).symm 0 := by
  let V := linearAlgVariety ℚ
  let W : WordFamily V := linearAlgWordFamily φ a b
  let X₂ := FreeAlgObj.ofRange V 2
  let e₂ := freeOfFinEquiv ℚ 2
  let zeroWord : X₂.carrier := e₂.symm 0
  have he_zeroWord : e₂ zeroWord = 0 := e₂.apply_symm_apply 0
  have hzeroWord' : zeroWord = Structure.funMap (L := linearAlgLang ℚ)
      (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default := by
    apply e₂.injective
    have hm := e₂.map_fun (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default
    have hcomp : (e₂ ∘ default : Fin 0 → FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) = default := by
      ext i; exact Fin.elim0 i
    rw [hcomp] at hm
    have hzeroF : (0 : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) =
        Structure.funMap (L := linearAlgLang ℚ)
          (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default :=
      (funMap_linearAlgFn_zero default).symm
    exact he_zeroWord.trans (hzeroF.trans hm.symm)
  apply e₂.injective
  rw [he_zeroWord]
  have h1 := congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X₂).map_fun
    (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default)
  rw [← hzeroWord'] at h1
  rw [h1, verbal_funMap_apply X₂.models .zero, verbalOp_def]
  let v0 : Fin 0 → X₂.carrier :=
    fun i ↦ ((admissibleIso hW X₂) ((default : Fin 0 → X₂.carrier) i)).ofVerbal
  change e₂ (FreeAlgObj.finLift V 0 X₂.models v0 (W LinearAlgFn.zero)) = 0
  have hA2 := linearAlgVariety_models_ofAlg ℚ (FreeNonUnitalNonAssocAlgebra ℚ (Fin 2))
  have hcomp : e₂.toHom.comp (FreeAlgObj.finLift V 0 X₂.models v0) =
      (FreeAlgObj.ofRange V 0).lift hA2
        (fun x ↦ Fin.elim0 ((FreeAlgObj.rangeEquiv V 0).symm x)) :=
    FreeAlgObj.hom_ext fun x ↦ Fin.elim0 ((FreeAlgObj.rangeEquiv V 0).symm x)
  have heval := DFunLike.congr_fun hcomp (W LinearAlgFn.zero)
  have hw0 : W LinearAlgFn.zero = (freeOfFinEquiv ℚ 0).symm 0 := rfl
  rw [hw0] at heval
  have hzero_rhs : (FreeAlgObj.ofRange V 0).lift hA2
      (fun x : (FreeAlgObj.ofRange V 0).vars ↦ Fin.elim0 ((FreeAlgObj.rangeEquiv V 0).symm x))
      ((freeOfFinEquiv ℚ 0).symm 0) = (0 : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) := by
    let A0 := FreeNonUnitalNonAssocAlgebra ℚ (Fin 0)
    have h0' : (0 : A0) = Structure.funMap (L := linearAlgLang ℚ)
        (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default :=
      (funMap_linearAlgFn_zero (A := A0) default).symm
    have hm0 := (freeOfFinEquiv ℚ 0).symm.map_fun
      (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) (default : Fin 0 → A0)
    have hcomp0 : ((freeOfFinEquiv ℚ 0).symm ∘ (default : Fin 0 → A0)) = default := by
      ext i; exact Fin.elim0 i
    rw [hcomp0] at hm0
    have hm1 := ((FreeAlgObj.ofRange V 0).lift hA2
      (fun x : (FreeAlgObj.ofRange V 0).vars ↦
        Fin.elim0 ((FreeAlgObj.rangeEquiv V 0).symm x))).map_fun
      (LinearAlgFn.zero : (linearAlgLang ℚ).Functions 0) default
    rw [h0', hm0, hm1]
    exact funMap_linearAlgFn_zero (A := FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) _
  exact heval.trans hzero_rhs

private lemma admissibleIso_sqZero_lhsWord (φ : RingAut ℚ) (a b : ℚ)
    (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (hW : IsAdmissibleWordFamily (linearAlgWordFamily φ a b))
    (u : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)) :
    freeOfFinEquiv ℚ 2
        (admissibleIso hW (FreeAlgObj.ofRange (linearAlgVariety ℚ) 2)
          ((freeOfFinEquiv ℚ 2).symm u)).ofVerbal =
      (sigmaLinearAlgHom φ a b (Fin 2) u).ofVerbal := by
  let V := linearAlgVariety ℚ
  let W : WordFamily V := linearAlgWordFamily φ a b
  let X₂ := FreeAlgObj.ofRange V 2
  let e₂ := freeOfFinEquiv ℚ 2
  let A := FreeNonUnitalNonAssocAlgebra ℚ (Fin 2)
  let hA := linearAlgVariety_models_ofAlg ℚ A
  let σA : A ≃[linearAlgLang ℚ] VerbalAlgebra W A hA :=
    sigmaLinearAlgEquiv φ a b (Fin 2) hab₁ hab₂
  let eV : VerbalAlgebra W X₂.carrier X₂.models ≃[linearAlgLang ℚ] VerbalAlgebra W A hA :=
    { toFun := fun z ↦ ⟨e₂ z.ofVerbal⟩
      invFun := fun z ↦ ⟨e₂.symm z.ofVerbal⟩
      left_inv := fun z ↦ VerbalAlgebra.ext (e₂.symm_apply_apply z.ofVerbal)
      right_inv := fun z ↦ VerbalAlgebra.ext (e₂.apply_symm_apply z.ofVerbal)
      map_fun' := (verbalHom W X₂.models hA e₂.toHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  let σ₀ : X₂.carrier ≃[linearAlgLang ℚ] VerbalAlgebra W X₂.carrier X₂.models :=
    (eV.symm.comp σA).comp e₂
  have hgen : ∀ x : X₂.vars, (σ₀ (X₂.gen x)).ofVerbal = X₂.gen x := fun x ↦ by
    let i : Fin 2 := (FreeAlgObj.rangeEquiv V 2).symm x
    have hx : X₂.gen x = FreeAlgObj.finGen V 2 i := by
      change (FreeAlgObj.ofRange V 2).gen ((FreeAlgObj.rangeEquiv V 2) i) =
        FreeAlgObj.finGen V 2 i
      rfl
    rw [hx]
    change e₂.symm (sigmaLinearAlgHom φ a b (Fin 2) (e₂ (FreeAlgObj.finGen V 2 i))).ofVerbal =
      FreeAlgObj.finGen V 2 i
    rw [freeOfFinEquiv_finGen, sigmaLinearAlgHom_of, freeOfFinEquiv_symm_of]
  rw [← admissibleIso_eq_of_gen hW hgen]
  change e₂ (e₂.symm (sigmaLinearAlgHom φ a b (Fin 2) (e₂ (e₂.symm u))).ofVerbal) = _
  rw [e₂.apply_symm_apply, e₂.apply_symm_apply]

/-- For $k = \mathbb{Q}$, any `φ : RingAut ℚ`, and any `a, b : ℚ` with `a ≠ b`, `a ≠ -b`, and
`b ≠ 0`, the 2-generated free algebra `sqZeroFreeAlg₂` and its derived verbal algebra $H_W^*$ are
not geometrically equivalent. -/
theorem not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂ (φ : RingAut ℚ) (a b : ℚ)
    (hab₁ : a ≠ b) (hab₂ : a ≠ -b) (hb : b ≠ 0) :
    ¬ GeomEquiv (linearAlgVariety ℚ) sqZeroFreeAlg₂
      (VerbalAlgebra (linearAlgWordFamily φ a b) sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) := by
  intro hgeom
  let V := linearAlgVariety ℚ
  let W : WordFamily V := linearAlgWordFamily φ a b
  have hW : IsAdmissibleWordFamily W := isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂
  let X₂ := FreeAlgObj.ofRange V 2
  let e₂ := freeOfFinEquiv ℚ 2
  let x₀ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 0
  let x₁ : FreeNonUnitalNonAssocAlgebra ℚ (Fin 2) := FreeNonUnitalNonAssocAlgebra.of ℚ 1
  let lhsWord : X₂.carrier := e₂.symm ((x₀ * x₀) * x₁)
  let zeroWord : X₂.carrier := e₂.symm 0
  have he_zeroWord : e₂ zeroWord = 0 := e₂.apply_symm_apply 0
  have hid_H : idCong V sqZeroFreeAlg₂ X₂ lhsWord zeroWord := sqZeroFreeAlg₂_idCong_lhsWord
  have hid_V : idCong V (VerbalAlgebra W sqZeroFreeAlg₂ sqZeroFreeAlg₂_models)
      X₂ lhsWord zeroWord := by
    rwa [← idCong_eq_of_geomEquiv hgeom X₂]
  have hid_H_sigma : idCong V sqZeroFreeAlg₂ X₂
      (admissibleIso hW X₂ lhsWord).ofVerbal (admissibleIso hW X₂ zeroWord).ofVerbal := by
    have hid_closed := idCong_verbalAlgebra hW sqZeroFreeAlg₂_models X₂
    have hrel := (closedCongEquivVerbalAlgebra_rel hW sqZeroFreeAlg₂_models X₂
      ⟨idCong V (VerbalAlgebra W sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) X₂,
        idCong_mem_closedCong V _ X₂⟩ lhsWord zeroWord).mpr hid_V
    rwa [hid_closed] at hrel
  rw [admissibleIso_sqZero_zeroWord φ a b hW] at hid_H_sigma
  let ψH : sqZeroFreeAlg₂ →[linearAlgLang ℚ] sqZeroQuotCong.Quotient :=
    FreeAlgObj.finLift sqZeroVariety 2 sqZeroQuotCong_quotient_models
      ![sqZeroQuotCong.quotMk x₀, sqZeroQuotCong.quotMk x₁]
  let π : X₂.carrier →[linearAlgLang ℚ] sqZeroFreeAlg₂ :=
    FreeAlgObj.finLift V 2 sqZeroFreeAlg₂_models
      ![FreeAlgObj.finGen sqZeroVariety 2 0, FreeAlgObj.finGen sqZeroVariety 2 1]
  have hcomp_eq : ψH.comp π = sqZeroQuotCong.quotMk.comp e₂.toHom := by
    apply FreeAlgObj.finHom_ext
    intro i
    change ψH (π (FreeAlgObj.finGen V 2 i)) = sqZeroQuotCong.quotMk (e₂ (FreeAlgObj.finGen V 2 i))
    rw [FreeAlgObj.finLift_finGen, freeOfFinEquiv_finGen]
    fin_cases i
    · change ψH (FreeAlgObj.finGen sqZeroVariety 2 0) = sqZeroQuotCong.quotMk x₀
      exact FreeAlgObj.finLift_finGen sqZeroVariety 2 sqZeroQuotCong_quotient_models
        ![sqZeroQuotCong.quotMk x₀, sqZeroQuotCong.quotMk x₁] 0
    · change ψH (FreeAlgObj.finGen sqZeroVariety 2 1) = sqZeroQuotCong.quotMk x₁
      exact FreeAlgObj.finLift_finGen sqZeroVariety 2 sqZeroQuotCong_quotient_models
        ![sqZeroQuotCong.quotMk x₀, sqZeroQuotCong.quotMk x₁] 1
  have hpi_zero := (idCong_rel V sqZeroFreeAlg₂ X₂ _ zeroWord).mp hid_H_sigma π
  have hpsi_zero : (ψH.comp π) (admissibleIso hW X₂ lhsWord).ofVerbal = (ψH.comp π) zeroWord :=
    congrArg ψH hpi_zero
  rw [hcomp_eq] at hpsi_zero
  change sqZeroQuotCong.quotMk (e₂ (admissibleIso hW X₂ lhsWord).ofVerbal) =
    sqZeroQuotCong.quotMk (e₂ zeroWord) at hpsi_zero
  rw [he_zeroWord, sqZeroQuotCong.quotMk_eq_iff, sqZeroQuotCong_rel, sub_zero] at hpsi_zero
  rw [admissibleIso_sqZero_lhsWord φ a b hab₁ hab₂ hW ((x₀ * x₀) * x₁)] at hpsi_zero
  have hsig_val : (sigmaLinearAlgHom φ a b (Fin 2) ((x₀ * x₀) * x₁)).ofVerbal =
      (a * (a + b)) • ((x₀ * x₀) * x₁) + (b * (a + b)) • (x₁ * (x₀ * x₀)) := by
    simp only [sigmaLinearAlgHom_mul]
    rw [sigmaLinearAlgHom_of (S := Fin 2) (φ := φ) (a := a) (b := b) 0,
      sigmaLinearAlgHom_of (S := Fin 2) (φ := φ) (a := a) (b := b) 1]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    have hrearr :
        (a * a) • ((x₀ * x₀) * x₁) + (a * b) • ((x₀ * x₀) * x₁) +
            ((b * a) • (x₁ * (x₀ * x₀)) + (b * b) • (x₁ * (x₀ * x₀))) =
          ((a * a) • ((x₀ * x₀) * x₁) + (a * b) • ((x₀ * x₀) * x₁)) +
            ((b * a) • (x₁ * (x₀ * x₀)) + (b * b) • (x₁ * (x₀ * x₀))) := by abel
    rw [hrearr, ← add_smul, ← add_smul, ← mul_add a a b, ← mul_add b a b]
  rw [hsig_val] at hpsi_zero
  have hc := coeff_degThree_right_of_mem_sqZeroIdealSubmodule hpsi_zero
  have hne : (FreeMagma.of (0 : Fin 2) * FreeMagma.of 0) * FreeMagma.of 1 ≠
      FreeMagma.of (1 : Fin 2) * (FreeMagma.of 0 * FreeMagma.of 0) := by
    intro h; injection h with h0; cases h0
  have hcoeff : ((a * (a + b)) • ((x₀ * x₀) * x₁) +
        (b * (a + b)) • (x₁ * (x₀ * x₀))).coeff
        (FreeMagma.of 1 * (FreeMagma.of 0 * FreeMagma.of 0)) = b * (a + b) := by
    simp [x₀, x₁, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, hne]
  rw [hcoeff] at hc
  have hsum_ne : a + b ≠ 0 := fun h ↦ hab₂ (add_eq_zero_iff_eq_neg.mp h)
  exact hb ((mul_eq_zero.mp hc).resolve_right hsum_ne)

/-- Over $\mathbb{Q}$, any non-inner strongly stable automorphism $\Phi \in \mathfrak{S}$ produces
a derived algebra $H_W^*$ automorphically equivalent to $H$ (`sqZeroFreeAlg₂`) but not
geometrically equivalent to $H$. -/
theorem not_geomEquiv_of_not_isInnerAut (Φ : stronglyStableSubgroup (linearAlgVariety ℚ))
    (hΦ : ¬ IsInnerAut Φ.1) :
    ¬ GeomEquiv (linearAlgVariety ℚ) sqZeroFreeAlg₂
      (VerbalAlgebra (stronglyStableEquivWordFamily (linearAlgVariety ℚ) Φ).1
        sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) := by
  obtain ⟨φ, a, b, hab₁, hab₂, hW⟩ :=
    linearAlgWordFamily_eq_of_isAdmissibleWordFamily
      (stronglyStableEquivWordFamily (linearAlgVariety ℚ) Φ).2
  have hφ : φ = 1 := RingEquiv.ext fun q ↦ by
    exact map_ratCast φ.toRingHom q
  have hb : b ≠ 0 := by
    intro hb0
    apply hΦ
    have hΦeq : Φ = (stronglyStableEquivWordFamily (linearAlgVariety ℚ)).symm
        ⟨linearAlgWordFamily φ a b,
          isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂⟩ := by
      apply (stronglyStableEquivWordFamily (linearAlgVariety ℚ)).injective
      rw [(stronglyStableEquivWordFamily (linearAlgVariety ℚ)).apply_symm_apply]
      exact Subtype.ext hW
    rw [hΦeq]
    exact (isInnerAut_linearAlgWordFamily_iff φ a b hab₁ hab₂).mpr ⟨hφ, hb0⟩
  intro hgeom
  have hgeom' : GeomEquiv (linearAlgVariety ℚ) sqZeroFreeAlg₂
      (VerbalAlgebra (linearAlgWordFamily φ a b) sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) := by
    intro X T
    have hcongr := congrArg (fun (W : WordFamily (linearAlgVariety ℚ)) ↦
      algClosure (linearAlgVariety ℚ) (VerbalAlgebra W sqZeroFreeAlg₂ sqZeroFreeAlg₂_models) T) hW
    exact (hgeom X T).trans hcongr
  exact not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂ φ a b hab₁ hab₂ hb hgeom'

/-- There exist two $\mathbb{Q}$-linear algebras modeling `linearAlgVariety ℚ` that are
automorphically equivalent yet not geometrically equivalent (realized by `sqZeroFreeAlg₂` and its
opposite algebra). -/
theorem exists_automEquiv_not_geomEquiv :
    ∃ (H₁ H₂ : Type) (_ : (linearAlgLang ℚ).Structure H₁) (_ : (linearAlgLang ℚ).Structure H₂),
      (linearAlgVariety ℚ).Models H₁ ∧ (linearAlgVariety ℚ).Models H₂ ∧
      AutomEquiv (linearAlgVariety ℚ) H₁ H₂ ∧ ¬ GeomEquiv (linearAlgVariety ℚ) H₁ H₂ := by
  let W : WordFamily (linearAlgVariety ℚ) := linearAlgWordFamily (1 : RingAut ℚ) 0 1
  have hW : IsAdmissibleWordFamily W :=
    isAdmissibleWordFamily_linearAlgWordFamily (1 : RingAut ℚ) 0 1 (by norm_num) (by norm_num)
  refine ⟨sqZeroFreeAlg₂, VerbalAlgebra W sqZeroFreeAlg₂ sqZeroFreeAlg₂_models,
    inferInstance, inferInstance, sqZeroFreeAlg₂_models,
    verbalAlgebra_models_of_admissible hW sqZeroFreeAlg₂_models,
    automEquiv_verbalAlgebra_sqZeroFreeAlg₂ hW,
    not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂ (1 : RingAut ℚ) 0 1
      (by norm_num) (by norm_num) (by norm_num)⟩

end Counterexample

end Papers.arxiv_1106_4853
