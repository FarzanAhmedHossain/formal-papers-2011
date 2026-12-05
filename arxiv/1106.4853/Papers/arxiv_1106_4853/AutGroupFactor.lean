module

public import Papers.arxiv_1106_4853.MatrixGroup
public import Papers.arxiv_1106_4853.VerbalWordClassif

import Mathlib.Tactic.Ring

/-!
# Quotient Group $\mathfrak{A}/\mathfrak{Y}$ for Linear Algebras

This module formalizes Section 4 (and the infinitude theorem from the Abstract) of A. Tsurkov,
*Automorphic Equivalence of Linear Algebras* (`arXiv:1106.4853v2`,
https://arxiv.org/abs/1106.4853, public domain):

1. **Lemma 4.1** (`\label{F/F^2}`): For any finitely generated free linear algebra $F = F(X)$ and
   any isomorphism $c_F : F \to F_W^*$ (with $W = W(\varphi, a, b)$, $a \neq \pm b$), each $F^i$ is
   an ideal of $F_W^*$ (`idealPowVerbalTwoSidedIdeal`), $c_F$ preserves $F^i$
   (`verbalIso_mem_idealPowSubmodule_iff`), and $c_F$ induces an isomorphism
   $c_i : F/F^i \xrightarrow{\sim} F_W^*/F^i$ commuting with the natural quotient homomorphisms
   (`quotIsoOfVerbalIso`).
2. **Proposition 4.1** (`\label{stable_inner}`): Over any field $k$, the strongly stable
   automorphism $\Phi$ corresponding to `linearAlgWordFamily φ a b` ($a \neq \pm b$) is inner if
   and only if $\varphi = \mathrm{id}_k$ and $b = 0$ (`isInnerAut_linearAlgWordFamily_iff`).
3. **Proposition 4.2** (`\label{str_stb_group}`): Over any infinite field $k$,
   $\mathfrak{S} \cong G \rtimes \mathrm{Aut}(k)$ (`semidirectMulEquivStronglyStable`,
   `stronglyStableMulEquivSemidirect`).
4. **Corollaries 1 & 2 and Infinitude**: $\mathfrak{S} \cap \mathfrak{Y} \cong k^\times I_2
   \cong k^\times$ (`stronglyStableInterInnerMulEquivScalarMat2`,
   `stronglyStableInterInnerMulEquivUnits`),
   $\mathfrak{A}/\mathfrak{Y} \cong (G / k^\times I_2) \rtimes \mathrm{Aut}(k) \cong
   (U(k\mathbf{S}_2) / U(k\{e\})) \rtimes \mathrm{Aut}(k)$ (`autQuotInnerMulEquivSemidirectMat2`,
   `autQuotInnerMulEquivSemidirectGroupAlg`), and infinitude of $\mathfrak{A}/\mathfrak{Y}$ over
   any infinite field $k$ (`infinite_autQuotInner`).

## Main declarations

- `idealPowCong`, `idealPowVerbalTwoSidedIdeal`, `idealPowVerbalCong`, `sigmaLinearAlgEquiv`,
  `sigmaLinearAlgHom_mem_idealPowSubmodule_iff`, `verbalIso_mem_idealPowSubmodule_iff`,
  `quotIsoOfVerbalIso`, `quotIsoOfVerbalIsoFreeAlgObj`
- `isInnerAut_linearAlgWordFamily_iff`
- `semidirectMulEquivStronglyStable`, `stronglyStableMulEquivSemidirect`,
  `stronglyStableInterInnerMulEquivScalarMat2`, `stronglyStableInterInnerMulEquivUnits`,
  `autQuotInnerMulEquivSemidirectMat2`, `autQuotInnerMulEquivSemidirectGroupAlg`,
  `infinite_autQuotInner`

## Source correspondence

All references are to `main.tex`:
- Section 4, Lemma 4.1 (`\label{F/F^2}`, lines 909–934): `idealPowCong`,
  `idealPowVerbalTwoSidedIdeal`, `idealPowVerbalCong`, `verbalIso_mem_idealPowSubmodule_iff`,
  `quotIsoOfVerbalIso`.
- Section 4, Proposition 4.1 (`\label{stable_inner}`, lines 936–1041):
  `isInnerAut_linearAlgWordFamily_iff`.
- Section 4, Proposition 4.2 (`\label{str_stb_group}`, lines 1043–1150):
  `semidirectMulEquivStronglyStable`, `stronglyStableMulEquivSemidirect`.
- Section 4, Corollary 1 (`\label{intersection}`, lines 1152–1159):
  `stronglyStableInterInnerMulEquivScalarMat2`, `stronglyStableInterInnerMulEquivUnits`.
- Section 4, Corollary 2 and $k\mathbf{S}_2$ identification (lines 1161–1197) and Abstract
  (lines 85–96): `autQuotInnerMulEquivSemidirectMat2`,
  `autQuotInnerMulEquivSemidirectGroupAlg`, `infinite_autQuotInner`.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
open scoped MonoidAlgebra
open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

universe u v

/-! ### 1. Lemma 4.1 (`\label{F/F^2}`): Invariance of $F^i$ and Induced Quotient Isomorphisms -/

section IdealPowCong

variable (k : Type u) [Field k] (S : Type v)

/-- The `(linearAlgLang k)`-congruence on `FreeNonUnitalNonAssocAlgebra k S` whose equivalence
relation is difference lying in `idealPowSubmodule k S i`. -/
def idealPowCong (i : ℕ) : (linearAlgLang k).Congruence (FreeNonUnitalNonAssocAlgebra k S) where
  r p q := p - q ∈ idealPowSubmodule k S i
  iseqv :=
    { refl := fun p ↦ by simpa only [sub_self] using (idealPowSubmodule k S i).zero_mem
      symm := fun {p q} hpq ↦ by
        simpa only [neg_sub] using (idealPowSubmodule k S i).neg_mem hpq
      trans := fun {p q r} hpq hqr ↦ by
        simpa only [sub_add_sub_cancel] using (idealPowSubmodule k S i).add_mem hpq hqr }
  fun_equiv' := fun {n} fn p q hpq ↦ by
    cases fn with
    | zero =>
      simpa only [funMap_linearAlgFn_zero, sub_self] using (idealPowSubmodule k S i).zero_mem
    | neg =>
      simp only [funMap_linearAlgFn_neg]
      rw [show -(p 0) - -(q 0) = -(p 0 - q 0) by abel]
      exact (idealPowSubmodule k S i).neg_mem (hpq 0)
    | smul c =>
      simp only [funMap_linearAlgFn_smul]
      rw [← smul_sub]
      exact (idealPowSubmodule k S i).smul_mem c (hpq 0)
    | add =>
      simp only [funMap_linearAlgFn_add]
      rw [show (p 0 + p 1) - (q 0 + q 1) = (p 0 - q 0) + (p 1 - q 1) by abel]
      exact (idealPowSubmodule k S i).add_mem (hpq 0) (hpq 1)
    | mul =>
      simp only [funMap_linearAlgFn_mul]
      have hdiff : p 0 * p 1 - q 0 * q 1 = (p 0 - q 0) * p 1 + q 0 * (p 1 - q 1) := by
        simp only [sub_mul, mul_sub]
        abel
      rw [hdiff]
      have hp1 : p 1 ∈ idealPowSubmodule k S 1 := (idealPowSubmodule_one k S).symm ▸ trivial
      have hq0 : q 0 ∈ idealPowSubmodule k S 1 := (idealPowSubmodule_one k S).symm ▸ trivial
      exact (idealPowSubmodule k S i).add_mem
        (idealPowSubmodule_anti k S (Nat.le_add_right i 1)
          (mul_mem_idealPowSubmodule k S (hpq 0) hp1))
        (idealPowSubmodule_anti k S (Nat.le_add_left i 1)
          (mul_mem_idealPowSubmodule k S hq0 (hpq 1)))

@[simp, grind =] theorem idealPowCong_rel (i : ℕ) (p q : FreeNonUnitalNonAssocAlgebra k S) :
    idealPowCong k S i p q ↔ p - q ∈ idealPowSubmodule k S i := Iff.rfl

end IdealPowCong

section VerbalIdealPow

variable {k : Type u} [Field k] (φ : RingAut k) (a b : k) (S : Type v)

private lemma idealPowSubmodule_verbal_mul_mem {i : ℕ}
    {p q : FreeNonUnitalNonAssocAlgebra k S}
    (hp : p ∈ idealPowSubmodule k S i) :
    a • (p * q) + b • (q * p) ∈ idealPowSubmodule k S i :=
  have hq : q ∈ idealPowSubmodule k S 1 := (idealPowSubmodule_one k S).symm ▸ trivial
  (idealPowSubmodule k S i).add_mem
    ((idealPowSubmodule k S i).smul_mem a
      (idealPowSubmodule_anti k S (Nat.le_add_right i 1)
        (mul_mem_idealPowSubmodule k S hp hq)))
    ((idealPowSubmodule k S i).smul_mem b
      (idealPowSubmodule_anti k S (Nat.le_add_left i 1)
        (mul_mem_idealPowSubmodule k S hq hp)))

/-- Each power $F^i$ is a two-sided ideal of the derived verbal algebra $F_W^*$ for
`W = linearAlgWordFamily φ a b`. -/
noncomputable def idealPowVerbalTwoSidedIdeal (i : ℕ) :
    let hVA := verbalAlgebra_models_linearAlgWordFamily φ a b
      (H := FreeNonUnitalNonAssocAlgebra k S)
    let _ := nonUnitalNonAssocRingOfModels hVA
    TwoSidedIdeal (VerbalAlgebra (linearAlgWordFamily φ a b)
      (FreeNonUnitalNonAssocAlgebra k S)
      (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S))) :=
  let A := FreeNonUnitalNonAssocAlgebra k S
  let hA := linearAlgVariety_models_ofAlg k A
  let hVA := verbalAlgebra_models_linearAlgWordFamily φ a b (H := A)
  let _ := nonUnitalNonAssocRingOfModels hVA
  let _ := moduleOfModels hVA
  TwoSidedIdeal.mk'
    { p : VerbalAlgebra (linearAlgWordFamily φ a b) A hA | p.ofVerbal ∈ idealPowSubmodule k S i }
    (by
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero default :
          VerbalAlgebra (linearAlgWordFamily φ a b) A hA).ofVerbal ∈ idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .zero, verbalOp_linearAlgWordFamily_zero]
      exact (idealPowSubmodule k S i).zero_mem)
    (fun {p q} hp hq ↦ by
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.add ![p, q] :
          VerbalAlgebra (linearAlgWordFamily φ a b) A hA).ofVerbal ∈ idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .add, verbalOp_linearAlgWordFamily_add]
      exact (idealPowSubmodule k S i).add_mem hp hq)
    (fun {p} hp ↦ by
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg ![p] :
          VerbalAlgebra (linearAlgWordFamily φ a b) A hA).ofVerbal ∈ idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .neg, verbalOp_linearAlgWordFamily_neg]
      exact (idealPowSubmodule k S i).neg_mem hp)
    (fun {p q} hq ↦ by
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul ![p, q] :
          VerbalAlgebra (linearAlgWordFamily φ a b) A hA).ofVerbal ∈ idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .mul, verbalOp_linearAlgWordFamily_mul]
      have hp1 : p.ofVerbal ∈ idealPowSubmodule k S 1 := (idealPowSubmodule_one k S).symm ▸ trivial
      exact (idealPowSubmodule k S i).add_mem
        ((idealPowSubmodule k S i).smul_mem a
          (idealPowSubmodule_anti k S (Nat.le_add_left i 1)
            (mul_mem_idealPowSubmodule k S hp1 hq)))
        ((idealPowSubmodule k S i).smul_mem b
          (idealPowSubmodule_anti k S (Nat.le_add_right i 1)
            (mul_mem_idealPowSubmodule k S hq hp1))))
    (fun {p q} hp ↦ by
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul ![p, q] :
          VerbalAlgebra (linearAlgWordFamily φ a b) A hA).ofVerbal ∈ idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .mul, verbalOp_linearAlgWordFamily_mul]
      exact idealPowSubmodule_verbal_mul_mem a b S hp)

/-- The `(linearAlgLang k)`-congruence on $F_W^*$ induced by the ideal $F^i$. -/
noncomputable def idealPowVerbalCong (i : ℕ) :
    (linearAlgLang k).Congruence
      (VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S))) where
  r p q := p.ofVerbal - q.ofVerbal ∈ idealPowSubmodule k S i
  iseqv :=
    { refl := fun p ↦ by simpa only [sub_self] using (idealPowSubmodule k S i).zero_mem
      symm := fun {p q} hpq ↦ by
        simpa only [neg_sub] using (idealPowSubmodule k S i).neg_mem hpq
      trans := fun {p q r} hpq hqr ↦ by
        simpa only [sub_add_sub_cancel] using (idealPowSubmodule k S i).add_mem hpq hqr }
  fun_equiv' := fun {n} fn p q hpq ↦ by
    let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)
    cases fn with
    | zero =>
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero p).ofVerbal -
          (Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero q).ofVerbal ∈
        idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .zero, verbal_funMap_apply hA .zero,
        verbalOp_linearAlgWordFamily_zero, verbalOp_linearAlgWordFamily_zero, sub_self]
      exact (idealPowSubmodule k S i).zero_mem
    | neg =>
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg p).ofVerbal -
          (Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg q).ofVerbal ∈
        idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .neg, verbal_funMap_apply hA .neg,
        verbalOp_linearAlgWordFamily_neg, verbalOp_linearAlgWordFamily_neg]
      rw [show -(p 0).ofVerbal - -(q 0).ofVerbal = -((p 0).ofVerbal - (q 0).ofVerbal) by abel]
      exact (idealPowSubmodule k S i).neg_mem (hpq 0)
    | smul c =>
      change (Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) p).ofVerbal -
          (Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) q).ofVerbal ∈
        idealPowSubmodule k S i
      rw [verbal_funMap_apply hA (.smul c), verbal_funMap_apply hA (.smul c),
        verbalOp_linearAlgWordFamily_smul, verbalOp_linearAlgWordFamily_smul, ← smul_sub]
      exact (idealPowSubmodule k S i).smul_mem (φ c) (hpq 0)
    | add =>
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.add p).ofVerbal -
          (Structure.funMap (L := linearAlgLang k) LinearAlgFn.add q).ofVerbal ∈
        idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .add, verbal_funMap_apply hA .add,
        verbalOp_linearAlgWordFamily_add, verbalOp_linearAlgWordFamily_add]
      rw [show ((p 0).ofVerbal + (p 1).ofVerbal) - ((q 0).ofVerbal + (q 1).ofVerbal) =
        ((p 0).ofVerbal - (q 0).ofVerbal) + ((p 1).ofVerbal - (q 1).ofVerbal) by abel]
      exact (idealPowSubmodule k S i).add_mem (hpq 0) (hpq 1)
    | mul =>
      change (Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul p).ofVerbal -
          (Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul q).ofVerbal ∈
        idealPowSubmodule k S i
      rw [verbal_funMap_apply hA .mul, verbal_funMap_apply hA .mul,
        verbalOp_linearAlgWordFamily_mul, verbalOp_linearAlgWordFamily_mul]
      have hdiff :
          (a • ((p 0).ofVerbal * (p 1).ofVerbal) + b • ((p 1).ofVerbal * (p 0).ofVerbal)) -
            (a • ((q 0).ofVerbal * (q 1).ofVerbal) + b • ((q 1).ofVerbal * (q 0).ofVerbal)) =
          a • (((p 0).ofVerbal - (q 0).ofVerbal) * (p 1).ofVerbal +
              (q 0).ofVerbal * ((p 1).ofVerbal - (q 1).ofVerbal)) +
            b • (((p 1).ofVerbal - (q 1).ofVerbal) * (p 0).ofVerbal +
              (q 1).ofVerbal * ((p 0).ofVerbal - (q 0).ofVerbal)) := by
        simp only [sub_mul, mul_sub, smul_add, smul_sub]
        abel
      rw [hdiff]
      have hp01 : (p 0).ofVerbal ∈ idealPowSubmodule k S 1 :=
        (idealPowSubmodule_one k S).symm ▸ trivial
      have hp11 : (p 1).ofVerbal ∈ idealPowSubmodule k S 1 :=
        (idealPowSubmodule_one k S).symm ▸ trivial
      have hq01 : (q 0).ofVerbal ∈ idealPowSubmodule k S 1 :=
        (idealPowSubmodule_one k S).symm ▸ trivial
      have hq11 : (q 1).ofVerbal ∈ idealPowSubmodule k S 1 :=
        (idealPowSubmodule_one k S).symm ▸ trivial
      exact (idealPowSubmodule k S i).add_mem
        ((idealPowSubmodule k S i).smul_mem a
          ((idealPowSubmodule k S i).add_mem
            (idealPowSubmodule_anti k S (Nat.le_add_right i 1)
              (mul_mem_idealPowSubmodule k S (hpq 0) hp11))
            (idealPowSubmodule_anti k S (Nat.le_add_left i 1)
              (mul_mem_idealPowSubmodule k S hq01 (hpq 1)))))
        ((idealPowSubmodule k S i).smul_mem b
          ((idealPowSubmodule k S i).add_mem
            (idealPowSubmodule_anti k S (Nat.le_add_right i 1)
              (mul_mem_idealPowSubmodule k S (hpq 1) hp01))
            (idealPowSubmodule_anti k S (Nat.le_add_left i 1)
              (mul_mem_idealPowSubmodule k S hq11 (hpq 0)))))

@[simp, grind =] theorem idealPowVerbalCong_rel (i : ℕ)
    (p q : VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
      (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S))) :
    idealPowVerbalCong φ a b S i p q ↔ p.ofVerbal - q.ofVerbal ∈ idealPowSubmodule k S i :=
  Iff.rfl

/-- Canonical `(linearAlgLang k)`-isomorphism $\sigma_{F(S)} : F(S) \simeq F(S)_W^*$ for
`W = linearAlgWordFamily φ a b` when `a ≠ ±b` and `S` is finite. -/
noncomputable def sigmaLinearAlgEquiv [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    FreeNonUnitalNonAssocAlgebra k S ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)) where
  toEquiv := Equiv.ofBijective (sigmaLinearAlgHom φ a b S)
    (sigmaLinearAlgHom_bijective φ a b hab₁ hab₂)
  map_fun' := (sigmaLinearAlgHom φ a b S).map_fun'
  map_rel' := fun {_} r _ ↦ PEmpty.elim r

@[simp] theorem sigmaLinearAlgEquiv_apply [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    sigmaLinearAlgEquiv φ a b S hab₁ hab₂ p = sigmaLinearAlgHom φ a b S p := rfl

private lemma homogProj_sigmaLinearAlgHom {S : Type v} (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (j : ℕ) (p : FreeNonUnitalNonAssocAlgebra k S) :
    homogProj k S j (sigmaLinearAlgHom φ a b S p).ofVerbal =
      (sigmaLinearAlgHom φ a b S (homogProj k S j p)).ofVerbal := by
  let m := max j (FreeNonUnitalNonAssocAlgebra.degree p)
  have hm_deg : FreeNonUnitalNonAssocAlgebra.degree p ≤ m := le_max_right _ _
  have hp_eq : p = ∑ r ∈ Finset.Icc 1 m, homogProj k S r p :=
    (sum_homogProj_eq k S p m hm_deg).symm
  conv_lhs => rw [hp_eq, sigmaLinearAlgHom_sum, map_sum]
  rcases Nat.lt_trichotomy j 1 with hj0 | hj1 | hj2
  · have hj_eq0 : j = 0 := by omega
    subst hj_eq0
    have h0 : homogProj k S 0 p = 0 := by
      rw [← Submodule.mem_bot (R := k), ← homogSubmodule_zero]
      exact homogProj_mem k S 0 p
    rw [h0, sigmaLinearAlgHom_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hmem : (sigmaLinearAlgHom φ a b S (homogProj k S r p)).ofVerbal ∈
        homogSubmodule k S r :=
      (sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ r).1 _ (homogProj_mem k S r p)
    exact homogProj_of_mem_ne k S (by omega) hmem
  · subst hj1
    have hj_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
    rw [Finset.sum_eq_single 1]
    · exact homogProj_of_mem k S
        ((sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ 1).1 _ (homogProj_mem k S 1 p))
    · intro r _ hr1
      exact homogProj_of_mem_ne k S hr1.symm
        ((sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ r).1 _ (homogProj_mem k S r p))
    · intro hnot; exact absurd hj_mem hnot
  · have hj_mem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_max_left _ _⟩
    rw [Finset.sum_eq_single j]
    · exact homogProj_of_mem k S
        ((sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ j).1 _ (homogProj_mem k S j p))
    · intro r _ hrj
      exact homogProj_of_mem_ne k S hrj.symm
        ((sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ r).1 _ (homogProj_mem k S r p))
    · intro hnot; exact absurd hj_mem hnot

/-- $\sigma_{F(S)}$ preserves every ideal power $F^i$ in both directions. -/
theorem sigmaLinearAlgHom_mem_idealPowSubmodule_iff [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (i : ℕ) (p : FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ idealPowSubmodule k S i ↔
      p ∈ idealPowSubmodule k S i := by
  constructor
  · intro hp w hw
    by_contra hlt
    have hdeg_lt : w.degree < i := Nat.lt_of_not_le hlt
    have hproj0 : homogProj k S w.degree (sigmaLinearAlgHom φ a b S p).ofVerbal = 0 := by
      apply MonoidAlgebra.coeff_inj.mp
      ext u
      rw [homogProj_def, weightProj_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply]
      split_ifs with hu
      · by_contra hne
        have hu_supp := FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
        have hi := hp u hu_supp
        omega
      · rfl
    rw [homogProj_sigmaLinearAlgHom φ a b hab₁ hab₂ w.degree p] at hproj0
    have hzero : homogProj k S w.degree p = 0 := by
      apply (sigmaLinearAlgHom_bijective φ a b (S := S) hab₁ hab₂).1
      apply VerbalAlgebra.ext
      rw [hproj0, sigmaLinearAlgHom_zero]
    have hcoeff := congrArg (fun q : FreeNonUnitalNonAssocAlgebra k S ↦ q.coeff w) hzero
    rw [homogProj_def, weightProj_coeff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hw) hcoeff
  · intro hp
    let m := FreeNonUnitalNonAssocAlgebra.degree p
    have hp_eq : p = ∑ r ∈ Finset.Icc 1 m, homogProj k S r p :=
      (sum_homogProj_eq k S p m le_rfl).symm
    rw [hp_eq, sigmaLinearAlgHom_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hri : i ≤ r
    · have hmem : (sigmaLinearAlgHom φ a b S (homogProj k S r p)).ofVerbal ∈
          homogSubmodule k S r :=
        (sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ r).1 _ (homogProj_mem k S r p)
      exact fun w hw ↦ hri.trans (hmem w hw).symm.le
    · have hproj0 : homogProj k S r p = 0 := by
        apply MonoidAlgebra.coeff_inj.mp
        ext u
        rw [homogProj_def, weightProj_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply]
        split_ifs with hu
        · by_contra hne
          have hu_supp := FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
          have hi := hp u hu_supp
          omega
        · rfl
      rw [hproj0, sigmaLinearAlgHom_zero]
      exact (idealPowSubmodule k S i).zero_mem

/-- Every `(linearAlgLang k)`-isomorphism $c_F : F(S) \simeq F(S)_W^*$ preserves $F^i$. -/
theorem verbalIso_mem_idealPowSubmodule_iff [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (c : FreeNonUnitalNonAssocAlgebra k S ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)))
    (i : ℕ) (p : FreeNonUnitalNonAssocAlgebra k S) :
    (c p).ofVerbal ∈ idealPowSubmodule k S i ↔ p ∈ idealPowSubmodule k S i := by
  let σ := sigmaLinearAlgEquiv φ a b S hab₁ hab₂
  let autLang : FreeNonUnitalNonAssocAlgebra k S ≃[linearAlgLang k]
      FreeNonUnitalNonAssocAlgebra k S := σ.symm.comp c
  let autAlg : FreeNonUnitalNonAssocAlgebra k S ≃ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k S :=
    (nonUnitalAlgEquivEquivLangEquiv (k := k)).symm autLang
  have haut : ∀ q, autAlg q = σ.symm (c q) := fun _ ↦ rfl
  rcases Nat.lt_or_ge i 1 with hi0 | hi1
  · have hi_eq : i = 0 := by omega
    subst hi_eq
    simp [mem_idealPowSubmodule_iff]
  · have hc_eq : c p = σ (autAlg p) := by
      rw [haut]
      exact (σ.apply_symm_apply (c p)).symm
    rw [hc_eq, sigmaLinearAlgEquiv_apply,
      sigmaLinearAlgHom_mem_idealPowSubmodule_iff φ a b S hab₁ hab₂ i (autAlg p)]
    exact equiv_idealPowSubmodule k S autAlg hi1 p

/-- Any `(linearAlgLang k)`-isomorphism $c_F : F(S) \simeq F(S)_W^*$ descends to an
isomorphism $c_i : F(S)/F^i \simeq F(S)_W^*/F^i$ commuting with the natural quotient homomorphisms
$\chi_i$ and $\chi_i^*$. -/
noncomputable def quotIsoOfVerbalIso [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (c : FreeNonUnitalNonAssocAlgebra k S ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)))
    (i : ℕ) :
    (idealPowCong k S i).Quotient ≃[linearAlgLang k]
      (idealPowVerbalCong φ a b S i).Quotient :=
  let fwd : (idealPowCong k S i).Quotient →[linearAlgLang k]
      (idealPowVerbalCong φ a b S i).Quotient :=
    (idealPowCong k S i).lift ((idealPowVerbalCong φ a b S i).quotMk.comp c.toHom) fun p q hpq ↦ by
      apply (idealPowVerbalCong φ a b S i).quotMk_eq_iff.mpr
      change (c p).ofVerbal - (c q).ofVerbal ∈ idealPowSubmodule k S i
      have hcsub : (c p).ofVerbal - (c q).ofVerbal = (c (p - q)).ofVerbal := by
        have hadd : (p - q) + q = p := sub_add_cancel p q
        let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)
        have hfun := congrArg VerbalAlgebra.ofVerbal
          (c.map_fun (LinearAlgFn.add : (linearAlgLang k).Functions 2) ![p - q, q])
        have hlhs : Structure.funMap (L := linearAlgLang k)
            (LinearAlgFn.add : (linearAlgLang k).Functions 2) ![p - q, q] = p := by
          rw [funMap_linearAlgFn_add (![p - q, q])]
          exact hadd
        have hrhs : (Structure.funMap (L := linearAlgLang k)
            (LinearAlgFn.add : (linearAlgLang k).Functions 2) (c ∘ ![p - q, q])).ofVerbal =
            (c (p - q)).ofVerbal + (c q).ofVerbal := by
          rw [verbal_funMap_apply hA .add, verbalOp_linearAlgWordFamily_add]
          rfl
        rw [hlhs, hrhs] at hfun
        exact (eq_sub_of_add_eq hfun.symm).symm
      rw [hcsub]
      exact (verbalIso_mem_idealPowSubmodule_iff φ a b S hab₁ hab₂ c i (p - q)).mpr hpq
  let bwd : (idealPowVerbalCong φ a b S i).Quotient →[linearAlgLang k]
      (idealPowCong k S i).Quotient :=
    (idealPowVerbalCong φ a b S i).lift ((idealPowCong k S i).quotMk.comp c.symm.toHom)
      fun p q hpq ↦ by
      apply (idealPowCong k S i).quotMk_eq_iff.mpr
      change c.symm p - c.symm q ∈ idealPowSubmodule k S i
      rw [← verbalIso_mem_idealPowSubmodule_iff φ a b S hab₁ hab₂ c i]
      have hcsub : (c (c.symm p - c.symm q)).ofVerbal = p.ofVerbal - q.ofVerbal := by
        let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)
        have hneg : (c (-(c.symm q))).ofVerbal = -q.ofVerbal := by
          have h1 := congrArg VerbalAlgebra.ofVerbal
            (c.map_fun (LinearAlgFn.neg : (linearAlgLang k).Functions 1) ![c.symm q])
          have hl : Structure.funMap (L := linearAlgLang k)
              (LinearAlgFn.neg : (linearAlgLang k).Functions 1) ![c.symm q] =
              -(c.symm q) := funMap_linearAlgFn_neg ![c.symm q]
          have hr : (Structure.funMap (L := linearAlgLang k)
              (LinearAlgFn.neg : (linearAlgLang k).Functions 1)
              (c ∘ ![c.symm q])).ofVerbal = -q.ofVerbal := by
            rw [verbal_funMap_apply hA .neg, verbalOp_linearAlgWordFamily_neg]
            change -(c (c.symm q)).ofVerbal = -q.ofVerbal
            rw [c.apply_symm_apply]
          rwa [hl, hr] at h1
        have hadd := congrArg VerbalAlgebra.ofVerbal
          (c.map_fun (LinearAlgFn.add : (linearAlgLang k).Functions 2) ![c.symm p, -(c.symm q)])
        have hl : Structure.funMap (L := linearAlgLang k)
            (LinearAlgFn.add : (linearAlgLang k).Functions 2)
            ![c.symm p, -(c.symm q)] = c.symm p - c.symm q := by
          rw [funMap_linearAlgFn_add (![c.symm p, -(c.symm q)])]
          exact (sub_eq_add_neg _ _).symm
        have hr : (Structure.funMap (L := linearAlgLang k)
            (LinearAlgFn.add : (linearAlgLang k).Functions 2)
            (c ∘ ![c.symm p, -(c.symm q)])).ofVerbal = p.ofVerbal - q.ofVerbal := by
          rw [verbal_funMap_apply hA .add, verbalOp_linearAlgWordFamily_add]
          change (c (c.symm p)).ofVerbal + (c (-(c.symm q))).ofVerbal = p.ofVerbal - q.ofVerbal
          rw [c.apply_symm_apply, hneg, ← sub_eq_add_neg]
        rwa [hl, hr] at hadd
      rw [hcsub]
      exact hpq
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      induction x using Congruence.induction_on with | h p
      change (idealPowCong k S i).quotMk (c.symm (c p)) = (idealPowCong k S i).quotMk p
      rw [c.symm_apply_apply]
    right_inv := fun x ↦ by
      induction x using Congruence.induction_on with | h p
      change (idealPowVerbalCong φ a b S i).quotMk (c (c.symm p)) =
        (idealPowVerbalCong φ a b S i).quotMk p
      rw [c.apply_symm_apply]
    map_fun' := fwd.map_fun'
    map_rel' := fun {_} r _ ↦ PEmpty.elim r }

/-- The induced isomorphism `quotIsoOfVerbalIso` commutes with the canonical quotient maps
$\chi_i : F(S) \to F(S)/F^i$ and $\chi_i^* : F(S)_W^* \to F(S)_W^*/F^i$. -/
theorem quotIsoOfVerbalIso_comm [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (c : FreeNonUnitalNonAssocAlgebra k S ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)))
    (i : ℕ) (p : FreeNonUnitalNonAssocAlgebra k S) :
    quotIsoOfVerbalIso φ a b S hab₁ hab₂ c i ((idealPowCong k S i).quotMk p) =
      (idealPowVerbalCong φ a b S i).quotMk (c p) := by
  simp only [quotIsoOfVerbalIso]
  rfl

/-- Quotient isomorphism $F/F^i \simeq F_W^*/F^i$ induced on an object
`X : FreeAlgObj (linearAlgVariety k)` from an isomorphism $c_X : X \simeq X_W^*$ via
`freeLinearAlgEquiv k X.vars`. -/
noncomputable def quotIsoOfVerbalIsoFreeAlgObj (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (X : FreeAlgObj (linearAlgVariety k))
    (c : X.carrier ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) X.carrier X.models)
    (i : ℕ) :
    (idealPowCong k X.vars i).Quotient ≃[linearAlgLang k]
      (idealPowVerbalCong φ a b X.vars i).Quotient :=
  let eX := freeLinearAlgEquiv k X.vars
  let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k X.vars)
  let eV : VerbalAlgebra (linearAlgWordFamily φ a b) X.carrier X.models ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k X.vars) hA :=
    { toFun := fun z ↦ ⟨eX z.ofVerbal⟩
      invFun := fun z ↦ ⟨eX.symm z.ofVerbal⟩
      left_inv := fun z ↦ VerbalAlgebra.ext (eX.symm_apply_apply z.ofVerbal)
      right_inv := fun z ↦ VerbalAlgebra.ext (eX.apply_symm_apply z.ofVerbal)
      map_fun' := (verbalHom (linearAlgWordFamily φ a b) X.models hA eX.toHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  quotIsoOfVerbalIso φ a b X.vars hab₁ hab₂ ((eV.comp c).comp eX.symm) i

end VerbalIdealPow

/-! ### 2. Proposition 4.1 (`\label{stable_inner}`): Inner Strongly Stable Automorphisms -/

section Proposition41

variable {k : Type u} [Field k] (φ : RingAut k) (a b : k)

private lemma freeNonUnital_eq_sum_support_local {S : Type*}
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p, p.coeff w • MonoidAlgebra.single w 1 := by
  have h : p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
      MonoidAlgebra.single w (p.coeff w) :=
    MonoidAlgebra.coeff_inj.mp
      (by rw [MonoidAlgebra.coeff_sum]; exact (Finsupp.sum_single p.coeff).symm)
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private noncomputable def transportVerbalIso {n : ℕ}
    (c : (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b)
        (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier
        (FreeAlgObj.ofRange (linearAlgVariety k) n).models) :
    FreeNonUnitalNonAssocAlgebra k (Fin n) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k (Fin n))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))) :=
  let eX := freeOfFinEquiv k n
  let X := FreeAlgObj.ofRange (linearAlgVariety k) n
  let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))
  let eV : VerbalAlgebra (linearAlgWordFamily φ a b) X.carrier X.models ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k (Fin n)) hA :=
    { toFun := fun z ↦ ⟨eX z.ofVerbal⟩
      invFun := fun z ↦ ⟨eX.symm z.ofVerbal⟩
      left_inv := fun z ↦ VerbalAlgebra.ext (eX.symm_apply_apply z.ofVerbal)
      right_inv := fun z ↦ VerbalAlgebra.ext (eX.apply_symm_apply z.ofVerbal)
      map_fun' := (verbalHom (linearAlgWordFamily φ a b) X.models hA eX.toHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  (eV.comp c).comp eX.symm

private lemma transportVerbalIso_apply_ofVerbal {n : ℕ}
    (c : (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b)
        (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier
        (FreeAlgObj.ofRange (linearAlgVariety k) n).models)
    (p : FreeNonUnitalNonAssocAlgebra k (Fin n)) :
    (transportVerbalIso φ a b c p).ofVerbal =
      freeOfFinEquiv k n (c ((freeOfFinEquiv k n).symm p)).ofVerbal := rfl

private lemma transportVerbalIso_comm {n : ℕ}
    (c : (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b)
        (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier
        (FreeAlgObj.ofRange (linearAlgVariety k) n).models)
    (hc : ∀ α : FreeAlgObj.ofRange (linearAlgVariety k) n ⟶
        FreeAlgObj.ofRange (linearAlgVariety k) n,
      c.toHom.comp α.hom =
        (verbalHom (linearAlgWordFamily φ a b) _ _ α.hom).comp c.toHom)
    (α : FreeNonUnitalNonAssocAlgebra k (Fin n) →ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k (Fin n))
    (p : FreeNonUnitalNonAssocAlgebra k (Fin n)) :
    (transportVerbalIso φ a b c (α p)).ofVerbal =
      α (transportVerbalIso φ a b c p).ofVerbal := by
  let eX := freeOfFinEquiv k n
  let X := FreeAlgObj.ofRange (linearAlgVariety k) n
  let αLang : X ⟶ X :=
    FreeAlgObj.ofHom (eX.symm.toHom.comp ((nonUnitalAlgHomEquivLangHom α).comp eX.toHom))
  have h1 := DFunLike.congr_fun (hc αLang) (eX.symm p)
  have h2 := congrArg (fun z : VerbalAlgebra (linearAlgWordFamily φ a b) X.carrier X.models ↦
    eX z.ofVerbal) h1
  have hlhs : eX (c.toHom (αLang.hom (eX.symm p))).ofVerbal =
      (transportVerbalIso φ a b c (α p)).ofVerbal := by
    rw [transportVerbalIso_apply_ofVerbal]
    change eX (c (eX.symm (α (eX (eX.symm p))))).ofVerbal = _
    rw [eX.apply_symm_apply]
  have hrhs : eX ((verbalHom (linearAlgWordFamily φ a b) X.models X.models αLang.hom)
      (c.toHom (eX.symm p))).ofVerbal =
      α (transportVerbalIso φ a b c p).ofVerbal := by
    rw [transportVerbalIso_apply_ofVerbal, verbalHom_ofVerbal]
    change eX (eX.symm (α (eX (c (eX.symm p)).ofVerbal))) = _
    rw [eX.apply_symm_apply]
  exact hlhs.symm.trans (h2.trans hrhs)

private lemma verbalIso_fin_smul {n : ℕ}
    (c : FreeNonUnitalNonAssocAlgebra k (Fin n) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k (Fin n))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))))
    (lam : k) (p : FreeNonUnitalNonAssocAlgebra k (Fin n)) :
    (c (lam • p)).ofVerbal = φ lam • (c p).ofVerbal := by
  let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))
  have h := congrArg VerbalAlgebra.ofVerbal
    (c.map_fun (LinearAlgFn.smul lam : (linearAlgLang k).Functions 1) ![p])
  rw [funMap_linearAlgFn_smul lam ![p], verbal_funMap_apply hA (.smul lam),
    verbalOp_linearAlgWordFamily_smul] at h
  exact h

private lemma verbalIso_fin_mul {n : ℕ}
    (c : FreeNonUnitalNonAssocAlgebra k (Fin n) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k (Fin n))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))))
    (p q : FreeNonUnitalNonAssocAlgebra k (Fin n)) :
    (c (p * q)).ofVerbal =
      a • ((c p).ofVerbal * (c q).ofVerbal) + b • ((c q).ofVerbal * (c p).ofVerbal) := by
  let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin n))
  have h := congrArg VerbalAlgebra.ofVerbal
    (c.map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![p, q])
  rw [funMap_linearAlgFn_mul ![p, q], verbal_funMap_apply hA .mul,
    verbalOp_linearAlgWordFamily_mul] at h
  exact h

private lemma coeff_of_idealPowTwo {S : Type*} {f : FreeNonUnitalNonAssocAlgebra k S}
    (hf : f ∈ idealPowSubmodule k S 2) (x : S) : f.coeff (FreeMagma.of x) = 0 := by
  by_contra hne
  have hdeg := hf (FreeMagma.of x) (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne)
  simp at hdeg

private lemma coeff_degTwo_idealPowThree {S : Type*} {f : FreeNonUnitalNonAssocAlgebra k S}
    (hf : f ∈ idealPowSubmodule k S 3) (x y : S) :
    f.coeff (FreeMagma.of x * FreeMagma.of y) = 0 := by
  by_contra hne
  have hdeg := hf (FreeMagma.of x * FreeMagma.of y)
    (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne)
  simp [FreeMagma.degree_mul] at hdeg

private lemma sub_linPart_fin1_mem_idealPowTwo (p : FreeNonUnitalNonAssocAlgebra k (Fin 1)) :
    p - p.coeff (FreeMagma.of 0) • FreeNonUnitalNonAssocAlgebra.of k 0 ∈
      idealPowSubmodule k (Fin 1) 2 := by
  intro w hw
  cases w with
  | of s =>
    fin_cases s
    exfalso
    apply FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hw
    simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single]
  | mul w₁ w₂ =>
    have h1 := w₁.degree_pos
    have h2 := w₂.degree_pos
    change 2 ≤ (w₁ * w₂).degree
    rw [FreeMagma.degree_mul]
    omega

private lemma sub_linPart_fin2_mem_idealPowTwo (p : FreeNonUnitalNonAssocAlgebra k (Fin 2)) :
    p - (p.coeff (FreeMagma.of 0) • FreeNonUnitalNonAssocAlgebra.of k 0 +
        p.coeff (FreeMagma.of 1) • FreeNonUnitalNonAssocAlgebra.of k 1) ∈
      idealPowSubmodule k (Fin 2) 2 := by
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

private lemma verbalOp_linearAlgWordFamily_ofModels
    {H : Type u} [str : (linearAlgLang k).Structure H] (hH : (linearAlgVariety k).Models H)
    {n : ℕ} (ω : LinearAlgFn k n) (x : Fin n → H) :
    let _ := nonUnitalNonAssocRingOfModels hH
    let _ := moduleOfModels hH
    verbalOp (linearAlgWordFamily (1 : RingAut k) a 0 ω) hH x =
      match n, ω with
      | _, .zero => 0
      | _, .neg => -(x 0)
      | _, .smul c => c • x 0
      | _, .add => x 0 + x 1
      | _, .mul => a • (x 0 * x 1) := by
  let _ := nonUnitalNonAssocRingOfModels hH
  let _ := moduleOfModels hH
  let _ := isScalarTowerOfModels hH
  let _ := smulCommClassOfModels hH
  have hstr : linearAlgStructureOfAlg k H = str := linearAlgStructureOfAlg_ofModels hH
  suffices hgen : ∀ (s : (linearAlgLang k).Structure H) (hs : linearAlgStructureOfAlg k H = s)
      (hsH : @Variety.Models (linearAlgLang k) (linearAlgVariety k) H s),
      @verbalOp (linearAlgLang k) (linearAlgVariety k) n
        (linearAlgWordFamily (1 : RingAut k) a 0 ω) H s hsH x =
        match n, ω with
        | _, .zero => 0
        | _, .neg => -(x 0)
        | _, .smul c => c • x 0
        | _, .add => x 0 + x 1
        | _, .mul => a • (x 0 * x 1) from
    hgen str hstr hH
  rintro _ rfl hsH
  have hmod_eq : hsH = linearAlgVariety_models_ofAlg k H := Subsingleton.elim _ _
  rw [hmod_eq]
  cases ω with
  | zero => exact verbalOp_linearAlgWordFamily_zero (1 : RingAut k) a 0 x
  | neg => exact verbalOp_linearAlgWordFamily_neg (1 : RingAut k) a 0 x
  | smul c => simpa using verbalOp_linearAlgWordFamily_smul (1 : RingAut k) a 0 c x
  | add => exact verbalOp_linearAlgWordFamily_add (1 : RingAut k) a 0 x
  | mul => simpa using verbalOp_linearAlgWordFamily_mul (1 : RingAut k) a 0 x

private lemma isInnerAut_linearAlgWordFamily_phi_eq_one (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (c₁ : FreeNonUnitalNonAssocAlgebra k (Fin 1) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k (Fin 1))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 1))))
    (hc_comm : ∀ (α : FreeNonUnitalNonAssocAlgebra k (Fin 1) →ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k (Fin 1)) (p : FreeNonUnitalNonAssocAlgebra k (Fin 1)),
      (c₁ (α p)).ofVerbal = α (c₁ p).ofVerbal) :
    φ = 1 := by
  let x : FreeNonUnitalNonAssocAlgebra k (Fin 1) := FreeNonUnitalNonAssocAlgebra.of k 0
  let μ : k := (c₁ x).ofVerbal.coeff (FreeMagma.of 0)
  have hx_not_mem : x ∉ idealPowSubmodule k (Fin 1) 2 := by
    intro hx
    have h0 := coeff_of_idealPowTwo hx (0 : Fin 1)
    have h1 : x.coeff (FreeMagma.of 0) = 1 := by
      simp [x, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single]
    rw [h1] at h0
    exact one_ne_zero h0
  have hcx_not_mem : (c₁ x).ofVerbal ∉ idealPowSubmodule k (Fin 1) 2 := by
    rw [verbalIso_mem_idealPowSubmodule_iff φ a b (Fin 1) hab₁ hab₂ c₁ 2 x]
    exact hx_not_mem
  have hμ_ne : μ ≠ 0 := by
    intro hμ0
    apply hcx_not_mem
    have hf2 := sub_linPart_fin1_mem_idealPowTwo (c₁ x).ofVerbal
    change (c₁ x).ofVerbal - μ • x ∈ idealPowSubmodule k (Fin 1) 2 at hf2
    rwa [hμ0, zero_smul, sub_zero] at hf2
  apply RingEquiv.ext
  intro lam
  let α : FreeNonUnitalNonAssocAlgebra k (Fin 1) →ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k (Fin 1) :=
    FreeNonUnitalNonAssocAlgebra.lift k fun _ ↦ lam • x
  have hcom := hc_comm α x
  have hαx : α x = lam • x := by simp [α, x]
  have hlhs : (c₁ (α x)).ofVerbal = φ lam • (c₁ x).ofVerbal := by
    rw [hαx]
    exact verbalIso_fin_smul φ a b c₁ lam x
  have hf2 : (c₁ x).ofVerbal - μ • x ∈ idealPowSubmodule k (Fin 1) 2 :=
    sub_linPart_fin1_mem_idealPowTwo (c₁ x).ofVerbal
  have hαf2 := map_idealPowSubmodule k (Fin 1) α (by omega) hf2
  have hα_eq : α (c₁ x).ofVerbal - (μ * lam) • x ∈ idealPowSubmodule k (Fin 1) 2 := by
    have hsub : α (c₁ x).ofVerbal - (μ * lam) • x = α ((c₁ x).ofVerbal - μ • x) := by
      rw [map_sub, map_smul, hαx, smul_smul]
    rw [hsub]
    exact hαf2
  have hcoeff_lhs := congrArg (fun p : FreeNonUnitalNonAssocAlgebra k (Fin 1) ↦
    p.coeff (FreeMagma.of 0)) hcom
  rw [hlhs] at hcoeff_lhs
  have hrhs_coeff : (α (c₁ x).ofVerbal).coeff (FreeMagma.of 0) = μ * lam := by
    have h0 := coeff_of_idealPowTwo hα_eq (0 : Fin 1)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
    simpa [x, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single] using h0
  have hlhs_coeff : (φ lam • (c₁ x).ofVerbal).coeff (FreeMagma.of 0) = φ lam * μ := by
    simp [μ]
  rw [hlhs_coeff, hrhs_coeff, mul_comm μ lam] at hcoeff_lhs
  exact mul_right_cancel₀ hμ_ne hcoeff_lhs

private lemma isInnerAut_linearAlgWordFamily_diag_zero (a b : k)
    (c₂ : FreeNonUnitalNonAssocAlgebra k (Fin 2) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily (1 : RingAut k) a b)
        (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))))
    (hc_comm : ∀ (α : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k (Fin 2)) (p : FreeNonUnitalNonAssocAlgebra k (Fin 2)),
      (c₂ (α p)).ofVerbal = α (c₂ p).ofVerbal) :
    (c₂ (FreeNonUnitalNonAssocAlgebra.of k 0)).ofVerbal.coeff (FreeMagma.of 1) = 0 ∧
      (c₂ (FreeNonUnitalNonAssocAlgebra.of k 1)).ofVerbal.coeff (FreeMagma.of 0) = 0 ∧
      (c₂ (FreeNonUnitalNonAssocAlgebra.of k 1)).ofVerbal.coeff (FreeMagma.of 1) =
        (c₂ (FreeNonUnitalNonAssocAlgebra.of k 0)).ofVerbal.coeff (FreeMagma.of 0) := by
  let x₀ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 0
  let x₁ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 1
  let lam : k := (c₂ x₀).ofVerbal.coeff (FreeMagma.of 0)
  have hne01 : FreeMagma.of (0 : Fin 2) ≠ FreeMagma.of 1 := fun h ↦ by cases h
  have hdiag : (c₂ x₀).ofVerbal.coeff (FreeMagma.of 1) = 0 ∧
      (c₂ x₁).ofVerbal.coeff (FreeMagma.of 0) = 0 := by
    let α₁ : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k (Fin 2) :=
      FreeNonUnitalNonAssocAlgebra.lift k ![x₀, 0]
    have hcom0 := hc_comm α₁ x₀
    have hcom1 := hc_comm α₁ x₁
    have hαx₀ : α₁ x₀ = x₀ := by simp [α₁, x₀]
    have hαx₁ : α₁ x₁ = 0 := by simp [α₁, x₁]
    rw [hαx₀] at hcom0
    have hc00 : (c₂ 0).ofVerbal = 0 := by
      let hA := linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))
      have h := congrArg VerbalAlgebra.ofVerbal
        (c₂.map_fun (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default)
      rw [funMap_linearAlgFn_zero default, verbal_funMap_apply hA .zero,
        verbalOp_linearAlgWordFamily_zero] at h
      exact h
    rw [hαx₁, hc00] at hcom1
    have hαsub0 := map_idealPowSubmodule k (Fin 2) α₁ (by omega)
      (sub_linPart_fin2_mem_idealPowTwo (c₂ x₀).ofVerbal)
    have hαsub1 := map_idealPowSubmodule k (Fin 2) α₁ (by omega)
      (sub_linPart_fin2_mem_idealPowTwo (c₂ x₁).ofVerbal)
    rw [map_sub, map_add, map_smul, map_smul, hαx₀, hαx₁, smul_zero, add_zero, ← hcom0] at hαsub0
    rw [map_sub, map_add, map_smul, map_smul, hαx₀, hαx₁, smul_zero, add_zero, ← hcom1] at hαsub1
    have hc0 := coeff_of_idealPowTwo hαsub0 (1 : Fin 2)
    have hc1 := coeff_of_idealPowTwo hαsub1 (0 : Fin 2)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hc0 hc1
    have h10 : ((c₂ x₀).ofVerbal.coeff (FreeMagma.of 0) • x₀).coeff (FreeMagma.of 1) = 0 := by
      simp [x₀, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single, hne01]
    rw [h10] at hc0
    have h00 : ((c₂ x₁).ofVerbal.coeff (FreeMagma.of 0) • x₀).coeff (FreeMagma.of 0) =
        (c₂ x₁).ofVerbal.coeff (FreeMagma.of 0) := by
      simp [x₀, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single]
    rw [h00, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc1
    exact ⟨hc0, hc1.symm⟩
  have heq_lam : (c₂ x₁).ofVerbal.coeff (FreeMagma.of 1) = lam := by
    let α₂ : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k (Fin 2) :=
      FreeNonUnitalNonAssocAlgebra.lift k ![x₁, 0]
    have hcom := hc_comm α₂ x₀
    have hαx₀ : α₂ x₀ = x₁ := by simp [α₂, x₀]
    rw [hαx₀] at hcom
    have hsub0 : (c₂ x₀).ofVerbal - lam • x₀ ∈ idealPowSubmodule k (Fin 2) 2 := by
      have h := sub_linPart_fin2_mem_idealPowTwo (c₂ x₀).ofVerbal
      rwa [hdiag.1, zero_smul, add_zero] at h
    have hαsub0 := map_idealPowSubmodule k (Fin 2) α₂ (by omega) hsub0
    rw [map_sub, map_smul, hαx₀, ← hcom] at hαsub0
    have hc := coeff_of_idealPowTwo hαsub0 (1 : Fin 2)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hc
    have h11 : (lam • x₁).coeff (FreeMagma.of 1) = lam := by
      simp [x₁, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single]
    rw [h11] at hc
    exact hc
  exact ⟨hdiag.1, hdiag.2, heq_lam⟩

private lemma lift_x0_mul_x1_mem_idealPowThree
    (f₀ : FreeNonUnitalNonAssocAlgebra k (Fin 2)) (hf₀ : f₀ ∈ idealPowSubmodule k (Fin 2) 2) :
    FreeNonUnitalNonAssocAlgebra.lift k
        ![FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1, 0] f₀ ∈
      idealPowSubmodule k (Fin 2) 3 := by
  let x₀ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 0
  let x₁ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 1
  let α₃ : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k (Fin 2) :=
    FreeNonUnitalNonAssocAlgebra.lift k ![x₀ * x₁, 0]
  have hα₃_deg2 : ∀ p, α₃ p ∈ idealPowSubmodule k (Fin 2) 2 := by
    intro p
    have hα_of : ∀ s : Fin 2, α₃ (FreeNonUnitalNonAssocAlgebra.of k s) ∈
        idealPowSubmodule k (Fin 2) 2 := fun s ↦ by
      simp only [α₃, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
      fin_cases s
      · change x₀ * x₁ ∈ idealPowSubmodule k (Fin 2) 2
        exact mul_mem_idealPowSubmodule k (Fin 2)
          (fun w _ ↦ w.degree_pos) (fun w _ ↦ w.degree_pos)
      · exact (idealPowSubmodule k (Fin 2) 2).zero_mem
    have hα_single : ∀ w : FreeMagma (Fin 2),
        α₃ (MonoidAlgebra.single w 1) ∈ idealPowSubmodule k (Fin 2) 2 := fun w ↦ by
      induction w with
      | ih1 s => exact hα_of s
      | ih2 w₁ w₂ _ ih₂ =>
        have hmul : (MonoidAlgebra.single (w₁ * w₂) (1 : k) :
            FreeNonUnitalNonAssocAlgebra k (Fin 2)) =
            MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [hmul, map_mul]
        have hmem1 : α₃ (MonoidAlgebra.single w₁ 1) ∈ idealPowSubmodule k (Fin 2) 1 :=
          (idealPowSubmodule_one k (Fin 2)).symm ▸ trivial
        exact idealPowSubmodule_anti k (Fin 2) (by omega)
          (mul_mem_idealPowSubmodule k (Fin 2) hmem1 ih₂)
    rw [freeNonUnital_eq_sum_support_local p, map_sum]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [map_smul]
    exact (idealPowSubmodule k (Fin 2) 2).smul_mem _ (hα_single w)
  change α₃ f₀ ∈ idealPowSubmodule k (Fin 2) 3
  rw [freeNonUnital_eq_sum_support_local f₀, map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdeg := hf₀ w hw
  cases w with
  | of s => simp at hdeg
  | mul w₁ w₂ =>
    have hmul : (MonoidAlgebra.single (w₁ * w₂) (1 : k) :
        FreeNonUnitalNonAssocAlgebra k (Fin 2)) =
        MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [show FreeMagma.mul w₁ w₂ = w₁ * w₂ from rfl, hmul, map_mul]
    exact idealPowSubmodule_anti k (Fin 2) (by omega)
      (mul_mem_idealPowSubmodule k (Fin 2)
        (hα₃_deg2 (MonoidAlgebra.single w₁ 1))
        (hα₃_deg2 (MonoidAlgebra.single w₂ 1)))

private lemma isInnerAut_linearAlgWordFamily_b_eq_zero (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    (c₂ : FreeNonUnitalNonAssocAlgebra k (Fin 2) ≃[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily (1 : RingAut k) a b)
        (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))))
    (hc_comm : ∀ (α : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k (Fin 2)) (p : FreeNonUnitalNonAssocAlgebra k (Fin 2)),
      (c₂ (α p)).ofVerbal = α (c₂ p).ofVerbal) :
    b = 0 := by
  let x₀ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 0
  let x₁ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := FreeNonUnitalNonAssocAlgebra.of k 1
  let lam : k := (c₂ x₀).ofVerbal.coeff (FreeMagma.of 0)
  obtain ⟨hdiag0, hdiag1, heq_lam⟩ := isInnerAut_linearAlgWordFamily_diag_zero a b c₂ hc_comm
  have hx₀_not_mem : x₀ ∉ idealPowSubmodule k (Fin 2) 2 := by
    intro hx
    have h0 := coeff_of_idealPowTwo hx (0 : Fin 2)
    have h1 : x₀.coeff (FreeMagma.of 0) = 1 := by
      simp [x₀, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single]
    rw [h1] at h0
    exact one_ne_zero h0
  have hcx₀_not_mem : (c₂ x₀).ofVerbal ∉ idealPowSubmodule k (Fin 2) 2 := by
    rw [verbalIso_mem_idealPowSubmodule_iff (1 : RingAut k) a b (Fin 2) hab₁ hab₂ c₂ 2 x₀]
    exact hx₀_not_mem
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    apply hcx₀_not_mem
    have h := sub_linPart_fin2_mem_idealPowTwo (c₂ x₀).ofVerbal
    change (c₂ x₀).ofVerbal - (lam • x₀ +
      (c₂ x₀).ofVerbal.coeff (FreeMagma.of 1) • x₁) ∈ idealPowSubmodule k (Fin 2) 2 at h
    rwa [hlam0, hdiag0, zero_smul, zero_smul, add_zero, sub_zero] at h
  let f₀ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := (c₂ x₀).ofVerbal - lam • x₀
  let f₁ : FreeNonUnitalNonAssocAlgebra k (Fin 2) := (c₂ x₁).ofVerbal - lam • x₁
  have hf₀_mem : f₀ ∈ idealPowSubmodule k (Fin 2) 2 := by
    have h := sub_linPart_fin2_mem_idealPowTwo (c₂ x₀).ofVerbal
    rwa [hdiag0, zero_smul, add_zero] at h
  have hf₁_mem : f₁ ∈ idealPowSubmodule k (Fin 2) 2 := by
    have h := sub_linPart_fin2_mem_idealPowTwo (c₂ x₁).ofVerbal
    rwa [hdiag1, heq_lam, zero_smul, zero_add] at h
  let α₃ : FreeNonUnitalNonAssocAlgebra k (Fin 2) →ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k (Fin 2) :=
    FreeNonUnitalNonAssocAlgebra.lift k ![x₀ * x₁, 0]
  have hαx₀ : α₃ x₀ = x₀ * x₁ := by simp [α₃, x₀]
  have hα₃_f₀ : α₃ f₀ ∈ idealPowSubmodule k (Fin 2) 3 :=
    lift_x0_mul_x1_mem_idealPowThree f₀ hf₀_mem
  have hc_prod : (c₂ (x₀ * x₁)).ofVerbal =
      a • ((c₂ x₀).ofVerbal * (c₂ x₁).ofVerbal) +
      b • ((c₂ x₁).ofVerbal * (c₂ x₀).ofVerbal) :=
    verbalIso_fin_mul (1 : RingAut k) a b c₂ x₀ x₁
  have hcom := hc_comm α₃ x₀
  rw [hαx₀] at hcom
  have hc0_eq : (c₂ x₀).ofVerbal = lam • x₀ + f₀ := (add_sub_cancel _ _).symm
  have hc1_eq : (c₂ x₁).ofVerbal = lam • x₁ + f₁ := (add_sub_cancel _ _).symm
  have hrem : (c₂ (x₀ * x₁)).ofVerbal -
      (a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀))) ∈
      idealPowSubmodule k (Fin 2) 3 := by
    have hx₀1 : lam • x₀ ∈ idealPowSubmodule k (Fin 2) 1 := fun u _ ↦ u.degree_pos
    have hx₁1 : lam • x₁ ∈ idealPowSubmodule k (Fin 2) 1 := fun u _ ↦ u.degree_pos
    have hmul01 : (c₂ x₀).ofVerbal * (c₂ x₁).ofVerbal - (lam • x₀) * (lam • x₁) ∈
        idealPowSubmodule k (Fin 2) 3 := by
      rw [hc0_eq, hc1_eq]
      have h : (lam • x₀ + f₀) * (lam • x₁ + f₁) - (lam • x₀) * (lam • x₁) =
          (lam • x₀) * f₁ + f₀ * (lam • x₁) + f₀ * f₁ := by
        simp only [add_mul, mul_add]
        abel
      rw [h]
      exact (idealPowSubmodule k (Fin 2) 3).add_mem
        ((idealPowSubmodule k (Fin 2) 3).add_mem
          (mul_mem_idealPowSubmodule k (Fin 2) hx₀1 hf₁_mem)
          (mul_mem_idealPowSubmodule k (Fin 2) hf₀_mem hx₁1))
        (idealPowSubmodule_anti k (Fin 2) (by omega)
          (mul_mem_idealPowSubmodule k (Fin 2) hf₀_mem hf₁_mem))
    have hmul10 : (c₂ x₁).ofVerbal * (c₂ x₀).ofVerbal - (lam • x₁) * (lam • x₀) ∈
        idealPowSubmodule k (Fin 2) 3 := by
      rw [hc0_eq, hc1_eq]
      have h : (lam • x₁ + f₁) * (lam • x₀ + f₀) - (lam • x₁) * (lam • x₀) =
          (lam • x₁) * f₀ + f₁ * (lam • x₀) + f₁ * f₀ := by
        simp only [add_mul, mul_add]
        abel
      rw [h]
      exact (idealPowSubmodule k (Fin 2) 3).add_mem
        ((idealPowSubmodule k (Fin 2) 3).add_mem
          (mul_mem_idealPowSubmodule k (Fin 2) hx₁1 hf₀_mem)
          (mul_mem_idealPowSubmodule k (Fin 2) hf₁_mem hx₀1))
        (idealPowSubmodule_anti k (Fin 2) (by omega)
          (mul_mem_idealPowSubmodule k (Fin 2) hf₁_mem hf₀_mem))
    rw [hc_prod]
    have h : (a • ((c₂ x₀).ofVerbal * (c₂ x₁).ofVerbal) +
          b • ((c₂ x₁).ofVerbal * (c₂ x₀).ofVerbal)) -
        (a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀))) =
        a • ((c₂ x₀).ofVerbal * (c₂ x₁).ofVerbal - (lam • x₀) * (lam • x₁)) +
        b • ((c₂ x₁).ofVerbal * (c₂ x₀).ofVerbal - (lam • x₁) * (lam • x₀)) := by
      simp only [smul_sub]; abel
    rw [h]
    exact (idealPowSubmodule k (Fin 2) 3).add_mem
      ((idealPowSubmodule k (Fin 2) 3).smul_mem a hmul01)
      ((idealPowSubmodule k (Fin 2) 3).smul_mem b hmul10)
  have hrhs_rem : α₃ (c₂ x₀).ofVerbal - lam • (x₀ * x₁) ∈ idealPowSubmodule k (Fin 2) 3 := by
    have h : α₃ (c₂ x₀).ofVerbal - lam • (x₀ * x₁) = α₃ f₀ := by
      rw [hc0_eq, map_add, map_smul, hαx₀, add_sub_cancel_left]
    rw [h]
    exact hα₃_f₀
  have hdiff_mod3 : (a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀))) -
      lam • (x₀ * x₁) ∈ idealPowSubmodule k (Fin 2) 3 := by
    have h : (a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀))) -
        lam • (x₀ * x₁) =
        (α₃ (c₂ x₀).ofVerbal - lam • (x₀ * x₁)) -
          ((c₂ (x₀ * x₁)).ofVerbal -
            (a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀)))) := by
      rw [hcom]; abel
    rw [h]
    exact (idealPowSubmodule k (Fin 2) 3).sub_mem hrhs_rem hrem
  have hc10 := coeff_degTwo_idealPowThree hdiff_mod3 (1 : Fin 2) 0
  have hne10 : (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) ≠
      (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0) := by
    intro h; injection h with h0; cases h0
  have h10 : ((a • ((lam • x₀) * (lam • x₁)) + b • ((lam • x₁) * (lam • x₀))) -
        lam • (x₀ * x₁)).coeff (FreeMagma.of 1 * FreeMagma.of 0) =
      b * (lam * lam) := by
    simp [x₀, x₁, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, hne10]
  rw [h10] at hc10
  exact (mul_eq_zero.mp hc10).resolve_right (mul_ne_zero hlam_ne hlam_ne)

private lemma isInnerAut_of_linearAlgWordFamily_one_zero (a : k) (ha0 : a ≠ 0) :
    IsInnerAut ((stronglyStableEquivWordFamily (linearAlgVariety k)).symm
      ⟨linearAlgWordFamily (1 : RingAut k) a 0,
        isAdmissibleWordFamily_linearAlgWordFamily (1 : RingAut k) a 0
          (by simpa using ha0) (by simpa using ha0)⟩).1 := by
  let W : WordFamily (linearAlgVariety k) := linearAlgWordFamily (1 : RingAut k) a 0
  have hW : IsAdmissibleWordFamily W :=
    isAdmissibleWordFamily_linearAlgWordFamily (1 : RingAut k) a 0
      (by simpa using ha0) (by simpa using ha0)
  rw [isInnerAut_stronglyStable_iff hW]
  let hF_iso : ∀ F : FreeAlgObj (linearAlgVariety k),
      F.carrier ≃[linearAlgLang k] VerbalAlgebra W F.carrier F.models := fun F ↦
    let _ := nonUnitalNonAssocRingOfModels F.models
    let _ := moduleOfModels F.models
    let _ := isScalarTowerOfModels F.models
    let _ := smulCommClassOfModels F.models
    { toFun := fun x ↦ ⟨a⁻¹ • x⟩
      invFun := fun x ↦ a • x.ofVerbal
      left_inv := fun x ↦ by simp [smul_smul, mul_inv_cancel₀ ha0]
      right_inv := fun x ↦ VerbalAlgebra.ext (by simp [smul_smul, inv_mul_cancel₀ ha0])
      map_fun' := fun {n} fn x ↦ VerbalAlgebra.ext <| by
        let _ := nonUnitalNonAssocRingOfModels F.models
        let _ := moduleOfModels F.models
        let _ := isScalarTowerOfModels F.models
        let _ := smulCommClassOfModels F.models
        change a⁻¹ • Structure.funMap (L := linearAlgLang k) (fn : LinearAlgFn k n) x =
          (Structure.funMap (L := linearAlgLang k) (fn : LinearAlgFn k n)
            fun i ↦ (⟨a⁻¹ • x i⟩ : VerbalAlgebra W F.carrier F.models)).ofVerbal
        rw [VerbalAlgebra.funMap_apply F.models fn]
        have hvo := verbalOp_linearAlgWordFamily_ofModels a F.models (fn : LinearAlgFn k n)
          (fun i ↦ a⁻¹ • x i)
        cases fn with
        | zero =>
          dsimp only at hvo
          rw [hvo]
          change a⁻¹ • (0 : F.carrier) = 0
          rw [smul_zero]
        | neg =>
          dsimp only at hvo
          rw [hvo]
          change a⁻¹ • -(x 0) = -(a⁻¹ • x 0)
          rw [smul_neg]
        | smul c =>
          dsimp only at hvo
          rw [hvo]
          change a⁻¹ • (c • x 0) = c • (a⁻¹ • x 0)
          rw [smul_comm]
        | add =>
          dsimp only at hvo
          rw [hvo]
          change a⁻¹ • (x 0 + x 1) = a⁻¹ • x 0 + a⁻¹ • x 1
          rw [smul_add]
        | mul =>
          dsimp only at hvo
          rw [hvo]
          change a⁻¹ • (x 0 * x 1) = a • ((a⁻¹ • x 0) * (a⁻¹ • x 1))
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
            mul_inv_cancel₀ ha0, one_mul]
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  refine ⟨hF_iso, fun {D F} α ↦ ?_⟩
  apply Hom.ext
  intro d
  apply VerbalAlgebra.ext
  let _ := nonUnitalNonAssocRingOfModels D.models
  let _ := moduleOfModels D.models
  let _ := nonUnitalNonAssocRingOfModels F.models
  let _ := moduleOfModels F.models
  have hsm : α.hom (Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.smul a⁻¹ : (linearAlgLang k).Functions 1) ![d]) =
      Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.smul a⁻¹ : (linearAlgLang k).Functions 1) (α.hom ∘ ![d]) :=
    α.hom.map_fun (LinearAlgFn.smul a⁻¹ : (linearAlgLang k).Functions 1) ![d]
  have hcomp : (α.hom ∘ ![d] : Fin 1 → F.carrier) = ![α.hom d] := by
    ext i
    fin_cases i
    rfl
  rw [hcomp] at hsm
  change a⁻¹ • α.hom d = α.hom (a⁻¹ • d)
  exact hsm.symm

/-- Over any field `k`, the strongly stable automorphism corresponding to
`linearAlgWordFamily φ a b` (`a ≠ b`, `a ≠ -b`) is inner if and only if `φ = 1` and `b = 0`. -/
theorem isInnerAut_linearAlgWordFamily_iff (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    IsInnerAut ((stronglyStableEquivWordFamily (linearAlgVariety k)).symm
      ⟨linearAlgWordFamily φ a b,
        isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂⟩).1 ↔
      φ = 1 ∧ b = 0 := by
  let W : WordFamily (linearAlgVariety k) := linearAlgWordFamily φ a b
  have hW : IsAdmissibleWordFamily W := isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂
  constructor
  · intro hinner
    rw [isInnerAut_stronglyStable_iff hW] at hinner
    obtain ⟨c, hc⟩ := hinner
    have hc_comm : ∀ (n : ℕ) (α : FreeNonUnitalNonAssocAlgebra k (Fin n) →ₙₐ[k]
          FreeNonUnitalNonAssocAlgebra k (Fin n)) (p : FreeNonUnitalNonAssocAlgebra k (Fin n)),
        (transportVerbalIso φ a b (c (FreeAlgObj.ofRange (linearAlgVariety k) n)) (α p)).ofVerbal =
          α (transportVerbalIso φ a b (c (FreeAlgObj.ofRange (linearAlgVariety k) n)) p).ofVerbal :=
      fun n α p ↦ transportVerbalIso_comm φ a b _ (fun β ↦ hc β) α p
    have hφ : φ = 1 :=
      isInnerAut_linearAlgWordFamily_phi_eq_one φ a b hab₁ hab₂
        (transportVerbalIso φ a b (c (FreeAlgObj.ofRange (linearAlgVariety k) 1))) (hc_comm 1)
    refine ⟨hφ, ?_⟩
    subst hφ
    exact isInnerAut_linearAlgWordFamily_b_eq_zero a b hab₁ hab₂
      (transportVerbalIso (1 : RingAut k) a b (c (FreeAlgObj.ofRange (linearAlgVariety k) 2)))
      (hc_comm 2)
  · rintro ⟨rfl, rfl⟩
    exact isInnerAut_of_linearAlgWordFamily_one_zero a (by simpa using hab₁)

private lemma admissibleIso_linearAlgWordFamily_ofRange_eval
    (hab₁ : a ≠ b) (hab₂ : a ≠ -b) (n : ℕ)
    (u : (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier) :
    freeOfFinEquiv k n
        (admissibleIso (isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂)
          (FreeAlgObj.ofRange (linearAlgVariety k) n) u).ofVerbal =
      (sigmaLinearAlgHom φ a b (Fin n) (freeOfFinEquiv k n u)).ofVerbal := by
  let V := linearAlgVariety k
  let W : WordFamily (linearAlgVariety k) := linearAlgWordFamily φ a b
  let eX := freeOfFinEquiv k n
  let A := FreeNonUnitalNonAssocAlgebra k (Fin n)
  let hA := linearAlgVariety_models_ofAlg k A
  let σA : A ≃[linearAlgLang k] VerbalAlgebra W A hA :=
    sigmaLinearAlgEquiv φ a b (Fin n) hab₁ hab₂
  let eV : VerbalAlgebra W (FreeAlgObj.ofRange V n).carrier
      (FreeAlgObj.ofRange V n).models ≃[linearAlgLang k] VerbalAlgebra W A hA :=
    { toFun := fun z ↦ ⟨eX z.ofVerbal⟩
      invFun := fun z ↦ ⟨eX.symm z.ofVerbal⟩
      left_inv := fun z ↦ VerbalAlgebra.ext (eX.symm_apply_apply z.ofVerbal)
      right_inv := fun z ↦ VerbalAlgebra.ext (eX.apply_symm_apply z.ofVerbal)
      map_fun' := (verbalHom W (FreeAlgObj.ofRange V n).models hA eX.toHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  let σ₀ : (FreeAlgObj.ofRange V n).carrier ≃[linearAlgLang k]
      VerbalAlgebra W (FreeAlgObj.ofRange V n).carrier (FreeAlgObj.ofRange V n).models :=
    (eV.symm.comp σA).comp eX
  have hgen : ∀ x : (FreeAlgObj.ofRange V n).vars,
      (σ₀ ((FreeAlgObj.ofRange V n).gen x)).ofVerbal = (FreeAlgObj.ofRange V n).gen x := fun x ↦ by
    let i : Fin n := (FreeAlgObj.rangeEquiv V n).symm x
    have hx : (FreeAlgObj.ofRange V n).gen x = FreeAlgObj.finGen V n i := by
      change (FreeAlgObj.ofRange V n).gen ((FreeAlgObj.rangeEquiv V n) i) =
        FreeAlgObj.finGen V n i
      rfl
    rw [hx]
    change eX.symm (sigmaLinearAlgHom φ a b (Fin n) (eX (FreeAlgObj.finGen V n i))).ofVerbal =
      FreeAlgObj.finGen V n i
    rw [freeOfFinEquiv_finGen, sigmaLinearAlgHom_of, freeOfFinEquiv_symm_of]
  have heq : σ₀ = admissibleIso (isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂)
      (FreeAlgObj.ofRange V n) :=
    admissibleIso_eq_of_gen _ hgen
  rw [← heq]
  change eX (eX.symm (sigmaLinearAlgHom φ a b (Fin n) (eX u)).ofVerbal) = _
  rw [eX.apply_symm_apply]

end Proposition41

/-! ### 3. Proposition 4.2 (`\label{str_stb_group}`), Corollaries 1 & 2, and Infinitude -/

section GroupFactor

variable (k : Type u) [Field k] [Infinite k]

/-- Canonical extraction of `(g, φ) ∈ G ⋊ Aut(k)` from a strongly stable automorphism of
`FreeAlgObj (linearAlgVariety k)` over an infinite field `k`. -/
noncomputable def stronglyStableToSemidirect
    (Φ : stronglyStableSubgroup (linearAlgVariety k)) :
    SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k) :=
  let hex := linearAlgWordFamily_eq_of_isAdmissibleWordFamily
    (stronglyStableEquivWordFamily (linearAlgVariety k) Φ).2
  let φ := hex.choose
  let a := hex.choose_spec.choose
  let b := hex.choose_spec.choose_spec.choose
  let hab := hex.choose_spec.choose_spec.choose_spec
  ⟨mkSymmMat2 a b hab.1 hab.2.1, φ⟩

private lemma stronglyStableToSemidirect_spec
    (Φ : stronglyStableSubgroup (linearAlgVariety k)) :
    @Eq (WordFamily (linearAlgVariety k))
      (stronglyStableEquivWordFamily (linearAlgVariety k) Φ).1
      (linearAlgWordFamily (stronglyStableToSemidirect k Φ).right
        (symmMat2A (stronglyStableToSemidirect k Φ).left)
        (symmMat2B (stronglyStableToSemidirect k Φ).left)) := by
  let hex := linearAlgWordFamily_eq_of_isAdmissibleWordFamily
    (stronglyStableEquivWordFamily (linearAlgVariety k) Φ).2
  exact hex.choose_spec.choose_spec.choose_spec.2.2

/-- Over an infinite field `k`, the semidirect product $G \rtimes \mathrm{Aut}(k)$ is canonically
isomorphic to the group $\mathfrak{S}$ of strongly stable automorphisms of
`FreeAlgObj (linearAlgVariety k)`. -/
noncomputable def semidirectMulEquivStronglyStable :
    SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k) ≃*
      stronglyStableSubgroup (linearAlgVariety k) where
  toFun x := (stronglyStableEquivWordFamily (linearAlgVariety k)).symm
    ⟨linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left),
      isAdmissibleWordFamily_linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left)
        (symmMat2A_ne_pm_B x.left).1 (symmMat2A_ne_pm_B x.left).2⟩
  invFun := stronglyStableToSemidirect k
  left_inv x := by
    let hW := isAdmissibleWordFamily_linearAlgWordFamily x.right (symmMat2A x.left)
      (symmMat2B x.left) (symmMat2A_ne_pm_B x.left).1 (symmMat2A_ne_pm_B x.left).2
    let y := stronglyStableToSemidirect k
      ((stronglyStableEquivWordFamily (linearAlgVariety k)).symm
        ⟨linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left), hW⟩)
    have hwords : @Eq (WordFamily (linearAlgVariety k))
        (linearAlgWordFamily y.right (symmMat2A y.left) (symmMat2B y.left))
        (linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left)) := by
      have h1 := stronglyStableToSemidirect_spec k
        ((stronglyStableEquivWordFamily (linearAlgVariety k)).symm
          ⟨linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left), hW⟩)
      have h2 := congrArg Subtype.val
        ((stronglyStableEquivWordFamily (linearAlgVariety k)).apply_symm_apply
          ⟨linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left), hW⟩)
      exact h1.symm.trans h2
    obtain ⟨hφ, ha, hb⟩ := linearAlgWordFamily_injective hwords
    exact SemidirectProduct.ext (symmMat2Subgroup_ext ha hb) hφ
  right_inv Φ := by
    apply (stronglyStableEquivWordFamily (linearAlgVariety k)).injective
    rw [(stronglyStableEquivWordFamily (linearAlgVariety k)).apply_symm_apply]
    apply Subtype.ext
    exact (stronglyStableToSemidirect_spec k Φ).symm
  map_mul' x y := by
    apply (stronglyStableEquivWordFamily (linearAlgVariety k)).injective
    rw [(stronglyStableEquivWordFamily (linearAlgVariety k)).apply_symm_apply]
    apply Subtype.ext
    funext n ω
    rw [stronglyStableEquivWordFamily_mul_word_eq]
    rw [(stronglyStableEquivWordFamily (linearAlgVariety k)).apply_symm_apply]
    rw [(stronglyStableEquivWordFamily (linearAlgVariety k)).apply_symm_apply]
    apply (freeOfFinEquiv k n).injective
    rw [admissibleIso_linearAlgWordFamily_ofRange_eval]
    · cases ω with
      | zero =>
        simp only [freeOfFinEquiv_linearAlgWordFamily_zero, sigmaLinearAlgHom_zero]
      | neg =>
        simp only [freeOfFinEquiv_linearAlgWordFamily_neg, sigmaLinearAlgHom_neg,
          sigmaLinearAlgHom_of]
      | smul c =>
        simp only [freeOfFinEquiv_linearAlgWordFamily_smul, sigmaLinearAlgHom_smul,
          sigmaLinearAlgHom_of]
        rfl
      | add =>
        simp only [freeOfFinEquiv_linearAlgWordFamily_add, sigmaLinearAlgHom_add,
          sigmaLinearAlgHom_of]
      | mul =>
        simp only [freeOfFinEquiv_linearAlgWordFamily_mul, sigmaLinearAlgHom_add,
          sigmaLinearAlgHom_smul, sigmaLinearAlgHom_mul, sigmaLinearAlgHom_of]
        have ha : symmMat2A (x * y).left =
            symmMat2A x.left * x.right (symmMat2A y.left) +
            symmMat2B x.left * x.right (symmMat2B y.left) := by
          simp [SemidirectProduct.mul_left]
        have hb : symmMat2B (x * y).left =
            symmMat2A x.left * x.right (symmMat2B y.left) +
            symmMat2B x.left * x.right (symmMat2A y.left) := by
          simp [SemidirectProduct.mul_left]
        rw [ha, hb]
        simp only [smul_add, add_smul, smul_smul, mul_comm (x.right _)]
        abel
    · exact (symmMat2A_ne_pm_B x.left).1
    · exact (symmMat2A_ne_pm_B x.left).2

/-- Over an infinite field `k`, the group $\mathfrak{S}$ of strongly stable automorphisms of
`FreeAlgObj (linearAlgVariety k)` is isomorphic to the semidirect product
$G \rtimes \mathrm{Aut}(k)$. -/
noncomputable def stronglyStableMulEquivSemidirect :
    stronglyStableSubgroup (linearAlgVariety k) ≃*
      SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k) :=
  (semidirectMulEquivStronglyStable k).symm

@[simp] theorem semidirectMulEquivStronglyStable_apply
    (x : SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :
    semidirectMulEquivStronglyStable k x =
      (stronglyStableEquivWordFamily (linearAlgVariety k)).symm
        ⟨linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left),
          isAdmissibleWordFamily_linearAlgWordFamily x.right (symmMat2A x.left) (symmMat2B x.left)
            (symmMat2A_ne_pm_B x.left).1 (symmMat2A_ne_pm_B x.left).2⟩ := rfl

theorem semidirectMulEquivStronglyStable_mem_inner_iff
    (x : SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :
    semidirectMulEquivStronglyStable k x ∈
        (innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
          (stronglyStableSubgroup (linearAlgVariety k)) ↔
      x ∈ scalarInSemidirect k := by
  rw [Subgroup.mem_subgroupOf, mem_innerAutSubgroup, semidirectMulEquivStronglyStable_apply,
    isInnerAut_linearAlgWordFamily_iff _ _ _ (symmMat2A_ne_pm_B x.left).1
      (symmMat2A_ne_pm_B x.left).2,
    mem_scalarInSemidirect_iff, mem_scalarMat2Subgroup_iff]
  exact and_comm

/-- Over an infinite field `k`, the intersection $\mathfrak{S} \cap \mathfrak{Y}$ of strongly
stable and inner automorphisms of `FreeAlgObj (linearAlgVariety k)` is isomorphic to the scalar
matrix group $k^\times I_2$. -/
noncomputable def stronglyStableInterInnerMulEquivScalarMat2 :
    (innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
        (stronglyStableSubgroup (linearAlgVariety k)) ≃*
      scalarMat2Subgroup k :=
  let isoSub : (innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
        (stronglyStableSubgroup (linearAlgVariety k)) ≃* scalarInSemidirect k :=
    (MulEquiv.subgroupCongr (by
      ext x
      change x ∈ (scalarInSemidirect k).map (semidirectMulEquivStronglyStable k).toMonoidHom ↔ _
      rw [Subgroup.mem_map_equiv, ← semidirectMulEquivStronglyStable_mem_inner_iff]
      simp)).symm.trans
      ((semidirectMulEquivStronglyStable k).subgroupMap (scalarInSemidirect k)).symm
  let isoScalar : scalarInSemidirect k ≃* scalarMat2Subgroup k :=
    { toFun := fun x ↦ ⟨x.1.left, ((mem_scalarInSemidirect_iff k x.1).mp x.2).1⟩
      invFun := fun g ↦ ⟨SemidirectProduct.inl g.1,
        (mem_scalarInSemidirect_iff k _).mpr ⟨g.2, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hR := ((mem_scalarInSemidirect_iff k x.1).mp x.2).2
        exact SemidirectProduct.ext rfl hR.symm
      right_inv := fun g ↦ Subtype.ext (by ext <;> rfl)
      map_mul' := fun x y ↦ Subtype.ext <| by
        have hxR := ((mem_scalarInSemidirect_iff k x.1).mp x.2).2
        simp [SemidirectProduct.mul_left, hxR] }
  isoSub.trans isoScalar

/-- Over an infinite field `k`, the intersection $\mathfrak{S} \cap \mathfrak{Y}$ is isomorphic
to the multiplicative unit group `kˣ`. -/
noncomputable def stronglyStableInterInnerMulEquivUnits :
    (innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
        (stronglyStableSubgroup (linearAlgVariety k)) ≃* kˣ :=
  (stronglyStableInterInnerMulEquivScalarMat2 k).trans (scalarMat2SubgroupEquivUnits k)

/-- Over an infinite field `k`, the quotient group $\mathfrak{A}/\mathfrak{Y}$ is isomorphic to
the semidirect product $(G / k^\times I_2) \rtimes \mathrm{Aut}(k)$. -/
noncomputable def autQuotInnerMulEquivSemidirectMat2 :
    (CatAut (FreeAlgObj (linearAlgVariety k)) ⧸
        innerAutSubgroup (FreeAlgObj (linearAlgVariety k))) ≃*
      SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) (RingAut k)
        (autActionSymmMat2Quot k) :=
  let iso1 := autQuotInnerMulEquivStronglyStableQuot (hasIBN_linearAlgVariety k)
  let hmap : Subgroup.map (stronglyStableMulEquivSemidirect k).toMonoidHom
      ((innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
        (stronglyStableSubgroup (linearAlgVariety k))) = scalarInSemidirect k := by
    ext x
    rw [Subgroup.mem_map_equiv]
    exact semidirectMulEquivStronglyStable_mem_inner_iff k x
  let iso2 := QuotientGroup.congr
    ((innerAutSubgroup (FreeAlgObj (linearAlgVariety k))).subgroupOf
      (stronglyStableSubgroup (linearAlgVariety k)))
    (scalarInSemidirect k) (stronglyStableMulEquivSemidirect k) hmap
  (iso1.trans iso2).trans (semidirectQuotScalarMulEquiv k)

/-- Over an infinite field `k`, the quotient group $\mathfrak{A}/\mathfrak{Y}$ is isomorphic to
the semidirect product $(U(k\mathbf{S}_2) / U(k\{e\})) \rtimes \mathrm{Aut}(k)$. -/
noncomputable def autQuotInnerMulEquivSemidirectGroupAlg :
    (CatAut (FreeAlgObj (linearAlgVariety k)) ⧸
        innerAutSubgroup (FreeAlgObj (linearAlgVariety k))) ≃*
      SemidirectProduct ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k)
        (RingAut k) (autActionGroupAlgUnitsQuot k) :=
  (autQuotInnerMulEquivSemidirectMat2 k).trans (semidirectMat2QuotMulEquivGroupAlgQuot k)

/-- Over any infinite field `k` (even when `Aut(k)` is trivial), the factor group
$\mathfrak{A}/\mathfrak{Y}$ is infinite. -/
theorem infinite_autQuotInner :
    Infinite (CatAut (FreeAlgObj (linearAlgVariety k)) ⧸
      innerAutSubgroup (FreeAlgObj (linearAlgVariety k))) := by
  let _ := infinite_symmMat2Quot k
  have hInfSemi : Infinite (SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k)
      (RingAut k) (autActionSymmMat2Quot k)) :=
    Infinite.of_injective SemidirectProduct.inl SemidirectProduct.inl_injective
  exact Equiv.infinite_iff (autQuotInnerMulEquivSemidirectMat2 k).toEquiv |>.mpr hInfSemi

end GroupFactor

end Papers.arxiv_1106_4853
