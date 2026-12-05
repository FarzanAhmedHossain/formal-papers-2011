module

public import Papers.arxiv_1106_4853.LinearAlgWords

import Mathlib.Algebra.Polynomial.Roots

/-!
# Classification of Admissible Verbal Word Families for Linear Algebras

This module formalizes the necessity direction (`→`) and full classification of Section 3,
Theorem 3.1 (`\label{words}`) of A. Tsurkov, *Automorphic Equivalence of Linear Algebras*
(`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain), proving that over an
infinite field $k$, every word family $W$ satisfying Op1 and Op2 for the variety $\Theta$ of all
linear algebras over $k$ has the form
$W = \{0, \varphi(\lambda) x_1, -x_1, x_1 + x_2, a x_1 x_2 + b x_2 x_1\}$ for a unique
$\varphi \in \mathrm{Aut}(k)$ and unique $a, b \in k$ with $a \neq \pm b$.

## Main declarations

- `linearAlgWordFamily_eq_of_isAdmissibleWordFamily`: necessity (`→` of Theorem 3.1) over any
  infinite field `k`.
- `isAdmissibleWordFamily_linearAlgVariety_iff`: full classification Theorem 3.1 (`\label{words}`).

## Source correspondence

All references are to `main.tex`:
- Section 3 (`\label{words}`, lines 501–742):
  `linearAlgWordFamily_eq_of_isAdmissibleWordFamily`, `isAdmissibleWordFamily_linearAlgVariety_iff`.
-/

@[expose] public section

open scoped MonoidAlgebra
open FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

universe u

section Necessity

variable {k : Type u} [Field k]

private lemma word_degree_eq_one_exists {S : Type*} {w : FreeMagma S} (hw : w.degree = 1) :
    ∃ x : S, w = FreeMagma.of x := by
  cases w with
  | of x => exact ⟨x, rfl⟩
  | mul u v =>
    change (u * v).degree = 1 at hw
    rw [FreeMagma.degree_mul] at hw
    have hu := u.degree_pos; have hv := v.degree_pos; omega

private lemma weightProj_sum_eq_of_mem {S : Type*} (wt : FreeMagma S → ℕ)
    (s : Finset ℕ) (f : ℕ → FreeNonUnitalNonAssocAlgebra k S)
    (hf : ∀ i ∈ s, f i ∈ weightSubmodule k S wt i) (j : ℕ) (hj : j ∈ s) :
    weightProj k S wt j (∑ i ∈ s, f i) = f j := by
  rw [map_sum, Finset.sum_eq_single j]
  · exact weightProj_of_mem k S (hf j hj)
  · intro i hi hne; exact weightProj_of_mem_ne k S hne.symm (hf i hi)
  · intro hnot; exact absurd hj hnot

private lemma exists_ne_zero_ne_one_pow_ne_self [Infinite k] (n : ℕ) :
    ∃ y : k, y ≠ 0 ∧ y ≠ 1 ∧ ∀ i : ℕ, 2 ≤ i → i ≤ n → y ^ i ≠ y := by
  classical
  let bad : Finset k :=
    {0, 1} ∪ (Finset.Icc 2 n).biUnion fun i ↦ Polynomial.nthRootsFinset (i - 1) (1 : k)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset bad
  refine ⟨y, fun h ↦ hy (by simp [bad, h]), fun h ↦ hy (by simp [bad, h]), fun i hi2 hin hpow ↦ ?_⟩
  have hy0 : y ≠ 0 := fun h ↦ hy (by simp [bad, h])
  have hi_sub : 0 < i - 1 := by omega
  have hmul : y * y ^ (i - 1) = y * 1 := by
    calc y * y ^ (i - 1) = y ^ ((i - 1) + 1) := (pow_succ' y (i - 1)).symm
      _ = y ^ i := by congr 1; omega
      _ = y := hpow
      _ = y * 1 := (mul_one y).symm
  apply hy
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi2, hin⟩, ?_⟩)
  exact (Polynomial.mem_nthRootsFinset hi_sub 1).mpr (mul_left_cancel₀ hy0 hmul)

private lemma mem_homogSubmodule_one_unit_eq (p : FreeNonUnitalNonAssocAlgebra k Unit)
    (hp : p ∈ homogSubmodule k Unit 1) :
    p = p.coeff (FreeMagma.of ()) • FreeNonUnitalNonAssocAlgebra.of k () := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  rw [FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply, MonoidAlgebra.ofMagma_apply,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hw : FreeMagma.of () = w
  · subst hw; simp
  · simp only [hw, ↓reduceIte]
    by_contra hne
    obtain ⟨x, hx⟩ := word_degree_eq_one_exists
      (hp w (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne))
    cases x; exact hw hx.symm

private lemma coeff_of_eq_one {S : Type*} (x : S) :
    (FreeNonUnitalNonAssocAlgebra.of k x).coeff (FreeMagma.of x) = 1 := by
  rw [FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply, MonoidAlgebra.ofMagma_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private lemma coeff_smul_of {S : Type*} (c : k) (x : S) :
    (c • FreeNonUnitalNonAssocAlgebra.of k x).coeff (FreeMagma.of x) = c := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_of_eq_one, mul_one]

private lemma mem_homogSubmodule_one_fin2_eq (p : FreeNonUnitalNonAssocAlgebra k (Fin 2))
    (hp : p ∈ homogSubmodule k (Fin 2) 1) :
    p = p.coeff (FreeMagma.of 0) • FreeNonUnitalNonAssocAlgebra.of k 0 +
      p.coeff (FreeMagma.of 1) • FreeNonUnitalNonAssocAlgebra.of k 1 := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  have hne01 : FreeMagma.of (0 : Fin 2) ≠ FreeMagma.of 1 := fun h ↦ by cases h
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, FreeNonUnitalNonAssocAlgebra.of,
    Function.comp_apply, MonoidAlgebra.ofMagma_apply, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw0 : FreeMagma.of (0 : Fin 2) = w
  · subst hw0; simp [hne01.symm]
  · by_cases hw1 : FreeMagma.of (1 : Fin 2) = w
    · subst hw1; simp [hne01]
    · simp only [hw0, hw1, ↓reduceIte, add_zero]
      by_contra hne
      obtain ⟨x, hx⟩ := word_degree_eq_one_exists (hp w
        (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne))
      fin_cases x <;> [exact hw0 hx.symm; exact hw1 hx.symm]

private lemma mem_varDeg_fin2_eq (p : FreeNonUnitalNonAssocAlgebra k (Fin 2))
    (hp0 : p ∈ varDegSubmodule k (Fin 2) 0 1) (hp1 : p ∈ varDegSubmodule k (Fin 2) 1 1) :
    p = p.coeff (FreeMagma.of 0 * FreeMagma.of 1) •
          (FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1) +
        p.coeff (FreeMagma.of 1 * FreeMagma.of 0) •
          (FreeNonUnitalNonAssocAlgebra.of k 1 * FreeNonUnitalNonAssocAlgebra.of k 0) := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  have hmul_ne : FreeMagma.of (0 : Fin 2) * FreeMagma.of 1 ≠
      FreeMagma.of 1 * FreeMagma.of 0 := by intro h; injection h with h0; cases h0
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, FreeNonUnitalNonAssocAlgebra.of,
    Function.comp_apply, MonoidAlgebra.ofMagma_apply, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.smul_single, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h01 : FreeMagma.of (0 : Fin 2) * FreeMagma.of 1 = w
  · subst h01; simp [hmul_ne.symm]
  · by_cases h10 : FreeMagma.of (1 : Fin 2) * FreeMagma.of 0 = w
    · subst h10; simp [hmul_ne]
    · simp only [h01, h10, ↓reduceIte, add_zero]
      by_contra hne
      have hw : w ∈ FreeNonUnitalNonAssocAlgebra.support p :=
        FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
      have hvc0 : w.varCount 0 = 1 := hp0 w hw
      have hvc1 : w.varCount 1 = 1 := hp1 w hw
      have hdeg : w.degree = 2 := by
        rw [← FreeMagma.sum_varCount_eq_degree, Fin.sum_univ_two, hvc0, hvc1]
      cases w with
      | of _ => simp only [FreeMagma.degree_of] at hdeg; omega
      | mul u v =>
        change (u * v).degree = 2 at hdeg
        rw [FreeMagma.degree_mul] at hdeg
        have hu := u.degree_pos; have hv := v.degree_pos
        obtain ⟨x, rfl⟩ := word_degree_eq_one_exists (by omega : u.degree = 1)
        obtain ⟨y, rfl⟩ := word_degree_eq_one_exists (by omega : v.degree = 1)
        fin_cases x <;> fin_cases y
        · simp [FreeMagma.varCount_mul] at hvc0
        · exact h01 rfl
        · exact h10 rfl
        · simp [FreeMagma.varCount_mul] at hvc0

private lemma necessity_w_zero {W : WordFamily (linearAlgVariety k)} :
    freeOfFinEquiv k 0 (W LinearAlgFn.zero) = 0 := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  exfalso
  induction w with
  | ih1 i => exact Fin.elim0 i
  | ih2 _ _ ih₁ _ => exact ih₁

private lemma necessity_w_smul {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) :
    ∃ φFun : k → k,
      (∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
        φFun c • FreeNonUnitalNonAssocAlgebra.of k 0) ∧
      φFun 0 = 0 ∧ φFun 1 = 1 ∧ (∀ c d : k, φFun (c * d) = φFun c * φFun d) := by
  let eFin1Unit : Fin 1 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  let A1 := FreeNonUnitalNonAssocAlgebra k Unit
  let hA1 := linearAlgVariety_models_ofAlg k A1
  have hVA1_mod := verbalAlgebra_models_of_admissible hW hA1
  let _ : NonUnitalNonAssocRing (VerbalAlgebra W A1 hA1) := nonUnitalNonAssocRingOfModels hVA1_mod
  let _ : Module k (VerbalAlgebra W A1 hA1) := moduleOfModels hVA1_mod
  have hverbal0 : (0 : VerbalAlgebra W A1 hA1).ofVerbal = 0 := by
    have hmap : (0 : VerbalAlgebra W A1 hA1) =
        Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default := rfl
    rw [hmap, verbal_funMap_apply hA1 .zero, verbalOp_eq_eval, necessity_w_zero,
      FreeNonUnitalNonAssocAlgebra.eval_zero]
  let wSmulUnit : k → A1 := fun c ↦
    freeNonUnitalMapVars k eFin1Unit (freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)))
  have hverbal_smul : ∀ (c : k) (g : A1),
      (c • (⟨g⟩ : VerbalAlgebra W A1 hA1)).ofVerbal =
        FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) (wSmulUnit c) := fun c g ↦ by
    have hmap : c • (⟨g⟩ : VerbalAlgebra W A1 hA1) =
        Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.smul c : (linearAlgLang k).Functions 1) ![⟨g⟩] := rfl
    rw [hmap, verbal_funMap_apply hA1 (.smul c), verbalOp_eq_eval]
    have ha : (fun i : Fin 1 ↦ ((![⟨g⟩] : Fin 1 → VerbalAlgebra W A1 hA1) i).ofVerbal) =
        (fun _ : Unit ↦ g) ∘ eFin1Unit := funext fun i ↦ by fin_cases i; rfl
    rw [ha]
    exact (eval_freeNonUnitalMapVars eFin1Unit (fun _ : Unit ↦ g)
      (freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)))).symm
  have hwSmul0 : wSmulUnit 0 = 0 := by
    have h := congrArg VerbalAlgebra.ofVerbal
      (zero_smul k (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1))
    rw [hverbal0, hverbal_smul] at h
    have hfn : (fun _ : Unit ↦ FreeNonUnitalNonAssocAlgebra.of k ()) =
        FreeNonUnitalNonAssocAlgebra.of k := funext fun u ↦ by cases u; rfl
    rw [hfn, eval_of_eq_self] at h
    exact h
  have h1_smul : wSmulUnit 1 = FreeNonUnitalNonAssocAlgebra.of k () := by
    have h := congrArg VerbalAlgebra.ofVerbal
      (one_smul k (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1))
    rw [hverbal_smul] at h
    have hfn : (fun _ : Unit ↦ FreeNonUnitalNonAssocAlgebra.of k ()) =
        FreeNonUnitalNonAssocAlgebra.of k := funext fun u ↦ by cases u; rfl
    rw [hfn, eval_of_eq_self] at h
    exact h
  have hwSmul_deg1 : ∀ c : k, wSmulUnit c ∈ homogSubmodule k Unit 1 := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; rw [hwSmul0]; exact (homogSubmodule k Unit 1).zero_mem
    · have hinv := congrArg VerbalAlgebra.ofVerbal
        (mul_smul c⁻¹ c (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1))
      rw [inv_mul_cancel₀ hc, one_smul] at hinv
      have hce : (c • (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1)) =
          ⟨wSmulUnit c⟩ := by
        apply VerbalAlgebra.ext
        rw [hverbal_smul]
        have hfn : (fun _ : Unit ↦ FreeNonUnitalNonAssocAlgebra.of k ()) =
            FreeNonUnitalNonAssocAlgebra.of k := funext fun u ↦ by cases u; rfl
        rw [hfn, eval_of_eq_self]
      have hleft : (c⁻¹ • (c • (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ :
            VerbalAlgebra W A1 hA1))).ofVerbal =
          FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ wSmulUnit c) (wSmulUnit c⁻¹) := by
        rw [hce, hverbal_smul]
      rw [hleft] at hinv
      have hinv' : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ wSmulUnit c) (wSmulUnit c⁻¹) =
          FreeNonUnitalNonAssocAlgebra.of k () := hinv.symm
      have hne1 : FreeNonUnitalNonAssocAlgebra.of k () ≠ 0 := by
        intro hz
        have hc0 := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) hz
        rw [coeff_of_eq_one, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc0
        exact one_ne_zero hc0
      have hne_c : wSmulUnit c ≠ 0 := fun hc0 ↦ by
        rw [hc0, eval_const_zero] at hinv'; exact hne1 hinv'.symm
      have hne_ci : wSmulUnit c⁻¹ ≠ 0 := fun hci0 ↦ by
        rw [hci0, FreeNonUnitalNonAssocAlgebra.eval_zero] at hinv'; exact hne1 hinv'.symm
      have hmem1 : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ wSmulUnit c) (wSmulUnit c⁻¹) ∈
          homogSubmodule k Unit 1 := by
        rw [hinv']; exact of_mem_homogSubmodule k Unit ()
      exact ((eval_const_mem_homogSubmodule_one_iff_of_ne_zero k hne_ci hne_c).mp hmem1).2
  let φFun : k → k := fun c ↦ (wSmulUnit c).coeff (FreeMagma.of ())
  have hwSmul_eq : ∀ c : k, wSmulUnit c = φFun c • FreeNonUnitalNonAssocAlgebra.of k () :=
    fun c ↦ mem_homogSubmodule_one_unit_eq (wSmulUnit c) (hwSmul_deg1 c)
  refine ⟨φFun, fun c ↦ ?_, ?_, ?_, fun c d ↦ ?_⟩
  · have h := congrArg (freeNonUnitalMapVars k eFin1Unit).symm (hwSmul_eq c)
    simpa [wSmulUnit, eFin1Unit] using h
  · have h := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) hwSmul0
    simpa [φFun] using h
  · have h := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) h1_smul
    simpa [φFun, coeff_of_eq_one] using h
  · have h := congrArg VerbalAlgebra.ofVerbal
      (mul_smul c d (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1))
    have hev : ∀ (t : k) (g : A1), (t • (⟨g⟩ : VerbalAlgebra W A1 hA1)).ofVerbal =
        φFun t • g := fun t g ↦ by
      rw [hverbal_smul t g, hwSmul_eq t, FreeNonUnitalNonAssocAlgebra.eval_smul,
        FreeNonUnitalNonAssocAlgebra.eval_of]
    have hcd : (d • (⟨FreeNonUnitalNonAssocAlgebra.of k ()⟩ : VerbalAlgebra W A1 hA1)) =
        ⟨φFun d • FreeNonUnitalNonAssocAlgebra.of k ()⟩ :=
      VerbalAlgebra.ext (hev d (FreeNonUnitalNonAssocAlgebra.of k ()))
    rw [hev (c * d) (FreeNonUnitalNonAssocAlgebra.of k ()), hcd,
      hev c (φFun d • FreeNonUnitalNonAssocAlgebra.of k ()), smul_smul] at h
    have hc := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) h
    rwa [coeff_smul_of, coeff_smul_of] at hc

private lemma necessity_phi_surj {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) {φFun : k → k}
    (hsmul : ∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
      φFun c • FreeNonUnitalNonAssocAlgebra.of k 0)
    (hφ0 : φFun 0 = 0) : Function.Surjective φFun := fun μ ↦ by
  by_cases hμ : μ = 0
  · exact ⟨0, hμ ▸ hφ0⟩
  · let V := linearAlgVariety k
    let eFin1Unit : Fin 1 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    let A1 := FreeNonUnitalNonAssocAlgebra k Unit
    let X₁ := FreeAlgObj.ofRange V 1
    let σ : X₁.carrier ≃[linearAlgLang k] VerbalAlgebra W X₁.carrier X₁.models :=
      admissibleIso hW X₁
    let eX₁ : X₁.carrier ≃[linearAlgLang k] A1 :=
      (nonUnitalAlgEquivEquivLangEquiv (k := k) (freeNonUnitalMapVars k eFin1Unit)).comp
        (freeOfFinEquiv k 1)
    let x₀ : X₁.carrier := FreeAlgObj.finGen V 1 0
    have hx₀_of : eX₁ x₀ = FreeNonUnitalNonAssocAlgebra.of k () := by
      change (freeNonUnitalMapVars k eFin1Unit) (freeOfFinEquiv k 1 (FreeAlgObj.finGen V 1 0)) = _
      rw [freeOfFinEquiv_finGen, freeNonUnitalMapVars_of]
    have heX₁_smul : ∀ (c : k) (z : X₁.carrier),
        eX₁ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.smul c : (linearAlgLang k).Functions 1) ![z]) = c • eX₁ z := fun c z ↦ by
      have hmap := eX₁.map_fun (LinearAlgFn.smul c : (linearAlgLang k).Functions 1) ![z]
      exact hmap.trans (funMap_linearAlgFn_smul c (eX₁ ∘ ![z]))
    let mx : X₁.carrier := Structure.funMap (L := linearAlgLang k)
      (LinearAlgFn.smul μ : (linearAlgLang k).Functions 1) ![x₀]
    let mix : X₁.carrier := Structure.funMap (L := linearAlgLang k)
      (LinearAlgFn.smul μ⁻¹ : (linearAlgLang k).Functions 1) ![x₀]
    let uμ : X₁.carrier := σ.symm ⟨mx⟩
    let qμ : X₁.carrier := σ.symm ⟨mix⟩
    let α : X₁ ⟶ X₁ := FreeAlgObj.elemHom X₁ mix
    let γ : X₁.carrier →[linearAlgLang k] X₁.carrier :=
      σ.symm.toHom.comp ((verbalHom W X₁.models X₁.models α.hom).comp σ.toHom)
    have hα_x0 : α.hom x₀ = mix := FreeAlgObj.elemHom_hom_finGen X₁ mix
    have hα_mx : α.hom mx = x₀ := by
      have hmx_hom := α.hom.map_fun (LinearAlgFn.smul μ : (linearAlgLang k).Functions 1) ![x₀]
      have hcomp : α.hom ∘ ![x₀] = ![mix] := by ext i; fin_cases i; exact hα_x0
      rw [hcomp] at hmx_hom
      have h2 := congrArg eX₁ hmx_hom
      have heq_rhs : eX₁ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.smul μ : (linearAlgLang k).Functions 1) ![mix]) = eX₁ x₀ := by
        rw [heX₁_smul, heX₁_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      exact eX₁.injective (h2.trans heq_rhs)
    have hγ_uμ : γ uμ = x₀ := by
      change σ.symm (verbalHom W X₁.models X₁.models α.hom (σ (σ.symm ⟨mx⟩))) = _
      rw [σ.apply_symm_apply]
      have hv : verbalHom W X₁.models X₁.models α.hom ⟨mx⟩ = ⟨x₀⟩ := VerbalAlgebra.ext hα_mx
      rw [hv]
      exact admissibleIso_symm_toVerbal_gen hW X₁ (FreeAlgObj.rangeEquiv V 1 0)
    have hγ_x0 : γ x₀ = qμ := by
      change σ.symm (verbalHom W X₁.models X₁.models α.hom (σ x₀)) = σ.symm ⟨mix⟩
      have hσx0 : σ x₀ = ⟨x₀⟩ := VerbalAlgebra.ext (admissibleIso_finGen hW 1 0)
      rw [hσx0]
      have hv : verbalHom W X₁.models X₁.models α.hom ⟨x₀⟩ = ⟨mix⟩ := VerbalAlgebra.ext hα_x0
      rw [hv]
    let γAlg : A1 →ₙₐ[k] A1 :=
      (nonUnitalAlgHomEquivLangHom (k := k)).symm ((eX₁.toHom.comp γ).comp eX₁.symm.toHom)
    have hγAlg_eq : γAlg = FreeNonUnitalNonAssocAlgebra.lift k (fun _ : Unit ↦ eX₁ qμ) :=
      FreeNonUnitalNonAssocAlgebra.hom_ext k fun u ↦ by
        cases u
        change eX₁ (γ (eX₁.symm (FreeNonUnitalNonAssocAlgebra.of k ()))) =
          FreeNonUnitalNonAssocAlgebra.lift k (fun _ : Unit ↦ eX₁ qμ)
            (FreeNonUnitalNonAssocAlgebra.of k ())
        rw [← hx₀_of, eX₁.symm_apply_apply, hγ_x0, hx₀_of,
          FreeNonUnitalNonAssocAlgebra.lift_of_apply]
    have heval_eq : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ eX₁ qμ) (eX₁ uμ) =
        FreeNonUnitalNonAssocAlgebra.of k () := by
      change FreeNonUnitalNonAssocAlgebra.lift k (fun _ ↦ eX₁ qμ) (eX₁ uμ) = _
      rw [← hγAlg_eq]
      change eX₁ (γ (eX₁.symm (eX₁ uμ))) = _
      rw [eX₁.symm_apply_apply, hγ_uμ, hx₀_of]
    have hne1 : FreeNonUnitalNonAssocAlgebra.of k () ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) h0
      rw [coeff_of_eq_one, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      exact one_ne_zero hc
    have hne_u : eX₁ uμ ≠ 0 := fun h0 ↦ by
      rw [h0, FreeNonUnitalNonAssocAlgebra.eval_zero] at heval_eq; exact hne1 heval_eq.symm
    have hne_q : eX₁ qμ ≠ 0 := fun h0 ↦ by
      rw [h0, eval_const_zero] at heval_eq; exact hne1 heval_eq.symm
    have hmem : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ eX₁ qμ) (eX₁ uμ) ∈
        homogSubmodule k Unit 1 := by
      rw [heval_eq]; exact of_mem_homogSubmodule k Unit ()
    have hu_deg1 : eX₁ uμ ∈ homogSubmodule k Unit 1 :=
      ((eval_const_mem_homogSubmodule_one_iff_of_ne_zero k hne_u hne_q).mp hmem).1
    let lam : k := (eX₁ uμ).coeff (FreeMagma.of ())
    have hu_eq_smul : uμ = Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.smul lam : (linearAlgLang k).Functions 1) ![x₀] := by
      apply eX₁.injective
      rw [mem_homogSubmodule_one_unit_eq (eX₁ uμ) hu_deg1, heX₁_smul, hx₀_of]
    have hσ_smul := congrArg VerbalAlgebra.ofVerbal
      (hu_eq_smul ▸ σ.map_fun (LinearAlgFn.smul lam : (linearAlgLang k).Functions 1) ![x₀])
    rw [σ.apply_symm_apply, verbal_funMap_apply X₁.models (.smul lam)] at hσ_smul
    have hmx_eq : mx = verbalOp (W (LinearAlgFn.smul lam)) X₁.models ![x₀] := by
      refine hσ_smul.trans ?_
      congr 1; ext i; fin_cases i; exact admissibleIso_finGen hW 1 0
    have heq_alg := congrArg eX₁ hmx_eq
    have hlift := map_verbalOp (W (LinearAlgFn.smul lam)) X₁.models
      (linearAlgVariety_models_ofAlg k A1) eX₁.toHom ![x₀]
    change eX₁ (verbalOp (W (LinearAlgFn.smul lam)) X₁.models ![x₀]) =
      verbalOp (W (LinearAlgFn.smul lam)) (linearAlgVariety_models_ofAlg k A1)
        (eX₁.toHom ∘ ![x₀]) at hlift
    have hcomp_x0 : (eX₁.toHom ∘ ![x₀]) = ![FreeNonUnitalNonAssocAlgebra.of k ()] := by
      funext i; fin_cases i; exact hx₀_of
    rw [hlift, hcomp_x0] at heq_alg
    let _ := linearAlgStructureOfAlg k A1
    rw [heX₁_smul, hx₀_of, verbalOp_eq_eval, hsmul lam,
      FreeNonUnitalNonAssocAlgebra.eval_smul, FreeNonUnitalNonAssocAlgebra.eval_of] at heq_alg
    have hcoeff := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of ())) heq_alg
    rw [coeff_smul_of, Matrix.cons_val_zero, coeff_smul_of] at hcoeff
    exact ⟨lam, hcoeff.symm⟩

private lemma verbal_fin2_zero_ofVerbal {W : WordFamily (linearAlgVariety k)}
    (hVA2_mod : (linearAlgVariety k).Models
      (VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))))) :
    (@OfNat.ofNat (VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2)))) 0
      (@Zero.toOfNat0 _ (nonUnitalNonAssocRingOfModels hVA2_mod).toZero)).ofVerbal = 0 := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  let _ := nonUnitalNonAssocRingOfModels hVA2_mod
  change (0 : VerbalAlgebra W A2 hA2).ofVerbal = 0
  have hmap : (0 : VerbalAlgebra W A2 hA2) =
      Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default := rfl
  rw [hmap, verbal_funMap_apply hA2 .zero, verbalOp_eq_eval, necessity_w_zero,
    FreeNonUnitalNonAssocAlgebra.eval_zero]

private lemma verbal_fin2_add_ofVerbal {W : WordFamily (linearAlgVariety k)}
    (hVA2_mod : (linearAlgVariety k).Models
      (VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2)))))
    (g₁ g₂ : FreeNonUnitalNonAssocAlgebra k (Fin 2)) :
    (@HAdd.hAdd _ _ _ (@instHAdd _ (nonUnitalNonAssocRingOfModels hVA2_mod).toAdd)
      (⟨g₁⟩ : VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))))
      ⟨g₂⟩).ofVerbal =
      FreeNonUnitalNonAssocAlgebra.eval ![g₁, g₂]
        (freeOfFinEquiv k 2 (W (LinearAlgFn.add : (linearAlgLang k).Functions 2))) := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  let _ := nonUnitalNonAssocRingOfModels hVA2_mod
  change ((⟨g₁⟩ : VerbalAlgebra W A2 hA2) + ⟨g₂⟩).ofVerbal = _
  have hmap : (⟨g₁⟩ : VerbalAlgebra W A2 hA2) + ⟨g₂⟩ =
      Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.add : (linearAlgLang k).Functions 2) ![⟨g₁⟩, ⟨g₂⟩] := rfl
  rw [hmap, verbal_funMap_apply hA2 .add, verbalOp_eq_eval]
  congr 1; funext i; fin_cases i <;> rfl

private lemma verbal_fin2_smul_ofVerbal {W : WordFamily (linearAlgVariety k)}
    (hVA2_mod : (linearAlgVariety k).Models
      (VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2)))))
    {φFun : k → k}
    (hsmul : ∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
      φFun c • FreeNonUnitalNonAssocAlgebra.of k 0)
    (c : k) (g : FreeNonUnitalNonAssocAlgebra k (Fin 2)) :
    (@HSMul.hSMul k _ _ (@instHSMul k _ (moduleOfModels hVA2_mod).toSMul) c
      (⟨g⟩ : VerbalAlgebra W (FreeNonUnitalNonAssocAlgebra k (Fin 2))
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k (Fin 2))))).ofVerbal =
      φFun c • g := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  let _ := moduleOfModels hVA2_mod
  change (c • (⟨g⟩ : VerbalAlgebra W A2 hA2)).ofVerbal = φFun c • g
  have hmap : c • (⟨g⟩ : VerbalAlgebra W A2 hA2) =
      Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.smul c : (linearAlgLang k).Functions 1) ![⟨g⟩] := rfl
  rw [hmap, verbal_funMap_apply hA2 (.smul c), verbalOp_eq_eval, hsmul c,
    FreeNonUnitalNonAssocAlgebra.eval_smul, FreeNonUnitalNonAssocAlgebra.eval_of]
  rfl

private lemma necessity_w_add [Infinite k] {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) {φFun : k → k}
    (hsmul : ∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
      φFun c • FreeNonUnitalNonAssocAlgebra.of k 0)
    (hφ_surj : Function.Surjective φFun) :
    freeOfFinEquiv k 2 (W LinearAlgFn.add) =
      FreeNonUnitalNonAssocAlgebra.of k 0 + FreeNonUnitalNonAssocAlgebra.of k 1 := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  have hVA2_mod := verbalAlgebra_models_of_admissible hW hA2
  let _ : NonUnitalNonAssocRing (VerbalAlgebra W A2 hA2) := nonUnitalNonAssocRingOfModels hVA2_mod
  let _ : Module k (VerbalAlgebra W A2 hA2) := moduleOfModels hVA2_mod
  have hverbal0 : (0 : VerbalAlgebra W A2 hA2).ofVerbal = 0 :=
    verbal_fin2_zero_ofVerbal hVA2_mod
  let pAdd : A2 := freeOfFinEquiv k 2 (W LinearAlgFn.add)
  have hverbal_add : ∀ g₁ g₂ : A2,
      ((⟨g₁⟩ : VerbalAlgebra W A2 hA2) + ⟨g₂⟩).ofVerbal =
        FreeNonUnitalNonAssocAlgebra.eval ![g₁, g₂] pAdd :=
    verbal_fin2_add_ofVerbal hVA2_mod
  have hverbal_smul : ∀ (c : k) (g : A2),
      (c • (⟨g⟩ : VerbalAlgebra W A2 hA2)).ofVerbal = φFun c • g :=
    verbal_fin2_smul_ofVerbal hVA2_mod hsmul
  have hpAdd_deg1 : pAdd ∈ homogSubmodule k (Fin 2) 1 := by
    let d := FreeNonUnitalNonAssocAlgebra.degree pAdd
    obtain ⟨y, _, _, hypow⟩ := exists_ne_zero_ne_one_pow_ne_self (k := k) d
    obtain ⟨lam, hlam⟩ := hφ_surj y
    have hlin := congrArg VerbalAlgebra.ofVerbal
      (smul_add lam (⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ : VerbalAlgebra W A2 hA2)
        ⟨FreeNonUnitalNonAssocAlgebra.of k 1⟩)
    rw [hverbal_smul, hverbal_add, hverbal_add, hverbal_smul, hverbal_smul] at hlin
    have harg : ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
        FreeNonUnitalNonAssocAlgebra.of k 1] = FreeNonUnitalNonAssocAlgebra.of k := by
      ext i; fin_cases i <;> rfl
    rw [harg, eval_of_eq_self] at hlin
    have hsum_eq : pAdd = ∑ i ∈ Finset.Icc 1 d, homogProj k (Fin 2) i pAdd :=
      (sum_homogProj_eq k (Fin 2) pAdd d le_rfl).symm
    have hlhs_sum : y • pAdd = ∑ i ∈ Finset.Icc 1 d, y • homogProj k (Fin 2) i pAdd := by
      conv_lhs => rw [hsum_eq, Finset.smul_sum]
    have hrhs_eval : FreeNonUnitalNonAssocAlgebra.eval
        ![y • FreeNonUnitalNonAssocAlgebra.of k 0,
          y • FreeNonUnitalNonAssocAlgebra.of k 1] pAdd =
        ∑ i ∈ Finset.Icc 1 d, (y ^ i) • homogProj k (Fin 2) i pAdd := by
      have hsc : ![y • FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
          y • FreeNonUnitalNonAssocAlgebra.of k 1] =
          fun i : Fin 2 ↦ y • FreeNonUnitalNonAssocAlgebra.of k i := by
        ext i; fin_cases i <;> rfl
      rw [hsc]; conv_lhs => rw [hsum_eq, FreeNonUnitalNonAssocAlgebra.eval_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        eval_scaleAll k (Fin 2) y (homogProj_mem k (Fin 2) i pAdd)
    rw [hlam, hlhs_sum, hrhs_eval] at hlin
    have hkill : ∀ j ∈ Finset.Icc 1 d, 2 ≤ j → homogProj k (Fin 2) j pAdd = 0 := fun j hj hj2 ↦ by
      have hproj := congrArg (homogProj k (Fin 2) j) hlin
      rw [homogProj_def,
        weightProj_sum_eq_of_mem FreeMagma.degree (Finset.Icc 1 d) _
          (fun i _ ↦ (homogSubmodule k (Fin 2) i).smul_mem _ (homogProj_mem k (Fin 2) i pAdd)) j hj,
        weightProj_sum_eq_of_mem FreeMagma.degree (Finset.Icc 1 d) _
          (fun i _ ↦ (homogSubmodule k (Fin 2) i).smul_mem _ (homogProj_mem k (Fin 2) i pAdd)) j hj]
        at hproj
      have hsub : (y ^ j - y) • homogProj k (Fin 2) j pAdd = 0 := by
        rw [sub_smul, ← hproj, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left
        (sub_ne_zero.mpr (hypow j hj2 (Finset.mem_Icc.mp hj).2))
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    by_cases hj1 : j = 1
    · subst hj1; exact homogProj_mem k (Fin 2) 1 pAdd
    · rw [hkill j hj (by have := (Finset.mem_Icc.mp hj).1; omega)]
      exact (homogSubmodule k (Fin 2) 1).zero_mem
  have hp := mem_homogSubmodule_one_fin2_eq pAdd hpAdd_deg1
  let α := pAdd.coeff (FreeMagma.of 0)
  let β := pAdd.coeff (FreeMagma.of 1)
  have h01_ne : FreeMagma.of (0 : Fin 2) ≠ FreeMagma.of 1 := fun h ↦ by cases h
  have hcomm := congrArg VerbalAlgebra.ofVerbal
    (add_comm (⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ : VerbalAlgebra W A2 hA2)
      ⟨FreeNonUnitalNonAssocAlgebra.of k 1⟩)
  rw [hverbal_add, hverbal_add] at hcomm
  have he1 : FreeNonUnitalNonAssocAlgebra.eval
      ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
        FreeNonUnitalNonAssocAlgebra.of k 1] pAdd = pAdd := by
    have harg : ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
        FreeNonUnitalNonAssocAlgebra.of k 1] = FreeNonUnitalNonAssocAlgebra.of k := by
      ext i; fin_cases i <;> rfl
    rw [harg, eval_of_eq_self]
  have he2 : FreeNonUnitalNonAssocAlgebra.eval
      ![FreeNonUnitalNonAssocAlgebra.of k (1 : Fin 2),
        FreeNonUnitalNonAssocAlgebra.of k 0] pAdd =
      α • FreeNonUnitalNonAssocAlgebra.of k 1 + β • FreeNonUnitalNonAssocAlgebra.of k 0 := by
    conv_lhs => rw [hp]
    simp [α, β, FreeNonUnitalNonAssocAlgebra.eval_add, FreeNonUnitalNonAssocAlgebra.eval_smul]
  rw [he1, he2] at hcomm
  have hαβ : α = β := by
    have hc := congrArg (fun p : A2 ↦ p.coeff (FreeMagma.of 0)) hcomm
    simpa [α, β, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single, h01_ne,
      h01_ne.symm] using hc
  have haz := congrArg VerbalAlgebra.ofVerbal
    (add_zero (⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ : VerbalAlgebra W A2 hA2))
  have hzeroV : (⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ + 0 : VerbalAlgebra W A2 hA2) =
      ⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ + ⟨0⟩ := by
    congr 1; exact VerbalAlgebra.ext hverbal0
  rw [hzeroV, hverbal_add] at haz
  have hez : FreeNonUnitalNonAssocAlgebra.eval
      ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2), 0] pAdd =
      α • FreeNonUnitalNonAssocAlgebra.of k 0 := by
    conv_lhs => rw [hp]; simp [α]
  rw [hez] at haz
  have hα1 : α = 1 := by
    have hc := congrArg (fun p : A2 ↦ p.coeff (FreeMagma.of 0)) haz
    simpa [α, FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single] using hc
  change pAdd = _
  rw [hp, show pAdd.coeff (FreeMagma.of 0) = 1 from hα1,
    show pAdd.coeff (FreeMagma.of 1) = 1 from hαβ.symm.trans hα1, one_smul, one_smul]

private lemma necessity_w_neg {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W)
    (hadd : freeOfFinEquiv k 2 (W LinearAlgFn.add) =
      FreeNonUnitalNonAssocAlgebra.of k 0 + FreeNonUnitalNonAssocAlgebra.of k 1) :
    freeOfFinEquiv k 1 (W LinearAlgFn.neg) = -FreeNonUnitalNonAssocAlgebra.of k 0 := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  have hVA2_mod := verbalAlgebra_models_of_admissible hW hA2
  let _ : NonUnitalNonAssocRing (VerbalAlgebra W A2 hA2) := nonUnitalNonAssocRingOfModels hVA2_mod
  have hverbal0 : (0 : VerbalAlgebra W A2 hA2).ofVerbal = 0 :=
    verbal_fin2_zero_ofVerbal hVA2_mod
  have hverbal_add : ∀ g₁ g₂ : A2,
      ((⟨g₁⟩ : VerbalAlgebra W A2 hA2) + ⟨g₂⟩).ofVerbal =
        FreeNonUnitalNonAssocAlgebra.eval ![g₁, g₂] (freeOfFinEquiv k 2 (W LinearAlgFn.add)) :=
    verbal_fin2_add_ofVerbal hVA2_mod
  have hneg_add := congrArg VerbalAlgebra.ofVerbal
    (neg_add_cancel (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2))
  have hnegV : (-⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ :
        VerbalAlgebra W A2 hA2).ofVerbal =
      FreeNonUnitalNonAssocAlgebra.eval ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)]
        (freeOfFinEquiv k 1 (W LinearAlgFn.neg)) := by
    have hmap : (-⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2) =
        Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.neg : (linearAlgLang k).Functions 1)
          ![⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩] := rfl
    rw [hmap, verbal_funMap_apply hA2 .neg, verbalOp_eq_eval]
    congr 1; funext i; fin_cases i; rfl
  have hlhs_add : ((-⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ +
        ⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2)).ofVerbal =
      (-⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2).ofVerbal +
        FreeNonUnitalNonAssocAlgebra.of k 0 := by
    change (⟨(-⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ :
        VerbalAlgebra W A2 hA2).ofVerbal⟩ + ⟨FreeNonUnitalNonAssocAlgebra.of k 0⟩ :
      VerbalAlgebra W A2 hA2).ofVerbal = _
    rw [hverbal_add, hadd, FreeNonUnitalNonAssocAlgebra.eval_add,
      FreeNonUnitalNonAssocAlgebra.eval_of, FreeNonUnitalNonAssocAlgebra.eval_of]
    rfl
  rw [hlhs_add, hverbal0, hnegV] at hneg_add
  have h1 := eq_neg_of_add_eq_zero_left hneg_add
  let emb : FreeNonUnitalNonAssocAlgebra k (Fin 1) →ₙₐ[k] A2 :=
    FreeNonUnitalNonAssocAlgebra.lift k fun _ : Fin 1 ↦ FreeNonUnitalNonAssocAlgebra.of k 0
  let proj : A2 →ₙₐ[k] FreeNonUnitalNonAssocAlgebra k (Fin 1) :=
    FreeNonUnitalNonAssocAlgebra.lift k fun _ : Fin 2 ↦ FreeNonUnitalNonAssocAlgebra.of k 0
  have hproj_emb : proj.comp emb = NonUnitalAlgHom.id k (FreeNonUnitalNonAssocAlgebra k (Fin 1)) :=
    FreeNonUnitalNonAssocAlgebra.hom_ext k fun i ↦ by
      fin_cases i
      change proj (emb (FreeNonUnitalNonAssocAlgebra.of k 0)) = FreeNonUnitalNonAssocAlgebra.of k 0
      dsimp only [emb, proj]
      rw [FreeNonUnitalNonAssocAlgebra.lift_of_apply, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  have h2 := congrArg proj h1
  have hLHS : proj (FreeNonUnitalNonAssocAlgebra.eval
      ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)] (freeOfFinEquiv k 1 (W LinearAlgFn.neg))) =
      freeOfFinEquiv k 1 (W LinearAlgFn.neg) := by
    have hev : FreeNonUnitalNonAssocAlgebra.eval ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)]
        (freeOfFinEquiv k 1 (W LinearAlgFn.neg)) =
        emb (freeOfFinEquiv k 1 (W LinearAlgFn.neg)) := by
      have hfn : ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)] =
          fun _ : Fin 1 ↦ FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [FreeNonUnitalNonAssocAlgebra.eval_def, hfn]
    rw [hev]
    change (proj.comp emb) (freeOfFinEquiv k 1 (W LinearAlgFn.neg)) = _
    rw [hproj_emb]; rfl
  refine hLHS.symm.trans (h2.trans ?_)
  rw [map_neg]
  dsimp only [proj]
  rw [FreeNonUnitalNonAssocAlgebra.lift_of_apply]

private lemma necessity_w_add_neg [Infinite k] {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) {φFun : k → k}
    (hsmul : ∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
      φFun c • FreeNonUnitalNonAssocAlgebra.of k 0)
    (hφ_surj : Function.Surjective φFun) :
    freeOfFinEquiv k 2 (W LinearAlgFn.add) =
        FreeNonUnitalNonAssocAlgebra.of k 0 + FreeNonUnitalNonAssocAlgebra.of k 1 ∧
      freeOfFinEquiv k 1 (W LinearAlgFn.neg) = -FreeNonUnitalNonAssocAlgebra.of k 0 :=
  have hadd := necessity_w_add hW hsmul hφ_surj
  ⟨hadd, necessity_w_neg hW hadd⟩

private lemma necessity_w_mul [Infinite k] {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) {φFun : k → k}
    (hsmul : ∀ c : k, freeOfFinEquiv k 1 (W (LinearAlgFn.smul c)) =
      φFun c • FreeNonUnitalNonAssocAlgebra.of k 0)
    (hφ_surj : Function.Surjective φFun) :
    ∃ a b : k, freeOfFinEquiv k 2 (W LinearAlgFn.mul) =
      a • (FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1) +
      b • (FreeNonUnitalNonAssocAlgebra.of k 1 * FreeNonUnitalNonAssocAlgebra.of k 0) := by
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  have hVA2_mod := verbalAlgebra_models_of_admissible hW hA2
  let _ : NonUnitalNonAssocRing (VerbalAlgebra W A2 hA2) := nonUnitalNonAssocRingOfModels hVA2_mod
  let _ : Module k (VerbalAlgebra W A2 hA2) := moduleOfModels hVA2_mod
  let _ : IsScalarTower k (VerbalAlgebra W A2 hA2) (VerbalAlgebra W A2 hA2) :=
    isScalarTowerOfModels hVA2_mod
  let _ : SMulCommClass k (VerbalAlgebra W A2 hA2) (VerbalAlgebra W A2 hA2) :=
    smulCommClassOfModels hVA2_mod
  let pMul : A2 := freeOfFinEquiv k 2 (W LinearAlgFn.mul)
  have hverbal_mul : ∀ g₁ g₂ : A2,
      ((⟨g₁⟩ : VerbalAlgebra W A2 hA2) * ⟨g₂⟩).ofVerbal =
        FreeNonUnitalNonAssocAlgebra.eval ![g₁, g₂] pMul := fun g₁ g₂ ↦ by
    have hmap : (⟨g₁⟩ : VerbalAlgebra W A2 hA2) * ⟨g₂⟩ =
        Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![⟨g₁⟩, ⟨g₂⟩] := rfl
    rw [hmap, verbal_funMap_apply hA2 .mul, verbalOp_eq_eval]
    congr 1; funext i; fin_cases i <;> rfl
  have hverbal_smul : ∀ (c : k) (g : A2),
      (c • (⟨g⟩ : VerbalAlgebra W A2 hA2)).ofVerbal = φFun c • g :=
    verbal_fin2_smul_ofVerbal hVA2_mod hsmul
  have harg : ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
      FreeNonUnitalNonAssocAlgebra.of k 1] = FreeNonUnitalNonAssocAlgebra.of k := by
    ext i; fin_cases i <;> rfl
  have hvar : ∀ s : Fin 2, pMul ∈ varDegSubmodule k (Fin 2) s 1 := fun s ↦ by
    let d := FreeNonUnitalNonAssocAlgebra.degree pMul
    obtain ⟨y, _, hy1, hypow⟩ := exists_ne_zero_ne_one_pow_ne_self (k := k) d
    obtain ⟨lam, hlam⟩ := hφ_surj y
    have hbil : FreeNonUnitalNonAssocAlgebra.eval
          (if s = 0 then
            ![y • FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
              FreeNonUnitalNonAssocAlgebra.of k 1]
          else
            ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
              y • FreeNonUnitalNonAssocAlgebra.of k 1]) pMul =
        y • pMul := by
      fin_cases s
      · have h := congrArg VerbalAlgebra.ofVerbal
          (smul_mul_assoc lam
            (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2)
            ⟨FreeNonUnitalNonAssocAlgebra.of k 1⟩)
        rw [hverbal_smul, hverbal_mul, hverbal_mul, hverbal_smul, harg, eval_of_eq_self, hlam]
          at h
        simpa using h
      · have h := congrArg VerbalAlgebra.ofVerbal
          (mul_smul_comm lam
            (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2)⟩ : VerbalAlgebra W A2 hA2)
            ⟨FreeNonUnitalNonAssocAlgebra.of k 1⟩)
        rw [hverbal_smul, hverbal_mul, hverbal_mul, hverbal_smul, harg, eval_of_eq_self, hlam]
          at h
        simpa using h
    have hsum_eq : pMul = ∑ i ∈ Finset.range (d + 1), varHomogProj k (Fin 2) s i pMul :=
      (sum_varHomogProj_eq k (Fin 2) s pMul).symm
    have hrhs_sum : y • pMul =
        ∑ i ∈ Finset.range (d + 1), y • varHomogProj k (Fin 2) s i pMul := by
      conv_lhs => rw [hsum_eq, Finset.smul_sum]
    have hsc : (if s = 0 then
          ![y • FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
            FreeNonUnitalNonAssocAlgebra.of k 1]
        else
          ![FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2),
            y • FreeNonUnitalNonAssocAlgebra.of k 1]) =
        fun x : Fin 2 ↦ if x = s then y • FreeNonUnitalNonAssocAlgebra.of k x else
          FreeNonUnitalNonAssocAlgebra.of k x := by
      fin_cases s <;> ext i <;> fin_cases i <;> simp
    have hlhs_eval : FreeNonUnitalNonAssocAlgebra.eval
        (fun x : Fin 2 ↦ if x = s then y • FreeNonUnitalNonAssocAlgebra.of k x else
          FreeNonUnitalNonAssocAlgebra.of k x) pMul =
        ∑ i ∈ Finset.range (d + 1), (y ^ i) • varHomogProj k (Fin 2) s i pMul := by
      conv_lhs => rw [hsum_eq, FreeNonUnitalNonAssocAlgebra.eval_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        eval_scaleOne k (Fin 2) s y (varHomogProj_mem k (Fin 2) s i pMul)
    have hbil' : (∑ i ∈ Finset.range (d + 1), (y ^ i) • varHomogProj k (Fin 2) s i pMul) =
        ∑ i ∈ Finset.range (d + 1), y • varHomogProj k (Fin 2) s i pMul := by
      rw [← hlhs_eval, ← hsc, ← hrhs_sum, hbil]
    have hkill : ∀ j ∈ Finset.range (d + 1), j ≠ 1 → varHomogProj k (Fin 2) s j pMul = 0 :=
      fun j hj hj1 ↦ by
        have hproj := congrArg (varHomogProj k (Fin 2) s j) hbil'
        rw [varHomogProj_def,
          weightProj_sum_eq_of_mem (fun w ↦ w.varCount s) (Finset.range (d + 1)) _
            (fun i _ ↦ (varDegSubmodule k (Fin 2) s i).smul_mem _
              (varHomogProj_mem k (Fin 2) s i pMul)) j hj,
          weightProj_sum_eq_of_mem (fun w ↦ w.varCount s) (Finset.range (d + 1)) _
            (fun i _ ↦ (varDegSubmodule k (Fin 2) s i).smul_mem _
              (varHomogProj_mem k (Fin 2) s i pMul)) j hj] at hproj
        have hsub : (y ^ j - y) • varHomogProj k (Fin 2) s j pMul = 0 := by
          rw [sub_smul, hproj, sub_self]
        have hne : y ^ j - y ≠ 0 := sub_ne_zero.mpr <| by
          rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
          · have : j = 0 := by omega
            subst this; simpa using hy1.symm
          · exact absurd rfl hj1
          · exact hypow j hj2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        exact (smul_eq_zero.mp hsub).resolve_left hne
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    by_cases hj1 : j = 1
    · subst hj1; exact varHomogProj_mem k (Fin 2) s 1 pMul
    · rw [hkill j hj hj1]; exact (varDegSubmodule k (Fin 2) s 1).zero_mem
  exact ⟨_, _, mem_varDeg_fin2_eq pMul (hvar 0) (hvar 1)⟩

private lemma necessity_a_ne_pm_b {W : WordFamily (linearAlgVariety k)}
    (hW : IsAdmissibleWordFamily W) {a b : k}
    (hmul : freeOfFinEquiv k 2 (W LinearAlgFn.mul) =
      a • (FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1) +
      b • (FreeNonUnitalNonAssocAlgebra.of k 1 * FreeNonUnitalNonAssocAlgebra.of k 0)) :
    a ≠ b ∧ a ≠ -b := by
  let V := linearAlgVariety k
  let A2 := FreeNonUnitalNonAssocAlgebra k (Fin 2)
  let hA2 := linearAlgVariety_models_ofAlg k A2
  let X₂ := FreeAlgObj.ofRange V 2
  let σ₂ : X₂.carrier ≃[linearAlgLang k] VerbalAlgebra W X₂.carrier X₂.models :=
    admissibleIso hW X₂
  let eX₂ : X₂.carrier ≃[linearAlgLang k] A2 := freeOfFinEquiv k 2
  let x₀ : X₂.carrier := FreeAlgObj.finGen V 2 0
  let x₁ : X₂.carrier := FreeAlgObj.finGen V 2 1
  have hx0 : eX₂ x₀ = FreeNonUnitalNonAssocAlgebra.of k 0 := freeOfFinEquiv_finGen k 2 0
  have hx1 : eX₂ x₁ = FreeNonUnitalNonAssocAlgebra.of k 1 := freeOfFinEquiv_finGen k 2 1
  have heX₂_mul : ∀ u v : X₂.carrier,
      eX₂ (Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![u, v]) = eX₂ u * eX₂ v := fun u v ↦
    (eX₂.map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![u, v]).trans
      (funMap_linearAlgFn_mul (eX₂ ∘ ![u, v]))
  have heX₂_zero :
      eX₂ (Structure.funMap (L := linearAlgLang k)
        (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default) = 0 :=
    (eX₂.map_fun (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default).trans
      (funMap_linearAlgFn_zero (eX₂ ∘ default))
  have hev_mul : ∀ u v : X₂.carrier,
      eX₂ (verbalOp (W LinearAlgFn.mul) X₂.models ![u, v]) =
        a • (eX₂ u * eX₂ v) + b • (eX₂ v * eX₂ u) := fun u v ↦ by
    have h1 := map_verbalOp (W LinearAlgFn.mul) X₂.models hA2 eX₂.toHom ![u, v]
    have hl : (eX₂.toHom ∘ ![u, v]) = ![eX₂ u, eX₂ v] := by ext i; fin_cases i <;> rfl
    rw [hl] at h1
    let _ := linearAlgStructureOfAlg k A2
    change eX₂ (verbalOp (W LinearAlgFn.mul) X₂.models ![u, v]) =
      verbalOp (W LinearAlgFn.mul) hA2 ![eX₂ u, eX₂ v] at h1
    rw [h1, verbalOp_eq_eval, hmul]
    simp only [FreeNonUnitalNonAssocAlgebra.eval_add, FreeNonUnitalNonAssocAlgebra.eval_smul,
      FreeNonUnitalNonAssocAlgebra.eval_mul, FreeNonUnitalNonAssocAlgebra.eval_of,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · have hmul_comm : σ₂ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₀, x₁]) =
        σ₂ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₁, x₀]) := by
      apply VerbalAlgebra.ext
      have hs1 := congrArg VerbalAlgebra.ofVerbal
        (σ₂.map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₀, x₁])
      have hs2 := congrArg VerbalAlgebra.ofVerbal
        (σ₂.map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₁, x₀])
      rw [verbal_funMap_apply X₂.models .mul] at hs1 hs2
      have h01 : (fun i : Fin 2 ↦ ((σ₂ ∘ ![x₀, x₁]) i).ofVerbal) = ![x₀, x₁] := by
        ext i; fin_cases i <;> exact admissibleIso_finGen hW 2 _
      have h10 : (fun i : Fin 2 ↦ ((σ₂ ∘ ![x₁, x₀]) i).ofVerbal) = ![x₁, x₀] := by
        ext i; fin_cases i <;> exact admissibleIso_finGen hW 2 _
      rw [h01] at hs1; rw [h10] at hs2
      rw [hs1, hs2]
      apply eX₂.injective
      rw [hev_mul x₀ x₁, hev_mul x₁ x₀, hab, add_comm]
    have hfree_eq := congrArg eX₂ (σ₂.injective hmul_comm)
    rw [heX₂_mul, heX₂_mul, hx0, hx1] at hfree_eq
    have hc := congrArg (fun p : A2 ↦ p.coeff (FreeMagma.of 0 * FreeMagma.of 1)) hfree_eq
    have hne : (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0) ≠
        (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) := by intro h; injection h with h0; cases h0
    have hlhs : (FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2) *
        FreeNonUnitalNonAssocAlgebra.of k 1).coeff (FreeMagma.of 0 * FreeMagma.of 1) = 1 := by
      simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single]
    have hrhs : (FreeNonUnitalNonAssocAlgebra.of k (1 : Fin 2) *
        FreeNonUnitalNonAssocAlgebra.of k 0).coeff (FreeMagma.of 0 * FreeMagma.of 1) = 0 := by
      simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single, hne]
    rw [hlhs, hrhs] at hc
    exact one_ne_zero hc
  · have hmul0 : σ₂ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₀, x₀]) =
        σ₂ (Structure.funMap (L := linearAlgLang k)
          (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default) := by
      apply VerbalAlgebra.ext
      have hs1 := congrArg VerbalAlgebra.ofVerbal
        (σ₂.map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2) ![x₀, x₀])
      have hs2 := congrArg VerbalAlgebra.ofVerbal
        (σ₂.map_fun (LinearAlgFn.zero : (linearAlgLang k).Functions 0) default)
      rw [verbal_funMap_apply X₂.models .mul] at hs1
      rw [verbal_funMap_apply X₂.models .zero] at hs2
      have h00 : (fun i : Fin 2 ↦ ((σ₂ ∘ ![x₀, x₀]) i).ofVerbal) = ![x₀, x₀] := by
        ext i; fin_cases i <;> exact admissibleIso_finGen hW 2 _
      have hdef : (fun i : Fin 0 ↦ ((σ₂ ∘ (default : Fin 0 → X₂.carrier)) i).ofVerbal) =
          default := by
        ext i; exact Fin.elim0 i
      rw [h00] at hs1; rw [hdef] at hs2
      rw [hs1, hs2]
      apply eX₂.injective
      have h0 := map_verbalOp (W LinearAlgFn.zero) X₂.models hA2 eX₂.toHom default
      change eX₂ (verbalOp (W LinearAlgFn.zero) X₂.models default) =
        verbalOp (W LinearAlgFn.zero) hA2 (eX₂.toHom ∘ default) at h0
      let _ := linearAlgStructureOfAlg k A2
      rw [h0, verbalOp_eq_eval, necessity_w_zero, FreeNonUnitalNonAssocAlgebra.eval_zero,
        hev_mul x₀ x₀, hab, neg_smul, neg_add_cancel]
    have hfree_eq := congrArg eX₂ (σ₂.injective hmul0)
    rw [heX₂_mul, heX₂_zero, hx0] at hfree_eq
    have hc := congrArg (fun p : A2 ↦ p.coeff (FreeMagma.of 0 * FreeMagma.of 0)) hfree_eq
    have hlhs : (FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 2) *
        FreeNonUnitalNonAssocAlgebra.of k 0).coeff (FreeMagma.of 0 * FreeMagma.of 0) = 1 := by
      simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single]
    rw [hlhs, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc

/-- Over any infinite field `k`, every admissible word family `W : WordFamily (linearAlgVariety k)`
has the canonical parametric form `linearAlgWordFamily φ a b` with `φ : RingAut k`, `a, b : k`,
`a ≠ b`, and `a ≠ -b`. -/
theorem linearAlgWordFamily_eq_of_isAdmissibleWordFamily [Infinite k]
    {W : WordFamily (linearAlgVariety k)} (hW : IsAdmissibleWordFamily W) :
    ∃ (φ : RingAut k) (a b : k), a ≠ b ∧ a ≠ -b ∧
      @Eq (WordFamily (linearAlgVariety k)) W (linearAlgWordFamily φ a b) := by
  obtain ⟨φFun, hsmul, hφ0, hφ1, hφ_mul⟩ := necessity_w_smul hW
  have hφ_surj := necessity_phi_surj hW hsmul hφ0
  obtain ⟨hadd, hneg⟩ := necessity_w_add_neg hW hsmul hφ_surj
  obtain ⟨a, b, hmul⟩ := necessity_w_mul hW hsmul hφ_surj
  obtain ⟨hab₁, hab₂⟩ := necessity_a_ne_pm_b hW hmul
  have hφ_add : ∀ c d : k, φFun (c + d) = φFun c + φFun d := fun c d ↦ by
    let A1 := FreeNonUnitalNonAssocAlgebra k (Fin 1)
    let hA1 := linearAlgVariety_models_ofAlg k A1
    have hVA1_mod := verbalAlgebra_models_of_admissible hW hA1
    let _ : NonUnitalNonAssocRing (VerbalAlgebra W A1 hA1) := nonUnitalNonAssocRingOfModels hVA1_mod
    let _ : Module k (VerbalAlgebra W A1 hA1) := moduleOfModels hVA1_mod
    have hsm : ∀ (t : k) (g : A1),
        (t • (⟨g⟩ : VerbalAlgebra W A1 hA1)).ofVerbal = φFun t • g := fun t g ↦ by
      have hmap : t • (⟨g⟩ : VerbalAlgebra W A1 hA1) =
          Structure.funMap (L := linearAlgLang k)
            (LinearAlgFn.smul t : (linearAlgLang k).Functions 1) ![⟨g⟩] := rfl
      rw [hmap, verbal_funMap_apply hA1 (.smul t), verbalOp_eq_eval, hsmul t,
        FreeNonUnitalNonAssocAlgebra.eval_smul, FreeNonUnitalNonAssocAlgebra.eval_of]
      rfl
    have had : ∀ g₁ g₂ : A1, ((⟨g₁⟩ : VerbalAlgebra W A1 hA1) + ⟨g₂⟩).ofVerbal = g₁ + g₂ :=
      fun g₁ g₂ ↦ by
        have hmap : (⟨g₁⟩ : VerbalAlgebra W A1 hA1) + ⟨g₂⟩ =
            Structure.funMap (L := linearAlgLang k)
              (LinearAlgFn.add : (linearAlgLang k).Functions 2) ![⟨g₁⟩, ⟨g₂⟩] := rfl
        rw [hmap, verbal_funMap_apply hA1 .add, verbalOp_eq_eval, hadd,
          FreeNonUnitalNonAssocAlgebra.eval_add, FreeNonUnitalNonAssocAlgebra.eval_of,
          FreeNonUnitalNonAssocAlgebra.eval_of]
        rfl
    have h := congrArg VerbalAlgebra.ofVerbal
      (add_smul c d (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 1)⟩ : VerbalAlgebra W A1 hA1))
    rw [hsm] at h
    have hcr : (c • (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 1)⟩ : VerbalAlgebra W A1 hA1) +
          d • ⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 1)⟩).ofVerbal =
        φFun c • FreeNonUnitalNonAssocAlgebra.of k 0 +
          φFun d • FreeNonUnitalNonAssocAlgebra.of k 0 := by
      have hc1 : (c • (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 1)⟩ :
          VerbalAlgebra W A1 hA1)) = ⟨φFun c • FreeNonUnitalNonAssocAlgebra.of k 0⟩ :=
        VerbalAlgebra.ext (hsm c _)
      have hd1 : (d • (⟨FreeNonUnitalNonAssocAlgebra.of k (0 : Fin 1)⟩ :
          VerbalAlgebra W A1 hA1)) = ⟨φFun d • FreeNonUnitalNonAssocAlgebra.of k 0⟩ :=
        VerbalAlgebra.ext (hsm d _)
      rw [hc1, hd1, had]
    rw [hcr, ← add_smul] at h
    have hc := congrArg (fun p : A1 ↦ p.coeff (FreeMagma.of 0)) h
    rwa [coeff_smul_of, coeff_smul_of] at hc
  let φHom : k →+* k :=
    { toFun := φFun
      map_one' := hφ1
      map_mul' := hφ_mul
      map_zero' := hφ0
      map_add' := hφ_add }
  let φ : RingAut k := RingEquiv.ofBijective φHom ⟨φHom.injective, hφ_surj⟩
  refine ⟨φ, a, b, hab₁, hab₂, ?_⟩
  funext n ω
  cases ω with
  | zero => exact (freeOfFinEquiv k 0).injective (necessity_w_zero.trans (by simp))
  | neg => exact (freeOfFinEquiv k 1).injective (hneg.trans (by simp))
  | smul c =>
    refine (freeOfFinEquiv k 1).injective ((hsmul c).trans ?_)
    have hφeq : φ c = φFun c := RingEquiv.ofBijective_apply (f := φHom) ⟨φHom.injective, hφ_surj⟩ c
    rw [freeOfFinEquiv_linearAlgWordFamily_smul, hφeq]
  | add => exact (freeOfFinEquiv k 2).injective (hadd.trans (by simp))
  | mul => exact (freeOfFinEquiv k 2).injective (hmul.trans (by simp))

/-- Over an infinite field `k`, a word family `W` of `linearAlgVariety k` is admissible if and
only if `W = linearAlgWordFamily φ a b` for some `φ : RingAut k` and `a, b : k` with `a ≠ b` and
`a ≠ -b`. -/
theorem isAdmissibleWordFamily_linearAlgVariety_iff [Infinite k]
    (W : WordFamily (linearAlgVariety k)) :
    IsAdmissibleWordFamily W ↔
      ∃ (φ : RingAut k) (a b : k), a ≠ b ∧ a ≠ -b ∧
        @Eq (WordFamily (linearAlgVariety k)) W (linearAlgWordFamily φ a b) :=
  ⟨linearAlgWordFamily_eq_of_isAdmissibleWordFamily,
    by rintro ⟨φ, a, b, hab₁, hab₂, heq⟩
       rw [heq]
       exact isAdmissibleWordFamily_linearAlgWordFamily φ a b hab₁ hab₂⟩

end Necessity

end Papers.arxiv_1106_4853
