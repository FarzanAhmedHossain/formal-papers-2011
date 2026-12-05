module

public import Papers.arxiv_1106_4853.LinearAlgBridge
public import Papers.arxiv_1106_4853.VerbalAlgGeom
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Graded Structure, IBN Property, and Monomial Substitution in Free Linear Algebras

This module formalizes Section 3 (graded decomposition, ideal powers, the IBN property via
$\dim(F/F^2) = |X|$, Lemma 3.1 on positional leaf substitution, and Corollary 1 on degree
multiplication under univariate substitution) of A. Tsurkov, *Automorphic Equivalence of Linear
Algebras* (`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain).

## Main declarations

- `weightSubmodule`, `weightProj`, `sum_weightProj_eq`: generic weight grading and projections on
  `FreeNonUnitalNonAssocAlgebra k X`.
- `homogSubmodule`, `homogProj`, `homogSubmoduleDecomposition`, `homogSubmodule_isInternal`,
  `varDegSubmodule`, `varHomogProj`, `degLeqSubmodule`, `finite_degLeqSubmodule`:
  direct-sum decomposition $F(X) = \bigoplus_{i=1}^\infty F_i$, variable-degree projections, and
  finite-dimensionality of $\bigoplus_{i=1}^m F_i$.
- `idealPowSubmodule`, `idealPow`, `map_idealPowSubmodule`, `equiv_idealPowSubmodule`: two-sided
  ideal powers $F^j = \bigoplus_{i \ge j} F_i$ and invariance under homomorphisms/isomorphisms.
- `quotIdealPowTwoEquivFinsupp`, `finrank_quot_idealPowTwo`, `hasIBN_linearAlgVariety`:
  $|X| = \dim(F/F^2)$ and the IBN property for `linearAlgVariety k`.
- `substLeaves`, `substLeavesFin`, `degree_substLeaves`, `substLeavesFin_inj`,
  `substLeaves_eq_iff`: Lemma 3.1 on injectivity of positional leaf substitution in $F(x)$.
- `degree_eval_const_of_ne_zero`, `eval_const_mem_homogSubmodule_one_iff_of_ne_zero`,
  `eval_const_mem_homogSubmodule_one_iff`, `cor1_counterexample_left_zero`,
  `cor1_counterexample_right_zero`: Corollary 1 on $\deg(f(g)) = \deg(f)\deg(g)$, its sharp
  repaired characterization, and counterexamples when $f = 0$ or $g = 0$.

## Source correspondence

All references are to `main.tex`:
- Section 3 (`\label{operations_in_linear_alg}`, lines 376–388): `homogSubmodule`,
  `homogSubmodule_isInternal`, `idealPow`, `finrank_quot_idealPowTwo`, `hasIBN_linearAlgVariety`.
- Lemma 3.1 (`\label{monomials}`, lines 393–440): `substLeaves`, `substLeavesFin_inj`,
  `substLeaves_eq_iff`.
- Corollary 1 (`\label{substitute}`, lines 442–497): `degree_eval_const_of_ne_zero`,
  `eval_const_mem_homogSubmodule_one_iff_of_ne_zero`, `eval_const_mem_homogSubmodule_one_iff`,
  `cor1_counterexample_left_zero`, `cor1_counterexample_right_zero`.

## Formalization notes

- Section 3, Corollary 1 (`\label{substitute}`, `arXiv:1106.4853v2`, lines 442–447):
  the biconditional $f(g(x)) \in F_1 \iff f(x), g(x) \in F_1$ omits the nonzero hypothesis on $f$
  and $g$ (implicitly assumed at lines 455–456). When $f = 0$ and $g = x^2$ (or $f = x^2$ and
  $g = 0$), $f(g(x)) = 0 \in F_1$ while $g \notin F_1$ (respectively $f \notin F_1$). Repaired in
  `eval_const_mem_homogSubmodule_one_iff_of_ne_zero` and `eval_const_mem_homogSubmodule_one_iff`.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
open scoped DirectSum MonoidAlgebra Pointwise
open FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

universe u v w

/-! ### 1. Weight Grading, Homogeneous Components, and Variable Scaling -/

section WeightGrading

variable (k : Type u) [Field k] (X : Type v)

private lemma freeNonUnital_eq_sum_support (p : FreeNonUnitalNonAssocAlgebra k X) :
    p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p, MonoidAlgebra.single w (p.coeff w) :=
  MonoidAlgebra.coeff_inj.mp (by rw [MonoidAlgebra.coeff_sum]; exact (Finsupp.sum_single _).symm)

private lemma mem_support_finset_sum {ι α : Type*} (s : Finset ι)
    (f : ι → FreeNonUnitalNonAssocAlgebra k α) {w : FreeMagma α}
    (hw : w ∈ FreeNonUnitalNonAssocAlgebra.support (∑ i ∈ s, f i)) :
    ∃ i ∈ s, w ∈ FreeNonUnitalNonAssocAlgebra.support (f i) := by
  by_contra hnot
  push Not at hnot
  apply FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hw
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_contra hne
  exact hnot i hi (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne)

/-- Submodule of `FreeNonUnitalNonAssocAlgebra k X` spanned by words `w` with `wt w = i`. -/
def weightSubmodule (wt : FreeMagma X → ℕ) (i : ℕ) :
    Submodule k (FreeNonUnitalNonAssocAlgebra k X) where
  carrier := { p | ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, wt w = i }
  zero_mem' := by simp
  add_mem' {p q} hp hq w hw := by
    rcases FreeNonUnitalNonAssocAlgebra.mem_support_add hw with h | h
    exacts [hp w h, hq w h]
  smul_mem' c {p} hp w hw := hp w (Finsupp.support_smul hw)

@[simp, grind =] theorem mem_weightSubmodule_iff {wt : FreeMagma X → ℕ} {i : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} :
    p ∈ weightSubmodule k X wt i ↔
      ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, wt w = i :=
  Iff.rfl

theorem single_mem_weightSubmodule {wt : FreeMagma X → ℕ} {w : FreeMagma X} {c : k} {i : ℕ}
    (hw : wt w = i) :
    (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra k X) ∈
      weightSubmodule k X wt i := fun _ hu ↦ by
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu), hw]

/-- Linear projection onto `weightSubmodule k X wt i`. -/
noncomputable def weightProj (wt : FreeMagma X → ℕ) (i : ℕ) :
    FreeNonUnitalNonAssocAlgebra k X →ₗ[k] FreeNonUnitalNonAssocAlgebra k X := by
  classical
  exact
    { toFun := fun p ↦ (MonoidAlgebra.coeffLinearEquiv k).symm
        (Finsupp.filter (fun w ↦ wt w = i) p.coeff)
      map_add' := fun p q ↦ by
        apply MonoidAlgebra.coeff_inj.mp
        ext w
        change (Finsupp.filter (fun w ↦ wt w = i) (p + q).coeff) w =
          (Finsupp.filter (fun w ↦ wt w = i) p.coeff) w +
          (Finsupp.filter (fun w ↦ wt w = i) q.coeff) w
        simp only [Finsupp.filter_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c p ↦ by
        apply MonoidAlgebra.coeff_inj.mp
        ext w
        change (Finsupp.filter (fun w ↦ wt w = i) (c • p).coeff) w =
          c * (Finsupp.filter (fun w ↦ wt w = i) p.coeff) w
        simp only [Finsupp.filter_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        split_ifs <;> simp }

theorem weightProj_coeff {wt : FreeMagma X → ℕ} {i : ℕ}
    (p : FreeNonUnitalNonAssocAlgebra k X) (w : FreeMagma X) :
    (weightProj k X wt i p).coeff w = if wt w = i then p.coeff w else 0 := by
  classical
  change (Finsupp.filter (fun u ↦ wt u = i) p.coeff) w = _
  simp [Finsupp.filter_apply]

theorem weightProj_mem {wt : FreeMagma X → ℕ} {i : ℕ}
    (p : FreeNonUnitalNonAssocAlgebra k X) :
    weightProj k X wt i p ∈ weightSubmodule k X wt i := by
  intro w hw
  rw [FreeNonUnitalNonAssocAlgebra.mem_support_iff, weightProj_coeff] at hw
  by_contra hne
  simp [hne] at hw

@[simp] theorem weightProj_single {wt : FreeMagma X → ℕ} {i : ℕ} (w : FreeMagma X) (c : k) :
    weightProj k X wt i (MonoidAlgebra.single w c) =
      if wt w = i then MonoidAlgebra.single w c else 0 := by
  classical
  apply MonoidAlgebra.coeff_inj.mp
  ext u
  rw [weightProj_coeff]
  by_cases hu : wt u = i <;> by_cases hw : wt w = i
  · simp [hu, hw]
  · simp only [hu, hw, ↓reduceIte, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero,
      Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with heq
    · subst heq; exact absurd hu hw
    · rfl
  · simp only [hu, hw, ↓reduceIte, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · subst heq; exact absurd hw hu
    · rfl
  · simp [hu, hw]

theorem weightProj_of_mem {wt : FreeMagma X → ℕ} {i : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} (hp : p ∈ weightSubmodule k X wt i) :
    weightProj k X wt i p = p := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  rw [weightProj_coeff]
  split_ifs with hd
  · rfl
  · by_contra hne
    exact hd (hp w (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr (Ne.symm hne)))

theorem weightProj_of_mem_ne {wt : FreeMagma X → ℕ} {i j : ℕ} (hij : i ≠ j)
    {p : FreeNonUnitalNonAssocAlgebra k X} (hp : p ∈ weightSubmodule k X wt j) :
    weightProj k X wt i p = 0 := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  rw [weightProj_coeff, MonoidAlgebra.coeff_zero]
  split_ifs with hd
  · by_contra hne
    exact hij (hd.symm.trans (hp w (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne)))
  · rfl

/-- Summing weight projections `weightProj k X wt i p` over a finset `s` containing the weights
of all words in the support of `p` recovers `p`. -/
theorem sum_weightProj_eq {wt : FreeMagma X → ℕ} (s : Finset ℕ)
    {p : FreeNonUnitalNonAssocAlgebra k X}
    (hs : ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, wt w ∈ s) :
    ∑ i ∈ s, weightProj k X wt i p = p := by
  apply MonoidAlgebra.coeff_inj.mp
  ext w
  rw [MonoidAlgebra.coeff_sum]
  change (∑ i ∈ s, (weightProj k X wt i p).coeff) w = p.coeff w
  rw [Finset.sum_apply']
  simp_rw [weightProj_coeff]
  by_cases hp : p.coeff w = 0
  · simp [hp]
  · have hmem := hs w (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hp)
    rw [Finset.sum_eq_single (wt w)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exact absurd hmem hnot

/-- Homogeneous component $F_i \subseteq F(X)$ of total degree `i`. -/
def homogSubmodule (i : ℕ) : Submodule k (FreeNonUnitalNonAssocAlgebra k X) :=
  weightSubmodule k X FreeMagma.degree i

/-- Definitional equality for `homogSubmodule`. -/
theorem homogSubmodule_def (i : ℕ) :
    homogSubmodule k X i = weightSubmodule k X FreeMagma.degree i := rfl

/-- Linear projection onto the degree-`i` homogeneous component $F_i$. -/
noncomputable def homogProj (i : ℕ) :
    FreeNonUnitalNonAssocAlgebra k X →ₗ[k] FreeNonUnitalNonAssocAlgebra k X :=
  weightProj k X FreeMagma.degree i

/-- Definitional equality for `homogProj`. -/
theorem homogProj_def (i : ℕ) :
    homogProj k X i = weightProj k X FreeMagma.degree i := rfl

theorem homogProj_mem (i : ℕ) (p : FreeNonUnitalNonAssocAlgebra k X) :
    homogProj k X i p ∈ homogSubmodule k X i :=
  weightProj_mem k X p

theorem homogProj_of_mem {i : ℕ} {p : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ homogSubmodule k X i) : homogProj k X i p = p :=
  weightProj_of_mem k X hp

theorem homogProj_of_mem_ne {i j : ℕ} (hij : i ≠ j) {p : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ homogSubmodule k X j) : homogProj k X i p = 0 :=
  weightProj_of_mem_ne k X hij hp

@[simp, grind =] theorem mem_homogSubmodule_iff {i : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} :
    p ∈ homogSubmodule k X i ↔ ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, w.degree = i :=
  Iff.rfl

@[simp] theorem homogSubmodule_zero :
    homogSubmodule k X 0 = (⊥ : Submodule k (FreeNonUnitalNonAssocAlgebra k X)) := by
  ext p
  simp only [mem_homogSubmodule_iff, Submodule.mem_bot]
  constructor
  · intro hp
    by_contra hne
    obtain ⟨w, hw⟩ := FreeNonUnitalNonAssocAlgebra.support_nonempty_iff.mpr hne
    have hpos := w.degree_pos
    have h0 := hp w hw
    omega
  · rintro rfl w hw
    simp at hw

theorem single_mem_homogSubmodule {w : FreeMagma X} {c : k} {i : ℕ} (hw : w.degree = i) :
    (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra k X) ∈ homogSubmodule k X i :=
  single_mem_weightSubmodule k X hw

theorem of_mem_homogSubmodule (x : X) :
    FreeNonUnitalNonAssocAlgebra.of k x ∈ homogSubmodule k X 1 :=
  single_mem_homogSubmodule k X (FreeMagma.degree_of x)

theorem mul_mem_homogSubmodule {i j : ℕ} {p q : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ homogSubmodule k X i) (hq : q ∈ homogSubmodule k X j) :
    p * q ∈ homogSubmodule k X (i + j) := by
  classical
  intro w hw
  have hmem : w ∈ p.coeff.support * q.coeff.support :=
    MonoidAlgebra.support_coeff_mul_subset p q hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hmem
  rw [FreeMagma.degree_mul, hp u hu, hq v hv]

theorem sum_homogProj_eq (p : FreeNonUnitalNonAssocAlgebra k X) (m : ℕ)
    (hm : FreeNonUnitalNonAssocAlgebra.degree p ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, homogProj k X i p = p :=
  sum_weightProj_eq k X (Finset.Icc 1 m) fun w hw ↦
    Finset.mem_Icc.mpr ⟨w.degree_pos, le_trans (Finset.le_sup hw) hm⟩

/-- Constructive `DirectSum.Decomposition` for $F(X) = \bigoplus_{i : \mathbb{N}^+} F_i$. -/
@[instance_reducible]
noncomputable def homogSubmoduleDecomposition :
    DirectSum.Decomposition (fun i : ℕ+ ↦ homogSubmodule k X i) := by
  classical
  let ℳ : ℕ+ → Submodule k (FreeNonUnitalNonAssocAlgebra k X) := fun i ↦ homogSubmodule k X i
  let wordDegPNat : FreeMagma X → ℕ+ := fun w ↦ ⟨w.degree, w.degree_pos⟩
  let decomposeLin : FreeNonUnitalNonAssocAlgebra k X →ₗ[k] (⨁ i : ℕ+, ℳ i) :=
    (Finsupp.linearCombination k fun w : FreeMagma X ↦
      DirectSum.of (fun i : ℕ+ ↦ ℳ i) (wordDegPNat w)
        ⟨MonoidAlgebra.single w (1 : k), single_mem_homogSubmodule k X rfl⟩).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hsingle : ∀ (w : FreeMagma X) (c : k),
      decomposeLin (MonoidAlgebra.single w c) =
        DirectSum.of (fun i : ℕ+ ↦ ℳ i) (wordDegPNat w)
          ⟨MonoidAlgebra.single w c, single_mem_homogSubmodule k X rfl⟩ := by
    intro w c
    have hsm : (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra k X) =
        c • MonoidAlgebra.single w 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hlhs : decomposeLin (c • MonoidAlgebra.single w 1) =
        c • DirectSum.of (fun i : ℕ+ ↦ ℳ i) (wordDegPNat w)
          ⟨MonoidAlgebra.single w (1 : k), single_mem_homogSubmodule k X rfl⟩ := by
      rw [map_smul]
      simp [decomposeLin, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    conv_lhs => rw [hsm, hlhs, ← DirectSum.of_smul]
    congr 1
    apply Subtype.ext
    exact hsm.symm
  have hof_eq : ∀ (a b : ℕ+) (h : a = b) (x : ℳ a),
      ((DirectSum.of (fun i : ℕ+ ↦ ℳ i) a x b : ℳ b) : FreeNonUnitalNonAssocAlgebra k X) =
        x.1 := by
    rintro a _ rfl x
    simp
  have hof_ne : ∀ (a b : ℕ+) (h : a ≠ b) (x : ℳ a),
      ((DirectSum.of (fun i : ℕ+ ↦ ℳ i) a x b : ℳ b) : FreeNonUnitalNonAssocAlgebra k X) =
        0 := by
    intro a b h x
    rw [DirectSum.of_eq_of_ne (β := fun i : ℕ+ ↦ ℳ i) a b x h.symm]
    rfl
  have hcomp_apply : ∀ (j : ℕ+) (p : FreeNonUnitalNonAssocAlgebra k X),
      ((decomposeLin p j : ℳ j) : FreeNonUnitalNonAssocAlgebra k X) = homogProj k X j p := by
    intro j p
    let lhsLin : FreeNonUnitalNonAssocAlgebra k X →ₗ[k] FreeNonUnitalNonAssocAlgebra k X :=
      ((ℳ j).subtype.comp (DirectSum.component k ℕ+ (fun i : ℕ+ ↦ ℳ i) j)).comp decomposeLin
    change lhsLin p = homogProj k X j p
    have hEq : lhsLin.comp (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap =
        (homogProj k X j).comp (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap := by
      apply Finsupp.lhom_ext
      intro w c
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        MonoidAlgebra.coeffLinearEquiv_symm_apply]
      change ((decomposeLin (MonoidAlgebra.single w c) j : ℳ j) :
          FreeNonUnitalNonAssocAlgebra k X) =
        homogProj k X j (MonoidAlgebra.single w c)
      rw [hsingle, homogProj, weightProj_single]
      by_cases hd : w.degree = j
      · have hj : wordDegPNat w = j := Subtype.ext hd
        rw [hof_eq (wordDegPNat w) j hj _, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
      · have hj : wordDegPNat w ≠ j := fun h ↦ hd (congrArg PNat.val h)
        rw [hof_ne (wordDegPNat w) j hj _, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    conv_lhs => rw [← (MonoidAlgebra.coeffLinearEquiv k).symm_apply_apply p]
    conv_rhs => rw [← (MonoidAlgebra.coeffLinearEquiv k).symm_apply_apply p]
    exact LinearMap.congr_fun hEq (MonoidAlgebra.coeffLinearEquiv k p)
  refine DirectSum.Decomposition.ofAddHom (fun i : ℕ+ ↦ homogSubmodule k X i)
      decomposeLin.toAddMonoidHom ?_ ?_
  · apply AddMonoidHom.ext
    intro p
    rw [← (MonoidAlgebra.coeffLinearEquiv k).symm_apply_apply p]
    generalize (MonoidAlgebra.coeffLinearEquiv k p) = f
    change ((DirectSum.coeAddMonoidHom (fun i : ℕ+ ↦ ℳ i)).comp
        decomposeLin.toAddMonoidHom).comp
        (MonoidAlgebra.coeffLinearEquiv k).symm.toAddMonoidHom f =
      (MonoidAlgebra.coeffLinearEquiv k).symm.toAddMonoidHom f
    refine DFunLike.congr_fun ?_ f
    apply Finsupp.addHom_ext
    intro w c
    change DirectSum.coeAddMonoidHom (fun i : ℕ+ ↦ ℳ i)
        (decomposeLin ((MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single w c))) =
      (MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single w c)
    have hsin : (MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single w c) =
        (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra k X) := rfl
    rw [hsin, hsingle, DirectSum.coeAddMonoidHom_of]
  · apply DirectSum.addHom_ext
    intro i ⟨p, hp⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe]
    change decomposeLin p = DirectSum.of (fun j : ℕ+ ↦ ℳ j) i ⟨p, hp⟩
    apply DFinsupp.ext
    intro j
    apply Subtype.ext
    change ((decomposeLin p j : ℳ j) : FreeNonUnitalNonAssocAlgebra k X) =
      ((DirectSum.of (fun t : ℕ+ ↦ ℳ t) i ⟨p, hp⟩ j : ℳ j) : FreeNonUnitalNonAssocAlgebra k X)
    rw [hcomp_apply j p]
    by_cases hij : i = j
    · rw [hof_eq i j hij ⟨p, hp⟩]
      subst hij
      exact weightProj_of_mem k X hp
    · rw [hof_ne i j hij ⟨p, hp⟩]
      exact weightProj_of_mem_ne k X (fun h ↦ hij (Subtype.ext h.symm)) hp

/-- Internal direct sum decomposition $F(X) = \bigoplus_{i=1}^\infty F_i$. -/
theorem homogSubmodule_isInternal :
    DirectSum.IsInternal (fun i : ℕ+ ↦ homogSubmodule k X i) := by
  let _ := homogSubmoduleDecomposition k X
  exact DirectSum.Decomposition.isInternal (fun i : ℕ+ ↦ homogSubmodule k X i)

/-- Submodule of `FreeNonUnitalNonAssocAlgebra k X` homogeneous of degree `i` in `s : X`. -/
noncomputable def varDegSubmodule (s : X) (i : ℕ) :
    Submodule k (FreeNonUnitalNonAssocAlgebra k X) :=
  weightSubmodule k X (fun w ↦ w.varCount s) i

/-- Definitional equality for `varDegSubmodule`. -/
theorem varDegSubmodule_def (s : X) (i : ℕ) :
    varDegSubmodule k X s i = weightSubmodule k X (fun w ↦ w.varCount s) i := rfl

/-- Linear projection onto the component of degree `i` in variable `s : X`. -/
noncomputable def varHomogProj (s : X) (i : ℕ) :
    FreeNonUnitalNonAssocAlgebra k X →ₗ[k] FreeNonUnitalNonAssocAlgebra k X :=
  weightProj k X (fun w ↦ w.varCount s) i

/-- Definitional equality for `varHomogProj`. -/
theorem varHomogProj_def (s : X) (i : ℕ) :
    varHomogProj k X s i = weightProj k X (fun w ↦ w.varCount s) i := rfl

theorem varHomogProj_mem (s : X) (i : ℕ) (p : FreeNonUnitalNonAssocAlgebra k X) :
    varHomogProj k X s i p ∈ varDegSubmodule k X s i :=
  weightProj_mem k X p

theorem varHomogProj_of_mem {s : X} {i : ℕ} {p : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ varDegSubmodule k X s i) : varHomogProj k X s i p = p :=
  weightProj_of_mem k X hp

theorem varHomogProj_of_mem_ne {s : X} {i j : ℕ} (hij : i ≠ j)
    {p : FreeNonUnitalNonAssocAlgebra k X} (hp : p ∈ varDegSubmodule k X s j) :
    varHomogProj k X s i p = 0 :=
  weightProj_of_mem_ne k X hij hp

private lemma varCount_le_degree (w : FreeMagma X) (s : X) : w.varCount s ≤ w.degree := by
  classical
  induction w with
  | ih1 x =>
    rw [FreeMagma.varCount_of, FreeMagma.degree_of]
    split_ifs <;> omega
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [FreeMagma.varCount_mul, FreeMagma.degree_mul]
    omega

theorem sum_varHomogProj_eq (s : X) (p : FreeNonUnitalNonAssocAlgebra k X) :
    ∑ i ∈ Finset.range (FreeNonUnitalNonAssocAlgebra.degree p + 1), varHomogProj k X s i p = p :=
  sum_weightProj_eq k X (Finset.range (FreeNonUnitalNonAssocAlgebra.degree p + 1)) fun w hw ↦
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      le_trans (varCount_le_degree X w s) (Finset.le_sup hw)

private lemma single_scaleAll (c : k) (w : FreeMagma X) :
    FreeNonUnitalNonAssocAlgebra.eval (fun x ↦ c • FreeNonUnitalNonAssocAlgebra.of k x)
        (MonoidAlgebra.single w (1 : k)) =
      (c ^ w.degree) • MonoidAlgebra.single w (1 : k) := by
  induction w with
  | ih1 x =>
    change FreeNonUnitalNonAssocAlgebra.eval _ (FreeNonUnitalNonAssocAlgebra.of k x) = _
    rw [FreeNonUnitalNonAssocAlgebra.eval_of, FreeMagma.degree_of, pow_one]
    rfl
  | ih2 w₁ w₂ ih₁ ih₂ =>
    have hmul : (MonoidAlgebra.single (w₁ * w₂) (1 : k) : FreeNonUnitalNonAssocAlgebra k X) =
        MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, FreeNonUnitalNonAssocAlgebra.eval_mul, ih₁, ih₂, smul_mul_smul_comm, ← hmul,
      FreeMagma.degree_mul, pow_add]

theorem eval_scaleAll (c : k) {i : ℕ} {p : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ homogSubmodule k X i) :
    FreeNonUnitalNonAssocAlgebra.eval (fun x ↦ c • FreeNonUnitalNonAssocAlgebra.of k x) p =
      (c ^ i) • p := by
  conv_lhs => rw [freeNonUnital_eq_sum_support k X p]
  rw [FreeNonUnitalNonAssocAlgebra.eval_sum]
  calc ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
        FreeNonUnitalNonAssocAlgebra.eval (fun x ↦ c • FreeNonUnitalNonAssocAlgebra.of k x)
          (MonoidAlgebra.single w (p.coeff w))
      = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
          (c ^ i) • MonoidAlgebra.single w (p.coeff w) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hsm : (MonoidAlgebra.single w (p.coeff w) : FreeNonUnitalNonAssocAlgebra k X) =
              p.coeff w • MonoidAlgebra.single w 1 := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsm, FreeNonUnitalNonAssocAlgebra.eval_smul, single_scaleAll, hp w hw, smul_comm]
    _ = (c ^ i) • ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
          MonoidAlgebra.single w (p.coeff w) := (Finset.smul_sum).symm
    _ = (c ^ i) • p := by rw [← freeNonUnital_eq_sum_support]

private lemma single_scaleOne [DecidableEq X] (s : X) (c : k) (w : FreeMagma X) :
    FreeNonUnitalNonAssocAlgebra.eval
        (fun x ↦ if x = s then c • FreeNonUnitalNonAssocAlgebra.of k x else
          FreeNonUnitalNonAssocAlgebra.of k x)
        (MonoidAlgebra.single w (1 : k)) =
      (c ^ w.varCount s) • MonoidAlgebra.single w (1 : k) := by
  induction w with
  | ih1 x =>
    change FreeNonUnitalNonAssocAlgebra.eval _ (FreeNonUnitalNonAssocAlgebra.of k x) = _
    rw [FreeNonUnitalNonAssocAlgebra.eval_of, FreeMagma.varCount_of]
    split_ifs <;> simp [FreeNonUnitalNonAssocAlgebra.of]
  | ih2 w₁ w₂ ih₁ ih₂ =>
    have hmul : (MonoidAlgebra.single (w₁ * w₂) (1 : k) : FreeNonUnitalNonAssocAlgebra k X) =
        MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, FreeNonUnitalNonAssocAlgebra.eval_mul, ih₁, ih₂, smul_mul_smul_comm, ← hmul,
      FreeMagma.varCount_mul, pow_add]

theorem eval_scaleOne [DecidableEq X] (s : X) (c : k) {i : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} (hp : p ∈ varDegSubmodule k X s i) :
    FreeNonUnitalNonAssocAlgebra.eval
        (fun x ↦ if x = s then c • FreeNonUnitalNonAssocAlgebra.of k x else
          FreeNonUnitalNonAssocAlgebra.of k x) p = (c ^ i) • p := by
  conv_lhs => rw [freeNonUnital_eq_sum_support k X p]
  rw [FreeNonUnitalNonAssocAlgebra.eval_sum]
  calc ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
        FreeNonUnitalNonAssocAlgebra.eval _ (MonoidAlgebra.single w (p.coeff w))
      = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
          (c ^ i) • MonoidAlgebra.single w (p.coeff w) :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hsm : (MonoidAlgebra.single w (p.coeff w) : FreeNonUnitalNonAssocAlgebra k X) =
              p.coeff w • MonoidAlgebra.single w 1 := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have hdeg : w.varCount s = i := hp w hw
          rw [hsm, FreeNonUnitalNonAssocAlgebra.eval_smul, single_scaleOne, hdeg, smul_comm]
    _ = (c ^ i) • ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
          MonoidAlgebra.single w (p.coeff w) := (Finset.smul_sum).symm
    _ = (c ^ i) • p := by rw [← freeNonUnital_eq_sum_support]

/-- Submodule $\bigoplus_{i=1}^m F_i$ of polynomials of degree `≤ m`. -/
def degLeqSubmodule (m : ℕ) : Submodule k (FreeNonUnitalNonAssocAlgebra k X) where
  carrier := { p | ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, w.degree ≤ m }
  zero_mem' := by simp
  add_mem' {p q} hp hq w hw := by
    rcases FreeNonUnitalNonAssocAlgebra.mem_support_add hw with h | h
    exacts [hp w h, hq w h]
  smul_mem' c {p} hp w hw := hp w (Finsupp.support_smul hw)

@[simp, grind =] theorem mem_degLeqSubmodule_iff {m : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} :
    p ∈ degLeqSubmodule k X m ↔
      ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, w.degree ≤ m :=
  Iff.rfl

/-- For finite `X`, there are only finitely many magma words `FreeMagma X` of degree `≤ m`. -/
theorem finite_words_degree_le [Finite X] :
    ∀ m : ℕ, Finite { w : FreeMagma X // w.degree ≤ m } := by
  intro m
  induction m with
  | zero =>
    have : IsEmpty { w : FreeMagma X // w.degree ≤ 0 } :=
      ⟨fun ⟨w, hw⟩ ↦ by have := w.degree_pos; omega⟩
    exact inferInstance
  | succ m ih =>
    let g : { w : FreeMagma X // w.degree ≤ m + 1 } →
        X ⊕ ({ u : FreeMagma X // u.degree ≤ m } × { v : FreeMagma X // v.degree ≤ m }) :=
      fun ⟨w, hw⟩ ↦
        match w, hw with
        | .of x, _ => Sum.inl x
        | .mul a b, h =>
          have ha := a.degree_pos
          have hb := b.degree_pos
          Sum.inr (⟨a, by change a.degree + b.degree ≤ m + 1 at h; omega⟩,
            ⟨b, by change a.degree + b.degree ≤ m + 1 at h; omega⟩)
    refine Finite.of_injective g fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦ ?_
    cases w₁ with
    | of x₁ =>
      cases w₂ with
      | of x₂ =>
        change Sum.inl x₁ = Sum.inl x₂ at heq
        injection heq with hx
        subst hx; rfl
      | mul a₂ b₂ =>
        change Sum.inl x₁ = Sum.inr _ at heq
        cases heq
    | mul a₁ b₁ =>
      cases w₂ with
      | of x₂ =>
        change Sum.inr _ = Sum.inl x₂ at heq
        cases heq
      | mul a₂ b₂ =>
        change Sum.inr _ = Sum.inr _ at heq
        injection heq with hpair
        injection hpair with ha hb
        injection ha with ha'
        injection hb with hb'
        subst ha'; subst hb'; rfl

/-- Canonical `k`-linear equivalence between `degLeqSubmodule k X m` and finite-support functions
on words of degree `≤ m`. -/
noncomputable def degLeqEquivFun (m : ℕ) :
    degLeqSubmodule k X m ≃ₗ[k] ({ w : FreeMagma X // w.degree ≤ m } →₀ k) where
  toFun p := Finsupp.comapDomain Subtype.val p.1.coeff Subtype.coe_injective.injOn
  invFun f := ⟨(MonoidAlgebra.coeffLinearEquiv k).symm
      (Finsupp.embDomain ⟨Subtype.val, Subtype.coe_injective⟩ f), fun w hw ↦ by
    change w ∈ (Finsupp.embDomain ⟨Subtype.val, Subtype.coe_injective⟩ f).support at hw
    rw [Finsupp.support_embDomain] at hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    exact u.2⟩
  left_inv p := by
    classical
    ext w
    let fEmb : { u : FreeMagma X // u.degree ≤ m } ↪ FreeMagma X :=
      ⟨Subtype.val, Subtype.coe_injective⟩
    change (Finsupp.embDomain fEmb
      (Finsupp.comapDomain Subtype.val p.1.coeff Subtype.coe_injective.injOn)) w = p.1.coeff w
    by_cases hw : w.degree ≤ m
    · rw [show w = fEmb ⟨w, hw⟩ from rfl, Finsupp.embDomain_apply_self,
        Finsupp.comapDomain_apply]
      rfl
    · have hnot : w ∉ Set.range fEmb := fun ⟨u, hu⟩ ↦ hw (hu ▸ u.2)
      have hnotp : w ∉ FreeNonUnitalNonAssocAlgebra.support p.1 := fun hmem ↦ hw (p.2 w hmem)
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
      symm
      by_contra hne
      exact hnotp (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne)
  right_inv f := by
    ext u
    change (Finsupp.embDomain ⟨Subtype.val, Subtype.coe_injective⟩ f)
      ((⟨Subtype.val, Subtype.coe_injective⟩ :
        { w : FreeMagma X // w.degree ≤ m } ↪ FreeMagma X) u) = f u
    exact Finsupp.embDomain_apply_self _ f u
  map_add' _ _ := by ext u; rfl
  map_smul' _ _ := by ext u; rfl

/-- For finite `X`, the degree-bounded subspace `degLeqSubmodule k X m` is finite-dimensional over
`k`. -/
theorem finite_degLeqSubmodule [Finite X] (m : ℕ) :
    Module.Finite k (degLeqSubmodule k X m) := by
  have _ : Finite { w : FreeMagma X // w.degree ≤ m } := finite_words_degree_le X m
  exact Module.Finite.equiv (degLeqEquivFun k X m).symm

end WeightGrading

/-! ### 2. Ideal Powers $F^j$, $\dim(F/F^2) = |X|$, and the IBN Property -/

section IdealPowAndIBN

variable (k : Type u) [Field k] (X : Type v)

/-- The `k`-submodule $F^j = \bigoplus_{i \ge j} F_i$ of polynomials supported on words of
degree `≥ j`. -/
def idealPowSubmodule (j : ℕ) : Submodule k (FreeNonUnitalNonAssocAlgebra k X) where
  carrier := { p | ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, j ≤ w.degree }
  zero_mem' := by simp
  add_mem' {p q} hp hq w hw := by
    rcases FreeNonUnitalNonAssocAlgebra.mem_support_add hw with h | h
    exacts [hp w h, hq w h]
  smul_mem' c {p} hp w hw := hp w (Finsupp.support_smul hw)

@[simp, grind =] theorem mem_idealPowSubmodule_iff {j : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k X} :
    p ∈ idealPowSubmodule k X j ↔
      ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support p, j ≤ w.degree :=
  Iff.rfl

/-- Every polynomial in `F(X)` lies in `F¹`, so `idealPowSubmodule k X 1 = ⊤`. -/
theorem idealPowSubmodule_one :
    idealPowSubmodule k X 1 = (⊤ : Submodule k (FreeNonUnitalNonAssocAlgebra k X)) := by
  ext p
  simp only [mem_idealPowSubmodule_iff, Submodule.mem_top, iff_true]
  exact fun w _ ↦ w.degree_pos

/-- The ideal-power filtration `idealPowSubmodule k X` is antitone in the degree threshold `j`. -/
theorem idealPowSubmodule_anti {i j : ℕ} (hij : i ≤ j) :
    idealPowSubmodule k X j ≤ idealPowSubmodule k X i := fun _ hp w hw ↦
  le_trans hij (hp w hw)

/-- A monomial `MonoidAlgebra.single w c` lies in `idealPowSubmodule k X j` whenever
`j ≤ w.degree`. -/
theorem single_mem_idealPowSubmodule {w : FreeMagma X} {c : k} {j : ℕ} (hw : j ≤ w.degree) :
    (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra k X) ∈ idealPowSubmodule k X j :=
  fun _ hu ↦ by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]; exact hw

/-- Multiplying elements of `idealPowSubmodule k X i` and `idealPowSubmodule k X j` produces an
element of `idealPowSubmodule k X (i + j)`. -/
theorem mul_mem_idealPowSubmodule {i j : ℕ} {p q : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ idealPowSubmodule k X i) (hq : q ∈ idealPowSubmodule k X j) :
    p * q ∈ idealPowSubmodule k X (i + j) := by
  classical
  intro w hw
  have hmem : w ∈ p.coeff.support * q.coeff.support :=
    MonoidAlgebra.support_coeff_mul_subset p q hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hmem
  rw [FreeMagma.degree_mul]
  exact Nat.add_le_add (hp u hu) (hq v hv)

/-- The two-sided ideal $F^j = \bigoplus_{i \ge j} F_i$ in `FreeNonUnitalNonAssocAlgebra k X`. -/
noncomputable def idealPow (j : ℕ) : TwoSidedIdeal (FreeNonUnitalNonAssocAlgebra k X) :=
  TwoSidedIdeal.mk' (idealPowSubmodule k X j)
    (idealPowSubmodule k X j).zero_mem
    (fun hx hy ↦ (idealPowSubmodule k X j).add_mem hx hy)
    (fun hx ↦ (idealPowSubmodule k X j).neg_mem hx)
    (fun {x y} hy ↦ by
      have hx : x ∈ idealPowSubmodule k X 1 := (idealPowSubmodule_one k X).symm ▸ trivial
      exact idealPowSubmodule_anti k X (Nat.le_add_left j 1)
        (mul_mem_idealPowSubmodule k X hx hy))
    (fun {x y} hx ↦ by
      have hy : y ∈ idealPowSubmodule k X 1 := (idealPowSubmodule_one k X).symm ▸ trivial
      exact idealPowSubmodule_anti k X (Nat.le_add_right j 1)
        (mul_mem_idealPowSubmodule k X hx hy))

@[simp, grind =] theorem mem_idealPow_iff {j : ℕ} {p : FreeNonUnitalNonAssocAlgebra k X} :
    p ∈ idealPow k X j ↔ p ∈ idealPowSubmodule k X j := by
  simp [idealPow]

/-- Every non-unital `k`-algebra homomorphism between free linear algebras preserves the filtration
`F^j` for all `j ≥ 1`. -/
theorem map_idealPowSubmodule {Y : Type*}
    (α : FreeNonUnitalNonAssocAlgebra k X →ₙₐ[k] FreeNonUnitalNonAssocAlgebra k Y)
    {j : ℕ} (hj : 1 ≤ j) {p : FreeNonUnitalNonAssocAlgebra k X}
    (hp : p ∈ idealPowSubmodule k X j) :
    α p ∈ idealPowSubmodule k Y j := by
  induction j using Nat.strong_induction_on generalizing p with
  | ind j ih =>
    rcases le_or_gt j 1 with hj1 | hj2
    · have : j = 1 := le_antisymm hj1 hj
      subst this; rw [idealPowSubmodule_one]; trivial
    · have hp_sum : p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p,
          p.coeff w • MonoidAlgebra.single w 1 := by
        conv_lhs => rw [freeNonUnital_eq_sum_support k X p]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hp_sum, map_sum]
      refine Submodule.sum_mem _ fun w hw ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hdeg : j ≤ w.degree := hp w hw
      cases w with
      | of x =>
        simp only [FreeMagma.degree_of] at hdeg
        omega
      | mul w₁ w₂ =>
        change j ≤ (w₁ * w₂).degree at hdeg
        rw [FreeMagma.degree_mul] at hdeg
        have hw₁ := w₁.degree_pos
        have hw₂ := w₂.degree_pos
        let n := j - 1
        have hn : 1 ≤ n ∧ n + 1 = j := ⟨by omega, by omega⟩
        let d₁ := min w₁.degree n
        let d₂ := j - d₁
        have hd₁_le : d₁ ≤ w₁.degree := min_le_left _ _
        have hd₁_len : d₁ ≤ n := min_le_right _ _
        have hd₁_pos : 1 ≤ d₁ := le_min hw₁ hn.1
        have hd₁_lt : d₁ < j := lt_of_le_of_lt hd₁_len (by omega)
        have hd₂_pos : 1 ≤ d₂ := by omega
        have hd₂_le : d₂ ≤ w₂.degree := by
          dsimp only [d₁, d₂]
          rcases le_total w₁.degree n with h | h
          · rw [min_eq_left h]; omega
          · rw [min_eq_right h]; omega
        have hd₂_lt : d₂ < j := by omega
        have hmul : (MonoidAlgebra.single (w₁ * w₂) (1 : k) : FreeNonUnitalNonAssocAlgebra k X) =
            MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]
        rw [show (FreeMagma.mul w₁ w₂) = w₁ * w₂ from rfl, hmul, map_mul]
        have hsum : d₁ + d₂ = j := by omega
        rw [← hsum]
        exact mul_mem_idealPowSubmodule k Y
          (ih d₁ hd₁_lt hd₁_pos (single_mem_idealPowSubmodule k X hd₁_le))
          (ih d₂ hd₂_lt hd₂_pos (single_mem_idealPowSubmodule k X hd₂_le))

/-- Every non-unital `k`-algebra isomorphism between free linear algebras preserves `F^j` in both
directions for all `j ≥ 1`. -/
theorem equiv_idealPowSubmodule {Y : Type*}
    (e : FreeNonUnitalNonAssocAlgebra k X ≃ₙₐ[k] FreeNonUnitalNonAssocAlgebra k Y)
    {j : ℕ} (hj : 1 ≤ j) (p : FreeNonUnitalNonAssocAlgebra k X) :
    e p ∈ idealPowSubmodule k Y j ↔ p ∈ idealPowSubmodule k X j :=
  ⟨fun h ↦ by
    have hback := map_idealPowSubmodule k Y e.symm.toNonUnitalAlgHom hj h
    simpa using hback,
   fun h ↦ map_idealPowSubmodule k X e.toNonUnitalAlgHom hj h⟩

/-- Canonical `k`-linear isomorphism $(F(X) / F^2) \simeq (X \to_0 k)$. -/
noncomputable def quotIdealPowTwoEquivFinsupp :
    (FreeNonUnitalNonAssocAlgebra k X ⧸ idealPowSubmodule k X 2) ≃ₗ[k] (X →₀ k) := by
  let linPart : FreeNonUnitalNonAssocAlgebra k X →ₗ[k] (X →₀ k) :=
    { toFun := fun p ↦ Finsupp.comapDomain FreeMagma.of p.coeff
        (fun x y _ _ h ↦ by cases h; rfl)
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  have hker : idealPowSubmodule k X 2 ≤ LinearMap.ker linPart := by
    intro p hp
    rw [LinearMap.mem_ker]
    ext x
    change p.coeff (FreeMagma.of x) = 0
    by_contra hne
    have hmem : FreeMagma.of x ∈ FreeNonUnitalNonAssocAlgebra.support p :=
      FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
    have hdeg := hp (FreeMagma.of x) hmem
    simp at hdeg
  let toAlg : (X →₀ k) →ₗ[k] FreeNonUnitalNonAssocAlgebra k X :=
    Finsupp.linearCombination k (FreeNonUnitalNonAssocAlgebra.of k)
  have hleft : linPart.comp toAlg = LinearMap.id := by
    classical
    apply Finsupp.lhom_ext
    intro x c
    ext y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      toAlg, Finsupp.linearCombination_single]
    change (c • FreeNonUnitalNonAssocAlgebra.of k x).coeff (FreeMagma.of y) =
      Finsupp.single x c y
    rw [FreeNonUnitalNonAssocAlgebra.of, Function.comp_apply, MonoidAlgebra.ofMagma_apply,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : x = y
    · subst h; simp
    · have hne : FreeMagma.of x ≠ FreeMagma.of y := fun heq ↦ h (by cases heq; rfl)
      simp [h, hne]
  let fwd : (FreeNonUnitalNonAssocAlgebra k X ⧸ idealPowSubmodule k X 2) →ₗ[k] (X →₀ k) :=
    (idealPowSubmodule k X 2).liftQ linPart hker
  let bwd : (X →₀ k) →ₗ[k] (FreeNonUnitalNonAssocAlgebra k X ⧸ idealPowSubmodule k X 2) :=
    (idealPowSubmodule k X 2).mkQ.comp toAlg
  have hfb : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.coe_comp, Function.comp_apply, fwd, bwd]
    exact LinearMap.congr_fun hleft f
  have hbf : bwd.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on (idealPowSubmodule k X 2) q fun p ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
    change bwd (fwd (Submodule.mkQ (idealPowSubmodule k X 2) p)) = Submodule.mkQ _ p
    rw [show fwd (Submodule.mkQ _ p) = linPart p from rfl]
    change Submodule.Quotient.mk (toAlg (linPart p)) = Submodule.Quotient.mk p
    rw [Submodule.Quotient.eq]
    intro w hw
    by_contra hdeg
    have h1 : w.degree = 1 := by have := w.degree_pos; omega
    cases w with
    | mul w₁ w₂ =>
      change (w₁ * w₂).degree = 1 at h1
      rw [FreeMagma.degree_mul] at h1
      have h₁ := w₁.degree_pos
      have h₂ := w₂.degree_pos
      omega
    | of x =>
      rw [FreeNonUnitalNonAssocAlgebra.mem_support_iff, MonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, sub_ne_zero] at hw
      have hlin := congrArg (fun f : X →₀ k ↦ f x) (LinearMap.congr_fun hleft (linPart p))
      change (toAlg (linPart p)).coeff (FreeMagma.of x) = p.coeff (FreeMagma.of x) at hlin
      exact hw hlin
  exact LinearEquiv.ofLinearMap fwd bwd hfb hbf

/-- Dimension formula $\dim_k(F(X) / F^2) = |X|$ for finite generating sets. -/
theorem finrank_quot_idealPowTwo [Fintype X] :
    Module.finrank k (FreeNonUnitalNonAssocAlgebra k X ⧸ idealPowSubmodule k X 2) =
      Fintype.card X := by
  let b : Module.Basis X k (FreeNonUnitalNonAssocAlgebra k X ⧸ idealPowSubmodule k X 2) :=
    Finsupp.basisSingleOne.map (quotIdealPowTwoEquivFinsupp k X).symm
  exact Module.finrank_eq_card_basis b

/-- The variety `linearAlgVariety k` of all `k`-linear algebras satisfies the IBN property. -/
theorem hasIBN_linearAlgVariety : HasIBN (linearAlgVariety k) := by
  intro X Y
  constructor
  · rintro ⟨e⟩
    let isoCarrier : X.carrier ≃[linearAlgLang k] Y.carrier := FreeAlgObj.isoToEquiv e
    let eX : X.carrier ≃[linearAlgLang k] FreeNonUnitalNonAssocAlgebra k X.vars :=
      freeLinearAlgEquiv k X.vars
    let eY : Y.carrier ≃[linearAlgLang k] FreeNonUnitalNonAssocAlgebra k Y.vars :=
      freeLinearAlgEquiv k Y.vars
    let isoFreeLang : FreeNonUnitalNonAssocAlgebra k X.vars ≃[linearAlgLang k]
        FreeNonUnitalNonAssocAlgebra k Y.vars :=
      (eY.comp isoCarrier).comp eX.symm
    let isoFree : FreeNonUnitalNonAssocAlgebra k X.vars ≃ₙₐ[k]
        FreeNonUnitalNonAssocAlgebra k Y.vars :=
      (nonUnitalAlgEquivEquivLangEquiv (k := k)).symm isoFreeLang
    let isoFreeLin : FreeNonUnitalNonAssocAlgebra k X.vars ≃ₗ[k]
        FreeNonUnitalNonAssocAlgebra k Y.vars :=
      { toFun := isoFree
        invFun := isoFree.symm
        left_inv := isoFree.symm_apply_apply
        right_inv := isoFree.apply_symm_apply
        map_add' := map_add isoFree
        map_smul' := map_smul isoFree }
    let qIso : (FreeNonUnitalNonAssocAlgebra k X.vars ⧸ idealPowSubmodule k X.vars 2) ≃ₗ[k]
        (FreeNonUnitalNonAssocAlgebra k Y.vars ⧸ idealPowSubmodule k Y.vars 2) :=
      Submodule.Quotient.equiv (idealPowSubmodule k X.vars 2) (idealPowSubmodule k Y.vars 2)
        isoFreeLin <| by
          ext y
          rw [Submodule.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact (equiv_idealPowSubmodule k X.vars isoFree (by omega) x).mpr hx
          · intro hy
            refine ⟨isoFree.symm y, ?_, isoFree.apply_symm_apply y⟩
            exact (equiv_idealPowSubmodule k X.vars isoFree (by omega) (isoFree.symm y)).mp
              (by simpa using hy)
    have hrank := LinearEquiv.finrank_eq qIso
    rw [finrank_quot_idealPowTwo k X.vars, finrank_quot_idealPowTwo k Y.vars,
      Fintype.card_coe, Fintype.card_coe] at hrank
    exact hrank
  · intro hcard
    have heqv : Nonempty (X.vars ≃ Y.vars) :=
      ⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)⟩
    exact ⟨FreeAlgObj.isoOfEquiv heqv.some⟩

end IdealPowAndIBN

/-! ### 3. Lemma 3.1 (Positional Leaf Substitution) and Corollary 1 -/

section MonomialSubstitution

/-- Positional substitution into a `1`-variable monomial `u : FreeMagma Unit`, replacing the
`j`-th leaf from the left (`j : Fin u.degree`) with `ψ j : FreeMagma S`. -/
def substLeaves {S : Type*} :
    (u : FreeMagma Unit) → (Fin u.degree → FreeMagma S) → FreeMagma S
  | .of _, ψ => ψ ⟨0, by simp⟩
  | u₁ * u₂, ψ =>
      substLeaves u₁ (fun j ↦ ψ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩) *
      substLeaves u₂ (fun j ↦ ψ ⟨u₁.degree + j.1, by simp only [FreeMagma.degree_mul]; omega⟩)

@[simp] theorem substLeaves_of {S : Type*} (x : Unit)
    (ψ : Fin (FreeMagma.of x).degree → FreeMagma S) :
    substLeaves (.of x) ψ = ψ ⟨0, by simp⟩ := rfl

@[simp] theorem substLeaves_mul {S : Type*} (u₁ u₂ : FreeMagma Unit)
    (ψ : Fin (u₁ * u₂).degree → FreeMagma S) :
    substLeaves (u₁ * u₂) ψ =
      substLeaves u₁ (fun j ↦ ψ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩) *
      substLeaves u₂ (fun j ↦ ψ ⟨u₁.degree + j.1, by simp only [FreeMagma.degree_mul]; omega⟩) :=
  rfl

/-- Total degree of positional leaf substitution equals the sum of degrees of the inserted
monomials. -/
theorem degree_substLeaves {S : Type*} (u : FreeMagma Unit) (ψ : Fin u.degree → FreeMagma S) :
    (substLeaves u ψ).degree = ∑ j : Fin u.degree, (ψ j).degree := by
  induction u with
  | ih1 x =>
    rw [substLeaves_of]
    let _ : Unique (Fin (FreeMagma.of x).degree) :=
      ⟨⟨⟨0, by simp⟩⟩, fun j ↦ by ext; have := j.2; simp at this; omega⟩
    have h := Fintype.sum_unique (fun j : Fin (FreeMagma.of x).degree ↦ (ψ j).degree)
    exact h.symm
  | ih2 u₁ u₂ ih₁ ih₂ =>
    simp only [substLeaves_mul, FreeMagma.degree_mul, ih₁, ih₂]
    exact (Fin.sum_univ_add (fun j : Fin (u₁.degree + u₂.degree) ↦ (ψ j).degree)).symm

/-- When every substituted monomial has constant degree `m`, `substLeaves u ψ` has degree
`u.degree * m`. -/
theorem degree_substLeaves_const {S : Type*} (u : FreeMagma Unit)
    {ψ : Fin u.degree → FreeMagma S} {m : ℕ} (hψ : ∀ j, (ψ j).degree = m) :
    (substLeaves u ψ).degree = u.degree * m := by
  rw [degree_substLeaves]
  simp [hψ]

/-- Positional leaf substitution bundled with an explicit degree proof `hu : u.degree = n`. -/
def substLeavesFin {S : Type*} {n : ℕ} (u : FreeMagma Unit) (hu : u.degree = n)
    (ψ : Fin n → FreeMagma S) : FreeMagma S :=
  substLeaves u (fun j ↦ ψ (Fin.cast hu j))

/-- Positional leaf substitution into monomials of fixed degree `n` by monomials of fixed degree
`m` is jointly injective in the outer tree `u` and the leaf map `ψ`. -/
theorem substLeavesFin_inj {S : Type*} {n m : ℕ}
    {u₁ u₂ : FreeMagma Unit} (hu₁ : u₁.degree = n) (hu₂ : u₂.degree = n)
    {ψ₁ ψ₂ : Fin n → FreeMagma S}
    (hψ₁ : ∀ j, (ψ₁ j).degree = m) (hψ₂ : ∀ j, (ψ₂ j).degree = m)
    (heq : substLeavesFin u₁ hu₁ ψ₁ = substLeavesFin u₂ hu₂ ψ₂) :
    u₁ = u₂ ∧ ψ₁ = ψ₂ := by
  induction n using Nat.strong_induction_on generalizing u₁ u₂ with
  | ind n ih =>
    cases u₁ with
    | of x₁ =>
      have hn1 : n = 1 := hu₁.symm
      cases u₂ with
      | of x₂ =>
        refine ⟨congrArg FreeMagma.of (Subsingleton.elim x₁ x₂), funext fun j ↦ ?_⟩
        have hj0 : j = Fin.cast hu₁ ⟨0, by simp⟩ := by ext; omega
        rw [hj0]
        exact heq
      | mul a₂ b₂ =>
        change (a₂ * b₂).degree = n at hu₂
        rw [FreeMagma.degree_mul] at hu₂
        have ha := a₂.degree_pos
        have hb := b₂.degree_pos
        omega
    | mul a₁ b₁ =>
      change (a₁ * b₁).degree = n at hu₁
      cases u₂ with
      | of x₂ =>
        rw [FreeMagma.degree_mul] at hu₁
        change (FreeMagma.of x₂).degree = n at hu₂
        rw [FreeMagma.degree_of] at hu₂
        have ha := a₁.degree_pos
        have hb := b₁.degree_pos
        omega
      | mul a₂ b₂ =>
        change (a₂ * b₂).degree = n at hu₂
        have hmul : substLeavesFin a₁ rfl
              (fun j ↦ ψ₁ ⟨j.1, by rw [← hu₁, FreeMagma.degree_mul]; omega⟩) *
            substLeavesFin b₁ rfl
              (fun j ↦ ψ₁ ⟨a₁.degree + j.1, by rw [← hu₁, FreeMagma.degree_mul]; omega⟩) =
          substLeavesFin a₂ rfl
              (fun j ↦ ψ₂ ⟨j.1, by rw [← hu₂, FreeMagma.degree_mul]; omega⟩) *
            substLeavesFin b₂ rfl
              (fun j ↦ ψ₂ ⟨a₂.degree + j.1, by rw [← hu₂, FreeMagma.degree_mul]; omega⟩) :=
          heq
        injection hmul with hL hR
        have hdegL : a₁.degree * m = a₂.degree * m := by
          have h1 := congrArg FreeMagma.degree hL
          rw [substLeavesFin, degree_substLeaves_const _ (fun _ ↦ hψ₁ _),
            substLeavesFin, degree_substLeaves_const _ (fun _ ↦ hψ₂ _)] at h1
          exact h1
        have hm_pos : 0 < m := by
          have h0_lt : 0 < n := hu₁ ▸ (a₁ * b₁).degree_pos
          rw [← hψ₁ ⟨0, h0_lt⟩]
          exact FreeMagma.degree_pos _
        have ha_eq : a₁.degree = a₂.degree := Nat.eq_of_mul_eq_mul_right hm_pos hdegL
        have hb_eq : b₁.degree = b₂.degree := by
          rw [FreeMagma.degree_mul] at hu₁ hu₂; omega
        have ha_lt : a₁.degree < n := by
          rw [FreeMagma.degree_mul] at hu₁; have := b₁.degree_pos; omega
        have hb_lt : b₁.degree < n := by
          rw [FreeMagma.degree_mul] at hu₁; have := a₁.degree_pos; omega
        let ψ₁L : Fin a₁.degree → FreeMagma S :=
          fun j ↦ ψ₁ ⟨j.1, by rw [← hu₁, FreeMagma.degree_mul]; omega⟩
        let ψ₂L : Fin a₁.degree → FreeMagma S :=
          fun j ↦ ψ₂ ⟨j.1, by rw [← hu₂, FreeMagma.degree_mul]; omega⟩
        have hL' : substLeavesFin a₁ rfl ψ₁L = substLeavesFin a₂ ha_eq.symm ψ₂L := hL
        obtain ⟨ha_tree, hψ_L⟩ := ih a₁.degree ha_lt rfl ha_eq.symm
          (fun j ↦ hψ₁ _) (fun j ↦ hψ₂ _) hL'
        let ψ₁R : Fin b₁.degree → FreeMagma S :=
          fun j ↦ ψ₁ ⟨a₁.degree + j.1, by rw [← hu₁, FreeMagma.degree_mul]; omega⟩
        let ψ₂R : Fin b₁.degree → FreeMagma S :=
          fun j ↦ ψ₂ ⟨a₂.degree + j.1, by rw [← hu₂, FreeMagma.degree_mul]; omega⟩
        have hR' : substLeavesFin b₁ rfl ψ₁R = substLeavesFin b₂ hb_eq.symm ψ₂R := hR
        obtain ⟨hb_tree, hψ_R⟩ := ih b₁.degree hb_lt rfl hb_eq.symm
          (fun j ↦ hψ₁ _) (fun j ↦ hψ₂ _) hR'
        subst ha_tree; subst hb_tree
        refine ⟨rfl, funext fun j ↦ ?_⟩
        by_cases hj : j.1 < a₁.degree
        · exact congrFun hψ_L ⟨j.1, hj⟩
        · have hj_r : j.1 - a₁.degree < b₁.degree := by
            rw [FreeMagma.degree_mul] at hu₁; omega
          have h := congrFun hψ_R ⟨j.1 - a₁.degree, hj_r⟩
          have hn_eq : a₁.degree + b₁.degree = n := FreeMagma.degree_mul a₁ b₁ ▸ hu₁
          have hbound : a₁.degree + (j.1 - a₁.degree) < n := by omega
          dsimp only [ψ₁R, ψ₂R] at h
          calc ψ₁ j = ψ₁ ⟨a₁.degree + (j.1 - a₁.degree), hbound⟩ := by
                congr 1; ext; dsimp only; omega
            _ = ψ₂ ⟨a₁.degree + (j.1 - a₁.degree), hbound⟩ := h
            _ = ψ₂ j := by congr 1; ext; dsimp only; omega

/-- Biconditional uniqueness of positional leaf substitution on monomials of degree `n` and leaf
substitutions of degree `m`. -/
theorem substLeaves_eq_iff {S : Type*} {n m : ℕ}
    {u₁ u₂ : { u : FreeMagma Unit // u.degree = n }}
    {ψ₁ ψ₂ : Fin n → { v : FreeMagma S // v.degree = m }} :
    substLeavesFin u₁.1 u₁.2 (fun j ↦ (ψ₁ j).1) =
        substLeavesFin u₂.1 u₂.2 (fun j ↦ (ψ₂ j).1) ↔
      u₁ = u₂ ∧ ψ₁ = ψ₂ := by
  constructor
  · intro heq
    obtain ⟨hu, hψ⟩ := substLeavesFin_inj u₁.2 u₂.2
      (fun j ↦ (ψ₁ j).2) (fun j ↦ (ψ₂ j).2) heq
    exact ⟨Subtype.ext hu, funext fun j ↦ Subtype.ext (congrFun hψ j)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

section CorollaryOne

variable (k : Type u) [Field k] {S : Type*}

private lemma eval_single_const (u : FreeMagma Unit) (g : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) (MonoidAlgebra.single u (1 : k)) =
      ∑ φ : Fin u.degree → FreeNonUnitalNonAssocAlgebra.support g,
        MonoidAlgebra.single (substLeaves u fun j ↦ (φ j).1)
          (∏ j : Fin u.degree, g.coeff (φ j).1) := by
  classical
  induction u with
  | ih1 x =>
    have hlhs : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g)
        (MonoidAlgebra.single (FreeMagma.of x) (1 : k)) = g :=
      FreeNonUnitalNonAssocAlgebra.eval_of _ x
    rw [hlhs]
    conv_lhs => rw [freeNonUnital_eq_sum_support k S g]
    let e : FreeNonUnitalNonAssocAlgebra.support g ≃
        (Fin (FreeMagma.of x).degree → FreeNonUnitalNonAssocAlgebra.support g) :=
      { toFun := fun v _ ↦ v
        invFun := fun φ ↦ φ ⟨0, by simp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun φ ↦ funext fun j ↦ by
          have hj0 : j = ⟨0, by simp⟩ := by ext; have := j.2; simp at this; omega
          subst hj0; rfl }
    rw [← Finset.sum_coe_sort (FreeNonUnitalNonAssocAlgebra.support g)]
    refine Fintype.sum_equiv e _ _ fun v ↦ ?_
    let _ : Unique (Fin (FreeMagma.of x).degree) :=
      ⟨⟨⟨0, by simp⟩⟩, fun j ↦ by ext; have := j.2; simp at this; omega⟩
    rw [Fintype.prod_unique]
    rfl
  | ih2 u₁ u₂ ih₁ ih₂ =>
    have hmul : (MonoidAlgebra.single (u₁ * u₂) (1 : k) : FreeNonUnitalNonAssocAlgebra k Unit) =
        MonoidAlgebra.single u₁ 1 * MonoidAlgebra.single u₂ 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, FreeNonUnitalNonAssocAlgebra.eval_mul, ih₁, ih₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    let e : (Fin u₁.degree → FreeNonUnitalNonAssocAlgebra.support g) ×
          (Fin u₂.degree → FreeNonUnitalNonAssocAlgebra.support g) ≃
        (Fin (u₁ * u₂).degree → FreeNonUnitalNonAssocAlgebra.support g) :=
      { toFun := fun ⟨φ₁, φ₂⟩ j ↦
          if hj : j.1 < u₁.degree then φ₁ ⟨j.1, hj⟩
          else φ₂ ⟨j.1 - u₁.degree, by
            have := j.2; simp only [FreeMagma.degree_mul] at this; omega⟩
        invFun := fun φ ↦
          (fun j ↦ φ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩,
           fun j ↦ φ ⟨u₁.degree + j.1, by simp only [FreeMagma.degree_mul]; omega⟩)
        left_inv := fun ⟨φ₁, φ₂⟩ ↦ Prod.ext
          (funext fun j ↦ by simp [j.2])
          (funext fun j ↦ by
            have hnot : ¬ u₁.degree + j.1 < u₁.degree := by omega
            simp [hnot])
        right_inv := fun φ ↦ funext fun j ↦ by
          dsimp only
          by_cases hj : j.1 < u₁.degree
          · rw [dite_eq_left_of_eq_true (eq_true hj)]
          · have hj' : u₁.degree + (j.1 - u₁.degree) = j.1 := by omega
            rw [dite_eq_right_of_eq_false (eq_false hj)]
            exact congrArg φ (Fin.ext hj') }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨φ₁, φ₂⟩ ↦ ?_
    have he1 : ∀ j : Fin u₁.degree,
        e (φ₁, φ₂) ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩ = φ₁ j := fun j ↦ by
      change (if hj : j.1 < u₁.degree then φ₁ ⟨j.1, hj⟩ else _) = φ₁ j
      rw [dite_eq_left_of_eq_true (eq_true j.2)]
    have he2 : ∀ j : Fin u₂.degree,
        e (φ₁, φ₂) ⟨u₁.degree + j.1, by simp only [FreeMagma.degree_mul]; omega⟩ = φ₂ j :=
      fun j ↦ by
        have hnot : ¬ u₁.degree + j.1 < u₁.degree := by omega
        change (if hj : u₁.degree + j.1 < u₁.degree then _
          else φ₂ ⟨u₁.degree + j.1 - u₁.degree, by omega⟩) = φ₂ j
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        congr 1; ext; dsimp only; omega
    have hprod : ∏ j : Fin (u₁ * u₂).degree, g.coeff (e (φ₁, φ₂) j).1 =
        (∏ j : Fin u₁.degree, g.coeff (φ₁ j).1) * (∏ j : Fin u₂.degree, g.coeff (φ₂ j).1) := by
      let ψ : Fin (u₁.degree + u₂.degree) → k := fun j ↦ g.coeff (e (φ₁, φ₂) j).1
      change ∏ j : Fin (u₁.degree + u₂.degree), ψ j = _
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact congrArg (fun x : FreeNonUnitalNonAssocAlgebra.support g ↦ g.coeff x.1) (he1 j)
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact congrArg (fun x : FreeNonUnitalNonAssocAlgebra.support g ↦ g.coeff x.1) (he2 j)
    rw [hprod]
    congr 1
    rw [substLeaves_mul]
    congr 1
    · congr 1; funext j; exact congrArg Subtype.val (he1 j).symm
    · congr 1; funext j; exact congrArg Subtype.val (he2 j).symm

/-- Degree upper bound $\deg(f(g)) \le \deg(f)\deg(g)$ for univariate substitution. -/
theorem eval_const_degree_le (f : FreeNonUnitalNonAssocAlgebra k Unit)
    (g : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.degree (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f) ≤
      FreeNonUnitalNonAssocAlgebra.degree f * FreeNonUnitalNonAssocAlgebra.degree g := by
  classical
  rw [FreeNonUnitalNonAssocAlgebra.degree_def, Finset.sup_le_iff]
  intro w hw
  have hf_sum : FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f =
      ∑ u ∈ FreeNonUnitalNonAssocAlgebra.support f,
        f.coeff u • FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g)
          (MonoidAlgebra.single u (1 : k)) := by
    conv_lhs => rw [freeNonUnital_eq_sum_support k Unit f]
    rw [FreeNonUnitalNonAssocAlgebra.eval_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsm : (MonoidAlgebra.single u (f.coeff u) : FreeNonUnitalNonAssocAlgebra k Unit) =
        f.coeff u • MonoidAlgebra.single u (1 : k) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm, FreeNonUnitalNonAssocAlgebra.eval_smul]
  rw [hf_sum] at hw
  obtain ⟨u, hu, hwu⟩ := mem_support_finset_sum k (FreeNonUnitalNonAssocAlgebra.support f)
    (fun u ↦ f.coeff u • FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g)
      (MonoidAlgebra.single u (1 : k)))
    hw
  have hwu' : w ∈ FreeNonUnitalNonAssocAlgebra.support
      (∑ φ : Fin u.degree → FreeNonUnitalNonAssocAlgebra.support g,
        MonoidAlgebra.single (substLeaves u fun j ↦ (φ j).1)
          (∏ j : Fin u.degree, g.coeff (φ j).1)) := by
    rw [← eval_single_const]
    exact Finsupp.support_smul hwu
  obtain ⟨φ, _, hφ⟩ := mem_support_finset_sum k Finset.univ
    (fun φ : Fin u.degree → FreeNonUnitalNonAssocAlgebra.support g ↦
      MonoidAlgebra.single (substLeaves u fun j ↦ (φ j).1)
        (∏ j : Fin u.degree, g.coeff (φ j).1)) hwu'
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hφ), degree_substLeaves]
  have hu_le : u.degree ≤ FreeNonUnitalNonAssocAlgebra.degree f := Finset.le_sup hu
  calc ∑ j : Fin u.degree, ((φ j).1).degree
      ≤ ∑ _j : Fin u.degree, FreeNonUnitalNonAssocAlgebra.degree g :=
        Finset.sum_le_sum fun j _ ↦ Finset.le_sup (φ j).2
    _ = u.degree * FreeNonUnitalNonAssocAlgebra.degree g := by simp
    _ ≤ FreeNonUnitalNonAssocAlgebra.degree f * FreeNonUnitalNonAssocAlgebra.degree g :=
        Nat.mul_le_mul_right _ hu_le

/-- For nonzero univariate `f : F(x)` and `g : F(S)`, the substitution `f(g)` is nonzero and
has degree `f.degree * g.degree`. -/
theorem degree_eval_const_of_ne_zero {f : FreeNonUnitalNonAssocAlgebra k Unit}
    {g : FreeNonUnitalNonAssocAlgebra k S} (hf : f ≠ 0) (hg : g ≠ 0) :
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f ≠ 0 ∧
      FreeNonUnitalNonAssocAlgebra.degree (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f) =
        FreeNonUnitalNonAssocAlgebra.degree f * FreeNonUnitalNonAssocAlgebra.degree g := by
  classical
  let n := FreeNonUnitalNonAssocAlgebra.degree f
  let m := FreeNonUnitalNonAssocAlgebra.degree g
  have hn_pos : 0 < n := FreeNonUnitalNonAssocAlgebra.degree_pos_iff.mpr hf
  have hm_pos : 0 < m := FreeNonUnitalNonAssocAlgebra.degree_pos_iff.mpr hg
  obtain ⟨u₀, hu₀_mem, hu₀_deg⟩ :
      ∃ u₀ ∈ FreeNonUnitalNonAssocAlgebra.support f, u₀.degree = n :=
    Finset.exists_mem_eq_sup _ (FreeNonUnitalNonAssocAlgebra.support_nonempty_iff.mpr hf) _
      |>.imp fun u hu ↦ ⟨hu.1, hu.2.symm⟩
  obtain ⟨v₀, hv₀_mem, hv₀_deg⟩ :
      ∃ v₀ ∈ FreeNonUnitalNonAssocAlgebra.support g, v₀.degree = m :=
    Finset.exists_mem_eq_sup _ (FreeNonUnitalNonAssocAlgebra.support_nonempty_iff.mpr hg) _
      |>.imp fun v hv ↦ ⟨hv.1, hv.2.symm⟩
  let w₀ : FreeMagma S := substLeaves u₀ fun _ ↦ v₀
  have hw₀_deg : w₀.degree = n * m :=
    (degree_substLeaves_const u₀ (ψ := fun _ ↦ v₀) fun _ ↦ hv₀_deg).trans (by rw [hu₀_deg])
  have hcoeff : (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f).coeff w₀ =
      f.coeff u₀ * g.coeff v₀ ^ u₀.degree := by
    conv_lhs => rw [freeNonUnital_eq_sum_support k Unit f, FreeNonUnitalNonAssocAlgebra.eval_sum]
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    have hterm : ∀ u ∈ FreeNonUnitalNonAssocAlgebra.support f,
        (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g)
          (MonoidAlgebra.single u (f.coeff u))).coeff w₀ =
        if u = u₀ then f.coeff u₀ * g.coeff v₀ ^ u₀.degree else 0 := by
      intro u hu
      have hsm : (MonoidAlgebra.single u (f.coeff u) : FreeNonUnitalNonAssocAlgebra k Unit) =
          f.coeff u • MonoidAlgebra.single u (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsm, FreeNonUnitalNonAssocAlgebra.eval_smul, eval_single_const,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
        Finset.sum_apply']
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hinner : ∀ φ : Fin u.degree → FreeNonUnitalNonAssocAlgebra.support g,
          (if substLeaves u (fun j ↦ (φ j).1) = w₀ then ∏ j, g.coeff (φ j).1 else 0) =
          if u = u₀ then
            if φ = fun _ ↦ ⟨v₀, hv₀_mem⟩ then g.coeff v₀ ^ u₀.degree else 0
          else 0 := by
        intro φ
        by_cases hsub : substLeaves u (fun j ↦ (φ j).1) = w₀
        · have hdeg_sub := congrArg FreeMagma.degree hsub
          rw [degree_substLeaves, hw₀_deg] at hdeg_sub
          have hu_le : u.degree ≤ n := Finset.le_sup hu
          have hφ_le : ∀ j, ((φ j).1).degree ≤ m := fun j ↦ Finset.le_sup (φ j).2
          have hsum_le : ∑ j : Fin u.degree, ((φ j).1).degree ≤ u.degree * m := by
            calc ∑ j : Fin u.degree, ((φ j).1).degree
                ≤ ∑ _j : Fin u.degree, m := Finset.sum_le_sum fun j _ ↦ hφ_le j
              _ = u.degree * m := by simp
          have hu_eq_n : u.degree = n := by
            by_contra hlt
            have hlt' : u.degree < n := lt_of_le_of_ne hu_le hlt
            have hstrict : u.degree * m < n * m := Nat.mul_lt_mul_of_pos_right hlt' hm_pos
            omega
          have hφ_eq_m : ∀ j, ((φ j).1).degree = m := fun j ↦ by
            by_contra hne
            have hlt : ((φ j).1).degree < m := lt_of_le_of_ne (hφ_le j) hne
            have hsum_lt : ∑ i : Fin u.degree, ((φ i).1).degree <
                ∑ _i : Fin u.degree, m :=
              Finset.sum_lt_sum (fun i _ ↦ hφ_le i) ⟨j, Finset.mem_univ j, hlt⟩
            simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, hu_eq_n] at hsum_lt
            omega
          have heq_fin : substLeavesFin u hu_eq_n (fun j ↦ (φ (Fin.cast hu_eq_n.symm j)).1) =
              substLeavesFin u₀ hu₀_deg (fun _ ↦ v₀) := by
            simpa [substLeavesFin, w₀] using hsub
          obtain ⟨hu_eq, hψ_eq⟩ := substLeavesFin_inj hu_eq_n hu₀_deg
            (fun j ↦ hφ_eq_m _) (fun _ ↦ hv₀_deg) heq_fin
          subst hu_eq
          have hφ_eq : φ = fun _ ↦ ⟨v₀, hv₀_mem⟩ := funext fun j ↦ Subtype.ext <| by
            simpa using congrFun hψ_eq ⟨j.1, hu_eq_n ▸ j.2⟩
          subst hφ_eq
          simp [hsub]
        · split_ifs with hu_eq hφ_eq
          · subst hu_eq; subst hφ_eq; exact absurd rfl hsub
          · rfl
          · rfl
      simp_rw [hinner]
      split_ifs with hu_eq
      · subst hu_eq
        simp [Finset.sum_ite_eq']
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hu₀_mem]
  have hne : (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f).coeff w₀ ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hu₀_mem)
      (pow_ne_zero _ (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mp hv₀_mem))
  have hmem_w₀ : w₀ ∈ FreeNonUnitalNonAssocAlgebra.support
      (FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f) :=
    FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hne
  refine ⟨FreeNonUnitalNonAssocAlgebra.support_nonempty_iff.mp ⟨w₀, hmem_w₀⟩,
    le_antisymm (eval_const_degree_le k f g) ?_⟩
  rw [← hw₀_deg]
  exact Finset.le_sup hmem_w₀

private lemma degree_eq_one_iff_mem_homogSubmodule_one {α : Type*}
    {p : FreeNonUnitalNonAssocAlgebra k α} (hp : p ≠ 0) :
    p ∈ homogSubmodule k α 1 ↔ FreeNonUnitalNonAssocAlgebra.degree p = 1 := by
  constructor
  · intro hmem
    obtain ⟨w₀, hw₀⟩ := FreeNonUnitalNonAssocAlgebra.support_nonempty_iff.mpr hp
    exact le_antisymm (Finset.sup_le fun w hw ↦ (hmem w hw).le)
      ((hmem w₀ hw₀).symm.trans_le (Finset.le_sup hw₀))
  · intro hdeg w hw
    have h1 := w.degree_pos
    have h2 : w.degree ≤ FreeNonUnitalNonAssocAlgebra.degree p := Finset.le_sup hw
    omega

/-- For nonzero `f : F(x)` and `g : F(S)`, `f(g) ∈ F₁` if and only if `f ∈ F₁` and `g ∈ F₁`. -/
theorem eval_const_mem_homogSubmodule_one_iff_of_ne_zero
    {f : FreeNonUnitalNonAssocAlgebra k Unit} {g : FreeNonUnitalNonAssocAlgebra k S}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f ∈ homogSubmodule k S 1 ↔
      f ∈ homogSubmodule k Unit 1 ∧ g ∈ homogSubmodule k S 1 := by
  obtain ⟨hfg_ne, hdeg⟩ := degree_eval_const_of_ne_zero k hf hg
  rw [degree_eq_one_iff_mem_homogSubmodule_one k hfg_ne,
    degree_eq_one_iff_mem_homogSubmodule_one k hf,
    degree_eq_one_iff_mem_homogSubmodule_one k hg, hdeg]
  exact ⟨fun h ↦ ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩

/-- For arbitrary `f : F(x)` and `g : F(S)`, `f(g) ∈ F₁` if and only if `f = 0`, `g = 0`, or both
`f ∈ F₁` and `g ∈ F₁`. -/
theorem eval_const_mem_homogSubmodule_one_iff
    (f : FreeNonUnitalNonAssocAlgebra k Unit) (g : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f ∈ homogSubmodule k S 1 ↔
      f = 0 ∨ g = 0 ∨ (f ∈ homogSubmodule k Unit 1 ∧ g ∈ homogSubmodule k S 1) := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg
      have hzero_single : ∀ u : FreeMagma Unit,
          FreeNonUnitalNonAssocAlgebra.eval (fun _ : Unit ↦ (0 : FreeNonUnitalNonAssocAlgebra k S))
            (MonoidAlgebra.single u (1 : k)) = 0 := fun u ↦ by
        induction u with
        | ih1 x => exact FreeNonUnitalNonAssocAlgebra.eval_of _ x
        | ih2 u₁ u₂ ih₁ _ =>
          have hmul : (MonoidAlgebra.single (u₁ * u₂) (1 : k) :
              FreeNonUnitalNonAssocAlgebra k Unit) =
              MonoidAlgebra.single u₁ 1 * MonoidAlgebra.single u₂ 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rw [hmul, FreeNonUnitalNonAssocAlgebra.eval_mul, ih₁, zero_mul]
      have heval : FreeNonUnitalNonAssocAlgebra.eval (fun _ : Unit ↦
          (0 : FreeNonUnitalNonAssocAlgebra k S)) f = 0 := by
        conv_lhs => rw [freeNonUnital_eq_sum_support k Unit f]
        rw [FreeNonUnitalNonAssocAlgebra.eval_sum]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hsm : (MonoidAlgebra.single w (f.coeff w) : FreeNonUnitalNonAssocAlgebra k Unit) =
            f.coeff w • MonoidAlgebra.single w (1 : k) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsm, FreeNonUnitalNonAssocAlgebra.eval_smul, hzero_single, smul_zero]
      simp [heval]
    · simp only [hf, hg, false_or]
      exact eval_const_mem_homogSubmodule_one_iff_of_ne_zero k hf hg

/-- Counterexample showing `f ≠ 0` cannot be omitted in `f(g) ∈ F₁ ↔ f ∈ F₁ ∧ g ∈ F₁`: with
`f = 0` and `g = x * x` in `F(x)`, `f(g) = 0 ∈ F₁` while `g ∉ F₁`. -/
theorem cor1_counterexample_left_zero :
    let f : FreeNonUnitalNonAssocAlgebra k Unit := 0
    let g : FreeNonUnitalNonAssocAlgebra k Unit :=
      FreeNonUnitalNonAssocAlgebra.of k () * FreeNonUnitalNonAssocAlgebra.of k ()
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f ∈ homogSubmodule k Unit 1 ∧
      ¬ (f ∈ homogSubmodule k Unit 1 ∧ g ∈ homogSubmodule k Unit 1) := by
  dsimp only
  refine ⟨by simp, fun ⟨_, hg⟩ ↦ ?_⟩
  have hmem : FreeMagma.of () * FreeMagma.of () ∈ FreeNonUnitalNonAssocAlgebra.support
      (FreeNonUnitalNonAssocAlgebra.of k () * FreeNonUnitalNonAssocAlgebra.of k ()) := by
    simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      FreeNonUnitalNonAssocAlgebra.mem_support_iff]
  have hdeg := hg (FreeMagma.of () * FreeMagma.of ()) hmem
  simp at hdeg

/-- Counterexample showing `g ≠ 0` cannot be omitted in `f(g) ∈ F₁ ↔ f ∈ F₁ ∧ g ∈ F₁`: with
`f = x * x` and `g = 0` in `F(x)`, `f(g) = 0 ∈ F₁` while `f ∉ F₁`. -/
theorem cor1_counterexample_right_zero :
    let f : FreeNonUnitalNonAssocAlgebra k Unit :=
      FreeNonUnitalNonAssocAlgebra.of k () * FreeNonUnitalNonAssocAlgebra.of k ()
    let g : FreeNonUnitalNonAssocAlgebra k Unit := 0
    FreeNonUnitalNonAssocAlgebra.eval (fun _ ↦ g) f ∈ homogSubmodule k Unit 1 ∧
      ¬ (f ∈ homogSubmodule k Unit 1 ∧ g ∈ homogSubmodule k Unit 1) := by
  dsimp only
  refine ⟨by simp [FreeNonUnitalNonAssocAlgebra.of], fun ⟨hf, _⟩ ↦ ?_⟩
  have hmem : FreeMagma.of () * FreeMagma.of () ∈ FreeNonUnitalNonAssocAlgebra.support
      (FreeNonUnitalNonAssocAlgebra.of k () * FreeNonUnitalNonAssocAlgebra.of k ()) := by
    simp [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      FreeNonUnitalNonAssocAlgebra.mem_support_iff]
  have hdeg := hf (FreeMagma.of () * FreeMagma.of ()) hmem
  simp at hdeg

end CorollaryOne

end MonomialSubstitution

end Papers.arxiv_1106_4853
