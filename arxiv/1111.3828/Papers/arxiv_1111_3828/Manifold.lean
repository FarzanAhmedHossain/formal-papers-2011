module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sima Verbitsky, "Curves on Oeljeklaus-Toma
   Manifolds", arXiv:1111.3828, https://arxiv.org/abs/1111.3828. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.AdmissibleUnits
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.Quotient.Descent
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Oeljeklaus--Toma Manifolds

Formalization of the construction and topological/complex-analytic properties of
Oeljeklaus--Toma manifolds from Section 1.1 (`main.tex:169-210`; Definition 1.4, `main.tex:208`)
of Sima Verbitsky, "Curves on Oeljeklaus-Toma Manifolds" (`arXiv:1111.3828`).

Let $K$ be a number field of signature $(s, t)$ with $s = r_1(K) > 0$ real places and
$t = r_2(K) > 0$ complex places (`main.tex:171`), with ring of algebraic integers
$\mathcal{O}_K$ and unit group $\mathcal{O}_K^*$ (Definition 1.1, `main.tex:173-174`). Let
$\sigma$ (`ComplexEmbeddingChoice K`) be any choice of one complex embedding
$K \hookrightarrow \mathbb{C}$ from each complex-conjugate pair (`main.tex:178-179`), and let
$U \le \mathcal{O}_K^{*, +}$ be an admissible subgroup (`NumberField.IsAdmissibleSubgroup`,
Definition 1.3, `main.tex:189`, requiring the real-place logarithmic image
`NumberField.realLogSubmodule` to be a $\mathbb{Z}$-lattice `IsZLattice`, Definition 1.2,
`main.tex:187`) of totally real-positive units. The semidirect product $U \ltimes \mathcal{O}_K$
(`OTGroup K U`) acts via `OTActionGroup K U σ` freely, properly discontinuously, and
biholomorphically on $\mathbb{H}^s \times \mathbb{C}^t$ via
$(u, a) \cdot (z_w)_w = (\sigma_w(u) z_w + \sigma_w(a))_w$, yielding a compact, connected,
Hausdorff complex manifold $X(K, U, \sigma)$ (`OeljeklausTomaManifold K U σ`) of complex
dimension $s + t$.

## Main declarations

- **Places, ambient space, and embedding choices**:
  `Papers.arxiv_1111_3828.RealPlace`,
  `Papers.arxiv_1111_3828.ComplexPlace`,
  `Papers.arxiv_1111_3828.OTAmbientSpace`,
  `Papers.arxiv_1111_3828.realEmbed`,
  `Papers.arxiv_1111_3828.realEmbedℂ`,
  `Papers.arxiv_1111_3828.ComplexEmbeddingChoice`,
  `Papers.arxiv_1111_3828.ComplexEmbeddingChoice.canonical`,
  `Papers.arxiv_1111_3828.ComplexEmbeddingChoice.conjugate`,
  `Papers.arxiv_1111_3828.complexEmbed`.
- **Universal cover $\mathbb{H}^s \times \mathbb{C}^t$**:
  `Papers.arxiv_1111_3828.otUniversalCoverOpens`,
  `Papers.arxiv_1111_3828.OTUniversalCover`,
  `Papers.arxiv_1111_3828.OTUniversalCover.mk`,
  `Papers.arxiv_1111_3828.OTUniversalCover.im_pos`,
  `Papers.arxiv_1111_3828.OTUniversalCover.ext`,
  `Papers.arxiv_1111_3828.OTUniversalCover.basePoint`.
- **Semidirect product $U \ltimes \mathcal{O}_K$ and affine action**:
  `Papers.arxiv_1111_3828.unitMulAut`,
  `Papers.arxiv_1111_3828.OTGroup`,
  `Papers.arxiv_1111_3828.OTGroup.mk`,
  `Papers.arxiv_1111_3828.OTGroup.unit`,
  `Papers.arxiv_1111_3828.OTGroup.add`,
  `Papers.arxiv_1111_3828.OTGroup.ext`,
  `Papers.arxiv_1111_3828.OTActionGroup`,
  `Papers.arxiv_1111_3828.ambientSMul`,
  `Papers.arxiv_1111_3828.ambientSMul_apply`,
  `Papers.arxiv_1111_3828.ambientSMul_one`,
  `Papers.arxiv_1111_3828.ambientSMul_mul`,
  `Papers.arxiv_1111_3828.ambientSMul_im_pos`,
  `Papers.arxiv_1111_3828.instIsCancelSMulOTActionGroup`,
  `Papers.arxiv_1111_3828.instProperlyDiscontinuousSMulOTActionGroup`.
- **Oeljeklaus--Toma quotient manifold, compactness, and existence**:
  `Papers.arxiv_1111_3828.OeljeklausTomaManifold`,
  `Papers.arxiv_1111_3828.quotientProj`,
  `Papers.arxiv_1111_3828.quotientProj_def`,
  `Papers.arxiv_1111_3828.quotientProj_surjective`,
  `Papers.arxiv_1111_3828.quotientProj_smul`,
  `Papers.arxiv_1111_3828.quotientProj_eq_iff`,
  `Papers.arxiv_1111_3828.contMDiff_quotientProj`,
  `Papers.arxiv_1111_3828.isLocalDiffeomorph_quotientProj`,
  `Papers.arxiv_1111_3828.isLocalDiffeomorph_real_quotientProj`,
  `Papers.arxiv_1111_3828.compactSpace_oeljeklausTomaManifold`,
  `Papers.arxiv_1111_3828.instCompactSpaceOeljeklausTomaManifold`,
  `Papers.arxiv_1111_3828.exists_oeljeklausTomaManifold_of_signature`.
-/

public section

open scoped Manifold ContDiff NumberField nonZeroDivisors
open TopologicalSpace

namespace Papers.arxiv_1111_3828

/-! ### Places, Ambient Space, and Embeddings -/

/-- A real infinite place of a field `K`. -/
abbrev RealPlace (K : Type*) [Field K] :=
  { w : NumberField.InfinitePlace K // w.IsReal }

/-- A complex infinite place of a field `K`. -/
abbrev ComplexPlace (K : Type*) [Field K] :=
  { w : NumberField.InfinitePlace K // w.IsComplex }

/-- Fintype instance on `RealPlace K` scoped to `Papers.arxiv_1111_3828`. -/
noncomputable scoped instance instFintypeRealPlace
    {K : Type*} [Field K] [NumberField K] :
    Fintype (RealPlace K) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Fintype instance on `ComplexPlace K` scoped to `Papers.arxiv_1111_3828`. -/
noncomputable scoped instance instFintypeComplexPlace
    {K : Type*} [Field K] [NumberField K] :
    Fintype (ComplexPlace K) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- The complex ambient vector space `ℂ^s × ℂ^t` associated to a field `K`. -/
abbrev OTAmbientSpace (K : Type*) [Field K] :=
  (RealPlace K → ℂ) × (ComplexPlace K → ℂ)

/-- The real field embedding `K →+* ℝ` associated to a real infinite place `w`. -/
@[expose] noncomputable def realEmbed {K : Type*} [Field K] (w : RealPlace K) : K →+* ℝ :=
  NumberField.InfinitePlace.embedding_of_isReal w.2

/-- Evaluation of `realEmbed` at an element of `K`. -/
@[simp]
theorem realEmbed_apply {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    realEmbed w x = NumberField.InfinitePlace.embedding_of_isReal w.2 x :=
  rfl

/-- The complexified real embedding `K →+* ℂ` associated to a real infinite place `w`. -/
@[expose] noncomputable def realEmbedℂ {K : Type*} [Field K] (w : RealPlace K) : K →+* ℂ :=
  Complex.ofRealHom.comp (realEmbed w)

/-- Evaluation of `realEmbedℂ` at an element of `K`. -/
@[simp]
theorem realEmbedℂ_apply {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    realEmbedℂ w x = (realEmbed w x : ℂ) :=
  rfl

/-- Real part of `realEmbedℂ w x`. -/
theorem realEmbedℂ_re {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    (realEmbedℂ w x).re = realEmbed w x :=
  Complex.ofReal_re _

/-- Imaginary part of `realEmbedℂ w x`. -/
theorem realEmbedℂ_im {K : Type*} [Field K] (w : RealPlace K) (x : K) :
    (realEmbedℂ w x).im = 0 :=
  Complex.ofReal_im _

/-- A choice of one complex field embedding `K →+* ℂ` for each complex infinite place of `K`,
picking one representative from each complex-conjugate pair `{σ, σ̄}` (Section 1.1,
`main.tex:178-179`). -/
@[ext]
structure ComplexEmbeddingChoice (K : Type*) [Field K] where
  /-- The chosen complex embedding `K →+* ℂ` associated to each complex infinite place `w`. -/
  embed : ComplexPlace K → (K →+* ℂ)
  /-- Each chosen embedding induces the corresponding complex infinite place. -/
  mk_embed : ∀ w : ComplexPlace K, NumberField.InfinitePlace.mk (embed w) = w.1

namespace ComplexEmbeddingChoice

/-- The canonical choice selecting Mathlib's `w.1.embedding` at every complex infinite place. -/
@[expose] noncomputable def canonical (K : Type*) [Field K] : ComplexEmbeddingChoice K where
  embed w := w.1.embedding
  mk_embed w := w.1.mk_embedding

/-- `ComplexEmbeddingChoice K` is nonempty via `ComplexEmbeddingChoice.canonical K`. -/
instance instNonempty {K : Type*} [Field K] : Nonempty (ComplexEmbeddingChoice K) :=
  ⟨canonical K⟩

/-- Replace every chosen complex embedding by its complex conjugate. -/
@[expose] noncomputable def conjugate {K : Type*} [Field K] (σ : ComplexEmbeddingChoice K) :
    ComplexEmbeddingChoice K where
  embed w := NumberField.ComplexEmbedding.conjugate (σ.embed w)
  mk_embed w :=
    (NumberField.InfinitePlace.mk_conjugate_eq (σ.embed w)).trans (σ.mk_embed w)

/-- The absolute value of `σ.embed w x` equals `w.1 x` (independent of the conjugate choice). -/
theorem norm_embed_eq {K : Type*} [Field K] (σ : ComplexEmbeddingChoice K)
    (w : ComplexPlace K) (x : K) :
    ‖σ.embed w x‖ = w.1 x := by
  have h := congrArg (fun p : NumberField.InfinitePlace K ↦ p x) (σ.mk_embed w)
  simpa only [NumberField.InfinitePlace.apply] using h

/-- At each complex infinite place `w`, `σ.embed w` is either `w.1.embedding` or its complex
conjugate. -/
theorem embed_eq_or_conjugate {K : Type*} [Field K] (σ : ComplexEmbeddingChoice K)
    (w : ComplexPlace K) :
    σ.embed w = w.1.embedding ∨
      σ.embed w = NumberField.ComplexEmbedding.conjugate w.1.embedding := by
  have h : NumberField.InfinitePlace.mk w.1.embedding = NumberField.InfinitePlace.mk (σ.embed w) :=
    w.1.mk_embedding.trans (σ.mk_embed w).symm
  rw [NumberField.InfinitePlace.mk_eq_iff] at h
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

end ComplexEmbeddingChoice

/-- The chosen complex field embedding `K →+* ℂ` associated to `σ` and a complex infinite place
`w`. -/
@[expose] noncomputable def complexEmbed {K : Type*} [Field K] (σ : ComplexEmbeddingChoice K)
    (w : ComplexPlace K) : K →+* ℂ :=
  σ.embed w

/-- Evaluation of `complexEmbed` at an element of `K`. -/
@[simp]
theorem complexEmbed_apply {K : Type*} [Field K] (σ : ComplexEmbeddingChoice K)
    (w : ComplexPlace K) (x : K) :
    complexEmbed σ w x = σ.embed w x :=
  rfl

/-! ### Universal Cover `ℍ^s × ℂ^t` -/

/-- The open upper-half-plane product `ℍ^s × ℂ^t` inside `OTAmbientSpace K`. -/
@[expose] def otUniversalCoverOpens (K : Type*) [Field K] [NumberField K] :
    Opens (OTAmbientSpace K) where
  carrier := { z : OTAmbientSpace K | ∀ w : RealPlace K, 0 < (z.1 w).im }
  is_open' := by
    have heq : { f : RealPlace K → ℂ | ∀ w : RealPlace K, 0 < (f w).im } =
        ⋂ w : RealPlace K, (fun f : RealPlace K → ℂ ↦ f w) ⁻¹' { ζ : ℂ | 0 < ζ.im } := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    have hpi : IsOpen { f : RealPlace K → ℂ | ∀ w : RealPlace K, 0 < (f w).im } := by
      rw [heq]
      exact isOpen_iInter_of_finite fun w ↦
        (isOpen_lt continuous_const Complex.continuous_im).preimage (continuous_apply w)
    exact hpi.preimage continuous_fst

/-- Membership in `otUniversalCoverOpens K`. -/
@[simp]
theorem mem_otUniversalCoverOpens {K : Type*} [Field K] [NumberField K]
    {z : OTAmbientSpace K} :
    z ∈ otUniversalCoverOpens K ↔ ∀ w : RealPlace K, 0 < (z.1 w).im :=
  Iff.rfl

/-- The universal cover `ℍ^s × ℂ^t` of an Oeljeklaus--Toma manifold. -/
abbrev OTUniversalCover (K : Type*) [Field K] [NumberField K] :=
  ↥(otUniversalCoverOpens K)

namespace OTUniversalCover

variable {K : Type*} [Field K] [NumberField K]

/-- Construct a point of `OTUniversalCover K` from ambient coordinates with positive imaginary
parts at all real places. -/
@[expose] def mk (z : OTAmbientSpace K) (hz : ∀ w : RealPlace K, 0 < (z.1 w).im) :
    OTUniversalCover K :=
  ⟨z, hz⟩

/-- Ambient coordinates of `OTUniversalCover.mk`. -/
@[simp]
theorem coe_mk (z : OTAmbientSpace K) (hz : ∀ w : RealPlace K, 0 < (z.1 w).im) :
    (mk z hz).1 = z :=
  rfl

/-- Positivity of imaginary parts at all real infinite places for points of `OTUniversalCover K`. -/
theorem im_pos (z : OTUniversalCover K) (w : RealPlace K) :
    0 < (z.1.1 w).im :=
  z.2 w

/-- Extensionality for points of `OTUniversalCover K`. -/
@[ext]
theorem ext {z₁ z₂ : OTUniversalCover K} (h : z₁.1 = z₂.1) : z₁ = z₂ :=
  Subtype.ext h

/-- Canonical base point `(i, …, i; 0, …, 0)` in `OTUniversalCover K`. -/
@[expose] def basePoint : OTUniversalCover K :=
  mk (fun _ ↦ Complex.I, fun _ ↦ 0) fun _ ↦ by
    simp only [Complex.I_im, zero_lt_one]

end OTUniversalCover

/-- `OTUniversalCover K` is nonempty via `OTUniversalCover.basePoint`. -/
instance instNonemptyOTUniversalCover {K : Type*} [Field K] [NumberField K] :
    Nonempty (OTUniversalCover K) :=
  ⟨OTUniversalCover.basePoint⟩

/-- `OTUniversalCover K` is nontrivial for every number field `K`. -/
instance instNontrivialOTUniversalCover {K : Type*} [Field K] [NumberField K] :
    Nontrivial (OTUniversalCover K) := by
  refine ⟨⟨OTUniversalCover.basePoint,
    OTUniversalCover.mk (fun _ ↦ 2 * Complex.I, fun _ ↦ 1) fun _ ↦ by
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
        Complex.I_re, mul_zero, add_zero, zero_lt_two],
    fun h ↦ ?_⟩⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  obtain hw | hw := w.isReal_or_isComplex
  · have h1 := congrArg (fun z : OTUniversalCover K ↦ (z.1.1 ⟨w, hw⟩).im) h
    simp only [OTUniversalCover.basePoint, OTUniversalCover.coe_mk, Complex.I_im,
      Complex.mul_im, Complex.re_ofNat, mul_one, Complex.im_ofNat, Complex.I_re, mul_zero,
      add_zero] at h1
    linarith
  · have h2 := congrArg (fun z : OTUniversalCover K ↦ z.1.2 ⟨w, hw⟩) h
    simp only [OTUniversalCover.basePoint, OTUniversalCover.coe_mk] at h2
    exact zero_ne_one h2

private theorem convex_otUniversalCoverOpens (K : Type*) [Field K] [NumberField K] :
    Convex ℝ (otUniversalCoverOpens K : Set (OTAmbientSpace K)) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab w
  simp only [SetLike.mem_coe, mem_otUniversalCoverOpens] at hz₁ hz₂ ⊢
  simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    rw [zero_mul, zero_add]
    exact mul_pos hb_pos (hz₂ w)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hz₁ w)) (mul_nonneg hb (hz₂ w).le)

/-- `OTUniversalCover K` is connected as a convex open subset of `OTAmbientSpace K`. -/
instance instConnectedSpaceOTUniversalCover {K : Type*} [Field K] [NumberField K] :
    ConnectedSpace (OTUniversalCover K) := by
  have hne : (otUniversalCoverOpens K : Set (OTAmbientSpace K)).Nonempty :=
    ⟨(OTUniversalCover.basePoint (K := K)).1, (OTUniversalCover.basePoint (K := K)).2⟩
  have hpre : IsPreconnected (otUniversalCoverOpens K : Set (OTAmbientSpace K)) :=
    (convex_otUniversalCoverOpens K).isPreconnected
  exact Subtype.connectedSpace ⟨hne, hpre⟩

/-! ### Semidirect Product `U ⋉ 𝓞 K` and Affine Action -/

/-- Multiplicative action of a unit subgroup `U ≤ (𝓞 K)ˣ` by group automorphisms on
`Multiplicative (𝓞 K)`. -/
@[expose] def unitMulAut (K : Type*) [Field K] (U : Subgroup (𝓞 K)ˣ) :
    U →* MulAut (Multiplicative (𝓞 K)) where
  toFun u :=
    { toFun := fun a ↦ Multiplicative.ofAdd (((u : (𝓞 K)ˣ) : 𝓞 K) * Multiplicative.toAdd a)
      invFun := fun a ↦
        Multiplicative.ofAdd ((((u⁻¹ : U) : (𝓞 K)ˣ) : 𝓞 K) * Multiplicative.toAdd a)
      left_inv := fun a ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel,
          Units.val_one, one_mul, ofAdd_toAdd]
      right_inv := fun a ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel,
          Units.val_one, one_mul, ofAdd_toAdd]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by
    ext a
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, OneMemClass.coe_one, Units.val_one,
      one_mul, ofAdd_toAdd, MulAut.one_apply]
  map_mul' u v := by
    ext a
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, Subgroup.coe_mul, Units.val_mul,
      mul_assoc, toAdd_ofAdd, MulAut.mul_apply]

/-- The affine transformation group `U ⋉ 𝓞 K` associated to a unit subgroup `U ≤ (𝓞 K)ˣ`. -/
abbrev OTGroup (K : Type*) [Field K] (U : Subgroup (𝓞 K)ˣ) :=
  Multiplicative (𝓞 K) ⋊[unitMulAut K U] U

namespace OTGroup

variable {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}

/-- Construct an element `(u, a)` of `OTGroup K U` from `u : U` and `a : 𝓞 K`. -/
@[expose] def mk (u : U) (a : 𝓞 K) : OTGroup K U :=
  ⟨Multiplicative.ofAdd a, u⟩

/-- The unit component `u ∈ U` of an element of `OTGroup K U`. -/
@[expose] def unit (g : OTGroup K U) : U :=
  g.right

/-- The translation component `a ∈ 𝓞 K` of an element of `OTGroup K U`. -/
@[expose] def add (g : OTGroup K U) : 𝓞 K :=
  Multiplicative.toAdd g.left

/-- Unit component of `OTGroup.mk u a`. -/
@[simp]
theorem mk_unit (u : U) (a : 𝓞 K) : (mk u a).unit = u :=
  rfl

/-- Translation component of `OTGroup.mk u a`. -/
@[simp]
theorem mk_add (u : U) (a : 𝓞 K) : (mk u a).add = a :=
  rfl

/-- Reconstruct an element of `OTGroup K U` from its unit and translation components. -/
@[simp]
theorem mk_unit_add (g : OTGroup K U) : mk g.unit g.add = g :=
  rfl

/-- Extensionality for elements of `OTGroup K U`. -/
@[ext]
theorem ext {g₁ g₂ : OTGroup K U} (hu : g₁.unit = g₂.unit) (ha : g₁.add = g₂.add) :
    g₁ = g₂ :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective ha) hu

/-- Unit component of the identity element of `OTGroup K U`. -/
@[simp]
theorem one_unit : (1 : OTGroup K U).unit = 1 :=
  rfl

/-- Translation component of the identity element of `OTGroup K U`. -/
@[simp]
theorem one_add : (1 : OTGroup K U).add = 0 :=
  rfl

/-- Unit component of a product in `OTGroup K U`. -/
@[simp]
theorem mul_unit (g₁ g₂ : OTGroup K U) : (g₁ * g₂).unit = g₁.unit * g₂.unit :=
  rfl

/-- Translation component of a product in `OTGroup K U`. -/
@[simp]
theorem mul_add (g₁ g₂ : OTGroup K U) :
    (g₁ * g₂).add = g₁.add + ((g₁.unit : (𝓞 K)ˣ) : 𝓞 K) * g₂.add :=
  rfl

/-- Unit component of an inverse in `OTGroup K U`. -/
@[simp]
theorem inv_unit (g : OTGroup K U) : g⁻¹.unit = g.unit⁻¹ :=
  rfl

/-- Translation component of an inverse in `OTGroup K U`. -/
@[simp]
theorem inv_add (g : OTGroup K U) :
    g⁻¹.add = -((((g.unit⁻¹ : U) : (𝓞 K)ˣ) : 𝓞 K) * g.add) := by
  simp only [add, unit, SemidirectProduct.inv_left, unitMulAut, MonoidHom.coe_mk,
    OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, toAdd_inv, mul_neg]

end OTGroup

/-- `OTGroup K U` tagged with a choice `σ : ComplexEmbeddingChoice K` of complex embeddings,
determining its affine action on `OTUniversalCover K` (Section 1.1, `main.tex:178-179, 196-208`).
-/
@[ext]
structure OTActionGroup (K : Type*) [Field K] (U : Subgroup (𝓞 K)ˣ)
    (σ : ComplexEmbeddingChoice K) where
  /-- Wrap an element of `OTGroup K U`. -/
  ofGroup ::
  /-- The underlying element of `OTGroup K U`. -/
  val : OTGroup K U

namespace OTActionGroup

variable {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}

instance : Group (OTActionGroup K U σ) where
  mul g₁ g₂ := ⟨g₁.val * g₂.val⟩
  one := ⟨1⟩
  inv g := ⟨g.val⁻¹⟩
  mul_assoc g₁ g₂ g₃ := OTActionGroup.ext (mul_assoc g₁.val g₂.val g₃.val)
  one_mul g := OTActionGroup.ext (one_mul g.val)
  mul_one g := OTActionGroup.ext (mul_one g.val)
  inv_mul_cancel g := OTActionGroup.ext (inv_mul_cancel g.val)

/-- Construct an element `(u, a)` of `OTActionGroup K U σ` from `u : U` and `a : 𝓞 K`. -/
@[expose] def mk (σ : ComplexEmbeddingChoice K) (u : U) (a : 𝓞 K) : OTActionGroup K U σ :=
  ⟨OTGroup.mk u a⟩

/-- Underlying value of `1 : OTActionGroup K U σ`. -/
@[simp]
theorem val_one : (1 : OTActionGroup K U σ).val = 1 :=
  rfl

/-- Underlying value of a product in `OTActionGroup K U σ`. -/
@[simp]
theorem val_mul (g₁ g₂ : OTActionGroup K U σ) : (g₁ * g₂).val = g₁.val * g₂.val :=
  rfl

/-- Underlying value of an inverse in `OTActionGroup K U σ`. -/
@[simp]
theorem val_inv (g : OTActionGroup K U σ) : g⁻¹.val = g.val⁻¹ :=
  rfl

/-- Underlying value of `OTActionGroup.mk σ u a`. -/
@[simp]
theorem val_mk (u : U) (a : 𝓞 K) : (mk σ u a).val = OTGroup.mk u a :=
  rfl

end OTActionGroup

/-- Affine action of `OTGroup K U` on `OTAmbientSpace K` induced by a choice
`σ : ComplexEmbeddingChoice K` of complex embeddings (Section 1.1, `main.tex:197-204`). -/
@[expose] noncomputable def ambientSMul {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    (σ : ComplexEmbeddingChoice K) (g : OTGroup K U) (z : OTAmbientSpace K) :
    OTAmbientSpace K :=
  (fun w ↦ realEmbedℂ w ((g.unit : (𝓞 K)ˣ) : K) * z.1 w + realEmbedℂ w (g.add : K),
   fun w ↦ complexEmbed σ w ((g.unit : (𝓞 K)ˣ) : K) * z.2 w + complexEmbed σ w (g.add : K))

/-- Coordinate evaluation of `ambientSMul`. -/
theorem ambientSMul_apply {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    (σ : ComplexEmbeddingChoice K) (g : OTGroup K U) (z : OTAmbientSpace K) :
    ambientSMul σ g z =
      (fun w ↦ realEmbedℂ w ((g.unit : (𝓞 K)ˣ) : K) * z.1 w + realEmbedℂ w (g.add : K),
       fun w ↦ complexEmbed σ w ((g.unit : (𝓞 K)ˣ) : K) * z.2 w + complexEmbed σ w (g.add : K)) :=
  rfl

/-- The identity element of `OTGroup K U` acts trivially on `OTAmbientSpace K`. -/
@[simp]
theorem ambientSMul_one {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    (σ : ComplexEmbeddingChoice K) (z : OTAmbientSpace K) :
    ambientSMul σ (1 : OTGroup K U) z = z := by
  ext w
  · simp only [ambientSMul, OTGroup.one_unit, OneMemClass.coe_one, Units.val_one,
      map_one, one_mul, OTGroup.one_add, map_zero, add_zero]
  · simp only [ambientSMul, OTGroup.one_unit, OneMemClass.coe_one, Units.val_one,
      map_one, one_mul, OTGroup.one_add, map_zero, add_zero]

/-- Compatibility of `ambientSMul` with multiplication in `OTGroup K U`. -/
theorem ambientSMul_mul {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    (σ : ComplexEmbeddingChoice K) (g₁ g₂ : OTGroup K U) (z : OTAmbientSpace K) :
    ambientSMul σ (g₁ * g₂) z = ambientSMul σ g₁ (ambientSMul σ g₂ z) := by
  ext w
  · simp only [ambientSMul, OTGroup.mul_unit, Units.val_mul,
      OTGroup.mul_add, map_mul, map_add, MulMemClass.coe_mul]
    ring
  · simp only [ambientSMul, OTGroup.mul_unit, Units.val_mul,
      OTGroup.mul_add, map_mul, map_add, MulMemClass.coe_mul]
    ring

/-- If the unit component of `g : OTGroup K U` is totally real-positive, then `ambientSMul σ g`
preserves positivity of imaginary parts at all real places. -/
theorem ambientSMul_im_pos {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    (σ : ComplexEmbeddingChoice K) (g : OTGroup K U)
    (hg : (g.unit : (𝓞 K)ˣ) ∈ NumberField.totallyPositiveIntegerUnits)
    {z : OTAmbientSpace K} (hz : ∀ w : RealPlace K, 0 < (z.1 w).im) :
    ∀ w : RealPlace K, 0 < ((ambientSMul σ g z).1 w).im := by
  intro w
  simp only [ambientSMul, realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.mul_im, zero_mul]
  have hu : 0 < realEmbed w ((g.unit : (𝓞 K)ˣ) : K) :=
    (NumberField.isTotallyPositive_iff.mp
      (NumberField.mem_totallyPositiveIntegerUnits.mp hg)) w.1 w.2
  exact mul_pos hu (hz w)

/-- An admissible unit subgroup is contained in `NumberField.totallyPositiveIntegerUnits`. -/
scoped instance instFactLeTotallyPositiveIntegerUnits
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    [hU : Fact (NumberField.IsAdmissibleSubgroup K U)] :
    Fact (U ≤ NumberField.totallyPositiveIntegerUnits) :=
  ⟨hU.out.1⟩

/-- Affine multiplicative action of `OTActionGroup K U σ` on `OTUniversalCover K`. -/
noncomputable instance instMulActionOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [hU : Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    MulAction (OTActionGroup K U σ) (OTUniversalCover K) where
  smul g z :=
    OTUniversalCover.mk (ambientSMul σ g.val z.1)
      (ambientSMul_im_pos σ g.val (hU.out g.val.unit.2) z.im_pos)
  one_smul z := OTUniversalCover.ext (ambientSMul_one σ z.1)
  mul_smul g₁ g₂ z := OTUniversalCover.ext (ambientSMul_mul σ g₁.val g₂.val z.1)

/-- Ambient coordinates of `g • z` for `g : OTActionGroup K U σ` and `z : OTUniversalCover K`. -/
@[simp]
theorem coe_smul {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K} [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (g : OTActionGroup K U σ) (z : OTUniversalCover K) :
    (g • z).1 = ambientSMul σ g.val z.1 :=
  rfl

private theorem contDiff_ambientSMul {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (σ : ComplexEmbeddingChoice K) (g : OTGroup K U) :
    ContDiff ℂ ∞ (ambientSMul σ g) := by
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_pi]
    intro w
    have hcoord : ContDiff ℂ ∞ (fun z : OTAmbientSpace K ↦ z.1 w) :=
      ((ContinuousLinearMap.proj w).comp
        (ContinuousLinearMap.fst ℂ (RealPlace K → ℂ) (ComplexPlace K → ℂ))).contDiff
    exact (contDiff_const.mul hcoord).add contDiff_const
  · rw [contDiff_pi]
    intro w
    have hcoord : ContDiff ℂ ∞ (fun z : OTAmbientSpace K ↦ z.2 w) :=
      ((ContinuousLinearMap.proj w).comp
        (ContinuousLinearMap.snd ℂ (RealPlace K → ℂ) (ComplexPlace K → ℂ))).contDiff
    exact (contDiff_const.mul hcoord).add contDiff_const

/-- Holomorphic (`C^∞` over `ℂ`) left translation action of `OTActionGroup K U σ` on
`OTUniversalCover K`. -/
instance instContMDiffConstSMulComplexOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    ContMDiffConstSMul 𝓘(ℂ, OTAmbientSpace K) ∞ (OTActionGroup K U σ) (OTUniversalCover K) where
  contMDiff_const_smul g := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (otUniversalCoverOpens K)]
    exact (contDiff_ambientSMul σ g.val).contMDiff.comp contMDiff_subtype_val

/-- Real smooth (`C^∞` over `ℝ`) left translation action of `OTActionGroup K U σ` on
`OTUniversalCover K`. -/
instance instContMDiffConstSMulRealOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    ContMDiffConstSMul 𝓘(ℝ, OTAmbientSpace K) ∞ (OTActionGroup K U σ) (OTUniversalCover K) where
  contMDiff_const_smul g := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (otUniversalCoverOpens K)]
    have hR : ContDiff ℝ ∞ (ambientSMul σ g.val) :=
      ContDiff.restrict_scalars ℝ (contDiff_ambientSMul σ g.val)
    exact hR.contMDiff.comp contMDiff_subtype_val

/-- Continuous left translation action of `OTActionGroup K U σ` on `OTUniversalCover K`. -/
instance instContinuousConstSMulOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    ContinuousConstSMul (OTActionGroup K U σ) (OTUniversalCover K) where
  continuous_const_smul g :=
    (contMDiff_const_smul (I := 𝓘(ℂ, OTAmbientSpace K)) (n := ∞) g).continuous

/-! ### Freeness and Proper Discontinuity -/

private theorem eq_one_of_smul_eq {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (hs : 0 < NumberField.InfinitePlace.nrRealPlaces K)
    (g : OTActionGroup K U σ) (z : OTUniversalCover K) (hz : g • z = z) :
    g = 1 := by
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hs
  have hcoord := congrArg (fun p : OTUniversalCover K ↦ p.1.1 w₀) hz
  simp only [coe_smul, ambientSMul] at hcoord
  have him : realEmbed w₀ ((g.val.unit : (𝓞 K)ˣ) : K) * (z.1.1 w₀).im = (z.1.1 w₀).im := by
    have h := congrArg Complex.im hcoord
    simpa only [realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      zero_mul, Complex.ofReal_re] using h
  have hunit_real : realEmbed w₀ ((g.val.unit : (𝓞 K)ˣ) : K) = 1 :=
    mul_right_cancel₀ (z.im_pos w₀).ne' (him.trans (one_mul _).symm)
  have hunit_K : ((g.val.unit : (𝓞 K)ˣ) : K) = 1 :=
    (realEmbed w₀).injective (hunit_real.trans (map_one (realEmbed w₀)).symm)
  have hunit_coe : (g.val.unit : (𝓞 K)ˣ) = 1 :=
    NumberField.Units.coe_injective (K := K) (hunit_K.trans NumberField.Units.coe_one.symm)
  have hunit : g.val.unit = 1 := Subtype.ext hunit_coe
  have hadd_ℂ : realEmbedℂ w₀ (g.val.add : K) = 0 := by
    rw [hunit_K, map_one, one_mul] at hcoord
    exact add_eq_right.mp (by simpa only [add_comm] using hcoord)
  have hadd_real : realEmbed w₀ (g.val.add : K) = 0 := by
    have h := congrArg Complex.re hadd_ℂ
    simpa only [realEmbedℂ_apply, Complex.ofReal_re, Complex.zero_re] using h
  have hadd_K : (g.val.add : K) = 0 :=
    (realEmbed w₀).injective (hadd_real.trans (map_zero (realEmbed w₀)).symm)
  have hadd : g.val.add = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K
    (hadd_K.trans (map_zero (algebraMap (𝓞 K) K)).symm)
  exact OTActionGroup.ext (OTGroup.ext hunit hadd)

/-- The action of `OTActionGroup K U σ` on `OTUniversalCover K` is free whenever `K` has at least
one real infinite place and `U ≤ NumberField.totallyPositiveIntegerUnits`. -/
instance instIsCancelSMulOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [hs : Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    IsCancelSMul (OTActionGroup K U σ) (OTUniversalCover K) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (eq_one_of_smul_eq hs.out)

private theorem norm_mixedSpace_le_of_forall {K : Type*} [Field K] [NumberField K]
    {x : NumberField.mixedEmbedding.mixedSpace K} {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ w : RealPlace K, ‖x.1 w‖ ≤ R) (h2 : ∀ w : ComplexPlace K, ‖x.2 w‖ ≤ R) :
    ‖x‖ ≤ R := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hR).mpr h1) ((pi_norm_le_iff_of_nonneg hR).mpr h2)

/-- The action of `OTActionGroup K U σ` on `OTUniversalCover K` is properly discontinuous whenever
`K` has at least one real infinite place and `U` is an admissible subgroup. -/
instance instProperlyDiscontinuousSMulOTActionGroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [hs : Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [hU : Fact (NumberField.IsAdmissibleSubgroup K U)] :
    ProperlyDiscontinuousSMul (OTActionGroup K U σ) (OTUniversalCover K) := by
  classical
  refine ⟨fun {C₁ C₂} hC₁ hC₂ ↦ ?_⟩
  let logIm : OTUniversalCover K → (RealPlace K → ℝ) := fun z w ↦ Real.log (z.1.1 w).im
  have hlogIm_cont : Continuous logIm := by
    refine continuous_pi fun w ↦ Continuous.log ?_ fun z ↦ (z.im_pos w).ne'
    exact Complex.continuous_im.comp ((continuous_apply w).comp
      (continuous_fst.comp continuous_subtype_val))
  obtain ⟨R₁, hR₁⟩ := (hC₁.image hlogIm_cont).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (hC₂.image hlogIm_cont).isBounded.subset_closedBall 0
  let U₀ : Set U := { u : U |
    NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ)) ∈
      Metric.closedBall 0 (R₂ + R₁) }
  have hU₀_fin : U₀.Finite :=
    NumberField.IsAdmissibleSubgroup.finite_preimage_closedBall hs.out hU.out (R₂ + R₁)
  obtain ⟨M₁, hM₁⟩ := (hC₁.image continuous_subtype_val).isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := (hC₂.image continuous_subtype_val).isBounded.subset_closedBall 0
  let M₁' : ℝ := max M₁ 0
  let M₂' : ℝ := max M₂ 0
  have hM₁'_nonneg : 0 ≤ M₁' := le_max_right M₁ 0
  have hM₂'_nonneg : 0 ≤ M₂' := le_max_right M₂ 0
  let M_U : ℝ := ∑ u ∈ hU₀_fin.toFinset, ‖NumberField.mixedEmbedding K ((u : (𝓞 K)ˣ) : K)‖
  have hM_U_nonneg : 0 ≤ M_U := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R_A : ℝ := M₂' + M_U * M₁'
  have hR_A_nonneg : 0 ≤ R_A := add_nonneg hM₂'_nonneg (mul_nonneg hM_U_nonneg hM₁'_nonneg)
  have hL_disc : DiscreteTopology (NumberField.mixedEmbedding.idealLattice K 1) :=
    inferInstance
  have hL_closed :
      IsClosed (NumberField.mixedEmbedding.idealLattice K 1 :
        Set (NumberField.mixedEmbedding.mixedSpace K)) :=
    (NumberField.mixedEmbedding.idealLattice K 1).toAddSubgroup.isClosed_of_discreteTopology
  have hL_fin :
      Set.Finite (Metric.closedBall (0 : NumberField.mixedEmbedding.mixedSpace K) R_A ∩
        (NumberField.mixedEmbedding.idealLattice K 1 :
          Set (NumberField.mixedEmbedding.mixedSpace K))) :=
    Metric.finite_isBounded_inter_isClosed hL_disc.isDiscrete
      Metric.isBounded_closedBall hL_closed
  let embA : 𝓞 K → NumberField.mixedEmbedding.mixedSpace K :=
    fun a ↦ NumberField.mixedEmbedding K (a : K)
  have hembA_inj : Function.Injective embA := fun a₁ a₂ h ↦
    FaithfulSMul.algebraMap_injective (𝓞 K) K (NumberField.mixedEmbedding_injective (K := K) h)
  let A₀ : Set (𝓞 K) := { a : 𝓞 K | embA a ∈ Metric.closedBall 0 R_A }
  have hA₀_fin : A₀.Finite := by
    refine (hL_fin.preimage hembA_inj.injOn).subset fun a ha ↦ ⟨ha, ?_⟩
    exact (NumberField.mixedEmbedding.mem_idealLattice K 1).mpr
      ⟨(a : K), (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨a, rfl⟩, rfl⟩
  have hsub : { γ : OTActionGroup K U σ | ((γ • ·) '' C₁ ∩ C₂).Nonempty } ⊆
      { γ : OTActionGroup K U σ | γ.val.unit ∈ U₀ ∧ γ.val.add ∈ A₀ } := by
    rintro γ ⟨z₂, ⟨z₁, hz₁, rfl⟩, hz₂⟩
    have hlog_eq :
        NumberField.Units.realLogProj K (Additive.ofMul (γ.val.unit : (𝓞 K)ˣ)) =
          logIm (γ • z₁) - logIm z₁ := by
      ext w
      rw [NumberField.Units.realLogProj_apply_of_mem_totallyPositiveIntegerUnits
        (hU.out.1 γ.val.unit.2) w]
      have him_eq :
          ((γ • z₁).1.1 w).im = realEmbed w ((γ.val.unit : (𝓞 K)ˣ) : K) * (z₁.1.1 w).im := by
        simp only [coe_smul, ambientSMul, realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im,
          add_zero, Complex.mul_im, zero_mul, Complex.ofReal_re]
      have hu_pos : 0 < realEmbed w ((γ.val.unit : (𝓞 K)ˣ) : K) :=
        (NumberField.isTotallyPositive_iff.mp
          (NumberField.mem_totallyPositiveIntegerUnits.mp (hU.out.1 γ.val.unit.2))) w.1 w.2
      simp only [Pi.sub_apply, logIm, him_eq,
        Real.log_mul hu_pos.ne' (z₁.im_pos w).ne', add_sub_cancel_right]
      rfl
    have hγu : γ.val.unit ∈ U₀ := by
      change NumberField.Units.realLogProj K (Additive.ofMul (γ.val.unit : (𝓞 K)ˣ)) ∈
        Metric.closedBall 0 (R₂ + R₁)
      rw [hlog_eq, mem_closedBall_zero_iff]
      have hn1 : ‖logIm z₁‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ ⟨z₁, hz₁, rfl⟩)
      have hn2 : ‖logIm (γ • z₁)‖ ≤ R₂ := mem_closedBall_zero_iff.mp (hR₂ ⟨γ • z₁, hz₂, rfl⟩)
      exact (norm_sub_le (logIm (γ • z₁)) (logIm z₁)).trans (add_le_add hn2 hn1)
    refine ⟨hγu, ?_⟩
    change embA γ.val.add ∈ Metric.closedBall 0 R_A
    rw [mem_closedBall_zero_iff]
    have hz₁_norm : ‖z₁.1‖ ≤ M₁' :=
      (mem_closedBall_zero_iff.mp (hM₁ ⟨z₁, hz₁, rfl⟩)).trans (le_max_left M₁ 0)
    have hz₂_norm : ‖(γ • z₁).1‖ ≤ M₂' :=
      (mem_closedBall_zero_iff.mp (hM₂ ⟨γ • z₁, hz₂, rfl⟩)).trans (le_max_left M₂ 0)
    have hu_norm : ‖NumberField.mixedEmbedding K ((γ.val.unit : (𝓞 K)ˣ) : K)‖ ≤ M_U := by
      refine Finset.single_le_sum (f := fun u : U ↦
          ‖NumberField.mixedEmbedding K ((u : (𝓞 K)ˣ) : K)‖) (fun _ _ ↦ norm_nonneg _) ?_
      exact hU₀_fin.mem_toFinset.mpr hγu
    refine norm_mixedSpace_le_of_forall hR_A_nonneg (fun w ↦ ?_) (fun w ↦ ?_)
    · have h1 :
          (realEmbed w (γ.val.add : K) : ℂ) =
            (γ • z₁).1.1 w - realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.1 w := by
        simp only [coe_smul, ambientSMul, realEmbedℂ_apply, add_sub_cancel_left]
      have hnorm_a : ‖(embA γ.val.add).1 w‖ = ‖(realEmbed w (γ.val.add : K) : ℂ)‖ := by
        change ‖(NumberField.mixedEmbedding K (γ.val.add : K)).1 w‖ = _
        rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal, Complex.norm_real]
        rfl
      have hnorm_u :
          ‖realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K)‖ ≤
            ‖NumberField.mixedEmbedding K ((γ.val.unit : (𝓞 K)ˣ) : K)‖ := by
        have h1' :
            ‖realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K)‖ =
              ‖(NumberField.mixedEmbedding K ((γ.val.unit : (𝓞 K)ˣ) : K)).1 w‖ := by
          rw [realEmbedℂ_apply, Complex.norm_real,
            NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]
          rfl
        rw [h1']
        exact (norm_le_pi_norm _ w).trans (norm_fst_le _)
      have hnorm_z₁ : ‖z₁.1.1 w‖ ≤ M₁' :=
        ((norm_le_pi_norm z₁.1.1 w).trans (norm_fst_le z₁.1)).trans hz₁_norm
      have hnorm_z₂ : ‖(γ • z₁).1.1 w‖ ≤ M₂' :=
        ((norm_le_pi_norm (γ • z₁).1.1 w).trans (norm_fst_le (γ • z₁).1)).trans hz₂_norm
      rw [hnorm_a, h1]
      calc ‖(γ • z₁).1.1 w - realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.1 w‖
          ≤ ‖(γ • z₁).1.1 w‖ + ‖realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.1 w‖ :=
            norm_sub_le _ _
        _ = ‖(γ • z₁).1.1 w‖ + ‖realEmbedℂ w ((γ.val.unit : (𝓞 K)ˣ) : K)‖ * ‖z₁.1.1 w‖ := by
            rw [norm_mul]
        _ ≤ M₂' + M_U * M₁' :=
            add_le_add hnorm_z₂ (mul_le_mul (hnorm_u.trans hu_norm) hnorm_z₁
              (norm_nonneg _) hM_U_nonneg)
    · have h2 :
          complexEmbed σ w (γ.val.add : K) =
            (γ • z₁).1.2 w - complexEmbed σ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.2 w := by
        simp only [coe_smul, ambientSMul, add_sub_cancel_left]
      have hnorm_c : ∀ x : K,
          ‖complexEmbed σ w x‖ = ‖(NumberField.mixedEmbedding K x).2 w‖ := fun x ↦ by
        rw [complexEmbed_apply, σ.norm_embed_eq w x,
          NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex,
          NumberField.InfinitePlace.norm_embedding_eq]
      have hnorm_a : ‖(embA γ.val.add).2 w‖ = ‖complexEmbed σ w (γ.val.add : K)‖ :=
        (hnorm_c (γ.val.add : K)).symm
      have hnorm_u :
          ‖complexEmbed σ w ((γ.val.unit : (𝓞 K)ˣ) : K)‖ ≤
            ‖NumberField.mixedEmbedding K ((γ.val.unit : (𝓞 K)ˣ) : K)‖ := by
        rw [hnorm_c ((γ.val.unit : (𝓞 K)ˣ) : K)]
        exact (norm_le_pi_norm _ w).trans (norm_snd_le _)
      have hnorm_z₁ : ‖z₁.1.2 w‖ ≤ M₁' :=
        ((norm_le_pi_norm z₁.1.2 w).trans (norm_snd_le z₁.1)).trans hz₁_norm
      have hnorm_z₂ : ‖(γ • z₁).1.2 w‖ ≤ M₂' :=
        ((norm_le_pi_norm (γ • z₁).1.2 w).trans (norm_snd_le (γ • z₁).1)).trans hz₂_norm
      rw [hnorm_a, h2]
      calc ‖(γ • z₁).1.2 w - complexEmbed σ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.2 w‖
          ≤ ‖(γ • z₁).1.2 w‖ + ‖complexEmbed σ w ((γ.val.unit : (𝓞 K)ˣ) : K) * z₁.1.2 w‖ :=
            norm_sub_le _ _
        _ = ‖(γ • z₁).1.2 w‖ + ‖complexEmbed σ w ((γ.val.unit : (𝓞 K)ˣ) : K)‖ * ‖z₁.1.2 w‖ := by
            rw [norm_mul]
        _ ≤ M₂' + M_U * M₁' :=
            add_le_add hnorm_z₂ (mul_le_mul (hnorm_u.trans hu_norm) hnorm_z₁
              (norm_nonneg _) hM_U_nonneg)
  have hprod_fin :
      ({ γ : OTActionGroup K U σ | γ.val.unit ∈ U₀ ∧ γ.val.add ∈ A₀ }).Finite := by
    have hinj : Function.Injective (fun γ : OTActionGroup K U σ ↦ (γ.val.unit, γ.val.add)) :=
      fun γ₁ γ₂ h ↦
        OTActionGroup.ext (OTGroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    exact (hU₀_fin.prod hA₀_fin).preimage hinj.injOn
  exact hprod_fin.subset hsub

/-! ### Oeljeklaus--Toma Quotient Manifold -/

/-- `OTUniversalCover K` is locally compact as an open subset of `OTAmbientSpace K`. -/
scoped instance instLocallyCompactSpaceOTUniversalCover
    {K : Type*} [Field K] [NumberField K] :
    LocallyCompactSpace (OTUniversalCover K) :=
  (otUniversalCoverOpens K).isOpen.locallyCompactSpace

/-- The Oeljeklaus--Toma manifold `(ℍ^s × ℂ^t) / (U ⋉ 𝓞 K)` associated to a number field `K`,
an admissible unit subgroup `U ≤ (𝓞 K)ˣ`, and a choice `σ : ComplexEmbeddingChoice K` of one
complex embedding from each complex-conjugate pair (Definition 1.4, `main.tex:208`). -/
abbrev OeljeklausTomaManifold (K : Type*) [Field K] [NumberField K]
    (U : Subgroup (𝓞 K)ˣ) (σ : ComplexEmbeddingChoice K)
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] : Type _ :=
  MulAction.orbitRel.Quotient (OTActionGroup K U σ) (OTUniversalCover K)

/-- Canonical quotient projection `OTUniversalCover K → OeljeklausTomaManifold K U σ`. -/
@[expose] noncomputable def quotientProj {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (z : OTUniversalCover K) : OeljeklausTomaManifold K U σ :=
  Quotient.mk (MulAction.orbitRel (OTActionGroup K U σ) (OTUniversalCover K)) z

/-- Definitional unfolding of `quotientProj` as `Quotient.mk`. -/
theorem quotientProj_def {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    (quotientProj (K := K) (U := U) (σ := σ)) =
      Quotient.mk (MulAction.orbitRel (OTActionGroup K U σ) (OTUniversalCover K)) :=
  rfl

/-- Surjectivity of `quotientProj`. -/
theorem quotientProj_surjective {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    Function.Surjective (quotientProj (K := K) (U := U) (σ := σ)) :=
  Quotient.mk_surjective

/-- Equivariance of `quotientProj` under the `OTActionGroup K U σ` action. -/
@[simp]
theorem quotientProj_smul {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (g : OTActionGroup K U σ) (z : OTUniversalCover K) :
    quotientProj (U := U) (σ := σ) (g • z) = quotientProj (U := U) (σ := σ) z :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

/-- Characterization of equality in `OeljeklausTomaManifold K U σ`. -/
theorem quotientProj_eq_iff {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (z₁ z₂ : OTUniversalCover K) :
    quotientProj (U := U) (σ := σ) z₁ = quotientProj (U := U) (σ := σ) z₂ ↔
      ∃ g : OTActionGroup K U σ, g • z₁ = z₂ := by
  change Quotient.mk (MulAction.orbitRel (OTActionGroup K U σ) (OTUniversalCover K)) z₁ =
      Quotient.mk (MulAction.orbitRel (OTActionGroup K U σ) (OTUniversalCover K)) z₂ ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

private theorem unit_realEmbed_ne_two {K : Type*} [Field K] [NumberField K]
    (w : RealPlace K) (u : (𝓞 K)ˣ) :
    realEmbed w (u : K) ≠ 2 := by
  intro h
  have hu2 : (u : K) = algebraMap ℚ K 2 :=
    (realEmbed w).injective (by rw [h, map_ofNat, map_ofNat])
  have hnorm : |(2 : ℚ) ^ Module.finrank ℚ K| = 1 := by
    have h1 := NumberField.Units.norm K u
    rwa [hu2, Algebra.norm_algebraMap] at h1
  have hlt : (1 : ℚ) < |(2 : ℚ) ^ Module.finrank ℚ K| := by
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
  exact hlt.ne' hnorm

/-- `OeljeklausTomaManifold K U σ` is nontrivial whenever `K` has at least one real place and `U`
consists of totally real-positive units. -/
instance instNontrivialOeljeklausTomaManifold
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K}
    [hs : Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)] :
    Nontrivial (OeljeklausTomaManifold K U σ) := by
  let z₁ : OTUniversalCover K := OTUniversalCover.basePoint
  let z₂ : OTUniversalCover K :=
    OTUniversalCover.mk (fun _ ↦ 2 * Complex.I, fun _ ↦ 0) fun _ ↦ by
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
        Complex.I_re, mul_zero, add_zero, zero_lt_two]
  refine ⟨⟨quotientProj (K := K) (U := U) (σ := σ) z₁,
    quotientProj (K := K) (U := U) (σ := σ) z₂, fun h ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := (quotientProj_eq_iff (U := U) (σ := σ) z₁ z₂).mp h
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hs.out
  have him := congrArg (fun p : OTUniversalCover K ↦ (p.1.1 w₀).im) hg
  simp only [coe_smul, ambientSMul, z₁, z₂, OTUniversalCover.basePoint, OTUniversalCover.coe_mk,
    realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, zero_mul,
    Complex.I_im, mul_one, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re] at him
  exact unit_realEmbed_ne_two w₀ (g.val.unit : (𝓞 K)ˣ) him

/-- Holomorphicity of the quotient projection `OTUniversalCover K → OeljeklausTomaManifold K U σ`.
-/
theorem contMDiff_quotientProj {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    ContMDiff 𝓘(ℂ, OTAmbientSpace K) 𝓘(ℂ, OTAmbientSpace K) ∞
      (quotientProj (K := K) (U := U) (σ := σ)) :=
  (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, OTAmbientSpace K)) (n := ∞)
    (G := OTActionGroup K U σ) (M := OTUniversalCover K)).contMDiff

/-- The quotient projection `OTUniversalCover K → OeljeklausTomaManifold K U σ` is a complex local
diffeomorphism. -/
theorem isLocalDiffeomorph_quotientProj {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    IsLocalDiffeomorph 𝓘(ℂ, OTAmbientSpace K) 𝓘(ℂ, OTAmbientSpace K) ∞
      (quotientProj (K := K) (U := U) (σ := σ)) :=
  TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, OTAmbientSpace K)) (n := ∞)
    (G := OTActionGroup K U σ) (M := OTUniversalCover K)

/-- The quotient projection `OTUniversalCover K → OeljeklausTomaManifold K U σ` is a real smooth
local diffeomorphism. -/
theorem isLocalDiffeomorph_real_quotientProj {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (0 < NumberField.InfinitePlace.nrRealPlaces K)]
    [Fact (NumberField.IsAdmissibleSubgroup K U)] :
    IsLocalDiffeomorph 𝓘(ℝ, OTAmbientSpace K) 𝓘(ℝ, OTAmbientSpace K) ∞
      (quotientProj (K := K) (U := U) (σ := σ)) :=
  TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, OTAmbientSpace K)) (n := ∞)
    (G := OTActionGroup K U σ) (M := OTUniversalCover K)

/-! ### Compactness and Existence -/

/-- Every Oeljeklaus--Toma manifold associated to an admissible unit subgroup is compact for any
choice `σ : ComplexEmbeddingChoice K` (Section 1.1, `main.tex:210`). -/
theorem compactSpace_oeljeklausTomaManifold {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} {σ : ComplexEmbeddingChoice K}
    [Fact (U ≤ NumberField.totallyPositiveIntegerUnits)]
    (hU : NumberField.IsAdmissibleSubgroup K U) :
    CompactSpace (OeljeklausTomaManifold K U σ) := by
  classical
  obtain ⟨R₁, hR₁⟩ := NumberField.IsAdmissibleSubgroup.exists_add_mem_closedBall hU
  let R₁' : ℝ := max R₁ 0
  have hR₁_le : R₁ ≤ R₁' := le_max_left R₁ 0
  let b := NumberField.mixedEmbedding.fractionalIdealLatticeBasis K 1
  let R₂ : ℝ := ∑ i, ‖b i‖
  let realBox : Set ℂ :=
    { ζ : ℂ | ζ.re ∈ Set.Icc (-R₂) R₂ ∧ ζ.im ∈ Set.Icc (Real.exp (-R₁')) (Real.exp R₁') }
  have hrealBox_eq :
      realBox =
        Complex.equivRealProdCLM.toHomeomorph ⁻¹'
          (Set.Icc (-R₂) R₂ ×ˢ Set.Icc (Real.exp (-R₁')) (Real.exp R₁')) := by
    ext ζ
    simp only [realBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
  have hrealBox_cpt : IsCompact realBox := by
    rw [hrealBox_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  let B : Set (OTAmbientSpace K) :=
    (Set.univ.pi fun _ : RealPlace K ↦ realBox) ×ˢ
      (Set.univ.pi fun _ : ComplexPlace K ↦ Metric.closedBall (0 : ℂ) R₂)
  have hB_cpt : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ hrealBox_cpt).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R₂)
  have hB_sub : B ⊆ (otUniversalCoverOpens K : Set (OTAmbientSpace K)) := by
    rintro z ⟨hz₁, _⟩ w
    have hw := hz₁ w (Set.mem_univ w)
    exact (Real.exp_pos (-R₁')).trans_le hw.2.1
  let Kbox : Set (OTUniversalCover K) := Subtype.val ⁻¹' B
  have hKbox_cpt : IsCompact Kbox := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' hB_cpt ?_
    simpa only [Subtype.range_val] using hB_sub
  refine TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact hKbox_cpt fun z ↦ ?_
  let conjAt (w : ComplexPlace K) (ζ : ℂ) : ℂ :=
    if σ.embed w = w.1.embedding then ζ else star ζ
  have hconj_norm : ∀ (w : ComplexPlace K) (ζ : ℂ), ‖conjAt w ζ‖ = ‖ζ‖ := fun w ζ ↦ by
    dsimp [conjAt]
    split_ifs <;> simp
  have hconj_add : ∀ (w : ComplexPlace K) (ζ₁ ζ₂ : ℂ),
      conjAt w (ζ₁ + ζ₂) = conjAt w ζ₁ + conjAt w ζ₂ := fun w ζ₁ ζ₂ ↦ by
    dsimp [conjAt]
    split_ifs <;> simp
  have hconj_mul : ∀ (w : ComplexPlace K) (ζ₁ ζ₂ : ℂ),
      conjAt w (ζ₁ * ζ₂) = conjAt w ζ₁ * conjAt w ζ₂ := fun w ζ₁ ζ₂ ↦ by
    dsimp [conjAt]
    split_ifs <;> simp
  have hconj_embed : ∀ (w : ComplexPlace K) (x : K),
      conjAt w (σ.embed w x) = w.1.embedding x := fun w x ↦ by
    dsimp [conjAt]
    split_ifs with hw
    · rw [hw]
    · have hc := (σ.embed_eq_or_conjugate w).resolve_left hw
      rw [hc]
      simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  let y : RealPlace K → ℝ := fun w ↦ Real.log (z.1.1 w).im
  obtain ⟨u, hu⟩ := hR₁ y
  let v : NumberField.mixedEmbedding.mixedSpace K :=
    (fun w ↦ realEmbed w ((u : (𝓞 K)ˣ) : K) * (z.1.1 w).re,
     fun w ↦ w.1.embedding ((u : (𝓞 K)ˣ) : K) * conjAt w (z.1.2 w))
  have hfloor_mem :
      -(ZSpan.floor b v : NumberField.mixedEmbedding.mixedSpace K) ∈
        NumberField.mixedEmbedding.idealLattice K 1 :=
    Submodule.neg_mem _
      ((NumberField.mixedEmbedding.span_idealLatticeBasis K 1).le
        (Submodule.coe_mem (ZSpan.floor b v)))
  obtain ⟨yK, hyK_mem, hyK_eq⟩ := (NumberField.mixedEmbedding.mem_idealLattice K 1).mp hfloor_mem
  obtain ⟨a, ha_eq⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hyK_mem
  have ha_mixed :
      NumberField.mixedEmbedding K (a : K) =
        -(ZSpan.floor b v : NumberField.mixedEmbedding.mixedSpace K) := by
    change NumberField.mixedEmbedding K (algebraMap (𝓞 K) K a) = _
    rw [ha_eq]
    exact hyK_eq
  have hfract_norm : ‖v + NumberField.mixedEmbedding K (a : K)‖ ≤ R₂ := by
    have hsum : v + NumberField.mixedEmbedding K (a : K) = ZSpan.fract b v := by
      rw [ha_mixed, ZSpan.fract_apply, sub_eq_add_neg]
    rw [hsum]
    exact ZSpan.norm_fract_le b v
  refine ⟨OTActionGroup.mk σ u a, ?_⟩
  change (OTActionGroup.mk σ u a • z).1 ∈ B
  refine ⟨fun w _ ↦ ⟨?_, ?_⟩, fun w _ ↦ ?_⟩
  · have hre :
        ((OTActionGroup.mk σ u a • z).1.1 w).re =
          (v + NumberField.mixedEmbedding K (a : K)).1 w := by
      simp only [coe_smul, ambientSMul, OTActionGroup.val_mk, OTGroup.mk_unit, OTGroup.mk_add,
        realEmbedℂ_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, v]
      rfl
    have habs : |((OTActionGroup.mk σ u a • z).1.1 w).re| ≤ R₂ := by
      rw [hre]
      change ‖(v + NumberField.mixedEmbedding K (a : K)).1 w‖ ≤ R₂
      exact ((norm_le_pi_norm _ w).trans (norm_fst_le _)).trans hfract_norm
    exact abs_le.mp habs
  · have him :
        ((OTActionGroup.mk σ u a • z).1.1 w).im =
          realEmbed w ((u : (𝓞 K)ˣ) : K) * (z.1.1 w).im := by
      simp only [coe_smul, ambientSMul, OTActionGroup.val_mk, OTGroup.mk_unit, OTGroup.mk_add,
        realEmbedℂ_apply, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, zero_mul,
        Complex.ofReal_re]
    have hu_pos : 0 < realEmbed w ((u : (𝓞 K)ˣ) : K) :=
      (NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp (hU.1 u.2))) w.1 w.2
    have hprod_pos : 0 < realEmbed w ((u : (𝓞 K)ˣ) : K) * (z.1.1 w).im :=
      mul_pos hu_pos (z.im_pos w)
    have hlog_eq :
        Real.log (realEmbed w ((u : (𝓞 K)ˣ) : K) * (z.1.1 w).im) =
          (y + NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ))) w := by
      rw [Pi.add_apply, NumberField.Units.realLogProj_apply_of_mem_totallyPositiveIntegerUnits
        (hU.1 u.2) w, Real.log_mul hu_pos.ne' (z.im_pos w).ne', add_comm]
      rfl
    have habs :
        |Real.log (realEmbed w ((u : (𝓞 K)ˣ) : K) * (z.1.1 w).im)| ≤ R₁' := by
      rw [hlog_eq]
      change ‖(y + NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ))) w‖ ≤ R₁'
      exact ((norm_le_pi_norm _ w).trans (mem_closedBall_zero_iff.mp hu)).trans hR₁_le
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    rw [him]
    exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log hprod_pos),
      (Real.exp_log hprod_pos).symm.trans_le (Real.exp_le_exp.mpr hhi)⟩
  · have h2 :
        conjAt w ((OTActionGroup.mk σ u a • z).1.2 w) =
          (v + NumberField.mixedEmbedding K (a : K)).2 w := by
      simp only [coe_smul, ambientSMul, OTActionGroup.val_mk, OTGroup.mk_unit, OTGroup.mk_add,
        complexEmbed_apply]
      rw [hconj_add, hconj_mul, hconj_embed, hconj_embed]
      rfl
    rw [mem_closedBall_zero_iff, ← hconj_norm w _, h2]
    exact ((norm_le_pi_norm _ w).trans (norm_snd_le _)).trans hfract_norm

/-- `OeljeklausTomaManifold K U σ` is compact whenever `U` is admissible. -/
instance instCompactSpaceOeljeklausTomaManifold
    {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}
    {σ : ComplexEmbeddingChoice K} [hU : Fact (NumberField.IsAdmissibleSubgroup K U)] :
    CompactSpace (OeljeklausTomaManifold K U σ) :=
  compactSpace_oeljeklausTomaManifold hU.out

/-- For every pair of positive integers `(s, t)`, there exist a number field `K` of signature
`(s, t)` and an admissible unit subgroup `U ≤ (𝓞 K)ˣ` such that for every choice
`σ : ComplexEmbeddingChoice K` of one embedding per complex place, `OeljeklausTomaManifold K U σ`
is a compact, connected, Hausdorff complex manifold (Section 1.1, `main.tex:171, 192, 208-210`). -/
theorem exists_oeljeklausTomaManifold_of_signature (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (U : Subgroup (𝓞 K)ˣ)
      (_ : Fact (0 < NumberField.InfinitePlace.nrRealPlaces K))
      (_ : Fact (NumberField.IsAdmissibleSubgroup K U)),
      NumberField.InfinitePlace.nrRealPlaces K = s ∧
        NumberField.InfinitePlace.nrComplexPlaces K = t ∧
        NumberField.IsAdmissibleSubgroup K U ∧
        ∀ σ : ComplexEmbeddingChoice K,
          IsManifold 𝓘(ℂ, OTAmbientSpace K) ∞ (OeljeklausTomaManifold K U σ) ∧
            CompactSpace (OeljeklausTomaManifold K U σ) ∧
            ConnectedSpace (OeljeklausTomaManifold K U σ) ∧
            T2Space (OeljeklausTomaManifold K U σ) ∧
            Nonempty (OeljeklausTomaManifold K U σ) ∧
            Nontrivial (OeljeklausTomaManifold K U σ) := by
  obtain ⟨K, _, _, hreal, hcomplex⟩ := NumberField.exists_numberField_with_signature s t hs ht
  have hsK : 0 < NumberField.InfinitePlace.nrRealPlaces K := hreal ▸ hs
  have htK : 0 < NumberField.InfinitePlace.nrComplexPlaces K := hcomplex ▸ ht
  obtain ⟨U, hU⟩ := NumberField.exists_isAdmissibleSubgroup K hsK htK
  have hFact_s : Fact (0 < NumberField.InfinitePlace.nrRealPlaces K) := ⟨hsK⟩
  have hFact_U : Fact (NumberField.IsAdmissibleSubgroup K U) := ⟨hU⟩
  exact ⟨K, inferInstance, inferInstance, U, hFact_s, hFact_U,
    hreal, hcomplex, hU, fun σ ↦
      ⟨inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance⟩⟩

end Papers.arxiv_1111_3828
