module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Torsion, Metric Derivatives, and Naturality of Complex Connections (`arXiv:1104.5337v1` §3)

Formalizes the torsion and metric-derivative theory of the eight-parameter complex connection
family `∇'` from Section 3 of Marta Teofilova, *"Complex connections on conformal Kähler manifolds
with Norden metric"* (`arXiv:1104.5337v1`):

- Explicit torsion formula `(3.3)` (`complexConnection_torsion_eq`), lowered torsion tensor
  `torsionLower`, and the three cyclic identities `(3.4)` (`torsionLower_cyclic`).
- Torsion-freeness of the symmetric subfamily `∇''` (eq. `(3.5)`,
  `symmConnection_torsion_eq_zero`), the Yano connection (`yanoConnection_torsion_eq_zero`,
  `isAlmostComplexConnection_yanoConnection`), and repaired Theorem 3.2 characterizations in
  dimension `2n ≥ 4` (`complexConnection_torsion_eq_zero_iff`) and dimension `2`
  (`complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one`) assuming `θ ≠ 0`.
- Covariant derivatives `(3.6)` of `g` and `g̃` (`derivBilinearTensor_complexConnection_metric`,
  `derivBilinearTensor_complexConnection_associatedMetric_eq`).
- Naturality of `∇'''` (eq. `(3.7)`, `isNaturalConnection_naturalConnection`), the `B`-connection,
  and `∇⁰` (eq. `(3.8)`, `canonConnection0_torsion_eq`), plus repaired Theorem 3.3
  characterizations in dimension `2n ≥ 4` and dimension `2` assuming `θ ≠ 0`.

## Main declarations

- `Papers.arxiv_1104_5337.complexConnection_torsion_eq_deformation_sub`,
  `complexConnection_torsion_eq`, `torsionLower`, `torsionLower_cyclic`.
- `Papers.arxiv_1104_5337.symmConnection_torsion_eq_zero`, `yanoConnection_torsion_eq_zero`,
  `isAlmostComplexConnection_yanoConnection`, `complexConnection_torsion_eq_zero_iff`,
  `symmCoeff_of_complexConnection_torsion_eq_zero`,
  `complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one`.
- `Papers.arxiv_1104_5337.derivBilinearTensor_complexConnection_metric_eq`,
  `derivBilinearTensor_complexConnection_metric`,
  `derivBilinearTensor_complexConnection_associatedMetric_eq`,
  `derivBilinearTensor_complexConnection_associatedMetric_eq_metric`.
- `Papers.arxiv_1104_5337.isNaturalConnection_naturalConnection`,
  `isNaturalConnection_complexConnection_iff`,
  `naturalCoeff_of_isNaturalConnection_complexConnection`,
  `isNaturalConnection_complexConnection_iff_of_halfDim_eq_one`,
  `isNaturalConnection_canonicalBConnection`, `isNaturalConnection_canonConnection0`,
  `canonConnection0_torsion_eq`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

section Connections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Torsion Tensor `(3.3)` and Cyclic Identities `(3.4)` -/

/-- The torsion of `complexConnection S c` equals `Q(u, v) - Q(v, u)` since the Levi-Civita
connection `S.cov` is torsion-free. -/
theorem complexConnection_torsion_eq_deformation_sub (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v : TangentSpace I x) :
    (complexConnection S c).torsion x u v =
      deformationTensor S c x u v - deformationTensor S c x v u := by
  have htor := congrArg (fun T ↦ T x u v) S.isLeviCivitaConnection.torsion
  change S.cov.torsion x u v = 0 at htor
  rw [CovariantDerivative.torsion_apply_eq_extend] at htor ⊢
  simp only [complexConnection_apply, extend_apply_self] at htor ⊢
  rw [show S.cov (extend E v) x u + deformationTensor S c x u v -
      (S.cov (extend E u) x v + deformationTensor S c x v u) -
      mlieBracket I (extend E u) (extend E v) x =
      (S.cov (extend E v) x u - S.cov (extend E u) x v -
        mlieBracket I (extend E u) (extend E v) x) +
      (deformationTensor S c x u v - deformationTensor S c x v u) by abel,
    htor, zero_add]

/-- **Formula `(3.3)` (`main.tex:320-328`)**: explicit torsion tensor of `complexConnection S c`
for `n = S.halfDim ≥ 1`. -/
theorem complexConnection_torsion_eq (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (hn : 1 ≤ S.halfDim) (x : M) (u v : TangentSpace I x) :
    (complexConnection S c).torsion x u v =
      (1 / (S.halfDim : ℝ)) •
        ((c.lam1 - c.lam5) • (S.leeFormTheta x u • v - S.leeFormTheta x v • u) +
          (c.lam2 - c.lam6) • (S.leeFormTheta x u • S.J x v - S.leeFormTheta x v • S.J x u) +
          (c.lam3 - c.lam6 - 1 / 2) •
            (S.leeFormTheta x (S.J x u) • v - S.leeFormTheta x (S.J x v) • u) +
          (c.lam4 + c.lam5) •
            (S.leeFormTheta x (S.J x u) • S.J x v - S.leeFormTheta x (S.J x v) • S.J x u)) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hhalf : (1 / (2 * (S.halfDim : ℝ))) = (1 / (S.halfDim : ℝ)) * (1 / 2) := by
    field_simp [hn0]
  rw [complexConnection_torsion_eq_deformation_sub, deformationTensor_apply,
    deformationTensor_apply, hhalf, S.metric.apply_comm x v u, S.metric_J_comm x v u]
  module

/-- The lowered `(0, 3)`-torsion tensor `T'(x, y, z) = g(T'(x, y), z)` of `complexConnection S c`.
-/
def torsionLower (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  ((complexConnection S c).torsion x).toLinearMap₁₂.compr₂ (S.metric x).toBilinForm

theorem torsionLower_def (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff) (x : M) :
    torsionLower S c x =
      ((complexConnection S c).torsion x).toLinearMap₁₂.compr₂ (S.metric x).toBilinForm := by
  rfl

@[simp, grind =] theorem torsionLower_apply (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u v w : TangentSpace I x) :
    torsionLower S c x u v w = S.metric x ((complexConnection S c).torsion x u v) w := by
  rfl

/-- First cyclic identity in `(3.4)`: `𝔖_{u,v,w} T'(u, v, w) = 0`. -/
theorem torsionLower_cyclic_self (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w : TangentSpace I x) :
    torsionLower S c x u v w + torsionLower S c x v w u + torsionLower S c x w u v = 0 := by
  simp only [torsionLower_apply, complexConnection_torsion_eq_deformation_sub,
    deformationTensor_apply, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    smul_eq_mul, S.metric_J_apply, S.metric.apply_comm x v u, S.metric.apply_comm x w u,
    S.metric.apply_comm x w v, S.metric_J_comm x v u, S.metric_J_comm x w u,
    S.metric_J_comm x w v]
  ring

/-- Second cyclic identity in `(3.4)`: `𝔖_{u,v,w} T'(J u, J v, w) = 0`. -/
theorem torsionLower_cyclic_J_left (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w : TangentSpace I x) :
    torsionLower S c x (S.J x u) (S.J x v) w + torsionLower S c x (S.J x v) (S.J x w) u +
      torsionLower S c x (S.J x w) (S.J x u) v = 0 := by
  simp only [torsionLower_apply, complexConnection_torsion_eq_deformation_sub,
    deformationTensor_apply, map_sub, map_add, map_smul, map_neg, sub_apply, add_apply,
    smul_apply, neg_apply, smul_eq_mul, S.J_apply_J]
  simp only [S.metric_J_J, S.metric_J_apply]
  simp only [S.metric.apply_comm x v u, S.metric.apply_comm x w u, S.metric.apply_comm x w v,
    S.metric_J_comm x v u, S.metric_J_comm x w u, S.metric_J_comm x w v]
  ring

/-- Third cyclic identity in `(3.4)`: `𝔖_{u,v,w} T'(u, v, J w) = 0`. -/
theorem torsionLower_cyclic_J_right (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w : TangentSpace I x) :
    torsionLower S c x u v (S.J x w) + torsionLower S c x v w (S.J x u) +
      torsionLower S c x w u (S.J x v) = 0 := by
  simp only [torsionLower_apply, complexConnection_torsion_eq_deformation_sub,
    deformationTensor_apply, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    smul_eq_mul]
  simp only [S.metric_J_J, S.metric.apply_comm x v u, S.metric.apply_comm x w u,
    S.metric.apply_comm x w v, S.metric_J_comm x v u, S.metric_J_comm x w u,
    S.metric_J_comm x w v]
  ring

/-- **Cyclic identities `(3.4)` (`main.tex:330-334`)**: all three cyclic sums of `torsionLower`
vanish identically. -/
theorem torsionLower_cyclic (S : AlmostComplexNordenStructure I M) (c : ComplexCoeff)
    (x : M) (u v w : TangentSpace I x) :
    (torsionLower S c x u v w + torsionLower S c x v w u + torsionLower S c x w u v = 0) ∧
      (torsionLower S c x (S.J x u) (S.J x v) w + torsionLower S c x (S.J x v) (S.J x w) u +
        torsionLower S c x (S.J x w) (S.J x u) v = 0) ∧
      (torsionLower S c x u v (S.J x w) + torsionLower S c x v w (S.J x u) +
        torsionLower S c x w u (S.J x v) = 0) :=
  ⟨torsionLower_cyclic_self S c x u v w, torsionLower_cyclic_J_left S c x u v w,
    torsionLower_cyclic_J_right S c x u v w⟩

/-! ### 2. Symmetric Complex Connections and Repaired Theorem 3.2 -/

/-- Every connection in the four-parameter family `symmConnection` is torsion-free. -/
theorem symmConnection_torsion_eq_zero (S : AlmostComplexNordenStructure I M)
    (hn : 1 ≤ S.halfDim) (mu1 mu2 mu3 mu4 : ℝ) :
    (symmConnection S mu1 mu2 mu3 mu4).torsion = 0 := by
  ext x u v
  rw [symmConnection_def, complexConnection_torsion_eq S _ hn]
  have h1 : (symmCoeff mu1 mu2 mu3 mu4).lam1 - (symmCoeff mu1 mu2 mu3 mu4).lam5 = 0 := by
    simp
  have h2 : (symmCoeff mu1 mu2 mu3 mu4).lam2 - (symmCoeff mu1 mu2 mu3 mu4).lam6 = 0 := by
    simp
  have h3 : (symmCoeff mu1 mu2 mu3 mu4).lam3 - (symmCoeff mu1 mu2 mu3 mu4).lam6 - 1 / 2 = 0 := by
    simp
  have h4 : (symmCoeff mu1 mu2 mu3 mu4).lam4 + (symmCoeff mu1 mu2 mu3 mu4).lam5 = 0 := by
    simp
  rw [h1, h2, h3, h4]
  simp

/-- The Yano connection is torsion-free for `S.halfDim ≥ 1`. -/
theorem yanoConnection_torsion_eq_zero (S : AlmostComplexNordenStructure I M)
    (hn : 1 ≤ S.halfDim) : (yanoConnection S).torsion = 0 := by
  rw [yanoConnection_def, yanoCoeff_def, ← symmConnection_def]
  exact symmConnection_torsion_eq_zero S hn 0 (-1 / 4) 0 (1 / 4)

/-- On a `𝒲₁`-manifold with `S.halfDim ≥ 1`, the Yano connection is almost complex. -/
theorem isAlmostComplexConnection_yanoConnection (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) :
    IsAlmostComplexConnection S.toAlmostComplex (yanoConnection S) := by
  rw [yanoConnection_def]
  exact isAlmostComplexConnection_complexConnection S hW1 hn yanoCoeff

private theorem exists_leeFormTheta_eq_one_zero (S : AlmostComplexNordenStructure I M) {x : M}
    (hx : S.leeFormTheta x ≠ 0) :
    ∃ e₁ : TangentSpace I x, S.leeFormTheta x e₁ = 1 ∧ S.leeFormTheta x (S.J x e₁) = 0 := by
  have hex : ∃ w : TangentSpace I x, S.leeFormTheta x w ≠ 0 := by
    by_contra! hw
    exact hx (LinearMap.ext hw)
  obtain ⟨w, hw⟩ := hex
  let d : ℝ := (S.leeFormTheta x w) ^ 2 + (S.leeFormTheta x (S.J x w)) ^ 2
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw) (sq_nonneg _)
  refine ⟨(S.leeFormTheta x w / d) • w + (S.leeFormTheta x (S.J x w) / d) • S.J x w, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    have hd0 : d ≠ 0 := hd.ne'
    dsimp only [d]
    field_simp [hd0]
  · simp only [map_add, map_smul, S.J_apply_J, map_neg, smul_eq_mul]
    ring

private def leePairMap (S : AlmostComplexNordenStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] ℝ × ℝ where
  toFun u := (S.leeFormTheta x u, S.leeFormTheta x (S.J x u))
  map_add' u v := by simp
  map_smul' r u := by simp [smul_eq_mul]

private theorem leePairMap_apply (S : AlmostComplexNordenStructure I M) (x : M)
    (u : TangentSpace I x) :
    leePairMap S x u = (S.leeFormTheta x u, S.leeFormTheta x (S.J x u)) := rfl

private theorem two_le_finrank_ker_leePairMap (S : AlmostComplexNordenStructure I M)
    (hn : 2 ≤ S.halfDim) (x : M) :
    2 ≤ Module.finrank ℝ (LinearMap.ker (leePairMap S x)) := by
  have : Nonempty M := ⟨x⟩
  have hrn := (leePairMap S x).finrank_range_add_finrank_ker
  have hle : Module.finrank ℝ (LinearMap.range (leePairMap S x)) ≤ Module.finrank ℝ (ℝ × ℝ) :=
    Submodule.finrank_le _
  have hprod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim := S.two_mul_halfDim.symm
  omega

/-- **Repaired Theorem 3.2 (`main.tex:338-343`)**: in dimension `2n ≥ 4` with non-vanishing
Lee form `θ`, `complexConnection S c` is torsion-free iff
`λ₁ = -λ₄ = λ₅` and `λ₂ = λ₆ = λ₃ - 1/2`. -/
theorem complexConnection_torsion_eq_zero_iff (S : AlmostComplexNordenStructure I M)
    (hn : 2 ≤ S.halfDim) (hθ : ∃ x : M, S.leeFormTheta x ≠ 0) (c : ComplexCoeff) :
    (complexConnection S c).torsion = 0 ↔
      c.lam1 = -c.lam4 ∧ c.lam4 = -c.lam5 ∧ c.lam2 = c.lam6 ∧ c.lam2 = c.lam3 - 1 / 2 := by
  constructor
  · intro htor
    obtain ⟨x, hxθ⟩ := hθ
    obtain ⟨e₁, he₁, he₁J⟩ := exists_leeFormTheta_eq_one_zero S hxθ
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (leePairMap S x)) := by
      have h2 := two_le_finrank_ker_leePairMap S hn x
      omega
    have : Nontrivial (LinearMap.ker (leePairMap S x)) :=
      Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨v, hvmem⟩, hvne⟩ := exists_ne (0 : LinearMap.ker (leePairMap S x))
    have hv0 : v ≠ 0 := fun h ↦ hvne (Subtype.ext h)
    have hvpair : leePairMap S x v = 0 := hvmem
    simp only [leePairMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hvpair
    obtain ⟨hvθ, hvJθ⟩ := hvpair
    have hn1 : 1 ≤ S.halfDim := by omega
    have hn0 : (1 / (S.halfDim : ℝ)) ≠ 0 := by positivity
    have heval1 := congrArg (fun T ↦ T x e₁ v) htor
    have heval2 := congrArg (fun T ↦ T x (S.J x e₁) v) htor
    change (complexConnection S c).torsion x e₁ v = 0 at heval1
    change (complexConnection S c).torsion x (S.J x e₁) v = 0 at heval2
    rw [complexConnection_torsion_eq S c hn1] at heval1 heval2
    simp only [smul_eq_zero, hn0, false_or] at heval1 heval2
    rw [he₁, he₁J, hvθ, hvJθ] at heval1
    rw [he₁J, S.J_apply_J, map_neg, he₁, hvθ, hvJθ] at heval2
    simp only [one_smul, zero_smul, sub_zero, neg_smul] at heval1 heval2
    have hJv : S.J x v = (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap v := by simp
    have hli := LinearIndependent.pair_iff.mp
      ((S.toAlmostComplex.almostComplexStructureAt x).linearIndependent_pair hv0)
    have h12 : (c.lam1 - c.lam5) • v +
        (c.lam2 - c.lam6) • (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap v = 0 := by
      rw [← hJv, ← heval1]
      module
    have h34 : (-(c.lam3 - c.lam6 - 1 / 2)) • v +
        (-(c.lam4 + c.lam5)) • (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap v =
          0 := by
      rw [← hJv, ← heval2]
      module
    obtain ⟨hlam15, hlam26⟩ := hli _ _ h12
    obtain ⟨hlam36, hlam45⟩ := hli _ _ h34
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h14, h45, h26, h23⟩
    have hn1 : 1 ≤ S.halfDim := by omega
    ext x u v
    rw [complexConnection_torsion_eq S c hn1]
    have h1 : c.lam1 - c.lam5 = 0 := by linarith
    have h2 : c.lam2 - c.lam6 = 0 := by linarith
    have h3 : c.lam3 - c.lam6 - 1 / 2 = 0 := by linarith
    have h4 : c.lam4 + c.lam5 = 0 := by linarith
    rw [h1, h2, h3, h4]
    simp

/-- Every torsion-free `complexConnection S c` in dimension `2n ≥ 4` with `θ ≠ 0` belongs to the
four-parameter symmetric family `symmCoeff`. -/
theorem symmCoeff_of_complexConnection_torsion_eq_zero (S : AlmostComplexNordenStructure I M)
    (hn : 2 ≤ S.halfDim) (hθ : ∃ x : M, S.leeFormTheta x ≠ 0) {c : ComplexCoeff}
    (ht : (complexConnection S c).torsion = 0) :
    ∃ mu1 mu2 mu3 mu4, c = symmCoeff mu1 mu2 mu3 mu4 := by
  obtain ⟨h14, h45, h26, h23⟩ := (complexConnection_torsion_eq_zero_iff S hn hθ c).mp ht
  refine ⟨c.lam5, c.lam2, c.lam7, c.lam8, ?_⟩
  ext <;> simp <;> linarith

/-- **Sharp 2D Symmetry Theorem**: in real dimension `2` (`S.halfDim = 1`) with `θ ≠ 0`,
`complexConnection S c` is torsion-free iff `λ₁ = -λ₄` and `λ₂ = λ₃ - 1/2`. -/
theorem complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one
    (S : AlmostComplexNordenStructure I M) (hn : S.halfDim = 1)
    (hθ : ∃ x : M, S.leeFormTheta x ≠ 0) (c : ComplexCoeff) :
    (complexConnection S c).torsion = 0 ↔ c.lam1 = -c.lam4 ∧ c.lam2 = c.lam3 - 1 / 2 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  have hJ (x : M) (e : TangentSpace I x) :
      (complexConnection S c).torsion x e (S.J x e) =
        (c.lam1 + c.lam4) • (S.leeFormTheta x e • S.J x e - S.leeFormTheta x (S.J x e) • e) +
          (c.lam3 - c.lam2 - 1 / 2) •
            (S.leeFormTheta x e • e + S.leeFormTheta x (S.J x e) • S.J x e) := by
    rw [complexConnection_torsion_eq S c hn1, hn]
    simp only [Nat.cast_one, div_one, one_smul, S.J_apply_J, map_neg]
    module
  constructor
  · intro htor
    obtain ⟨x, hxθ⟩ := hθ
    obtain ⟨e, he, heJ⟩ := exists_leeFormTheta_eq_one_zero S hxθ
    have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
    have heval := congrArg (fun T ↦ T x e (S.J x e)) htor
    change (complexConnection S c).torsion x e (S.J x e) = 0 at heval
    rw [hJ, he, heJ] at heval
    simp only [one_smul, zero_smul, sub_zero, add_zero] at heval
    have hJe : S.J x e = (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap e := by
      simp
    have hli := LinearIndependent.pair_iff.mp
      ((S.toAlmostComplex.almostComplexStructureAt x).linearIndependent_pair he0)
    have hsum : (c.lam3 - c.lam2 - 1 / 2) • e +
        (c.lam1 + c.lam4) • (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap e = 0 := by
      rw [← hJe, ← heval]
      module
    obtain ⟨h23, h14⟩ := hli _ _ hsum
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h14, h23⟩
    ext x u v
    have : Nonempty M := ⟨x⟩
    have hdim : Module.finrank ℝ (TangentSpace I x) = 2 := by
      change Module.finrank ℝ E = 2
      rw [← S.two_mul_halfDim, hn]
    have hbil : ((complexConnection S c).torsion x).toLinearMap₁₂ = 0 := by
      refine (S.toAlmostComplex.almostComplexStructureAt x).bilin_eq_zero_of_finrank_eq_two
        hdim (fun w ↦ (complexConnection S c).torsion_self w) fun w ↦ ?_
      have hJw : (S.toAlmostComplex.almostComplexStructureAt x).toLinearMap w = S.J x w := by
        simp
      change (complexConnection S c).torsion x w
        ((S.toAlmostComplex.almostComplexStructureAt x).toLinearMap w) = 0
      rw [hJw, hJ]
      have h1 : c.lam1 + c.lam4 = 0 := by linarith
      have h2 : c.lam3 - c.lam2 - 1 / 2 = 0 := by linarith
      rw [h1, h2]
      simp
    exact congrArg (fun (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x) ↦
      B u v) hbil

/-! ### 3. Covariant Derivatives of `g` and `g̃`, Eq. `(3.6)` (`main.tex:373-387`) -/

/-- Expression for `(∇'_u g)(y, z)` in terms of the deformation tensor `Q`:
`(∇'_u g)(y, z) = -g(Q(u, y), z) - g(y, Q(u, z))`. -/
theorem derivBilinearTensor_complexConnection_metric_eq (S : AlmostComplexNordenStructure I M)
    (c : ComplexCoeff) (x : M) (u y z : TangentSpace I x) :
    (complexConnection S c).derivBilinearTensor S.metric x y z u =
      -S.metric x (deformationTensor S c x u y) z -
        S.metric x y (deformationTensor S c x u z) := by
  let Y := extend E y
  let Z := extend E z
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E y
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E z
  have hy : Y x = y := extend_apply_self ..
  have hz : Z x = z := extend_apply_self ..
  rw [CovariantDerivative.derivBilinearTensor_apply_eq_extend _
    (fun _ _ hσ hτ ↦ S.metric.mdifferentiableAt_apply hσ hτ),
    S.isLeviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ u]
  dsimp only [Y, Z]
  simp only [complexConnection_apply, extend_apply_self, map_add, add_apply]
  ring

/-- **Formula `(3.6)` (`main.tex:378-383`)**: explicit covariant derivative `(∇'_u g)(y, z)`
for `n = S.halfDim ≥ 1`. -/
theorem derivBilinearTensor_complexConnection_metric (S : AlmostComplexNordenStructure I M)
    (hn : 1 ≤ S.halfDim) (c : ComplexCoeff) (x : M) (u y z : TangentSpace I x) :
    (complexConnection S c).derivBilinearTensor S.metric x y z u =
      -(1 / (S.halfDim : ℝ)) *
        (2 * (c.lam1 * S.leeFormTheta x u * S.metric x y z +
            c.lam2 * S.leeFormTheta x u * S.metric x y (S.J x z) +
            c.lam3 * S.leeFormTheta x (S.J x u) * S.metric x y z +
            c.lam4 * S.leeFormTheta x (S.J x u) * S.metric x y (S.J x z)) +
          (c.lam5 + c.lam7) *
            (S.leeFormTheta x y * S.metric x u z + S.leeFormTheta x z * S.metric x u y -
              S.leeFormTheta x (S.J x y) * S.metric x u (S.J x z) -
              S.leeFormTheta x (S.J x z) * S.metric x u (S.J x y)) +
          (c.lam6 + c.lam8) *
            (S.leeFormTheta x y * S.metric x u (S.J x z) +
              S.leeFormTheta x z * S.metric x u (S.J x y) +
              S.leeFormTheta x (S.J x y) * S.metric x u z +
              S.leeFormTheta x (S.J x z) * S.metric x u y)) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hhalf : (1 / (2 * (S.halfDim : ℝ))) = (1 / (S.halfDim : ℝ)) * (1 / 2) := by
    field_simp [hn0]
  rw [derivBilinearTensor_complexConnection_metric_eq]
  simp only [deformationTensor_apply, hhalf, map_add, map_sub, map_smul, add_apply, sub_apply,
    smul_apply, smul_eq_mul, S.metric_J_apply, S.metric_J_comm x y (S.leeVector x)]
  simp only [S.metric_leeVector_apply, S.metric_apply_leeVector,
    S.metric.apply_comm x y u, S.metric.apply_comm x y z, S.metric_J_comm x y u]
  ring

/-- **Formula `(3.6)` for `g̃` (`main.tex:384-385`)**: on a `𝒲₁`-manifold with `S.halfDim ≥ 1`,
`(∇'_u g̃)(y, z) = -Q(u, y, J z) - Q(u, J z, y)`. -/
theorem derivBilinearTensor_complexConnection_associatedMetric_eq
    (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim)
    (c : ComplexCoeff) (x : M) (u y z : TangentSpace I x) :
    (complexConnection S c).derivBilinearTensor S.associatedMetric x y z u =
      -S.metric x (deformationTensor S c x u y) (S.J x z) -
        S.metric x (deformationTensor S c x u (S.J x z)) y := by
  let Y := extend E y
  let Z := extend E z
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E y
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E z
  have hJZ : MDiffAt (T% fun p ↦ S.J p (Z p)) x := S.mdifferentiableAt_J_apply hZ
  have hy : Y x = y := extend_apply_self ..
  have hz : Z x = z := extend_apply_self ..
  have hpair : (fun p ↦ S.associatedMetric p (Y p) (Z p)) =
      fun p ↦ S.metric p (Y p) (S.J p (Z p)) :=
    funext fun p ↦ S.associatedMetric_apply p (Y p) (Z p)
  have hm := S.isLeviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hJZ u
  have hAC := (isAlmostComplexConnection_iff_apply S.toAlmostComplex (complexConnection S c)).mp
    (isAlmostComplexConnection_complexConnection S hW1 hn c) hZ u
  simp only [← S.J_apply, complexConnection_apply, hz] at hAC
  rw [CovariantDerivative.derivBilinearTensor_apply_eq_extend _
    (fun _ _ hσ hτ ↦ S.associatedMetric.mdifferentiableAt_apply hσ hτ)]
  dsimp only [Y, Z] at hm hAC ⊢
  rw [hpair, hm, S.associatedMetric_apply, S.associatedMetric_apply,
    complexConnection_apply, complexConnection_apply,
    show S.cov (fun p ↦ S.J p (extend E z p)) x u =
      S.J x (S.cov (extend E z) x u + deformationTensor S c x u z) -
        deformationTensor S c x u (S.J x z) from eq_sub_of_add_eq hAC]
  simp only [extend_apply_self, map_add, map_sub, add_apply,
    S.metric.apply_comm x y (deformationTensor S c x u (S.J x z))]
  ring

/-- Relation between `(∇'_u g̃)` and `(∇'_u g)` on a `𝒲₁`-manifold with `S.halfDim ≥ 1`:
`(∇'_u g̃)(y, z) = (∇'_u g)(y, J z)`. -/
theorem derivBilinearTensor_complexConnection_associatedMetric_eq_metric
    (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim)
    (c : ComplexCoeff) (x : M) (u y z : TangentSpace I x) :
    (complexConnection S c).derivBilinearTensor S.associatedMetric x y z u =
      (complexConnection S c).derivBilinearTensor S.metric x y (S.J x z) u := by
  rw [derivBilinearTensor_complexConnection_associatedMetric_eq S hW1 hn,
    derivBilinearTensor_complexConnection_metric_eq,
    S.metric.apply_comm x y (deformationTensor S c x u (S.J x z))]

/-! ### 4. Theorem 3.3 (`main.tex:390-395`) and Subfamilies `∇'''`, `B`, `∇⁰` -/

/-- Every connection in the two-parameter family `naturalConnection S s t` (`∇'''`) is natural
on a `𝒲₁`-manifold with `S.halfDim ≥ 1`. -/
theorem isNaturalConnection_naturalConnection (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) (s t : ℝ) :
    IsNaturalConnection S (naturalConnection S s t) := by
  rw [isNaturalConnection_iff, naturalConnection_def]
  refine ⟨isAlmostComplexConnection_complexConnection S hW1 hn (naturalCoeff s t), ?_⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
  intro x
  ext y z u
  rw [derivBilinearTensor_complexConnection_metric S hn]
  simp [naturalCoeff_lam1, naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4,
    naturalCoeff_lam5, naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8]

private def perpMetricMap (S : AlmostComplexNordenStructure I M) (x : M)
    (e₁ : TangentSpace I x) : LinearMap.ker (leePairMap S x) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (S.metric x v.1 e₁, S.metric x v.1 (S.J x e₁))
  map_add' v w := by simp
  map_smul' r v := by simp [smul_eq_mul]

private theorem perpMetricMap_apply (S : AlmostComplexNordenStructure I M) (x : M)
    (e₁ : TangentSpace I x) (v : LinearMap.ker (leePairMap S x)) :
    perpMetricMap S x e₁ v = (S.metric x v.1 e₁, S.metric x v.1 (S.J x e₁)) := rfl

private theorem complexConnection_metric_compat_eq_zero (S : AlmostComplexNordenStructure I M)
    (hn : 1 ≤ S.halfDim) (c : ComplexCoeff)
    (hcompat : S.metric.IsMetricCompatible (complexConnection S c)) (x : M)
    (u y z : TangentSpace I x) :
    2 * (c.lam1 * S.leeFormTheta x u * S.metric x y z +
        c.lam2 * S.leeFormTheta x u * S.metric x y (S.J x z) +
        c.lam3 * S.leeFormTheta x (S.J x u) * S.metric x y z +
        c.lam4 * S.leeFormTheta x (S.J x u) * S.metric x y (S.J x z)) +
      (c.lam5 + c.lam7) *
        (S.leeFormTheta x y * S.metric x u z + S.leeFormTheta x z * S.metric x u y -
          S.leeFormTheta x (S.J x y) * S.metric x u (S.J x z) -
          S.leeFormTheta x (S.J x z) * S.metric x u (S.J x y)) +
      (c.lam6 + c.lam8) *
        (S.leeFormTheta x y * S.metric x u (S.J x z) +
          S.leeFormTheta x z * S.metric x u (S.J x y) +
          S.leeFormTheta x (S.J x y) * S.metric x u z +
          S.leeFormTheta x (S.J x z) * S.metric x u y) = 0 := by
  have hderiv := ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp
    hcompat x
  have hev := congrArg (fun T ↦ T y z u) hderiv
  change (complexConnection S c).derivBilinearTensor S.metric x y z u = 0 at hev
  rw [derivBilinearTensor_complexConnection_metric S hn] at hev
  have hn0 : -(1 / (S.halfDim : ℝ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp hev).resolve_left hn0

private theorem natural_lam57_lam68_of_metric_compat (S : AlmostComplexNordenStructure I M)
    (hn : 2 ≤ S.halfDim) (c : ComplexCoeff)
    (hcompat : S.metric.IsMetricCompatible (complexConnection S c))
    {x : M} (hxθ : S.leeFormTheta x ≠ 0) :
    c.lam5 + c.lam7 = 0 ∧ c.lam6 + c.lam8 = 0 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  obtain ⟨e₁, he₁, he₁J⟩ := exists_leeFormTheta_eq_one_zero S hxθ
  by_cases hker : ∃ v ∈ LinearMap.ker (leePairMap S x), ∃ z ∈ LinearMap.ker (leePairMap S x),
      S.metric x v z ≠ 0
  · obtain ⟨v, hv, z, hz, hvz⟩ := hker
    simp only [LinearMap.mem_ker, leePairMap_apply, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero] at hv hz
    have hv1 : S.leeFormTheta x v = 0 := hv.1
    have hv2 : S.leeFormTheta x (S.J x v) = 0 := hv.2
    have hz1 : S.leeFormTheta x z = 0 := hz.1
    have hz2 : S.leeFormTheta x (S.J x z) = 0 := hz.2
    have he1 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x v e₁ z
    have he2 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x v (S.J x e₁) z
    simp only [hv1, hv2, hz1, hz2, S.J_apply_J, map_neg, he₁, he₁J] at he1 he2
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, sub_zero, neg_mul] at he1 he2
    have hpos : 0 < (S.metric x v z) ^ 2 + (S.metric x v (S.J x z)) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvz) (sq_nonneg _)
    have hsq1 : ((S.metric x v z) ^ 2 + (S.metric x v (S.J x z)) ^ 2) * (c.lam5 + c.lam7) = 0 := by
      linear_combination S.metric x v z * he1 + S.metric x v (S.J x z) * he2
    have hsq2 : ((S.metric x v z) ^ 2 + (S.metric x v (S.J x z)) ^ 2) * (c.lam6 + c.lam8) = 0 := by
      linear_combination S.metric x v (S.J x z) * he1 - S.metric x v z * he2
    exact ⟨(mul_eq_zero.mp hsq1).resolve_left hpos.ne',
      (mul_eq_zero.mp hsq2).resolve_left hpos.ne'⟩
  · push Not at hker
    have hker_bot : LinearMap.ker (perpMetricMap S x e₁) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      simp only [LinearMap.mem_ker, perpMetricMap_apply, Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero] at hv
      have hv1 : S.metric x v.1 e₁ = 0 := hv.1
      have hv2 : S.metric x v.1 (S.J x e₁) = 0 := hv.2
      apply Subtype.ext
      refine (S.metric.nondegenerate x).1 v.1 fun w ↦ ?_
      let w₀ := w - S.leeFormTheta x w • e₁ + S.leeFormTheta x (S.J x w) • S.J x e₁
      have hw₀ : w₀ ∈ LinearMap.ker (leePairMap S x) := by
        simp only [LinearMap.mem_ker, leePairMap_apply, Prod.ext_iff, Prod.fst_zero,
          Prod.snd_zero]
        dsimp only [w₀]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, S.J_apply_J, map_neg, he₁, he₁J]
        constructor <;> ring
      have hw_eq : w = w₀ + S.leeFormTheta x w • e₁ - S.leeFormTheta x (S.J x w) • S.J x e₁ := by
        dsimp only [w₀]; abel
      rw [hw_eq, map_sub, map_add, map_smul, map_smul]
      change S.metric x v.1 w₀ + S.leeFormTheta x w * S.metric x v.1 e₁ -
        S.leeFormTheta x (S.J x w) * S.metric x v.1 (S.J x e₁) = 0
      rw [hker v.1 v.2 w₀ hw₀, hv1, hv2]
      ring
    have hinj : Function.Injective (perpMetricMap S x e₁) := LinearMap.ker_eq_bot.mp hker_bot
    have hfin_range :
        Module.finrank ℝ (LinearMap.range (perpMetricMap S x e₁)) =
          Module.finrank ℝ (LinearMap.ker (leePairMap S x)) :=
      LinearMap.finrank_range_of_inj hinj
    have hfin_le :
        Module.finrank ℝ (LinearMap.range (perpMetricMap S x e₁)) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      Submodule.finrank_le _
    have hfin_prod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (leePairMap S x)) :=
      two_le_finrank_ker_leePairMap S hn x
    have htop : LinearMap.range (perpMetricMap S x e₁) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    have hmem : (1, 0) ∈ LinearMap.range (perpMetricMap S x e₁) := htop ▸ Submodule.mem_top
    obtain ⟨⟨v, hv⟩, hveq⟩ := hmem
    simp only [perpMetricMap_apply, Prod.ext_iff] at hveq
    simp only [LinearMap.mem_ker, leePairMap_apply, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero] at hv
    have hv1 : S.leeFormTheta x v = 0 := hv.1
    have hv2 : S.leeFormTheta x (S.J x v) = 0 := hv.2
    have hve1 : S.metric x v e₁ = 1 := hveq.1
    have hve2 : S.metric x v (S.J x e₁) = 0 := hveq.2
    have he1 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x v e₁ e₁
    have he2 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x v e₁ (S.J x e₁)
    rw [hv1, hv2, he₁, he₁J, hve1, hve2] at he1
    rw [hv1, hv2, he₁, he₁J, S.J_apply_J, hve1, hve2] at he2
    simp only [map_neg, hve1, he₁] at he2
    exact ⟨by linarith, by linarith⟩

/-- **Repaired Theorem 3.3 (`main.tex:390-395`)**: in dimension `2n ≥ 4` on a
`𝒲₁`-manifold with non-vanishing Lee form `θ`, `complexConnection S c` is natural iff
`λ₁ = λ₂ = λ₃ = λ₄ = 0`, `λ₇ = -λ₅`, and `λ₈ = -λ₆`. -/
theorem isNaturalConnection_complexConnection_iff (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 2 ≤ S.halfDim) (hθ : ∃ x : M, S.leeFormTheta x ≠ 0)
    (c : ComplexCoeff) :
    IsNaturalConnection S (complexConnection S c) ↔
      c.lam1 = 0 ∧ c.lam2 = 0 ∧ c.lam3 = 0 ∧ c.lam4 = 0 ∧
        c.lam7 = -c.lam5 ∧ c.lam8 = -c.lam6 := by
  constructor
  · intro hnat
    have hcompat : S.metric.IsMetricCompatible (complexConnection S c) :=
      ((isNaturalConnection_iff _ _).mp hnat).2
    obtain ⟨x, hxθ⟩ := hθ
    obtain ⟨h57, h68⟩ := natural_lam57_lam68_of_metric_compat S hn c hcompat hxθ
    obtain ⟨e₁, he₁, he₁J⟩ := exists_leeFormTheta_eq_one_zero S hxθ
    have he1ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁
    have : Nontrivial (TangentSpace I x) := ⟨⟨e₁, 0, he1ne⟩⟩
    have hn1 : 1 ≤ S.halfDim := by omega
    have hbil1 : c.lam1 • (S.metric x).toBilinForm +
        c.lam2 • associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
          (S.metric x).toBilinForm = 0 := by
      ext y z
      have hev := complexConnection_metric_compat_eq_zero S hn1 c hcompat x e₁ y z
      rw [he₁, he₁J, h57, h68] at hev
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply, associatedNordenMetric_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
        LinearMap.zero_apply]
      linarith
    have hbil2 : (-c.lam3) • (S.metric x).toBilinForm +
        (-c.lam4) • associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
          (S.metric x).toBilinForm = 0 := by
      ext y z
      have hev := complexConnection_metric_compat_eq_zero S hn1 c hcompat x (S.J x e₁) y z
      rw [he₁J, S.J_apply_J, map_neg, he₁, h57, h68] at hev
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply, associatedNordenMetric_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
        LinearMap.zero_apply]
      linarith
    obtain ⟨h1, h2⟩ := (S.isNordenMetric x).eq_zero_of_linear_comb hbil1
    obtain ⟨h3, h4⟩ := (S.isNordenMetric x).eq_zero_of_linear_comb hbil2
    exact ⟨h1, h2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h75, h86⟩
    have hc : c = naturalCoeff c.lam8 c.lam7 := by
      ext <;> simp <;> linarith
    rw [hc, ← naturalConnection_def]
    exact isNaturalConnection_naturalConnection S hW1 (by omega) c.lam8 c.lam7

/-- Every natural `complexConnection S c` on a `𝒲₁`-manifold with `S.halfDim ≥ 2` and `θ ≠ 0`
belongs to the two-parameter natural family `naturalCoeff`. -/
theorem naturalCoeff_of_isNaturalConnection_complexConnection
    (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1) (hn : 2 ≤ S.halfDim)
    (hθ : ∃ x : M, S.leeFormTheta x ≠ 0) {c : ComplexCoeff}
    (hnat : IsNaturalConnection S (complexConnection S c)) :
    ∃ s t, c = naturalCoeff s t := by
  obtain ⟨h1, h2, h3, h4, h75, h86⟩ :=
    (isNaturalConnection_complexConnection_iff S hW1 hn hθ c).mp hnat
  refine ⟨c.lam8, c.lam7, ?_⟩
  ext <;> simp <;> linarith

/-- **Sharp 2D Naturality Theorem**: in real dimension `2` (`S.halfDim = 1`) on a `𝒲₁`-manifold
with `θ ≠ 0`, `complexConnection S c` is natural iff `λ₁ = -λ₅ - λ₇`, `λ₄ = λ₅ + λ₇`,
`λ₂ = -λ₆ - λ₈`, and `λ₃ = -λ₆ - λ₈`. -/
theorem isNaturalConnection_complexConnection_iff_of_halfDim_eq_one
    (S : AlmostComplexNordenStructure I M) (hW1 : S.IsW1) (hn : S.halfDim = 1)
    (hθ : ∃ x : M, S.leeFormTheta x ≠ 0) (c : ComplexCoeff) :
    IsNaturalConnection S (complexConnection S c) ↔
      c.lam1 = -c.lam5 - c.lam7 ∧ c.lam4 = c.lam5 + c.lam7 ∧
        c.lam2 = -c.lam6 - c.lam8 ∧ c.lam3 = -c.lam6 - c.lam8 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  constructor
  · intro hnat
    have hcompat : S.metric.IsMetricCompatible (complexConnection S c) :=
      ((isNaturalConnection_iff _ _).mp hnat).2
    obtain ⟨x, hxθ⟩ := hθ
    obtain ⟨e, he, heJ⟩ := exists_leeFormTheta_eq_one_zero S hxθ
    have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
    have : Nonempty M := ⟨x⟩
    have hdim : Module.finrank ℝ (TangentSpace I x) = 2 := by
      change Module.finrank ℝ E = 2
      rw [← S.two_mul_halfDim, hn]
    have hspan := (S.toAlmostComplex.almostComplexStructureAt x).span_pair_eq_top_of_finrank_eq_two
      hdim he0
    have hgpq : (S.metric x e e) ^ 2 + (S.metric x e (S.J x e)) ^ 2 ≠ 0 := by
      intro hzero
      have hp : S.metric x e e = 0 := by nlinarith [sq_nonneg (S.metric x e (S.J x e))]
      have hq : S.metric x e (S.J x e) = 0 := by nlinarith [sq_nonneg (S.metric x e e)]
      apply he0
      refine (S.metric.nondegenerate x).1 e fun w ↦ ?_
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := w))
      simp only [ContinuousLinearMap.toBilinForm_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
        map_add, map_smul, smul_eq_mul, hp, hq]
      ring
    have he1 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x e e e
    have he2 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x e e (S.J x e)
    have he3 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x (S.J x e) e e
    have he4 := complexConnection_metric_compat_eq_zero S hn1 c hcompat x (S.J x e) e (S.J x e)
    simp only [S.J_apply_J, map_neg, he, heJ, S.metric_J_J, S.metric_J_apply] at he1 he2 he3 he4
    have hc1 : ((S.metric x e e) ^ 2 + (S.metric x e (S.J x e)) ^ 2) *
        (c.lam1 + c.lam5 + c.lam7) = 0 := by
      linear_combination (1 / 2 : ℝ) * S.metric x e e * he1 +
        (1 / 2 : ℝ) * S.metric x e (S.J x e) * he2
    have hc2 : ((S.metric x e e) ^ 2 + (S.metric x e (S.J x e)) ^ 2) *
        (c.lam2 + c.lam6 + c.lam8) = 0 := by
      linear_combination (1 / 2 : ℝ) * S.metric x e (S.J x e) * he1 -
        (1 / 2 : ℝ) * S.metric x e e * he2
    have hc3 : ((S.metric x e e) ^ 2 + (S.metric x e (S.J x e)) ^ 2) *
        (c.lam3 + c.lam6 + c.lam8) = 0 := by
      linear_combination -(1 / 2 : ℝ) * S.metric x e e * he3 -
        (1 / 2 : ℝ) * S.metric x e (S.J x e) * he4
    have hc4 : ((S.metric x e e) ^ 2 + (S.metric x e (S.J x e)) ^ 2) *
        (c.lam4 - c.lam5 - c.lam7) = 0 := by
      linear_combination -(1 / 2 : ℝ) * S.metric x e (S.J x e) * he3 +
        (1 / 2 : ℝ) * S.metric x e e * he4
    have hlam1 := (mul_eq_zero.mp hc1).resolve_left hgpq
    have hlam2 := (mul_eq_zero.mp hc2).resolve_left hgpq
    have hlam3 := (mul_eq_zero.mp hc3).resolve_left hgpq
    have hlam4 := (mul_eq_zero.mp hc4).resolve_left hgpq
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h4, h2, h3⟩
    rw [isNaturalConnection_iff]
    refine ⟨isAlmostComplexConnection_complexConnection S hW1 hn1 c, ?_⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero]
    intro p
    ext y z u
    rw [derivBilinearTensor_complexConnection_metric S hn1]
    by_cases hp : S.leeFormTheta p = 0
    · simp [hp]
    · obtain ⟨e, he, heJ⟩ := exists_leeFormTheta_eq_one_zero S hp
      have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
      have : Nonempty M := ⟨p⟩
      have hdim : Module.finrank ℝ (TangentSpace I p) = 2 := by
        change Module.finrank ℝ E = 2
        rw [← S.two_mul_halfDim, hn]
      have hspan :=
        (S.toAlmostComplex.almostComplexStructureAt p).span_pair_eq_top_of_finrank_eq_two
          hdim he0
      obtain ⟨u₁, u₂, hu⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := u))
      obtain ⟨y₁, y₂, hy⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := y))
      obtain ⟨z₁, z₂, hz⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top (x := z))
      rw [← hu, ← hy, ← hz]
      simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← S.J_apply,
        map_add, map_smul, smul_eq_mul, S.J_apply_J, map_neg, he, heJ,
        add_apply, smul_apply, S.metric_J_J, S.metric.apply_comm p (S.J p e) e,
        h1, h2, h3, h4, zero_apply]
      ring

/-- The canonical connection (`B`-connection) is natural on a `𝒲₁`-manifold with
`S.halfDim ≥ 1`. -/
theorem isNaturalConnection_canonicalBConnection (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) :
    IsNaturalConnection S (canonicalBConnection S) := by
  rw [canonicalBConnection_def, canonicalBCoeff_def, ← naturalConnection_def]
  exact isNaturalConnection_naturalConnection S hW1 hn (1 / 4) 0

/-- The canonical semi-symmetric metric connection `∇⁰` is natural on a `𝒲₁`-manifold with
`S.halfDim ≥ 1`. -/
theorem isNaturalConnection_canonConnection0 (S : AlmostComplexNordenStructure I M)
    (hW1 : S.IsW1) (hn : 1 ≤ S.halfDim) :
    IsNaturalConnection S (canonConnection0 S) := by
  rw [canonConnection0_def, canon0Coeff_def, ← naturalConnection_def]
  exact isNaturalConnection_naturalConnection S hW1 hn 0 0

/-- Explicit torsion tensor of the canonical semi-symmetric metric connection `∇⁰`:
`T⁰(u, v) = (1 / (2n)) (θ(J v) u - θ(J u) v)`. -/
theorem canonConnection0_torsion_eq (S : AlmostComplexNordenStructure I M) (x : M)
    (u v : TangentSpace I x) :
    (canonConnection0 S).torsion x u v =
      (1 / (2 * (S.halfDim : ℝ))) •
        (S.leeFormTheta x (S.J x v) • u - S.leeFormTheta x (S.J x u) • v) := by
  rw [canonConnection0_def, complexConnection_torsion_eq_deformation_sub, deformationTensor_apply,
    deformationTensor_apply, canon0Coeff_def]
  simp only [naturalCoeff_lam1, naturalCoeff_lam2, naturalCoeff_lam3, naturalCoeff_lam4,
    naturalCoeff_lam5, naturalCoeff_lam6, naturalCoeff_lam7, naturalCoeff_lam8,
    zero_smul, add_zero, S.metric.apply_comm x v u]
  module

end Connections
end Papers.arxiv_1104_5337
