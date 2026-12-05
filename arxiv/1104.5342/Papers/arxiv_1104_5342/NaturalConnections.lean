module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Linear Connections on
   Normal Almost Contact Manifolds with Norden Metric", arXiv:1104.5342,
   https://arxiv.org/abs/1104.5342. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5342.Connections

import all Papers.arxiv_1104_5342.Connections
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Almost Contact Connections, Natural Connections, and the Canonical Connection

Formalization of the second part of Section 2 of Marta Teofilova's paper (`arXiv:1104.5342v1`):
- almost contact connections (Eq. (2.5)) and natural connections (Eq. (2.6)),
- the symmetric sum `Q(x, y, z) + Q(x, z, y)` for the `10`-parameter family (Eq. (2.7)),
- Proposition 2.1,
- Theorem 2.2, the canonical connection (Eq. (2.8)), and the `Ñ = 0` /
  `𝓕₃ ⊕ 𝓕₇` characterization of natural `10`-parameter connections.

## Main declarations

In `Papers.«arxiv-1104.5342»`:
- `IsAlmostContactConnection`, `isAlmostContactConnection_connectionOfDeformation_iff`.
- `IsNaturalConnection`, `IsNaturalConnection.isAlmostContactConnection`,
  `isMetricCompatible_connectionOfDeformation_iff`,
  `isNaturalConnection_connectionOfDeformation_iff`.
- `tenParamDeformation_add_symm`, `tenParamDeformation_apply_ξ_sub`,
  `tenParamDeformation_apply_ξ_left_add`.
- `isAlmostContactConnection_tenParamConnection_of`,
  `isAlmostContactConnection_tenParamConnection_iff_of_leeFormOmega_ne_zero`,
  `isNaturalConnection_tenParamConnection_of`,
  `isNaturalConnection_tenParamConnection_iff_of_nondegenerate`.
- `fourParamNaturalDeformation`, `contMDiff_fourParamNaturalDeformation`,
  `fourParamNaturalConnection`, `fourParamNaturalDeformation_eq_tenParamDeformation`,
  `isNaturalConnection_fourParamNaturalConnection`.
- `canonicalDeformation`, `canonicalConnection`, `canonicalConnection_apply_eq`,
  `canonicalConnection_apply`, `isNaturalConnection_canonicalConnection`,
  `fourParamNaturalConnection_eq_canonicalConnection_of_isNormal`.
- `isNaturalConnection_tenParamConnection_of_isAssociatedNijenhuisZero`,
  `isNaturalConnection_tenParamConnection_of_f3_f7`.

## Source correspondence

- `main.tex` (`arXiv:1104.5342v1`): Section 2, Eqs. (2.5)–(2.7),
  Proposition 2.1, Theorem 2.2, Eq. (2.8), and the remark on `𝓕₃ ⊕ 𝓕₇`-manifolds
  (`main.tex:309–408`).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5342

open TauCeti TauCeti.Manifold

section AlmostContactAndNatural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A linear connection `∇'` is an **almost contact connection** if the almost contact
structure `(φ, ξ, η)` is parallel with respect to it: `∇' φ = 0`, `∇' ξ = 0`, and
`∇' η = 0`. -/
def IsAlmostContactConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  IsAlmostPhiConnection S cov ∧
    (∀ (x : M) (u : TangentSpace I x), cov S.ξ x u = 0) ∧
    (∀ {Y : Π y : M, TangentSpace I y} {x : M},
      MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
        mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u))

theorem isAlmostContactConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsAlmostContactConnection S cov ↔
      IsAlmostPhiConnection S cov ∧
        (∀ (x : M) (u : TangentSpace I x), cov S.ξ x u = 0) ∧
        (∀ {Y : Π y : M, TangentSpace I y} {x : M},
          MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
            mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u)) :=
  Iff.rfl

@[simp, grind =]
theorem isAlmostContactConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsAlmostContactConnection S cov ↔
      IsAlmostPhiConnection S cov ∧
        (∀ (x : M) (u : TangentSpace I x), cov S.ξ x u = 0) ∧
        (∀ {Y : Π y : M, TangentSpace I y} {x : M},
          MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
            mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u)) :=
  Iff.rfl

private lemma connectionOfDeformation_cov_eta_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∀ {Y : Π y : M, TangentSpace I y} {x : M},
      MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
        mvfderiv I (fun y ↦ S.η y (Y y)) x u =
          S.η x (connectionOfDeformation S Q Y x u)) ↔
      ∀ (x : M) (u v : TangentSpace I x),
        Q x u v (S.ξ x) = S.tensorF x u (S.φ x v) (S.ξ x) := by
  constructor
  · intro h x u v
    let Y := extend E v
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have hYv : Y x = v := extend_apply_self ..
    have h1 := h hY u
    rw [connectionOfDeformation_apply, map_add] at h1
    have hηd : S.η x (deformationEndo S Q x (Y x) u) = Q x u (Y x) (S.ξ x) := by
      rw [← S.metric_apply_ξ, metric_deformationEndo]
    have hF := S.covDerivEta_eq_tensorF hY u
    rw [hYv] at h1 hηd hF
    linarith
  · intro h Y x hY u
    rw [connectionOfDeformation_apply, map_add]
    have hηd : S.η x (deformationEndo S Q x (Y x) u) = Q x u (Y x) (S.ξ x) := by
      rw [← S.metric_apply_ξ, metric_deformationEndo]
    have hF := S.covDerivEta_eq_tensorF hY u
    rw [hηd, h x u (Y x)]
    linarith

private lemma connectionOfDeformation_cov_ξ_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∀ (x : M) (u : TangentSpace I x), connectionOfDeformation S Q S.ξ x u = 0) ↔
      ∀ (x : M) (u v : TangentSpace I x),
        -Q x u (S.ξ x) v = S.tensorF x u (S.φ x v) (S.ξ x) := by
  constructor
  · intro h x u v
    have h0 := congrArg (fun q ↦ S.metric x q v) (h x u)
    rw [connectionOfDeformation_apply, map_add, add_apply, map_zero, zero_apply,
      metric_deformationEndo, ← S.tensorF_φ_left_ξ] at h0
    linarith
  · intro h x u
    refine (S.metric.nondegenerate x).1 _ fun v ↦ ?_
    change S.metric x (connectionOfDeformation S Q S.ξ x u) v = 0
    rw [connectionOfDeformation_apply, map_add, add_apply, metric_deformationEndo,
      ← S.tensorF_φ_left_ξ]
    linarith [h x u v]

/-- `∇' = ∇ + Q` is an almost contact connection iff it is an almost `φ`-connection and
`Q(x, y, ξ) = F(x, φ y, ξ) = -Q(x, ξ, y)`. -/
theorem isAlmostContactConnection_connectionOfDeformation_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsAlmostContactConnection S (connectionOfDeformation S Q) ↔
      IsAlmostPhiConnection S (connectionOfDeformation S Q) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          Q x u v (S.ξ x) = S.tensorF x u (S.φ x v) (S.ξ x) ∧
            -Q x u (S.ξ x) v = S.tensorF x u (S.φ x v) (S.ξ x) := by
  rw [isAlmostContactConnection_iff, connectionOfDeformation_cov_ξ_iff,
    connectionOfDeformation_cov_eta_iff]
  constructor
  · rintro ⟨hphi, hξ, hη⟩
    exact ⟨hphi, fun x u v ↦ ⟨hη x u v, hξ x u v⟩⟩
  · rintro ⟨hphi, h⟩
    exact ⟨hphi, fun x u v ↦ (h x u v).2, fun x u v ↦ (h x u v).1⟩

/-- A linear connection `∇'` on an almost contact B-metric manifold is **natural** if
`∇' φ = 0`, `∇' η = 0`, and `∇' g = 0`. -/
def IsNaturalConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  IsAlmostPhiConnection S cov ∧
    (∀ {Y : Π y : M, TangentSpace I y} {x : M},
      MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
        mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u)) ∧
    S.metric.IsMetricCompatible cov

theorem isNaturalConnection_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsNaturalConnection S cov ↔
      IsAlmostPhiConnection S cov ∧
        (∀ {Y : Π y : M, TangentSpace I y} {x : M},
          MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
            mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u)) ∧
        S.metric.IsMetricCompatible cov :=
  Iff.rfl

@[simp, grind =]
theorem isNaturalConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsNaturalConnection S cov ↔
      IsAlmostPhiConnection S cov ∧
        (∀ {Y : Π y : M, TangentSpace I y} {x : M},
          MDiffAt (T% Y) x → ∀ u : TangentSpace I x,
            mvfderiv I (fun y ↦ S.η y (Y y)) x u = S.η x (cov Y x u)) ∧
        S.metric.IsMetricCompatible cov :=
  Iff.rfl

/-- Every natural connection is an almost contact connection (`∇' ξ = 0` follows from
`∇' η = 0`, `∇' g = 0`, and `η(·) = g(ξ, ·)`). -/
theorem IsNaturalConnection.isAlmostContactConnection
    {S : AlmostContactBMetricStructure I M}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : IsNaturalConnection S cov) : IsAlmostContactConnection S cov := by
  refine ⟨h.1, fun x u ↦ ?_, h.2.1⟩
  refine (S.metric.nondegenerate x).1 _ fun v ↦ ?_
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hYv : Y x = v := extend_apply_self ..
  have hm := h.2.2.mvfderiv_eq (S.mdifferentiableAt_ξ x) hY u
  have hη : (fun y ↦ S.metric y (S.ξ y) (Y y)) = fun y ↦ S.η y (Y y) :=
    funext fun y ↦ S.metric_ξ_apply y (Y y)
  rw [hη, h.2.1 hY u, S.metric_ξ_apply, hYv] at hm
  change S.metric x (cov S.ξ x u) v = 0
  linarith

/-- `∇' = ∇ + Q` is compatible with the B-metric `g` iff `Q(x, y, z) = -Q(x, z, y)`. -/
theorem isMetricCompatible_connectionOfDeformation_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    S.metric.IsMetricCompatible (connectionOfDeformation S Q) ↔
      ∀ (x : M) (u v w : TangentSpace I x), Q x u v w = -Q x u w v := by
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  constructor
  · intro h x u v w
    let Y := extend E v
    let Z := extend E w
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
    have hYv : Y x = v := extend_apply_self ..
    have hZw : Z x = w := extend_apply_self ..
    have hm1 := h hY hZ u
    have hm0 := S.isMetricCompatible.mvfderiv_eq hY hZ u
    rw [connectionOfDeformation_apply, connectionOfDeformation_apply, map_add, add_apply,
      map_add, S.metric.apply_comm x (Y x) (deformationEndo S Q x (Z x) u),
      metric_deformationEndo, metric_deformationEndo, hYv, hZw] at hm1
    rw [hYv, hZw] at hm0
    linarith
  · intro h x Y Z hY hZ u
    have hm0 := S.isMetricCompatible.mvfderiv_eq hY hZ u
    rw [connectionOfDeformation_apply, connectionOfDeformation_apply, map_add, add_apply,
      map_add, S.metric.apply_comm x (Y x) (deformationEndo S Q x (Z x) u),
      metric_deformationEndo, metric_deformationEndo]
    linarith [h x u (Y x) (Z x)]

/-- `∇' = ∇ + Q` is a natural connection iff it is an almost `φ`-connection and `Q` is
skew-symmetric in its last two arguments (`Q(x, y, z) = -Q(x, z, y)`). -/
theorem isNaturalConnection_connectionOfDeformation_iff
    (Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsNaturalConnection S (connectionOfDeformation S Q) ↔
      IsAlmostPhiConnection S (connectionOfDeformation S Q) ∧
        ∀ (x : M) (u v w : TangentSpace I x), Q x u v w = -Q x u w v := by
  rw [isNaturalConnection_iff, isMetricCompatible_connectionOfDeformation_iff]
  constructor
  · rintro ⟨hphi, _, hskew⟩
    exact ⟨hphi, hskew⟩
  · rintro ⟨hphi, hskew⟩
    refine ⟨hphi, (connectionOfDeformation_cov_eta_iff S Q).2 fun x u v ↦ ?_, hskew⟩
    have hphi' := (isAlmostPhiConnection_connectionOfDeformation_iff S Q).1 hphi x u (S.φ x v)
      (S.ξ x)
    rw [S.φ_ξ, map_zero, S.φ_apply_φ, map_add, map_neg, map_smul, add_apply, neg_apply,
      smul_apply, smul_eq_mul] at hphi'
    have hξξ : Q x u (S.ξ x) (S.ξ x) = 0 := by linarith [hskew x u (S.ξ x) (S.ξ x)]
    rw [hξξ, mul_zero, add_zero] at hphi'
    linarith

end AlmostContactAndNatural

section Prop21

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

private def qB0 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
    S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v

private def qB1 (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x v u w + S.tensorF x (S.φ x v) (S.φ x u) w -
    S.tensorF x v u (S.ξ x) * S.η x w -
    S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) * S.η x w -
    S.tensorF x v w (S.ξ x) * S.η x u - S.tensorF x (S.ξ x) u w * S.η x v +
    S.η x u * S.η x v * S.leeFormOmega x w

private def qB3 (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x v (S.φ x u) w - S.tensorF x (S.φ x v) u w -
    S.tensorF x v (S.φ x u) (S.ξ x) * S.η x w +
    S.tensorF x (S.φ x v) u (S.ξ x) * S.η x w -
    S.tensorF x v (S.φ x w) (S.ξ x) * S.η x u -
    S.tensorF x (S.ξ x) (S.φ x u) w * S.η x v +
    S.η x u * S.η x v * S.leeFormOmega x (S.φ x w)

private def qB5 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.tensorF x (S.φ x v) w (S.ξ x) + S.tensorF x v (S.φ x w) (S.ξ x) -
    S.η x v * S.leeFormOmega x (S.φ x w)) * S.η x u

private def qB7 (x : M) (u v w : TangentSpace I x) : ℝ :=
  (S.tensorF x (S.φ x v) (S.φ x w) (S.ξ x) - S.tensorF x v w (S.ξ x) +
    S.η x v * S.leeFormOmega x w) * S.η x u

private lemma tenParamDeformation_eq_qBlocks (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w =
      qB0 S x u v w + t₁ * qB1 S x u v w + t₂ * qB1 S x u w v +
        t₃ * qB3 S x u v w + t₄ * qB3 S x u w v +
        t₅ * qB5 S x u v w + t₆ * qB5 S x u w v +
        t₇ * qB7 S x u v w + t₈ * qB7 S x u w v +
        t₉ * S.leeFormOmega x u * S.η x v * S.η x w +
        t₁₀ * S.leeFormOmega x (S.φ x u) * S.η x v * S.η x w := by
  simp only [tenParamDeformation_apply, qB0, qB1, qB3, qB5, qB7]
  ring

private lemma tensorF_φ_φ_right (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a b (S.φ x (S.φ x c)) =
      -S.tensorF x a b c + S.η x c * S.tensorF x a b (S.ξ x) := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul]

private lemma tensorF_φ_φ_fst (x : M) (a b c : TangentSpace I x) :
    S.tensorF x (S.φ x (S.φ x a)) b c =
      -S.tensorF x a b c + S.η x a * S.tensorF x (S.ξ x) b c := by
  simp only [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]

private lemma tensorF_φ_φ_left (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a (S.φ x (S.φ x b)) c =
      -S.tensorF x a b c + S.η x b * S.tensorF x a (S.ξ x) c := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul]

private lemma tensorF_φ_left_add_swap (x : M) (a b c : TangentSpace I x) :
    S.tensorF x a (S.φ x b) c + S.tensorF x a (S.φ x c) b =
      S.η x b * S.tensorF x a (S.φ x c) (S.ξ x) +
        S.η x c * S.tensorF x a (S.φ x b) (S.ξ x) := by
  have h := S.tensorF_φ_φ x a (S.φ x b) c
  rw [tensorF_φ_φ_left, S.η_φ, zero_mul, sub_zero, S.tensorF_comm_right x a (S.ξ x) (S.φ x c),
    S.tensorF_comm_right x a b (S.φ x c)] at h
  linarith

private lemma tenParamB0_add_symm (x : M) (u v w : TangentSpace I x) :
    qB0 S x u v w + qB0 S x u w v = 0 := by
  dsimp only [qB0]
  linarith [tensorF_φ_left_add_swap S x u v w]

private lemma tenParamB1_add_symm (x : M) (u v w : TangentSpace I x) :
    qB1 S x u v w + qB1 S x u w v =
      associatedNijenhuis03 S x v w (S.φ x u) -
        associatedNijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w -
        associatedNijenhuis03 S x (S.ξ x) w (S.φ x u) * S.η x v := by
  dsimp only [qB1]
  simp only [associatedNijenhuis03_apply, S.η_φ, S.φ_ξ, map_zero, LinearMap.zero_apply,
    zero_add, mul_zero, add_zero, tensorF_φ_φ_right, S.tensorF_ξ_ξ]
  rw [S.tensorF_comm_right x (S.φ x v) w (S.φ x u),
    S.tensorF_comm_right x (S.φ x w) v (S.φ x u),
    S.tensorF_comm_right x v w u,
    S.tensorF_comm_right x w v u,
    S.tensorF_comm_right x (S.φ x v) (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x (S.φ x w) (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x v (S.ξ x) u,
    S.tensorF_comm_right x w (S.ξ x) u,
    S.tensorF_comm_right x (S.ξ x) v u,
    S.tensorF_comm_right x (S.ξ x) w u,
    S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) w (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma tenParamB3_add_symm (x : M) (u v w : TangentSpace I x) :
    qB3 S x u v w + qB3 S x u w v =
      -(associatedNijenhuis03 S x v w u -
        associatedNijenhuis03 S x (S.ξ x) v u * S.η x w -
        associatedNijenhuis03 S x (S.ξ x) w u * S.η x v) := by
  dsimp only [qB3]
  simp only [associatedNijenhuis03_apply, S.φ_ξ, map_zero, LinearMap.zero_apply, zero_add,
    zero_mul, add_zero]
  rw [S.tensorF_comm_right x (S.φ x v) w u,
    S.tensorF_comm_right x (S.φ x w) v u,
    S.tensorF_comm_right x v w (S.φ x u),
    S.tensorF_comm_right x w v (S.φ x u),
    S.tensorF_comm_right x (S.φ x v) (S.ξ x) u,
    S.tensorF_comm_right x (S.φ x w) (S.ξ x) u,
    S.tensorF_comm_right x (S.ξ x) v (S.φ x u),
    S.tensorF_comm_right x (S.ξ x) w (S.φ x u),
    S.tensorF_comm_right x v (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x w (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x w) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma tenParamB5_add_symm (x : M) (u v w : TangentSpace I x) :
    qB5 S x u v w + qB5 S x u w v =
      -(associatedNijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
        associatedNijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u := by
  dsimp only [qB5]
  simp only [associatedNijenhuis03_apply, S.φ_ξ, S.η_ξ, mul_one, map_zero, LinearMap.zero_apply,
    sub_zero, add_zero, tensorF_φ_φ_left, tensorF_φ_φ_fst, S.η_φ, S.tensorF_ξ_ξ, mul_zero,
    zero_mul]
  rw [S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x w) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma tenParamB7_add_symm (x : M) (u v w : TangentSpace I x) :
    qB7 S x u v w + qB7 S x u w v =
      (associatedNijenhuis03 S x (S.φ x w) v (S.ξ x) -
        associatedNijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u := by
  dsimp only [qB7]
  simp only [associatedNijenhuis03_apply, S.φ_ξ, S.η_ξ, mul_one, map_zero, LinearMap.zero_apply,
    sub_zero, add_zero, tensorF_φ_φ_fst, tensorF_φ_φ_left, S.tensorF_ξ_ξ, mul_zero]
  rw [S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) w (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

/-- Symmetric sum `Q(u, v, w) + Q(u, w, v)` for the `10`-parameter deformation tensor in terms
of the associated tensor `Ñ`. -/
theorem tenParamDeformation_add_symm (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w +
        tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u w v =
      (t₁ + t₂) * (associatedNijenhuis03 S x v w (S.φ x u) -
          associatedNijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w -
          associatedNijenhuis03 S x (S.ξ x) w (S.φ x u) * S.η x v) -
        (t₃ + t₄) * (associatedNijenhuis03 S x v w u -
          associatedNijenhuis03 S x (S.ξ x) v u * S.η x w -
          associatedNijenhuis03 S x (S.ξ x) w u * S.η x v) -
        (t₅ + t₆) * (associatedNijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
          associatedNijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u +
        (t₇ + t₈) * (associatedNijenhuis03 S x (S.φ x w) v (S.ξ x) -
          associatedNijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u +
        2 * (t₉ * S.leeFormOmega x u + t₁₀ * S.leeFormOmega x (S.φ x u)) *
          S.η x v * S.η x w := by
  have h0 := tenParamB0_add_symm S x u v w
  have h1 := tenParamB1_add_symm S x u v w
  have h3 := tenParamB3_add_symm S x u v w
  have h5 := tenParamB5_add_symm S x u v w
  have h7 := tenParamB7_add_symm S x u v w
  simp only [tenParamDeformation_eq_qBlocks]
  linear_combination h0 + (t₁ + t₂) * h1 + (t₃ + t₄) * h3 + (t₅ + t₆) * h5 + (t₇ + t₈) * h7

/-- Evaluation of `Q(u, v, ξ) - F(u, φ v, ξ)` for the `10`-parameter deformation tensor. -/
theorem tenParamDeformation_apply_ξ_sub (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v (S.ξ x) -
        S.tensorF x u (S.φ x v) (S.ξ x) =
      -((t₁ + t₂ - t₉) * S.leeFormOmega x u +
        (t₃ + t₄ - t₁₀) * S.leeFormOmega x (S.φ x u)) * S.η x v := by
  simp only [tenParamDeformation_apply, S.φ_ξ, S.η_ξ, S.tensorF_ξ_ξ, S.leeFormOmega_ξ,
    map_zero, LinearMap.zero_apply]
  rw [S.tensorF_comm_right x (S.ξ x) u (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x u) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply, ← S.leeFormOmega_apply,
    ← S.leeFormOmega_apply]
  ring

/-- Evaluation of `Q(u, ξ, v) + F(u, φ v, ξ)` for the `10`-parameter deformation tensor. -/
theorem tenParamDeformation_apply_ξ_left_add (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (x : M)
    (u v : TangentSpace I x) :
    tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u (S.ξ x) v +
        S.tensorF x u (S.φ x v) (S.ξ x) =
      -((t₁ + t₂ - t₉) * S.leeFormOmega x u +
        (t₃ + t₄ - t₁₀) * S.leeFormOmega x (S.φ x u)) * S.η x v := by
  simp only [tenParamDeformation_apply, S.φ_ξ, S.η_ξ, S.tensorF_ξ_ξ, S.leeFormOmega_ξ,
    map_zero, LinearMap.zero_apply]
  rw [S.tensorF_comm_right x (S.ξ x) u (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x u) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply, ← S.leeFormOmega_apply,
    ← S.leeFormOmega_apply]
  ring

private lemma tenParamConnection_def (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ =
      connectionOfDeformation S (tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) := by
  rfl

/-- Sufficient condition for `tenParamConnection` to be an almost contact connection:
`t₁ + t₂ - t₉ = 0` and `t₃ + t₄ - t₁₀ = 0`. -/
theorem isAlmostContactConnection_tenParamConnection_of
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ)
    (h1 : t₁ + t₂ - t₉ = 0) (h2 : t₃ + t₄ - t₁₀ = 0) :
    IsAlmostContactConnection S
      (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) := by
  rw [tenParamConnection_def, isAlmostContactConnection_connectionOfDeformation_iff]
  refine ⟨?_, fun x u v ↦ ⟨?_, ?_⟩⟩
  · rw [← tenParamConnection_def]
    exact isAlmostPhiConnection_tenParamConnection S _ _ _ _ _ _ _ _ _ _
  · have hsub := tenParamDeformation_apply_ξ_sub S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v
    rw [h1, h2, zero_mul, zero_mul, add_zero, neg_zero, zero_mul] at hsub
    linarith
  · have hadd := tenParamDeformation_apply_ξ_left_add S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v
    rw [h1, h2, zero_mul, zero_mul, add_zero, neg_zero, zero_mul] at hadd
    linarith

/-- Under `∃ x, ω_x ≠ 0`, `tenParamConnection` is an almost contact connection iff
`t₁ + t₂ - t₉ = 0` and `t₃ + t₄ - t₁₀ = 0`. -/
theorem isAlmostContactConnection_tenParamConnection_iff_of_leeFormOmega_ne_zero
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) (hω : ∃ x : M, S.leeFormOmega x ≠ 0) :
    IsAlmostContactConnection S
        (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
      t₁ + t₂ - t₉ = 0 ∧ t₃ + t₄ - t₁₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦
    isAlmostContactConnection_tenParamConnection_of S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ h1 h2⟩
  rw [tenParamConnection_def, isAlmostContactConnection_connectionOfDeformation_iff] at h
  obtain ⟨x, hx⟩ := hω
  have hne : ∃ u : TangentSpace I x, S.leeFormOmega x u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (LinearMap.ext hall)
  obtain ⟨u, hu⟩ := hne
  have eq1 : (t₁ + t₂ - t₉) * S.leeFormOmega x u +
      (t₃ + t₄ - t₁₀) * S.leeFormOmega x (S.φ x u) = 0 := by
    have hs := tenParamDeformation_apply_ξ_sub S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u (S.ξ x)
    have hq := (h.2 x u (S.ξ x)).1
    rw [S.η_ξ, mul_one] at hs
    linarith
  have eq2 : (t₁ + t₂ - t₉) * S.leeFormOmega x (S.φ x u) -
      (t₃ + t₄ - t₁₀) * S.leeFormOmega x u = 0 := by
    have hs := tenParamDeformation_apply_ξ_sub S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x
      (S.φ x u) (S.ξ x)
    have hq := (h.2 x (S.φ x u) (S.ξ x)).1
    have hω2 : S.leeFormOmega x (S.φ x (S.φ x u)) = -S.leeFormOmega x u := by
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.leeFormOmega_ξ, smul_zero, add_zero]
    rw [S.η_ξ, mul_one, hω2] at hs
    linarith
  have hsq : ((t₁ + t₂ - t₉) ^ 2 + (t₃ + t₄ - t₁₀) ^ 2) * S.leeFormOmega x u = 0 := by
    linear_combination (t₁ + t₂ - t₉) * eq1 - (t₃ + t₄ - t₁₀) * eq2
  rcases mul_eq_zero.mp hsq with hzero | hω0
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact absurd hω0 hu

/-- Sufficient condition for `tenParamConnection` to be natural:
`t₁ + t₂ = t₃ + t₄ = t₅ + t₆ = t₇ + t₈ = t₉ = t₁₀ = 0`. -/
theorem isNaturalConnection_tenParamConnection_of
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ)
    (h12 : t₁ + t₂ = 0) (h34 : t₃ + t₄ = 0) (h56 : t₅ + t₆ = 0) (h78 : t₇ + t₈ = 0)
    (h9 : t₉ = 0) (h10 : t₁₀ = 0) :
    IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) := by
  rw [tenParamConnection_def, isNaturalConnection_connectionOfDeformation_iff]
  refine ⟨?_, fun x u v w ↦ ?_⟩
  · rw [← tenParamConnection_def]
    exact isAlmostPhiConnection_tenParamConnection S _ _ _ _ _ _ _ _ _ _
  · have hadd := tenParamDeformation_add_symm S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w
    rw [h12, h34, h56, h78, h9, h10] at hadd
    simp only [zero_mul, sub_zero, add_zero, mul_zero] at hadd
    rw [h9, h10]
    linarith

/-- Under nondegeneracy (`∃ x, ω_x ≠ 0` and linear independence of the four horizontal
`Ñ`-blocks in the symmetric sum), `tenParamConnection` is natural iff
`t₁ + t₂ = t₃ + t₄ = t₅ + t₆ = t₇ + t₈ = t₉ = t₁₀ = 0`. -/
theorem isNaturalConnection_tenParamConnection_iff_of_nondegenerate
    (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ)
    (hω : ∃ x : M, S.leeFormOmega x ≠ 0)
    (hlin : ∀ c₁ c₂ c₃ c₄ : ℝ,
      (∀ (x : M) (u v w : TangentSpace I x), S.η x v = 0 → S.η x w = 0 →
        c₁ * associatedNijenhuis03 S x v w (S.φ x u) +
          c₂ * associatedNijenhuis03 S x v w u +
          c₃ * associatedNijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) * S.η x u +
          c₄ * associatedNijenhuis03 S x (S.φ x w) v (S.ξ x) * S.η x u = 0) →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0) :
    IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) ↔
      t₁ + t₂ = 0 ∧ t₃ + t₄ = 0 ∧ t₅ + t₆ = 0 ∧ t₇ + t₈ = 0 ∧ t₉ = 0 ∧ t₁₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h12, h34, h56, h78, h9, h10⟩ ↦
    isNaturalConnection_tenParamConnection_of S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀
      h12 h34 h56 h78 h9 h10⟩
  obtain ⟨h129, h3410⟩ :=
    (isAlmostContactConnection_tenParamConnection_iff_of_leeFormOmega_ne_zero S
      t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ hω).1 h.isAlmostContactConnection
  rw [tenParamConnection_def] at h
  have hskew := ((isNaturalConnection_connectionOfDeformation_iff S _).1 h).2
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hlin (t₁ + t₂) (-(t₃ + t₄)) (-(t₅ + t₆)) (t₇ + t₈)
    fun x u v w hv hw ↦ by
      have hadd := tenParamDeformation_add_symm S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w
      have h0 : tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w +
          tenParamDeformation S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u w v = 0 := by
        linarith [hskew x u v w]
      rw [h0, hv, hw] at hadd
      simp only [mul_zero, sub_zero, add_zero] at hadd
      linarith
  have h12 : t₁ + t₂ = 0 := hc1
  have h34 : t₃ + t₄ = 0 := by linarith
  have h56 : t₅ + t₆ = 0 := by linarith
  have h78 : t₇ + t₈ = 0 := hc4
  exact ⟨h12, h34, h56, h78, by linarith, by linarith⟩

end Prop21

section NaturalFamilyAndCanonical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- Deformation tensor `Q` of the `4`-parameter family of natural connections. -/
def fourParamNaturalDeformation (p₁ p₂ p₃ p₄ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := LinearMap.toContinuousLinearMap
            { toFun w :=
                (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w +
                    S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
                  S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
                p₁ * (nijenhuis03 S x v w (S.φ x u) +
                    nijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w +
                    nijenhuis03 S x w (S.ξ x) (S.φ x u) * S.η x v) +
                p₂ * (nijenhuis03 S x w v u +
                    nijenhuis03 S x v (S.ξ x) u * S.η x w +
                    nijenhuis03 S x (S.ξ x) w u * S.η x v) +
                p₃ * (nijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
                    nijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u +
                p₄ * (nijenhuis03 S x v (S.φ x w) (S.ξ x) +
                    nijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u
              map_add' w₁ w₂ := by
                simp only [map_add, add_apply, LinearMap.add_apply]; ring
              map_smul' r w := by
                simp only [map_smul, smul_apply, LinearMap.smul_apply, smul_eq_mul,
                  RingHom.id_apply]; ring }
          map_add' v₁ v₂ := by
            ext w
            simp only [map_add, LinearMap.add_apply, add_apply,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            ring
          map_smul' r v := by
            ext w
            simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul,
              LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              RingHom.id_apply]
            ring }
      map_add' u₁ u₂ := by
        ext v w
        simp only [map_add, LinearMap.add_apply, add_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        ring
      map_smul' r u := by
        ext v w
        simp only [map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply]
        ring }

theorem fourParamNaturalDeformation_def (p₁ p₂ p₃ p₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    fourParamNaturalDeformation S p₁ p₂ p₃ p₄ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w +
          S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
        S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
      p₁ * (nijenhuis03 S x v w (S.φ x u) +
          nijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w +
          nijenhuis03 S x w (S.ξ x) (S.φ x u) * S.η x v) +
      p₂ * (nijenhuis03 S x w v u +
          nijenhuis03 S x v (S.ξ x) u * S.η x w +
          nijenhuis03 S x (S.ξ x) w u * S.η x v) +
      p₃ * (nijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
          nijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u +
      p₄ * (nijenhuis03 S x v (S.φ x w) (S.ξ x) +
          nijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u := by
  simp only [fourParamNaturalDeformation, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]

@[simp, grind =]
theorem fourParamNaturalDeformation_apply (p₁ p₂ p₃ p₄ : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    fourParamNaturalDeformation S p₁ p₂ p₃ p₄ x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w +
          S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
        S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v +
      p₁ * (nijenhuis03 S x v w (S.φ x u) +
          nijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w +
          nijenhuis03 S x w (S.ξ x) (S.φ x u) * S.η x v) +
      p₂ * (nijenhuis03 S x w v u +
          nijenhuis03 S x v (S.ξ x) u * S.η x w +
          nijenhuis03 S x (S.ξ x) w u * S.η x v) +
      p₃ * (nijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
          nijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u +
      p₄ * (nijenhuis03 S x v (S.φ x w) (S.ξ x) +
          nijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u :=
  fourParamNaturalDeformation_def S p₁ p₂ p₃ p₄ x u v w

private lemma contMDiff_nijenhuis03_apply [T2Space M]
    {A B C : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ nijenhuis03 S x (A x) (B x) (C x)) := by
  intro _ _ _ _ _ _ x
  have h1 := (((contMDiff_nijenhuis03 S).clm_bundle_apply hA).clm_bundle_apply
    hB).clm_bundle_apply hC
  exact ((contMDiffAt_totalSpace_iff.mp (h1 x)).2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Smoothness of `fourParamNaturalDeformation`. -/
theorem contMDiff_fourParamNaturalDeformation [T2Space M] (p₁ p₂ p₃ p₄ : ℝ) :
    let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (fourParamNaturalDeformation S p₁ p₂ p₃ p₄ x)) := by
  intro _ _ _ _ _ _
  refine contMDiff_trilinearForm (fourParamNaturalDeformation S p₁ p₂ p₃ p₄)
    fun {X Y Z} hX hY hZ ↦ ?_
  have hF {A B C : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :=
    contMDiff_tensorF_apply S hA hB hC
  have hN {A B C : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :=
    contMDiff_nijenhuis03_apply S hA hB hC
  have hη {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_η_apply hA
  have hφ {A : Π x : M, TangentSpace I x} (hA : CMDiff ∞ (T% A)) := S.contMDiff_φ_apply hA
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have h0 := ((contMDiff_const (c := (1 / 2 : ℝ))).mul ((hF hX (hφ hY) hZ).add
    ((hF hX (hφ hY) hξ).mul (hη hZ)))).sub ((hF hX (hφ hZ) hξ).mul (hη hY))
  have h1 := (contMDiff_const (c := p₁)).mul
    (((hN hY hZ (hφ hX)).add ((hN hξ hY (hφ hX)).mul (hη hZ))).add
      ((hN hZ hξ (hφ hX)).mul (hη hY)))
  have h2 := (contMDiff_const (c := p₂)).mul
    (((hN hZ hY hX).add ((hN hY hξ hX).mul (hη hZ))).add ((hN hξ hZ hX).mul (hη hY)))
  have h3 := ((contMDiff_const (c := p₃)).mul
    ((hN (hφ (hφ hZ)) hY hξ).add ((hN hZ hξ hξ).mul (hη hY)))).mul (hη hX)
  have h4 := ((contMDiff_const (c := p₄)).mul
    ((hN hY (hφ hZ) hξ).add ((hN (hφ hZ) hξ hξ).mul (hη hY)))).mul (hη hX)
  exact ((((h0.add h1).add h2).add h3).add h4).congr fun x ↦ by
    simp only [fourParamNaturalDeformation_apply, Pi.add_apply, Pi.mul_apply]

/-- The `4`-parameter family of natural connections `∇''`. -/
def fourParamNaturalConnection (p₁ p₂ p₃ p₄ : ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  connectionOfDeformation S (fourParamNaturalDeformation S p₁ p₂ p₃ p₄)

/-- Definitional equality relating `fourParamNaturalConnection` to `connectionOfDeformation`. -/
theorem fourParamNaturalConnection_def (p₁ p₂ p₃ p₄ : ℝ) :
    fourParamNaturalConnection S p₁ p₂ p₃ p₄ =
      connectionOfDeformation S (fourParamNaturalDeformation S p₁ p₂ p₃ p₄) := by rfl

/-- Smoothness of `fourParamNaturalConnection`. -/
instance instContMDiffCovariantDerivative_fourParamNaturalConnection [T2Space M]
    (p₁ p₂ p₃ p₄ : ℝ) :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative
      (fourParamNaturalConnection S p₁ p₂ p₃ p₄) ∞ :=
  contMDiffCovariantDerivative_connectionOfDeformation S _
    (contMDiff_fourParamNaturalDeformation S p₁ p₂ p₃ p₄)

private lemma fourParamNaturalP1_eq (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x v w (S.φ x u) + nijenhuis03 S x (S.ξ x) v (S.φ x u) * S.η x w +
        nijenhuis03 S x w (S.ξ x) (S.φ x u) * S.η x v =
      qB1 S x u v w - qB1 S x u w v := by
  dsimp only [qB1]
  simp only [nijenhuis03_eq_tensorF, S.η_φ, S.φ_ξ, map_zero, LinearMap.zero_apply,
    zero_sub, sub_zero, mul_zero, add_zero, tensorF_φ_φ_right, S.tensorF_ξ_ξ]
  rw [S.tensorF_comm_right x (S.φ x v) w (S.φ x u),
    S.tensorF_comm_right x (S.φ x w) v (S.φ x u),
    S.tensorF_comm_right x v w u,
    S.tensorF_comm_right x w v u,
    S.tensorF_comm_right x (S.φ x v) (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x (S.φ x w) (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x v (S.ξ x) u,
    S.tensorF_comm_right x w (S.ξ x) u,
    S.tensorF_comm_right x (S.ξ x) v u,
    S.tensorF_comm_right x (S.ξ x) w u,
    S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) w (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma fourParamNaturalP2_eq (x : M) (u v w : TangentSpace I x) :
    nijenhuis03 S x w v u + nijenhuis03 S x v (S.ξ x) u * S.η x w +
        nijenhuis03 S x (S.ξ x) w u * S.η x v =
      qB3 S x u v w - qB3 S x u w v := by
  dsimp only [qB3]
  simp only [nijenhuis03_eq_tensorF, S.φ_ξ, map_zero, LinearMap.zero_apply, zero_sub, sub_zero,
    zero_mul, add_zero]
  rw [S.tensorF_comm_right x (S.φ x w) v u,
    S.tensorF_comm_right x (S.φ x v) w u,
    S.tensorF_comm_right x w v (S.φ x u),
    S.tensorF_comm_right x v w (S.φ x u),
    S.tensorF_comm_right x (S.φ x v) (S.ξ x) u,
    S.tensorF_comm_right x (S.φ x w) (S.ξ x) u,
    S.tensorF_comm_right x v (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x w (S.ξ x) (S.φ x u),
    S.tensorF_comm_right x (S.ξ x) v (S.φ x u),
    S.tensorF_comm_right x (S.ξ x) w (S.φ x u),
    S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x w) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma fourParamNaturalP3_eq (x : M) (u v w : TangentSpace I x) :
    (nijenhuis03 S x (S.φ x (S.φ x w)) v (S.ξ x) +
        nijenhuis03 S x w (S.ξ x) (S.ξ x) * S.η x v) * S.η x u =
      qB5 S x u v w - qB5 S x u w v := by
  dsimp only [qB5]
  simp only [nijenhuis03_eq_tensorF, S.φ_ξ, S.η_ξ, mul_one, map_zero, LinearMap.zero_apply,
    sub_zero, add_zero, tensorF_φ_φ_left, tensorF_φ_φ_fst, S.η_φ, S.tensorF_ξ_ξ, mul_zero,
    zero_mul]
  rw [S.tensorF_comm_right x (S.ξ x) (S.φ x w) (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) (S.φ x v) (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

private lemma fourParamNaturalP4_eq (x : M) (u v w : TangentSpace I x) :
    (nijenhuis03 S x v (S.φ x w) (S.ξ x) +
        nijenhuis03 S x (S.φ x w) (S.ξ x) (S.ξ x) * S.η x v) * S.η x u =
      qB7 S x u v w - qB7 S x u w v := by
  dsimp only [qB7]
  simp only [nijenhuis03_eq_tensorF, S.φ_ξ, S.η_ξ, mul_one, map_zero, LinearMap.zero_apply,
    sub_zero, add_zero, tensorF_φ_φ_fst, tensorF_φ_φ_left, S.tensorF_ξ_ξ, mul_zero]
  rw [S.tensorF_comm_right x (S.ξ x) v (S.ξ x),
    S.tensorF_comm_right x (S.ξ x) w (S.ξ x),
    ← S.leeFormOmega_apply, ← S.leeFormOmega_apply]
  ring

/-- The `4`-parameter natural deformation tensor equals `tenParamDeformation` at
`p₁ = t₁ = -t₂`, `p₂ = t₃ = -t₄`, `p₃ = t₅ = -t₆`, `p₄ = t₇ = -t₈`, `t₉ = t₁₀ = 0`. -/
theorem fourParamNaturalDeformation_eq_tenParamDeformation
    (p₁ p₂ p₃ p₄ : ℝ) (x : M) (u v w : TangentSpace I x) :
    fourParamNaturalDeformation S p₁ p₂ p₃ p₄ x u v w =
      tenParamDeformation S p₁ (-p₁) p₂ (-p₂) p₃ (-p₃) p₄ (-p₄) 0 0 x u v w := by
  have hp1 := fourParamNaturalP1_eq S x u v w
  have hp2 := fourParamNaturalP2_eq S x u v w
  have hp3 := fourParamNaturalP3_eq S x u v w
  have hp4 := fourParamNaturalP4_eq S x u v w
  rw [fourParamNaturalDeformation_apply, tenParamDeformation_eq_qBlocks]
  dsimp only [qB0]
  linear_combination p₁ * hp1 + p₂ * hp2 + p₃ * hp3 + p₄ * hp4

/-- For every `(p₁, p₂, p₃, p₄) ∈ ℝ⁴`, `fourParamNaturalConnection S p₁ p₂ p₃ p₄` is a natural
connection on `S`. -/
theorem isNaturalConnection_fourParamNaturalConnection (p₁ p₂ p₃ p₄ : ℝ) :
    IsNaturalConnection S (fourParamNaturalConnection S p₁ p₂ p₃ p₄) := by
  have heq : fourParamNaturalDeformation S p₁ p₂ p₃ p₄ =
      tenParamDeformation S p₁ (-p₁) p₂ (-p₂) p₃ (-p₃) p₄ (-p₄) 0 0 := by
    ext x u v w
    exact fourParamNaturalDeformation_eq_tenParamDeformation S p₁ p₂ p₃ p₄ x u v w
  rw [fourParamNaturalConnection_def, heq, ← tenParamConnection_def]
  exact isNaturalConnection_tenParamConnection_of S
    p₁ (-p₁) p₂ (-p₂) p₃ (-p₃) p₄ (-p₄) 0 0
    (by ring) (by ring) (by ring) (by ring) rfl rfl

/-- Deformation tensor `Q` of the canonical connection. -/
def canonicalDeformation (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fourParamNaturalDeformation S 0 0 0 0 x

theorem canonicalDeformation_def (x : M) (u v w : TangentSpace I x) :
    canonicalDeformation S x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
        S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v := by
  simp only [canonicalDeformation, fourParamNaturalDeformation_apply, zero_mul, add_zero]

@[simp, grind =]
theorem canonicalDeformation_apply (x : M) (u v w : TangentSpace I x) :
    canonicalDeformation S x u v w =
      (1 / 2 : ℝ) * (S.tensorF x u (S.φ x v) w + S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w) -
        S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v :=
  canonicalDeformation_def S x u v w

/-- Definitional equality relating `canonicalDeformation` to `fourParamNaturalDeformation`. -/
theorem canonicalDeformation_eq_fourParamNaturalDeformation :
    canonicalDeformation S = fourParamNaturalDeformation S 0 0 0 0 := by rfl

/-- The **canonical connection** `∇''` on an almost contact B-metric manifold. -/
def canonicalConnection : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  fourParamNaturalConnection S 0 0 0 0

/-- Definitional equality relating `canonicalConnection` to `fourParamNaturalConnection`. -/
theorem canonicalConnection_def :
    canonicalConnection S = fourParamNaturalConnection S 0 0 0 0 := by rfl

/-- Definitional equality relating `canonicalConnection` to `connectionOfDeformation`. -/
theorem canonicalConnection_eq_connectionOfDeformation :
    canonicalConnection S = connectionOfDeformation S (canonicalDeformation S) := by rfl

/-- Smoothness of `canonicalConnection`. -/
instance instContMDiffCovariantDerivative_canonicalConnection [T2Space M] :
    _root_.CovariantDerivative.ContMDiffCovariantDerivative (canonicalConnection S) ∞ :=
  instContMDiffCovariantDerivative_fourParamNaturalConnection S 0 0 0 0

/-- Unconditional formula for `canonicalConnection` in terms of `∇φ`, `∇ξ`, and `g(∇ξ, Y)`. -/
theorem canonicalConnection_apply_eq (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    canonicalConnection S Y x u =
      S.cov Y x u +
        (1 / 2 : ℝ) • (S.covDerivPhi x u (S.φ x (Y x)) +
          S.metric x (S.cov S.ξ x u) (Y x) • S.ξ x) -
        S.η x (Y x) • S.cov S.ξ x u := by
  have heq : deformationEndo S (canonicalDeformation S) x (Y x) u =
      (1 / 2 : ℝ) • (S.covDerivPhi x u (S.φ x (Y x)) +
        S.metric x (S.cov S.ξ x u) (Y x) • S.ξ x) -
      S.η x (Y x) • S.cov S.ξ x u := by
    refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun z ↦ ?_)
    change S.metric x (deformationEndo S (canonicalDeformation S) x (Y x) u -
      ((1 / 2 : ℝ) • (S.covDerivPhi x u (S.φ x (Y x)) +
        S.metric x (S.cov S.ξ x u) (Y x) • S.ξ x) -
        S.η x (Y x) • S.cov S.ξ x u)) z = 0
    simp only [map_sub, sub_apply, map_smul, smul_apply, map_add, add_apply, smul_eq_mul,
      metric_deformationEndo, canonicalDeformation_apply, ← S.tensorF_apply_eq,
      S.tensorF_φ_left_ξ, S.metric_ξ_apply]
    ring
  rw [canonicalConnection_eq_connectionOfDeformation, connectionOfDeformation_apply, heq]
  abel

/-- Explicit formula for the canonical connection:
`∇''_u Y = ∇_u Y + (1 / 2) • ((∇_u φ)(φ Y) + (∇_u η)(Y) • ξ) - η(Y) • ∇_u ξ`. -/
theorem canonicalConnection_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    canonicalConnection S Y x u =
      S.cov Y x u +
        (1 / 2 : ℝ) • (S.covDerivPhi x u (S.φ x (Y x)) +
          (mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u)) • S.ξ x) -
        S.η x (Y x) • S.cov S.ξ x u := by
  rw [canonicalConnection_apply_eq, S.covDerivEta_eq hY u]

/-- The canonical connection is a natural connection. -/
theorem isNaturalConnection_canonicalConnection :
    IsNaturalConnection S (canonicalConnection S) :=
  isNaturalConnection_fourParamNaturalConnection S 0 0 0 0

/-- On any normal almost contact B-metric manifold (`N = 0`), every connection in the
`4`-parameter natural family coincides with the canonical connection. -/
theorem fourParamNaturalConnection_eq_canonicalConnection_of_isNormal
    (hN : IsNormal S) (p₁ p₂ p₃ p₄ : ℝ) :
    fourParamNaturalConnection S p₁ p₂ p₃ p₄ = canonicalConnection S := by
  have hN03 := (isNormal_iff_nijenhuis03 S).1 hN
  have hdef : fourParamNaturalDeformation S p₁ p₂ p₃ p₄ = canonicalDeformation S := by
    ext x u v w
    simp [fourParamNaturalDeformation_apply, canonicalDeformation_apply, hN03]
  rw [fourParamNaturalConnection_def, canonicalConnection_eq_connectionOfDeformation, hdef]

/-- When `Ñ = 0`, every connection in the `10`-parameter family `tenParamConnection` (for all
parameters `t₁, …, t₁₀ ∈ ℝ`) is natural. -/
theorem isNaturalConnection_tenParamConnection_of_isAssociatedNijenhuisZero
    (hN : IsAssociatedNijenhuisZero S) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) := by
  rw [tenParamConnection_def, isNaturalConnection_connectionOfDeformation_iff]
  refine ⟨?_, fun x u v w ↦ ?_⟩
  · rw [← tenParamConnection_def]
    exact isAlmostPhiConnection_tenParamConnection S _ _ _ _ _ _ _ _ _ _
  · have hadd := tenParamDeformation_add_symm S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ x u v w
    have hω := hN.leeFormOmega_eq_zero x
    have hN' := (isAssociatedNijenhuisZero_iff S).1 hN x
    simp only [hN', hω, LinearMap.zero_apply, mul_zero, zero_mul, add_zero] at hadd
    linarith

/-- On any `𝓕₃ ⊕ 𝓕₇`-manifold, every connection in the `10`-parameter family
`tenParamConnection` (in particular when `t₁ = -t₂` and `t₃ = -t₄`, and indeed for all
`t₁, …, t₁₀ ∈ ℝ`) is natural. -/
theorem isNaturalConnection_tenParamConnection_of_f3_f7
    (hS : S.IsInGMGClassSet {2, 6}) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : ℝ) :
    IsNaturalConnection S (tenParamConnection S t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀) :=
  isNaturalConnection_tenParamConnection_of_isAssociatedNijenhuisZero S
    (isAssociatedNijenhuisZero_of_isInGMGClassSet S hS) t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀

end NaturalFamilyAndCanonical

end Papers.arxiv_1104_5342
