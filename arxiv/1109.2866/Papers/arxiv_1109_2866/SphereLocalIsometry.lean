module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Edson Sampaio,
   "Extensão de aplicações na esfera de um espaço vetorial com produto interno",
   arXiv:1109.2866 (v2), https://arxiv.org/abs/1109.2866.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1109_2866.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Local-to-Global Isometries on the Unit Sphere

This file formalizes the differential-geometric local-to-global principle from Section 1 of Jose
Edson Sampaio, *Extensão de aplicações na esfera de um espaço vetorial com produto interno*
(`arXiv:1109.2866v2`): a differentiable self-map `φ` of the unit sphere `Sⁿ` (`1 ≤ n`) whose
differential `dφ` preserves the round Riemannian inner product on every tangent space preserves the
ambient inner product globally.

We prove this directly for merely differentiable maps (`MDifferentiable (𝓡 n) (𝓡 n) φ`, without
requiring `C¹` regularity or covering-space machinery) by combining three elementary ingredients:

1. **Compact metric Freudenthal–Hurewicz rigidity**: every distance-nondecreasing self-map of a
   compact metric space is an isometry with dense range, and consequently every surjective
   `1`-Lipschitz self-map of a compact metric space is an isometry.
2. **Surjectivity via global maximization**: for any target point `q₀` on `Sⁿ` (`1 ≤ n`), maximizing
   `p ↦ ⟪φ p, q₀⟫_ℝ` on the compact sphere yields a critical point `p₀`. Because `dφ` is norm
   preserving on `n`-dimensional tangent spaces, `dφ` at `p₀` is surjective, forcing `q₀ = ±φ p₀`;
   the antipodal case `q₀ = -φ p₀` would force `φ` to be constant, contradicting `1 ≤ n`.
3. **Non-expansion along great circles**: integrating the unit-speed bound along great-circle arcs
   via a regularized arccosine comparison shows `⟪p, q⟫_ℝ ≤ ⟪φ p, φ q⟫_ℝ`, hence `φ` is
   `1`-Lipschitz for the chordal metric.

On the `0`-dimensional sphere `S⁰`, every tangent space is trivial so the differential condition is
vacuous; we exhibit a constant map on `S⁰` demonstrating that the dimension bound `1 ≤ n` is sharp.

## Main declarations

* `Papers.arxiv_1109_2866.isometry_of_dist_le_of_compactSpace`: a distance-nondecreasing
  self-map of a compact metric space is a metric isometry.
* `Papers.arxiv_1109_2866.denseRange_of_dist_le_of_compactSpace`: a distance-nondecreasing
  self-map of a compact metric space has dense range.
* `Papers.arxiv_1109_2866.isometry_of_surjective_of_dist_le_of_compactSpace`: a surjective
  `1`-Lipschitz self-map of a compact metric space is a metric isometry.
* `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank`: for `1 ≤ n` and an
  `(n + 1)`-dimensional real inner product space `E`, every differentiable self-map of
  `Metric.sphere (0 : E) 1` whose differential preserves the round inner product satisfies
  `Papers.arxiv_1109_2866.PreservesInner`.
* `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`: specialization to the canonical
  Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`.
* `Papers.arxiv_1109_2866.mdifferentiable_unitSphereMap`,
  `Papers.arxiv_1109_2866.inner_mfderiv_unitSphereMap`: conversely, the unit-sphere restriction
  of any linear isometry between finite-dimensional real inner product spaces is differentiable and
  its differential preserves the round inner product on every tangent space.
* `Papers.arxiv_1109_2866.exists_ne_id_mdifferentiable_sphere_mfderiv_inner_eq`: non-identity
  witness (the antipodal map) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` satisfying
  all hypotheses of `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq`.
* `Papers.arxiv_1109_2866.exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner`:
  boundary counterexample on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` (`n = 0`) showing
  sharpness of `1 ≤ n`.

## Source correspondence

* Section 1, `Lema 1.1` / Lemma 1.1 (TeX label `pres_angulo`, `Isometry_in_sphere.tex:73-79`):
  `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq` and
  `Papers.arxiv_1109_2866.preservesInner_of_mfderiv_inner_eq_of_finrank` (with the tacit
  connectedness dimension bound `1 ≤ n` made explicit and shown sharp at `n = 0` by
  `exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner`).
-/

public section

open scoped Bundle Manifold Topology

namespace Papers.arxiv_1109_2866

/-! ### Freudenthal–Hurewicz rigidity on compact metric spaces -/

private lemma dist_le_iterate_of_dist_le {X : Type*} [PseudoMetricSpace X] {g : X → X}
    (hg : ∀ x y : X, dist x y ≤ dist (g x) (g y)) :
    ∀ (k : ℕ) (x y : X), dist x y ≤ dist (g^[k] x) (g^[k] y)
  | 0, _, _ => le_rfl
  | k + 1, x, y => by
    simpa only [Function.iterate_succ_apply'] using
      (dist_le_iterate_of_dist_le hg k x y).trans (hg _ _)

/-- Every distance-nondecreasing self-map `g : X → X` of a compact metric space `X` is a metric
isometry. -/
theorem isometry_of_dist_le_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {g : X → X} (hg : ∀ x y : X, dist x y ≤ dist (g x) (g y)) :
    Isometry g := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ (hg x y)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let u : ℕ → X × X := fun k ↦ (g^[k] x, g^[k] y)
  obtain ⟨a, -, ψ, hψ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := u) fun _ ↦ Set.mem_univ _
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 2) (half_pos hε)
  have hstep : dist (u (ψ (M + 1))) (u (ψ M)) < ε / 2 :=
    hM (M + 1) (Nat.le_succ M) M le_rfl
  rw [Prod.dist_eq, max_lt_iff] at hstep
  rcases hstep with ⟨hx_lt, hy_lt⟩
  have hlt : ψ M < ψ (M + 1) := hψ (Nat.lt_succ_self M)
  let N : ℕ := ψ (M + 1) - ψ M
  have hN_pos : 1 ≤ N := Nat.le_sub_of_add_le' hlt
  have hψ_eq : ψ (M + 1) = ψ M + N := (Nat.add_sub_of_le hlt.le).symm
  have hxN : dist (g^[N] x) x < ε / 2 := by
    refine (dist_le_iterate_of_dist_le hg (ψ M) (g^[N] x) x).trans_lt ?_
    simpa only [u, ← Function.iterate_add_apply, ← hψ_eq] using hx_lt
  have hyN : dist (g^[N] y) y < ε / 2 := by
    refine (dist_le_iterate_of_dist_le hg (ψ M) (g^[N] y) y).trans_lt ?_
    simpa only [u, ← Function.iterate_add_apply, ← hψ_eq] using hy_lt
  have hgN : dist (g x) (g y) ≤ dist (g^[N] x) (g^[N] y) := by
    obtain ⟨k, hN⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
    calc
      dist (g x) (g y) ≤ dist (g^[k] (g x)) (g^[k] (g y)) :=
        dist_le_iterate_of_dist_le hg k (g x) (g y)
      _ = dist (g^[N] x) (g^[N] y) := by
        rw [hN, Function.iterate_succ_apply, Function.iterate_succ_apply]
  have htri : dist (g^[N] x) (g^[N] y) ≤ dist (g^[N] x) x + dist x y + dist y (g^[N] y) :=
    dist_triangle4 (g^[N] x) x y (g^[N] y)
  rw [dist_comm y (g^[N] y)] at htri
  linarith

/-- Every distance-nondecreasing self-map `g : X → X` of a compact metric space `X` has dense
range. -/
theorem denseRange_of_dist_le_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {g : X → X} (hg : ∀ x y : X, dist x y ≤ dist (g x) (g y)) :
    DenseRange g := by
  rw [Metric.denseRange_iff]
  intro z ε hε
  obtain ⟨a, -, ψ, hψ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k ↦ g^[k] z) fun _ ↦ Set.mem_univ _
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  have hz_lt : dist (g^[ψ (M + 1)] z) (g^[ψ M] z) < ε :=
    hM (M + 1) (Nat.le_succ M) M le_rfl
  have hlt : ψ M < ψ (M + 1) := hψ (Nat.lt_succ_self M)
  let N : ℕ := ψ (M + 1) - ψ M
  have hN_pos : 1 ≤ N := Nat.le_sub_of_add_le' hlt
  have hψ_eq : ψ (M + 1) = ψ M + N := (Nat.add_sub_of_le hlt.le).symm
  obtain ⟨k, hN⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel hN_pos).symm⟩
  refine ⟨g^[k] z, ?_⟩
  have hN_succ : g (g^[k] z) = g^[N] z := by
    rw [hN, Function.iterate_succ_apply']
  rw [hN_succ, dist_comm]
  refine (dist_le_iterate_of_dist_le hg (ψ M) (g^[N] z) z).trans_lt ?_
  simpa only [← Function.iterate_add_apply, ← hψ_eq] using hz_lt

/-- Every surjective `1`-Lipschitz self-map `f : X → X` of a compact metric space `X` is a metric
isometry. -/
theorem isometry_of_surjective_of_dist_le_of_compactSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf_surj : Function.Surjective f)
    (hf_lip : ∀ x y : X, dist (f x) (f y) ≤ dist x y) :
    Isometry f := by
  let g : X → X := Function.surjInv hf_surj
  have hfg : ∀ x : X, f (g x) = x := Function.surjInv_eq hf_surj
  have hg_exp : ∀ x y : X, dist x y ≤ dist (g x) (g y) := fun x y ↦ by
    simpa only [hfg] using hf_lip (g x) (g y)
  have hg_iso : Isometry g := isometry_of_dist_le_of_compactSpace hg_exp
  have hg_dense : DenseRange g := denseRange_of_dist_le_of_compactSpace hg_exp
  refine Isometry.of_dist_eq fun a b ↦ le_antisymm (hf_lip a b) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hg_dense a (ε / 4) (by positivity)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hg_dense b (ε / 4) (by positivity)
  have hxy : dist (g x) (g y) = dist (f (g x)) (f (g y)) := by
    rw [hg_iso.dist_eq, hfg, hfg]
  have htri₁ : dist a b ≤ dist a (g x) + dist (g x) (g y) + dist (g y) b :=
    dist_triangle4 a (g x) (g y) b
  have htri₂ :
      dist (f (g x)) (f (g y)) ≤ dist (f (g x)) (f a) + dist (f a) (f b) + dist (f b) (f (g y)) :=
    dist_triangle4 (f (g x)) (f a) (f b) (f (g y))
  have hfa : dist (f (g x)) (f a) ≤ dist a (g x) := by
    rw [dist_comm a (g x)]
    exact hf_lip (g x) a
  have hfb : dist (f b) (f (g y)) ≤ dist b (g y) := hf_lip b (g y)
  rw [dist_comm (g y) b] at htri₁
  linarith

/-! ### Local-to-global inner-product preservation on unit spheres -/

section AnalyticLemmas

private lemma inner_le_of_hasDerivAt_unit_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g g' : ℝ → E} (hg_norm : ∀ t, ‖g t‖ = 1) (hg'_norm : ∀ t, ‖g' t‖ = 1)
    (horth : ∀ t, inner ℝ (g t) (g' t) = 0) (hg_deriv : ∀ t, HasDerivAt g (g' t) t)
    {L : ℝ} (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi) :
    Real.cos L ≤ inner ℝ (g L) (g 0) := by
  let f : ℝ → ℝ := fun t ↦ inner ℝ (g t) (g 0)
  let f' : ℝ → ℝ := fun t ↦ inner ℝ (g' t) (g 0)
  have hf_abs : ∀ t, |f t| ≤ 1 := fun t ↦ by
    simpa only [f, hg_norm t, hg_norm 0, mul_one] using abs_real_inner_le_norm (g t) (g 0)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
    simpa only [f, f', inner_zero_right, zero_add] using
      (hg_deriv t).inner ℝ (hasDerivAt_const t (g 0))
  have hf'_sq : ∀ t, f' t ^ 2 ≤ 1 - f t ^ 2 := fun t ↦ by
    have hgt : inner ℝ (g t) (g t) = 1 := by
      rw [real_inner_self_eq_norm_sq, hg_norm t, one_pow]
    have hg't : inner ℝ (g' t) (g' t) = 1 := by
      rw [real_inner_self_eq_norm_sq, hg'_norm t, one_pow]
    have hg0 : inner ℝ (g 0) (g 0) = 1 := by
      rw [real_inner_self_eq_norm_sq, hg_norm 0, one_pow]
    have horth' : inner ℝ (g' t) (g t) = 0 := by rw [real_inner_comm, horth t]
    have hgt0 : inner ℝ (g 0) (g t) = f t := real_inner_comm _ _
    have hg't0 : inner ℝ (g 0) (g' t) = f' t := real_inner_comm _ _
    have hnonneg : 0 ≤ inner ℝ (g 0 - f t • g t - f' t • g' t)
        (g 0 - f t • g t - f' t • g' t) := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hg0, hgt, hg't, horth t, horth', hgt0, hg't0, f, f'] at hnonneg
    nlinarith
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.arccos ((1 - ε) * f L) - Real.arccos ((1 - ε) * f 0) ≤ L := by
    intro ε hε0 hε1
    let θ : ℝ → ℝ := Real.arccos ∘ fun t ↦ (1 - ε) * f t
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hsub_abs : ∀ t, |(1 - ε) * f t| < 1 := fun t ↦ by
      rw [abs_mul, abs_of_pos h1ε_pos]
      calc
        (1 - ε) * |f t| ≤ (1 - ε) * 1 :=
          mul_le_mul_of_nonneg_left (hf_abs t) h1ε_pos.le
        _ < 1 := by linarith
    have hθ_deriv : ∀ t, HasDerivAt θ
        (-(1 / Real.sqrt (1 - ((1 - ε) * f t) ^ 2)) * ((1 - ε) * f' t)) t := fun t ↦ by
      have hlt := abs_lt.mp (hsub_abs t)
      exact (Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp t
        ((hf_deriv t).const_mul (1 - ε))
    have hθ_diff : Differentiable ℝ θ := fun t ↦ (hθ_deriv t).differentiableAt
    have hθ_le_one : ∀ t, deriv θ t ≤ 1 := fun t ↦ by
      rw [(hθ_deriv t).deriv]
      have hden_sq_pos : 0 < 1 - ((1 - ε) * f t) ^ 2 := by
        have hlt := hsub_abs t
        have hsq : ((1 - ε) * f t) ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((1 - ε) * f t)]
        linarith
      have hden_pos : 0 < Real.sqrt (1 - ((1 - ε) * f t) ^ 2) := Real.sqrt_pos.mpr hden_sq_pos
      have hf'_le : |f' t| ≤ Real.sqrt (1 - f t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hf'_sq t)
      have hmono_sqrt : Real.sqrt (1 - f t ^ 2) ≤ Real.sqrt (1 - ((1 - ε) * f t) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hle1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
        have hmul : (1 - ε) ^ 2 * f t ^ 2 ≤ 1 * f t ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        nlinarith
      have hnum_le : -((1 - ε) * f' t) ≤ Real.sqrt (1 - ((1 - ε) * f t) ^ 2) := by
        calc
          -((1 - ε) * f' t) = (1 - ε) * (-f' t) := by ring
          _ ≤ (1 - ε) * |f' t| := mul_le_mul_of_nonneg_left (neg_le_abs _) h1ε_pos.le
          _ ≤ 1 * |f' t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |f' t| := one_mul _
          _ ≤ Real.sqrt (1 - f t ^ 2) := hf'_le
          _ ≤ Real.sqrt (1 - ((1 - ε) * f t) ^ 2) := hmono_sqrt
      have hrew : -(1 / Real.sqrt (1 - ((1 - ε) * f t) ^ 2)) * ((1 - ε) * f' t) =
          -((1 - ε) * f' t) / Real.sqrt (1 - ((1 - ε) * f t) ^ 2) := by ring
      rw [hrew]
      exact (div_le_one hden_pos).mpr hnum_le
    simpa only [θ, Function.comp_apply, one_mul, sub_zero] using
      image_sub_le_mul_sub_of_deriv_le hθ_diff hθ_le_one hL0
  have hlim : Real.arccos (f L) - Real.arccos (f 0) ≤ L := by
    let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hε_tend : Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
      simpa only [εSeq, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hshift
    have h1ε_tend : Filter.Tendsto (fun k : ℕ ↦ 1 - εSeq k) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hε_tend
    have h_lhs_tend : Filter.Tendsto
        (fun k : ℕ ↦ Real.arccos ((1 - εSeq k) * f L) - Real.arccos ((1 - εSeq k) * f 0))
        Filter.atTop (nhds (Real.arccos (f L) - Real.arccos (f 0))) := by
      have htL : Filter.Tendsto (fun k : ℕ ↦ Real.arccos ((1 - εSeq k) * f L))
          Filter.atTop (nhds (Real.arccos (f L))) := by
        simpa only [one_mul, Function.comp_def] using
          (Real.continuous_arccos.tendsto (1 * f L)).comp (h1ε_tend.mul_const (f L))
      have ht0 : Filter.Tendsto (fun k : ℕ ↦ Real.arccos ((1 - εSeq k) * f 0))
          Filter.atTop (nhds (Real.arccos (f 0))) := by
        simpa only [one_mul, Function.comp_def] using
          (Real.continuous_arccos.tendsto (1 * f 0)).comp (h1ε_tend.mul_const (f 0))
      exact htL.sub ht0
    refine le_of_tendsto h_lhs_tend (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact hε_bound (εSeq k) (by positivity) (by dsimp only [εSeq]; rw [div_lt_one hk_pos]; linarith)
  have hf0 : f 0 = 1 := by
    simp only [f, real_inner_self_eq_norm_sq, hg_norm 0, one_pow]
  have harccos_le : Real.arccos (f L) ≤ L := by
    rw [hf0, Real.arccos_one, sub_zero] at hlim
    exact hlim
  have hfL_bounds : -1 ≤ f L ∧ f L ≤ 1 := abs_le.mp (hf_abs L)
  have hcos_le : Real.cos L ≤ Real.cos (Real.arccos (f L)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨hL0, hLpi⟩ harccos_le
  rwa [Real.cos_arccos hfL_bounds.1 hfL_bounds.2] at hcos_le

end AnalyticLemmas

section GeneralSphere

open Bundle Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

private lemma norm_mfderiv_sphere_eq
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w)
    (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    ‖mfderiv (𝓡 n) (𝓡 n) φ p v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hdφ p v v]

private lemma injective_mfderiv_of_inner_eq
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w)
    (p : sphere (0 : E) 1) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ p) := by
  refine (injective_iff_map_eq_zero (mfderiv (𝓡 n) (𝓡 n) φ p)).mpr fun v hv ↦ ?_
  have h0 : inner ℝ v v = 0 := by
    rw [← hdφ p v v, hv, inner_zero_left]
  exact inner_self_eq_zero.mp h0

private lemma surjective_mfderiv_of_inner_eq
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w)
    (p : sphere (0 : E) 1) :
    Function.Surjective (mfderiv (𝓡 n) (𝓡 n) φ p) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    (TauCeti.sphereTangentEquiv p).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (φ p)) :=
    (TauCeti.sphereTangentEquiv (φ p)).symm.toLinearEquiv.finiteDimensional
  have hfin : finrank ℝ (TangentSpace (𝓡 n) p) = finrank ℝ (TangentSpace (𝓡 n) (φ p)) := rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
    (injective_mfderiv_of_inner_eq hdφ p)

private lemma hasDerivAt_coe_comp_sphereGreatCircle
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (p u : sphere (0 : E) 1) (hpu : inner ℝ (p : E) (u : E) = 0) (t : ℝ) :
    HasDerivAt (fun r ↦ (φ (TauCeti.sphereGreatCircle p u hpu r) : E))
      (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ (TauCeti.sphereGreatCircle p u hpu t))
        (mfderiv (𝓡 n) (𝓡 n) φ (TauCeti.sphereGreatCircle p u hpu t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) (TauCeti.sphereGreatCircle p u hpu) t))) t := by
  let γ := TauCeti.sphereGreatCircle p u hpu
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
    (TauCeti.contMDiff_sphereGreatCircle (n := n) p u hpu).mdifferentiable (by simp) t
  have hφγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (φ ∘ γ) t := (hφ (γ t)).comp t hγ
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (φ (γ t)) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have hvel : TauCeti.Manifold.curveVelocity (𝓡 n) (φ ∘ γ) t =
      mfderiv (𝓡 n) (𝓡 n) φ (γ t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) := by
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using
      TauCeti.Manifold.curveVelocityWithin_map (s := Set.univ) (hφ (γ t))
        uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve hcoe
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hφγ)
  rwa [hvel] at hd

private lemma hasDerivAt_coe_comp_sphereGreatCircle_zero_of_norm_eq_one
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (p : sphere (0 : E) 1) {v : TangentSpace (𝓡 n) p} (hv : ‖v‖ = 1) :
    ∃ (u : sphere (0 : E) 1) (hpu : inner ℝ (p : E) (u : E) = 0),
      HasDerivAt (fun r ↦ (φ (TauCeti.sphereGreatCircle p u hpu r) : E))
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ p)
          (mfderiv (𝓡 n) (𝓡 n) φ p v)) 0 := by
  let u : sphere (0 : E) 1 :=
    ⟨mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v,
      mem_sphere_zero_iff_norm.mpr (by rw [← TauCeti.norm_tangentSpace_sphere, hv])⟩
  have hpu : inner ℝ (p : E) (u : E) = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p v
  refine ⟨u, hpu, ?_⟩
  let γ := TauCeti.sphereGreatCircle p u hpu
  have h0 : γ 0 = p := TauCeti.sphereGreatCircle_zero p u hpu
  have htr_id {x y : sphere (0 : E) 1} (h : x = y) (z : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) y (h ▸ z) =
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x z := by
    subst h
    rfl
  have htr_φ {x y : sphere (0 : E) 1} (h : x = y) (z : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y (h ▸ z)) =
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x z) := by
    subst h
    rfl
  have hvel_coe : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ 0)
      (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0) = (u : E) := by
    simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using
      TauCeti.mvfderiv_coe_curveVelocity_sphereGreatCircle (n := n) p u hpu 0
  have hvel_eq : (h0 ▸ TauCeti.Manifold.curveVelocity (𝓡 n) γ 0) = v := by
    apply injective_mvfderiv_subtypeVal_sphere p
    exact (htr_id h0 _).trans hvel_coe
  have hd := hasDerivAt_coe_comp_sphereGreatCircle hφ p u hpu 0
  rwa [← htr_φ h0 (TauCeti.Manifold.curveVelocity (𝓡 n) γ 0), hvel_eq] at hd

private lemma surjective_of_mfderiv_inner_eq (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    Function.Surjective φ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  intro q₀
  let F : sphere (0 : E) 1 → ℝ := fun p ↦ inner ℝ (φ p : E) (q₀ : E)
  have hF_cont : Continuous F :=
    (continuous_subtype_val.comp hφ.continuous).inner continuous_const
  obtain ⟨p₀, -, hp₀_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨q₀, Set.mem_univ q₀⟩ hF_cont.continuousOn
  have horth_v : ∀ v : TangentSpace (𝓡 n) p₀,
      inner ℝ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ p₀)
        (mfderiv (𝓡 n) (𝓡 n) φ p₀ v)) (q₀ : E) = 0 := by
    intro v
    by_cases hv0 : v = 0
    · simp only [hv0, map_zero, inner_zero_left]
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    let v₁ : TangentSpace (𝓡 n) p₀ := ‖v‖⁻¹ • v
    have hv₁_norm : ‖v₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm]
    obtain ⟨u, hpu, hd⟩ := hasDerivAt_coe_comp_sphereGreatCircle_zero_of_norm_eq_one hφ p₀ hv₁_norm
    let γ := TauCeti.sphereGreatCircle p₀ u hpu
    have h0 : γ 0 = p₀ := TauCeti.sphereGreatCircle_zero p₀ u hpu
    have hd_inner : HasDerivAt (fun r ↦ F (γ r))
        (inner ℝ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ p₀)
          (mfderiv (𝓡 n) (𝓡 n) φ p₀ v₁)) (q₀ : E)) 0 := by
      simpa only [F, inner_zero_right, zero_add] using
        hd.inner ℝ (hasDerivAt_const (0 : ℝ) (q₀ : E))
    have hloc : IsLocalMax (fun r ↦ F (γ r)) 0 :=
      Filter.Eventually.of_forall fun r ↦ by
        simpa only [h0] using isMaxOn_iff.mp hp₀_max (γ r) (Set.mem_univ (γ r))
    have hzero₁ := hloc.hasDerivAt_eq_zero hd_inner
    have hv_eq : v = ‖v‖ • v₁ := (smul_inv_smul₀ hv_norm v).symm
    rw [hv_eq, map_smul, map_smul, real_inner_smul_left, hzero₁, mul_zero]
  have horth_w : ∀ w : TangentSpace (𝓡 n) (φ p₀),
      inner ℝ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ p₀) w) (q₀ : E) = 0 := by
    intro w
    obtain ⟨v, rfl⟩ := surjective_mfderiv_of_inner_eq hdφ p₀ w
    exact horth_v v
  have hmem_orth : (q₀ : E) ∈ (ℝ ∙ (φ p₀ : E))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨w, hw⟩ := (TauCeti.sphereTangentEquiv (n := n) (φ p₀)).surjective ⟨y, hy⟩
    have hw_coe : (TauCeti.sphereTangentEquiv (n := n) (φ p₀) w : E) = y := congrArg Subtype.val hw
    rw [TauCeti.coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply] at hw_coe
    rw [← hw_coe]
    exact horth_w w
  rw [(ℝ ∙ (φ p₀ : E)).orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem_orth
  obtain ⟨c, hc⟩ := hmem_orth
  have hc_abs : |c| = 1 := by
    have hnorm := congrArg norm hc
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (φ p₀), mul_one,
      norm_eq_of_mem_sphere q₀] at hnorm
    exact hnorm
  rcases abs_eq (zero_le_one' ℝ) |>.mp hc_abs with rfl | rfl
  · refine ⟨p₀, Subtype.ext ?_⟩
    simpa only [one_smul] using hc
  · exfalso
    have hq₀_eq : (q₀ : E) = -(φ p₀ : E) := by
      simpa only [neg_one_smul] using hc.symm
    have hmax_val : F p₀ = -1 := by
      simp only [F, hq₀_eq, inner_neg_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (φ p₀), one_pow]
    have hconst : ∀ p : sphere (0 : E) 1, φ p = φ p₀ := by
      intro p
      have hle : F p ≤ -1 := hmax_val ▸ isMaxOn_iff.mp hp₀_max p (Set.mem_univ p)
      have hge_one : 1 ≤ inner ℝ (φ p : E) (φ p₀ : E) := by
        simp only [F, hq₀_eq, inner_neg_right] at hle
        linarith
      have hsub_sq : ‖(φ p : E) - (φ p₀ : E)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere (φ p), norm_eq_of_mem_sphere (φ p₀)]
        linarith
      have hsub_zero : ‖(φ p : E) - (φ p₀ : E)‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _))
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hsub_zero))
    have hφ_eq : φ = fun _ ↦ φ p₀ := funext hconst
    have hdim_pos : 0 < finrank ℝ (TangentSpace (𝓡 n) p₀) := by
      have hfin : finrank ℝ (TangentSpace (𝓡 n) p₀) = n := finrank_euclideanSpace_fin
      omega
    have : Nontrivial (TangentSpace (𝓡 n) p₀) := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 n) p₀)
    have hmf_zero : mfderiv (𝓡 n) (𝓡 n) φ p₀ v = 0 := by
      rw [hφ_eq, mfderiv_const, zero_apply]
    have hv_zero : inner ℝ v v = 0 := by
      rw [← hdφ p₀ v v, hmf_zero, inner_zero_left]
    exact hv (inner_self_eq_zero.mp hv_zero)

private lemma exists_sphereGreatCircle_arccos (hn : 1 ≤ n)
    (p q : sphere (0 : E) 1) :
    ∃ (u : sphere (0 : E) 1) (hpu : inner ℝ (p : E) (u : E) = 0),
      TauCeti.sphereGreatCircle p u hpu (Real.arccos (inner ℝ (p : E) (q : E))) = q := by
  let c : ℝ := inner ℝ (p : E) (q : E)
  have hc_abs : |c| ≤ 1 := by
    simpa only [c, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one] using
      abs_real_inner_le_norm (p : E) (q : E)
  rcases abs_le.mp hc_abs with ⟨hc_lo, hc_hi⟩
  have hcosL : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_lo hc_hi
  have hsinL : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  let w : E := (q : E) - c • (p : E)
  have hpw : inner ℝ (p : E) w = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, c,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, mul_one, sub_self]
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere q,
      norm_eq_of_mem_sphere p, mul_one, sq_abs, real_inner_smul_right,
      real_inner_comm (p : E) (q : E)]
    dsimp only [c]
    ring
  have hw_norm : ‖w‖ = Real.sin (Real.arccos c) := by
    rw [hsinL, ← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  by_cases hw0 : w = 0
  · let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere p)
    let u₀ := b ⟨0, hn⟩
    let u : sphere (0 : E) 1 := ⟨(u₀ : E), mem_sphere_zero_iff_norm.mpr (by
      rw [Submodule.norm_coe, b.orthonormal.1 ⟨0, hn⟩])⟩
    have hpu : inner ℝ (p : E) (u : E) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u₀.2
    refine ⟨u, hpu, Subtype.ext ?_⟩
    have hsin0 : Real.sin (Real.arccos c) = 0 := by
      rw [← hw_norm, hw0, norm_zero]
    have hq_eq : (q : E) = c • (p : E) := sub_eq_zero.mp hw0
    rw [TauCeti.coe_sphereGreatCircle]
    change Real.cos (Real.arccos c) • (p : E) + Real.sin (Real.arccos c) • (u : E) = (q : E)
    rw [hcosL, hsin0, zero_smul, add_zero, hq_eq]
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    let u : sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwn])⟩
    have hpu : inner ℝ (p : E) (u : E) = 0 := by
      simp only [u, real_inner_smul_right, hpw, mul_zero]
    refine ⟨u, hpu, Subtype.ext ?_⟩
    rw [TauCeti.coe_sphereGreatCircle]
    change Real.cos (Real.arccos c) • (p : E) + Real.sin (Real.arccos c) • (u : E) = (q : E)
    simp only [u, hcosL, ← hw_norm, smul_inv_smul₀ hwn, w, add_sub_cancel]

private lemma dist_comp_le_of_mfderiv_inner_eq (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w)
    (p q : sphere (0 : E) 1) :
    dist (φ p) (φ q) ≤ dist p q := by
  obtain ⟨u, hpu, hγL⟩ := exists_sphereGreatCircle_arccos hn p q
  let γ := TauCeti.sphereGreatCircle p u hpu
  let L : ℝ := Real.arccos (inner ℝ (p : E) (q : E))
  let g : ℝ → E := fun t ↦ (φ (γ t) : E)
  let g' : ℝ → E := fun t ↦
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (φ (γ t))
      (mfderiv (𝓡 n) (𝓡 n) φ (γ t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t))
  have hg_norm : ∀ t, ‖g t‖ = 1 := fun t ↦ norm_eq_of_mem_sphere (φ (γ t))
  have hg'_norm : ∀ t, ‖g' t‖ = 1 := fun t ↦ by
    simp only [g', γ, ← TauCeti.norm_tangentSpace_sphere, norm_mfderiv_sphere_eq hdφ,
      TauCeti.norm_curveVelocity_sphereGreatCircle]
  have horth : ∀ t, inner ℝ (g t) (g' t) = 0 := fun t ↦
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (φ (γ t)) _
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    hasDerivAt_coe_comp_sphereGreatCircle hφ p u hpu t
  have hcos_le := inner_le_of_hasDerivAt_unit_orthogonal (L := L) hg_norm hg'_norm horth hg_deriv
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hc_abs : |inner ℝ (p : E) (q : E)| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one] using
      abs_real_inner_le_norm (p : E) (q : E)
  rcases abs_le.mp hc_abs with ⟨hc_lo, hc_hi⟩
  have hinner_le : inner ℝ (p : E) (q : E) ≤ inner ℝ (φ p : E) (φ q : E) := by
    have h0 : γ 0 = p := TauCeti.sphereGreatCircle_zero p u hpu
    have hL : γ L = q := hγL
    dsimp only [g] at hcos_le
    rw [h0, hL, Real.cos_arccos hc_lo hc_hi, real_inner_comm (φ p : E) (φ q : E)] at hcos_le
    exact hcos_le
  have hsq_le : dist (φ p) (φ q) ^ 2 ≤ dist p q ^ 2 := by
    simp only [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      norm_eq_of_mem_sphere (φ p), norm_eq_of_mem_sphere (φ q),
      norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q]
    linarith
  nlinarith [dist_nonneg (x := φ p) (y := φ q), dist_nonneg (x := p) (y := q)]

/-- `Lema 1.1` / Lemma 1.1 (TeX label `pres_angulo`, `Isometry_in_sphere.tex:73-75`): let `E` be an
`(n + 1)`-dimensional real inner product space with `1 ≤ n` (making explicit the paper's
`ℕ = {1, 2, ...}` and connected-sphere convention). Every differentiable self-map `φ` of the unit
sphere `Metric.sphere (0 : E) 1` whose differential preserves the round Riemannian inner product on
every tangent space preserves the ambient inner product globally. -/
theorem preservesInner_of_mfderiv_inner_eq_of_finrank (hn : 1 ≤ n)
    {φ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    PreservesInner ℝ φ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hiso : Isometry φ :=
    isometry_of_surjective_of_dist_le_of_compactSpace
      (surjective_of_mfderiv_inner_eq hn hφ hdφ)
      (dist_comp_le_of_mfderiv_inner_eq hn hφ hdφ)
  rw [preservesInner_iff]
  intro p q
  have hdist : ‖(φ p : E) - (φ q : E)‖ ^ 2 = ‖(p : E) - (q : E)‖ ^ 2 := by
    have hd := hiso.dist_eq p q
    simp only [Subtype.dist_eq, dist_eq_norm] at hd
    rw [hd]
  rw [norm_sub_sq_real, norm_sub_sq_real,
    norm_eq_of_mem_sphere (φ p), norm_eq_of_mem_sphere (φ q),
    norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q] at hdist
  linarith

end GeneralSphere

section EuclideanSphere

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- `Lema 1.1` / Lemma 1.1 (TeX label `pres_angulo`, `Isometry_in_sphere.tex:73-75`): every
differentiable self-map `φ` of the `n`-dimensional Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` (`1 ≤ n`) whose differential preserves the
round Riemannian inner product on every tangent space preserves the ambient inner product
globally. -/
theorem preservesInner_of_mfderiv_inner_eq {n : ℕ} (hn : 1 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hφ : MDifferentiable (𝓡 n) (𝓡 n) φ)
    (hdφ : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v w : TangentSpace (𝓡 n) p),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w) :
    PreservesInner ℝ φ :=
  preservesInner_of_mfderiv_inner_eq_of_finrank hn hφ hdφ

/-- On the `0`-dimensional unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, there
exists a differentiable self-map whose differential preserves the round inner product on every
tangent space, yet which does not preserve the ambient inner product. This shows that the dimension
bound `1 ≤ n` in `preservesInner_of_mfderiv_inner_eq` is sharp. -/
theorem exists_mdifferentiable_sphere_zero_mfderiv_inner_eq_not_preservesInner :
    ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      MDifferentiable (𝓡 0) (𝓡 0) φ ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (v w : TangentSpace (𝓡 0) p),
        inner ℝ (mfderiv (𝓡 0) (𝓡 0) φ p v) (mfderiv (𝓡 0) (𝓡 0) φ p w) = inner ℝ v w) ∧
      ¬ PreservesInner ℝ φ := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨fun _ ↦ e₀, mdifferentiable_const, fun p v w ↦ ?_, not_preservesInner_const_unitSphere e₀⟩
  have hsub : Subsingleton (TangentSpace (𝓡 0) p) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  rw [hsub.elim v 0, map_zero, inner_zero_left, inner_zero_left]

end EuclideanSphere

section LinearIsometrySphere

open Metric Module

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
  [Fact (finrank ℝ F = m + 1)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- Restricting a linear isometry `ι : F →ₗᵢ[ℝ] E` between finite-dimensional real inner product
spaces to their unit spheres yields a differentiable map of manifolds. -/
theorem mdifferentiable_unitSphereMap (ι : F →ₗᵢ[ℝ] E) :
    MDifferentiable (𝓡 m) (𝓡 n) ι.unitSphereMap :=
  (ι.isSmoothEmbedding_unitSphereMap (m := m) (n := n) (k := 1)).contMDiff.mdifferentiable
    one_ne_zero

/-- The manifold differential of `ι.unitSphereMap` preserves the round Riemannian inner product on
every tangent space. -/
theorem inner_mfderiv_unitSphereMap (ι : F →ₗᵢ[ℝ] E)
    (p : sphere (0 : F) 1) (v w : TangentSpace (𝓡 m) p) :
    inner ℝ (mfderiv (𝓡 m) (𝓡 n) ι.unitSphereMap p v)
      (mfderiv (𝓡 m) (𝓡 n) ι.unitSphereMap p w) = inner ℝ v w := by
  have hpush (u : TangentSpace (𝓡 m) p) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (ι.unitSphereMap p)
          (mfderiv (𝓡 m) (𝓡 n) ι.unitSphereMap p u) =
        ι (mvfderiv (𝓡 m) ((↑) : sphere (0 : F) 1 → F) p u) := by
    have hcoeE : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E)
        (ι.unitSphereMap p) :=
      (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
    have hcoeF : MDifferentiableAt (𝓡 m) 𝓘(ℝ, F) ((↑) : sphere (0 : F) 1 → F) p :=
      (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
    have hι : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι.toContinuousLinearMap (p : F) :=
      ι.toContinuousLinearMap.differentiableAt.mdifferentiableAt
    have hcomp_eq : (((↑) : sphere (0 : E) 1 → E) ∘ ι.unitSphereMap) =
        (ι.toContinuousLinearMap ∘ ((↑) : sphere (0 : F) 1 → F)) :=
      funext fun x ↦ ι.coe_unitSphereMap_apply x
    rw [← mvfderiv_comp_apply p hcoeE (mdifferentiable_unitSphereMap ι p) u, hcomp_eq,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp p hι hcoeF, ContinuousLinearMap.comp_apply,
      mfderiv_eq_fderiv, ι.toContinuousLinearMap.fderiv, ← mvfderiv_apply_eq_mfderiv_apply]
    rfl
  rw [TauCeti.inner_tangentSpace_sphere, hpush v, hpush w, ι.inner_map_map,
    ← TauCeti.inner_tangentSpace_sphere]

end LinearIsometrySphere

section EuclideanWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- On the Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, the
antipodal map provides a concrete non-identity differentiable self-map whose differential preserves
the round inner product on every tangent space. -/
theorem exists_ne_id_mdifferentiable_sphere_mfderiv_inner_eq (n : ℕ) :
    ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      φ ≠ id ∧
      MDifferentiable (𝓡 n) (𝓡 n) φ ∧
      ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (v w : TangentSpace (𝓡 n) p),
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) φ p v) (mfderiv (𝓡 n) (𝓡 n) φ p w) = inner ℝ v w := by
  let ι : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (IsLinearIsometry.neg (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (n + 1)))).toLinearIsometry
  refine ⟨ι.unitSphereMap, ?_, mdifferentiable_unitSphereMap ι, inner_mfderiv_unitSphereMap ι⟩
  intro h
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have heq : (ι.unitSphereMap e₀ : EuclideanSpace ℝ (Fin (n + 1))) = e₀ :=
    congrArg Subtype.val (congrFun h e₀)
  rw [ι.coe_unitSphereMap_apply] at heq
  have h0 : (-1 : ℝ) = 1 := by
    simpa [ι, e₀, IsLinearIsometry.coe_toLinearIsometry] using
      congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) heq
  linarith

end EuclideanWitness

end Papers.arxiv_1109_2866
