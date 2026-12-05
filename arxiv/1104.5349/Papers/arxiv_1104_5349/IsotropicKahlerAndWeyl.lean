module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.Norden.HolomorphicCurvature
public import Papers.arxiv_1104_5349.SolvableGroupModel

import Mathlib.Data.List.TFAE
import Papers.arxiv_1104_5349.SolvableGroupCurvature

/-!
# Characteristic 2-Planes, Holomorphic Curvature, Weyl Tensor, and Isotropic Kähler Equivalence

Formalizes the second half of Section 3 (lines 414–460) of Marta Teofilova, *Lie groups as
four-dimensional special complex manifolds with Norden metric* (`arXiv:1104.5349v1`,
`https://arxiv.org/abs/1104.5349`), on the connected 4-dimensional solvable Lie group family
`(TeofilovaGroup lam mu, teofilovaNordenStructure lam mu)`:

1. Characteristic totally real `2`-planes (`α₁₂, α₁₄, α₂₃, α₃₄`) and holomorphic `2`-planes
   (`α₁₃, α₂₄`), together with their sectional curvatures `k(α₁₃) = k(α₂₄) = -(λ² - μ²)`.
2. Sharp analysis of constant holomorphic sectional curvature: both characteristic holomorphic
   `2`-planes have equal point-independent curvature `-(λ² - μ²)` for all `λ, μ ∈ ℝ`, whereas
   pointwise constant holomorphic sectional curvature across *all* non-degenerate holomorphic
   `2`-planes holds if and only if `λ = 0 ∧ μ = 0` (witnessed by `(λ, μ) = (1, 0)` at `u = X₁ + X₂`
   where `k(u, J u) = -2 ≠ -1`).
3. Closed-form Weyl conformal curvature tensor components in the left-invariant frame.
4. Six-way equivalence between isotropic Kählerity (`‖∇J‖² = 0`), `|λ| = |μ|`, scalar flatness
   (`τ = 0`), vanishing sectional curvature on the characteristic holomorphic `2`-planes,
   conformal flatness (`W = 0`), and `R = (1/2) ψ₁(ρ)`, together with the sharp characterization
   of identically zero holomorphic sectional curvature across all non-degenerate holomorphic
   `2`-planes (`λ = 0 ∧ μ = 0`) and the non-Kähler isotropic Kähler witness `(λ, μ) = (1, 1)` where
   `k(2 X₁ + X₄, J(2 X₁ + X₄)) = 16 / 3 ≠ 0`.

## Main declarations

- **Characteristic `2`-planes**: `teofilova_isTotallyRealPair_01`..`23`,
  `teofilova_isNonDegeneratePlane_01`..`23`, `teofilova_isHolomorphicPlane_02`, `_13`,
  `teofilova_isNonDegeneratePlane_02`, `_13`, `teofilova_sectionalCurv_02`, `_13`.
- **Holomorphic sectional curvature**: `teofilova_characteristic_holomorphic_sectionalCurv`,
  `teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff`,
  `teofilova_exists_constHolomorphicSectionalCurv_iff`,
  `teofilova_not_constHolomorphicSectionalCurv_one_zero`.
- **Weyl conformal tensor**: `teofilovaWeylCoeff`, `teofilova_weylTensor_frameField`,
  `teofilova_weylTensor_frame`, `teofilova_weylTensor_0110`..`teofilova_weylTensor_0312`,
  `teofilova_weylTensor_essential_components`.
- **Isotropic Kähler equivalence**: `teofilova_isIsotropicKahler_iff_abs_eq`,
  `teofilova_scalarCurv_eq_zero_iff_abs_eq`,
  `teofilova_characteristic_holomorphicSectionalCurv_eq_zero_iff_abs_eq`,
  `teofilova_weylTensor_eq_zero_iff_abs_eq`, `teofilova_curv_eq_half_psi1_ricci_iff_abs_eq`,
  `teofilova_isotropicKahler_tfae`, `teofilova_forall_holomorphicSectionalCurv_eq_zero_iff`,
  `teofilova_isotropicKahler_one_one_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:1104.5349v1`, Section 3, lines 414–460):
  characteristic `2`-planes and `(3.13)` (`teofilova_sectionalCurv_02`, `_13`), Theorem 3.2
  (`teofilova_characteristic_holomorphic_sectionalCurv`,
  `teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff`), `(3.14)`
  (`teofilovaWeylCoeff`, `teofilova_weylTensor_frame`, `teofilova_weylTensor_essential_components`),
  and Theorem 3.3 (`teofilova_isotropicKahler_tfae`,
  `teofilova_forall_holomorphicSectionalCurv_eq_zero_iff`).

## Formalization notes

1. **Theorem 3.2 (`main.tex`, lines 424–427)**: Equation `(3.13)` proves that the two basis
   holomorphic `2`-planes `α₁₃ = span{X₁, X₃}` and `α₂₄ = span{X₂, X₄}` have equal constant
   sectional curvature `-(λ² - μ²)` (`teofilova_characteristic_holomorphic_sectionalCurv`). Across
   *all* non-degenerate holomorphic `2`-planes in `T_x G`, however, `(G, J, g)` has pointwise
   constant holomorphic sectional curvature if and only if `λ = 0 ∧ μ = 0`
   (`teofilova_exists_constHolomorphicSectionalCurv_iff`); at `(λ, μ) = (1, 0)` and `u = X₁ + X₂`,
   `k(u, J u) = -2 ≠ -1` (`teofilova_not_constHolomorphicSectionalCurv_one_zero`).
2. **Theorem 3.3(iv) (`main.tex`, line 451)**: Conditions (i), (ii), (iii), vanishing sectional
   curvature on the characteristic holomorphic `2`-planes `α₁₃, α₂₄`, (v), and (vi) are mutually
   equivalent for all `λ, μ ∈ ℝ` (`teofilova_isotropicKahler_tfae`), whereas vanishing of
   holomorphic sectional curvature on *all* non-degenerate holomorphic `2`-planes holds if and only
   if `λ = 0 ∧ μ = 0` (`teofilova_forall_holomorphicSectionalCurv_eq_zero_iff`); at
   `(λ, μ) = (1, 1)` with `u = 2 X₁ + X₄`, `(G, J, g)` is isotropic Kähler (`τ = 0`, `W = 0`),
   yet `k(u, J u) = 16 / 3 ≠ 0` (`teofilova_isotropicKahler_one_one_counterexample`).
-/

public section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1104_5349

/-! ### 1. Private Frame Evaluation Helpers -/

section PrivateEval

private lemma J_teofilovaFrame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i : Fin 4) :
    (teofilovaNordenStructure lam mu).J x (teofilovaFrame lam mu i x) =
      jSign i • teofilovaFrame lam mu (jIdx i) x := by
  rw [teofilovaNordenStructure_def, teofilovaFrame_apply, teofilovaFrame_apply,
    lieGroupNordenStructure_J_frameField]

private lemma metric_teofilovaFrame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).metric x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x) =
      if i = j then nordenSign i else 0 := by
  rw [teofilovaNordenStructure_def, teofilovaFrame_apply, teofilovaFrame_apply,
    lieGroupNordenStructure_metric_frameField]

private lemma planeDisc_teofilovaFrame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).metric.planeDisc x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x) =
      if i = j then 0 else nordenSign i * nordenSign j := by
  rw [ContMDiffNondegenerateMetric.planeDisc_def, metric_teofilovaFrame, metric_teofilovaFrame,
    metric_teofilovaFrame]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]; ring
  · simp [h]

private def nSignZ : Fin 4 → ℤ := ![1, 1, -1, -1]
private def jIdxZ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private def jSignZ : Fin 4 → ℤ := ![1, 1, -1, -1]

private lemma nordenSign_eq_nSignZ (i : Fin 4) : nordenSign i = (nSignZ i : ℝ) := by
  fin_cases i <;> simp [nSignZ]

private lemma jIdx_eq_jIdxZ (i : Fin 4) : jIdx i = jIdxZ i := by
  fin_cases i <;> simp [jIdxZ]

private lemma jSign_eq_jSignZ (i : Fin 4) : jSign i = (jSignZ i : ℝ) := by
  fin_cases i <;> simp [jSignZ]

private def curvSgnZ (a b : Fin 4) : ℤ :=
  if a = b then 0 else if a < b then 1 else -1

private def curvIdxZ (a b : Fin 4) : Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] a b

private def curvMatLL : Fin 6 → Fin 6 → ℤ :=
  ![![2, 0, 0, 0, 0, 0], ![0, -1, 1, -1, -1, 0], ![0, 1, -1, -1, -1, 0],
    ![0, -1, -1, -1, 1, 0], ![0, -1, -1, 1, -1, 0], ![0, 0, 0, 0, 0, -2]]

private def curvMatMM : Fin 6 → Fin 6 → ℤ :=
  ![![2, 0, 0, 0, 0, 0], ![0, 1, 1, -1, 1, 0], ![0, 1, 1, 1, -1, 0],
    ![0, -1, 1, 1, 1, 0], ![0, 1, -1, 1, 1, 0], ![0, 0, 0, 0, 0, -2]]

private def curvMatLM : Fin 6 → Fin 6 → ℤ :=
  ![![0, -2, -2, 2, 2, 0], ![-2, 0, 0, 0, 0, -2], ![-2, 0, 0, 0, 0, 2],
    ![2, 0, 0, 0, 0, -2], ![2, 0, 0, 0, 0, 2], ![0, -2, 2, -2, 2, 0]]

private def curvLL (i j k s : Fin 4) : ℤ :=
  curvSgnZ i j * curvSgnZ k s * curvMatLL (curvIdxZ i j) (curvIdxZ k s)

private def curvMM (i j k s : Fin 4) : ℤ :=
  curvSgnZ i j * curvSgnZ k s * curvMatMM (curvIdxZ i j) (curvIdxZ k s)

private def curvLM (i j k s : Fin 4) : ℤ :=
  curvSgnZ i j * curvSgnZ k s * curvMatLM (curvIdxZ i j) (curvIdxZ k s)

private lemma curv_frame_eq (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).curv x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x)
        (teofilovaFrame lam mu k x) (teofilovaFrame lam mu s x) =
      lam ^ 2 * (curvLL i j k s : ℝ) + lam * mu * (curvLM i j k s : ℝ) +
        mu ^ 2 * (curvMM i j k s : ℝ) := by
  rw [teofilova_curv_frame, teofilovaCurvVal_def]
  simp only [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ, curvMatLL, curvMatLM, curvMatMM]

private lemma curv_frameField_eq (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).curv x
        (frameField (teofilovaBasis lam mu) i x) (frameField (teofilovaBasis lam mu) j x)
        (frameField (teofilovaBasis lam mu) k x) (frameField (teofilovaBasis lam mu) s x) =
      lam ^ 2 * (curvLL i j k s : ℝ) + lam * mu * (curvLM i j k s : ℝ) +
        mu ^ 2 * (curvMM i j k s : ℝ) := by
  simp only [← teofilovaFrame_apply]
  exact curv_frame_eq lam mu x i j k s

private def ricLL : Fin 4 → Fin 4 → ℤ :=
  ![![-4, -2, 0, 0], ![-2, -4, 0, 0], ![0, 0, 0, -2], ![0, 0, -2, 0]]

private def ricMM : Fin 4 → Fin 4 → ℤ :=
  ![![0, -2, 0, 0], ![-2, 0, 0, 0], ![0, 0, -4, -2], ![0, 0, -2, -4]]

private def ricLM : Fin 4 → Fin 4 → ℤ :=
  ![![0, 0, 4, 4], ![0, 0, 4, 4], ![4, 4, 0, 0], ![4, 4, 0, 0]]

private lemma ricci_frame_eq (lam mu : ℝ) (x : TeofilovaGroup lam mu) (j k : Fin 4) :
    (teofilovaNordenStructure lam mu).ricci x
        (teofilovaFrame lam mu j x) (teofilovaFrame lam mu k x) =
      lam ^ 2 * (ricLL j k : ℝ) + lam * mu * (ricLM j k : ℝ) +
        mu ^ 2 * (ricMM j k : ℝ) := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_def]
  simp only [ricLL, ricLM, ricMM]

private lemma abs_eq_iff_sq_sub_eq_zero (lam mu : ℝ) :
    |lam| = |mu| ↔ lam ^ 2 - mu ^ 2 = 0 := by
  rw [← sq_eq_sq_iff_abs_eq_abs, sub_eq_zero]

private def djelepovZ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ) (u v w z : Fin 4) : ℤ :=
  let su := jSignZ u; let sv := jSignZ v; let sw := jSignZ w; let sz := jSignZ z
  let Ju := jIdxZ u; let Jv := jIdxZ v; let Jw := jIdxZ w; let Jz := jIdxZ z
  3 * (T u v w z + sw * sz * T u v Jw Jz + su * sv * T Ju Jv w z +
      su * sv * sw * sz * T Ju Jv Jw Jz) -
    sv * sw * T Jv Jw u z + su * sw * T Ju Jw v z -
    su * sz * T v w Ju Jz + sv * sz * T u w Jv Jz -
    su * sz * T Ju w v Jz + sv * sz * T Jv w u Jz -
    sw * sv * T u Jw Jv z + sw * su * T v Jw Ju z

private lemma djelepovLHS_frame_eq (lam mu : ℝ) (x : TeofilovaGroup lam mu) (u v w z : Fin 4) :
    (teofilovaNordenStructure lam mu).djelepovLHS x ((teofilovaNordenStructure lam mu).curv x)
        (teofilovaFrame lam mu u x) (teofilovaFrame lam mu v x)
        (teofilovaFrame lam mu w x) (teofilovaFrame lam mu z x) =
      lam ^ 2 * (djelepovZ curvLL u v w z : ℝ) + lam * mu * (djelepovZ curvLM u v w z : ℝ) +
        mu ^ 2 * (djelepovZ curvMM u v w z : ℝ) := by
  rw [Manifold.NordenStructure.djelepovLHS_def]
  simp only [J_teofilovaFrame, jSign_eq_jSignZ, jIdx_eq_jIdxZ, map_smul, LinearMap.smul_apply,
    smul_eq_mul, curv_frame_eq, djelepovZ]
  push_cast; ring

private def curvTwoCombZ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ)
    (a b c d : ℤ) (e₀ e₁ f₀ f₁ : Fin 4) : ℤ :=
  a ^ 2 * c ^ 2 * T e₀ f₀ f₀ e₀ +
  a ^ 2 * c * d * (T e₀ f₀ f₁ e₀ + T e₀ f₁ f₀ e₀) +
  a ^ 2 * d ^ 2 * T e₀ f₁ f₁ e₀ +
  a * b * c ^ 2 * (T e₀ f₀ f₀ e₁ + T e₁ f₀ f₀ e₀) +
  a * b * c * d * (T e₀ f₀ f₁ e₁ + T e₀ f₁ f₀ e₁ + T e₁ f₀ f₁ e₀ + T e₁ f₁ f₀ e₀) +
  a * b * d ^ 2 * (T e₀ f₁ f₁ e₁ + T e₁ f₁ f₁ e₀) +
  b ^ 2 * c ^ 2 * T e₁ f₀ f₀ e₁ +
  b ^ 2 * c * d * (T e₁ f₀ f₁ e₁ + T e₁ f₁ f₀ e₁) +
  b ^ 2 * d ^ 2 * T e₁ f₁ f₁ e₁

private lemma curv_two_comb_frame (lam mu : ℝ) (x : TeofilovaGroup lam mu)
    (a b c d : ℤ) (e₀ e₁ f₀ f₁ : Fin 4) :
    (teofilovaNordenStructure lam mu).curv x
        ((a : ℝ) • teofilovaFrame lam mu e₀ x + (b : ℝ) • teofilovaFrame lam mu e₁ x)
        ((c : ℝ) • teofilovaFrame lam mu f₀ x + (d : ℝ) • teofilovaFrame lam mu f₁ x)
        ((c : ℝ) • teofilovaFrame lam mu f₀ x + (d : ℝ) • teofilovaFrame lam mu f₁ x)
        ((a : ℝ) • teofilovaFrame lam mu e₀ x + (b : ℝ) • teofilovaFrame lam mu e₁ x) =
      lam ^ 2 * (curvTwoCombZ curvLL a b c d e₀ e₁ f₀ f₁ : ℝ) +
        lam * mu * (curvTwoCombZ curvLM a b c d e₀ e₁ f₀ f₁ : ℝ) +
        mu ^ 2 * (curvTwoCombZ curvMM a b c d e₀ e₁ f₀ f₁ : ℝ) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    curv_frame_eq, curvTwoCombZ]
  push_cast; ring

end PrivateEval

/-! ### 2. Characteristic Totally Real and Holomorphic `2`-Planes -/

/-- Every pair of distinct frame vectors `(Xᵢ(x), Xⱼ(x))` spans a non-degenerate `2`-plane on
`TeofilovaGroup lam mu`. -/
theorem teofilova_isNonDegeneratePlane_of_ne (lam mu : ℝ) (x : TeofilovaGroup lam mu)
    {i j : Fin 4} (h : i ≠ j) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x) := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, planeDisc_teofilovaFrame]
  fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Non-degeneracy of the characteristic `2`-plane `α₁₂ = span{X₀, X₁}`. -/
theorem teofilova_isNonDegeneratePlane_01 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- Non-degeneracy of the characteristic `2`-plane `α₁₄ = span{X₀, X₃}`. -/
theorem teofilova_isNonDegeneratePlane_03 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- Non-degeneracy of the characteristic `2`-plane `α₂₃ = span{X₁, X₂}`. -/
theorem teofilova_isNonDegeneratePlane_12 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- Non-degeneracy of the characteristic `2`-plane `α₃₄ = span{X₂, X₃}`. -/
theorem teofilova_isNonDegeneratePlane_23 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- Non-degeneracy of the characteristic holomorphic `2`-plane `α₁₃ = span{X₀, X₂}`. -/
theorem teofilova_isNonDegeneratePlane_02 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- Non-degeneracy of the characteristic holomorphic `2`-plane `α₂₄ = span{X₁, X₃}`. -/
theorem teofilova_isNonDegeneratePlane_13 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).metric.IsNonDegeneratePlane x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) :=
  teofilova_isNonDegeneratePlane_of_ne lam mu x (by decide)

/-- `(X₀(x), X₁(x))` is a totally real pair spanning the characteristic `2`-plane `α₁₂`. -/
theorem teofilova_isTotallyRealPair_01 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsTotallyRealPair x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) := by
  rw [Manifold.NordenStructure.isTotallyRealPair_iff, J_teofilovaFrame, J_teofilovaFrame]
  simp only [jSign_zero, jSign_one, jIdx_zero, jIdx_one, one_smul, metric_teofilovaFrame]
  norm_num

/-- `(X₀(x), X₃(x))` is a totally real pair spanning the characteristic `2`-plane `α₁₄`. -/
theorem teofilova_isTotallyRealPair_03 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsTotallyRealPair x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) := by
  rw [Manifold.NordenStructure.isTotallyRealPair_iff, J_teofilovaFrame, J_teofilovaFrame]
  simp only [jSign_zero, jSign_three, jIdx_zero, jIdx_three, one_smul, neg_one_smul, map_neg,
    metric_teofilovaFrame]
  norm_num

/-- `(X₁(x), X₂(x))` is a totally real pair spanning the characteristic `2`-plane `α₂₃`. -/
theorem teofilova_isTotallyRealPair_12 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsTotallyRealPair x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) := by
  rw [Manifold.NordenStructure.isTotallyRealPair_iff, J_teofilovaFrame, J_teofilovaFrame]
  simp only [jSign_one, jSign_two, jIdx_one, jIdx_two, one_smul, neg_one_smul, map_neg,
    metric_teofilovaFrame]
  norm_num

/-- `(X₂(x), X₃(x))` is a totally real pair spanning the characteristic `2`-plane `α₃₄`. -/
theorem teofilova_isTotallyRealPair_23 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsTotallyRealPair x
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) := by
  rw [Manifold.NordenStructure.isTotallyRealPair_iff, J_teofilovaFrame, J_teofilovaFrame]
  simp only [jSign_two, jSign_three, jIdx_two, jIdx_three, neg_one_smul, map_neg,
    metric_teofilovaFrame]
  norm_num

/-- `α₁₃ = span{X₀(x), X₂(x)}` is a holomorphic `2`-plane on `TeofilovaGroup lam mu`. -/
theorem teofilova_isHolomorphicPlane_02 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsHolomorphicPlane x
      (Submodule.span ℝ {teofilovaFrame lam mu 0 x, teofilovaFrame lam mu 2 x}) := by
  have hJ : (teofilovaNordenStructure lam mu).J x (teofilovaFrame lam mu 0 x) =
      teofilovaFrame lam mu 2 x := by
    rw [J_teofilovaFrame, jSign_zero, jIdx_zero, one_smul]
  rw [← hJ]
  exact (teofilovaNordenStructure lam mu).isNonDegenerateHolomorphic_self_J x
    (by rw [hJ]; exact teofilova_isNonDegeneratePlane_02 lam mu x)

/-- `α₂₄ = span{X₁(x), X₃(x)}` is a holomorphic `2`-plane on `TeofilovaGroup lam mu`. -/
theorem teofilova_isHolomorphicPlane_13 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).IsHolomorphicPlane x
      (Submodule.span ℝ {teofilovaFrame lam mu 1 x, teofilovaFrame lam mu 3 x}) := by
  have hJ : (teofilovaNordenStructure lam mu).J x (teofilovaFrame lam mu 1 x) =
      teofilovaFrame lam mu 3 x := by
    rw [J_teofilovaFrame, jSign_one, jIdx_one, one_smul]
  rw [← hJ]
  exact (teofilovaNordenStructure lam mu).isNonDegenerateHolomorphic_self_J x
    (by rw [hJ]; exact teofilova_isNonDegeneratePlane_13 lam mu x)

private lemma curvLL_0220 : curvLL 0 2 2 0 = 1 := by decide
private lemma curvLM_0220 : curvLM 0 2 2 0 = 0 := by decide
private lemma curvMM_0220 : curvMM 0 2 2 0 = -1 := by decide
private lemma curvLL_1331 : curvLL 1 3 3 1 = 1 := by decide
private lemma curvLM_1331 : curvLM 1 3 3 1 = 0 := by decide
private lemma curvMM_1331 : curvMM 1 3 3 1 = -1 := by decide

/-- Sectional curvature `k(α₁₃) = -(λ² - μ²)` of the first characteristic holomorphic `2`-plane. -/
theorem teofilova_sectionalCurv_02 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).sectionalCurv x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) =
      -(lam ^ 2 - mu ^ 2) := by
  rw [Manifold.NordenStructure.sectionalCurv_eq_div_pi1,
    Manifold.NordenStructure.pi1_apply_swap_mid, planeDisc_teofilovaFrame, curv_frame_eq,
    curvLL_0220, curvLM_0220, curvMM_0220]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, nordenSign_zero, nordenSign_two]
  norm_num; ring

/-- Sectional curvature `k(α₂₄) = -(λ² - μ²)` of the second characteristic holomorphic `2`-plane. -/
theorem teofilova_sectionalCurv_13 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).sectionalCurv x
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) =
      -(lam ^ 2 - mu ^ 2) := by
  rw [Manifold.NordenStructure.sectionalCurv_eq_div_pi1,
    Manifold.NordenStructure.pi1_apply_swap_mid, planeDisc_teofilovaFrame, curv_frame_eq,
    curvLL_1331, curvLM_1331, curvMM_1331]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, nordenSign_one, nordenSign_three]
  norm_num; ring

/-! ### 3. Holomorphic Curvature: Characteristic Planes, Sharpness, and `(1, 0)` Witness -/

/-- Both characteristic holomorphic `2`-planes `α₁₃` and `α₂₄` have equal, point-independent
sectional curvature `-(λ² - μ²)` for all `lam, mu : ℝ`. -/
theorem teofilova_characteristic_holomorphic_sectionalCurv (lam mu : ℝ)
    (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).sectionalCurv x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) = -(lam ^ 2 - mu ^ 2) ∧
      (teofilovaNordenStructure lam mu).sectionalCurv x
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) = -(lam ^ 2 - mu ^ 2) :=
  ⟨teofilova_sectionalCurv_02 lam mu x, teofilova_sectionalCurv_13 lam mu x⟩

private lemma curv_teofilova_zero_zero (x : TeofilovaGroup 0 0) :
    (teofilovaNordenStructure 0 0).curv x = 0 := by
  refine (frameBasisAt (teofilovaBasis 0 0) x).ext fun i ↦
    (frameBasisAt (teofilovaBasis 0 0) x).ext fun j ↦
      (frameBasisAt (teofilovaBasis 0 0) x).ext fun k ↦
        (frameBasisAt (teofilovaBasis 0 0) x).ext fun s ↦ ?_
  rw [frameBasisAt_apply, frameBasisAt_apply, frameBasisAt_apply, frameBasisAt_apply,
    curv_frameField_eq]
  simp

private lemma djelepov_0110_LL : djelepovZ curvLL 0 1 1 0 = 0 := by decide
private lemma djelepov_0110_LM : djelepovZ curvLM 0 1 1 0 = 0 := by decide
private lemma djelepov_0110_MM : djelepovZ curvMM 0 1 1 0 = 0 := by decide
private lemma djelepov_0120_LL : djelepovZ curvLL 0 1 2 0 = 0 := by decide
private lemma djelepov_0120_LM : djelepovZ curvLM 0 1 2 0 = 32 := by decide
private lemma djelepov_0120_MM : djelepovZ curvMM 0 1 2 0 = 0 := by decide

private lemma djelepovLHS_0110 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).djelepovLHS x ((teofilovaNordenStructure lam mu).curv x)
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x)
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 0 x) = 0 := by
  rw [djelepovLHS_frame_eq, djelepov_0110_LL, djelepov_0110_LM, djelepov_0110_MM]; norm_num

private lemma djelepovLHS_0120 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).djelepovLHS x ((teofilovaNordenStructure lam mu).curv x)
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x)
        (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 0 x) = 32 * lam * mu := by
  rw [djelepovLHS_frame_eq, djelepov_0120_LL, djelepov_0120_LM, djelepov_0120_MM]; norm_num; ring

/-- Sharp characterization of pointwise constant holomorphic sectional curvature `H₀` across all
non-degenerate holomorphic `2`-planes on `TeofilovaGroup lam mu`. -/
theorem teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff (lam mu : ℝ)
    (x : TeofilovaGroup lam mu) (H₀ : ℝ) :
    (teofilovaNordenStructure lam mu).HasPointwiseConstHolomorphicSectionalCurv x H₀ ↔
      lam = 0 ∧ mu = 0 ∧ H₀ = 0 := by
  constructor
  · intro h
    have hall := (Manifold.NordenStructure.hasPointwiseConstHolomorphicSectionalCurv_iff
      (teofilovaNordenStructure lam mu) x H₀).1 h
    have hJ0 : (teofilovaNordenStructure lam mu).J x (teofilovaFrame lam mu 0 x) =
        teofilovaFrame lam mu 2 x := by
      rw [J_teofilovaFrame, jSign_zero, jIdx_zero, one_smul]
    have hH_eq : -(lam ^ 2 - mu ^ 2) = H₀ := by
      have h0 := hall (teofilovaFrame lam mu 0 x)
        (by rw [hJ0]; exact teofilova_isNonDegeneratePlane_02 lam mu x)
      rwa [hJ0, teofilova_sectionalCurv_02] at h0
    have hdj :=
      ((teofilovaNordenStructure lam mu).hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS
        x H₀).1 h
    have h1 := hdj (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 0 x)
    rw [djelepovLHS_0110, (teofilovaNordenStructure lam mu).pi1_apply_swap_mid,
      planeDisc_teofilovaFrame, (teofilovaNordenStructure lam mu).pi2_eq_zero_of_isTotallyRealPair x
        (teofilova_isTotallyRealPair_01 lam mu x)] at h1
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, nordenSign_zero, nordenSign_one, mul_one,
      add_zero] at h1
    have hH0 : H₀ = 0 := by linarith
    have h2 := hdj (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 0 x)
    rw [djelepovLHS_0120, hH0, mul_zero, zero_mul] at h2
    have hsq : lam ^ 2 - mu ^ 2 = 0 := by linarith
    have hprod : lam * mu = 0 := by linarith
    have hsum : (lam ^ 2 + mu ^ 2) ^ 2 = (lam ^ 2 - mu ^ 2) ^ 2 + 4 * (lam * mu) ^ 2 := by ring
    have hboth : lam ^ 2 + mu ^ 2 = 0 := by nlinarith [sq_nonneg (lam ^ 2 + mu ^ 2)]
    exact ⟨by nlinarith [sq_nonneg mu], by nlinarith [sq_nonneg lam], hH0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [Manifold.NordenStructure.hasPointwiseConstHolomorphicSectionalCurv_iff]
    intro u _
    rw [Manifold.NordenStructure.sectionalCurv_eq_div_pi1, curv_teofilova_zero_zero]
    simp

/-- `(TeofilovaGroup lam mu, J, g)` has pointwise constant holomorphic sectional curvature at `x`
across all non-degenerate holomorphic `2`-planes if and only if `lam = 0 ∧ mu = 0`. -/
theorem teofilova_exists_constHolomorphicSectionalCurv_iff (lam mu : ℝ)
    (x : TeofilovaGroup lam mu) :
    (∃ H₀ : ℝ, (teofilovaNordenStructure lam mu).HasPointwiseConstHolomorphicSectionalCurv x H₀) ↔
      lam = 0 ∧ mu = 0 := by
  simp_rw [teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff]
  exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨0, h1, h2, rfl⟩⟩

private lemma curvTwoComb_10_LL : curvTwoCombZ curvLL 1 1 1 1 0 1 2 3 = 8 := by decide
private lemma curvTwoComb_10_LM : curvTwoCombZ curvLM 1 1 1 1 0 1 2 3 = 0 := by decide
private lemma curvTwoComb_10_MM : curvTwoCombZ curvMM 1 1 1 1 0 1 2 3 = -8 := by decide

/-- Explicit genuine-carrier counterexample on `TeofilovaGroup 1 0`: the characteristic
holomorphic `2`-planes have sectional curvature `-1`, while `u = X₀(1) + X₁(1)` spans a
non-degenerate holomorphic `2`-plane with sectional curvature `-2`. -/
theorem teofilova_not_constHolomorphicSectionalCurv_one_zero :
    let S := teofilovaNordenStructure 1 0
    let X := teofilovaFrame 1 0
    let u : TangentSpace 𝓘(ℝ, TeofilovaModel) (1 : TeofilovaGroup 1 0) := X 0 1 + X 1 1
    ConnectedSpace (TeofilovaGroup 1 0) ∧
      S.IsW2 ∧
      S.sectionalCurv 1 (X 0 1) (X 2 1) = -1 ∧
      S.sectionalCurv 1 (X 1 1) (X 3 1) = -1 ∧
      S.metric.IsNonDegeneratePlane 1 u (S.J 1 u) ∧
      S.sectionalCurv 1 u (S.J 1 u) = -2 ∧
      ¬ ∃ H₀ : ℝ, S.HasPointwiseConstHolomorphicSectionalCurv 1 H₀ := by
  intro S X u
  have hJu : S.J 1 u = X 2 1 + X 3 1 := by
    change (teofilovaNordenStructure 1 0).J 1 (teofilovaFrame 1 0 0 1 + teofilovaFrame 1 0 1 1) = _
    rw [map_add, J_teofilovaFrame, J_teofilovaFrame, jSign_zero, jSign_one, jIdx_zero, jIdx_one,
      one_smul, one_smul]
  have huu : S.metric 1 u u = 2 := by
    change (teofilovaNordenStructure 1 0).metric 1
      (teofilovaFrame 1 0 0 1 + teofilovaFrame 1 0 1 1)
      (teofilovaFrame 1 0 0 1 + teofilovaFrame 1 0 1 1) = 2
    simp only [map_add, add_apply, metric_teofilovaFrame]
    norm_num
  have huJu : S.metric 1 u (S.J 1 u) = 0 := by
    rw [hJu]
    change (teofilovaNordenStructure 1 0).metric 1
      (teofilovaFrame 1 0 0 1 + teofilovaFrame 1 0 1 1)
      (teofilovaFrame 1 0 2 1 + teofilovaFrame 1 0 3 1) = 0
    simp only [map_add, add_apply, metric_teofilovaFrame]
    norm_num
  have hpi1 : S.pi1 1 u (S.J 1 u) (S.J 1 u) u = -4 := by
    rw [S.pi1_self_J, huu, huJu]; norm_num
  have hnd : S.metric.IsNonDegeneratePlane 1 u (S.J 1 u) := by
    rw [S.isNonDegeneratePlane_self_J_iff, huu, huJu]; norm_num
  have hcurv : S.curv 1 u (S.J 1 u) (S.J 1 u) u = 8 := by
    rw [hJu]
    have hc := curv_two_comb_frame 1 0 1 1 1 1 1 0 1 2 3
    simp only [Int.cast_one, one_smul, curvTwoComb_10_LL, curvTwoComb_10_LM, curvTwoComb_10_MM]
      at hc
    change S.curv 1 (X 0 1 + X 1 1) (X 2 1 + X 3 1) (X 2 1 + X 3 1) (X 0 1 + X 1 1) = 8
    rw [hc]; norm_num
  have hs02 : S.sectionalCurv 1 (X 0 1) (X 2 1) = -1 := by
    change (teofilovaNordenStructure 1 0).sectionalCurv 1
      (teofilovaFrame 1 0 0 1) (teofilovaFrame 1 0 2 1) = -1
    rw [teofilova_sectionalCurv_02]; norm_num
  have hs13 : S.sectionalCurv 1 (X 1 1) (X 3 1) = -1 := by
    change (teofilovaNordenStructure 1 0).sectionalCurv 1
      (teofilovaFrame 1 0 1 1) (teofilovaFrame 1 0 3 1) = -1
    rw [teofilova_sectionalCurv_13]; norm_num
  refine ⟨teofilovaGroup_connectedSpace 1 0, isW2_teofilovaNordenStructure 1 0,
    hs02, hs13, hnd, ?_, ?_⟩
  · rw [S.sectionalCurv_eq_div_pi1, hcurv, hpi1]; norm_num
  · rw [teofilova_exists_constHolomorphicSectionalCurv_iff]; norm_num

/-! ### 4. Weyl Conformal Curvature Tensor Components -/

private def wCoeff3 (i j k s : Fin 4) : ℤ :=
  if i = j ∨ k = s then 0
  else
    ((if i < j then (1 : ℤ) else -1) * (if k < s then (1 : ℤ) else -1)) *
      match (min i j).1, (max i j).1, (min k s).1, (max k s).1 with
      | 0, 1, 0, 1 | 2, 3, 2, 3 => -2
      | 0, 2, 0, 2 | 0, 3, 0, 3 | 1, 2, 1, 2 | 1, 3, 1, 3 => -1
      | 0, 2, 1, 3 | 1, 3, 0, 2 | 0, 3, 1, 2 | 1, 2, 0, 3 => -3
      | _, _, _, _ => 0

/-- Dimensionless frame-coefficient table for the Weyl conformal curvature tensor on
`TeofilovaGroup lam mu`, satisfying
`W(Xᵢ, Xⱼ, Xₖ, Xₛ) = teofilovaWeylCoeff i j k s * (λ² - μ²)`. -/
def teofilovaWeylCoeff (i j k s : Fin 4) : ℝ :=
  (((if i = j ∨ k = s then (0 : ℤ)
    else
      ((if i < j then (1 : ℤ) else -1) * (if k < s then (1 : ℤ) else -1)) *
        match (min i j).1, (max i j).1, (min k s).1, (max k s).1 with
        | 0, 1, 0, 1 | 2, 3, 2, 3 => -2
        | 0, 2, 0, 2 | 0, 3, 0, 3 | 1, 2, 1, 2 | 1, 3, 1, 3 => -1
        | 0, 2, 1, 3 | 1, 3, 0, 2 | 0, 3, 1, 2 | 1, 2, 0, 3 => -3
        | _, _, _, _ => 0) : ℤ) : ℝ) / 3

/-- Definitional unfolding of `teofilovaWeylCoeff`. -/
theorem teofilovaWeylCoeff_def (i j k s : Fin 4) :
    teofilovaWeylCoeff i j k s =
      (((if i = j ∨ k = s then (0 : ℤ)
        else
          ((if i < j then (1 : ℤ) else -1) * (if k < s then (1 : ℤ) else -1)) *
            match (min i j).1, (max i j).1, (min k s).1, (max k s).1 with
            | 0, 1, 0, 1 | 2, 3, 2, 3 => -2
            | 0, 2, 0, 2 | 0, 3, 0, 3 | 1, 2, 1, 2 | 1, 3, 1, 3 => -1
            | 0, 2, 1, 3 | 1, 3, 0, 2 | 0, 3, 1, 2 | 1, 2, 0, 3 => -3
            | _, _, _, _ => 0) : ℤ) : ℝ) / 3 := by rfl

private lemma teofilovaWeylCoeff_eq_wCoeff3 (i j k s : Fin 4) :
    teofilovaWeylCoeff i j k s = (wCoeff3 i j k s : ℝ) / 3 := by
  rw [teofilovaWeylCoeff_def, wCoeff3]
  rfl

private def gZ (a b : Fin 4) : ℤ := if a = b then nSignZ a else 0
private def psiZ (ric : Fin 4 → Fin 4 → ℤ) (i j k s : Fin 4) : ℤ :=
  gZ j k * ric i s - gZ i k * ric j s + gZ i s * ric j k - gZ j s * ric i k
private def piZ (i j k s : Fin 4) : ℤ :=
  gZ j k * gZ i s - gZ i k * gZ j s

private lemma weyl_LL (i : Fin 4) : ∀ j k s : Fin 4,
    6 * curvLL i j k s - 3 * psiZ ricLL i j k s - 8 * piZ i j k s = 2 * wCoeff3 i j k s := by
  fin_cases i <;> decide

private lemma weyl_MM (i : Fin 4) : ∀ j k s : Fin 4,
    6 * curvMM i j k s - 3 * psiZ ricMM i j k s + 8 * piZ i j k s = -2 * wCoeff3 i j k s := by
  fin_cases i <;> decide

private lemma weyl_LM (i : Fin 4) : ∀ j k s : Fin 4,
    6 * curvLM i j k s - 3 * psiZ ricLM i j k s = 0 := by
  fin_cases i <;> decide

/-- Exact evaluation of the Weyl conformal tensor on `frameField (teofilovaBasis lam mu)`. -/
@[simp]
theorem teofilova_weylTensor_frameField (lam mu : ℝ) (x : TeofilovaGroup lam mu)
    (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (frameField (teofilovaBasis lam mu) i x) (frameField (teofilovaBasis lam mu) j x)
        (frameField (teofilovaBasis lam mu) k x) (frameField (teofilovaBasis lam mu) s x) =
      teofilovaWeylCoeff i j k s * (lam ^ 2 - mu ^ 2) := by
  rw [teofilovaWeylCoeff_eq_wCoeff3]
  simp only [← teofilovaFrame_apply, Manifold.NordenStructure.weylTensor_apply,
    teofilovaNordenStructure_halfDim, Nat.cast_ofNat, teofilova_scalarCurv,
    Manifold.NordenStructure.psi1_apply, Manifold.NordenStructure.pi1_apply,
    curv_frame_eq, ricci_frame_eq, metric_teofilovaFrame, nordenSign_eq_nSignZ]
  have hL := congrArg (Int.cast (R := ℝ)) (weyl_LL i j k s)
  have hM := congrArg (Int.cast (R := ℝ)) (weyl_MM i j k s)
  have hLM := congrArg (Int.cast (R := ℝ)) (weyl_LM i j k s)
  simp only [psiZ, piZ, gZ] at hL hM hLM
  push_cast at hL hM hLM
  linear_combination (1 / 6 : ℝ) * lam ^ 2 * hL + (1 / 6 : ℝ) * lam * mu * hLM +
    (1 / 6 : ℝ) * mu ^ 2 * hM

/-- Exact evaluation of the Weyl conformal tensor on `teofilovaFrame lam mu`. -/
theorem teofilova_weylTensor_frame (lam mu : ℝ) (x : TeofilovaGroup lam mu)
    (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x)
        (teofilovaFrame lam mu k x) (teofilovaFrame lam mu s x) =
      teofilovaWeylCoeff i j k s * (lam ^ 2 - mu ^ 2) := by
  simp only [teofilovaFrame_apply, teofilova_weylTensor_frameField]

/-- Weyl tensor component `W(X₀, X₁, X₁, X₀) = (2 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_0110 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x)
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 0 x) =
      (2 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₂, X₃, X₃, X₂) = (2 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_2332 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x)
        (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 2 x) =
      (2 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₀, X₂, X₂, X₀) = (1 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_0220 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x)
        (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 0 x) =
      (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₀, X₃, X₃, X₀) = (1 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_0330 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x)
        (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 0 x) =
      (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₁, X₂, X₂, X₁) = (1 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_1221 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x)
        (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 1 x) =
      (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₁, X₃, X₃, X₁) = (1 / 3) (λ² - μ²)`. -/
theorem teofilova_weylTensor_1331 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x)
        (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 1 x) =
      (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₀, X₂, X₁, X₃) = -(λ² - μ²)`. -/
theorem teofilova_weylTensor_0213 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x)
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) =
      -(lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Weyl tensor component `W(X₀, X₃, X₁, X₂) = -(λ² - μ²)`. -/
theorem teofilova_weylTensor_0312 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).weylTensor x
        (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x)
        (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) =
      -(lam ^ 2 - mu ^ 2) := by
  rw [teofilova_weylTensor_frame]; norm_num [teofilovaWeylCoeff]

/-- Combined identity for all eight essential non-zero Weyl tensor components in the frame. -/
theorem teofilova_weylTensor_essential_components (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    let W (i j k s : Fin 4) := (teofilovaNordenStructure lam mu).weylTensor x
      (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x)
      (teofilovaFrame lam mu k x) (teofilovaFrame lam mu s x)
    (1 / 2 : ℝ) * W 0 1 1 0 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      W 0 2 2 0 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      W 0 3 3 0 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      W 1 2 2 1 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      W 1 3 3 1 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      (1 / 2 : ℝ) * W 2 3 3 2 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      -(1 / 3 : ℝ) * W 0 2 1 3 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) ∧
      -(1 / 3 : ℝ) * W 0 3 1 2 = (1 / 3 : ℝ) * (lam ^ 2 - mu ^ 2) := by
  intro W
  dsimp only [W]
  rw [teofilova_weylTensor_0110, teofilova_weylTensor_0220, teofilova_weylTensor_0330,
    teofilova_weylTensor_1221, teofilova_weylTensor_1331, teofilova_weylTensor_2332,
    teofilova_weylTensor_0213, teofilova_weylTensor_0312]
  exact ⟨by ring, rfl, rfl, rfl, rfl, by ring, by ring, by ring⟩

/-! ### 5. Isotropic Kähler Equivalence, Sharp `(iv)` Characterization, and `(1, 1)` Witness -/

/-- `(TeofilovaGroup lam mu, J, g)` is isotropic Kähler (`‖∇J‖² = 0`) if and only if
`|lam| = |mu|`. -/
theorem teofilova_isIsotropicKahler_iff_abs_eq (lam mu : ℝ) :
    (teofilovaNordenStructure lam mu).IsIsotropicKahler ↔ |lam| = |mu| := by
  rw [Manifold.NordenStructure.isIsotropicKahler_iff, abs_eq_iff_sq_sub_eq_zero]
  simp_rw [teofilova_normSqCovDerivJ]
  exact ⟨fun h ↦ by have h1 := h 1; linarith, fun h _ ↦ by linarith⟩

/-- Scalar curvature vanishes everywhere on `TeofilovaGroup lam mu` if and only if
`|lam| = |mu|`. -/
theorem teofilova_scalarCurv_eq_zero_iff_abs_eq (lam mu : ℝ) :
    (∀ x : TeofilovaGroup lam mu, (teofilovaNordenStructure lam mu).scalarCurv x = 0) ↔
      |lam| = |mu| := by
  rw [abs_eq_iff_sq_sub_eq_zero]
  simp_rw [teofilova_scalarCurv]
  exact ⟨fun h ↦ by have h1 := h 1; linarith, fun h _ ↦ by linarith⟩

/-- Both characteristic holomorphic `2`-planes have zero sectional curvature everywhere on
`TeofilovaGroup lam mu` if and only if `|lam| = |mu|`. -/
theorem teofilova_characteristic_holomorphicSectionalCurv_eq_zero_iff_abs_eq (lam mu : ℝ) :
    (∀ x : TeofilovaGroup lam mu,
      (teofilovaNordenStructure lam mu).sectionalCurv x
          (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) = 0 ∧
        (teofilovaNordenStructure lam mu).sectionalCurv x
          (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) = 0) ↔
      |lam| = |mu| := by
  rw [abs_eq_iff_sq_sub_eq_zero]
  simp_rw [teofilova_sectionalCurv_02, teofilova_sectionalCurv_13, and_self, neg_eq_zero]
  exact ⟨fun h ↦ h 1, fun h _ ↦ h⟩

/-- The Weyl conformal curvature tensor vanishes everywhere on `TeofilovaGroup lam mu` if and only
if `|lam| = |mu|`. -/
theorem teofilova_weylTensor_eq_zero_iff_abs_eq (lam mu : ℝ) :
    (∀ x : TeofilovaGroup lam mu, (teofilovaNordenStructure lam mu).weylTensor x = 0) ↔
      |lam| = |mu| := by
  rw [abs_eq_iff_sq_sub_eq_zero]
  constructor
  · intro h
    have h0 := teofilova_weylTensor_0220 lam mu 1
    rw [h 1] at h0
    simp only [LinearMap.zero_apply] at h0
    linarith
  · intro h x
    refine (frameBasisAt (teofilovaBasis lam mu) x).ext fun i ↦
      (frameBasisAt (teofilovaBasis lam mu) x).ext fun j ↦
        (frameBasisAt (teofilovaBasis lam mu) x).ext fun k ↦
          (frameBasisAt (teofilovaBasis lam mu) x).ext fun s ↦ ?_
    rw [frameBasisAt_apply, frameBasisAt_apply, frameBasisAt_apply, frameBasisAt_apply,
      teofilova_weylTensor_frameField, h, mul_zero]
    simp only [LinearMap.zero_apply]

/-- The curvature `(0, 4)`-tensor satisfies `R = (1 / 2) ψ₁(ρ)` everywhere on
`TeofilovaGroup lam mu` if and only if `|lam| = |mu|`. -/
theorem teofilova_curv_eq_half_psi1_ricci_iff_abs_eq (lam mu : ℝ) :
    (∀ x : TeofilovaGroup lam mu,
      (teofilovaNordenStructure lam mu).curv x =
        (1 / 2 : ℝ) • (teofilovaNordenStructure lam mu).psi1 x
          ((teofilovaNordenStructure lam mu).ricci x)) ↔
      |lam| = |mu| := by
  constructor
  · intro h
    rw [abs_eq_iff_sq_sub_eq_zero]
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun
      (DFunLike.congr_fun (DFunLike.congr_fun (h 1)
        (teofilovaFrame lam mu 0 1)) (teofilovaFrame lam mu 2 1))
      (teofilovaFrame lam mu 2 1)) (teofilovaFrame lam mu 0 1)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, Manifold.NordenStructure.psi1_apply, curv_frame_eq,
      ricci_frame_eq, ricci_frame_eq, ricci_frame_eq, ricci_frame_eq,
      metric_teofilovaFrame, metric_teofilovaFrame, metric_teofilovaFrame, metric_teofilovaFrame,
      curvLL_0220, curvLM_0220, curvMM_0220] at h1
    norm_num [ricLL, ricLM, ricMM, nordenSign_zero, nordenSign_two] at h1
    linarith
  · intro h x
    have hW := (teofilova_weylTensor_eq_zero_iff_abs_eq lam mu).2 h x
    have hτ := (teofilova_scalarCurv_eq_zero_iff_abs_eq lam mu).2 h x
    ext u v w z
    have hw := (teofilovaNordenStructure lam mu).weylTensor_apply x u v w z
    rw [hW, hτ, teofilovaNordenStructure_halfDim lam mu] at hw
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hw ⊢
    linarith

/-- Six-way equivalence between isotropic Kählerity, `|lam| = |mu|`, scalar flatness, vanishing
sectional curvature on the characteristic holomorphic `2`-planes, conformal flatness, and
`R = (1 / 2) ψ₁(ρ)` on `TeofilovaGroup lam mu`. -/
theorem teofilova_isotropicKahler_tfae (lam mu : ℝ) :
    List.TFAE
      [(teofilovaNordenStructure lam mu).IsIsotropicKahler,
       |lam| = |mu|,
       ∀ x : TeofilovaGroup lam mu, (teofilovaNordenStructure lam mu).scalarCurv x = 0,
       ∀ x : TeofilovaGroup lam mu,
         (teofilovaNordenStructure lam mu).sectionalCurv x
             (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) = 0 ∧
           (teofilovaNordenStructure lam mu).sectionalCurv x
             (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) = 0,
       ∀ x : TeofilovaGroup lam mu, (teofilovaNordenStructure lam mu).weylTensor x = 0,
       ∀ x : TeofilovaGroup lam mu,
         (teofilovaNordenStructure lam mu).curv x =
           (1 / 2 : ℝ) • (teofilovaNordenStructure lam mu).psi1 x
             ((teofilovaNordenStructure lam mu).ricci x)] := by
  tfae_have 1 ↔ 2 := teofilova_isIsotropicKahler_iff_abs_eq lam mu
  tfae_have 3 ↔ 2 := teofilova_scalarCurv_eq_zero_iff_abs_eq lam mu
  tfae_have 4 ↔ 2 := teofilova_characteristic_holomorphicSectionalCurv_eq_zero_iff_abs_eq lam mu
  tfae_have 5 ↔ 2 := teofilova_weylTensor_eq_zero_iff_abs_eq lam mu
  tfae_have 6 ↔ 2 := teofilova_curv_eq_half_psi1_ricci_iff_abs_eq lam mu
  tfae_finish

/-- Sharp characterization across all non-degenerate holomorphic `2`-planes:
`(TeofilovaGroup lam mu, J, g)` has identically zero holomorphic sectional curvature everywhere if
and only if `lam = 0 ∧ mu = 0`. -/
theorem teofilova_forall_holomorphicSectionalCurv_eq_zero_iff (lam mu : ℝ) :
    (∀ x : TeofilovaGroup lam mu,
      (teofilovaNordenStructure lam mu).HasPointwiseConstHolomorphicSectionalCurv x 0) ↔
      lam = 0 ∧ mu = 0 := by
  simp_rw [teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff, and_true]
  exact ⟨fun h ↦ h 1, fun h _ ↦ h⟩

private lemma curvTwoComb_11_LL : curvTwoCombZ curvLL 2 1 2 (-1) 0 3 2 1 = 25 := by decide
private lemma curvTwoComb_11_LM : curvTwoCombZ curvLM 2 1 2 (-1) 0 3 2 1 = -48 := by decide
private lemma curvTwoComb_11_MM : curvTwoCombZ curvMM 2 1 2 (-1) 0 3 2 1 = -25 := by decide

/-- Non-Kähler isotropic Kähler witness and genuine-carrier counterexample on
`TeofilovaGroup 1 1`: `(G, J, g)` is connected, non-abelian, in class `𝒲₂ \ 𝒲₀`, isotropic Kähler,
scalar-flat, zero on characteristic holomorphic planes, conformally flat, and satisfies
`R = (1 / 2) ψ₁(ρ)`, yet `u = 2 X₀(1) + X₃(1)` spans a non-degenerate holomorphic `2`-plane with
sectional curvature `16 / 3 ≠ 0`. -/
theorem teofilova_isotropicKahler_one_one_counterexample :
    let S := teofilovaNordenStructure 1 1
    let X := teofilovaFrame 1 1
    let u : TangentSpace 𝓘(ℝ, TeofilovaModel) (1 : TeofilovaGroup 1 1) :=
      (2 : ℝ) • X 0 1 + X 3 1
    ConnectedSpace (TeofilovaGroup 1 1) ∧
      ¬ IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, TeofilovaModel) (TeofilovaGroup 1 1)) ∧
      S.IsW2 ∧
      ¬ S.IsW0 ∧
      S.IsIsotropicKahler ∧
      |(1 : ℝ)| = |(1 : ℝ)| ∧
      (∀ y : TeofilovaGroup 1 1, S.scalarCurv y = 0) ∧
      (∀ y : TeofilovaGroup 1 1,
        S.sectionalCurv y (X 0 y) (X 2 y) = 0 ∧
          S.sectionalCurv y (X 1 y) (X 3 y) = 0) ∧
      (∀ y : TeofilovaGroup 1 1, S.weylTensor y = 0) ∧
      (∀ y : TeofilovaGroup 1 1, S.curv y = (1 / 2 : ℝ) • S.psi1 y (S.ricci y)) ∧
      S.metric.IsNonDegeneratePlane 1 u (S.J 1 u) ∧
      S.sectionalCurv 1 u (S.J 1 u) = 16 / 3 ∧
      ¬ S.HasPointwiseConstHolomorphicSectionalCurv 1 0 := by
  intro S X u
  have habs : |(1 : ℝ)| = |(1 : ℝ)| := rfl
  have hJu : S.J 1 u = (2 : ℝ) • X 2 1 + (-1 : ℝ) • X 1 1 := by
    change (teofilovaNordenStructure 1 1).J 1
      ((2 : ℝ) • teofilovaFrame 1 1 0 1 + teofilovaFrame 1 1 3 1) = _
    rw [map_add, map_smul, J_teofilovaFrame, J_teofilovaFrame, jSign_zero, jSign_three,
      jIdx_zero, jIdx_three, one_smul]
  have huu : S.metric 1 u u = 3 := by
    change (teofilovaNordenStructure 1 1).metric 1
      ((2 : ℝ) • teofilovaFrame 1 1 0 1 + teofilovaFrame 1 1 3 1)
      ((2 : ℝ) • teofilovaFrame 1 1 0 1 + teofilovaFrame 1 1 3 1) = 3
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, metric_teofilovaFrame,
      nordenSign_zero, nordenSign_three]
    norm_num
  have huJu : S.metric 1 u (S.J 1 u) = 0 := by
    rw [hJu]
    change (teofilovaNordenStructure 1 1).metric 1
      ((2 : ℝ) • teofilovaFrame 1 1 0 1 + teofilovaFrame 1 1 3 1)
      ((2 : ℝ) • teofilovaFrame 1 1 2 1 + (-1 : ℝ) • teofilovaFrame 1 1 1 1) = 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, metric_teofilovaFrame]
    norm_num
  have hpi1 : S.pi1 1 u (S.J 1 u) (S.J 1 u) u = -9 := by
    rw [S.pi1_self_J, huu, huJu]; norm_num
  have hnd : S.metric.IsNonDegeneratePlane 1 u (S.J 1 u) := by
    rw [S.isNonDegeneratePlane_self_J_iff, huu, huJu]; norm_num
  have hcurv : S.curv 1 u (S.J 1 u) (S.J 1 u) u = -48 := by
    rw [hJu]
    have hc := curv_two_comb_frame 1 1 1 2 1 2 (-1) 0 3 2 1
    simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_smul,
      curvTwoComb_11_LL, curvTwoComb_11_LM, curvTwoComb_11_MM] at hc
    change S.curv 1 ((2 : ℝ) • X 0 1 + X 3 1) ((2 : ℝ) • X 2 1 + (-1 : ℝ) • X 1 1)
      ((2 : ℝ) • X 2 1 + (-1 : ℝ) • X 1 1) ((2 : ℝ) • X 0 1 + X 3 1) = -48
    rw [hc]; norm_num
  refine ⟨teofilovaGroup_connectedSpace 1 1,
    by rw [isLieAbelian_teofilovaLieAlgebra_iff]; norm_num,
    isW2_teofilovaNordenStructure 1 1,
    by rw [isW0_teofilovaNordenStructure_iff]; norm_num,
    (teofilova_isIsotropicKahler_iff_abs_eq 1 1).2 habs,
    habs,
    (teofilova_scalarCurv_eq_zero_iff_abs_eq 1 1).2 habs,
    (teofilova_characteristic_holomorphicSectionalCurv_eq_zero_iff_abs_eq 1 1).2 habs,
    (teofilova_weylTensor_eq_zero_iff_abs_eq 1 1).2 habs,
    (teofilova_curv_eq_half_psi1_ricci_iff_abs_eq 1 1).2 habs,
    hnd, ?_, ?_⟩
  · rw [S.sectionalCurv_eq_div_pi1, hcurv, hpi1]; norm_num
  · rw [teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff]; norm_num

end Papers.arxiv_1104_5349

end
