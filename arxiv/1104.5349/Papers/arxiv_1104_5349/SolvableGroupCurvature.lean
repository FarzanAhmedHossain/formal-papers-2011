module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.Norden.Curvature
public import Papers.arxiv_1104_5349.SolvableGroupModel

/-!
# Levi-Civita Connection, Fundamental Tensor, and Curvature of the Solvable `𝒲₂` Lie Group

Explicit curvature and torsion-free connection calculations on the connected 4-dimensional
solvable Lie group `TeofilovaGroup lam mu` equipped with its left-invariant `𝒲₂` Norden structure
`teofilovaNordenStructure lam mu` and left-invariant frame `teofilovaFrame lam mu` from Marta
Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden metric*
(`arXiv:1104.5349v1`, `https://arxiv.org/abs/1104.5349`), Section 3.

Throughout, the 0-based `Fin 4` frame `(X₀, X₁, X₂, X₃)` (`teofilovaBasis lam mu` and
`teofilovaFrame lam mu`) corresponds 1-to-1 to the paper's 1-based left-invariant frame
`(X₁, X₂, X₃, X₄)`.

## Source correspondence

* `main.tex` (`arXiv:1104.5349v1`, Section 3, lines 354–412):
  `(3.8)` (`teofilovaNablaVal`, `teofilova_cov_frame_eq_sum`, `teofilova_cov_01`..`_31`),
  `(3.9)` (`teofilovaTensorFVal`, `teofilova_tensorF_frame`, `teofilova_tensorF_003`..`_303`,
  `isW0_teofilovaNordenStructure_iff`), `(3.10)` (`teofilova_normSqCovDerivJ`), `(3.11)`
  (`teofilovaCurvVal`, `teofilova_curv_frame`, `teofilova_curv_0110`..`_3123`), and `(3.12)`
  (`teofilovaRicciVal`, `teofilova_ricci_frame`, `teofilova_ricci_00`..`_13`,
  `teofilova_scalarCurv`, `teofilova_associatedScalarCurv`, `teofilova_secondAssociatedScalarCurv`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5349

private def nSignZ : Fin 4 → ℤ := ![1, 1, -1, -1]
private def jIdxZ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private def jSignZ : Fin 4 → ℤ := ![1, 1, -1, -1]

private lemma nordenSign_eq_nSignZ (i : Fin 4) : nordenSign i = (nSignZ i : ℝ) := by
  fin_cases i <;> simp [nSignZ]

private lemma jIdx_eq_jIdxZ (i : Fin 4) : jIdx i = jIdxZ i := by
  fin_cases i <;> simp [jIdxZ]

private lemma jSign_eq_jSignZ (i : Fin 4) : jSign i = (jSignZ i : ℝ) := by
  fin_cases i <;> simp [jSignZ]

private def scL : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 0], ![1, -1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]],
    ![![-1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]],
    ![![0, 0, 0, -1], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

private def scM : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 1]],
    ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 0]]]

private def nabL : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, -1], ![0, 0, 0, -1], ![0, 0, 0, 0], ![-1, -1, 0, 0]],
    ![![0, 0, -1, 0], ![0, 0, -1, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0]]]

private def nabM : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 1, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]]

private lemma structConst_eq_sc (lam mu : ℝ) (i j k : Fin 4) :
    structConst (teofilovaBasis lam mu) i j k =
      lam * (scL i j k : ℝ) + mu * (scM i j k : ℝ) := by
  have hskew (a b : Fin 4) :
      ⁅teofilovaBasis lam mu b, teofilovaBasis lam mu a⁆ =
        -⁅teofilovaBasis lam mu a, teofilovaBasis lam mu b⁆ := (lie_skew _ _).symm
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_01]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_02]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_03]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 0 1, teofilovaBasis_lie_01]; fin_cases k <;> simp [scL, scM]
  · fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_12]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_13]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 0 2, teofilovaBasis_lie_02]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 1 2, teofilovaBasis_lie_12]; fin_cases k <;> simp [scL, scM]
  · fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, teofilovaBasis_lie_23]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 0 3, teofilovaBasis_lie_03]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 1 3, teofilovaBasis_lie_13]; fin_cases k <;> simp [scL, scM]
  · rw [structConst_def, hskew 2 3, teofilovaBasis_lie_23]; fin_cases k <;> simp [scL, scM]
  · fin_cases k <;> simp [scL, scM]

/-! ### 1. Levi-Civita Connection Components -/

/-- Closed-form coordinate table of `∇_{Xᵢ} Xⱼ` in the basis `teofilovaBasis lam mu`. -/
def teofilovaNablaVal (lam mu : ℝ) (i j k : Fin 4) : ℝ :=
  lam * ((![![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
      ![![0, 0, 0, -1], ![0, 0, 0, -1], ![0, 0, 0, 0], ![-1, -1, 0, 0]],
      ![![0, 0, -1, 0], ![0, 0, -1, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0]]] i j k : ℤ) : ℝ) +
    mu * ((![![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]],
      ![![0, 0, 1, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
      ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]] i j k : ℤ) : ℝ)

/-- Definitional unfolding of `teofilovaNablaVal`. -/
theorem teofilovaNablaVal_def (lam mu : ℝ) (i j k : Fin 4) :
    teofilovaNablaVal lam mu i j k =
      lam * ((![![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
          ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
          ![![0, 0, 0, -1], ![0, 0, 0, -1], ![0, 0, 0, 0], ![-1, -1, 0, 0]],
          ![![0, 0, -1, 0], ![0, 0, -1, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0]]] i j k : ℤ) : ℝ) +
        mu * ((![![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]],
          ![![0, 0, 1, 1], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
          ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
          ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]] i j k : ℤ) : ℝ) :=
  by rfl

private lemma teofilovaNablaVal_eq_nab (lam mu : ℝ) (i j k : Fin 4) :
    teofilovaNablaVal lam mu i j k = lam * (nabL i j k : ℝ) + mu * (nabM i j k : ℝ) := by
  simp only [teofilovaNablaVal_def, nabL, nabM]

private lemma nabL_formula : ∀ i j k : Fin 4,
    scL i j k + nSignZ k * nSignZ j * scL k i j + nSignZ k * nSignZ i * scL k j i =
      2 * nabL i j k := by decide

private lemma nabM_formula : ∀ i j k : Fin 4,
    scM i j k + nSignZ k * nSignZ j * scM k i j + nSignZ k * nSignZ i * scM k j i =
      2 * nabM i j k := by decide

/-- Coordinates of the algebraic Levi-Civita connection `frameNablaAlg` on
`teofilovaBasis lam mu`. -/
theorem repr_frameNablaAlg_teofilovaBasis (lam mu : ℝ) (i j k : Fin 4) :
    (teofilovaBasis lam mu).repr
        (frameNablaAlg (teofilovaBasis lam mu)
          (teofilovaBasis lam mu i) (teofilovaBasis lam mu j)) k =
      teofilovaNablaVal lam mu i j k := by
  rw [repr_frameNablaAlg_basis, structConst_eq_sc, structConst_eq_sc, structConst_eq_sc,
    nordenSign_eq_nSignZ, nordenSign_eq_nSignZ, nordenSign_eq_nSignZ, teofilovaNablaVal_eq_nab]
  have hL := congrArg (Int.cast (R := ℝ)) (nabL_formula i j k)
  have hM := congrArg (Int.cast (R := ℝ)) (nabM_formula i j k)
  push_cast at hL hM
  linear_combination (1 / 2 : ℝ) * lam * hL + (1 / 2 : ℝ) * mu * hM

/-- Basis expansion of `frameNablaAlg` on `teofilovaBasis lam mu`. -/
theorem frameNablaAlg_teofilovaBasis (lam mu : ℝ) (i j : Fin 4) :
    frameNablaAlg (teofilovaBasis lam mu) (teofilovaBasis lam mu i) (teofilovaBasis lam mu j) =
      ∑ k : Fin 4, teofilovaNablaVal lam mu i j k • teofilovaBasis lam mu k := by
  conv_lhs =>
    rw [← (teofilovaBasis lam mu).sum_repr
      (frameNablaAlg (teofilovaBasis lam mu) (teofilovaBasis lam mu i) (teofilovaBasis lam mu j))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [repr_frameNablaAlg_teofilovaBasis]

/-- Frame expansion of `∇_{Xᵢ} Xⱼ` at any point `x : TeofilovaGroup lam mu`. -/
theorem teofilova_cov_frame_eq_sum (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu j) x
        (teofilovaFrame lam mu i x) =
      ∑ k : Fin 4, teofilovaNablaVal lam mu i j k • teofilovaFrame lam mu k x := by
  rw [teofilovaNordenStructure_def, teofilovaFrame_def lam mu j, teofilovaFrame_apply lam mu i x,
    cov_frameField_eq_frameNablaAlg, frameNablaAlg_teofilovaBasis, ← leftTransEquiv_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, leftTransEquiv_apply, ← frameField_def, ← teofilovaFrame_apply]

private lemma cov_frame_eval {lam mu : ℝ} {x : TeofilovaGroup lam mu} {i j : Fin 4}
    {rhs : TangentSpace 𝓘(ℝ, TeofilovaModel) x}
    (hr : (lam * (nabL i j 0 : ℝ) + mu * (nabM i j 0 : ℝ)) • teofilovaFrame lam mu 0 x +
        (lam * (nabL i j 1 : ℝ) + mu * (nabM i j 1 : ℝ)) • teofilovaFrame lam mu 1 x +
        (lam * (nabL i j 2 : ℝ) + mu * (nabM i j 2 : ℝ)) • teofilovaFrame lam mu 2 x +
        (lam * (nabL i j 3 : ℝ) + mu * (nabM i j 3 : ℝ)) • teofilovaFrame lam mu 3 x = rhs) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu j) x
      (teofilovaFrame lam mu i x) = rhs := by
  rw [teofilova_cov_frame_eq_sum, Fin.sum_univ_four]
  simpa only [teofilovaNablaVal_eq_nab] using hr

/-- Levi-Civita connection component `∇_{X₀} X₁ = λ X₀ + μ (X₂ + X₃)`. -/
theorem teofilova_cov_01 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 1) x
      (teofilovaFrame lam mu 0 x) = lam • teofilovaFrame lam mu 0 x +
        mu • (teofilovaFrame lam mu 2 x + teofilovaFrame lam mu 3 x) :=
  cov_frame_eval (by norm_num [nabL, nabM]; module)

/-- Levi-Civita connection component `∇_{X₁} X₀ = λ X₁ + μ (X₂ + X₃)`. -/
theorem teofilova_cov_10 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 0) x
      (teofilovaFrame lam mu 1 x) = lam • teofilovaFrame lam mu 1 x +
        mu • (teofilovaFrame lam mu 2 x + teofilovaFrame lam mu 3 x) :=
  cov_frame_eval (by norm_num [nabL, nabM]; module)

/-- Levi-Civita connection component `∇_{X₂} X₃ = -λ (X₀ + X₁) - μ X₂`. -/
theorem teofilova_cov_23 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 3) x
      (teofilovaFrame lam mu 2 x) = -lam • (teofilovaFrame lam mu 0 x + teofilovaFrame lam mu 1 x) -
        mu • teofilovaFrame lam mu 2 x :=
  cov_frame_eval (by norm_num [nabL, nabM]; module)

/-- Levi-Civita connection component `∇_{X₃} X₂ = -λ (X₀ + X₁) - μ X₃`. -/
theorem teofilova_cov_32 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 2) x
      (teofilovaFrame lam mu 3 x) = -lam • (teofilovaFrame lam mu 0 x + teofilovaFrame lam mu 1 x) -
        mu • teofilovaFrame lam mu 3 x :=
  cov_frame_eval (by norm_num [nabL, nabM]; module)

/-- Levi-Civita connection component `∇_{X₀} X₀ = -λ X₁`. -/
theorem teofilova_cov_00 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 0) x
      (teofilovaFrame lam mu 0 x) = -lam • teofilovaFrame lam mu 1 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₁} X₁ = -λ X₀`. -/
theorem teofilova_cov_11 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 1) x
      (teofilovaFrame lam mu 1 x) = -lam • teofilovaFrame lam mu 0 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₂} X₂ = μ X₃`. -/
theorem teofilova_cov_22 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 2) x
      (teofilovaFrame lam mu 2 x) = mu • teofilovaFrame lam mu 3 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₃} X₃ = μ X₂`. -/
theorem teofilova_cov_33 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 3) x
      (teofilovaFrame lam mu 3 x) = mu • teofilovaFrame lam mu 2 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₀} X₂ = μ X₁`. -/
theorem teofilova_cov_02 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 2) x
      (teofilovaFrame lam mu 0 x) = mu • teofilovaFrame lam mu 1 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₀} X₃ = μ X₁`. -/
theorem teofilova_cov_03 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 3) x
      (teofilovaFrame lam mu 0 x) = mu • teofilovaFrame lam mu 1 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₁} X₂ = μ X₀`. -/
theorem teofilova_cov_12 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 2) x
      (teofilovaFrame lam mu 1 x) = mu • teofilovaFrame lam mu 0 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₁} X₃ = μ X₀`. -/
theorem teofilova_cov_13 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 3) x
      (teofilovaFrame lam mu 1 x) = mu • teofilovaFrame lam mu 0 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₂} X₀ = -λ X₃`. -/
theorem teofilova_cov_20 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 0) x
      (teofilovaFrame lam mu 2 x) = -lam • teofilovaFrame lam mu 3 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₂} X₁ = -λ X₃`. -/
theorem teofilova_cov_21 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 1) x
      (teofilovaFrame lam mu 2 x) = -lam • teofilovaFrame lam mu 3 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₃} X₀ = -λ X₂`. -/
theorem teofilova_cov_30 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 0) x
      (teofilovaFrame lam mu 3 x) = -lam • teofilovaFrame lam mu 2 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-- Levi-Civita connection component `∇_{X₃} X₁ = -λ X₂`. -/
theorem teofilova_cov_31 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).cov (teofilovaFrame lam mu 1) x
      (teofilovaFrame lam mu 3 x) = -lam • teofilovaFrame lam mu 2 x :=
  cov_frame_eval (by norm_num [nabL, nabM])

/-! ### 2. Fundamental `(0, 3)`-Tensor Components and Non-Kähler Criterion -/

private def tenFL : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]],
    ![![0, -1, 0, 0], ![-1, -2, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, -2]],
    ![![-2, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -2, -1], ![0, 0, -1, 0]]]

private def tenFM : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 1, 0, 0], ![1, 2, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 2]],
    ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 1], ![0, 0, 1, 0]],
    ![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]]

/-- Closed-form table of all frame components `F_{ijk} = F(Xᵢ, Xⱼ, Xₖ)` of the fundamental
`(0, 3)`-tensor on `TeofilovaGroup lam mu`. -/
def teofilovaTensorFVal (lam mu : ℝ) (i j k : Fin 4) : ℝ :=
  lam * ((![![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
      ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]],
      ![![0, -1, 0, 0], ![-1, -2, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, -2]],
      ![![-2, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -2, -1], ![0, 0, -1, 0]]] i j k : ℤ) : ℝ) +
    mu * ((![![![0, 1, 0, 0], ![1, 2, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 2]],
      ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 1], ![0, 0, 1, 0]],
      ![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
      ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] i j k : ℤ) : ℝ)

/-- Definitional unfolding of `teofilovaTensorFVal`. -/
theorem teofilovaTensorFVal_def (lam mu : ℝ) (i j k : Fin 4) :
    teofilovaTensorFVal lam mu i j k =
      lam * ((![![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
          ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]],
          ![![0, -1, 0, 0], ![-1, -2, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, -2]],
          ![![-2, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -2, -1], ![0, 0, -1, 0]]] i j k : ℤ) : ℝ) +
        mu * ((![![![0, 1, 0, 0], ![1, 2, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 2]],
          ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 1], ![0, 0, 1, 0]],
          ![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]],
          ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]]] i j k : ℤ) : ℝ) :=
  by rfl

private lemma teofilovaTensorFVal_eq_ten (lam mu : ℝ) (i j k : Fin 4) :
    teofilovaTensorFVal lam mu i j k = lam * (tenFL i j k : ℝ) + mu * (tenFM i j k : ℝ) := by
  simp only [teofilovaTensorFVal_def, tenFL, tenFM]

private lemma tenFL_formula : ∀ i j k : Fin 4,
    jSignZ j * (nSignZ k * scL i (jIdxZ j) k) + scL i j (jIdxZ k) -
      scL k i (jIdxZ j) - jSignZ k * (nSignZ j * scL (jIdxZ k) i j) +
      jSignZ j * (nSignZ i * scL k (jIdxZ j) i) -
      jSignZ k * (nSignZ i * scL (jIdxZ k) j i) = 2 * tenFL i j k := by decide

private lemma tenFM_formula : ∀ i j k : Fin 4,
    jSignZ j * (nSignZ k * scM i (jIdxZ j) k) + scM i j (jIdxZ k) -
      scM k i (jIdxZ j) - jSignZ k * (nSignZ j * scM (jIdxZ k) i j) +
      jSignZ j * (nSignZ i * scM k (jIdxZ j) i) -
      jSignZ k * (nSignZ i * scM (jIdxZ k) j i) = 2 * tenFM i j k := by decide

/-- Normal-form `@[simp]` evaluation of `tensorF` on `frameField (teofilovaBasis lam mu)`. -/
@[simp]
theorem teofilova_tensorF_frameField (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j k : Fin 4) :
    (teofilovaNordenStructure lam mu).tensorF x
        (frameField (teofilovaBasis lam mu) i x)
        (frameField (teofilovaBasis lam mu) j x)
        (frameField (teofilovaBasis lam mu) k x) =
      teofilovaTensorFVal lam mu i j k := by
  have h2 := two_mul_tensorF_frameField_alg (teofilovaBasis lam mu) x i j k
  rw [← teofilovaNordenStructure_def, frameAlmostComplex_apply_basis _ j,
    frameAlmostComplex_apply_basis _ k] at h2
  simp only [lie_smul, smul_lie, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h2
  rw [frameMetricBilin_frameAlmostComplex_basis_right,
    frameMetricBilin_frameAlmostComplex_basis_right] at h2
  simp only [frameMetricBilin_apply_basis_right, ← structConst_def, structConst_eq_sc,
    nordenSign_eq_nSignZ, jSign_eq_jSignZ, jIdx_eq_jIdxZ] at h2
  rw [teofilovaTensorFVal_eq_ten]
  have hL := congrArg (Int.cast (R := ℝ)) (tenFL_formula i j k)
  have hM := congrArg (Int.cast (R := ℝ)) (tenFM_formula i j k)
  push_cast at hL hM
  linear_combination (1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * lam * hL + (1 / 2 : ℝ) * mu * hM

/-- Evaluation of `tensorF` on `teofilovaFrame lam mu` at any point `x : TeofilovaGroup lam mu`. -/
theorem teofilova_tensorF_frame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j k : Fin 4) :
    (teofilovaNordenStructure lam mu).tensorF x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x) (teofilovaFrame lam mu k x) =
      teofilovaTensorFVal lam mu i j k := by simp

/-- Essential component `F_{003} = -λ`. -/
theorem teofilova_tensorF_003 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) = -lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{103} = λ`. -/
theorem teofilova_tensorF_103 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) = lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{201} = -λ`. -/
theorem teofilova_tensorF_201 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) = -lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{211} = -2 λ`. -/
theorem teofilova_tensorF_211 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 1 x) = -2 * lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]; ring

/-- Essential component `F_{300} = -2 λ`. -/
theorem teofilova_tensorF_300 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 0 x) = -2 * lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]; ring

/-- Essential component `F_{301} = -λ`. -/
theorem teofilova_tensorF_301 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) = -lam := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{001} = μ`. -/
theorem teofilova_tensorF_001 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) = mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{011} = 2 μ`. -/
theorem teofilova_tensorF_011 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 1 x) = 2 * mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]; ring

/-- Essential component `F_{100} = 2 μ`. -/
theorem teofilova_tensorF_100 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 0 x) = 2 * mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]; ring

/-- Essential component `F_{101} = μ`. -/
theorem teofilova_tensorF_101 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) = mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{203} = -μ`. -/
theorem teofilova_tensorF_203 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) = -mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- Essential component `F_{303} = μ`. -/
theorem teofilova_tensorF_303 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).tensorF x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) = mu := by
  rw [teofilova_tensorF_frame, teofilovaTensorFVal_eq_ten]; norm_num [tenFL, tenFM]

/-- `(TeofilovaGroup lam mu, J, g)` is Kähler (`𝒲₀`) if and only if `lam = 0 ∧ mu = 0`; hence for
`(lam, mu) ≠ (0, 0)` it is a genuinely non-Kähler `𝒲₂`-manifold. -/
theorem isW0_teofilovaNordenStructure_iff (lam mu : ℝ) :
    (teofilovaNordenStructure lam mu).IsW0 ↔ lam = 0 ∧ mu = 0 := by
  rw [Manifold.NordenStructure.isW0_iff]
  constructor
  · intro h
    have h1 := h 1 (teofilovaFrame lam mu 0 1)
      (teofilovaFrame lam mu 0 1) (teofilovaFrame lam mu 3 1)
    have h2 := h 1 (teofilovaFrame lam mu 0 1)
      (teofilovaFrame lam mu 0 1) (teofilovaFrame lam mu 1 1)
    rw [teofilova_tensorF_003] at h1; rw [teofilova_tensorF_001] at h2
    exact ⟨by linarith, h2⟩
  · rintro ⟨rfl, rfl⟩ x u v w
    let b := frameBasisAt (teofilovaBasis 0 0) x
    rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w]
    simp only [b, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      frameBasisAt_apply, teofilova_tensorF_frameField, teofilovaTensorFVal_eq_ten, zero_mul,
      zero_add, mul_zero, Finset.sum_const_zero]

/-! ### 3. Squared Norm of `∇J` -/

private lemma metric_frameBasisAt (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).metric x
        (frameBasisAt (teofilovaBasis lam mu) x i)
        (frameBasisAt (teofilovaBasis lam mu) x j) =
      if i = j then nordenSign i else 0 := by
  rw [frameBasisAt_apply, frameBasisAt_apply, teofilovaNordenStructure_def,
    lieGroupNordenStructure_metric_frameField]

private lemma normSq_LL :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      nSignZ i * nSignZ j * nSignZ k * tenFL i j k ^ 2) = -32 := by decide

private lemma normSq_LM :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      nSignZ i * nSignZ j * nSignZ k * tenFL i j k * tenFM i j k) = 0 := by decide

private lemma normSq_MM :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      nSignZ i * nSignZ j * nSignZ k * tenFM i j k ^ 2) = 32 := by decide

/-- Squared norm of `∇J` on `TeofilovaGroup lam mu`: `‖∇J‖² = -32 (λ² - μ²)`. -/
@[simp]
theorem teofilova_normSqCovDerivJ (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).normSqCovDerivJ x = -32 * (lam ^ 2 - mu ^ 2) := by
  rw [(teofilovaNordenStructure lam mu).normSqCovDerivJ_eq_triple_sum_pseudoOrthonormal x
    (frameBasisAt (teofilovaBasis lam mu) x) nordenSign nordenSign_sq
    (metric_frameBasisAt lam mu x)]
  have hL := congrArg (Int.cast (R := ℝ)) normSq_LL
  have hM := congrArg (Int.cast (R := ℝ)) normSq_LM
  have hR := congrArg (Int.cast (R := ℝ)) normSq_MM
  push_cast at hL hM hR
  have hcongr :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          nordenSign i * nordenSign j * nordenSign k *
            (teofilovaNordenStructure lam mu).tensorF x
              (frameBasisAt (teofilovaBasis lam mu) x i)
              (frameBasisAt (teofilovaBasis lam mu) x j)
              (frameBasisAt (teofilovaBasis lam mu) x k) ^ 2) =
        lam ^ 2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            (nSignZ i : ℝ) * nSignZ j * nSignZ k * (tenFL i j k : ℝ) ^ 2) +
          2 * lam * mu * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            (nSignZ i : ℝ) * nSignZ j * nSignZ k * tenFL i j k * tenFM i j k) +
          mu ^ 2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            (nSignZ i : ℝ) * nSignZ j * nSignZ k * (tenFM i j k : ℝ) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frameBasisAt_apply, frameBasisAt_apply, frameBasisAt_apply, teofilova_tensorF_frameField,
      teofilovaTensorFVal_eq_ten, nordenSign_eq_nSignZ, nordenSign_eq_nSignZ,
      nordenSign_eq_nSignZ]
    ring
  rw [hcongr, hL, hM, hR]; ring

/-! ### 4. Curvature Tensor Components -/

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

/-- Closed-form table of all frame components `R_{ijks} = R(Xᵢ, Xⱼ, Xₖ, Xₛ)` of the lowered
`(0, 4)`-curvature tensor on `TeofilovaGroup lam mu`. -/
def teofilovaCurvVal (lam mu : ℝ) (i j k s : Fin 4) : ℝ :=
  let sg : ℤ := (if i = j then 0 else if i < j then 1 else -1) *
    (if k = s then 0 else if k < s then 1 else -1)
  let u : Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] i j
  let v : Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] k s
  lam ^ 2 * ((sg * ![![2, 0, 0, 0, 0, 0], ![0, -1, 1, -1, -1, 0], ![0, 1, -1, -1, -1, 0],
      ![0, -1, -1, -1, 1, 0], ![0, -1, -1, 1, -1, 0], ![0, 0, 0, 0, 0, -2]] u v : ℤ) : ℝ) +
    lam * mu * ((sg * ![![0, -2, -2, 2, 2, 0], ![-2, 0, 0, 0, 0, -2], ![-2, 0, 0, 0, 0, 2],
      ![2, 0, 0, 0, 0, -2], ![2, 0, 0, 0, 0, 2], ![0, -2, 2, -2, 2, 0]] u v : ℤ) : ℝ) +
    mu ^ 2 * ((sg * ![![2, 0, 0, 0, 0, 0], ![0, 1, 1, -1, 1, 0], ![0, 1, 1, 1, -1, 0],
      ![0, -1, 1, 1, 1, 0], ![0, 1, -1, 1, 1, 0], ![0, 0, 0, 0, 0, -2]] u v : ℤ) : ℝ)

/-- Definitional unfolding of `teofilovaCurvVal`. -/
theorem teofilovaCurvVal_def (lam mu : ℝ) (i j k s : Fin 4) :
    teofilovaCurvVal lam mu i j k s =
      let sg : ℤ := (if i = j then 0 else if i < j then 1 else -1) *
        (if k = s then 0 else if k < s then 1 else -1)
      let u : Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] i j
      let v : Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] k s
      lam ^ 2 * ((sg * ![![2, 0, 0, 0, 0, 0], ![0, -1, 1, -1, -1, 0], ![0, 1, -1, -1, -1, 0],
          ![0, -1, -1, -1, 1, 0], ![0, -1, -1, 1, -1, 0], ![0, 0, 0, 0, 0, -2]] u v : ℤ) : ℝ) +
        lam * mu * ((sg * ![![0, -2, -2, 2, 2, 0], ![-2, 0, 0, 0, 0, -2], ![-2, 0, 0, 0, 0, 2],
          ![2, 0, 0, 0, 0, -2], ![2, 0, 0, 0, 0, 2], ![0, -2, 2, -2, 2, 0]] u v : ℤ) : ℝ) +
        mu ^ 2 * ((sg * ![![2, 0, 0, 0, 0, 0], ![0, 1, 1, -1, 1, 0], ![0, 1, 1, 1, -1, 0],
          ![0, -1, 1, 1, 1, 0], ![0, 1, -1, 1, 1, 0], ![0, 0, 0, 0, 0, -2]] u v : ℤ) : ℝ) := by
  rfl

private lemma teofilovaCurvVal_eq (lam mu : ℝ) (i j k s : Fin 4) :
    teofilovaCurvVal lam mu i j k s =
      lam ^ 2 * (curvLL i j k s : ℝ) + lam * mu * (curvLM i j k s : ℝ) +
        mu ^ 2 * (curvMM i j k s : ℝ) := by
  simp only [teofilovaCurvVal_def, curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]

private lemma curvLL_formula : ∀ i j k s : Fin 4,
    nSignZ s * ∑ m : Fin 4,
      (nabL j k m * nabL i m s - nabL i k m * nabL j m s - scL i j m * nabL m k s) =
      curvLL i j k s := by decide

private lemma curvMM_formula : ∀ i j k s : Fin 4,
    nSignZ s * ∑ m : Fin 4,
      (nabM j k m * nabM i m s - nabM i k m * nabM j m s - scM i j m * nabM m k s) =
      curvMM i j k s := by decide

private lemma curvLM_formula : ∀ i j k s : Fin 4,
    nSignZ s * ∑ m : Fin 4,
      (nabL j k m * nabM i m s + nabM j k m * nabL i m s -
        nabL i k m * nabM j m s - nabM i k m * nabL j m s -
        scL i j m * nabM m k s - scM i j m * nabL m k s) =
      curvLM i j k s := by decide

/-- Normal-form `@[simp]` evaluation of the lowered curvature pairing on
`frameField (teofilovaBasis lam mu)`. -/
@[simp]
theorem teofilova_metric_curvatureTensor_frameField (lam mu : ℝ) (x : TeofilovaGroup lam mu)
    (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).metric x
        ((teofilovaNordenStructure lam mu).cov.curvatureTensor x
          (frameField (teofilovaBasis lam mu) i x)
          (frameField (teofilovaBasis lam mu) j x)
          (frameField (teofilovaBasis lam mu) k x))
        (frameField (teofilovaBasis lam mu) s x) =
      teofilovaCurvVal lam mu i j k s := by
  let B := teofilovaBasis lam mu
  rw [teofilovaNordenStructure_def, curvatureTensor_frameField_eq_frameNablaAlg B x i j k,
    frameField_def B s x, lieGroupNordenStructure_metric_mulInvariant B _ (B s) x,
    frameMetricBilin_apply_basis_right, ← Module.Basis.coord_apply]
  have hsum : B.coord s (frameNablaAlg B (B i) (frameNablaAlg B (B j) (B k)) -
        frameNablaAlg B (B j) (frameNablaAlg B (B i) (B k)) -
        frameNablaAlg B ⁅B i, B j⁆ (B k)) =
      ∑ m : Fin 4,
        ((lam * (nabL j k m : ℝ) + mu * (nabM j k m : ℝ)) *
            (lam * (nabL i m s : ℝ) + mu * (nabM i m s : ℝ)) -
          (lam * (nabL i k m : ℝ) + mu * (nabM i k m : ℝ)) *
            (lam * (nabL j m s : ℝ) + mu * (nabM j m s : ℝ)) -
          (lam * (scL i j m : ℝ) + mu * (scM i j m : ℝ)) *
            (lam * (nabL m k s : ℝ) + mu * (nabM m k s : ℝ))) := by
    rw [frameNablaAlg_teofilovaBasis lam mu j k, frameNablaAlg_teofilovaBasis lam mu i k,
      bracket_basis_eq_sum B i j]
    simp only [map_sub, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, B, repr_frameNablaAlg_teofilovaBasis, teofilovaNablaVal_eq_nab,
      structConst_eq_sc, ← Finset.sum_sub_distrib]
  have hL := congrArg (Int.cast (R := ℝ)) (curvLL_formula i j k s)
  have hM := congrArg (Int.cast (R := ℝ)) (curvMM_formula i j k s)
  have hLM := congrArg (Int.cast (R := ℝ)) (curvLM_formula i j k s)
  push_cast at hL hM hLM
  have hsplit : nordenSign s * B.coord s (frameNablaAlg B (B i) (frameNablaAlg B (B j) (B k)) -
        frameNablaAlg B (B j) (frameNablaAlg B (B i) (B k)) -
        frameNablaAlg B ⁅B i, B j⁆ (B k)) =
      lam ^ 2 * ((nSignZ s : ℝ) * ∑ m : Fin 4,
          ((nabL j k m : ℝ) * nabL i m s - nabL i k m * nabL j m s - scL i j m * nabL m k s)) +
        lam * mu * ((nSignZ s : ℝ) * ∑ m : Fin 4,
          ((nabL j k m : ℝ) * nabM i m s + nabM j k m * nabL i m s -
            nabL i k m * nabM j m s - nabM i k m * nabL j m s -
            scL i j m * nabM m k s - scM i j m * nabL m k s)) +
        mu ^ 2 * ((nSignZ s : ℝ) * ∑ m : Fin 4,
          ((nabM j k m : ℝ) * nabM i m s - nabM i k m * nabM j m s -
            scM i j m * nabM m k s)) := by
    rw [hsum, nordenSign_eq_nSignZ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hL, hM, hLM, teofilovaCurvVal_eq]

/-- Evaluation of `curv` on `teofilovaFrame lam mu` at any point `x : TeofilovaGroup lam mu`. -/
theorem teofilova_curv_frame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j k s : Fin 4) :
    (teofilovaNordenStructure lam mu).curv x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x)
        (teofilovaFrame lam mu k x) (teofilovaFrame lam mu s x) =
      teofilovaCurvVal lam mu i j k s := by
  simp [Manifold.NordenStructure.curv_apply]

private lemma curv_eval_eq {lam mu : ℝ} {x : TeofilovaGroup lam mu} {i j k s : Fin 4} {rhs : ℝ}
    (h : lam ^ 2 * (curvLL i j k s : ℝ) + lam * mu * (curvLM i j k s : ℝ) +
      mu ^ 2 * (curvMM i j k s : ℝ) = rhs) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu i x)
      (teofilovaFrame lam mu j x) (teofilovaFrame lam mu k x) (teofilovaFrame lam mu s x) =
      rhs := by
  rw [teofilova_curv_frame, teofilovaCurvVal_eq]; exact h

/-- Essential curvature component `R_{0110} = -2 (λ² + μ²)`. -/
theorem teofilova_curv_0110 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 0 x) =
      -2 * (lam ^ 2 + mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0230} = -(λ² + μ²)`. -/
theorem teofilova_curv_0230 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 0 x) =
      -(lam ^ 2 + mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{1231} = -(λ² + μ²)`. -/
theorem teofilova_curv_1231 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 1 x) =
      -(lam ^ 2 + mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{2012} = λ² + μ²`. -/
theorem teofilova_curv_2012 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) =
      lam ^ 2 + mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM])

/-- Essential curvature component `R_{2332} = 2 (λ² + μ²)`. -/
theorem teofilova_curv_2332 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 2 x) =
      2 * (lam ^ 2 + mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{3013} = λ² + μ²`. -/
theorem teofilova_curv_3013 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) =
      lam ^ 2 + mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM])

/-- Essential curvature component `R_{0220} = λ² - μ²`. -/
theorem teofilova_curv_0220 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 0 x) =
      lam ^ 2 - mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0330} = λ² - μ²`. -/
theorem teofilova_curv_0330 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 0 x) =
      lam ^ 2 - mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{1221} = λ² - μ²`. -/
theorem teofilova_curv_1221 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 1 x) =
      lam ^ 2 - mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{1331} = λ² - μ²`. -/
theorem teofilova_curv_1331 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 1 x) =
      lam ^ 2 - mu ^ 2 :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0213} = -(λ² - μ²)`. -/
theorem teofilova_curv_0213 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) =
      -(lam ^ 2 - mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0312} = -(λ² - μ²)`. -/
theorem teofilova_curv_0312 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) =
      -(lam ^ 2 - mu ^ 2) :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0120} = 2 λ μ`. -/
theorem teofilova_curv_0120 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 0 x) =
      2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{0130} = 2 λ μ`. -/
theorem teofilova_curv_0130 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 0 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 0 x) =
      2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{1021} = 2 λ μ`. -/
theorem teofilova_curv_1021 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 1 x) =
      2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{1031} = 2 λ μ`. -/
theorem teofilova_curv_1031 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 1 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 1 x) =
      2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{2032} = -2 λ μ`. -/
theorem teofilova_curv_2032 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 2 x) =
      -2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{2132} = -2 λ μ`. -/
theorem teofilova_curv_2132 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 2 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 2 x) =
      -2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{3023} = -2 λ μ`. -/
theorem teofilova_curv_3023 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) =
      -2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-- Essential curvature component `R_{3123} = -2 λ μ`. -/
theorem teofilova_curv_3123 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).curv x (teofilovaFrame lam mu 3 x)
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) =
      -2 * lam * mu :=
  curv_eval_eq (by norm_num [curvLL, curvLM, curvMM, curvSgnZ, curvIdxZ,
    curvMatLL, curvMatLM, curvMatMM]; ring)

/-! ### 5. Ricci Tensor and Scalar Curvatures -/

private def ricLL : Fin 4 → Fin 4 → ℤ :=
  ![![-4, -2, 0, 0], ![-2, -4, 0, 0], ![0, 0, 0, -2], ![0, 0, -2, 0]]

private def ricMM : Fin 4 → Fin 4 → ℤ :=
  ![![0, -2, 0, 0], ![-2, 0, 0, 0], ![0, 0, -4, -2], ![0, 0, -2, -4]]

private def ricLM : Fin 4 → Fin 4 → ℤ :=
  ![![0, 0, 4, 4], ![0, 0, 4, 4], ![4, 4, 0, 0], ![4, 4, 0, 0]]

/-- Closed-form table of all frame components `ρ_{ij} = ρ(Xᵢ, Xⱼ)` of the Ricci tensor on
`TeofilovaGroup lam mu`. -/
def teofilovaRicciVal (lam mu : ℝ) (i j : Fin 4) : ℝ :=
  lam ^ 2 * ((![![-4, -2, 0, 0], ![-2, -4, 0, 0], ![0, 0, 0, -2], ![0, 0, -2, 0]] i j : ℤ) : ℝ) +
    lam * mu *
      ((![![0, 0, 4, 4], ![0, 0, 4, 4], ![4, 4, 0, 0], ![4, 4, 0, 0]] i j : ℤ) : ℝ) +
    mu ^ 2 * ((![![0, -2, 0, 0], ![-2, 0, 0, 0], ![0, 0, -4, -2], ![0, 0, -2, -4]] i j : ℤ) : ℝ)

/-- Definitional unfolding of `teofilovaRicciVal`. -/
theorem teofilovaRicciVal_def (lam mu : ℝ) (i j : Fin 4) :
    teofilovaRicciVal lam mu i j =
      lam ^ 2 *
          ((![![-4, -2, 0, 0], ![-2, -4, 0, 0], ![0, 0, 0, -2], ![0, 0, -2, 0]] i j : ℤ) : ℝ) +
        lam * mu *
          ((![![0, 0, 4, 4], ![0, 0, 4, 4], ![4, 4, 0, 0], ![4, 4, 0, 0]] i j : ℤ) : ℝ) +
        mu ^ 2 *
          ((![![0, -2, 0, 0], ![-2, 0, 0, 0], ![0, 0, -4, -2], ![0, 0, -2, -4]] i j : ℤ) : ℝ) :=
  by rfl

private lemma teofilovaRicciVal_eq (lam mu : ℝ) (i j : Fin 4) :
    teofilovaRicciVal lam mu i j =
      lam ^ 2 * (ricLL i j : ℝ) + lam * mu * (ricLM i j : ℝ) + mu ^ 2 * (ricMM i j : ℝ) := by
  simp only [teofilovaRicciVal_def, ricLL, ricLM, ricMM]

private lemma ricLL_formula : ∀ i j : Fin 4,
    (∑ m : Fin 4, nSignZ m * curvLL m i j m) = ricLL i j := by decide

private lemma ricMM_formula : ∀ i j : Fin 4,
    (∑ m : Fin 4, nSignZ m * curvMM m i j m) = ricMM i j := by decide

private lemma ricLM_formula : ∀ i j : Fin 4,
    (∑ m : Fin 4, nSignZ m * curvLM m i j m) = ricLM i j := by decide

/-- Normal-form `@[simp]` evaluation of `ricci` on `frameField (teofilovaBasis lam mu)`. -/
@[simp]
theorem teofilova_ricci_frameField (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).ricci x
        (frameField (teofilovaBasis lam mu) i x)
        (frameField (teofilovaBasis lam mu) j x) =
      teofilovaRicciVal lam mu i j := by
  rw [(teofilovaNordenStructure lam mu).ricci_eq_sum_pseudoOrthonormal x
    (frameBasisAt (teofilovaBasis lam mu) x) nordenSign nordenSign_sq
    (metric_frameBasisAt lam mu x)]
  have hsum :
      (∑ m : Fin 4, nordenSign m * (teofilovaNordenStructure lam mu).curv x
          (frameBasisAt (teofilovaBasis lam mu) x m)
          (frameField (teofilovaBasis lam mu) i x)
          (frameField (teofilovaBasis lam mu) j x)
          (frameBasisAt (teofilovaBasis lam mu) x m)) =
        lam ^ 2 * ((∑ m : Fin 4, nSignZ m * curvLL m i j m : ℤ) : ℝ) +
          lam * mu * ((∑ m : Fin 4, nSignZ m * curvLM m i j m : ℤ) : ℝ) +
          mu ^ 2 * ((∑ m : Fin 4, nSignZ m * curvMM m i j m : ℤ) : ℝ) := by
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [frameBasisAt_apply, Manifold.NordenStructure.curv_apply,
      teofilova_metric_curvatureTensor_frameField, teofilovaCurvVal_eq, nordenSign_eq_nSignZ]
    ring
  rw [hsum, ricLL_formula, ricLM_formula, ricMM_formula, teofilovaRicciVal_eq]

/-- Evaluation of `ricci` on `teofilovaFrame lam mu` at any point `x : TeofilovaGroup lam mu`. -/
theorem teofilova_ricci_frame (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i j : Fin 4) :
    (teofilovaNordenStructure lam mu).ricci x
        (teofilovaFrame lam mu i x) (teofilovaFrame lam mu j x) =
      teofilovaRicciVal lam mu i j := by simp

/-- Ricci component `ρ_{00} = -4 λ²`. -/
theorem teofilova_ricci_00 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 0 x) = -4 * lam ^ 2 := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{11} = -4 λ²`. -/
theorem teofilova_ricci_11 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 1 x) = -4 * lam ^ 2 := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{22} = -4 μ²`. -/
theorem teofilova_ricci_22 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 2 x) = -4 * mu ^ 2 := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{33} = -4 μ²`. -/
theorem teofilova_ricci_33 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 3 x) (teofilovaFrame lam mu 3 x) = -4 * mu ^ 2 := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{01} = -2 (λ² + μ²)`. -/
theorem teofilova_ricci_01 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 1 x) = -2 * (lam ^ 2 + mu ^ 2) := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{23} = -2 (λ² + μ²)`. -/
theorem teofilova_ricci_23 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 2 x) (teofilovaFrame lam mu 3 x) = -2 * (lam ^ 2 + mu ^ 2) := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{02} = 4 λ μ`. -/
theorem teofilova_ricci_02 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 2 x) = 4 * lam * mu := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{03} = 4 λ μ`. -/
theorem teofilova_ricci_03 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 0 x) (teofilovaFrame lam mu 3 x) = 4 * lam * mu := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{12} = 4 λ μ`. -/
theorem teofilova_ricci_12 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 2 x) = 4 * lam * mu := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

/-- Ricci component `ρ_{13} = 4 λ μ`. -/
theorem teofilova_ricci_13 (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).ricci x
      (teofilovaFrame lam mu 1 x) (teofilovaFrame lam mu 3 x) = 4 * lam * mu := by
  rw [teofilova_ricci_frame, teofilovaRicciVal_eq]; norm_num [ricLL, ricLM, ricMM]; ring

private lemma scalar_LL : (∑ i : Fin 4, nSignZ i * ricLL i i) = -8 := by decide
private lemma scalar_LM : (∑ i : Fin 4, nSignZ i * ricLM i i) = 0 := by decide
private lemma scalar_MM : (∑ i : Fin 4, nSignZ i * ricMM i i) = 8 := by decide

/-- Scalar curvature of `TeofilovaGroup lam mu`: `τ = -8 (λ² - μ²)`. -/
@[simp]
theorem teofilova_scalarCurv (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).scalarCurv x = -8 * (lam ^ 2 - mu ^ 2) := by
  rw [(teofilovaNordenStructure lam mu).scalarCurv_eq_sum_pseudoOrthonormal x
    (frameBasisAt (teofilovaBasis lam mu) x) nordenSign nordenSign_sq
    (metric_frameBasisAt lam mu x)]
  have hsum :
      (∑ i : Fin 4, nordenSign i * (teofilovaNordenStructure lam mu).ricci x
          (frameBasisAt (teofilovaBasis lam mu) x i)
          (frameBasisAt (teofilovaBasis lam mu) x i)) =
        lam ^ 2 * ((∑ i : Fin 4, nSignZ i * ricLL i i : ℤ) : ℝ) +
          lam * mu * ((∑ i : Fin 4, nSignZ i * ricLM i i : ℤ) : ℝ) +
          mu ^ 2 * ((∑ i : Fin 4, nSignZ i * ricMM i i : ℤ) : ℝ) := by
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frameBasisAt_apply, teofilova_ricci_frameField, teofilovaRicciVal_eq, nordenSign_eq_nSignZ]
    ring
  rw [hsum, scalar_LL, scalar_LM, scalar_MM]; norm_num; ring

private lemma J_frameField (lam mu : ℝ) (x : TeofilovaGroup lam mu) (i : Fin 4) :
    (teofilovaNordenStructure lam mu).J x (frameField (teofilovaBasis lam mu) i x) =
      jSign i • frameField (teofilovaBasis lam mu) (jIdx i) x := by
  rw [teofilovaNordenStructure_def, lieGroupNordenStructure_J_frameField]

private lemma assocScalar_LL :
    (∑ i : Fin 4, nSignZ i * jSignZ i * ricLL i (jIdxZ i)) = 0 := by decide
private lemma assocScalar_LM :
    (∑ i : Fin 4, nSignZ i * jSignZ i * ricLM i (jIdxZ i)) = 16 := by decide
private lemma assocScalar_MM :
    (∑ i : Fin 4, nSignZ i * jSignZ i * ricMM i (jIdxZ i)) = 0 := by decide

/-- Associated scalar curvature of `TeofilovaGroup lam mu`: `τ* = 16 λ μ`. -/
@[simp]
theorem teofilova_associatedScalarCurv (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).associatedScalarCurv x = 16 * lam * mu := by
  rw [(teofilovaNordenStructure lam mu).associatedScalarCurv_eq_sum_pseudoOrthonormal x
    (frameBasisAt (teofilovaBasis lam mu) x) nordenSign nordenSign_sq
    (metric_frameBasisAt lam mu x)]
  have hsum :
      (∑ i : Fin 4, nordenSign i * (teofilovaNordenStructure lam mu).ricci x
          (frameBasisAt (teofilovaBasis lam mu) x i)
          ((teofilovaNordenStructure lam mu).J x (frameBasisAt (teofilovaBasis lam mu) x i))) =
        lam ^ 2 * ((∑ i : Fin 4, nSignZ i * jSignZ i * ricLL i (jIdxZ i) : ℤ) : ℝ) +
          lam * mu * ((∑ i : Fin 4, nSignZ i * jSignZ i * ricLM i (jIdxZ i) : ℤ) : ℝ) +
          mu ^ 2 * ((∑ i : Fin 4, nSignZ i * jSignZ i * ricMM i (jIdxZ i) : ℤ) : ℝ) := by
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frameBasisAt_apply, J_frameField, map_smul, smul_eq_mul, teofilova_ricci_frameField,
      teofilovaRicciVal_eq, nordenSign_eq_nSignZ, jSign_eq_jSignZ, jIdx_eq_jIdxZ]
    ring
  rw [hsum, assocScalar_LL, assocScalar_LM, assocScalar_MM]; norm_num; ring

private lemma secondAssocScalar_LL :
    (∑ i : Fin 4, ∑ j : Fin 4,
      nSignZ i * nSignZ j * jSignZ j * jSignZ i * curvLL i j (jIdxZ j) (jIdxZ i)) = -8 := by
  decide
private lemma secondAssocScalar_LM :
    (∑ i : Fin 4, ∑ j : Fin 4,
      nSignZ i * nSignZ j * jSignZ j * jSignZ i * curvLM i j (jIdxZ j) (jIdxZ i)) = 0 := by
  decide
private lemma secondAssocScalar_MM :
    (∑ i : Fin 4, ∑ j : Fin 4,
      nSignZ i * nSignZ j * jSignZ j * jSignZ i * curvMM i j (jIdxZ j) (jIdxZ i)) = 8 := by
  decide

/-- Second associated scalar curvature of `TeofilovaGroup lam mu`: `τ** = -8 (λ² - μ²)`. -/
@[simp]
theorem teofilova_secondAssociatedScalarCurv (lam mu : ℝ) (x : TeofilovaGroup lam mu) :
    (teofilovaNordenStructure lam mu).secondAssociatedScalarCurv x = -8 * (lam ^ 2 - mu ^ 2) := by
  rw [(teofilovaNordenStructure lam mu).secondAssociatedScalarCurv_eq_sum_pseudoOrthonormal x
    (frameBasisAt (teofilovaBasis lam mu) x) nordenSign nordenSign_sq
    (metric_frameBasisAt lam mu x)]
  have hsum :
      (∑ i : Fin 4, ∑ j : Fin 4, nordenSign i * nordenSign j *
          (teofilovaNordenStructure lam mu).curv x
            (frameBasisAt (teofilovaBasis lam mu) x i)
            (frameBasisAt (teofilovaBasis lam mu) x j)
            ((teofilovaNordenStructure lam mu).J x (frameBasisAt (teofilovaBasis lam mu) x j))
            ((teofilovaNordenStructure lam mu).J x (frameBasisAt (teofilovaBasis lam mu) x i))) =
        lam ^ 2 * ((∑ i : Fin 4, ∑ j : Fin 4,
            nSignZ i * nSignZ j * jSignZ j * jSignZ i * curvLL i j (jIdxZ j) (jIdxZ i) : ℤ) : ℝ) +
          lam * mu * ((∑ i : Fin 4, ∑ j : Fin 4,
            nSignZ i * nSignZ j * jSignZ j * jSignZ i * curvLM i j (jIdxZ j) (jIdxZ i) : ℤ) : ℝ) +
          mu ^ 2 * ((∑ i : Fin 4, ∑ j : Fin 4,
            nSignZ i * nSignZ j * jSignZ j * jSignZ i *
              curvMM i j (jIdxZ j) (jIdxZ i) : ℤ) : ℝ) := by
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [frameBasisAt_apply, J_frameField, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Manifold.NordenStructure.curv_apply, teofilova_metric_curvatureTensor_frameField,
      teofilovaCurvVal_eq, nordenSign_eq_nSignZ, jSign_eq_jSignZ, jIdx_eq_jIdxZ]
    ring
  rw [hsum, secondAssocScalar_LL, secondAssocScalar_LM, secondAssocScalar_MM]; norm_num; ring

end Papers.arxiv_1104_5349

end
