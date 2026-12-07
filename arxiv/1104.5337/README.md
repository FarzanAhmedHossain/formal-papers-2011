# Formalization of `arXiv:1104.5337v1`: Complex Connections on Conformal Kähler Manifolds with Norden Metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marta Teofilova's paper *"Complex connections on conformal Kähler manifolds with Norden metric"* (`arXiv:1104.5337v1`, `main.tex`, 2011-04-28).

All declarations and proofs in this formalization are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Every definition, construction, formula, proposition, theorem, corollary, and Section 5 example from the source paper is formalized on shared smooth manifold, covariant derivative, and Norden-geometry carriers, with six statement/typographical discrepancies documented in [Formalization Notes](#formalization-notes), refuted literally in [`Counterexamples.lean`](Papers/arxiv_1104_5337/Counterexamples.lean), and proved in sharp repaired form alongside an explicit six-dimensional joint non-vacuity witness.

## Source & Attribution

- **Title**: *Complex connections on conformal Kähler manifolds with Norden metric*
- **Author(s)**: Marta Teofilova
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1104.5337 (`arXiv:1104.5337v1`); Proc. of The International Workshop on Complex Structures, Integrability and Vector Fields, Sofia, Bulgaria, 13-17 September 2010, AIP Conference Proceedings
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Shared Domain Carriers (`PaperLib/`)

- `PaperLib/Geometry/Complex/NordenMetric.lean`: Pointwise Norden metrics (`IsNordenMetric`, `associatedNordenMetric`, neutral signature `(n, n)`), smooth `AlmostComplexNordenStructure`, fundamental tensor `F`, basis-free Lee `1`-forms `θ`, `θ*`, Lee vector `Ω`, covariant derivative `∇θ`, Nijenhuis integrability, Ganchev–Borisov classes `𝒲₀, 𝒲₁, 𝒲₂, 𝒲₃, 𝒲₁⁰`, and left-invariant Norden structures on Lie groups.
- `PaperLib/Geometry/Complex/NordenCurvature.lean`: Curvature-like and Kähler curvature-like `(0, 4)`-tensors, Kulkarni–Nomizu operators `ψ₁, ψ₂, π₁, π₂, π₃` (via `LinearMap.BilinForm.kulkarniNomizu` and `LanczosIdentity`), Ricci and scalar invariants `ρ, τ, τ*`, the pseudo-Riemannian Weyl tensor `W` (bridged to `ContMDiffNondegenerateMetric.weylTensor`), the Kähler–Norden Bochner tensor `B`, and smooth lowered curvature bridged to `ContMDiffNondegenerateMetric.riemannTensor`.
- `PaperLib/Geometry/Complex/NordenConformal.lean`: Exterior derivatives (`TauCeti.mextDerivₗ`), pluriharmonic functions (`IsPluriharmonicFunction`), conformal Norden metrics `ḡ = e^{2u} g` (via `ContMDiffNondegenerateMetric.conformalScale`), Levi-Civita and curvature transformation laws (via `ConformalChange`), and conformal invariance of `𝒲₁` and `𝒲₁⁰`.

### Paper Formalization (`Papers/arxiv_1104_5337/` and `Papers/arxiv_1104_5337.lean`)

- [`Papers/arxiv_1104_5337.lean`](Papers/arxiv_1104_5337/): Top-level umbrella re-exporting all seven paper modules.
- [`Defs.lean`](Papers/arxiv_1104_5337/Defs.lean): Coefficient records (`ComplexCoeff`, `symmCoeff`, `yanoCoeff`, `naturalCoeff`, `canonicalBCoeff`, `canon0Coeff`, `teofilova2009Coeff`), predicates `IsAlmostComplexConnection` (Definition 3.1) and `IsNaturalConnection` (Definition 3.2), deformation tensor `Q` (eq. `(3.2)`), connections `∇'` (eq. `(3.1)`), `∇''` (eq. `(3.5)`), Yano, `∇'''` (eq. `(3.7)`), `B`, `∇⁰` (eq. `(3.8)`), `C^∞` regularity, Theorem 3.1 on `𝒲₁`-manifolds (`isAlmostComplexConnection_complexConnection`, `isAlmostComplexConnection_teofilova2009`), and `(0, 4)`-curvature tensors `R'` and `R⁰`.
- [`Connections.lean`](Papers/arxiv_1104_5337/Connections.lean): Torsion `T'` (eq. `(3.3)`), cyclic identities (eq. `(3.4)`), torsion-freeness of `∇''` and Yano connection, covariant derivatives of `g` and `g̃` (eq. `(3.6)`), naturality of `∇'''`, `B`, and `∇⁰`, torsion of `∇⁰`, and sharp symmetry (Theorem 3.2) and naturality (Theorem 3.3) characterizations in dimensions `2n ≥ 4` and `2n = 2`.
- [`Curvature.lean`](Papers/arxiv_1104_5337/Curvature.lean): Curvature transformation (eq. `(3.12)`), Proposition 3.1 (eqs. `(3.9)`–`(3.10)`), Proposition 3.2 (eq. `(3.11)`, `W(R⁰) = W(R)`), formulas `(3.13)`–`(3.14)` and `(3.15)`–`(3.16)`, Theorem 3.4 and Corollary 3.1 (with sharp pointwise linear-independence converses), the two-parameter `𝒲₁` remark (`dθ* = 0`), Corollary 3.2 (Weyl invariance), and Theorem 3.5 (eq. `(3.17)`, `B(R') = B(R⁰)` for `2n ≥ 6`).
- [`Conformal.lean`](Papers/arxiv_1104_5337/Conformal.lean): Conformal transformations (eqs. `(4.1)`–`(4.2)`), Lemma 4.1 (eq. `(4.3)`), formula `(4.4)` (`∇̄⁰ = ∇⁰ + du ⊗ id`), Theorem 4.1 (eq. `(4.5)`, `R̄⁰ = e^{2u} R⁰`, generalized to arbitrary smooth Norden manifolds), conformal Kähler specialization (`θ̄ = 0`), Theorem 4.2 (eq. `(4.6)`, Bochner conformal invariance), and Corollary 4.1 (`R̄' = e^{2u} R'` when `λ₅ = λ₆ = λ₇ = λ₈ = 0`).
- [`LieGroup.lean`](Papers/arxiv_1104_5337/LieGroup.lean): Connected 4D solvable Lie group `Semidirect4 lam mu` (`ℂ × ℂ` with `(w₁, z₁) * (w₂, z₂) = (w₁ + w₂, z₁ + exp((λ + iμ)w₁) z₂)`), left-invariant Norden structure `lieNorden lam mu` (eqs. `(5.1)`–`(5.2)`), Lie bracket (eq. `(5.3)`), Levi-Civita components (eq. `(5.5)`) via Koszul's formula (eq. `(5.4)`), fundamental tensor components (eq. `(5.6)`), Lee forms (eq. `(5.7)`), Lee vector (eq. `(5.8)`), Proposition 5.1 (`𝒲₁⁰` proof), and canonical connection components (eq. `(5.9)`).
- [`LieExample.lean`](Papers/arxiv_1104_5337/LieExample.lean): Curvature calculations on `Semidirect4 lam mu`: `R⁰ = 0`, `R = (1/4) ψ₁(A)` (eq. `(5.10)`), tracelessness of `S₁, S₂, S₃` (`ψ₁ - ψ₂` vanishing in dimension `4`), 6-parameter flatness `R' = 0` (repaired Proposition 5.2), and explicit nonzero formulas for `S₁, S₂, S₃` and `R'`.
- [`Counterexamples.lean`](Papers/arxiv_1104_5337/Counterexamples.lean): Explicit 2D and 4D flat/conformal Kähler models (`flatNorden2`, `conformalNorden2`, `flatNorden4`), literal counterexamples for all six source discrepancies, and the 6D conformal Kähler joint non-vacuity witness `nonvacuity_sixDim_conformalKahler`.

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_1104_5337` |
| :--- | :--- |
| §2 Eqs. `(2.1)`–`(2.15)`, `N`, `𝒲₀–𝒲₃` | `Norden.AlmostComplexNordenStructure`, `tensorF`, `leeFormTheta`, `leeFormThetaStar`, `leeVector`, `IsKahlerNorden`, `IsW1`, `IsW2`, `IsW3`, `IsConformalKahlerNorden`, `IsCurvatureLikeTensor`, `IsKahlerCurvatureLikeTensor`, `psi1`, `psi2`, `pi1`, `pi2`, `pi3`, `weylTensor`, `bochnerTensor`, `conformalNordenStructure` |
| Definition 3.1 (`main.tex:272`) | `IsAlmostComplexConnection` |
| Theorem 3.1 (`main.tex:279-302`), Eqs. `(3.1)`–`(3.2)` | `ComplexCoeff`, `deformationTensor`, `complexConnection`, `contMDiffCovariantDerivative_complexConnection`, `isAlmostComplexConnection_complexConnection` |
| Remark (`main.tex:310-313`, 2-param family) | `teofilova2009Coeff`, `isAlmostComplexConnection_teofilova2009` |
| Eqs. `(3.3)`–`(3.4)` (`main.tex:320-334`) | `complexConnection_torsion_eq`, `torsionLower`, `torsionLower_cyclic` |
| Theorem 3.2 (`main.tex:338-343`), Eq. `(3.5)`, Yano | `symmCoeff`, `symmConnection`, `yanoCoeff`, `yanoConnection`, `symmConnection_torsion_eq_zero`, `yanoConnection_torsion_eq_zero`, `complexConnection_torsion_eq_zero_iff`, `complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one` |
| Definition 3.2 (`main.tex:366-370`) | `IsNaturalConnection`, `isNaturalConnection_iff_metrics` |
| Eq. `(3.6)` (`main.tex:376-387`) | `derivBilinearTensor_complexConnection_metric`, `derivBilinearTensor_complexConnection_associatedMetric_eq` |
| Theorem 3.3 (`main.tex:390-395`), Eq. `(3.7)`, `B`, Eq. `(3.8)` | `naturalCoeff`, `naturalConnection`, `canonicalBConnection`, `canonConnection0`, `isNaturalConnection_naturalConnection`, `isNaturalConnection_complexConnection_iff`, `isNaturalConnection_complexConnection_iff_of_halfDim_eq_one`, `isNaturalConnection_canonicalBConnection`, `isNaturalConnection_canonConnection0`, `canonConnection0_torsion_eq` |
| Proposition 3.1 (`main.tex:462-474`), Eqs. `(3.9)`–`(3.10)` | `canonTensorP`, `canonCurvTensor4_eq`, `isKahlerCurvatureLikeTensor_canonCurvTensor4` |
| Eq. `(3.11)`, Proposition 3.2 (`main.tex:480-489`) | `weylTensor_canonCurvTensor4` |
| Eq. `(3.12)` (`main.tex:500-506`) | `complexCurvTensor4_eq_add_deformation` |
| Eqs. `(3.13)`–`(3.14)` (`main.tex:512-542`) | `curvatureA1`, `curvatureA2`, `complexCurvTensor4_eq_canon_add` |
| Theorem 3.4 (`main.tex:549-583`), Eqs. `(3.15)`–`(3.16)` | `curvatureS1`, `curvatureS2`, `curvatureS3`, `complexCurvTensor4_eq_sixParam`, `isKahlerCurvatureLikeTensor_complexCurvTensor4_of_sixParam`, `isKahlerCurvatureLikeTensor_complexCurvTensor4_iff_span`, `sixParam_of_isKahlerCurvatureLikeTensor` |
| Corollary 3.1 (`main.tex:587-592`) | `complexCurvTensor4_eq_canon_of_zero`, `zero_params_of_complexCurvTensor4_eq_canon` |
| Remark (`main.tex:594-598`) | `twoParamZeroCurv_eq_canon` |
| Corollary 3.2 (`main.tex:601-606`), Theorem 3.5 & Eq. `(3.17)` (`main.tex:615-627`) | `weylTensor_complexCurvTensor4_eq`, `bochnerTensor_complexCurvTensor4_eq` |
| Eqs. `(4.1)`–`(4.2)`, Lemma 4.1 & Eq. `(4.3)` (`main.tex:641-667`) | `conformalLeviCivita_eq_apply`, `conformal_leeFormTheta_eq`, `conformal_leeVector_eq`, `conformal_curvTensor4_eq` |
| Eq. `(4.4)`, Theorem 4.1 & Eq. `(4.5)` (`main.tex:674-689`) | `conformalShiftOneForm`, `canonConnection0_conformal_apply`, `canonConnection0_conformal_eq_addOneForm`, `canonCurvTensor4_conformal_eq` |
| `θ̄ = 0` specialization (`main.tex:693-699`), Theorem 4.2 & Eq. `(4.6)` (`main.tex:703-712`), Corollary 4.1 (`main.tex:720-726`) | `complexConnection_conformal_eq_leviCivita_of_leeFormTheta_eq_zero`, `complexCurvTensor4_conformal_eq_canon_of_leeFormTheta_eq_zero`, `bochnerTensor_complexCurvTensor4_conformal_eq`, `complexCurvTensor4_conformal_eq_of_zero` |
| §5 Eqs. `(5.1)`–`(5.8)`, Proposition 5.1 (`main.tex:814-817`), Eq. `(5.9)` | `Semidirect4`, `lieNorden`, `bracket_semidirect4`, `lieNorden_cov_*`, `lieNorden_F_components`, `lieNorden_theta_components`, `lieNorden_leeVector_eq`, `lieNorden_J_leeVector_eq`, `lieNorden_isConformalKahlerNorden`, `lieNorden_canon0_*` |
| §5 `R⁰ = 0`, Eq. `(5.10)` (`R = (1/4)ψ₁(A)`), Proposition 5.2 (`main.tex:834-848`) | `canonCurvTensor4_lieNorden_eq_zero`, `lieTensorA`, `lieNorden_curvTensor4_eq`, `complexCurvTensor4_lieNorden_eq_zero_of_sixParam`, `lieNorden_curvatureS{1,2,3}_ne_zero`, `lieNorden_complexCurvTensor4_ne_zero_example` |

## Formalization Notes

Six statement or typographical discrepancies in `main.tex` are disproved literally under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_1104_5337/Counterexamples.lean) and resolved with sharp repaired statements in [`Connections.lean`](Papers/arxiv_1104_5337/Connections.lean), [`Curvature.lean`](Papers/arxiv_1104_5337/Curvature.lean), [`LieGroup.lean`](Papers/arxiv_1104_5337/LieGroup.lean), and [`LieExample.lean`](Papers/arxiv_1104_5337/LieExample.lean); full details and line citations follow below:

1. Missing `2n ≥ 4` and `θ ≠ 0` hypotheses in the "only if" direction of Theorem 3.2 (`main.tex:338-343`).
2. Missing `2n ≥ 4` and `θ ≠ 0` hypotheses in the "only if" direction of Theorem 3.3 (`main.tex:390-395`).
3. Missing `2n ≥ 6` / pointwise linear-independence hypotheses in the "only if" directions of Theorem 3.4 (`main.tex:549-554`) and Corollary 3.1 (`main.tex:587-592`), both failing on the 4D Lie group `(G, J, g)` (`disproof_thm1_only_if`, `disproof_cor_only_if`) and jointly inhabited in 6D (`nonvacuity_sixDim_conformalKahler`).
4. Typographical slip `∇_{e₂} e₃ = μ e₁ + λ e₄` instead of `μ e₂ + λ e₄` in Equation `(5.5)` (`main.tex:774`).
5. Typographical slip `∇⁰_{e₄} e₄ = -λ e₃` instead of `μ e₃` (with `∇⁰_{e₃} e₄ = -λ e₃` omitted) in Equation `(5.9)` (`main.tex:831`).
6. Section 5 (`main.tex:841-848`) and Proposition 5.2: `S₁, S₂, S₃` are generically nonzero (traceless, giving `(ψ₁ - ψ₂)(S_k) = 0` in 4D), and flatness `R' = 0` holds for the 6-parameter family `λ₇ = -λ₅, λ₈ = -λ₆` rather than arbitrary 8-parameter connections (`disproof_lie_eightParam_not_flat`).

Formalization notes for Marta Teofilova, *"Complex connections on conformal Kähler manifolds with Norden metric"* (`arXiv:1104.5337v1`, `main.tex`, 2011-04-28). Every counterexample and sharp repair below is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3.2 — Symmetry Characterization "Only If" Direction (`main.tex:338-343`)

- **Source text**: *"The complex connections $\nabla'$ defined by (3.1) and (3.2) are symmetric on a $\mathcal{W}_1$-manifold with Norden metric if and only if $\lambda_1 = -\lambda_4 = \lambda_5$, $\lambda_2 = \lambda_3 - \frac{1}{2} = \lambda_6$."*
- **Discrepancy**: The "if" direction holds in all dimensions (`symmConnection_torsion_eq_zero` in `Connections.lean`), whereas the "only if" direction requires two implicit non-degeneracy assumptions:
  1. `θ ≠ 0`: on a Kähler Norden manifold (`θ = 0`), the deformation tensor `Q` vanishes identically, so every `∇'` equals the Levi-Civita connection `∇` and is torsion-free for arbitrary parameters `λᵢ`.
  2. `2n ≥ 4` (`S.halfDim ≥ 2`): in real dimension `2` (`S.halfDim = 1`), the relation `J² = -id` forces `θ(x) y - θ(y) x` and `θ(Jx) Jy - θ(Jy) Jx` to be linearly dependent, so `T'(x, y) = 0` reduces to the two conditions `λ₁ = -λ₄` and `λ₂ = λ₃ - 1/2` (`6` free parameters).
- **Disproofs (`Counterexamples.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_symm_only_if_dim2` exhibits `conformalNorden2` on `ℂ` (`halfDim = 1`, `IsConformalKahlerNorden`, `θ(0) ≠ 0`) and `c = ⟨0, 0, 1/2, 0, 1, 0, 0, 0⟩` with `T' = 0` and `λ₄ ≠ -λ₅`.
  - `Papers.arxiv_1104_5337.disproof_symm_only_if_kahler` exhibits `flatNorden4` on `ℂ × ℂ` (`halfDim = 2`, `IsConformalKahlerNorden`, `θ = 0`) and `c = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩` with `T' = 0` and `λ₂ ≠ λ₃ - 1/2`.
- **Sharp repairs (`Connections.lean`)**:
  - `Papers.arxiv_1104_5337.complexConnection_torsion_eq_zero_iff` proves the equivalence assuming `2 ≤ S.halfDim` and `∃ x, S.leeFormTheta x ≠ 0`.
  - `Papers.arxiv_1104_5337.complexConnection_torsion_eq_zero_iff_of_halfDim_eq_one` proves the exact 2D equivalence `T' = 0 ↔ λ₁ = -λ₄ ∧ λ₂ = λ₃ - 1/2` assuming `S.halfDim = 1` and `∃ x, S.leeFormTheta x ≠ 0`.

### 2. Theorem 3.3 — Naturality Characterization "Only If" Direction (`main.tex:390-395`)

- **Source text**: *"The complex connections $\nabla'$ defined by (3.1) and (3.2) are natural on a $\mathcal{W}_1$-manifold if and only if $\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$, $\lambda_7 = -\lambda_5$, $\lambda_8 = -\lambda_6$."*
- **Discrepancy**: The "if" direction holds for all `n ≥ 1` (`isNaturalConnection_naturalConnection` in `Connections.lean`), whereas the "only if" direction again omits `θ ≠ 0` and `2n ≥ 4`:
  1. When `θ = 0`, every `∇'` equals `∇`, which is natural for all parameters `λᵢ`.
  2. In real dimension `2` (`S.halfDim = 1`), the `(0, 3)`-tensor `∇' g` vanishes iff `λ₁ = -λ₅ - λ₇`, `λ₄ = λ₅ + λ₇`, `λ₂ = -λ₆ - λ₈`, and `λ₃ = -λ₆ - λ₈` (`4` free parameters).
- **Disproofs (`Counterexamples.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_natural_only_if_dim2` exhibits `conformalNorden2` (`halfDim = 1`, `IsConformalKahlerNorden`, `θ(0) ≠ 0`) and `c = ⟨-1, 0, 0, 1, 1, 0, 0, 0⟩` where `∇'` is natural despite `λ₁ ≠ 0`.
  - `Papers.arxiv_1104_5337.disproof_natural_only_if_kahler` exhibits `flatNorden4` (`halfDim = 2`, `IsConformalKahlerNorden`, `θ = 0`) and `c = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩` where `∇'` is natural despite `λ₁ ≠ 0`.
- **Sharp repairs (`Connections.lean`)**:
  - `Papers.arxiv_1104_5337.isNaturalConnection_complexConnection_iff` proves the equivalence assuming `S.IsW1`, `2 ≤ S.halfDim`, and `∃ x, S.leeFormTheta x ≠ 0`.
  - `Papers.arxiv_1104_5337.isNaturalConnection_complexConnection_iff_of_halfDim_eq_one` proves the exact 2D equivalence assuming `S.IsW1`, `S.halfDim = 1`, and `∃ x, S.leeFormTheta x ≠ 0`.

### 3. Theorem 3.4 (`main.tex:549-554`) and Corollary 3.1 (`main.tex:587-592`) — "Only If" Directions

- **Source text**:
  - Theorem 3.4 (`main.tex:549-554`): *"Let $(M, J, g)$ be a conformal Kähler manifold with Norden metric, and $\nabla'$ be the complex connection defined by (3.1) and (3.2). Then, $R'$ is a Kähler curvature-like tensor if and only if $\lambda_7 = -\lambda_5$ and $\lambda_8 = -\lambda_6$."*
  - Corollary 3.1 (`main.tex:587-592`): *"Then $R' = R^0$ if and only if $\lambda_i = 0$ for $i = 5, 6, 7, 8$."*
- **Discrepancy**: Both "if" directions hold unconditionally for `n ≥ 1` (`isKahlerCurvatureLikeTensor_complexCurvTensor4_of_sixParam` and `complexCurvTensor4_eq_canon_of_zero` in `Curvature.lean`). However, both "only if" directions fail even on conformal Kähler Norden manifolds with `θ ≠ 0`, notably on the paper's own 4-dimensional Lie group `(G, J, g)` (`lieNorden 1 0`, where `∇θ = 0` and `θ(Ω) = θ(J Ω) = 0`):
  - For general `2n ≥ 4`, `R'` is Kähler curvature-like at `x` iff `A₁ - A₂ ∈ span{g, g̃}` at `x`, where `A₁ - A₂` is a linear combination of `{∇θ, ∇θ ∘ J, θ ⊗ θ - θ* ⊗ θ*, S₃}`. Deducing `λ₇ = -λ₅` and `λ₈ = -λ₆` requires pointwise linear independence of those four bilinear forms modulo `span{g, g̃}` at some `x : M`.
  - In dimension `4` (`halfDim = 2`), `(ψ₁ - ψ₂)(S) = 0` for every traceless symmetric hybrid `(0, 2)`-tensor `S`. On `lieNorden 1 0`, `S₁`, `S₂`, `S₃`, and `θ ⊗ θ - θ* ⊗ θ*` are all traceless, and `∇θ = 0`, so `R' = 0 = R⁰` for every 6-parameter connection (`λ₇ = -λ₅`, `λ₈ = -λ₆`) and in particular `c = ⟨0, 0, 0, 0, -1, 0, 1, 0⟩` satisfies `R' = R⁰` with `λ₅, λ₇ ≠ 0`, while `c = ⟨0, 0, 0, 0, 1, 0, 1, 1/2⟩` satisfies `A₁ = A₂` identically so `R'` is Kähler curvature-like with `λ₇ ≠ -λ₅`.
  - Deducing `λ₅ = λ₆ = λ₇ = λ₈ = 0` from `R' = R⁰` in general requires `2n ≥ 6` (`3 ≤ S.halfDim`) together with pointwise linear independence of all six bilinear forms `{∇θ, ∇θ ∘ J, θ ⊗ θ - θ* ⊗ θ*, S₃, g, g̃}` at some `x : M`.
- **Disproofs (`Counterexamples.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_thm1_only_if`
  - `Papers.arxiv_1104_5337.disproof_cor_only_if`
- **Sharp repairs & joint non-vacuity (`Curvature.lean`, `Counterexamples.lean`)**:
  - `Papers.arxiv_1104_5337.isKahlerCurvatureLikeTensor_complexCurvTensor4_iff_span`
  - `Papers.arxiv_1104_5337.sixParam_of_isKahlerCurvatureLikeTensor`
  - `Papers.arxiv_1104_5337.zero_params_of_complexCurvTensor4_eq_canon`
  - `Papers.arxiv_1104_5337.nonvacuity_sixDim_conformalKahler` shows that all non-degeneracy hypotheses of both repaired theorems are jointly satisfied on the explicit 6-dimensional conformal Kähler Norden manifold `conformalNorden6` on `ℂ × ℂ × ℂ` (`halfDim = 3`, `θ(0) ≠ 0`, `θ(Ω) = 36`, `θ(J Ω) = -144`, `R⁰(0) ≠ 0`, and all six bilinear forms linearly independent at `0`).

### 4. Equation `(5.5)` — Levi-Civita Component $\nabla_{e_2} e_3$ (`main.tex:774`)

- **Source text**: Equation `(5.5)` (`main.tex:774`) prints $\nabla_{e_2} e_3 = \mu e_1 + \lambda e_4$.
- **Discrepancy**: Applying Koszul's formula `(5.4)` (`main.tex:762-763`) to metric `(5.2)` and bracket `(5.3)` gives `∇_{e₂} e₃ = μ e₂ + λ e₄` (consistent with `∇_{e₃} e₂ = -λ e₁ + μ e₃` and torsion-freeness `∇_{e₂} e₃ - ∇_{e₃} e₂ = [e₂, e₃] = λ(e₁ + e₄) + μ(e₂ - e₃)`).
- **Disproof (`Counterexamples.lean`) & repair (`LieGroup.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_lie_nabla1_e2_e3_typo` proves `∇_{e₂} e₃ ≠ e₁ + e₄` at `1 : Semidirect4 1 1`.
  - `Papers.arxiv_1104_5337.lieNorden_cov_e2_e3_ne_e3_e2` proves `∇_{e₂} e₃ ≠ ∇_{e₃} e₂` for all `(λ, μ) ≠ (0, 0)` (reflecting `[e₂, e₃] ≠ 0`).
  - `Papers.arxiv_1104_5337.lieNorden_cov_e2_e3` establishes `∇_{e₂} e₃ = μ e₂ + λ e₄` (alongside all `16` basis components of `∇`).

### 5. Equation `(5.9)` — Canonical Connection Components $\nabla^0_{e_4} e_4$ and $\nabla^0_{e_3} e_4$ (`main.tex:831`)

- **Source text**: Equation `(5.9)` (`main.tex:831`) prints $\nabla_{e_2}^0 e_4 = \nabla_{e_4}^0 e_4 = -\lambda e_3$ and omits $\nabla_{e_3}^0 e_4$.
- **Discrepancy**: Evaluating Equation `(3.8)` (`main.tex:444-445`) on the Lie algebra basis gives `∇⁰_{e₂} e₄ = ∇⁰_{e₃} e₄ = -λ e₃` and `∇⁰_{e₄} e₄ = μ e₃` (matching `-∇⁰_{e₄} eᵢ = ∇⁰_{e₁} eᵢ` across all four rows of Equation `(5.9)`).
- **Disproof (`Counterexamples.lean`) & repair (`LieGroup.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_lie_nabla01_e4_e4_typo` proves `∇⁰_{e₄} e₄ ≠ -e₃` at `1 : Semidirect4 1 1`.
  - `Papers.arxiv_1104_5337.lieNorden_canon0_e4_e4` and `Papers.arxiv_1104_5337.lieNorden_canon0_e3_e4` establish `∇⁰_{e₄} e₄ = μ e₃` and `∇⁰_{e₃} e₄ = -λ e₃`.

### 6. Proposition 5.2 and Section 5 Tensors $S_1, S_2, S_3$ (`main.tex:841-848`)

- **Source text**: Lines `841-848` state: *"Moreover, having in mind (3.16), (5.5), (5.7) and (5.8), we compute $S_1 = S_2 = S_3 = 0$. Hence, for the tensors $R'$ of the complex connections $\nabla'$ given by (3.15), it is valid $R' = 0$. Proposition 5.2: The complex connections $\nabla'$ defined by (3.1) and (3.2) are flat on $(G, J, g)$."*
- **Discrepancies**:
  1. For `(λ, μ) ≠ (0, 0)`, the tensors `S₁, S₂, S₃` are generically nonzero (e.g., `S₃(e₁, e₂) = 16(λ² - μ²)`, `S₁(e₁, e₁) = 8 λ₇ (μ² - λ²)`, `S₂(e₁, e₁) = 4 (1 - 2 λ₈) (μ² - λ²)`). Rather, they are traceless with respect to both `g` and `g̃`, and in real dimension `4` every traceless symmetric hybrid `(0, 2)`-tensor `S` satisfies `(ψ₁ - ψ₂)(S) = 0` (`psi1_sub_psi2_eq_zero_of_finrank_eq_four_of_trace_eq_zero` in `LieExample.lean`), so all `(ψ₁ - ψ₂)(S_k)` terms vanish in Equation `(3.15)`.
  2. Equation `(3.15)` governs only the 6-parameter subfamily `λ₇ = -λ₅, λ₈ = -λ₆`. On `(G, J, g)`, every connection in that 6-parameter subfamily is indeed flat (`R' = 0`), whereas a general 8-parameter complex connection defined by Equations `(3.1)` and `(3.2)` need not be flat: at `(λ, μ) = (1, 0)` and `c = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩`, we have `R'(e₁, e₂, e₁, e₂) = 2 ≠ 0`.
- **Disproofs (`Counterexamples.lean`, `LieExample.lean`) & repair (`LieExample.lean`)**:
  - `Papers.arxiv_1104_5337.disproof_lie_S1_S2_S3_nonzero` (plus explicit formulas `lieNorden_curvatureS{1,2,3}_apply` and `lieNorden_curvatureS{1,2,3}_ne_zero`).
  - `Papers.arxiv_1104_5337.disproof_lie_eightParam_not_flat` (via `lieNorden_complexCurvTensor4_ne_zero_example`).
  - `Papers.arxiv_1104_5337.complexCurvTensor4_lieNorden_eq_zero_of_sixParam` proves `R' = 0` on `Semidirect4 lam mu` for all `λ, μ ∈ ℝ` whenever `λ₇ = -λ₅` and `λ₈ = -λ₆`.
