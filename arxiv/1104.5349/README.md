# Lie Groups as Four-Dimensional Special Complex Manifolds with Norden Metric (`arXiv:1104.5349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marta Teofilova, *"Lie groups as four-dimensional special complex manifolds with Norden metric"* (`arXiv:1104.5349v1`), developed **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`s.

## Formalization Notes

The notes below record two statement discrepancies in Marta Teofilova, *"Lie groups as four-dimensional special complex manifolds with Norden metric"* (`main.tex`, `arXiv:1104.5349v1`), verified against the formalization in `Papers/arxiv_1104_5349/IsotropicKahlerAndWeyl.lean`.

### 1. Theorem 3.2 (`main.tex`, lines 424–427): Constant Holomorphic Sectional Curvature

- **Source statement**: After computing in `(3.13)` (lines 420–422) that the two characteristic coordinate holomorphic `2`-planes $\alpha_{13} = \mathrm{span}\{X_1, X_3\}$ and $\alpha_{24} = \mathrm{span}\{X_2, X_4\}$ have equal sectional curvatures
  $$k(\alpha_{13}) = k(\alpha_{24}) = -(\lambda^2 - \mu^2),$$
  Theorem 3.2 concludes that *"The manifold $(G, J, g)$ is of constant holomorphic sectional curvature."*
- **Note**: Equality of sectional curvatures on the two coordinate holomorphic `2`-planes $\alpha_{13}, \alpha_{24}$ holds for all $\lambda, \mu \in \mathbb{R}$, as proved in `teofilova_characteristic_holomorphic_sectionalCurv` (which also accords with the trace formula `(2.2)` evaluated at $H = -(\lambda^2 - \mu^2)$). Across *all* non-degenerate holomorphic `2`-planes in $T_x G$, however, $(G, J, g)$ has pointwise constant holomorphic sectional curvature if and only if $\lambda = 0$ and $\mu = 0$ (`teofilova_hasPointwiseConstHolomorphicSectionalCurv_iff`, `teofilova_exists_constHolomorphicSectionalCurv_iff`). By the Djelepov–Gribachev characterization (`Theorem A`, `(2.1)`), evaluating the left-hand side on $(X_1, X_2, X_2, X_1)$ forces $H_0 = 0$ and $\lambda^2 - \mu^2 = 0$, while evaluating on $(X_1, X_2, X_3, X_1)$ yields $32\lambda\mu = 0$.
- **Counterexample (`teofilova_not_constHolomorphicSectionalCurv_one_zero`)**: Take $(\lambda, \mu) = (1, 0)$ on `TeofilovaGroup 1 0` (which is connected, non-abelian, and in class $\mathcal{W}_2$). At the identity element:
  - Both characteristic holomorphic `2`-planes have sectional curvature $k(\alpha_{13}) = k(\alpha_{24}) = -1$.
  - For $u = X_1 + X_2$ (`X 0 1 + X 1 1` in `Fin 4` indexing), $J u = X_3 + X_4$ satisfies $g(u, u) = 2$ and $g(u, J u) = 0$, so $\pi_1(u, J u, J u, u) = -4 \neq 0$ and $\mathrm{span}\{u, J u\}$ is a non-degenerate holomorphic `2`-plane.
  - Direct evaluation gives $R(u, J u, J u, u) = 8$, whence
    $$k(u, J u) = \frac{8}{-4} = -2 \neq -1,$$
    witnessing `¬ ∃ H₀ : ℝ, S.HasPointwiseConstHolomorphicSectionalCurv 1 H₀`.

### 2. Theorem 3.3(iv) (`main.tex`, line 451): Zero Holomorphic Sectional Curvature in the Isotropic Kähler Equivalence

- **Source statement**: Theorem 3.3 asserts the mutual equivalence of:
  - `(i)` $(G, J, g)$ is isotropic Kähler ($\|\nabla J\|^2 = 0$);
  - `(ii)` $|\lambda| = |\mu|$;
  - `(iii)` $\tau = 0$;
  - `(iv)` *"$(G, J, g)$ is of zero holomorphic sectional curvature"*;
  - `(v)` the Weyl tensor vanishes ($W = 0$);
  - `(vi)` $R = \frac{1}{2}\psi_1(\rho)$.
- **Note**: Conditions `(i)`, `(ii)`, `(iii)`, `(v)`, and `(vi)` are each equivalent to vanishing sectional curvature on the two characteristic holomorphic `2`-planes $\alpha_{13}$ and $\alpha_{24}$ (`teofilova_isotropicKahler_tfae`). In contrast, vanishing of the holomorphic sectional curvature on *all* non-degenerate holomorphic `2`-planes everywhere holds if and only if $\lambda = 0$ and $\mu = 0$ (`teofilova_forall_holomorphicSectionalCurv_eq_zero_iff`), which is strictly stronger and characterizes the Kähler–Norden subfamily $\mathcal{W}_0$ (`isW0_teofilovaNordenStructure_iff`).
- **Counterexample (`teofilova_isotropicKahler_one_one_counterexample`)**: Take $(\lambda, \mu) = (1, 1)$ on `TeofilovaGroup 1 1` (connected, non-abelian, and in class $\mathcal{W}_2 \setminus \mathcal{W}_0$). Then `(i)`, `(ii)` ($|1| = |1|$), `(iii)` ($\tau = 0$), vanishing on the characteristic planes ($k(\alpha_{13}) = k(\alpha_{24}) = 0$), `(v)` ($W = 0$), and `(vi)` ($R = \frac{1}{2}\psi_1(\rho)$) all hold globally. Yet for $u = 2 X_1 + X_4$ (`(2 : ℝ) • X 0 1 + X 3 1` in `Fin 4` indexing) at the identity:
  - $J u = 2 X_3 - X_2$, $g(u, u) = 3$, and $g(u, J u) = 0$, so $\pi_1(u, J u, J u, u) = -9 \neq 0$ and $\mathrm{span}\{u, J u\}$ is a non-degenerate holomorphic `2`-plane.
  - Direct evaluation gives $R(u, J u, J u, u) = -48$, whence
    $$k(u, J u) = \frac{-48}{-9} = \frac{16}{3} \neq 0,$$
    witnessing `¬ S.HasPointwiseConstHolomorphicSectionalCurv 1 0`.

## Source & Attribution

- **Title**: *Lie groups as four-dimensional special complex manifolds with Norden metric*
- **Author(s)**: Marta Teofilova
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1104.5349 (`arXiv:1104.5349v1`); Math. Educ. Math., Proc. of 39th Spring Conference of UBM, Albena, 06-11.04.2010, 154-159
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

The formalization covers all compiled mathematical definitions, constructions, calculations, and theorems in Sections 1–3 of `main.tex` (`arXiv:1104.5349v1`) under standard Lean axioms:

- **Section 1–2 (General Norden & Holomorphic Curvature Theory)**: Signature `(n, n)` of Norden metrics, the fundamental `(0, 3)`-tensor `F`, Lie 1-forms `θ, θ*`, Ganchev–Borisov classes `𝒲₀, 𝒲₁, 𝒲₂, 𝒲₃`, the Djelepov–Gribachev 12-term characterization (`Theorem A`), the trace formula `(2.2)`, the Bochner-type norm identities `(2.3)`–`(2.4)` on `𝒲₂` and `𝒲₃`, Theorem 2.1 (`normSqCovDerivJ = ±8 n² H`), and Corollary 2.2 (assuming positive complex half-dimension `0 < S.halfDim`, whose necessity is witnessed on a `0`-dimensional Norden manifold).
- **Section 3 (4-Dimensional Left-Invariant `𝒲₂` Lie Groups)**: The left-invariant `(2, 2)`-Norden structure on 4-dimensional Lie groups, Levi-Civita and `F_{ijk}` bracket formulas, Nijenhuis and Lie 1-form structure-constant equations, Theorem 3.1, the connected simply connected two-parameter solvable Lie group family `TeofilovaGroup lam mu`, explicit tables for `∇`, `F`, `‖∇J‖²`, `R`, `ρ`, `τ`, `τ*`, characteristic 2-planes, Weyl tensor `W`, and the six-way isotropic Kähler equivalence of Theorem 3.3.
- **Discrepancies in Theorems 3.2 and 3.3(iv)**: Two unrestricted claims in Section 3 concerning constant/vanishing holomorphic sectional curvature across *all* non-degenerate holomorphic 2-planes do not hold away from `(λ, μ) = (0, 0)`. Both claims are formalized in two complementary forms — the valid restriction to the characteristic holomorphic 2-planes `α₁₃, α₂₄`, and the sharp characterization (`λ = 0 ∧ μ = 0`) across all non-degenerate holomorphic 2-planes — accompanied by explicit counterexamples at `(1, 0)` and `(1, 1)` in `## Formalization Notes`.

## Canonical Carriers & Module Map

The formalization builds on `TauCeti.AlmostComplexStructure`, `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `TauCeti.SemidirectProdR`, `LinearMap.BilinForm.kulkarniNomizu`, and `Manifold.NordenStructure`.

### Paper Modules (`Papers/arxiv-1104.5349/`)

- [`../arxiv-1104.5349.lean`](Papers/arxiv_1104_5349/) — root export module for `Papers.arxiv_1104_5349`.
- [`ConstantHolomorphicCurvature.lean`](Papers/arxiv_1104_5349/ConstantHolomorphicCurvature.lean) — Section 2 (`Theorem A`, `(2.2)`–`(2.4)`, Theorem 2.1, Corollary 2.2, non-vacuity and `0`-dim guard sharpness).
- [`FrameAlgebra.lean`](Papers/arxiv_1104_5349/FrameAlgebra.lean) — Section 3 frame signs, `frameAlmostComplex`, `frameMetricBilin`, structure constants `structConst`, `frameNablaAlg`, Nijenhuis components `N_{01}^k`, and `IsSpecialComplexStructConst`.
- [`LeftInvariantW2.lean`](Papers/arxiv_1104_5349/LeftInvariantW2.lean) — Section 3 smooth left-invariant Norden Lie group structure `lieGroupNordenStructure`, Levi-Civita identity, `F_{ijk}` formulas, Lie 1-form `θ`, and Theorem 3.1.
- [`SolvableGroupModel.lean`](Papers/arxiv_1104_5349/SolvableGroupModel.lean) — Section 3 two-parameter connected simply connected solvable Lie group `TeofilovaGroup lam mu`, basis `teofilovaBasis lam mu`, two-step solvability, and `IsW2` verification.
- [`SolvableGroupCurvature.lean`](Papers/arxiv_1104_5349/SolvableGroupCurvature.lean) — Section 3 closed-form components of `∇`, `F`, `‖∇J‖²`, `R`, `ρ`, `τ`, `τ*`, `τ**`, and `𝒲₀` characterization.
- [`IsotropicKahlerAndWeyl.lean`](Papers/arxiv_1104_5349/IsotropicKahlerAndWeyl.lean) — Section 3 characteristic 2-planes, `k(α₁₃)`, `k(α₂₄)`, Weyl tensor `W`, six-way isotropic Kähler TFAE, sharp constant/vanishing holomorphic curvature characterizations, and `(1, 0)` / `(1, 1)` counterexamples.

### Supporting Reusable Norden Modules (`PaperLib/Geometry/Complex/Norden/`)

- `PaperLib/Geometry/Complex/Norden/Basic.lean` — pointwise `IsNordenMetric`, neutral `(n, n)` signature, `Manifold.NordenStructure`, `tensorF`, `leeFormTheta`, `normSqCovDerivJ`, and Ganchev–Borisov classes `𝒲₀, 𝒲₁, 𝒲₂, 𝒲₃`.
- `PaperLib/Geometry/Complex/Norden/LeftInvariant.lean` — left-invariant Norden structures on Lie groups, Milnor–Koszul `F` and Nijenhuis formulas, and flat neutral `ℝ⁴` model `stdNordenStructure4`.
- `PaperLib/Geometry/Complex/Norden/Curvature.lean` — Kulkarni–Nomizu operators `ψ₁, π₁, π₂`, holomorphic/totally real 2-planes, Djelepov–Gribachev operator `djelepovLHS`, `curv`, `ricci`, `scalarCurv`, `associatedScalarCurv`, `secondAssociatedScalarCurv`, and trace-free `weylTensor`.
- `PaperLib/Geometry/Complex/Norden/HolomorphicCurvature.lean` — indefinite `sectionalCurv`, Djelepov–Gribachev characterization of pointwise constant holomorphic sectional curvature, and dual-basis trace identity `4 n² H₀ = τ + τ**`.
- `PaperLib/Geometry/Complex/Norden/KahlerCurvature.lean` — `𝒲₀` curvature symmetries and flat neutral `ℝ⁴` curvature witnesses.
- `PaperLib/Geometry/Complex/Norden/NormIdentities.lean` — second covariant derivative `∇²J`, Ricci identity, and Bochner-type norm identities `‖∇J‖² = ±2 (τ + τ**)` on `𝒲₂` and `𝒲₃`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1104_5349'
lake exe axioms --module 'Papers.arxiv_1104_5349'
```
