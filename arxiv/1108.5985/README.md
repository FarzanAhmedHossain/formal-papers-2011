# Formalization of `arXiv:1108.5985`

Lean 4 (`v4.36.0`) formalization of *"An Oracle-based, Output-sensitive Algorithm for Projections of Resultant Polytopes"* by Ioannis Z. Emiris, Vissarion Fisikopoulos, Christos Konaxis, and Luis Peñaranda.

## Source & Attribution

- **Title**: *An Oracle-based, Output-sensitive Algorithm for Projections of Resultant Polytopes*
- **Author(s)**: Ioannis Z. Emiris, Vissarion Fisikopoulos, Christos Konaxis, Luis Peñaranda
- **Copyright**: Copyright © 2011 Ioannis Z. Emiris, Vissarion Fisikopoulos, Christos Konaxis, Luis Peñaranda (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1108.5985 (`arXiv:1108.5985`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers **100% of the original mathematical definitions, lemmas, algorithms, theorems, determinant reductions, and worked examples** proved in `arXiv:1108.5985` (Sections 2–4: homogeneity linear reconstruction, Lemmas 2–7, Algorithm 1, Theorem 1, volume approximation guarantee, Cayley block-determinant reduction, and Examples 1–5).

Section 2 also recalls four classical background results from external literature without proof in the paper (GKZ secondary polytope & Cayley trick `[GKZ]`, Sturmfels's extreme monomial formula `[St94]`, GKZ Minkowski-summand / dimension characterization `[GKZ]`, and Jensen–Yu Lemma 3.20 `[JensenYu11]`); the underlying combinatorial carriers (Cayley embedding, essentiality, mixed cells, GKZ and resultant vectors) are formalized in `Cayley.lean`, while those external background theorems are not duplicated or axiomatized. Section 5 reports C++ software engineering benchmarks and timings, which are empirical and out of scope for theorem proving.

Built directly on canonical carriers from `Mathlib` (`EuclideanSpace`, `Affine.Simplex`, `convexHull`, `Polynomial.resultant`, `Matrix.det`, `MeasureTheory.Measure`) and `CslibFrontier` (`Cslib.Polyhedra.IsPolytope`, `Cslib.Polyhedra.IsPolytopeFace`, `Cslib.CostIsBigO`).

## Module & Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_1108_5985.*`) | Module | Status |
| --- | --- | --- | --- |
| Cayley basis & pointset (`Eq. 1`, L133–139) | `cayleyBasisVec`, `cayleyPointSet`, `card_cayleyPointSet`, `affineIndependent_cayleyBasisVecReal` | `Cayley.lean` | Proved |
| Essential supports & `2n + 1 ≤ \|𝒜\|` (L554–560) | `IsEssential`, `IsEssential.two_mul_add_one_le_card` | `Cayley.lean` | Proved |
| Normalized volume, mixed cells, `φ_T`, `ρ_T` (`Eq. 2, 5`, L491–626) | `normalizedVol`, `IsIMixed`, `IsAMixed`, `gkzVector`, `resultantVector`, `resultantVector_le_gkzVector` | `Cayley.lean` | Proved |
| Homogeneity linear reconstruction (L680–699) | `homogeneityMatrix`, `homogeneity_reconstruct`, `homogeneity_proj_bijective` | `Cayley.lean` | Proved |
| Symbolic perturbation & vertex oracle (L860–914) | `lexMaxVertex`, `exists_perturbedDir_exposedFace_eq_singleton`, `IsVertexOracle`, `isVertexOracle_lexMaxVertex` | `PolytopeGeometry.lean` | Proved |
| **Lemma 2** (`Lpointonboundary`, L884–914) | `lemma_Lpointonboundary`, `image_exposedFace_adjoint_eq`, `exposedFace_subset_frontier` | `PolytopeGeometry.lean` | Proved |
| Facets, legal hyperplanes & irredundant H-rep (L918, 952–954) | `OrientedHyperplane`, `SameNormalDir`, `IsFacet`, `SupportsFacet`, `IsLegal`, `facetHyperplanes`, `polytope_eq_inter_unitFacetHyperplanes` | `FacetGeometry.lean` | Proved |
| **Lemma 3** (`Linit`, L926–945) | `lemma_Linit`, `InitExpandStep.affineIndependent`, `exists_outside_of_dim_lt_finrank` | `Algorithm.lean` | Proved |
| **Lemma 4** (`Noparallel`, L990–1003) | `lemma_Noparallel` (sharpness: `noparallel_antiparallel_counterexample`) | `Algorithm.lean`, `Examples.lean` | Proved |
| **Lemma 5** (`Lwcriterion`, L1045–1062) | `lemma_Lwcriterion`, `lemma_Lwcriterion_legal`, `oracle_mem_verts_iff_mem_inter_plane` | `Algorithm.lean` | Proved |
| **Algorithm 1** (`AlgComputeP`, L1005–1041) & **Lemma 6** (`Loneperhplane`, L1071–1102) | `AlgState`, `AlgState.step`, `AlgReach`, `algorithm1_correct_and_lemma_Loneperhplane`, `lemma_Loneperhplane`, `computeProjectedPolytope_end_to_end` | `Algorithm.lean` | Proved |
| Volume approximation guarantee (L1172–1184) | `outerApprox`, `subset_outerApprox`, `volume_approx_guarantee` | `Algorithm.lean` | Proved |
| Triangulation bounds `\|𝒜\| ≤ (2n+1) s_𝒜`, `\|Π^H\| ≤ (m+1) s_Π` (L1133–1135) | `card_cayley_le_mul_triangSize`, `numFacets_le_mul_triangSize` | `Complexity.lean` | Proved |
| **Theorem 1** (`Ttotalcomplexity`, L1119–1144) | `vtx_cost_isBigO`, `theorem_Ttotalcomplexity_exact`, `theorem_Ttotalcomplexity`, `theorem_Ttotalcomplexity_geometric`, `theorem_Ttotalcomplexity_tildeO` | `Complexity.lean` | Proved |
| Laplace expansions & uncached `O(k!)` bound (L1222–1236, 1301–1306) | `orientationDet_laplace_expansion`, `volumeDet_laplace_expansion`, `laplaceOps_le_seven_mul_factorial` | `HashedDeterminants.lean` | Proved |
| **Lemma 7** (unlabeled, L1307–1311) | `evalVolumeHashed_val`, `evalOrientationHashed_val`, `lemma_hashed_volume_O1`, `lemma_hashed_orientation_On` | `HashedDeterminants.lean` | Proved |
| Cayley block-determinant reduction (L1335–1348) | `cayleyMinor_det_eq_zero_of_zero_row`, `cayleyMinor_block_reduction` | `HashedDeterminants.lean` | Proved |
| **Examples 1–5** & non-vacuity witnesses | `examBicubic_*`, `examGenRes_*`, `examUres_*`, `examBuchberger_*`, `examHash_*`, `witness_*` | `Examples.lean` | Proved |

## Formalization Notes

The following minor notational or arithmetic discrepancies in `arXiv:1108.5985` were observed during formalization and are recorded with compiling witnesses in `Examples.lean`:

1. **Example 1 (`main.tex:311–318`, `arXiv:1108.5985`)**: The convex hull of the six printed vertices `{(0,0,1), (0,1,0), (1,0,0), (0,0,9), (0,18,0), (18,0,0)}` equals `{(x, y, z) ≥ 0 | x + y + z ≥ 1, x + y + 2z ≤ 18}` (`examBicubic_polytope_eq`), which excludes `(0, 0, 0)` and contains **714** lattice points (`examBicubic_lattice_card`). Including the constant-term exponent `(0, 0, 0)` gives the **715** lattice points (`examBicubic_latticeWithOrigin_card`) matching the 715-term degree-18 implicit equation.
2. **Example 3 (`main.tex:765–773`, `arXiv:1108.5985`)**: Over `ℝ`, the roots of `x₁² + x₂² - 4 = 0` and `x₁ - x₂ + 2 = 0` are `(0, 2)` and `(-2, 0)` (`examUres_roots_and_ures`), yielding the `u`-resultant `2(u₀ - 2 u₁)(u₀ + 2 u₂)` rather than `2(u₀ + 2 u₁)(u₀ - 2 u₂)` as printed at `main.tex:772–773` (a sign swap on `(u₁, u₂)`). Both polynomials share the identical Newton polytope `conv{(2,0,0), (1,1,0), (1,0,1), (0,1,1)} ⊂ conv{(2,0,0), (0,2,0), (0,0,2)}` (`examUres_newtonPolytope_ssubset`).
3. **Example 4 (`main.tex:807–820`, `arXiv:1108.5985`)**: For `f₀ = c₀₀ - c₀₁ x₁ x₂` (whose support is `{(0,0), (1,1)}`, printed as `(1,2)` at `main.tex:809`) and resultant `ℛ = -c₀₀⁴ c₁₁² c₂₁ + c₀₁⁴ c₁₀² c₂₀`, specializing `(c₀₀, c₀₁, c₁₀, c₁₁, c₂₀, c₂₁) ↦ (y₁, 1, y₂, 1, y₃, 1)` yields the implicit equation `-y₁⁴ + y₂² y₃ = 0` (`examBuchberger_implicit_eq`), whereas specializing `(c₀₁, c₁₁, c₂₁)` to `(-1, -1, -1)` as printed at `main.tex:816` gives `+y₁⁴ + y₂² y₃`, which evaluates to `2 ≠ 0` at `(x₁, x₂) = (1, 1)` (`examBuchberger_printed_sign_counterexample`).
4. **Lemma 4 (`main.tex:990–1003`, `arXiv:1108.5985`)**: Consistent with Algorithm 1's set `W` of outer normals (`main.tex:978–987`), "parallel" in Lemma 4 refers to positively parallel outer normals (`OrientedHyperplane.SameNormalDir`, formalized in `lemma_Noparallel`). Opposite-normal parallel facets (`IsParallel` with `¬ SameNormalDir`) need not be legal, as witnessed on `[0, 1]² ⊆ [-1, 1] × [0, 1]` (`noparallel_antiparallel_counterexample`).
5. **Example 2 (`main.tex:729`, `arXiv:1108.5985`)**: For `f₁ = b₁ x² + b₀`, the support is `{2, 0}` (printed as `{1, 0}` at `main.tex:729`); the stated Sylvester resultant `a₁² b₁ b₀ + a₀² b₁² - 2 a₂ a₀ b₁ b₀ + a₂² b₀²` is exact (`examGenRes_resultant`).

## Building & Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_1108_5985'
lake exe axioms --module 'Papers.arxiv_1108_5985'
lake exe runLinter --no-build
```
