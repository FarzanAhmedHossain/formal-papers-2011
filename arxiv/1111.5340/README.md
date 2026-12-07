# Formalization of "On the Expected Complexity of Random Convex Hulls" (`arXiv:1111.5340v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Sariel Har-Peled's paper *"On the Expected Complexity of Random Convex Hulls"* (`arXiv:1111.5340v1`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms. Every compiled definition, lemma, theorem, corollary, and remark in the source paper is proved in `namespace Papers.arxiv_1111_5340`, with two counterexamples and sharp repairs for Corollary 3.6 documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *On the Expected Complexity of Random Convex Hulls*
- **Author(s)**: Sariel Har-Peled
- **Copyright**: Copyright © 2011 Sariel Har-Peled (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.5340 (`arXiv:1111.5340v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All public declarations live in `namespace Papers.arxiv_1111_5340`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 (`main.tex:341-350`) | `lemma_area_to_vertices` (via `efron_abstract_bound`) | `Efron.lean` |
| Theorem 2.3 (`main.tex:387-393`) | `theorem_area` (via `expectedConvexHullArea_unitDisk_ge`) | `RandomConvexHullDisk.lean` |
| Lemma 2.4 (`main.tex:508-514`) | `lemma_vertices_square` (via `expectedConvexHullArea_unitSquare_ge`) | `RandomConvexHullSquare.lean` |
| Lemma 2.5 (`main.tex:595-601`) | `lemma_triangle` (via `expectedConvexHullArea_stdTriangle_ge`) | `RandomConvexHullTriangle.lean` |
| Theorem 2.6 (`main.tex:639-643`) | `theorem_polygon_vertices`, `theorem_triangulated_polygon_vertices` | `RandomConvexHullPolygon.lean` |
| Definitions 3.1–3.5 (`main.tex:701-810`) | `IsDConvexFn`, `functionalDConvexHull`, `IsFunctionallyDConvex`, `IsDPair`, `pspan`, `leftQuadrant`, `rightQuadrant`, `leftHalfPlane`, `rightHalfPlane`, `directionQuadrants`, `translates`, `directionTranslates`, `dConvexHull`, `directionDensity` | `Defs.lean` |
| Corollary 3.6, item 1 (`main.tex:819-820`) | `dConvexHull_isDConvex` | `DirectionConvexity.lean` |
| Corollary 3.6, item 2 (`main.tex:822-823`) | `dConvexHull_mono` | `DirectionConvexity.lean` |
| Corollary 3.6, item 3 (`main.tex:825-827`) | `dConvexHull_mono_directions` + counterexample `corollary3_6_item3_counterexample_nonclosed` | `DirectionConvexity.lean`, `DirectionLimits.lean` |
| Corollary 3.6, item 4 (`main.tex:829-834`) | `dConvexHull_tendsto_convexHull`, `dConvexHull_tendsto_convexHull_compact` + counterexample `corollary3_6_item4_counterexample_nonclosed_set` | `DirectionLimits.lean` |
| Lemma 3.7 (`main.tex:845-851`) | `lemma_on_boundary` | `DirectionBoundary.lean` |
| Lemma 3.8 (`main.tex:890-900`) | `lemma_area_to_vertices_ext` | `DirectionEfron.lean` |
| Definition 3.9 (`main.tex:928-931`) | `disk` | `Defs.lean` |
| Lemma 3.10 (`main.tex:933-942`) | `lemma_big_disk` (via `exists_badEvent_big_disk`) | `GeneralizedDiskCaps.lean` |
| Definition 3.11 (`main.tex:1003-1009`) | `IsSafePoint`, `unsafeSet` | `Defs.lean` |
| Lemma 3.12 (`main.tex:1028-1038`) | `lemma_unsafe_caps` (via `unsafeSet_covered_by_caps`) | `GeneralizedDiskCaps.lean` |
| Theorem 3.13 (`main.tex:1083-1091`) | `theorem_area_x` (via `expectedDConvexHullArea_unitDisk_ge`) | `GeneralizedDiskHull.lean` |
| Corollary 3.14 (`main.tex:1287-1293`) | `corollary_rotated_square_lower_bound` | `RotatedSquareLowerBound.lean` |
| Definitions 4.1–4.4 (`main.tex:1368-1402`) | `qHull`, `openOrthant`, `translatedOrthant`, `orthantComplements`, `quadrantHull`, `IsQscExposedPoint`, `IsQscExposedSet`, `quadrantBoundaryCount` | `Defs.lean` |
| Theorem 4.5 (`main.tex:1404-1411`) | `theorem_main` (via `expectedVolume_quadrantHull_unitHypercube_ge`) | `QuadrantHull.lean` |
| Remark 4.6 (`main.tex:1511-1528`) | `theorem_expected_maxima_hypercube`, `theorem_expected_convexHull_vertices_hypercube` | `QuadrantHull.lean` |
| Non-vacuity witnesses | Unconditional non-degenerate witnesses for core structures and theorem hypotheses | `Witnesses.lean` |

## Formalization Notes

1. **Corollary 3.6, item 3 (`main.tex:825-827`, `arXiv:1111.5340v1`)**: The source states $\mathcal{D}_1\text{-}\mathcal{CH}(S) \subseteq \mathcal{D}_2\text{-}\mathcal{CH}(S)$ for any two sets of directions $\mathcal{D}_1 \subseteq \mathcal{D}_2$ and any $S \subseteq \mathbb{R}^2$. Without assuming that $\mathcal{D}_1$ is closed, an open arc gap in $\mathcal{D}_1$ lacks boundary directions in $\mathcal{D}_1$ and therefore produces no $\mathcal{D}_1$-pair, whereas adding its boundary directions in $\mathcal{D}_2$ creates a new $\mathcal{D}_2$-pair and a new empty quadrant that can remove points from the hull. We prove this counterexample under standard Lean axioms in `Papers.arxiv_1111_5340.corollary3_6_item3_counterexample_nonclosed` (`DirectionLimits.lean`), and prove the sharp repaired monotonicity statement assuming `IsClosed D₁` and `D₁.Nonempty` in `Papers.arxiv_1111_5340.dConvexHull_mono_directions` (`DirectionConvexity.lean`).
2. **Corollary 3.6, item 4 (`main.tex:829-834`, `arXiv:1111.5340v1`)**: The source states $\mathrm{int}(\mathcal{CH}(S)) \subseteq \lim_{i\to\infty} \mathcal{D}_i\text{-}\mathcal{CH}(S) \subseteq \mathcal{CH}(S)$ for any bounded set $S \subseteq \mathbb{R}^2$ and increasing sequence $\mathcal{D}_1 \subseteq \mathcal{D}_2 \subseteq \cdots$ with $\alpha(\mathcal{D}_i) \to 0$. Because every $\mathcal{D}_i\text{-}\mathcal{CH}(S)$ with $\alpha(\mathcal{D}_i) < \pi$ is closed, when $S$ is bounded but not closed, the union $\bigcup_i \mathcal{D}_i\text{-}\mathcal{CH}(S)$ can contain points in $\overline{\mathcal{CH}(S)} \setminus \mathcal{CH}(S)$. We prove this counterexample under standard Lean axioms in `Papers.arxiv_1111_5340.corollary3_6_item4_counterexample_nonclosed_set` (`DirectionLimits.lean`), prove the sharp general statement $\mathrm{int}(\mathcal{CH}(S)) \subseteq \bigcup_i \mathcal{D}_i\text{-}\mathcal{CH}(S) \subseteq \overline{\mathcal{CH}(S)}$ for all bounded $S$ in `Papers.arxiv_1111_5340.dConvexHull_tendsto_convexHull`, and prove the literal inclusion $\subseteq \mathcal{CH}(S)$ whenever $S$ is compact in `Papers.arxiv_1111_5340.dConvexHull_tendsto_convexHull_compact`. In addition, both `dConvexHull_tendsto_convexHull` and `dConvexHull_tendsto_convexHull_compact` assume `IsClosed (D i)` and `(D i).Nonempty` for each $i$ (carried from item 3).
3. **Closedness and non-emptiness conventions for direction sets in Section 3 (Lemma 3.7, Lemma 3.8, Theorem 3.13)**: Throughout Section 3, the source implicitly treats direction sets $\mathcal{D}$ as closed and non-empty so that consecutive pairs are well-defined:
   - **Lemma 3.7 (`lemma_on_boundary`, `DirectionBoundary.lean`, `main.tex:845-851`)** explicitly assumes `IsClosed D`.
   - **Lemma 3.8 (`lemma_area_to_vertices_ext`, `DirectionEfron.lean`, `main.tex:890-900`)** explicitly assumes `IsClosed D` and `D.Nonempty`. Here `IsClosed D` is mathematically necessary: for a non-closed direction set such as $D = \pm(\pi/4, 3\pi/4)$ on a thin horizontal rectangle $C$, $\mathcal{D}\text{-}\mathcal{CH}(N)$ can escape $C$ with area strictly exceeding $\mathrm{Area}(C)$, which would allow $f(k) = 0$ while $\mathbb{E}[|V|] \ge 4$.
   - **Theorem 3.13 (`theorem_area_x`, `GeneralizedDiskHull.lean`, `main.tex:1083-1091`)** explicitly assumes `IsClosed D` and `D.Nonempty`.
4. **Polygon representation in Theorem 2.6 (`main.tex:639-643`)**: We formalize Theorem 2.6 both for any union of $k$ positive-area triangles (`Papers.arxiv_1111_5340.theorem_triangulated_polygon_vertices`, taking a triangulation into $k$ triangles as input, covering arbitrary convex or non-convex triangulated polygons) and directly for any positive-area convex $k$-gon `convexHull ℝ (Set.range v)` (`Papers.arxiv_1111_5340.theorem_polygon_vertices`, constructing an explicit triangulation from an interior point), avoiding a standalone proof of classical Jordan polygon triangulation.

## Module Overview and Upstream Reuse

- **Core shared carriers**: Built on `Mathlib` (`EuclideanSpace ℝ (Fin d)`, `convexHull`, `Set.extremePoints`, `Measure.pi`, `ProbabilityTheory.cond`, `volume`, `Complex.arg`), `TauCeti` (`TauCeti.Analysis.Convex.Caratheodory` for compactness of planar convex hulls), and `PaperLib` (`PaperLib.Geometry.Euclidean.PlanarCurve` for `EuclideanGeometry.planarPoint` and `EuclideanGeometry.planarRot`; `PaperLib.Geometry.Euclidean.SquareDiskArea.Basic` for `EuclideanGeometry.unitCoordSquare`, `EuclideanGeometry.volume_unitCoordSquare`, and `EuclideanGeometry.volume_box`).
- **Section 2 (Random convex hulls in the plane)**: `Defs.lean`, `Efron.lean`, `PolarSectors.lean`, `RandomConvexHullDisk.lean`, `RandomConvexHullSquare.lean`, `RandomConvexHullTriangle.lean`, `RandomConvexHullPolygon.lean`.
- **Section 3 (Generalized `𝒟`-convexity and hulls)**: `DirectionConvexity.lean`, `DirectionLimits.lean`, `DirectionStaircase.lean`, `LineArrangement.lean`, `DirectionBoundaryCone.lean`, `DirectionBoundary.lean`, `DirectionEfronMeas.lean`, `DirectionEfron.lean`, `GeneralizedDiskCaps.lean`, `GeneralizedDiskSector.lean`, `GeneralizedDiskHull.lean`, `RotatedSquareLowerBound.lean`.
- **Section 4 (Higher-dimensional quadrant hulls)**: `QuadrantHullBasic.lean`, `QuadrantHull.lean`.
- **Witnesses**: `Witnesses.lean`.
