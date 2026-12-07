# Polygons of the Lorentzian Plane and Spherical Simplexes (`arXiv:1111.3511v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of François Fillastre, *Polygons of the Lorentzian plane and
spherical simplexes* (`arXiv:1111.3511v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Six verified discrepancies in `arXiv:1111.3511v2` (`polymink3b.tex`)—five repairable statement or
proof discrepancies and one unrepairable topology and cone-angle refutation at $n = 3$—are
documented below with formal counterexamples and adjusted formulations in
`Papers/arxiv_1111_3511/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2, Equation (1)**: Strict positivity $\varphi > 0$ fails when $x, y \in \mathcal{F}$ are
   collinear (`not_exists_pos_cosh_eq_self_of_mem_futureCone`; repaired for $\varphi \ge 0$ and for
   distinct unit normalizations).
2. **Section 5, Equation (5)**: Stray factor $h_i$ in the printed formal edge-length display
   (`printedFormalEdgeLength_ne_formalEdgeLength`; repaired by `formalEdgeLength`).
3. **Section 5, Equation (6)**: Separate $j = k \pm 1$ off-diagonal branches do not apply when
   $n = 2$, where the two neighbor terms add (`coareaMatrix_fin_two_ne_printed`,
   `coareaMatrix_fin_two_zero_one`).
4. **Section 6 ($n = 2$ arc length)**: Printed cosine $\sinh \varphi_2 / \sinh(\varphi_1 + \varphi_2)$
   omits $\sinh \varphi_1$ (`cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed`; repaired by
   `cos_sphericalDist_orthoschemeVertex_fin_two`).
5. **Section 6 (sequential realization)**: Step-by-step solving for $\varphi_4$ after fixing
   $(\varphi_1, \varphi_2, \varphi_3)$ can fail on valid $4$-facet acute orthoschemes
   (`not_exists_sequential_step_four_one_fifth`); repaired globally via monotone fixed-point
   iteration (`exists_angles_linearIsometryEquiv_closedOrthoscheme`).
6. **Section 7 ($n = 3$ cone-manifold — unrepairable as stated)**: Adjacent-swap cyclic gluing of
   the two triangles collapses all six vertices to a single vertex of cone-angle
   $\Theta \in (2\pi, 3\pi)$, giving a $1$-vertex torus ($\chi = 0$) rather than a $3$-vertex
   sphere with cone-angles $< \pi$ (`coneManifold_fin_three_vertex_unique`,
   `coneManifold_fin_three_vertex_angle_gt_two_pi`); the separate identity-doubling construction
   `SphereTriangleDouble` realizes the $3$-vertex spherical double with cone-angles in $(0, \pi)$
   (`sphereTriangleDouble_vertex_injective`, `sphereTriangleDouble_coneAngle_mem_Ioo`).

---

### 1. Positivity of the Lorentzian angle for collinear future time-like vectors

- **Location**: Section 2, Equation (1), `polymink3b.tex:270–273` (`arXiv:1111.3511v2`).
- **Source statement**: Defines the Lorentzian angle between any two future time-like vectors
  $x, y \in \mathcal{F}$ as the unique $\varphi > 0$ such that
  $$\cosh \varphi = -\frac{\langle x, y \rangle_1}{\sqrt{\langle x, x \rangle_1 \langle y, y \rangle_1}}.$$
- **Note**: When $x$ and $y$ lie on the same ray in $\mathcal{F}$ (for instance $x = y$),
  the right-hand side equals $1$, and since $\cosh \varphi > 1$ for all $\varphi > 0$, no strictly
  positive $\varphi$ satisfies the equation.
- **Formal verification & repair** (`Papers/arxiv_1111_3511/LorentzPlane.lean`):
  - Disproof at $x = y$: `Papers.arxiv_1111_3511.not_exists_pos_cosh_eq_self_of_mem_futureCone`.
  - Adjusted formulations: `Papers.arxiv_1111_3511.existsUnique_nonneg_cosh_eq_of_mem_futureCone`
    (unique $\varphi \ge 0$ for all $x, y \in \mathcal{F}$) and
    `Papers.arxiv_1111_3511.existsUnique_pos_cosh_eq_of_unitNormalize_ne` /
    `Papers.arxiv_1111_3511.existsUnique_pos_cosh_eq_of_mem_unitHyperbola_ne`
    (unique $\varphi > 0$ whenever $x$ and $y$ have distinct unit normalizations).

### 2. Extra factor $h_i$ in the printed formal edge-length display

- **Location**: Section 5, Equation (5), `polymink3b.tex:529–530` (`arXiv:1111.3511v2`).
- **Source statement**: Writes
  $$\ell_i(h) := \frac{h_i \cosh \varphi_{i-1} - h_{i-1}}{\sinh \varphi_{i-1}} + h_i \frac{h_i \cosh \varphi_i - h_{i+1}}{\sinh \varphi_i}.$$
- **Note**: The stray factor $h_i$ before the second fraction makes the printed expression
  inhomogeneous (quadratic rather than linear in $h$) and inconsistent with
  $\ell_i(P) = h_{ii-1}(P) + h_{ii+1}(P)$ from Lemma 3.4 and with the bilinear polarization in
  lines 538–539.
- **Formal verification & repair** (`Papers/arxiv_1111_3511/CoareaAlgebra.lean`):
  - Counterexamples separating the printed formula `printedFormalEdgeLength` from the true linear
    edge length `formalEdgeLength`:
    `Papers.arxiv_1111_3511.printedFormalEdgeLength_ne_formalEdgeLength`,
    `Papers.arxiv_1111_3511.printedFormalEdgeLength_two_smul_ne`, and
    `Papers.arxiv_1111_3511.exists_pos_support_printedFormalEdgeLength_ne`.
  - Repair: `Papers.arxiv_1111_3511.formalEdgeLength` omits the stray $h_i$, matching Lemma 3.4
    and the mixed-coarea formula.

### 3. Off-diagonal coarea matrix entry for $n = 2$

- **Location**: Section 5, Equation (6), `polymink3b.tex:537–551` (`arXiv:1111.3511v2`).
- **Source statement**: Stated under the heading $n \ge 2$ (line 537), displays the off-diagonal
  cases $j = k - 1$ as $-\frac{1}{2 \sinh \varphi_{k-1}}$ and $j = k + 1$ as
  $-\frac{1}{2 \sinh \varphi_k}$, with $0$ for $2 \le |j - k| \le n + 1$.
- **Note**: For $n = 2$, the cyclic predecessor $k - 1$ and successor $k + 1$ coincide
  modulo $2$, so both terms contribute to the single off-diagonal entry:
  $$\operatorname{coarea}(\eta_0, \eta_1) = -\frac{1}{2}\left(\frac{1}{\sinh \varphi_0} + \frac{1}{\sinh \varphi_1}\right),$$
  which differs from both printed single-term branches. (Additionally, in the zero branch for
  $n \ge 3$, the printed upper bound $n + 1$ is a cyclic-index typo for $n - 2$.)
- **Formal verification & repair** (`Papers/arxiv_1111_3511/CoareaAlgebra.lean`):
  - Exact $n = 2$ entry and separation from the printed branches:
    `Papers.arxiv_1111_3511.coareaMatrix_fin_two_zero_one` and
    `Papers.arxiv_1111_3511.coareaMatrix_fin_two_ne_printed`.
  - Separate-branch formulas for $n \ge 3$: `coareaMatrix_cyclicPrev`, `coareaMatrix_cyclicNext`,
    and `coareaMatrix_of_nonadj`.

### 4. Missing term $\sinh \varphi_1$ in the $n = 2$ spherical arc-length formula

- **Location**: Section 6, `polymink3b.tex:592–593` (`arXiv:1111.3511v2`).
- **Source statement**: States that for $n = 2$, $\mathcal{P}(\varphi_1, \varphi_2)$ is an arc on
  the unit circle of length $\theta$ satisfying
  $$\cos \theta = \frac{\sinh \varphi_2}{\sinh(\varphi_1 + \varphi_2)}.$$
- **Note**: The numerator omits $\sinh \varphi_1$; the true geodesic arc length $\theta$
  satisfies the symmetric formula
  $$\cos \theta = \frac{\sinh \varphi_1 + \sinh \varphi_2}{\sinh(\varphi_1 + \varphi_2)}.$$
  Because $\sinh \varphi_1 > 0$, the printed right-hand side is strictly smaller than the true
  cosine for every pair of positive angles $(\varphi_1, \varphi_2)$.
- **Formal verification & repair** (`Papers/arxiv_1111_3511/OrthoschemeGeometry.lean`):
  - Universal disproof of the printed formula:
    `Papers.arxiv_1111_3511.cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed`.
  - Exact repair and realization:
    `Papers.arxiv_1111_3511.cos_sphericalDist_orthoschemeVertex_fin_two`,
    `Papers.arxiv_1111_3511.closedOrthoscheme_fin_two_eq`, and
    `Papers.arxiv_1111_3511.exists_angles_fin_two_sphericalDist_eq`.

### 5. Obstruction in the sequential realization proof for $n \ge 4$

- **Location**: Section 6, `polymink3b.tex:620–635` (`arXiv:1111.3511v2`).
- **Source statement**: Proposes proving that every $n$-dimensional acute spherical orthoscheme $O$
  is isometric to some $\mathcal{P}(\varphi_1, \dots, \varphi_n)$ by first choosing arbitrary
  positive $(\varphi_1, \varphi_2, \varphi_3)$ matching the first squared dihedral cosine, and then
  solving sequentially for $\varphi_4$ from
  $$\frac{\sinh \varphi_2 \sinh \varphi_4}{\sinh(\varphi_2 + \varphi_3)\sinh(\varphi_3 + \varphi_4)} = c_2^2$$
  and continuing inductively.
- **Note**: While the global realization theorem is true, the sequential solving step can
  fail for valid Step-1 choices: because $\frac{\sinh \varphi_4}{\sinh(\varphi_3 + \varphi_4)} < e^{-\varphi_3}$
  for all $\varphi_4 > 0$, choosing $(\varphi_2, \varphi_3)$ so that
  $\frac{\sinh \varphi_2}{\sinh(\varphi_2 + \varphi_3)} e^{-\varphi_3} \le c_2^2$ leaves no
  positive solution $\varphi_4$ even on a genuine $4$-facet acute spherical orthoscheme (and the
  closing cyclic constraint also couples all $\varphi_k$ globally).
- **Formal verification & repair** (`Papers/arxiv_1111_3511/OrthoschemeGeometry.lean`,
  `Papers/arxiv_1111_3511/CoareaAlgebra.lean`):
  - Genuine $4$-facet acute orthoscheme witness ($\cos^2 \theta = 1/5$) and obstruction to Step 2:
    `Papers.arxiv_1111_3511.equilateralFourOrthoscheme`,
    `Papers.arxiv_1111_3511.isAcuteSphericalOrthoscheme_equilateralFourOrthoscheme`, and
    `Papers.arxiv_1111_3511.not_exists_sequential_step_four_one_fifth`.
  - Complete global realization proof via monotone fixed-point iteration:
    `Papers.arxiv_1111_3511.exists_angles_coareaMatrix_eq_diag_mul_gram` and
    `Papers.arxiv_1111_3511.exists_angles_linearIsometryEquiv_closedOrthoscheme`.

### 6. Topology and singularities of $\mathcal{C}(\varphi_1, \varphi_2, \varphi_3)$ at $n = 3$

- **Location**: Section 7 (`Spherical cone-manifolds`), `polymink3b.tex:653–655`
  (`arXiv:1111.3511v2`).
- **Source statement**: Claims that when $n = 3$, $\mathcal{C}(\varphi_1, \varphi_2, \varphi_3)$
  (defined in lines 642–651 by adjacent-swap facet gluing of the $(n-1)!$ orthoschemes up to cyclic
  permutations) is isometric to a spherical cone-metric on the sphere with three conical
  singularities of cone-angles $< \pi$, obtained by gluing two isometric spherical triangles along
  corresponding edges.
- **Note**: This claim is unrepairable as stated for the adjacent-swap quotient
  $\mathcal{C}(\varphi_1, \varphi_2, \varphi_3)$. For $n = 3$, there are $(3 - 1)! = 2$ cyclic
  tiles, $\tau_0 = (\varphi_1, \varphi_2, \varphi_3)$ and $\tau_1 = (\varphi_1, \varphi_3, \varphi_2)$,
  glued along their three pairs of equal-length edges. However, the adjacent-swap gluing
  `facetGlueEquiv` (composed with cyclic normalization) identifies each edge with a half-turn that
  matches opposite dihedral angles rather than reflecting. Tracing the six vertex identifications
  across the three edges forms a single $6$-cycle, collapsing all six tile vertices into **one**
  point in $\mathcal{C}(\varphi_1, \varphi_2, \varphi_3)$. Thus the cell decomposition has $V = 1$,
  $E = 3$, $F = 2$ (Euler characteristic $\chi = 0$, a $1$-vertex torus rather than a $3$-vertex
  sphere), and the cone-angle around the unique vertex is
  $\Theta = 2(\theta_1 + \theta_2 + \theta_3) \in (2\pi, 3\pi)$, which is strictly greater than
  $2\pi$ (and in particular not $< \pi$).
- **Formal verification & separate construction** (`Papers/arxiv_1111_3511/ConeManifold.lean`):
  - Refutation on the actual glued space `ConeManifold` at $n = 3$:
    `Papers.arxiv_1111_3511.coneManifold_fin_three_vertex_unique` (all six vertices collapse to a
    single point), `Papers.arxiv_1111_3511.coneManifold_fin_three_vertex_angle_mem_Ioo`, and
    `Papers.arxiv_1111_3511.coneManifold_fin_three_vertex_angle_gt_two_pi` ($\Theta > 2\pi$).
  - Separate construction (gluing two copies of the spherical triangle along corresponding edges
    via the identity/reflection gluing to obtain the spherical double on $S^2$ with $V = 3$,
    $E = 3$, $F = 2$, $\chi = 2$): `Papers.arxiv_1111_3511.SphereTriangleDouble`,
    `Papers.arxiv_1111_3511.sphereTriangleDouble_vertex_injective` (three distinct vertices), and
    `Papers.arxiv_1111_3511.sphereTriangleDouble_coneAngle_mem_Ioo` (each cone-angle
    $2\theta_j \in (0, \pi)$).

---

### Minor Notational Typos (Noted Without Separate Disproofs)

- `polymink3b.tex:436` (proof of Lemma 3.4): prints $\varphi_i$ instead of $\varphi_{i-1}$ in
  $\eta_{i-1} = (-\sinh \varphi_i, \cosh \varphi_i)^\top$.
- `polymink3b.tex:657, 662` (Section 7, definitions of codimension-2 faces $N$ and $S$): prints
  $\varphi_{n+3}$ instead of $\varphi_n$ (leftover from an indexing convention where the ambient
  orthoscheme dimension was $n + 3$).

## Source & Attribution

- **Title**: *Polygons of the Lorentzian plane and spherical simplexes*
- **Author(s)**: François Fillastre
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication
  and Certification.
- **Source**: https://arxiv.org/abs/1111.3511 (`arXiv:1111.3511v2`); arXiv math.DG
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, example, lemma, proposition, corollary, geometric construction, and
  unnumbered claim across Sections 2–8 of `polymink3b.tex` (`arXiv:1111.3511v2`) is formalized
  inside `namespace Papers.arxiv_1111_3511` across the 11 modules under `Papers/arxiv_1111_3511/`.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Six verified source discrepancies (five repairable discrepancies plus one unrepairable topology
  and cone-angle refutation at $n = 3$) are documented with formal counterexamples and adjusted or
  separate constructions in `## Formalization Notes`.

## Module Map

| Module | Sections | Key Contents |
| --- | --- | --- |
| `Papers/arxiv_1111_3511/LorentzPlane.lean` | §2, §8 | Lorentzian inner product `lorentzInner`, causal cones `futureCone` / `unitHyperbola`, `lorentzAngle`, hyperbolic translations `hypTransMatrix` / `hypTransGroup`, area preservation `volume_image_hypTransMatrix`, and higher-dimensional `gammaConvexPolyhedron` |
| `Papers/arxiv_1111_3511/CoareaAlgebra.lean` | §4–§7 | `formalEdgeLength`, `mixedCoarea`, `coarea`, `coareaMatrix`, strict diagonal dominance & positive definiteness `posDef_coareaMatrix`, `CoareaSpace` Hilbert space, reversed Minkowski inequality, hyperbolic sine identity, and global cyclic Gram realization `exists_angles_coareaMatrix_eq_diag_mul_gram` |
| `Papers/arxiv_1111_3511/TConvexPolygon.lean` | §3, §8 | `orthLine`, `inwardHalfPlane`, `elemTConvexPolygon`, `tConvexPolygon`, Example 3.2 (`exampleT0`, `exampleP1`), Lemma 3.3 (proper, convex, closed, in $\mathcal{F}$, $\langle H_t \rangle$-invariant, countably many sides), Lemma 3.4 (`rightSignedDist_eq`, `leftSignedDist_eq`), and $d = 1$ bridge to `gammaConvexPolyhedron` |
| `Papers/arxiv_1111_3511/PolyhedralCone.lean` | §4–§7 | `openSupportCone`, `closedSupportCone`, `orthoschemeInwardNormal`, `openOrthoscheme`, `closedOrthoscheme`, `orthoschemeFacet`, `orthoschemeDihedralAngle`, Equation (7) (`cos_orthoschemeDihedralAngle`), and cyclic-shift / order-reversal linear isometries (`CoareaSpace.rotateIsometry`, `CoareaSpace.revIsometry`) |
| `Papers/arxiv_1111_3511/FiniteQuotientMetric.lean` | §7 | Finite closed-facet isometric gluing quotient metric space `glueMetricSpace`, distance bounds, quotient topology agreement `isOpen_quotient_iff_glueDist`, and functorial isometries `glueQuotientMap` |
| `Papers/arxiv_1111_3511/SupportGeometry.lean` | §2–§4 | Induced arc-length metric on $\mathbb{H}$ (`lorentzAngle_eq_intervalIntegral_unitNormalize`), subgroup/sub-period properties, Example 3.2 polygon `exampleP2`, and Section 4 support-vector bridge between `openSupportCone` / `closedSupportCone` and `tConvexPolygon` |
| `Papers/arxiv_1111_3511/LebesgueCoarea.lean` | §5 | Lorentzian triangle area `volume_convexHull_zero_orthLine_segment`, fundamental domain `isFundamentalDomain_coareaSector_inter`, geometric Lebesgue area identity `volume_eq_coarea_of_isFundamentalDomain`, and polygon reversed Minkowski inequality `tConvexPolygon_reversed_minkowski` |
| `Papers/arxiv_1111_3511/OrthoschemeGeometry.lean` | §6 | Dual extreme rays `orthoschemeDualRay`, unit vertices `orthoschemeVertex`, $n = 3$ `InnerProductGeometry.sphericalTriangle` identification, $n = 2$ geodesic arc length + formalization note, `IsAcuteSphericalOrthoscheme`, Coxeter cycle nonexistence (`not_exists_coxeter_isAcuteSphericalOrthoscheme`, `not_cycle_sphericalCoxeterSimplex`), cross-ratio of time-like lines (`crossRatio_timelikeLine_hypTransMatrix`), and global realization `exists_angles_linearIsometryEquiv_closedOrthoscheme` + sequential-proof formalization note |
| `Papers/arxiv_1111_3511/FacetGluing.lean` | §7 | Facet collapse isometry `facetEquivCollapse`, adjacent-swap gluing `facetGlueEquiv`, $(n-1)!$ cyclic coset representatives `TilePerm` (`card_tilePerm`), `tileRotateEquiv`, and geodesic sphere wrapper `SphericalUnit` |
| `Papers/arxiv_1111_3511/ConeAngle.lean` | §7 | Codimension-2 non-singular face $N$ (`injective_codim2NTile`, `sum_dihedralAngle_codim2N` $= 2\pi$, double-collapse isometry `codim2NFaceEquivCollapse`), singular face $S$ (`injective_codim2STile`, `sum_dihedralAngle_codim2S`, `cos_coneAngleS_div_two`, `coneAngleS_mem_Ioo` $\in (2\pi, 3\pi)$, non-orbifold `coneAngleS_ne_two_pi_div_nat`), and equilateral bijections (`cos_coneAngleS_equilateral_div_two`, `bijOn_equilateralCosHalf`, `bijOn_coneAngleS_equilateral`, `bijOn_acuteDihedral_equilateral`) |
| `Papers/arxiv_1111_3511/ConeManifold.lean` | §7 | Compact metric cone-manifold `ConeManifold`, isometric angle-reversal involution `coneManifoldReversal` (`coneManifoldReversal_involutive`, `coneManifoldReversal_ne_id`), $n = 3$ 1-vertex torus refutation (`coneManifold_fin_three_vertex_unique`, `coneManifold_fin_three_vertex_angle_gt_two_pi`), and spherical triangle double construction `SphereTriangleDouble` (`sphereTriangleDouble_vertex_injective`, `sphereTriangleDouble_coneAngle_mem_Ioo`) |
