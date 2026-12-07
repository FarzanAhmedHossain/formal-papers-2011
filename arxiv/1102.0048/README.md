# Smart Depth of Field Optimization Applied to a Robotised View Camera (`arXiv:1102.0048v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical models, algorithms,
theorems, appendix derivations, and numerical benchmarks of Stéphane Mottelet, Luc de Saint
Germain, and Olivier Mondin, *Smart depth of field optimization applied to a robotised view
camera* (`arXiv:1102.0048v2`, DOI `10.1007/s10851-011-0306-y`).

## Source & Attribution

- **Title**: *Smart depth of field optimization applied to a robotised view camera*
- **Author(s)**: Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin
- **Copyright**: Copyright © 2011 Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1102.0048v2 (`arXiv:1102.0048v2`, submitted 2011-01-31, updated 2011-04-18); DOI: https://doi.org/10.1007/s10851-011-0306-y; arXiv math.OC / cs.CV / cs.RO (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below refer to the compiled source `egpaper_for_review.tex`
(`arXiv:1102.0048v2`, DOI `10.1007/s10851-011-0306-y`). Every statement discrepancy is accompanied
by a machine-checked witness or counterexample in `Papers/arxiv_1102_0048/`.

### 1. Sign of the $(3,1)$ Entry in the Alt-Azimuth Rotation Matrix (§2.1, lines 107–109)

- **Source text**: The $(3,1)$ entry (0-indexed `(2, 0)`) of $\mathbf{R}(\theta, \phi)$ is printed as
  $-\sin\phi$:
  $$\mathbf{R}(\theta,\phi)=\begin{pmatrix}\cos\phi & -\sin\phi\sin\theta & -\sin\phi\cos\theta\\ 0 &\cos\theta & -\sin\theta\\ -\sin\phi&\cos\phi\sin\theta&\cos\phi\cos\theta\end{pmatrix}.$$
- **Note**: With $-\sin\phi$ in entry $(3,1)$, $\det(\mathbf{R}(\theta, \phi)) = \cos(2\phi)$,
  which vanishes at $\phi = \pi/4$ and fails orthogonality ($\mathbf{R}^\top \mathbf{R} \neq I$).
- **Formalization & witness**: `altAzimuthMatrix` in `CameraGeometry.lean` uses $+\sin\phi$ in entry
  `(2, 0)` (which yields the paper's stated lens normal $\mathbf{n^L} = \mathbf{R}(\theta, \phi)(0, 0, 1)^\top
  = (-\sin\phi\cos\theta, -\sin\theta, \cos\phi\cos\theta)^\top$ in line 627 and belongs to
  `SO(3)` via `altAzimuthMatrix_mem_specialOrthogonalGroup`). The printed matrix is formalized as
  `paperAltAzimuthMatrix` with witnesses `paperAltAzimuthMatrix_det`,
  `paperAltAzimuthMatrix_det_pi_div_four`, and `paperAltAzimuthMatrix_not_orthogonal_pi_div_four`.

### 2. Plane Label Typo $\mathrm{SFP}_i$ for $\mathrm{SP}_i$ (§3.3.1, line 394)

- **Source text**: Line 394 writes $\mathrm{SFP}_i = \{\mathbf{X} \in \mathbb{R}^3,\; X_3 = t_i\},\; i = 1, 2$
  immediately after introducing "The two corresponding sensor planes $\mathrm{SP}_i$".
- **Formalization**: Formalized on the sensor planes `sensorPlaneZ2D` in `DepthOfField.lean`
  (`algo1_step3_4_2D`).

### 3. Sign of the Denominator in the Zero-Tilt f-Number $N_0(z_1, z_2)$ (§3.3.1, Eq. (10), line 415; §3.3.3, line 483)

- **Source text**: Eq. (10) (line 415) and line 483 print
  $$N_0(z_1, z_2) = \frac{\left|\frac{1}{z_2} - \frac{1}{z_1}\right|}{\frac{1}{z_1} + \frac{1}{z_2} - \frac{2}{f}} \left(\frac{f}{c}\right).$$
- **Note**: For object planes in front of the front focal plane ($f < z_1, z_2$),
  $\frac{1}{z_1} + \frac{1}{z_2} - \frac{2}{f} < 0$, so taking the absolute value only in the
  numerator makes the printed formula strictly negative whenever $z_1 \neq z_2$.
- **Formalization & witness**: `fNumberZero` in `DepthOfField.lean` uses the positive denominator
  $\frac{2}{f} - \frac{1}{z_1} - \frac{1}{z_2}$ (matching the $\theta \to 0$ limit of the conjugate
  ratio in Appendix A.3, `continuousAt_profileN_zero` in `TiltOptimization2D.lean`). The printed
  expression is formalized as `paperFNumberZero`, with negativity proven in `paperFNumberZero_neg`
  and instantiated at $f = 0.05$, $c = 3 \times 10^{-5}$, $z_1 = 1.5$, $z_2 = 1$ in
  `paperFNumberZero_counterexample`.

### 4. Sign and Offset in Constraint Eq. (14) (§3.3.2, line 434)

- **Source text**: Eq. (14) (line 434) prints $-\left(\mathbf{X}^i - \mathbf{W}(\theta)\right)^\top \mathbf{n^L} + f \le 0$.
- **Note**: Since $\mathbf{W}(\theta) \in \mathrm{FFP}$ already satisfies
  $\mathbf{W}(\theta)^\top \mathbf{n^L} = f$, the literal left-hand side simplifies to
  $2f - (\mathbf{X}^i)^\top \mathbf{n^L}$ (`printed_c1_lhs_eq` in `TiltOptimization2D.lean`),
  requiring $(\mathbf{X}^i)^\top \mathbf{n^L} \ge 2f$ rather than the stated geometric condition
  $(\mathbf{X}^i)^\top \mathbf{n^L} \ge f$ (that $\mathbf{X}^i$ lies in front of $\mathrm{FFP}$).
- **Formalization & witness**: `admissibleSet` in `TiltOptimization2D.lean` uses
  $f \le \langle \mathbf{X}^i, \mathbf{n^L} \rangle$, and `printed_c1_counterexample` exhibits an
  in-front-of-FFP point violating the literal printed inequality.

### 5. Positive-Denominator Requirement on Signed Eq. (9) (§3.3.1, line 406)

- **Source text**: Eq. (9) (line 406) replaces the absolute value in Eq. (8) (line 402) with
  $\mathrm{sign}\,\theta \frac{(a_1 - a_2)\sin\theta}{2\cos\theta - (a_1 + a_2)\sin\theta}\frac{f}{c}$.
- **Note**: On the raw half-space constraints Eqs. (12)–(13) alone without the
  front-of-lens wedge condition $a_k \sin\theta \le \cos\theta$, the denominator
  $2\cos\theta - (a_1 + a_2)\sin\theta$ can become negative, making the signed expression negative.
- **Formalization & witness**: `wedgeAdmissibleSet` in `TiltOptimization2D.lean` includes the wedge
  half-space condition $a_k \sin\theta \le \cos\theta$ (while `prop1_fixed_angle_abs` covers
  Eq. (8) without the wedge restriction), and `printed_objN_neg_in_admissibleSet_witness` constructs
  a point satisfying Eqs. (12)–(13) where the signed expression `objN` is negative.

### 6. Omitted Scaling Constants in $\nabla N(\mathbf{a}, \theta)$ and $\nabla g(\mathbf{a}, \theta)$ (§3.3.2, line 443; Appendix A.2, line 851)

- **Source text**: Line 443 omits the factor $f / c$ from $\nabla N(\mathbf{a}, \theta)$, and line 851
  omits the factor $f$ from the third component of $\nabla g(\mathbf{a}, \theta)$.
- **Formalization & witness**: Exact derivatives with the proper scaling factors are proved in
  `hasDerivAt_objN_a₁`, `hasDerivAt_objN_a₂`, `hasDerivAt_objN_theta`, and
  `kkt_single_contact_forces_cot` in `TiltOptimization2D.lean`; the printed formulas are checked
  against the true derivatives in `printed_gradN_missing_fc_witness` and
  `printed_gradG_missing_f_witness`.

### 7. Vertex Coordinates and Contact Labels in Example 1 & Example 2 (§3.3.3, Tables 1–2, lines 511–576)

- **Source text**: Line 511 prints the Example 1 vertices as
  $\mathbf{X}^1 = (0, -1, 1)^\top$, $\mathbf{X}^2 = (0, 3, 1)^\top$, and
  $\mathbf{X}^3 = (0, 0, 1.5)^\top$, which yield the Eq. (15) ratios $1$, $\sqrt{9/5} \approx 1.34$,
  and $\sqrt{81/37} \approx 1.48$ printed on lines 535–537. However, Table 1 (lines 520–532) and
  $n(0) = 28.74$ (line 543; exact value $2500/87$) correspond to swapping indices 2 and 3 and
  transposing $(X_2, X_3)$ in $(0, 3, 1)^\top$ to $(0, 1, 3)^\top$, i.e.,
  $\mathbf{X}^1 = (0, -1, 1)^\top$, $\mathbf{X}^2 = (0, 0, 1.5)^\top$, and
  $\mathbf{X}^3 = (0, 1, 3)^\top$. In addition, line 541 writes $E_{12}V_3$ instead of $E_{13}V_2$
  as the minimal contact for Example 1 (contrary to Table 1 and line 533), and line 576 writes
  $E_{13}V_2$ instead of $E_{12}V_3$ for Example 2 (contrary to Table 2 and line 584).
- **Formalization & witness**: `ex1TableVertices` and `ex2Vertices` in `NumericalExamples2D.lean`
  certify the global optima `ex1Table_globalMin_unique` ($E_{13}V_2$, $\theta^* = \arcsin(1/40) \approx 0.025002$,
  $n(\theta^*) \approx 7.16$) and `ex2_globalMin_unique` ($E_{12}V_3$, $\theta^* \approx 0.185269$,
  $n(\theta^*) \approx 29.49$). On the literally printed vertices `ex1PrintedVertices`,
  `ex1Printed_discrepancy` verifies the lines 535–537 ratios ($1$, $(1.34, 1.35)$, $(1.479, 1.480)$),
  proves $n(0) = 1000/69 \approx 14.49$ (with $n(\arcsin(1/40)) > 89$), and proves that
  $\theta^* = 0$ is already the global minimum over the FFP-feasible interval $[-\pi/2, \pi/2]$.

### 8. Sign of $b_1$ in $p(\theta)$ (Appendix A.3, Eq. (25), line 876)

- **Source text**: Line 876 defines $b_1 = -f(X^{i_2}_2 - X^{i_1}_2)$, whereas the numerator in line
  869 has $-f(X^{i_1}_2 - X^{i_2}_2)\cos\theta$.
- **Formalization & witness**: `trigPoly` in `TiltEnumeration2D.lean` uses $b_1 = -f(X^{i_1}_2 - X^{i_2}_2)$,
  while `paperTrigPoly_b1_note` and `paperTrigPoly_diff_witness` record the sign inversion and note
  that $b_1^2 + b_2^2$ is invariant under negating $b_1$.

### 9. Repeated Normal Label $\mathbf{n^1}$ for $\mathrm{SFP}_2$ (§3.4, line 642)

- **Source text**: Line 642 writes "with normals $\mathbf{n^1}$ and $\mathbf{n^1}$ respectively"
  immediately before defining $\mathrm{SFP}_1$ with $\mathbf{n^1}$ and $\mathrm{SFP}_2$ with $\mathbf{n^2}$.
- **Formalization**: `TiltSwing3D.lean` uses distinct normals `n₁` and `n₂` for $\mathrm{SFP}_1$ and $\mathrm{SFP}_2$.

### 10. Vanishing of $\mathrm{sign}\,\theta$ at $\theta = 0, \phi \neq 0$ in Remark 8 (§3.4, lines 663–680)

- **Source text**: Remark 8 (line 676) sets
  $\sin\psi = \mathrm{sign}\,\theta \sqrt{\sin^2\phi\cos^2\theta + \sin^2\theta}$ and
  $\sin\alpha = \frac{\sin\phi\cos\theta}{\sin\psi}$.
- **Note**: Under the standard convention $\mathrm{sign}\, 0 = 0$, $\sin\psi$ vanishes at
  $\theta = 0, \phi \neq 0$, causing division by zero in $\sin\alpha$ even though
  $\sin^2\phi\cos^2\theta + \sin^2\theta = \sin^2\phi > 0$ (`paperRemRot_vanishes_at_theta_zero` in
  `TiltSwing3D.lean`).
- **Formalization**: `exists_zRot_reduction` in `TiltSwing3D.lean` uses a nonvanishing sign factor
  $s \in \{-1, 1\}$ whenever $(\sin\phi\cos\theta, \sin\theta) \neq (0, 0)$, covering $\theta = 0, \phi \neq 0$.

### 11. Prose Count and Curve Argument Typo in Configuration Analysis (§3.4.2, lines 698, 713)

- **Source text**: Line 698 writes "we have three types of possible contact" while enumerating four
  (`vertex-vertex`, `edge-vertex`, `edge-edge`, `face-vertex`), and line 713 writes
  $\frac{d}{dt}n(\theta, \phi(t))$ instead of $\frac{d}{dt}n(\theta(t), \phi(t))$.
- **Formalization**: `TiltEnumeration3D.lean` and `Tetrahedron3D.lean` formalize all four contact
  types and differentiate along the two-component curve $\gamma_{ev}(t) = (\theta(t), \phi(t))$
  (`edgeVertexCurve`, `edge_vertex_not_localMin_angles`).

### 12. Second and Third Vertex Coordinates in the 3D Tetrahedron Example (§3.4.3, Table 3, lines 722–777)

- **Source text**: Lines 724–728 print the 3D vertices as
  $\mathbf{X}^1 = (-0.5, -1, 1)^\top$, $\mathbf{X}^2 = (-0.5, 3, 1)^\top$,
  $\mathbf{X}^3 = (-0.5, 0, 1.5)^\top$, and $\mathbf{X}^4 = (1, 1, 1.5)^\top$. Table 3
  (lines 729–745) and $n(0, 0) = 28.74$ (line 777; exact value $2500/87$) correspond instead to the
  3D lift of Example 1's Table 1 vertices—swapping indices 2 and 3 and transposing $(X_2, X_3)$ in
  $(-0.5, 3, 1)^\top$ to $(-0.5, 1, 3)^\top$—namely $\mathbf{X}^1 = (-0.5, -1, 1)^\top$,
  $\mathbf{X}^2 = (-0.5, 0, 1.5)^\top$, $\mathbf{X}^3 = (-0.5, 1, 3)^\top$, and
  $\mathbf{X}^4 = (1, 1, 1.5)^\top$.
- **Formalization & witness**: `ex3DTableVertices` in `NumericalExamples3D.lean` certifies all 7
  Table 3 candidates (`ex3DTable_candidates_eval`) and the unique global optimum
  `ex3DTable_globalMin_unique` ($E_{13}E_{24}$, $(\theta^*, \phi^*) \approx (0.030005, -0.020010)$,
  $n(\theta^*, \phi^*) \approx 8.64$). On the literally printed vertices `ex3DPrintedVertices`,
  `ex3DPrinted_discrepancy` proves that the vertices remain non-coplanar and satisfy all
  plane-distance bounds, while $n(0, 0) = 1000/69 \approx 14.49$ (not $28.74$), candidate
  $F_{124}V_3$ (at $\theta = 0$, $\phi = \arcsin(1/70) \approx 0.014286$) achieves $n < 12.35$,
  candidate $E_{13}E_{24}$ has $n > 37$ (not $8.64$), and Table 3's optimal normal
  $(\tfrac{1}{50}, -\tfrac{3}{100}, \sqrt{1 - (\tfrac{1}{50})^2 - (-\tfrac{3}{100})^2})^\top$
  gives $n > 100$. (Because both vertex sets place $\mathbf{X}^1, \mathbf{X}^2, \mathbf{X}^3$ in
  the plane $X_1 = -0.5$, candidate $F_{123}V_4$ still has $\theta = 0$,
  $\phi = \arcsin(1/10) \approx 0.100167$ on both sets.)

### 13. Explicit 3D Line-Distance and Plane-Distance Hypotheses in Configuration Suboptimality (§3.4.2, lines 698–719)

- **Source context**: Section 3.4.2 asserts that every `vertex-vertex` and `edge-vertex`
  configuration has a nonvanishing directional derivative along $\gamma_{vv}(t)$ and
  $\gamma_{ev}(t)$ without explicitly stating a 3D counterpart of Proposition 2's focal-distance
  condition Eq. (15).
- **Note & formalization**: In `TiltEnumeration3D.lean`, the `vertex-vertex` spherical gradient
  vanishes if and only if the focal point $F = f \mathbf{n^L}$ lies on the line through
  $\mathbf{X}^i$ and $\mathbf{X}^j$ (`cross3_nL_vvGradVec_eq_zero_iff`), which is ruled out by the
  pairwise line-distance bound `hdist : f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖`
  (`cross3_sub_focal_ne_zero_of_line_dist`, used in `exists_curve_vertex_vertex_deriv_ne_zero`,
  `vertex_vertex_not_localMin`, and `vertex_vertex_not_localMin_angles`). Likewise, the derivative
  along $\gamma_{ev}$ at $t = 0$ is proportional to
  $\langle \mathbf{X}^i - f\mathbf{n^L}, (\mathbf{X}^j - f\mathbf{n^L}) \times (\mathbf{X}^k - f\mathbf{n^L}) \rangle$
  (`hasDerivAt_edgeVertex_ratio_zero`), which is guaranteed nonzero—together with non-collinear
  perspective projections—by the triple plane-distance bound
  `hplane : f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| / ‖cross3 (X j - X i) (X k - X i)‖`
  (`triple_prod_sub_focal_ne_zero_of_plane_dist`, used in `edge_vertex_not_localMin` and
  `edge_vertex_not_localMin_angles`). Since `line_dist_ge_plane_dist` implies `hdist` from `hplane`,
  `tetrahedron_local_min_is_edge_edge_or_face_vertex`, `tetrahedron_local_min_mem_seven_candidates`,
  and `exists_globalMin_profileN3D` in `Tetrahedron3D.lean` take `hplane` across all distinct
  triples (verified on Table 3 in `ex3DTable_joint_hypotheses`).

### 14. Skew-Edge Parallel-Projection Degeneracy in `edge-edge` Contacts (§3.4.2, line 714)

- **Source text**: Line 714 states for `edge-edge` configurations that "these edges cannot be
  parallel (otherwise all points would be coplanar)".
- **Note & formalization**: Two skew edges of a non-coplanar tetrahedron can still have parallel
  perspective projections in the $(X_1 / X_3, X_2 / X_3)$ plane, causing the $2 \times 2$
  equal-depth system determinant `twoPairDet (X i) (X j) (X k) (X l)` to vanish. In
  `Tetrahedron3D.lean`, `skew_parallel_proj_inconsistent` exhibits the non-coplanar tetrahedron
  $[(0,0,1)^\top, (1,0,1)^\top, (0,1,2)^\top, (2,2,4)^\top]$ where `twoPairDet = 0` and proves that
  the `edge-edge` equal-depth system has no solution for any $f \neq 0$. Conversely,
  `edge_edge_det_ne_zero_of_consistent` (and `face_vertex_det_ne_zero_of_consistent`) proves that
  every *realizable* `edge-edge` or `face-vertex` contact of a non-coplanar tetrahedron
  automatically has `twoPairDet ≠ 0`, so `solveTwoPairNormal_unique` still uniquely determines the
  lens normal and the 7-candidate reduction holds unchanged.

### 15. Global-Minimizer Boundary Guards (`hstrad` in 2D and `0 < ns 2` in 3D) (§3.3.2, line 474; §3.4.2, line 719)

- **Source context**: The paper's combinatorial reductions eliminate non-saturated interior critical
  points, implicitly assuming that the global minimum is attained in the interior of the
  front-facing tilt/hemisphere domain ($\theta^* \in (-\pi/2, \pi/2)$ in 2D, $n^*_3 > 0$ in 3D)
  rather than at the boundary $\theta = \pm\pi/2$ or equator $n_3 = 0$.
- **Formalization**: In 2D (`TiltEnumeration2D.lean`, `exists_globalMin_profileN`), the straddling
  hypothesis `hstrad : (∃ i, -f ≤ X i 1) ∧ (∃ j, X j 1 ≤ f)` ensures that neither endpoint
  $\theta = \pm\pi/2$ places all vertices strictly in front of the front focal plane, guaranteeing
  an interior global minimizer in `candidateAngles f X`. In 3D (`Tetrahedron3D.lean`,
  `exists_globalMin_profileN3D`), global attainment is proved on the closed front hemisphere
  `0 ≤ ns 2`, and membership `ns ∈ tetrahedronCandidates f X` is conditioned on the interior guard
  `0 < ns 2` (discharged whenever the equator $n_3 = 0$ is FFP-infeasible, as verified for Table 3
  in `ex3DTable_joint_hypotheses`).

## Scope & Mathematical Content

All declarations reside inside `namespace Papers.arxiv_1102_0048.ViewCamera` (with sub-namespaces
`TiltOpt2D`, `TiltSwing3D`, and `NumericalExamples`), built directly over `Mathlib` on canonical
3D Euclidean space `EuclideanSpace ℝ (Fin 3)` and special orthogonal matrices
`Matrix.specialOrthogonalGroup (Fin 3) ℝ` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The formalization covers all compiled mathematical definitions, algorithms, propositions, remarks,
appendix derivations, and numerical examples in `egpaper_for_review.tex`
(`arXiv:1102.0048v2`):

1. **View Camera Geometry, Thin-Lens Optics, and Algorithm 1** (`CameraGeometry.lean`):
   - Alt-azimuth mount rotation matrices `altAzimuthMatrix θ φ ∈ SO(3)` and optical-axis normals
     `lensNormal θ φ` (Section 2.1).
   - Thin-lens Gaussian equation `-1 / a₃ + 1 / x₃ = 1 / f`, conjugate maps `thinLensImage` /
     `thinLensObject`, and 3D object-point acquisition from sensor coordinates `(u, v)`
     (`reconstructObjectPoint_eq_of_focused`, Section 2.2, Eqs. (1)–(2)).
   - Algebraic formulation of the Scheimpflug rule (`scheimpflug_rule`), Hinge rule (`hinge_rule`),
     parallelism of the Scheimpflug and Hinge lines (`scheimpflug_hinge_parallel`), minimum-norm
     two-plane intersection solver (`minNormTwoPlaneSol`), and end-to-end soundness of Algorithm 1
     (`algo1_step1` through `algo1_step4`, angle recovery `lensNormal_tilt_swing_eq`, and
     `algo1_soundness`, Section 3.1, Eqs. (3)–(4)).
2. **Thick-Lens Nodal Model, Iterative Hinge Scheme, and Rear-Standard Solver** (`ThickLens.lean`):
   - Thick-lens nodal points `H`, `H'` and standard translations `t^L`, `t^S`
     (`thickLensConjugate`, `thickLens_algo1_soundness`, Section 2.1).
   - Iterative fixed-point scheme when `H, H'` do not coincide with `L`
     (`thickLensFixedPointNormal`, `thickLensFixedPoint_sound`, Remark 1).
   - Rear-standard orientation and translation solver given a fixed front standard
     (`solveRearStandardFromLens_sound`, Section 3, Case 1(b)).
3. **Depth of Field Region and Closed-Form f-Numbers** (`DepthOfField.lean`):
   - Circle-of-confusion cone characterization `inDepthOfFieldRegion` (Definition 1, Section 3.2).
   - Homothety derivation on parallel-to-lens planes (`parallelLensPlane_inter_rayCone_le_iff_mem_conjugateWedge`,
     `harmonic_mean_of_similar_triangles`, `dof_fnumber_le_upper_bound`, Eqs. (5)–(6), Appendix A.1).
   - Direction independence of the focal-distance ratio (`dof_ratio_direction_independent`, Remark 2, Eq. (7)).
   - Closed-form tilt-only f-number `fNumber2D` (`φ = 0`, Eqs. (8)–(9)), zero-tilt f-number
     `fNumberZero` (`θ = 0`, Remark 3, Eq. (10)), and Merklinger's hyperfocal approximation
     (`merklinger_approx_eq`, `approxFNumber2D_eq_first_order`, Appendix A.4, Eq. (27)).
4. **Two-Dimensional Tilt-Only Optimization & Enumeration** (`TiltOptimization2D.lean`, `TiltEnumeration2D.lean`):
   - Admissible wedge set `admissibleSet` (Eqs. (11)–(14)), upper-bound attainment on the front
     focal plane (Remark 4), explicit partial derivatives, and Proposition 1 (`prop1_fixed_angle`,
     `prop1_contact`, `prop1_three_points`) plus the Appendix A.2 KKT single-contact analysis
     (`kkt_single_contact_forces_cot`).
   - Continuity of the profile function `profileN` at `θ = 0` (`continuousAt_profileN_zero`,
     `continuousOn_profileN`).
   - Appendix A.3 trigonometric polynomial `trigPoly` (Eqs. (24)–(26)) and Cauchy–Schwarz
     nonvanishing derivative criterion (`trigPoly_ne_zero_of_dist_gt_f`, `deriv_pairN_ne_zero`),
     Proposition 2 (Eq. (15), `prop2_all_three_in_contact`, `prop2_three_points_global`), finite
     combinatorial enumeration of candidate tilt angles for general convex polygons
     (`card_candidateAngles_le`, `localMin_mem_candidateAngles`, `exists_globalMin_profileN`), and
     Remark 6 (Eqs. (16)–(17)) on Merklinger's small-angle approximation
     (`approxProfileN_prop2_three_points`).
5. **Three-Dimensional Tilt-and-Swing Optimization & Tetrahedron Reduction** (`TiltSwing3D.lean`, `TiltEnumeration3D.lean`, `Tetrahedron3D.lean`):
   - 3D hinge line geometry, depth-ratio coordinate `depthLambda`, f-number reduction
     (`fNumber3D_eq_depthLambda`, Eqs. (18)–(19)), exact azimuthal rotation reduction to 2D tilt
     (`exists_zRot_reduction`, Remark 8), and 3D profile `profileN3D`
     (`exists_fNumber3D_eq_profileN3DAngles`, Eqs. (20)–(21)).
   - Suboptimality of `vertex-vertex` (`vertex_vertex_not_localMin`) and `edge-vertex`
     (`edge_vertex_not_localMin`, Eq. (22)) contact configurations via smooth variation curves with
     nonvanishing directional derivatives (Section 3.4.2).
   - Closed-form `2 × 2` planar linear solver `solveTwoPairNormal`, non-coplanarity determinant
     criteria (`edge_edge_det_ne_zero_of_consistent`, `face_vertex_det_ne_zero_of_consistent`),
     the 7-candidate tetrahedron theorem (`tetrahedron_local_min_is_edge_edge_or_face_vertex`,
     `card_tetrahedronCandidates_le`, `tetrahedron_local_min_mem_seven_candidates`), and global
     minimum attainment on the front hemisphere (`exists_globalMin_profileN3D`).
6. **Numerical Benchmarks & Intended-Domain Witnesses** (`NumericalExamples2D.lean`, `NumericalExamples3D.lean`):
   - Certified evaluations and global optimality theorems for Section 3.3.3 Examples 1–3, Tables 1–2,
     and Remark 7 (`ex1Table_globalMin_unique`, `ex2_globalMin_unique`,
     `ex3_h001_suboptimal_edge_contacts`, `ex3_h0005_no_edge_contacts`) and Section 3.4.3's 3D
     tetrahedron benchmark and Table 3 (`ex3DTable_globalMin_unique`), together with non-degenerate
     intended-domain witnesses for Algorithm 1, Case 1(b), and the thick-lens fixed-point scheme.

## Module Structure

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_1102_0048.lean` | 107 | Public umbrella exporting all 10 formalization modules |
| `Papers/arxiv_1102_0048/CameraGeometry.lean` | 1,467 | 3D vectors/cross products, `SO(3)` alt-azimuth rotations, thin-lens optics, Scheimpflug & Hinge rules, Algorithm 1 |
| `Papers/arxiv_1102_0048/ThickLens.lean` | 401 | Thick-lens nodal points `H, H'`, offsets `t^L, t^S`, iterative fixed-point scheme (Remark 1), Case 1(b) rear-standard solver |
| `Papers/arxiv_1102_0048/DepthOfField.lean` | 1,189 | Circle-of-confusion cone DoF region (Def. 1), Appendix A.1 homothety, direction independence, 2D & `θ = 0` f-numbers, Appendix A.4 Merklinger approximation |
| `Papers/arxiv_1102_0048/TiltOptimization2D.lean` | 1,339 | 2D admissible set `𝒜(θ)`, gradients, Proposition 1, Appendix A.2 KKT check, continuity of `n(θ)` at `θ = 0` |
| `Papers/arxiv_1102_0048/TiltEnumeration2D.lean` | 883 | Appendix A.3 trigonometric polynomial, Proposition 2, finite polygon candidate enumeration, Remark 6 small-angle theorem |
| `Papers/arxiv_1102_0048/NumericalExamples2D.lean` | 1,048 | Section 3.3.3 Examples 1–3, Tables 1–2 & Remark 7 global optimality proofs, and Example 1 discrepancy witnesses |
| `Papers/arxiv_1102_0048/TiltSwing3D.lean` | 1,020 | 3D hinge line, `depthLambda` reduction, Remark 8 azimuthal rotation reduction, `profileN3D`, 2-point contact |
| `Papers/arxiv_1102_0048/TiltEnumeration3D.lean` | 797 | Section 3.4.2 `vertex-vertex` and `edge-vertex` variation curves and local suboptimality theorems |
| `Papers/arxiv_1102_0048/Tetrahedron3D.lean` | 995 | Two-pair linear solver, non-coplanarity determinants, 7-candidate tetrahedron theorem, global attainment |
| `Papers/arxiv_1102_0048/NumericalExamples3D.lean` | 880 | Section 3.4.3 3D tetrahedron benchmark (Table 3) global optimality, vertex discrepancy witness, pipeline witnesses |

## Source-to-Lean Traceability

| Source Item (`egpaper_for_review.tex`) | Lean Module | Key Declarations (in `Papers.arxiv_1102_0048.ViewCamera`) |
|:--- |:--- |:--- |
| §2.1 (lines 101–114): Alt-azimuth rotation `R(θ, φ)` & nodal/standard offsets `H, H', t^L, t^S` | `CameraGeometry.lean`, `ThickLens.lean` | `altAzimuthMatrix`, `altAzimuthMatrix_mem_specialOrthogonalGroup`, `lensNormal`, `frontNodalRear`, `frontNodalFront`, `sensorCenterOffset` |
| §2.2, Eqs. (1)–(2) (lines 134–163): Thin-lens Gaussian equation & 3D point acquisition | `CameraGeometry.lean`, `ThickLens.lean` | `thinLens_gaussian_eq`, `thinLensImage`, `thinLensObject`, `reconstructObjectPoint`, `reconstructObjectPoint_eq_of_focused`, `thickLensConjugate` |
| §3, Item 1(b) (line 172): Rear-standard solver for fixed front standard | `ThickLens.lean` | `rearStandardNormalFromLens`, `solveRearStandardFromLens_sound` |
| §3.1, Algorithm 1 & Eqs. (3)–(4) (lines 199–276): Scheimpflug rule, Hinge rule & Algorithm 1 | `CameraGeometry.lean`, `ThickLens.lean` | `scheimpflug_rule`, `hinge_rule`, `scheimpflug_hinge_parallel`, `minNormTwoPlaneSol`, `algo1_step1`, `algo1_step2_exists_unit`, `lensNormal_tilt_swing_eq`, `algo1_step3`, `algo1_step4`, `algo1_soundness`, `thickLens_algo1_soundness` |
| §3.1.2, Remark 1 (lines 278–291): Iterative fixed-point scheme for non-coincident nodal points | `ThickLens.lean` | `thickLensHingeBase`, `thickLensFixedPointNormal`, `thickLensFixedPointNormal_thin_const`, `thickLensFixedPoint_sound` |
| §3.2, Definition 1 (lines 305–307): Circle-of-confusion depth of field region | `DepthOfField.lean` | `pupilDisk`, `rayCone`, `inDepthOfFieldRegion`, `conjugateFocusPlane_mem_inDepthOfFieldRegion` |
| §3.2, Eqs. (5)–(6) & Appendix A.1, Eq. (23) (lines 310–320, 815–836): Homothety derivation | `DepthOfField.lean` | `parallelLensPlane_inter_rayCone_le_iff_mem_conjugateWedge`, `harmonic_mean_of_similar_triangles`, `dof_fnumber_le_upper_bound` |
| §3.2, Remark 2 & Eq. (7) (lines 323–342): Direction independence of the focal-distance ratio | `DepthOfField.lean` | `dof_ratio_direction_independent`, `signedDist_origin_sensorPlane` |
| §3.3.1, Eqs. (8)–(10) & Remark 3 (lines 350–417): Tilt-only `N(θ, a)` and zero-tilt `N_0(z_1, z_2)` | `DepthOfField.lean` | `fNumber2D`, `fNumber2D_eq_abs_ratio`, `fNumberZero`, `fNumberZero_eq_thinLens_ratio` |
| §3.3.2, Eqs. (11)–(14) & Remark 4 (lines 423–439): Admissible set & front focal plane boundary saturation `N = f / c` | `TiltOptimization2D.lean` | `TiltOpt2D.objN_eq_upper_bound_of_eq_cot_pos`, `TiltOpt2D.objN_eq_upper_bound_of_eq_cot_neg`, `TiltOpt2D.objN_lt_upper_bound_of_strict` |
| §3.3.2, Proposition 1 (lines 446–451) & Appendix A.2 (lines 839–853) | `TiltOptimization2D.lean` | `TiltOpt2D.prop1_fixed_angle`, `TiltOpt2D.prop1_contact`, `TiltOpt2D.prop1_three_points`, `TiltOpt2D.kkt_single_contact_forces_cot` |
| §3.3.2, Remark 5, Proposition 2 & Eq. (15) (lines 452–461) & Appendix A.3, Eqs. (24)–(26) (lines 855–881) | `TiltEnumeration2D.lean` | `TiltOpt2D.trigPoly_ne_zero_of_dist_gt_f`, `TiltOpt2D.deriv_pairN_ne_zero`, `TiltOpt2D.prop2_all_three_in_contact`, `TiltOpt2D.prop2_three_points_global`, `TiltOpt2D.card_candidateAngles_le`, `TiltOpt2D.localMin_mem_candidateAngles`, `TiltOpt2D.exists_globalMin_profileN` |
| §3.3.2, Remark 6 & Eqs. (16)–(17) (lines 462–473) & Appendix A.4, Eq. (27) (lines 883–915) | `DepthOfField.lean`, `TiltEnumeration2D.lean` | `approxFNumber2D`, `merklinger_approx_eq`, `approxFNumber2D_eq_first_order`, `TiltOpt2D.deriv_approxPairN_ne_zero_of_cross3_pos`, `TiltOpt2D.approxProfileN_prop2_three_points` |
| §3.3.3 (lines 477–490): Profile `n(θ)` and continuity at `θ = 0` | `TiltOptimization2D.lean` | `TiltOpt2D.profileN`, `TiltOpt2D.profileN_zero_eq_fNumberZero`, `TiltOpt2D.continuousAt_profileN_zero`, `TiltOpt2D.continuousOn_profileN` |
| §3.3.3, Examples 1–3, Tables 1–2 & Remark 7 (lines 491–616) | `NumericalExamples2D.lean` | `NumericalExamples.ex1Table_globalMin_unique`, `NumericalExamples.ex2_globalMin_unique`, `NumericalExamples.ex3_h001_suboptimal_edge_contacts`, `NumericalExamples.ex3_h0005_no_edge_contacts` |
| §3.4, Eqs. (18)–(19) (lines 621–662): 3D hinge line and f-number `N(θ, φ, n^1, n^2)` | `TiltSwing3D.lean` | `TiltSwing3D.hingeDir3D`, `TiltSwing3D.hingeBase3D`, `TiltSwing3D.fNumber3D`, `TiltSwing3D.fNumber3D_eq_depthLambda` |
| §3.4, Remark 8 (lines 663–680): Azimuthal rotation reduction to 2D tilt | `TiltSwing3D.lean` | `TiltSwing3D.zRotMatrix_mem_specialOrthogonalGroup`, `TiltSwing3D.exists_zRot_reduction` |
| §3.4.1–3.4.2, Eqs. (20)–(22) (lines 681–720): 3D profile, suboptimality of `V-V` and `E-V`, and 7-candidate tetrahedron theorem | `TiltSwing3D.lean`, `TiltEnumeration3D.lean`, `Tetrahedron3D.lean` | `TiltSwing3D.exists_fNumber3D_eq_profileN3DAngles`, `TiltSwing3D.vertex_vertex_not_localMin`, `TiltSwing3D.edge_vertex_not_localMin`, `TiltSwing3D.solveTwoPairNormal_sound`, `TiltSwing3D.tetrahedron_local_min_is_edge_edge_or_face_vertex`, `TiltSwing3D.card_tetrahedronCandidates_le`, `TiltSwing3D.tetrahedron_local_min_mem_seven_candidates`, `TiltSwing3D.exists_globalMin_profileN3D` |
| §3.4.3, Table 3 (lines 722–777): 3D tetrahedron benchmark and Table 3 | `NumericalExamples3D.lean` | `NumericalExamples.ex3DTable_candidates_eval`, `NumericalExamples.ex3DTable_globalMin_unique` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_1102_0048
```
