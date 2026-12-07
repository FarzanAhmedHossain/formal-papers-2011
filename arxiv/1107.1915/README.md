# Interface Growth in the Channel Geometry and Tripolar Loewner Evolutions (`arXiv:1107.1915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miguel A. Durán and Giovani L. Vasconcelos, *"Interface growth in the
channel geometry and tripolar Loewner evolutions"* (`arXiv:1107.1915v1`, *Phys. Rev. E* **84**,
051602, 2011; `preprint_pre.tex`).

## Source & Attribution

- **Title**: *Interface growth in the channel geometry and tripolar Loewner evolutions*
- **Author(s)**: Miguel A. Durán, Giovani L. Vasconcelos
- **Copyright**: Copyright © 2011 Miguel A. Durán, Giovani L. Vasconcelos (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1107.1915 (`arXiv:1107.1915v1`); DOI: https://doi.org/10.1103/PhysRevE.84.051602; Phys. Rev. E 84, 051602 (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, and constructions in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Complete analytical and algebraic coverage**: All mathematical definitions, derivations, identities, ODE conjugations, stability and asymptotic theorems, Schwarz–Christoffel small-angle expansions, growth-factor sum rules, endpoint eliminations, and symmetry-preservation results across Sections II.A–II.C and III.A–III.B of `preprint_pre.tex` (`arXiv:1107.1915v1`, Eqs. (1)–(46)) are formalized in Lean 4. Numerical time-integration plots in Figs. 2, 5–10 (`fig2a.eps`–`fig10.eps`) are computational PDE/ODE illustrations rather than mathematical claims; their algebraic and analytic inputs (fixed points, trajectories, growth-factor eliminations, symmetry invariants, and benchmark values `d_1 = 2/3, d_2 = 1/3`) are proved in Lean, while four printed typographical/algebraic discrepancies in the source preprint are isolated with formal counterexamples in [Formalization Notes](#formalization-notes).
- **Hydrodynamic capacity and infinity-scaling scope (Section II.A, Eq. (1))**: `SatisfiesChannelHydrodynamicCondition g C` formalizes Eq. (1) (`g(z) = z - i C + O(1/|z|)` as `Im z → +∞` in `Complex.halfChannel`). `tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic`, `tendsto_transformedChannelMap_div_cobounded`, and `tendsto_transformedChannelMap_div_cobounded_standard` prove the Section II.A infinity scaling `φ(g z) / φ(z) → exp(-(π/2) C)` and `g̃(w) / w → exp(-π² t / 4)` (for `C = π t / 2`) for arbitrary maps satisfying `SatisfiesChannelHydrodynamicCondition` with `O(1/|z|)` remainder (generalizing the exact-shift helper `tendsto_halfChannelToUpperHalfPlane_shift_div`). `channelCapacity_eq_integral` integrates `C'(s) = (π / 2) d(s)` directly from `C(0) = 0` via the fundamental theorem of calculus, while `hasDerivAt_channelCapacity_of_loewner` and `channelCapacity_eq_integral_of_loewner` derive `C'(s) = (π / 2) d(s)` and `C(t) = (π / 2) ∫_0^t d(s) ds` from `SatisfiesChannelHydrodynamicCondition`, the channel Loewner ODE Eq. (11), and vanishing time-derivative of the `O(1/|z|)` hydrodynamic remainder as `Im z → +∞`.
- **Canonical carriers**: The open upper half-channel `{z : ℂ | z.re ∈ Ioo (-1) 1 ∧ 0 < z.im}` and its biholomorphism `φ(z) = sin((π / 2) z)` onto `UpperHalfPlane.upperHalfPlaneSet` are formalized in the shared library module `PaperLib.Analysis.Complex.HalfChannelMap`; Schwarz–Christoffel primitives and boundary evaluations reuse `TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.{Primitive,Boundary}`; and complex power/argument calculus uses `TauCeti.Analysis.Complex.UpperHalfPlane.Cpow` and `TauCeti.Analysis.SpecialFunctions.Complex.Arg`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
| :--- | :--- | :--- |
| Section II.A (`preprint_pre.tex:63–108`, Eqs. (1)–(4), Fig. 1) | Open upper half-channel `ℂ.halfChannel`, conformal equivalence `φ(z) = sin((π/2)z)` and `ψ(w) = (2/π) arcsin w`, boundary fixed points `±1, 0`, derivatives, conformality, and high-ordinate exponential scaling | `PaperLib.Analysis.Complex.HalfChannelMap` (`Complex.halfChannel`, `Complex.halfChannelToUpperHalfPlane`, `Complex.upperHalfPlaneToHalfChannel`, `Complex.bijOn_halfChannelToUpperHalfPlane`, `Complex.hasDerivAt_halfChannelToUpperHalfPlane`, `Complex.hasDerivAt_upperHalfPlaneToHalfChannel`, `Complex.conformalAt_halfChannelToUpperHalfPlane`, `Complex.conformalAt_upperHalfPlaneToHalfChannel`, `Complex.tendsto_halfChannelToUpperHalfPlane_mul_exp`) |
| Section II.A (`preprint_pre.tex:76–155`, Eqs. (1), (5)–(12)) | Empty-channel initial identity, semigroup conjugation, infinitesimal slit-perturbation derivation of the UHP tripolar Loewner field, two-way channel/UHP ODE equivalence, Laurent-drift driving ODEs, fixed points `±1`, hydrodynamic capacity integral `C(t) = (π/2) ∫_0^t d(s) ds` from Eq. (1) + Eq. (11), and general `O(1/|z|)` hydrodynamic infinity scaling `g̃_t(w) / w → exp(-π² t / 4)` | `Papers.arxiv_1107_1915.Defs`, `Papers.arxiv_1107_1915.ChannelFingers` (`SatisfiesChannelHydrodynamicCondition`, `transformedChannelMap_id_of_initial`, `transformedChannelMap_semigroup`, `tendsto_tripolarNormalized_slit_perturbation`, `hasDerivAt_halfChannelToUpperHalfPlane_comp_channelLoewner`, `hasDerivAt_upperHalfPlaneToHalfChannel_comp_uhpLoewner`, `tendsto_tripolarChannelFingerField_sub_pole`, `hasDerivAt_transformedDrivingPoint_of_channelDriving`, `hasDerivAt_channelDriving_of_transformedDrivingPoint`, `hasDerivAt_channelCapacity_of_loewner`, `channelCapacity_eq_integral`, `channelCapacity_eq_integral_of_loewner`, `tendsto_halfChannelToUpperHalfPlane_comp_div_of_hydrodynamic`, `tendsto_transformedChannelMap_div_cobounded`, `tendsto_transformedChannelMap_div_cobounded_standard`) |
| Section II.A & II.C (`preprint_pre.tex:158–185, 263–270`, Eqs. (13)–(14), (25)) | Multifinger channel/UHP Loewner conjugation, Laurent-drift driving system, two-finger specialization, exact centerline finger trajectory `i * (2 / π) * arcosh (exp (π² t / 4))`, continuous tripolar Loewner chain reduction for discrete Dirac sums, and counterexample to printed `d_i` in Eq. (14) | `Papers.arxiv_1107_1915.ChannelFingers` (`hasDerivAt_halfChannelToUpperHalfPlane_comp_multiChannel`, `tendsto_multiChannelFingerField_sub_pole`, `tripolarUHPMultiDrivingField_two_zero`, `tripolarUHPMultiDrivingField_two_one`, `errata_eq121_counterexample`, `centerline_invariant_eq_exp`, `centerline_tip_trajectory_invariant`, `tripolarLoewnerChain_diracSum_eq_multiFingerField`) |
| Section II.B (`preprint_pre.tex:186–222`, Eqs. (15)–(20)) | Two-finger stationary driving fixed point `(ã₁⁰, ã₂⁰)` in `(-1, 0) × (0, 1)`, existence, uniqueness, equal-weight symmetry (channel coordinates `∓1/2`, UHP fixed points `∓√(1/2)`), linear stability via verified Fréchet/partial-derivative Jacobian (`Matrix.trace J < 0`, `0 < Matrix.det J`), rational partial fractions, implicit integral of motion, and counterexample to printed tilde slip at `preprint_pre.tex:200` | `Papers.arxiv_1107_1915.TwoFingerStationary` (`twoFingerStationary_bounds`, `twoFingerStationary_isFixedPoint`, `twoFingerStationary_unique`, `twoFingerStationary_symmetric`, `errata_twoFinger_tilde_half_counterexample`, `hasFDerivAt_twoFingerDrivingFields`, `hasDerivAt_twoFingerDrivingFields`, `twoFingerDrivingJacobian_trace_neg`, `twoFingerDrivingJacobian_det_pos`, `twoFingerAlpha_partial_fractions`, `hasDerivAt_twoFingerImplicitLHS_mul_exp`, `twoFingerImplicitLHS_eq_exp_on_Icc`) |
| Section II.B (`preprint_pre.tex:225–261`, Eqs. (21)–(24)) | Boundary modulus limits along tip trajectories at `ã₁, ã₂`, strict ordering `-1 < x₁ < x₂ < 1`, high-ordinate asymptotic convergence to vertical axes `x_{1,2} = (α₁ - α₂ ∓ α₃) / 2` at vertical speed `π / 2`, and `d₁ = 2/3, d₂ = 1/3` benchmark | `Papers.arxiv_1107_1915.TwoFingerAsymptotics` (`norm_twoFingerImplicitLHS_tendsto_tip1`, `norm_twoFingerImplicitLHS_tendsto_tip2`, `twoFingerAsymptoticX_bounds`, `tendsto_twoFingerTip1_asymptotics`, `tendsto_twoFingerTip2_asymptotics`, `twoFingerBenchmark_twoThirds_oneThird`) |
| Section III.A (`preprint_pre.tex:286–427`, Eqs. (26)–(42), Figs. 3–4) | Polygonal interface sum rules, Abel-summation height reconstruction, first-order height scaling, affine uniqueness and basepoint invariance of Schwarz–Christoffel tripolar normalization, first-order logarithmic expansion, small-time derivation of the generalized interface Loewner and driving ODEs, and trigonometric formula for `d̃_i` | `Papers.arxiv_1107_1915.InterfaceEvolution` (`sum_exactVertexAngle_eq_zero`, `satisfiesLinearMomentSumRules_linearizedVertexAngle`, `linearizedVertexAngle_reconstructPolygonalHeight`, `hasDerivAt_im_halfChannelToUpperHalfPlane_vertical`, `tripolarNormalizedMap_affine_unique`, `hasDerivAt_firstOrderSCPrimitive`, `hasDerivAt_schwarzChristoffelIntegrand_scale`, `tendsto_tripolarNormalized_firstOrderSCPrimitive`, `tendsto_re_interfaceLoewnerField_vertical`, `tendsto_transformedVertexHeight_div`, `satisfiesLinearMomentSumRules_transformedGrowthFactorVec`) |
| Section III.B (`preprint_pre.tex:428–543`, Eqs. (43)–(46)) | Unique endpoint growth-factor elimination (`N = M + 2`), general and symmetric single-tip (`N = 3`) reductions, monotonic channel filling (`0 < ã < 1 → ã' > 0`), mirror-symmetry invariance for symmetric two-tip (`N = 5`) and coupled two-interface (`N = 6`) flows, decoupled per-interface sum rules, and formal counterexamples to Eqs. (45) and (46) | `Papers.arxiv_1107_1915.InterfaceExamples` (`assembleGrowthFactorVec`, `endpointGrowthFactors_unique`, `singleTipGeneralEndpointFactors`, `symmetricSingleTip_sumRules`, `symmetricSingleTip_transformedGrowthFactors`, `symmetricSingleTip_loewnerField_eq`, `symmetricSingleTip_drivingField_endpoints`, `symmetricSingleTipDrivingField_pos`, `errata_eq_ast_counterexample`, `errata_symmetric_growth_factor_counterexample`, `symmetricTwoTip_sumRules`, `symmetricTwoTip_transformedGrowthFactors_symm`, `symmetricTwoTip_drivingField_symm`, `channelVertexHeightCoeff_prefix_zero`, `symmetricTwoInterface_block_sumRules`, `symmetricTwoInterface_transformedGrowthFactors_symm`, `symmetricTwoInterface_drivingField_symm`) |

## Formalization Notes

All notes below refer to the compiled LaTeX source of Miguel A. Durán and Giovani L. Vasconcelos,
*Interface growth in the channel geometry and tripolar Loewner evolutions* (`arXiv:1107.1915v1`,
*Phys. Rev. E* **84**, 051602, 2011; `preprint_pre.tex`).

### 1. Subscript in the Multifinger Driving Equation (Eq. (14), `preprint_pre.tex:170`)

- **Compiled source statement**: Eq. (14) (`preprint_pre.tex:170`) writes
  $$\dot{\tilde{a}}_i = -\frac{\pi^2}{8} d_i(t) \tilde{a}_i + \frac{\pi^2}{4}(1 - \tilde{a}_i^2) \sum_{\substack{j=1 \\ j \ne i}}^n \frac{d_i(t)}{\tilde{a}_i - \tilde{a}_j},$$
  printing $d_i(t)$ in the numerator of the $j \ne i$ interaction sum.
- **Discrepancy**: Evaluating the Laurent-drift limit of the multifinger Loewner equation
  Eq. (13) (`preprint_pre.tex:160`) as $\tilde{g}_t \to \tilde{a}_i$ — as well as the paper's
  own two-finger specialization in Eqs. (15)–(16) (`preprint_pre.tex:188-193`) — produces $d_j(t)$
  in the numerator of the interaction term:
  $$\dot{\tilde{a}}_i = -\frac{\pi^2}{8} d_i(t) \tilde{a}_i + \frac{\pi^2}{4}(1 - \tilde{a}_i^2) \sum_{\substack{j=1 \\ j \ne i}}^n \frac{d_j(t)}{\tilde{a}_i - \tilde{a}_j}.$$
- **Formalization & counterexample**:
  - `tripolarUHPMultiDrivingField` (`Papers/arxiv-1107.1915/Defs.lean`) implements the consistent
    formula with numerator `d j`, matching the Laurent-drift theorem
    `tendsto_multiChannelFingerField_sub_pole` and specializing exactly to `twoFingerDrivingField1`
    and `twoFingerDrivingField2` (`tripolarUHPMultiDrivingField_two_zero` and
    `tripolarUHPMultiDrivingField_two_one` in `Papers/arxiv-1107.1915/ChannelFingers.lean`).
  - `tripolarUHPMultiDrivingFieldPrinted` preserves the printed `d i` formula verbatim, and
    `errata_eq121_counterexample` (`Papers/arxiv-1107.1915/ChannelFingers.lean`) proves that at
    $n = 2$ with $d = (2/3, 1/3)$ and $\tilde{a} = (-1/2, 1/2)$ (which satisfies all standing
    assumptions $d_1 + d_2 = 1$, $d_i > 0$, $-1 < \tilde{a}_1 < \tilde{a}_2 < 1$), the printed
    expression differs from both `twoFingerDrivingField1` and `tripolarUHPMultiDrivingField`.

### 2. Factor of $1/2$ in the Symmetric Single-Tip Driving Equation (Eq. (45), `preprint_pre.tex:448`)

- **Compiled source statement**: In Section III.B.1 (`preprint_pre.tex:434-450`), with symmetric
  single-tip parameters $(a_1, a_2, a_3) = (-a, 0, a)$, $\tilde{a}_1 = -\tilde{a}$, $\tilde{a}_2 = 0$,
  $\tilde{a}_3 = \tilde{a}$, $(\tilde{d}_1, \tilde{d}_2, \tilde{d}_3) = (\tilde{d}/2, -\tilde{d}, \tilde{d}/2)$,
  and $\tilde{d} = |\tilde{d}_2|$, Eq. (43) (`preprint_pre.tex:437`) carries an overall factor of
  $\frac{1}{2}\tilde{d}(t)$, whereas Eq. (45) (`preprint_pre.tex:448`) writes
  $$\dot{\tilde{a}}(t) = \tilde{d}(t)(2 \ln 2 - A_s)\tilde{a}.$$
- **Discrepancy**: Substituting $(-\tilde{a}, 0, \tilde{a})$ and $(\tilde{d}/2, -\tilde{d}, \tilde{d}/2)$
  directly into the general driving ODE Eq. (38) (`preprint_pre.tex:390`) — equivalently,
  evaluating the right-hand side of Eq. (43) at $\tilde{g}_t = \tilde{a}$ with
  $2\tilde{a}\ln(2\tilde{a}) - 2\tilde{a}\ln\tilde{a} = 2\tilde{a}\ln 2$ — yields the factor
  $\frac{1}{2}\tilde{d}(t)$ matching Eq. (43):
  $$\dot{\tilde{a}}(t) = \frac{1}{2}\tilde{d}(t)(2 \ln 2 - A_s)\tilde{a}.$$
- **Formalization & counterexample**:
  - `symmetricSingleTipDrivingField` (`Papers/arxiv-1107.1915/Defs.lean`) uses the consistent
    factor `(dTilde / 2) * (2 * Real.log 2 - symmetricInterfaceCoeffA aTilde) * aTilde`, which is
    proved equal to `interfaceDrivingField ![-aTilde, 0, aTilde] ![dTilde / 2, -dTilde, dTilde / 2] 2`
    in `symmetricSingleTip_drivingField_endpoints` and strictly positive on $0 < \tilde{a} < 1$,
    $\tilde{d} > 0$ in `symmetricSingleTipDrivingField_pos`
    (`Papers/arxiv-1107.1915/InterfaceExamples.lean`).
  - `symmetricSingleTipDrivingFieldPrinted` retains Eq. (45) verbatim, and
    `errata_eq_ast_counterexample` (`Papers/arxiv-1107.1915/InterfaceExamples.lean`) proves at
    $\tilde{d} = 1$, $\tilde{a} = 1/2$ that it differs from both `symmetricSingleTipDrivingField` and
    `interfaceDrivingField ![-(1 / 2), 0, 1 / 2] ![1 / 2, -1, 1 / 2] 2`.

### 3. Symmetric Single-Tip Transformed Growth Factor (Eq. (46), `preprint_pre.tex:452-454`)

- **Compiled source statement**: In Eq. (46) (`preprint_pre.tex:452-454`), substituting the symmetric
  single-tip data ($N = 3$, $a_1 = -a$, $a_2 = 0$, $a_3 = a$, $d_2 = -1$, $d_1 = d_3 = 1/2$) into
  Eq. (39) (`preprint_pre.tex:409`) and Eq. (40) (`preprint_pre.tex:414`), the text writes
  $$\tilde{d}(t) = \frac{\pi}{2} \tan\!\left[\frac{\pi}{2} a(t)\right] = \frac{\pi}{2}\frac{\tilde{a}(t)}{\sqrt{1 - \tilde{a}^2(t)}}.$$
- **Discrepancy**: In Eq. (40), $C_1 = 0$, $C_3 = 0$ (by $\sum_{j=1}^3 d_j = 0$ and
  $\sum_{j=1}^3 a_j d_j = 0$), and $C_2 = \frac{\pi}{2} d_1 (a_2 - a_1) = \frac{\pi a}{4}$.
  Substituting into Eq. (39) at $i = 2$ (with $\tilde{a}_1 = -\tilde{a}$, $\tilde{a}_2 = 0$,
  $\tilde{a}_3 = \tilde{a}$, $\tilde{a} = \sin(\pi a / 2)$) gives
  $$\tilde{d}_2 = \frac{-C_2}{\tilde{a}} + \frac{-C_2}{\tilde{a}} = -\frac{\pi a / 2}{\sin(\pi a / 2)}, \qquad \text{so} \quad |\tilde{d}_2| = \frac{\pi a / 2}{\sin(\pi a / 2)}.$$
- **Formalization & counterexample**:
  - `symmetricSingleTip_transformedGrowthFactors` (`Papers/arxiv-1107.1915/InterfaceExamples.lean`)
    derives the exact transformed growth factors from Eqs. (39)–(40) as
    $(\tilde{d}_1, \tilde{d}_2, \tilde{d}_3) = (\tilde{d}_{\mathrm{actual}}/2, -\tilde{d}_{\mathrm{actual}}, \tilde{d}_{\mathrm{actual}}/2)$
    with `symmetricSingleTipGrowthFactorActual a = (π / 2 * a) / Real.sin (π / 2 * a)`.
  - `symmetricSingleTipGrowthFactorPrinted_eq_sqrt` proves the trigonometric identity between
    $(\pi / 2) \tan(\pi a / 2)$ and $(\pi / 2)\tilde{a}/\sqrt{1 - \tilde{a}^2}$ for $a \in (-1, 1)$,
    and `errata_symmetric_growth_factor_counterexample` proves at $a = 1/2$ that the printed
    formula $(\pi/2)\tan(\pi/4) = \pi/2$ differs from both `symmetricSingleTipGrowthFactorActual (1 / 2)`
    ($\pi / (2\sqrt{2})$) and `-transformedGrowthFactorVec ![-(1 / 2), 0, 1 / 2] ![1 / 2, -1, 1 / 2] 1`.

### 4. Equal-Weight Symmetric Two-Finger Fixed-Point Coordinates (Section II.B prose after Eq. (17), `preprint_pre.tex:200`)

- **Compiled source statement**: In Section II.B (`preprint_pre.tex:200`), immediately after
  stating the two-finger stationary upper-half-plane fixed point formula Eq. (17), the text
  writes: *"Note that if $d_1=d_2$, one has $\tilde{a}_1^0=-1/2$ and $\tilde{a}_2^0=1/2$, and the
  solution corresponds to two identical fingers growing vertically."*
- **Discrepancy**: With $d_1 = d_2 = 1/2$ (from $d_1 + d_2 = 1$), substituting into Eq. (17)
  (`preprint_pre.tex:197`) gives the upper-half-plane stationary coordinates
  $$\tilde{a}_1^0 = -\sqrt{\frac{2(1/2)^2(3/2)}{3/2}} = -\frac{1}{\sqrt{2}}, \qquad \tilde{a}_2^0 = \frac{1}{\sqrt{2}},$$
  whose inverse sine images in the channel geometry are $a_1^0 = \frac{2}{\pi}\arcsin(-1/\sqrt{2}) = -1/2$
  and $a_2^0 = \frac{2}{\pi}\arcsin(1/\sqrt{2}) = 1/2$ (matching the centerlines of the two
  half-channels $(-1, 0)$ and $(0, 1)$). Thus `preprint_pre.tex:200` places tildes on the
  channel coordinates $a_{1,2}^0 = \mp 1/2$.
- **Formalization & counterexample**:
  - `twoFingerStationary_symmetric` (`Papers/arxiv-1107.1915/TwoFingerStationary.lean`) proves
    both the upper-half-plane fixed-point values `twoFingerStationaryLeft (1 / 2) (1 / 2) = -Real.sqrt (1 / 2)`,
    `twoFingerStationaryRight (1 / 2) (1 / 2) = Real.sqrt (1 / 2)` and the channel-coordinate /
    asymptotic-axis values `∓1 / 2`.
  - `errata_twoFinger_tilde_half_counterexample` (`Papers/arxiv-1107.1915/TwoFingerStationary.lean`)
    proves `twoFingerStationaryLeft (1 / 2) (1 / 2) ≠ -(1 / 2)`,
    `twoFingerStationaryRight (1 / 2) (1 / 2) ≠ 1 / 2`, and that `(-1/2, 1/2)` is not a zero of
    the driving field (`twoFingerDrivingField1 (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2) ≠ 0`).
