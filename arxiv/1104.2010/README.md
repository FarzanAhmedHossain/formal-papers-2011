# Formalization of *Notes on Inhomogeneous Quantum Walks* (`arXiv:1104.2010v1`)

## Source & Attribution

- **Title**: *Notes on Inhomogeneous Quantum Walks*
- **Author(s)**: Yutaka Shikano, Hosho Katsura
- **Copyright**: Copyright © 2011 Yutaka Shikano, Hosho Katsura (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1104.2010 (`arXiv:1104.2010v1`); DOI: https://doi.org/10.1063/1.3630169; AIP Conf. Proc. 1363, 151 (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, constructions,
proofs, and spectral results in Yutaka Shikano and Hosho Katsura, *Notes on Inhomogeneous Quantum
Walks* (`arXiv:1104.2010v1`, `proceeding_qw8.tex`), with every declaration placed inside
`namespace Papers.arxiv_1104_2010` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All sound definitions, intermediate lemmas, and independent results of the paper are proved in
full:
- The valid branches of **Theorem 1**: weak localization
  $X_t / t^\eta \Rightarrow \delta_0$ holds for every special rational $\alpha = P / (4Q)$ ($P$ odd,
  $Q \ne 0$) and every $\eta > 0$ (`Papers.arxiv_1104_2010.theorem1_special_rational`), as well as
  for all $\alpha, \theta \in \mathbb{R}$ in the superlinear regime $\eta > 1$
  (`Papers.arxiv_1104_2010.theorem1_superlinear`).
- **Figure 1**: finite confinement and localization for all $\eta > 0$ at
  $\alpha = 1/3$ and $\theta = (2m - 1) / 12$ ($m \in \mathbb{Z}$)
  (`Papers.arxiv_1104_2010.figure1_localization`).
- **Theorem 2** (`(P1)`–`(P6)`) and **Figure 2**: all six spectral symmetry
  and simplicity properties on the $4Q \times 4Q$ confined operators and full $\ell^2(\mathbb{Z}
  \times \{L, R\})$, together with the fundamental triangular domain $0 \le \alpha \le 1/2$,
  $0 \le \arg \lambda \le \pi \alpha$ (`Papers.arxiv_1104_2010.theorem2_confined_spectral_symmetries`,
  `Papers.arxiv_1104_2010.theorem2_full_spectral_symmetries`,
  `Papers.arxiv_1104_2010.exists_walkSymmetry_mem_fundamentalTriangle`,
  `Papers.arxiv_1104_2010.walkSymmetry_eq_on_fundamentalTriangleInterior`).

By contrast, the irrational-parameter weak-localization claim in **Theorem 1**
(`proceeding_qw8.tex:85-98`, Eq. (5)) for arbitrary $\eta > 0$
is mathematically false on $0 < \eta < 1$ and is formally refuted under standard Lean axioms (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Refuted Key Results

- **Theorem 1 — Irrational-parameter weak localization for arbitrary $\eta > 0$**
  (`proceeding_qw8.tex:85-98`, Eq. (5), `arXiv:1104.2010v1`):
  The compiled statement asserts that at $\theta = 0$, for every irrational
  $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ and every $\eta > 0$, the rescaled position
  distribution $X_t / t^\eta$ converges weakly to the Dirac delta distribution at $0$. Using
  Bloch-Floquet ballistic transport at odd-denominator rationals $p / 3^k$
  ([PeriodicBlochTransport.lean](Papers/arxiv_1104_2010/PeriodicBlochTransport.lean)) and finite-time unitary stability
  bounds, we construct an explicit Liouville-style irrational $\alpha$ for which weak convergence
  to $\delta_0$ fails for every normalized initial coin state $\varphi$ ($\|\varphi\| = 1$) and
  every scaling exponent $\eta \in (0, 1)$, formally disproved by
  `Papers.arxiv_1104_2010.theorem1_disproof`,
  `Papers.arxiv_1104_2010.theorem1_irrational_disproof`,
  `Papers.arxiv_1104_2010.exists_irrational_delocalized_inhomWalkWC`, and
  `Papers.arxiv_1104_2010.theorem1_irrational_disproof_for_coin`, with joint standing-hypothesis
  non-vacuity witnessed by `Papers.arxiv_1104_2010.theorem1_irrational_standing_nonvacuous`
  in [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean) (see [Formalization Notes](#formalization-notes)).
  Downstream results not formalized (depend on refuted Theorem 1): None (Theorem 2 and Figures 1–2
  are independent of Theorem 1 and are formalized in full; the valid special-rational
  $\alpha = P/(4Q)$ ($\eta > 0$) and superlinear ($\eta > 1$) branches of Theorem 1 are proved as
  `Papers.arxiv_1104_2010.theorem1_special_rational` and
  `Papers.arxiv_1104_2010.theorem1_superlinear` in [ConfinedWalk.lean](Papers/arxiv_1104_2010/ConfinedWalk.lean)).

## Module Map

- [Papers/arxiv_1104_2010.lean](Papers/arxiv_1104_2010/): Root umbrella module exporting all formalization files.
- [Defs.lean](Papers/arxiv_1104_2010/Defs.lean): Core Hilbert spaces (`PositionHilbert`, `CoinHilbert`, `WalkHilbert`), sitewise unitarity (`IsSiteUnitaryCoin`), coin/shift operators (`coinOperator`, `shiftOperator`, `evolutionWC`, `evolutionCW`), position distributions (`posProb`, `posPMF`, `scaledPosLaw`), weak-convergence tail characterization, finite speed of propagation, and inhomogeneous coins `C(α, θ)`.
- [ConfinedWalk.lean](Papers/arxiv_1104_2010/ConfinedWalk.lean): Reflection barriers (`IsReflectionWall`), interval confinement, proved special-rational (`theorem1_special_rational`) and superlinear (`theorem1_superlinear`) branches of Theorem 1, Figure 1 confinement (`figure1_localization`), and `4Q × 4Q` reduced matrices `cwMatrixPQ` and `confinedWCMatrixPQ`.
- [SpectralSymmetries.lean](Papers/arxiv_1104_2010/SpectralSymmetries.lean): Theorem 2 spectral symmetry properties `(P1)`, `(P2)`, `(P3)`, `(P5)`, and `(P6)` on `cwMatrixPQ`, `confinedWCMatrixPQ`, and full `WalkHilbert`, including the even-odd gauge transformation (`gaugeEvenOdd`, `gaugeEvenOddOp`).
- [Simplicity.lean](Papers/arxiv_1104_2010/Simplicity.lean): Theorem 2 spectral simplicity `(P4)` on coprime `4Q × 4Q` confined matrices (`theorem2_P4_cwMatrix_finrank_le`, `theorem2_P4_cwMatrix_separable`), Wronskian simplicity on full `WalkHilbert` away from reflection walls, `P = 1, Q = 1` check, and scope counterexamples (`non_simple_full_walkHilbert_one_fourth`, `non_simple_cwMatrixPQ_three_three`).
- [FundamentalDomain.lean](Papers/arxiv_1104_2010/FundamentalDomain.lean): `1`-periodicity in `α`, unified Theorem 2 statements (`theorem2_confined_spectral_symmetries`, `theorem2_confinedWC_spectral_symmetries`, `theorem2_full_spectral_symmetries`), Figure 2 fundamental triangular domain `fundamentalTriangle`, strict interior minimality (`walkSymmetry_eq_on_fundamentalTriangleInterior`), and standing-hypothesis non-vacuity (`theorem2_standing_nonvacuous`).
- [PeriodicBlochTransport.lean](Papers/arxiv_1104_2010/PeriodicBlochTransport.lean): Bloch-Floquet reduction and Fejér-kernel ballistic transport lower bound (`periodic_inhomWalkWC_ballistic_tail`) for periodic rational walks `α = p / q` with odd `q ≥ 3`.
- [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean): Liouville-style 3-adic counterexample refuting universal irrational localization in Theorem 1 on `0 < η < 1` (`theorem1_irrational_disproof`, `theorem1_disproof`, `exists_irrational_delocalized_inhomWalkWC`, `theorem1_irrational_standing_nonvacuous`).
- [Formalization Notes](#formalization-notes): Verified mathematical discrepancies and formalization notes for `arXiv:1104.2010v1`.

## Source Correspondence

| Source Location (`arXiv:1104.2010v1`) | Mathematical Content | Formalized Declarations |
|---|---|---|
| Lines 46–64 (Eqs. (1)–(2)) | Hilbert space $\mathcal{H}_p \otimes \mathcal{H}_c$, coin $C$, shift $W$, $U = WC$, sitewise unitarity relations | `Chirality`, `PositionHilbert`, `CoinHilbert`, `WalkHilbert`, `IsSiteUnitaryCoin`, `isSiteUnitaryCoin_iff_mem_unitaryGroup`, `coinOperator`, `shiftOperator`, `evolutionWC`, `evolutionCW` |
| Lines 65–68 (Eq. (3)) | Position probability $\Pr(n; t) = \sum_{\xi} \lvert\bra{n,\xi} U^t \ket{0,\phi}\rvert^2$ and rescaled law $X_t / t^\eta$ | `originKet`, `posProb`, `hasSum_posProb`, `posPMF`, `scaledPosLaw`, `tendsto_scaledPosLaw_diracProba_zero_iff` |
| Lines 72–82 (Eq. (4)) | Inhomogeneous coin $C(\alpha, \theta) = \sum_n \ket{n}\!\bra{n} \otimes \hat{C}_n(\alpha, \theta)$ | `inhomAngle`, `inhomLocalMatrix`, `isSiteUnitaryCoin_inhom`, `inhomLocalUnitary`, `inhomCoin`, `inhomWalkWC`, `inhomWalkCW` |
| Lines 85–98 (Theorem 1, Eq. (5)) | Weak limit $X_t / t^\eta \Rightarrow I$ at $\theta = 0$: proved for $\alpha = P/(4Q)$ ($\eta > 0$) and all $\alpha$ ($\eta > 1$); refuted for irrational $\alpha$ on $0 < \eta < 1$ | `theorem1_special_rational`, `theorem1_superlinear`, `theorem1_disproof`, `theorem1_irrational_disproof`, `exists_irrational_delocalized_inhomWalkWC`, `theorem1_irrational_standing_nonvacuous` |
| Lines 100–111 (Figure 1) | Reflection barriers and finite confinement at $\alpha = 1/3$, $\theta = (2m - 1) / 12$ ($m \in \mathbb{Z}$) | `IsReflectionWall`, `exists_reflectionWalls_one_third`, `posProb_one_third_confined`, `figure1_localization` |
| Lines 113–125 (Theorem 2, `(P1)`–`(P6)`) | Spectral symmetries and simplicity of $WC$ and $CW$ at $\theta = 0$ | `theorem2_P1_cwMatrix`, `theorem2_P1_full`, `theorem2_P2_cwMatrix`, `theorem2_P2_full`, `theorem2_P3_cwMatrix`, `theorem2_P3_full`, `theorem2_P4_cwMatrix_finrank_le`, `theorem2_P4_cwMatrix_separable`, `theorem2_P5_cwMatrix`, `theorem2_P5_full`, `theorem2_P6_cwMatrix_iff`, `theorem2_P6_full`, `theorem2_confined_spectral_symmetries`, `theorem2_full_spectral_symmetries`, `theorem2_standing_nonvacuous` |
| Lines 126–182 (Eqs. (6)–(11)) | Spectral equivalence of $WC$ and $CW$, $4Q \times 4Q$ matrix ${\sf CW}$, boundary equations at $\alpha$ and $\alpha + 1/2$, even-odd gauge transformation | `hasEigenvalue_evolutionWC_iff_evolutionCW`, `evolutionCW_apply_coords`, `cwMatrixPQ`, `cwMatrixPQ_mulVec_apply`, `cwMatrixPQ_add_half_mulVec`, `gaugeEvenOdd`, `gaugeEvenOddOp`, `inhomWalkCW_add_half_gaugeEvenOddOp` |
| Lines 184–197 (Figure 2) | Eigenvalue argument diagram and smallest fundamental triangular domain $0 \le \alpha \le 1/2$, $0 \le \varphi \le \pi\alpha$ | `fundamentalTriangle`, `fundamentalTriangleInterior`, `IsWalkSymmetry`, `isWalkSymmetry_preserves_full_spectrum`, `exists_walkSymmetry_mem_fundamentalTriangle`, `walkSymmetry_eq_on_fundamentalTriangleInterior`, `exists_cwMatrixPQ_eigenvalue_in_fundamentalTriangle` |

## Formalization Notes

The following mathematical discrepancies appear in the compiled LaTeX source of Yutaka Shikano
and Hosho Katsura, *Notes on Inhomogeneous Quantum Walks* (`arXiv:1104.2010v1`,
`proceeding_qw8.tex`, published in AIP Conf. Proc. 1363, 151 (2011), DOI:
`10.1063/1.3630169`). All counterexamples, disproofs, and scope witnesses below are formalized in
`Papers/arxiv_1104_2010/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 1 (`proceeding_qw8.tex:85-98`, Eq. (5),
   `arXiv:1104.2010v1`) — Irrational-parameter weak localization fails for $0 < \eta < 1$
   (Refuted Key Result)**:
   Theorem 1 states that at $\theta = 0$, for any irrational
   $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ and any special rational $\alpha = P / (4Q) \in
   \mathbb{Q}$ ($P$ odd, $Q$ coprime), the rescaled position distribution $X_t / t^\eta$ converges
   weakly to the Dirac delta distribution $I$ ($f(x) = \delta(x)$) as $t \to \infty$ for every
   positive parameter $\eta > 0$.
   - **Valid regimes proved in Lean**:
     - For every special rational $\alpha = P / (4Q)$ ($P$ odd, $Q \ne 0$, even without assuming
       coprimality), sites $n = \pm Q$ act as reflection barriers ($\cos(2\pi \alpha (\pm Q)) =
       0$), trapping the walk inside $[-Q, Q]$ for all $t \ge 0$ and yielding $X_t / t^\eta
       \Rightarrow \delta_0$ for all $\eta > 0$ (`Papers.arxiv_1104_2010.theorem1_special_rational`
       in [ConfinedWalk.lean](Papers/arxiv_1104_2010/ConfinedWalk.lean)).
     - For all $\alpha, \theta \in \mathbb{R}$ and every superlinear exponent $\eta > 1$, finite
       speed of propagation ($\lvert X_t \rvert \le t$) yields $X_t / t^\eta \Rightarrow \delta_0$
       (`Papers.arxiv_1104_2010.theorem1_superlinear` in [ConfinedWalk.lean](Papers/arxiv_1104_2010/ConfinedWalk.lean)).
   - **Counterexample for irrational $\alpha$ on $0 < \eta < 1$**:
     For any rational $\alpha = p / q$ with odd $q \ge 3$, $\cos(2\pi (p/q) r) \ne 0$ for all
     $r \in \mathbb{Z}$, and Bloch-Floquet reduction to a $2q \times 2q$ unitary band operator
     yields ballistic spreading with positive group velocity $v > 0$: at least $1/2$ of the
     position probability weight lies at $\lvert n \rvert \ge v t$ for all sufficiently large $t$
     (`Papers.arxiv_1104_2010.periodic_inhomWalkWC_ballistic_tail` in
     [PeriodicBlochTransport.lean](Papers/arxiv_1104_2010/PeriodicBlochTransport.lean)). Approximating a Liouville-style
     irrational $\alpha = \sum_{j=0}^\infty 3^{-e_j}$ rapidly by odd-denominator rationals
     $p_k / 3^{e_k}$ and combining ballistic spreading at times $t_k$ with the finite-time
     unitary stability bound $\lVert U_\alpha^t \ket{0, \varphi} - U_\beta^t \ket{0, \varphi}
     \rVert \le 12 t^2 \lvert \alpha - \beta \rvert \lVert \varphi \rVert$ shows that for this
     irrational $\alpha$, weak convergence $X_t / t^\eta \Rightarrow \delta_0$ fails for **every**
     normalized initial coin state $\varphi$ ($\lVert \varphi \rVert = 1$) and **every** scaling
     exponent $\eta \in (0, 1)$.
   - **Formal disproof and non-vacuity declarations**:
     - `Papers.arxiv_1104_2010.theorem1_disproof` in
       [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean) (refutes the literal
       combined universal statement of Theorem 1).
     - `Papers.arxiv_1104_2010.theorem1_irrational_disproof` in
       [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean) (refutes universal
       weak localization over $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ and $\eta > 0$).
     - `Papers.arxiv_1104_2010.exists_irrational_delocalized_inhomWalkWC` and
       `Papers.arxiv_1104_2010.theorem1_irrational_disproof_for_coin` in
       [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean) (explicit irrational
       $\alpha$ failing localization for all normalized coins $\varphi$ and all $\eta \in (0, 1)$).
     - `Papers.arxiv_1104_2010.theorem1_irrational_standing_nonvacuous` in
       [IrrationalDelocalization.lean](Papers/arxiv_1104_2010/IrrationalDelocalization.lean) (joint non-vacuity witness
       for all standing coin-unitarity, irrationality, normalization, and exponent hypotheses).
   - **Downstream impact**: None. No subsequent statement in `proceeding_qw8.tex` depends on
     Theorem 1; Theorem 2 and Figures 1–2 are independent and are proved in full.

2. **Theorem 2, Property `(P4)` (`proceeding_qw8.tex:120`, `arXiv:1104.2010v1`) — Simplicity
   applies to the coprime $4Q \times 4Q$ confined operator**:
   Property `(P4)` states that all eigenvalues of the evolution operator are simple (nondegenerate).
   In the proof (`proceeding_qw8.tex:142-151`) and Figure 2 caption (`proceeding_qw8.tex:195-196`),
   the analysis is carried out on the $4Q \times 4Q$ confined matrix ${\sf CW}$ for $\alpha = P /
   (4Q)$ with $P$ odd and $\gcd(\lvert P \rvert, Q) = 1$, where every eigenvalue indeed has
   geometric and algebraic multiplicity $1$ (`Papers.arxiv_1104_2010.theorem2_P4_cwMatrix_finrank_le`,
   `Papers.arxiv_1104_2010.theorem2_P4_cwMatrix_separable`,
   `Papers.arxiv_1104_2010.theorem2_P4_confinedWC_finrank_le`, and
   `Papers.arxiv_1104_2010.theorem2_P4_confinedWC_separable` in [Simplicity.lean](Papers/arxiv_1104_2010/Simplicity.lean)),
   and Wronskian simplicity also holds on the full Hilbert space $\ell^2(\mathbb{Z} \times
   \{L, R\})$ whenever no site is a reflection wall
   (`Papers.arxiv_1104_2010.hasEigenvalue_inhomWalkWC_finrank_le_one` in
   [Simplicity.lean](Papers/arxiv_1104_2010/Simplicity.lean)). On the unrestricted full Hilbert space at $\alpha = 1/4$
   (where reflection walls decouple the lattice into periodic $2$-site cells) or for non-coprime
   $(P, Q) = (3, 3)$, the $1$-eigenspace has multiplicity at least $2$
   (`Papers.arxiv_1104_2010.non_simple_full_walkHilbert_one_fourth` and
   `Papers.arxiv_1104_2010.non_simple_cwMatrixPQ_three_three` in
   [Simplicity.lean](Papers/arxiv_1104_2010/Simplicity.lean)).

3. **Minor typographical note (`proceeding_qw8.tex:129`, `arXiv:1104.2010v1`)**:
   Line 129 reads "the eigenvalues of $WC$ and $WC$ are identical", where the second $WC$ is a
   typographical slip for $CW$ (as confirmed by the next sentence, "Therefore, we only study the
   eigenvalues of $CW$"). The unitary equivalence between $WC$ and $CW$ is formalized in
   `Papers.arxiv_1104_2010.hasEigenvalue_evolutionWC_iff_evolutionCW` in [Defs.lean](Papers/arxiv_1104_2010/Defs.lean).
