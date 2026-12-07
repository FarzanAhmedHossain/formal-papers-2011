# Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm (`arXiv:1109.0217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the tight-frame transforms, soft-thresholding proximal shrinkage, tri-mean boundary-intensity range estimation, contrast-stretching thresholding, masked tight-frame denoising update, and finite-step binary convergence theorem from Xiaohao Cai, Raymond Chan, Serena Morigi, and Fiorella Sgallari, *"Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm"* (`arXiv:1109.0217v1`).

## Formalization Notes

The notes below record two edge-case statement discrepancies identified while formalizing Section III of Xiaohao Cai, Raymond Chan, Serena Morigi, and Fiorella Sgallari, *"Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm"* (`arXiv:1109.0217v1`)—together with compiling Lean 4 counterexamples on 2D pixel grids and the corresponding amended statements—as well as the finite-grid boundary condition adopted in Section II.

---

### 1. Step (ii) Contrast-Stretch Degeneracy and Exterior Pixels (Eqs. (11)–(13), lines 439–473)

#### Source Statement (`arXiv:1109.0217v1`)

In Step (ii), the paper defines the active intensity extrema over the current candidate boundary set $\Lambda^{(i)}$:
$$M_i = \max \{ f^{(i)}_j \mid \alpha_i \le f^{(i)}_j \le \beta_i,\; j \in \Lambda^{(i)} \}, \qquad m_i = \min \{ f^{(i)}_j \mid \alpha_i \le f^{(i)}_j \le \beta_i,\; j \in \Lambda^{(i)} \},$$
and applies the piecewise linear contrast stretch across all $j \in \Omega$:
$$f^{(i+1/2)}_j = \begin{cases} 0, & \text{if } f^{(i)}_j \le \alpha_i, \\ \dfrac{f^{(i)}_j - m_i}{M_i - m_i}, & \text{if } \alpha_i \le f^{(i)}_j \le \beta_i, \\ 1, & \text{if } \beta_i \le f^{(i)}_j, \end{cases}$$
followed by $\Lambda^{(i+1)} = \{ j \in \Omega \mid 0 < f^{(i+1/2)}_j < 1 \}$.

#### Discrepancies

Two edge cases arise when applying the literal formula (`literalPaperThresholdStep` in `Papers/arxiv_1109_0217/Thresholding.lean`):

1. **Degenerate active slice ($M_i = m_i$)**: Even when $\{j \in \Lambda^{(i)} \mid \alpha_i < f^{(i)}_j < \beta_i\}$ is nonempty, all active boundary pixels in $[\alpha_i, \beta_i]$ can share a single intensity value, giving $M_i = m_i$ and zero denominator $M_i - m_i = 0$.
   - **Lean witness (`degenerateStretchImage2D_discrepancy`)**: On the $3 \times 4$ 2D image with row profile $[0, \tfrac{1}{2}, 1, 0]$ and $\epsilon = \tfrac{3}{1000}$, we have $f^{(0)} \in [0, 1]$, $\Lambda^{(0)} = \{0,1,2\} \times \{0,1,2\}$, $[\alpha_0, \beta_0] = [\tfrac{3}{8}, \tfrac{5}{8}]$, active slice $\{0,1,2\} \times \{1\}$ with intensity $\tfrac{1}{2} \in (\alpha_0, \beta_0)$, and $m_0 = \tfrac{1}{2} = M_0$.
2. **Exterior pixels in $(\alpha_0, m_0) \cup (M_0, \beta_0)$ at $i = 0$**: At $i = 0$, pixels $j \notin \Lambda^{(0)}$ have discrete gradient $< \epsilon$ rather than binary values $\{0, 1\}$. When $m_0 < M_0$, an exterior pixel $j \notin \Lambda^{(0)}$ can lie in $(\alpha_0, m_0)$, making $(f^{(0)}_j - m_0)/(M_0 - m_0) < 0$; then $f^{(1/2)}$ is not a binary image ($f^{(1/2)}_j \notin \{0, 1\}$), yet $\Lambda^{(1)} = \{j \in \Omega \mid 0 < f^{(1/2)}_j < 1\} = \emptyset$, breaking the stopping equivalence "$f^{(i+1/2)}$ is binary $\iff \Lambda^{(i+1)} = \emptyset$".
   - **Lean witness (`outOfBoundsStretchImage2D_discrepancy`)**: On the $3 \times 13$ 2D image with row profile $[0, \tfrac{1}{10}, \tfrac{2}{10}, \tfrac{3}{10}, \tfrac{2}{5}, \tfrac{3}{10}, \tfrac{2}{10}, \tfrac{1}{10}, 0, \tfrac{9}{20}, 1, \tfrac{11}{20}, 0]$ and $\epsilon = \tfrac{3}{20}$, we have $m_0 = \tfrac{9}{20} < \tfrac{11}{20} = M_0$, while column $4$ lies outside $\Lambda^{(0)}$ with $f^{(0)}_{(0,4)} = \tfrac{2}{5} \in (\alpha_0, m_0) = (\tfrac{29}{80}, \tfrac{9}{20})$, giving `literalPaperThresholdStep` value $-\tfrac{1}{2} \notin \{0, 1\}$ and empty open-interval set $\{p \mid 0 < f^{(1/2)}_p < 1\} = \emptyset$.

#### Amended Formulation (`contrastThresholdStep`)

Clamping intensities below $m_i$ to $0$ and above $M_i$ to $1$ (and mapping to $\{0, 1\}$ when the active slice is empty or $M_i \le m_i$) in `contrastThresholdStep`:
- Guarantees $f^{(i+1/2)}_j \in [0, 1]$ for all $j \in \Omega$ (`contrastThresholdStep_mem_Icc`);
- Preserves the exact stopping equivalence `IsBinaryImage (contrastThresholdStep Λ f) ↔ nextBoundarySet Λ f = ∅` (`isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty`);
- Coincides identically with `literalPaperThresholdStep` whenever $m_i < M_i$ and exterior pixels lie outside $(0, 1)$, in particular on every iteration $i \ge 1$ (`literalPaperThresholdStep_eq_contrastThresholdStep_of_outside_extreme`).

---

### 2. Initial-Step ($i = 0$) Candidate-Boundary Cardinality Non-Monotonicity (Eq. (6), Eq. (13), and Theorem 1, lines 391, 468, 546–559)

#### Source Statement (`arXiv:1109.0217v1`)

In the proof of Theorem 1 (lines 550–559), the paper argues that at every non-binary step $i \ge 0$, at least one pixel $j \in \Lambda^{(i)}$ with $f^{(i)}_j = M_i$ is mapped to $1$ and excluded from $\Lambda^{(i+1)}$, concluding $|\Lambda^{(i+1)}| < |\Lambda^{(i)}|$ for all $i \ge 0$.

#### Note

For $i \ge 1$, every pixel outside $\Lambda^{(i)}$ was already classified as $0$ or $1$ in Step (ii) and left untouched in Step (iii), so $\Lambda^{(i+1)} \subseteq \Lambda^{(i)}$ holds and removing the extremal active pixels realizing $m_i$ and $M_i$ yields $|\Lambda^{(i+1)}| \le |\Lambda^{(i)}| - 2 < |\Lambda^{(i)}|$.

At $i = 0$, however, $\Lambda^{(0)} = \{j \in \Omega \mid \|[\nabla f]_j\|_1 \ge \epsilon\}$ excludes low-gradient plateau pixels whose intensities still lie strictly inside $(m_0, M_0)$. Those plateau pixels enter $\Lambda^{(1)}$, so $|\Lambda^{(0)}| < |\Lambda^{(1)}|$ can occur even when `literalPaperThresholdStep` and `contrastThresholdStep` agree everywhere on $\Omega$.

- **Lean witness (`nonMonotoneStepZeroImage2D_discrepancy`)**: On the $3 \times 13$ 2D image with row profile $[0, \tfrac{2}{5}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{3}{5}, 1, 0]$ and $\epsilon = \tfrac{3}{1000}$, we have $\alpha_0 = m_0 = \tfrac{2}{5} < \tfrac{3}{5} = M_0 = \beta_0$ (so `literalPaperThresholdStep` and `contrastThresholdStep` coincide everywhere), yet $|\Lambda^{(0)}| = 15 < 24 = |\Lambda^{(1)}|$.

#### Amended Bound (`card_nextBoundarySet_add_two_le_card_univ`, `tightFrameSegmentation_converges`)

At $i = 0$, excluding the two distinct active pixels attaining $m_0$ and $M_0$ yields $|\Lambda^{(1)}| \le |\Omega| - 2$ (`card_nextBoundarySet_add_two_le_card_univ`). For every subsequent non-binary step $i \ge 1$, $\Lambda^{(i+1)} \subseteq \Lambda^{(i)}$ and $|\Lambda^{(i+1)}| \le |\Lambda^{(i)}| - 2$ (`nextBoundarySet_subset_of_outside_binary`, `card_nextBoundarySet_add_two_le_card`). Combining both steps establishes finite-step convergence to a binary image in at most $\lfloor |\Omega| / 2 \rfloor$ iterations (`tightFrameSegmentation_converges`, proving Theorem 1 / TeX label `thm1` at `Vessel_Segmentation_in_Medical_Imaging_Using_a_Tight-Frame_Based_Algorithm.tex:546-548`).

---

### 3. Finite-Grid Boundary Conditions for the Piecewise Linear B-Spline Tight Frame (Section II, Eqs. (1)–(2), lines 218–256)

In Section II, the paper specifies the 1D piecewise linear B-spline filters $h_0 = \tfrac{1}{4}[1, 2, 1]$, $h_1 = \tfrac{\sqrt{2}}{4}[1, 0, -1]$, and $h_2 = \tfrac{1}{4}[-1, 2, -1]$ and describes the filter matrices as Toeplitz matrices without specifying boundary conditions on finite grids. Truncated zero-padded Toeplitz matrices lose column orthonormality at the grid endpoints, so `bSpline1DFilter` adopts standard symmetric Neumann boundary reflection (`bSplineStepPrev`, `bSplineStepNext`), guaranteeing $\mathcal{A}^T \mathcal{A} = I$ (`isTightFrameAnalysis_bSpline1DAnalysisMatrix`, `isTightFrameAnalysis_bSpline2DAnalysisMatrix`) for all finite grid dimensions $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm*
- **Author(s)**: Xiaohao Cai, Raymond Chan, Serena Morigi, Fiorella Sgallari
- **Copyright**: Copyright © 2011 Xiaohao Cai, Raymond Chan, Serena Morigi, Fiorella Sgallari (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1109.0217 (`arXiv:1109.0217v1`); arXiv math.NA (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, concrete filter-bank instantiations, counterexamples, and main convergence theorems compile in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalized source version: `arXiv:1109.0217v1` (compiled LaTeX source `Vessel_Segmentation_in_Medical_Imaging_Using_a_Tight-Frame_Based_Algorithm.tex`).
- Section IV (Numerical Examples) reports empirical MATLAB timings and visual comparisons on clinical MRA/CTA datasets (`Table I`, `Figs. 2–5`); the gradient threshold parameters ($\epsilon = 0.003$ in 2D and $\epsilon = 0.06$ in 3D) and discrete gradient definitions from Section IV are formalized and exercised on concrete 2D vessel cross-section profiles.

## Module Structure

- [`Papers/arxiv_1109_0217/Shrinkage.lean`](Papers/arxiv_1109_0217/Shrinkage.lean) — Section II (Eqs. (1)–(5)): tight-frame analysis transforms (`IsTightFrameAnalysis`, equivalence with `Matrix.IsTightFrameMatrix` and `InnerProductSpace.IsTightFrame`, perfect reconstruction $\mathcal{A}^T \mathcal{A} = I$, Parseval identity, range projection idempotence and trace, overcomplete redundancy $\mathcal{A} \mathcal{A}^T \neq I$), stacked and separable 2D Kronecker filter banks, concrete 1D and 2D piecewise linear B-spline tight frames (`bSpline1DAnalysisMatrix`, `bSpline2DAnalysisMatrix`, with symmetric Neumann boundary reflection on finite grids), 2D Dual-Tree Complex Wavelet Transform (`dcwt2DAnalysisMatrix`), coordinatewise soft thresholding (`vecSoftThreshold`), weighted $\ell_1$-penalized proximal optimality (`weightedL1ProximalObj_le_forall_iff_eq_vecSoftThreshold`), $\ell_2$ non-expansiveness (`IsTightFrameAnalysis.sum_sq_frameShrinkage_sub_le`), and the generic tight-frame step (`tightFrameGenericStep`).
- [`Papers/arxiv_1109_0217/Thresholding.lean`](Papers/arxiv_1109_0217/Thresholding.lean) — Section III (Eqs. (6)–(13)): binary and unit-dynamic-range predicates (`IsBinaryImage`, `HasUnitDynamicRange`), discrete forward gradients and initial candidate boundary sets in $d$D, 2D, and 3D (`initialBoundarySetGrid`, `initialBoundarySet2D`, `initialBoundarySet3D`), Step (i) tri-mean range estimation (`boundaryMean`, `boundaryLowerMean`, `boundaryUpperMean`, `boundaryAlpha`, `boundaryBeta`, and $\alpha_i \le \beta_i$), Step (ii) contrast-stretching thresholding (`contrastThresholdStep`), candidate boundary update (`nextBoundarySet`), stopping equivalence (`isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty`), boundary-set cardinality bounds (`card_nextBoundarySet_add_two_le_card_univ`, `card_nextBoundarySet_add_two_le_card`), and compiling 2D grid counterexamples for the two statement discrepancies in Section III.
- [`Papers/arxiv_1109_0217/Segmentation.lean`](Papers/arxiv_1109_0217/Segmentation.lean) — Section III (Eq. (14), Algorithm 1, Theorem 1 / TeX label `thm1` at `Vessel_Segmentation_in_Medical_Imaging_Using_a_Tight-Frame_Based_Algorithm.tex:546-548`): Step (iii) boundary-masked tight-frame update (`boundaryMaskMatrix`, `maskedFrameUpdate`), Algorithm 1 full iteration (`segmentationStep`, `segmentationIterateFrom`, `segmentationIterate2D`, `segmentationIterate3D`), post-termination fixed-point invariance (`segmentationHalfStepFrom_eq_of_isBinaryImage`), Theorem 1 (`tightFrameSegmentation_converges`, `tightFrameSegmentationGrid_converges`, `tightFrameSegmentation2D_converges`, `tightFrameSegmentation3D_converges`), and a non-degenerate 2D vessel cross-section execution theorem (`vesselCrossSection2D_segmentation_converges`).
