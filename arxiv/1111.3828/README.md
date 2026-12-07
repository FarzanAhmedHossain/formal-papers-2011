# Curves on Oeljeklaus-Toma Manifolds (`arXiv:1111.3828`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sima Verbitsky's paper *Curves on Oeljeklaus-Toma Manifolds* (`arXiv:1111.3828`, submitted 2011-11-16), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Curves on Oeljeklaus-Toma Manifolds*
- **Author(s)**: Sima Verbitsky
- **Copyright**: Copyright © 2011 Sima Verbitsky (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1111.3828 (`arXiv:1111.3828v2`); arXiv math.DG (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Oeljeklaus-Toma manifolds are compact non-Kähler complex manifolds constructed from an algebraic number field $K$ with $s = r_1(K) > 0$ real embeddings and $2t = 2r_2(K) > 0$ complex embeddings, a choice $\sigma$ (`ComplexEmbeddingChoice K`) of one embedding from each of the $t$ complex-conjugate pairs (giving $2^t$ choices), and an admissible unit subgroup $U \le \mathcal{O}_{K, +}^\times$ of rank $s$ whose real-place logarithmic image forms a full $\mathbb{Z}$-lattice in $\mathbb{R}^s$. Via $\sigma$, the semidirect product $\Gamma = U \ltimes \mathcal{O}_K$ (`OTActionGroup K U σ`) acts freely, properly discontinuously, and holomorphically on $\widetilde{M} = \mathbb{H}^s \times \mathbb{C}^t$, yielding the compact Hausdorff complex manifold $X(K, U, \sigma) = (\mathbb{H}^s \times \mathbb{C}^t) / \Gamma$ (`OeljeklausTomaManifold K U σ`) of complex dimension $s + t$.

On $\widetilde{M}$, the smooth positive potential $\varphi(z) = \prod_{j=1}^s (\mathrm{Im}\, z_j)^{-1}$ defines an exact semipositive $(1, 1)$-form $\widetilde{\omega} = \sqrt{-1}\partial\bar{\partial}\log\varphi = \frac{1}{2} d d^c \log\varphi$. Under the action of $\Gamma$, $\log\varphi$ shifts by a real constant, so both $\frac{1}{2} d^c \log\varphi$ and $\widetilde{\omega}$ are $\Gamma$-invariant and descend to an exact semipositive $(1, 1)$-form $\omega$ on $M = X(K, U, \sigma)$ of constant real kernel dimension $2t$. By Stokes' theorem, any holomorphic map from a compact connected Hausdorff Riemann surface into $M$ pulls $\omega$ back to $0$ and therefore maps into a single leaf of the zero foliation of $\omega$. On $\widetilde{M}$, each leaf is an affine subspace $\{z_1, \dots, z_s\} \times \mathbb{C}^t$, whose nontrivial $\Gamma$-translates are pairwise disjoint, so every leaf in $M$ is parametrized by an injective holomorphic integral immersion $\mathbb{C}^t \to M$. By Frobenius weak embeddedness and the maximum modulus principle, every holomorphic map from a compact connected Hausdorff Riemann surface into $M$ is constant, and $M$ contains no compact complex curves.

## Module Structure

- [`Papers/arxiv_1111_3828/Manifold.lean`](Papers/arxiv_1111_3828/Manifold.lean): Algebraic integers, totally real-positive units, admissible unit subgroups, choices of one complex embedding per conjugate pair (`ComplexEmbeddingChoice`), the semidirect product action `OTActionGroup` of $\Gamma = U \ltimes \mathcal{O}_K$, free and properly discontinuous holomorphic action on $\mathbb{H}^s \times \mathbb{C}^t$, complex manifold structure, Hausdorffness, compactness, and existence across all mixed signatures $(s, t)$ and choices $\sigma$ (Section 1.1).
- [`Papers/arxiv_1111_3828/Form.lean`](Papers/arxiv_1111_3828/Form.lean): Smooth positive potential $\varphi$, log-potential $\log\varphi$, exactness and semipositivity of $\widetilde{\omega} = \sqrt{-1}\partial\bar{\partial}\log\varphi = \frac{1}{2} d d^c \log\varphi$, kernel characterization of constant real dimension $2t$, $\Gamma$-invariance, and quotient descent to an exact semipositive $(1, 1)$-form $\omega = d\eta$ on $M = X(K, U, \sigma)$ (Section 2.1).
- [`Papers/arxiv_1111_3828/FoliationAndCurves.lean`](Papers/arxiv_1111_3828/FoliationAndCurves.lean): Characteristic zero foliations of $\widetilde{\omega}$ and $\omega$, affine $\mathbb{C}^t$ leaves, disjointness of nontrivial $\Gamma$-translates of leaves, injective holomorphic leaf immersions $\mathbb{C}^t \to M$, leaf containment via covering path lifting, Stokes vanishing on compact Riemann surfaces, constancy of holomorphic maps from compact connected Riemann surfaces, and non-existence of compact complex curves on Oeljeklaus-Toma manifolds (Sections 2.2–3).
- [`Papers/arxiv_1111_3828/Witnesses.lean`](Papers/arxiv_1111_3828/Witnesses.lean): Concrete signature-$(1, 1)$ Oeljeklaus-Toma manifold constructed from $\mathbb{Q}[X]/(X^3 - X^2 + 1)$ and its fundamental unit $\theta^2 - \theta$, verifying distinctness of the two conjugate embedding choices (`cubic23_canonical_ne_conjugate`) and joint non-vacuity of all main hypotheses and theorems across all complex embedding choices $\sigma$ (`cubic23_oeljeklausTomaManifold_witness_for_choice`).
- [`Papers/arxiv_1111_3828/Errata.lean`](Papers/arxiv_1111_3828/Errata.lean): Compiling counterexamples documenting three verbatim statement discrepancies in Definitions 1.1, 2.1, and 2.8 of the source preprint.
- [Formalization Notes](#formalization-notes): Notes on the three verbatim statement discrepancies in Definitions 1.1, 2.1, and 2.8 and their repaired formulations.

## Paper-to-Lean Correspondence

The source file `.source/main.tex` defines statements via `\definition` and `\theorem` macros with shared per-section numbering (`Mycounter[section]`). Every numbered item in `.source/main.tex` corresponds to Lean 4 declarations as follows:

| Source Item | Source Location | Topic | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| Definition 1.1 | `main.tex:173–174` | Ring of algebraic integers $\mathcal{O}_K$ & unit group $\mathcal{O}_K^*$ | `NumberField.RingOfIntegers`, `Units (𝓞 K)` (see also `Papers.arxiv_1111_3828.half_root_of_nonzero_int_poly_not_isIntegral`) |
| Definition 1.2 | `main.tex:187` | Lattice $\Lambda \subset \mathbb{R}^n$ | `IsZLattice`, `NumberField.realLogSubmodule`, `NumberField.IsAdmissibleSubgroup.isZLattice` |
| Definition 1.3 | `main.tex:189` | Admissible subgroup $U \subset \mathcal{O}_K^{*,+}$ | `NumberField.IsAdmissibleSubgroup`, `NumberField.totallyPositiveIntegerUnits`, `NumberField.Units.realLogProj` |
| Definition 1.4 | `main.tex:208` | Oeljeklaus-Toma manifold $X(K, U, \sigma)$ | `Papers.arxiv_1111_3828.OeljeklausTomaManifold`, `Papers.arxiv_1111_3828.ComplexEmbeddingChoice`, `Papers.arxiv_1111_3828.OTActionGroup`, `Papers.arxiv_1111_3828.exists_oeljeklausTomaManifold_of_signature` |
| Definition 2.1 | `main.tex:230–231` | $(1,1)$-form on a complex manifold | `TauCeti.SmoothTwoForm.IsRealOneOne`, `Papers.arxiv_1111_3828.isRealOneOne_otTildeForm`, `Papers.arxiv_1111_3828.isRealOneOne_otForm` (repaired; see `Papers.arxiv_1111_3828.alternating_map_eq_zero_of_def21_verbatim`) |
| Definition 2.2 | `main.tex:233–234` | Semipositive $(1,1)$-form | `TauCeti.SmoothTwoForm.IsSemipositive`, `Papers.arxiv_1111_3828.isSemipositive_otTildeForm`, `Papers.arxiv_1111_3828.isSemipositive_otForm` |
| Definition 2.3 | `main.tex:261` | Twisted differential $d^c = I^{-1} d I$ | `TauCeti.SmoothAlmostComplexStructure.dC`, `TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_dC_ofComplexManifold`, `TauCeti.realHalfDC`, `TauCeti.realIDelDelBar`, `Papers.arxiv_1111_3828.otTildeHalfDC`, `Papers.arxiv_1111_3828.otHalfDC` |
| Definition 2.4 | `main.tex:273` | Involutive distribution / foliation | `TauCeti.Foliation` |
| Definition 2.5 | `main.tex:275` | Leaf of a foliation | `TauCeti.Foliation.leaf`, `TauCeti.IsIntegralManifold`, `Papers.arxiv_1111_3828.isIntegralManifold_tildeLeafMap`, `Papers.arxiv_1111_3828.isIntegralManifold_otLeafImmersion`, `Papers.arxiv_1111_3828.otLeafImmersion` |
| Theorem 2.6 | `main.tex:277–278` | Frobenius theorem (unique leaf through each point) | `TauCeti.SmoothTwoForm.zeroFoliation`, `TauCeti.Foliation.leaf`, `Papers.arxiv_1111_3828.tildeZeroFoliation`, `Papers.arxiv_1111_3828.otZeroFoliation`, `Papers.arxiv_1111_3828.leaf_tildeZeroFoliation`, `Papers.arxiv_1111_3828.leaf_otZeroFoliation_eq_range`, `Papers.arxiv_1111_3828.otLeafImmersion` |
| Theorem 2.7 | `main.tex:280` | Connected submanifold tangent to foliation lies in one leaf | `TauCeti.Foliation.range_subset_leaf_of_isHorizontalMap`, `TauCeti.SmoothTwoForm.range_subset_leaf_of_exact`, `Papers.arxiv_1111_3828.range_subset_leaf_of_holomorphic` |
| Definition 2.8 | `main.tex:284` | Zero foliation of a semipositive $(1,1)$-form | `TauCeti.SmoothTwoForm.zeroFoliation`, `Papers.arxiv_1111_3828.tildeZeroFoliation`, `Papers.arxiv_1111_3828.otZeroFoliation` (repaired; see `Papers.arxiv_1111_3828.quarticSemipositiveForm_kernel_rank_not_constant`) |
| Theorem 2.9 | `main.tex:316` | No compact complex curves on Oeljeklaus-Toma manifolds | `Papers.arxiv_1111_3828.eq_const_of_holomorphic_compact_riemann_surface`, `Papers.arxiv_1111_3828.not_isCompact_isComplexCurveSubmanifold_oeljeklausTomaManifold` |

## Formalization Notes

The following notes record three minor verbatim statement discrepancies in Sima Verbitsky, *Curves on Oeljeklaus-Toma Manifolds* (`arXiv:1111.3828`, submitted 2011-11-16; `main.tex`). None affects the validity of the main theorem (Theorem 2.9) or the paper's proof strategy on Oeljeklaus-Toma manifolds, where the standard definitions and required regularity hypotheses hold. Compiling counterexamples on genuine carriers live in [`Papers/arxiv_1111_3828/Errata.lean`](Papers/arxiv_1111_3828/Errata.lean).

### 1. Definition 1.1 (`main.tex:173`): Omission of Monicity in the Ring of Algebraic Integers

- **Compiled source statement**: "The *ring of algebraic integers* $O_K$ is a subring of $K$ that consists of all roots of polynomials with integer coefficients which lie in $K$."
- **Discrepancy**: Without the adjective *monic*, every element of $K$ is a root of a nonzero polynomial in $\mathbb{Z}[X]$ (after clearing denominators), which would yield $O_K = K$. In particular, $1/2 \in \mathbb{Q}$ is a root of the nonzero polynomial $2X - 1 \in \mathbb{Z}[X]$ yet is not integral over $\mathbb{Z}$.
- **Counterexample**: `Papers.arxiv_1111_3828.half_root_of_nonzero_int_poly_not_isIntegral`.
- **Repaired formulation used**: The standard ring of integers $\mathcal{O}_K = \mathrm{NumberField.RingOfIntegers}\; K$ consisting of roots of **monic** polynomials in $\mathbb{Z}[X]$.

### 2. Definition 2.1 (`main.tex:230–231`): Overconstrained $(1, 1)$-Form Equation

- **Compiled source statement**: "A *$(1,1)$-form* on a complex manifold $M$ is a 2-form $\omega$, such that $\omega(Iu, v) = -\omega(u, Iv) = \sqrt{-1}\omega(u, v)$ for each $u, v \in T_y M$, where $I$ is the almost complex structure on $M$."
- **Discrepancy**: For any alternating $\mathbb{R}$-bilinear $2$-form $\omega : T_y M \times T_y M \to \mathbb{C}$, the identity $\omega(Iu, v) = \sqrt{-1}\,\omega(u, v)$ for all $u, v$ implies (by skew-symmetry) $\omega(u, Iv) = -\omega(Iv, u) = -\sqrt{-1}\,\omega(v, u) = \sqrt{-1}\,\omega(u, v) = +\omega(Iu, v)$. Combining this with $\omega(Iu, v) = -\omega(u, Iv)$ forces $2\sqrt{-1}\,\omega(u, v) = 0$, hence $\omega = 0$. In particular, the paper's own $(1, 1)$-form $\widetilde{\omega} = \sqrt{-1}\sum_{j=1}^s \frac{dz_j \wedge d\bar{z}_j}{4(\mathrm{Im}\, z_j)^2}$ is nonzero and does not satisfy the extra equality $= \sqrt{-1}\omega(u, v)$.
- **Counterexample**: `Papers.arxiv_1111_3828.alternating_map_eq_zero_of_def21_verbatim` and `Papers.arxiv_1111_3828.otTildeForm_cubic23_ne_zero`.
- **Repaired formulation used**: A real $(1, 1)$-form is an alternating $2$-form satisfying $I$-invariance $\omega(Iu, Iv) = \omega(u, v)$ (equivalently $\omega(Iu, v) = -\omega(u, Iv)$), formalized via `TauCeti.SmoothTwoForm.IsRealOneOne` and `TauCeti.SmoothTwoForm.IsSemipositive`.

### 3. Definition 2.8 (`main.tex:284`): Missing Closedness and Constant-Rank Hypotheses for the Zero Foliation

- **Compiled source statement**: "The *zero foliation* of a semipositive $(1,1)$-form $\omega$ on $M$ is the subbundle of $TM$ that consists of tangent vectors $u \in T_y M$ such that $\omega(u, Iu) = 0$, where $I$ is the almost complex structure on $M$."
- **Discrepancy**: For an arbitrary semipositive $(1, 1)$-form on a complex manifold, the pointwise zero locus $\{u \in T_y M : \omega_y(u, Iu) = 0\}$ need not have constant dimension across $M$ (so it fails to form a vector subbundle of $TM$), and without closedness ($d\omega = 0$) even a constant-rank kernel distribution need not be involutive. For example, on $\mathbb{C} \times \mathbb{C}$, the smooth exact (hence closed) semipositive $(1, 1)$-form $\omega = \frac{1}{2} d d^c |z_1|^4 = 8|z_1|^2\, dx_1 \wedge dy_1$ has pointwise zero-kernel real dimension $4$ at $(0, 0)$ and $2$ at $(1, 0)$.
- **Counterexample**: `Papers.arxiv_1111_3828.quarticSemipositiveForm`, `Papers.arxiv_1111_3828.isSemipositive_quarticSemipositiveForm`, `Papers.arxiv_1111_3828.finrank_ker_quarticSemipositiveForm_zero`, `Papers.arxiv_1111_3828.finrank_ker_quarticSemipositiveForm_one`, and `Papers.arxiv_1111_3828.quarticSemipositiveForm_kernel_rank_not_constant`.
- **Repaired formulation used**: The characteristic zero foliation `TauCeti.SmoothTwoForm.zeroFoliation` is defined for a **closed** smooth $2$-form of **constant kernel rank** (for which $\ker \omega_y = \{u \in T_y M : \omega_y(u, Iu) = 0\}$ when $\omega$ is semipositive). On Oeljeklaus-Toma manifolds, both $\widetilde{\omega}$ and $\omega$ are exact (hence closed) and have constant real kernel dimension $2t = 2 r_2(K)$ (`finrank_ker_otTildeForm`, `finrank_ker_otForm`).
