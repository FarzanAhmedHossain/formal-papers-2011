# Automorphic Equivalence of Linear Algebras (`arXiv:1106.4853v2`)

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:1106.4853v2`, revised October 24, 2011).

### 1. Section 3, Corollary 1 (lines 442–447)

- **Source statement (`arXiv:1106.4853v2`, lines 442–447)**: For $f(x), g(x) \in F(x)$ (written $F(X)$ in the source header for the $1$-generated algebra $F(x)$ from Lemma 3.1), Corollary 1 states:
  $$f(g(x)) \in F_1 \iff f(x), g(x) \in F_1.$$
- **Formalization note**: The forward (`→`) direction fails when $f = 0$ or $g = 0$, because $0(g(x)) = 0 \in F_1$ for arbitrary $g$ and $f(0) = 0 \in F_1$ for arbitrary $f$ (in a non-unital algebra, constant terms are absent). In the source proof (lines 455–456), the author writes $f(x) = f_1(x) + \dots + f_n(x)$ and $g(x) = g_1(x) + \dots + g_m(x)$ with $f_n(x) \neq 0$ and $g_m(x) \neq 0$, implicitly restricting to nonzero polynomials.
- **Disproofs in Lean (`Papers/arxiv-1106.4853/FreeLinearAlg.lean`)**:
  - `Papers.arxiv_1106_4853.cor1_counterexample_left_zero`: for $f = 0$ and $g = x \cdot x$ in $F(x) = \mathrm{FreeNonUnitalNonAssocAlgebra}\ k\ \mathrm{Unit}$ (over any field $k$), $f(g) = 0 \in F_1$ while $\neg(f \in F_1 \wedge g \in F_1)$.
  - `Papers.arxiv_1106_4853.cor1_counterexample_right_zero`: for $f = x \cdot x$ and $g = 0$, $f(g) = 0 \in F_1$ while $\neg(f \in F_1 \wedge g \in F_1)$.
- **Amended statements in Lean (`Papers/arxiv-1106.4853/FreeLinearAlg.lean`)**:
  - `Papers.arxiv_1106_4853.eval_const_mem_homogSubmodule_one_iff_of_ne_zero`: assuming $f \neq 0$ and $g \neq 0$,
    $$f(g) \in F_1 \iff f \in F_1 \wedge g \in F_1.$$
  - `Papers.arxiv_1106_4853.eval_const_mem_homogSubmodule_one_iff`: unconditionally for all $f \in F(x)$ and $g \in F(S)$,
    $$f(g) \in F_1 \iff f = 0 \vee g = 0 \vee (f \in F_1 \wedge g \in F_1).$$
  - This boundary omission does not affect the downstream proof of Theorem 3.1, which only invokes Corollary 1 on polynomials satisfying $w_{\lambda^{-1}}(w_\lambda(x)) = x \neq 0$ and $w_{\mu^{-1}}^*(w_\mu^*(x)) = x \neq 0$, automatically ruling out zero inputs.

## Source & Attribution

- **Title**: *Automorphic Equivalence of Linear Algebras*
- **Author**: A. Tsurkov (Institute of Mathematics and Statistics, University of São Paulo)
- **Source**: [arXiv:1106.4853](https://arxiv.org/abs/1106.4853), exact formalized version `arXiv:1106.4853v2` (source TeX revised October 24, 2011; `main.tex`)
- **Source Paper License**: [Creative Commons Public Domain Dedication and Certification](https://creativecommons.org/licenses/publicdomain/) (`CC-PDDC`, recorded in [`formalization.yaml`](./formalization.yaml); legal notice at https://creativecommons.org/licenses/publicdomain/).
- **Copyright / Public Domain Status**: Dedicated to the public domain under the Creative Commons Public Domain Dedication and Certification (see [`formalization.yaml`](./formalization.yaml)).
- **Disclaimer of Warranties**: In accordance with the source dedication, the original source work and this formalization are provided "as is", without warranty of any kind, express or implied (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: The Lean 4 modules in [`Papers/arxiv-1106.4853/`](./) and [`Papers/arxiv-1106.4853.lean`](Papers/arxiv_1106_4853/), together with this `README.md`, are an AI-generated Lean 4 formalization adapted from A. Tsurkov's preprint *Automorphic Equivalence of Linear Algebras* (`arXiv:1106.4853v2`). No endorsement by or affiliation with the original author is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, corollaries, and theorems of `arXiv:1106.4853v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Specifically, it establishes:

1. **Category Automorphisms and Decomposition** (Section 1): Strict category automorphisms `CatAut`, inner automorphisms `IsInnerAut` and the normal subgroup `innerAutSubgroup`, the category `FreeAlgObj V` ($\Theta^0$) of finitely generated free algebras in an equational variety, the IBN property `HasIBN`, strongly stable automorphisms `stronglyStableSubgroup V`, the Plotkin–Zhitomirski decomposition $\mathfrak{A} = \mathfrak{Y}\mathfrak{S}$, and $\mathfrak{A}/\mathfrak{Y} \cong \mathfrak{S}/(\mathfrak{S} \cap \mathfrak{Y})$.
2. **Verbal Operations and Coordinate Algebras** (Sections 1, 2, and 5): Verbal operations `verbalOp`, derived algebras `VerbalAlgebra`, admissibility `IsAdmissibleWordFamily`, the equivalence `stronglyStableEquivWordFamily`, universal algebraic geometry (`solSet`, `eqCong`, `algClosure`, `ClosedCong`, `idCong`), geometric equivalence `GeomEquiv`, automorphic equivalence `AutomEquiv`, and Tsurkov's 2007 theorem (`automEquiv_verbalAlgebra`).
3. **Linear Algebra Variety and Word Classification** (Section 3): The one-sorted signature `linearAlgLang k` and equational variety `linearAlgVariety k` bridged to Mathlib's `NonUnitalNonAssocRing`/`Module k`; homogeneous grading $F(X) = \bigoplus_{i=1}^\infty F_i$, ideal powers $F^j$, $\dim(F/F^2) = |X|$, IBN (`hasIBN_linearAlgVariety`), Lemma 3.1 (`substLeavesFin_inj`), Corollary 1 (`degree_eval_const_of_ne_zero` plus the sharp nonzero repair noted in `## Formalization Notes`), and the complete classification of admissible word families over infinite fields `k` (Theorem 3.1, `isAdmissibleWordFamily_linearAlgVariety_iff`).
4. **Automorphism Factor Group $\mathfrak{A}/\mathfrak{Y}$** (Section 4 & Abstract): Lemma 4.1 (`quotIsoOfVerbalIso`), Proposition 4.1 (`isInnerAut_linearAlgWordFamily_iff`), Proposition 4.2 ($\mathfrak{S} \cong G \rtimes \mathrm{Aut}(k)$), Corollary 1 ($\mathfrak{S} \cap \mathfrak{Y} \cong k^\times I_2 \cong k^\times$), Corollary 2 ($\mathfrak{A}/\mathfrak{Y} \cong (G / k^\times I_2) \rtimes \mathrm{Aut}(k) \cong (U(k\mathbf{S}_2)/U(k\{e\})) \rtimes \mathrm{Aut}(k)$), and infinitude of $\mathfrak{A}/\mathfrak{Y}$ over any infinite field $k$ (`infinite_autQuotInner`).
5. **Automorphically Equivalent but Not Geometrically Equivalent Linear Algebras** (Section 5 & Abstract): Over $k = \mathbb{Q}$, the 2-generated free algebra `sqZeroFreeAlg₂` in the variety $(x_1 x_1) x_2 = 0$, the quotient test algebra `sqZeroQuotCong.Quotient`, Proposition 5.1 (`not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂`), and the existential separation theorem (`exists_automEquiv_not_geomEquiv`).

## Section-to-Module Mapping

| Source Section / Item | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Eqs. (1.1)–(1.2), Defs. 1.1–1.2) | [`CategoryAut.lean`](Papers/arxiv_1106_4853/CategoryAut.lean) | `CatAut`, `IsInnerAut`, `innerAutSubgroup`, `FreeAlgObj`, `HasIBN`, `IsStronglyStable`, `stronglyStableSubgroup`, `catAut_decomp_inner_stronglyStable`, `autQuotInnerMulEquivStronglyStableQuot` |
| Sec. 3 (signature & variety) | [`LinearAlgBridge.lean`](Papers/arxiv_1106_4853/LinearAlgBridge.lean) | `LinearAlgFn`, `linearAlgLang`, `linearAlgEquations`, `linearAlgVariety`, `nonUnitalAlgHomEquivLangHom`, `freeLinearAlgEquiv` |
| Sec. 2 (Eqs. (2.1)–(2.2)) & Sec. 4 (Plotkin–Zhitomirski Lemma 3) | [`VerbalAlgGeom.lean`](Papers/arxiv_1106_4853/VerbalAlgGeom.lean) | `WordFamily`, `verbalOp`, `VerbalAlgebra`, `IsAdmissibleWordFamily`, `admissibleIso`, `stronglyStableEquivWordFamily`, `verbalAlgebra_models_of_admissible`, `isInnerAut_stronglyStable_iff` |
| Sec. 1 (Defs. 1.3–1.4) & Sec. 5 (Eq. (5.1), Tsurkov 2007 Thm. 5.1) | [`CoordAlgGeom.lean`](Papers/arxiv_1106_4853/CoordAlgGeom.lean) | `solSet`, `eqCong`, `algClosure`, `ClosedCong`, `idCong`, `GeomEquiv`, `CoordAlgObj`, `AutomEquiv`, `closedCongEquivVerbalAlgebra`, `automEquiv_verbalAlgebra` |
| Sec. 4 ($G$, $k^\times I_2$, $k\mathbf{S}_2$, infinitude) & Abstract | [`MatrixGroup.lean`](Papers/arxiv_1106_4853/MatrixGroup.lean) | `symmMat2Subgroup`, `scalarMat2Subgroup`, `autActionSymmMat2`, `semidirectQuotScalarMulEquiv`, `groupAlgS2ToMat2`, `symmMat2SubgroupMulEquivGroupAlgUnits`, `semidirectMat2QuotMulEquivGroupAlgQuot`, `infinite_symmMat2Quot` |
| Sec. 3 (Lemma 3.1, Cor. 1) | [`FreeLinearAlg.lean`](Papers/arxiv_1106_4853/FreeLinearAlg.lean) | `homogSubmodule`, `idealPowSubmodule`, `finrank_quot_idealPowTwo`, `hasIBN_linearAlgVariety`, `substLeavesFin_inj`, `degree_eval_const_of_ne_zero`, `eval_const_mem_homogSubmodule_one_iff`, `cor1_counterexample_left_zero`, `cor1_counterexample_right_zero` |
| Sec. 3 (Eq. (3.2), Thm. 3.1 `←`) | [`LinearAlgWords.lean`](Papers/arxiv_1106_4853/LinearAlgWords.lean) | `freeOfFinEquiv`, `linearAlgWordFamily`, `verbalAlgebra_models_linearAlgWordFamily`, `sigmaLinearAlgHom`, `sigmaLinearAlgHom_homogSubmodule`, `isAdmissibleWordFamily_linearAlgWordFamily` |
| Sec. 3 (Thm. 3.1 `→` & `↔`) | [`VerbalWordClassif.lean`](Papers/arxiv_1106_4853/VerbalWordClassif.lean) | `linearAlgWordFamily_eq_of_isAdmissibleWordFamily`, `isAdmissibleWordFamily_linearAlgVariety_iff` |
| Sec. 4 (Lemma 4.1, Prop. 4.1, Prop. 4.2, Cor. 1, Cor. 2) & Abstract | [`AutGroupFactor.lean`](Papers/arxiv_1106_4853/AutGroupFactor.lean) | `idealPowVerbalCong`, `quotIsoOfVerbalIso`, `isInnerAut_linearAlgWordFamily_iff`, `semidirectMulEquivStronglyStable`, `stronglyStableInterInnerMulEquivScalarMat2`, `autQuotInnerMulEquivSemidirectMat2`, `autQuotInnerMulEquivSemidirectGroupAlg`, `infinite_autQuotInner` |
| Sec. 5 (Prop. 5.1) & Abstract | [`NonGeomEquivExample.lean`](Papers/arxiv_1106_4853/NonGeomEquivExample.lean) | `sqZeroVariety`, `sqZeroFreeAlg₂`, `sqZeroQuotCong`, `automEquiv_verbalAlgebra_sqZeroFreeAlg₂`, `not_geomEquiv_verbalAlgebra_sqZeroFreeAlg₂`, `not_geomEquiv_of_not_isInnerAut`, `exists_automEquiv_not_geomEquiv` |
| Umbrella re-export | [`Papers/arxiv-1106.4853.lean`](Papers/arxiv_1106_4853/) | Re-exports all 10 submodules above |
